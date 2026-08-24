/**CFile****************************************************************

  FileName    [ifMap.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [FPGA mapping based on priority cuts.]

  Synopsis    [Mapping procedures.]

  Author      [Alan Mishchenko]
  
  Affiliation [UC Berkeley]

  Date        [Ver. 1.0. Started - November 21, 2006.]

  Revision    [$Id: ifMap.c,v 1.00 2006/11/21 00:00:00 alanmi Exp $]

***********************************************************************/

#include "if.h"
#include "misc/extra/extra.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

extern char * Dau_DsdMerge( char * pDsd0i, int * pPerm0, char * pDsd1i, int * pPerm1, int fCompl0, int fCompl1, int nVars );
extern int    If_CutDelayRecCost3( If_Man_t* p, If_Cut_t* pCut, If_Obj_t * pObj );
extern int    Abc_ExactDelayCost( word * pTruth, int nVars, int * pArrTimeProfile, char * pPerm, int * Cost, int AigLevel );

/* ------------------------------------------------------------------------- *
 * Cut-selection instrumentation (agentic-synthesis).                          *
 *                                                                            *
 * Inert unless the environment variable IF_CUTSEL_STATS names a file.  When   *
 * enabled and the mapper is running Boolean decomposition (-Z / -U), one CSV  *
 * record is emitted per (mapping pass, AND node): the ACD LUT cost of the cut *
 * the mapper actually keeps, against the cheapest ACD cost among all cuts it  *
 * evaluated for that node -- both unconditionally and restricted to cuts that *
 * are no slower than the kept one.  This answers whether the cut-selection    *
 * cost model rewards a cheaper decomposition at all, which gates any further  *
 * investment in lowering the column multiplicity.                             *
 * ------------------------------------------------------------------------- */
#define IF_CUTSEL_MAX_SEEN 1024

static int If_CutSelPass = 0;

static FILE * If_CutSelStatsFile()
{
    static FILE * pFile = NULL;
    static int State = -1;
    if ( State < 0 )
    {
        const char * pName = getenv( "IF_CUTSEL_STATS" );
        if ( pName != NULL && pName[0] != '\0' )
        {
            pFile = fopen( pName, "a" );
            State = (pFile != NULL);
            if ( State )
                fprintf( pFile, "#pass,mode,sortmode,objid,nrefs,nleaves,delay,cost,area,ncuts,nseen,"
                                "mincost_any,delay_mincost_any,mincost_nopenalty,nleaves_mincost_nopenalty\n" );
        }
        else
            State = 0;
    }
    return State == 1 ? pFile : NULL;
}

/* Allow cuts wider than nLutDecSize to be generated in every mapping pass, not just the
 * first one.  See the use site in If_ObjPerformMappingAnd.
 *
 * Two spellings enable the same behaviour: the `if -w` switch (If_Par_t::fLutDecWideAll)
 * and the environment variable IF_LUTDEC_WIDE_ALL.  The variable predates the switch and is
 * deliberately kept alive so that results recorded before the switch existed can still be
 * re-derived with a current binary. */
static int If_LutDecWideAllEnv()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_LUTDEC_WIDE_ALL" );
        Cached = ( pName != NULL && pName[0] != '\0' && atoi(pName) != 0 );
    }
    return Cached;
}

static int If_LutDecWideAll( If_Man_t * p )
{
    return p->pPars->fLutDecWideAll || If_LutDecWideAllEnv();
}

/* ---------------------------------------------------------------------------------------
 * DECOMPOSITION-AWARE CUT PRE-SORTING AND THE DELAY-BOUNDED EARLY EXIT.
 *
 * THE MECHANISM IS NOT OURS.  It is due to
 *
 *   C. Flothow and C. Hochberger, "Revisiting Priority Cuts for Technology Mapping of
 *   LUT-Based FPGAs", ARC 2026, Springer LNCS vol. 16514, doi 10.1007/978-3-032-29365-7_15,
 *
 * whose reference implementation is one commit (9e11854, 3 files, +93 lines) at
 * gitlab.rs.e-technik.tu-darmstadt.de/flothow/2026_arc_abc_changes.  This is a port of it
 * onto our fork; cite them for it and claim nothing.  Our port differs from theirs in three
 * deliberate, documented ways, marked (D1)-(D3) at their sites below, plus one soundness
 * guard (S) that their published mechanism does not have.
 *
 * What it does.  In a decomposition-aware mapper the expensive part of costing a cut is
 * If_LutDecEval(), which is called only for cuts wider than nLutDecSize.  Splitting the
 * merge loop into a classification phase and a narrow-first evaluation phase means every
 * cut that needs no decomposition is costed before any cut that does; once the priority
 * list is full and already achieves the best arrival time this node could possibly reach,
 * no remaining wide cut can improve it on the delay key, so the rest of the ACD calls are
 * skipped.
 *
 * Switches, all independently settable so that measurement arms differ by one thing:
 *   `if -j`             enable the pre-sorting (If_Par_t::fDecPreSort).
 *   IF_PRESORT_NO_EXIT=1  pre-sort but never take the early exit.  This is the ablation
 *                       that separates the reordering (QoR-neutral by construction: it
 *                       changes the order in which cuts are costed, not which cuts exist,
 *                       and If_CutSort's order is total) from the exit (not QoR-neutral).
 *   IF_DECSTATS=1       print merges / surviving decomposition evaluations / early exits
 *                       per mapping round to stderr.  It only prints.
 * --------------------------------------------------------------------------------------- */
static int If_PreSortNoExit()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_PRESORT_NO_EXIT" );
        Cached = ( pName != NULL && pName[0] != '\0' && atoi(pName) != 0 );
    }
    return Cached;
}

static int If_DecStatsOn()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_DECSTATS" );
        Cached = ( pName != NULL && pName[0] != '\0' && atoi(pName) != 0 );
    }
    return Cached;
}

/* (D1) Buckets are grown on demand rather than pre-sized to (nCutsMax+1)^2 pair slots as in
 * the reference implementation.  At -C 4095 that pre-sizing is ~134 MB per bucket, which is
 * exactly the configuration this mechanism exists to make affordable. */
static Vec_Int_t * If_DecSortBucket( If_Man_t * p, int iBucket )
{
    if ( p->vDecSort == NULL )
        p->vDecSort = Vec_PtrAlloc( 8 );
    while ( Vec_PtrSize(p->vDecSort) <= iBucket )
        Vec_PtrPush( p->vDecSort, Vec_IntAlloc(64) );
    return (Vec_Int_t *)Vec_PtrEntry( p->vDecSort, iBucket );
}


/*=====================================================================================
  Pass-1 repairs for ACD-in-mapping (agentic-synthesis).

  ABC generates decomposable ("wide") cuts in mapping pass 1 and nowhere else, and pass
  1 is the one round of the schedule that runs before ANY of the quantities a sensible
  decomposition decision needs exists:

    * there are no required times, so no node has a slack, so a decomposition is taken
      at every node whether or not it buys any depth.  Tempia Calvino et al. (TCAD
      2024, Sec. VII-C) name "delay relaxation" as an unexploited way to pay down the
      resulting area penalty;
    * there is no cover, so the area-flow estimate `EstRefs` is `pObj->nRefs`, which in
      a Mode-0 round is the RAW AIG FANOUT (ifMap.c, `If_ObjPerformMappingAnd`).  The
      cut is priced against a cover that does not exist.  ABC's Mode-1 rounds use the
      IMap-style running average (Manohararajah, Brown, Vranesic, TCAD 2006) instead --
      every mode except the one ACD lives in.

  Both defects are removed by the same cheap device: run mapping pass 1 TWICE and throw
  the first away.  The throwaway round leaves behind a cover, hence measured references
  and required times, and the real pass 1 then sees both.  Pass 1 is repeatable: with
  fFirst = 1 the incumbent best cut is neither re-evaluated nor re-inserted, so the
  second call rebuilds the cut sets from scratch exactly as the first did.

  SWITCHES (environment; both arms are the same binary):

    IF_ACD_WARM=1   throwaway pass 1, and Mode-0 `EstRefs` taken from the resulting
                    cover instead of the AIG fanout (clamped to >= 1).
    IF_ACD_WARM=2   MECHANISM-REMOVED CONTROL: the same throwaway pass 1, followed by
                    If_ManResetOriginalRefs, so the schedule change happens and the
                    calibrated estimate does not.  1-vs-2 isolates the estimator;
                    stock-vs-2 isolates the extra round.
    IF_ACD_SLACK=e  requires IF_ACD_WARM; in the real pass 1 admit a cut wider than the
                    decomposition LUT size only at nodes the throwaway cover leaves with
                    slack <= e.  e is in LUT levels.  Off by default (no gate).
    IF_ACD_COVER=1  census of the FINAL cover: how many LUTs are spent on decompositions,
                    and how those LUTs distribute over the slack of the node that carries
                    them.  This is the go/no-go measurement for the slack gate: a
                    decomposition sitting at positive slack bought no depth.
=====================================================================================*/

int If_LutDecWarm()
{
    static int state = -1;
    if ( state < 0 ) {
        const char * s = getenv( "IF_ACD_WARM" );
        state = ( s && s[0] ) ? atoi(s) : 0;
        if ( state < 0 || state > 2 ) state = 0;
    }
    return state;
}

/* < 0 means "no gate" */
float If_LutDecSlackEps()
{
    static int   fInit = 0;
    static float Eps   = -1.0;
    if ( !fInit ) {
        const char * s = getenv( "IF_ACD_SLACK" );
        Eps = ( s && s[0] ) ? (float)atof(s) : (float)-1.0;
        fInit = 1;
    }
    return Eps;
}

int If_LutDecCoverStats()
{
    static int state = -1;
    if ( state < 0 ) {
        const char * s = getenv( "IF_ACD_COVER" );
        state = ( s && s[0] && s[0] != '0' ) ? 1 : 0;
    }
    return state;
}

/* 1 = this node must not be offered cuts wider than the decomposition LUT size.
 * Inert unless IF_ACD_SLACK is set, and then only meaningful because IF_ACD_WARM has
 * already left a cover behind: `Required` and the incumbent best cut's `Delay` are both
 * the throwaway round's, and neither has been touched yet for this node. */
int If_LutDecSlackGated( If_Man_t * p, If_Obj_t * pObj )
{
    float Eps = If_LutDecSlackEps();
    if ( Eps < 0 )
        return 0;
    if ( pObj->nRefs == 0 )                 /* not in the throwaway cover at all */
        return 1;
    if ( pObj->Required >= IF_FLOAT_LARGE/2 )
        return 1;
    return pObj->Required - If_ObjCutBest(pObj)->Delay > Eps + p->fEpsilon;
}

/* Census of the final cover.  Called once, after the last round, so `nRefs` and
 * `Required` are those of the netlist that is about to be written. */
void If_LutDecCoverReport( If_Man_t * p )
{
    If_Obj_t * pObj;
    int i, b;
    int nNodes = 0, nDec = 0;
    double LutAll = 0, LutDec = 0, LutDecExcess = 0;
    double LutDecSlack = 0, LutDecExcessSlack = 0;
    int nDecSlack = 0;
    /* slack buckets, in LUT levels: [<=0], (0,1], (1,2], (2,4], (4,8], (8,inf) */
    double BucketExcess[6]; int BucketNodes[6];
    static const float Edge[5] = { 0.0f, 1.0f, 2.0f, 4.0f, 8.0f };

    if ( !If_LutDecCoverStats() )
        return;
    for ( b = 0; b < 6; b++ ) { BucketExcess[b] = 0; BucketNodes[b] = 0; }

    If_ManForEachNode( p, pObj, i )
    {
        If_Cut_t * pCut;
        float Slack;
        int Cost;
        if ( pObj->nRefs == 0 )
            continue;
        pCut = If_ObjCutBest( pObj );
        Cost = (int)pCut->Cost;
        if ( Cost <= 0 )
            Cost = 1;
        nNodes++;
        LutAll += Cost;
        if ( (int)pCut->nLeaves <= p->pPars->nLutDecSize )
            continue;
        nDec++;
        LutDec       += Cost;
        LutDecExcess += Cost - 1;
        Slack = pObj->Required >= IF_FLOAT_LARGE/2 ? 1e9f : pObj->Required - pCut->Delay;
        if ( Slack > p->fEpsilon ) {
            nDecSlack++;
            LutDecSlack       += Cost;
            LutDecExcessSlack += Cost - 1;
        }
        for ( b = 0; b < 5; b++ )
            if ( Slack <= Edge[b] + p->fEpsilon )
                break;
        BucketExcess[b] += Cost - 1;
        BucketNodes[b]++;
    }
    fprintf( stderr, "ACDCOVER nodes=%d lut=%.0f decnodes=%d declut=%.0f decexcess=%.0f "
                     "slacknodes=%d slacklut=%.0f slackexcess=%.0f",
             nNodes, LutAll, nDec, LutDec, LutDecExcess,
             nDecSlack, LutDecSlack, LutDecExcessSlack );
    for ( b = 0; b < 6; b++ )
        fprintf( stderr, " b%d=%d/%.0f", b, BucketNodes[b], BucketExcess[b] );
    fprintf( stderr, "\n" );
}

/* Set by ifCore.c once the throwaway pass 1 has left a cover behind.  Before that the
 * slack gate has nothing to read and must stay inert. */
static int s_fAcdWarmDone = 0;
void If_LutDecSetWarmDone( int f ) { s_fAcdWarmDone = f; }

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Compute delay of the cut's output in terms of logic levels.]

  Description [Uses the best arrival time of the fanins of the cut
  to compute the arrival times of the output of the cut.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int If_ManCutAigDelay_rec( If_Man_t * p, If_Obj_t * pObj, Vec_Ptr_t * vVisited )
{
    int Delay0, Delay1;
    if ( pObj->fVisit )
        return pObj->iCopy;
    if ( If_ObjIsCi(pObj) || If_ObjIsConst1(pObj) )
        return -1;
    // store the node in the structure by level
    assert( If_ObjIsAnd(pObj) );
    pObj->fVisit = 1;
    Vec_PtrPush( vVisited, pObj );
    Delay0 = If_ManCutAigDelay_rec( p, pObj->pFanin0, vVisited );
    Delay1 = If_ManCutAigDelay_rec( p, pObj->pFanin1, vVisited );
    pObj->iCopy = (Delay0 >= 0 && Delay1 >= 0) ? 1 + Abc_MaxInt(Delay0, Delay1) : -1;
    return pObj->iCopy;
}
int If_ManCutAigDelay( If_Man_t * p, If_Obj_t * pObj, If_Cut_t * pCut )
{
    If_Obj_t * pLeaf;
    int i, Delay;
    Vec_PtrClear( p->vVisited );
    If_CutForEachLeaf( p, pCut, pLeaf, i )
    {
        assert( pLeaf->fVisit == 0 );
        pLeaf->fVisit = 1;
        Vec_PtrPush( p->vVisited, pLeaf );
        pLeaf->iCopy = If_ObjCutBest(pLeaf)->Delay;
    }
    Delay = If_ManCutAigDelay_rec( p, pObj, p->vVisited );
    Vec_PtrForEachEntry( If_Obj_t *, p->vVisited, pLeaf, i )
        pLeaf->fVisit = 0;
//    assert( Delay <= (int)pObj->Level );
    return Delay;
}

/**Function*************************************************************

  Synopsis    [Counts the number of 1s in the signature.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
static inline int If_WordCountOnes( unsigned uWord )
{
    uWord = (uWord & 0x55555555) + ((uWord>>1) & 0x55555555);
    uWord = (uWord & 0x33333333) + ((uWord>>2) & 0x33333333);
    uWord = (uWord & 0x0F0F0F0F) + ((uWord>>4) & 0x0F0F0F0F);
    uWord = (uWord & 0x00FF00FF) + ((uWord>>8) & 0x00FF00FF);
    return  (uWord & 0x0000FFFF) + (uWord>>16);
}

/**Function*************************************************************

  Synopsis    [Counts the number of 1s in the signature.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
float If_CutDelaySpecial( If_Man_t * p, If_Cut_t * pCut, int fCarry )
{
    static float Pin2Pin[2][3] = { {1.0, 1.0, 1.0}, {1.0, 1.0, 0.0} };
    If_Obj_t * pLeaf;
    float DelayCur, Delay = -IF_FLOAT_LARGE;
    int i;
    assert( pCut->nLeaves <= 3 );
    If_CutForEachLeaf( p, pCut, pLeaf, i )
    {
        DelayCur = If_ObjCutBest(pLeaf)->Delay;
        Delay = IF_MAX( Delay, Pin2Pin[fCarry][i] + DelayCur );
    }
    return Delay;
}

/**Function*************************************************************

  Synopsis    [Returns arrival time profile of the cut.]

  Description [The procedure returns static storage, which should not be
  deallocated and is only valid until before the procedure is called again.]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int * If_CutArrTimeProfile( If_Man_t * p, If_Cut_t * pCut )
{
    int i;
    for ( i = 0; i < If_CutLeaveNum(pCut); i++ )
        p->pArrTimeProfile[i] = (int)If_ObjCutBest(If_CutLeaf(p, pCut, i))->Delay;
    return p->pArrTimeProfile;
}

/**Function*************************************************************

  Synopsis    [Finds the best cut for the given node.]

  Description [Mapping modes: delay (0), area flow (1), area (2).]
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void If_ObjPerformMappingAnd( If_Man_t * p, If_Obj_t * pObj, int Mode, int fPreprocess, int fFirst )
{
    If_Set_t * pCutSet;
    If_Obj_t * pLeaf;
    If_Cut_t * pCut0, * pCut1, * pCut;
    If_Cut_t * pCut0R, * pCut1R;
    int fFunc0R, fFunc1R;
    int i, k, v, iCutDsd, fChange;
    /* decomposition-aware cut pre-sorting (Flothow & Hochberger, ARC 2026) -- see above */
    int fPreSort, fPreSortExit, nCutsF0, nCutsF1, nDecBuckets, iBucket, iInBucket, iPair;
    float TargetDelay;
    int fSave0 = p->pPars->fDelayOpt || p->pPars->fDelayOptLut || p->pPars->fDsdBalance || p->pPars->fUserRecLib || p->pPars->fUserSesLib || p->pPars->fUserLutDec || p->pPars->fUserLut2D ||
        p->pPars->fUseDsdTune || p->pPars->fUseCofVars || p->pPars->fUseAndVars || p->pPars->fUse34Spec || p->pPars->pLutStruct || p->pPars->pFuncCell2 || p->pPars->fUseCheck1 || p->pPars->fUseCheck2 || p->pPars->fEnableCheck07;
    int fUseAndCut = (p->pPars->nAndDelay > 0) || (p->pPars->nAndArea > 0);
    /* cut-selection instrumentation: every cut evaluated for this node, before eviction */
    FILE * pCutSelFile = (p->pPars->fUserLutDec || p->pPars->fUserLut2D) ? If_CutSelStatsFile() : NULL;
    static unsigned CutSelCost[IF_CUTSEL_MAX_SEEN];
    static float    CutSelDelay[IF_CUTSEL_MAX_SEEN];
    static int      CutSelLeaves[IF_CUTSEL_MAX_SEEN];
    int nCutSelSeen = 0;
    /* IF_ACD_SLACK: this node's throwaway-cover slack says a decomposition here would
     * buy no depth, so do not offer it one.  Read before anything in this call touches
     * pObj's best cut or required time. */
    int fAcdSlackGated = ( p->pPars->fUserLutDec && s_fAcdWarmDone ) ? If_LutDecSlackGated( p, pObj ) : 0;
    assert( !If_ObjIsAnd(pObj->pFanin0) || pObj->pFanin0->pCutSet->nCuts > 0 );
    assert( !If_ObjIsAnd(pObj->pFanin1) || pObj->pFanin1->pCutSet->nCuts > 0 );

    // prepare
    if ( Mode == 0 )
        pObj->EstRefs = ( If_LutDecWarm() == 1 && pObj->nRefs == 0 ) ? (float)1.0 : (float)pObj->nRefs;
    else if ( Mode == 1 )
        pObj->EstRefs = (float)((2.0 * pObj->EstRefs + pObj->nRefs) / 3.0);
    // deref the selected cut
    if ( Mode && pObj->nRefs > 0 )
        If_CutAreaDeref( p, If_ObjCutBest(pObj) );

    // prepare the cutset
    pCutSet = If_ManSetupNodeCutSet( p, pObj );

    // get the current assigned best cut
    pCut = If_ObjCutBest(pObj);
    if ( !fFirst )
    {
        // recompute the parameters of the best cut
        if ( p->pPars->fDelayOpt )
            pCut->Delay = If_CutSopBalanceEval( p, pCut, NULL );
        else if ( p->pPars->fDsdBalance )
            pCut->Delay = If_CutDsdBalanceEval( p, pCut, NULL );
        else if ( p->pPars->fEnableCheck07 && p->pPars->pCellLib )
        {
            int iLeaf, Intrinsic[IF_MAX_LUTSIZE];
            float Delay = -IF_FLOAT_LARGE;
            if ( pCut->nLeaves == 0 )
            {
                pCut->fUseless = 0;
                pCut->Delay = 0.0;
                goto IfMapBestCutDone;
            }
            assert( pCut->nLeaves == 1 || pCut->Config );
            If_CutComputeIntrinsicJ( p, pCut->Config, pCut->nLeaves, Intrinsic );
            If_CutForEachLeaf( p, pCut, pLeaf, iLeaf )
            {
                If_Cut_t * pBestCut = If_ObjCutBest( pLeaf );
                assert( pBestCut != NULL );
                assert( pBestCut->fUseless == 0 );
                Delay = IF_MAX( Delay, If_ObjArrTime(pLeaf) + (float)Intrinsic[iLeaf] );
            }
            pCut->fUseless = (Delay > IF_FLOAT_LARGE/2);
            pCut->Delay = Delay;
IfMapBestCutDone:
            ;
        }
        else if ( p->pPars->fUserRecLib )
            pCut->Delay = If_CutDelayRecCost3( p, pCut, pObj ); 
        else if ( p->pPars->fUserSesLib )
        {
            int Cost = 0;
            pCut->fUser = 1;
            pCut->Delay = (float)Abc_ExactDelayCost( If_CutTruthW(p, pCut), If_CutLeaveNum(pCut), If_CutArrTimeProfile(p, pCut), If_CutPerm(pCut), &Cost, If_ManCutAigDelay(p, pObj, pCut) ); 
            if ( Cost == ABC_INFINITY )
            {
                for ( v = 0; v < If_CutLeaveNum(pCut); v++ )
                    If_CutPerm(pCut)[v] = IF_BIG_CHAR;
                pCut->Cost = IF_COST_MAX;
                pCut->fUseless = 1;
            }
        }
        else if ( p->pPars->fUserLutDec || p->pPars->fUserLut2D )
        {
            pCut->Delay = If_LutDecReEval( p, pCut ); 
        }
        else if ( p->pPars->fDelayOptLut )
            pCut->Delay = If_CutLutBalanceEval( p, pCut );
        else if( p->pPars->nGateSize > 0 )
            pCut->Delay = If_CutDelaySop( p, pCut );
        else
            pCut->Delay = If_CutDelay( p, pObj, pCut );
        assert( pCut->Delay != -1 );
//        assert( pCut->Delay <= pObj->Required + p->fEpsilon );
        if ( pCut->Delay > pObj->Required + 2*p->fEpsilon )
            Abc_Print( 1, "If_ObjPerformMappingAnd(): Warning! Node with ID %d has delay (%f) exceeding the required times (%f).\n", 
                pObj->Id, pCut->Delay, pObj->Required + p->fEpsilon );
        pCut->Area = (Mode == 2)? If_CutAreaDerefed( p, pCut ) : If_CutAreaFlow( p, pCut );
        if ( p->pPars->fEdge )
            pCut->Edge = (Mode == 2)? If_CutEdgeDerefed( p, pCut ) : If_CutEdgeFlow( p, pCut );
        if ( p->pPars->fPower )
            pCut->Power = (Mode == 2)? If_CutPowerDerefed( p, pCut, pObj ) : If_CutPowerFlow( p, pCut, pObj );
        // save the best cut from the previous iteration
        if ( !fPreprocess || pCut->nLeaves <= 1 )
            If_CutCopy( p, pCutSet->ppCuts[pCutSet->nCuts++], pCut );
        if ( pCutSelFile && nCutSelSeen < IF_CUTSEL_MAX_SEEN )
        {
            CutSelCost[nCutSelSeen] = pCut->Cost;
            CutSelDelay[nCutSelSeen] = pCut->Delay;
            CutSelLeaves[nCutSelSeen] = pCut->nLeaves;
            nCutSelSeen++;
        }
    }

    /* PHASE 1 of the pre-sort: classify every fanin-cut pair by the leaf count of its
     * merged cut, WITHOUT costing it.  Bucket 0 holds the pairs whose merged cut needs no
     * decomposition (nLeaves <= nLutDecSize); bucket j holds those with nLutDecSize + j
     * leaves.  Nothing is inserted into the cut set here, so the free slot at
     * ppCuts[nCuts] serves as scratch for the merge. */
    nCutsF0 = pObj->pFanin0->pCutSet->nCuts;
    nCutsF1 = pObj->pFanin1->pCutSet->nCuts;
    fPreSort = p->pPars->fDecPreSort && p->pPars->fUserLutDec;
    /* (S) SOUNDNESS GATE -- ours, not theirs.  The early-exit argument is purely about the
     * DELAY key: no remaining wide cut can improve a full list that already achieves the
     * best arrival time this node could reach.  That is only true when the list is sorted on
     * delay first, i.e. p->SortMode == 0.  `if -a` makes even the first round area-sorted
     * (If_ManPerformMappingRound sets SortMode = 1 whenever pPars->fArea), and there a wide
     * cut that ties on delay can still win on area flow and would be silently dropped.  The
     * published mechanism has no such guard; L4b found it necessary. */
    fPreSortExit = fPreSort && fFirst && p->SortMode == 0 && !If_PreSortNoExit();
    TargetDelay = IF_MAX( If_ObjArrTime(pObj->pFanin0), If_ObjArrTime(pObj->pFanin1) );
    nDecBuckets = 1;
    iBucket = 0;
    iInBucket = 0;
    if ( fPreSort )
    {
        int b, iC0, iC1;
        nDecBuckets = p->pPars->nLutSize - p->pPars->nLutDecSize + 1;
        if ( nDecBuckets < 1 )
            nDecBuckets = 1;
        for ( b = 0; b < nDecBuckets; b++ )
            Vec_IntClear( If_DecSortBucket(p, b) );
        pCut = pCutSet->ppCuts[pCutSet->nCuts];
        for ( iC0 = 0; iC0 < nCutsF0; iC0++ )
        for ( iC1 = 0; iC1 < nCutsF1; iC1++ )
        {
            pCut0 = pObj->pFanin0->pCutSet->ppCuts[iC0];
            pCut1 = pObj->pFanin1->pCutSet->ppCuts[iC1];
            if ( If_WordCountOnes(pCut0->uSign | pCut1->uSign) > p->pPars->nLutSize )
                continue;
            pCut0R = pCut0;
            pCut1R = pCut1;
            fFunc0R = pCut0->iCutFunc ^ pCut0->fCompl ^ pObj->fCompl0;
            fFunc1R = pCut1->iCutFunc ^ pCut1->fCompl ^ pObj->fCompl1;
            if ( !p->pPars->fUseTtPerm || pCut0->nLeaves > pCut1->nLeaves || (pCut0->nLeaves == pCut1->nLeaves && fFunc0R > fFunc1R) )
            {
            }
            else
            {
                ABC_SWAP( If_Cut_t *, pCut0R, pCut1R );
                ABC_SWAP( int, fFunc0R, fFunc1R );
            }
            if ( p->pPars->fUseTtPerm )
            {
                if ( !If_CutMerge( p, pCut0R, pCut1R, pCut ) )
                    continue;
            }
            else
            {
                if ( !If_CutMergeOrdered( p, pCut0, pCut1, pCut ) )
                    continue;
            }
            b = (int)pCut->nLeaves - p->pPars->nLutDecSize;
            if ( b < 0 )
                b = 0;
            if ( b >= nDecBuckets )
                continue;
            Vec_IntPush( If_DecSortBucket(p, b), iC0 * nCutsF1 + iC1 );
        }
    }

    // generate cuts
    /* PHASE 2: walk the pairs narrow-first when the pre-sort is on, and in ABC's own order
     * when it is off.  The cursor below is the ONLY difference between the two paths -- the
     * costing body that follows is shared verbatim, so a `-j` off arm is matched to a `-j`
     * on arm by construction and cannot drift. */
    for ( ; ; )
    {
        if ( fPreSort )
        {
            /* (D3) The buckets are walked IN PLACE in ascending order.  The reference
             * implementation first concatenates them into bucket 0's array; the order
             * costed is the same, the copy is not made. */
            while ( iBucket < nDecBuckets && iInBucket >= Vec_IntSize(If_DecSortBucket(p, iBucket)) )
            {
                iBucket++;
                iInBucket = 0;
            }
            if ( iBucket >= nDecBuckets )
                break;
            iPair = Vec_IntEntry( If_DecSortBucket(p, iBucket), iInBucket++ );
        }
        else
        {
            if ( iInBucket >= nCutsF0 * nCutsF1 )
                break;
            iPair = iInBucket++;
        }
        i = iPair / nCutsF1;
        k = iPair % nCutsF1;
        pCut0 = pObj->pFanin0->pCutSet->ppCuts[i];
        pCut1 = pObj->pFanin1->pCutSet->ppCuts[k];
        // get the next free cut
        assert( pCutSet->nCuts <= pCutSet->nCutsMax );
        pCut = pCutSet->ppCuts[pCutSet->nCuts];
        // make sure K-feasible cut exists
        if ( If_WordCountOnes(pCut0->uSign | pCut1->uSign) > p->pPars->nLutSize )
            continue;

        pCut0R = pCut0;
        pCut1R = pCut1;
        fFunc0R = pCut0->iCutFunc ^ pCut0->fCompl ^ pObj->fCompl0;
        fFunc1R = pCut1->iCutFunc ^ pCut1->fCompl ^ pObj->fCompl1;
        if ( !p->pPars->fUseTtPerm || pCut0->nLeaves > pCut1->nLeaves || (pCut0->nLeaves == pCut1->nLeaves && fFunc0R > fFunc1R) )
        {
        }
        else
        {
            ABC_SWAP( If_Cut_t *, pCut0R, pCut1R );
            ABC_SWAP( int, fFunc0R, fFunc1R );
        }        

        // merge the cuts
        if ( p->pPars->fUseTtPerm )
        {
            if ( !If_CutMerge( p, pCut0R, pCut1R, pCut ) )
                continue;
        }
        else
        {
            if ( !If_CutMergeOrdered( p, pCut0, pCut1, pCut ) )
                continue;
        }
        /* Cuts wider than the decomposition LUT size are generated only in the very first
         * mapping pass; every later pass sees decomposable cuts only if one survived as the
         * node's incumbent best cut.  All of ACD's structural choice therefore happens once,
         * under a delay-first objective.  IF_LUTDEC_WIDE_ALL=1 lifts the restriction so the
         * area-flow and exact-area passes can also propose decompositions. */
        if ( p->pPars->fUserLutDec && !fFirst && (int)pCut->nLeaves > p->pPars->nLutDecSize
             && !If_LutDecWideAll(p) )
            continue;
        if ( fAcdSlackGated && (int)pCut->nLeaves > p->pPars->nLutDecSize )
            continue;
        if ( pObj->fSpec && pCut->nLeaves == (unsigned)p->pPars->nLutSize )
            continue;
        p->nCutsMerged++;
        p->nCutsTotal++;
        p->nDecMerges++;
        // check if this cut is contained in any of the available cuts
        if ( !p->pPars->fSkipCutFilter && If_CutFilter( pCutSet, pCut, fSave0 ) )
            continue;
        // check if the cut is a special AND-gate cut
        pCut->fAndCut = fUseAndCut && pCut->nLeaves == 2 && pCut->pLeaves[0] == pObj->pFanin0->Id && pCut->pLeaves[1] == pObj->pFanin1->Id;
        //assert( pCut->nLeaves != 2 || pCut->pLeaves[0] < pCut->pLeaves[1] );
        //assert( pCut->nLeaves != 2 || pObj->pFanin0->Id < pObj->pFanin1->Id );
        // compute the truth table
        pCut->iCutFunc = -1;
        pCut->fCompl = 0;
        if ( p->pPars->fTruth )
        {
//            int nShared = pCut0->nLeaves + pCut1->nLeaves - pCut->nLeaves;
            abctime clk = 0;
            if ( p->pPars->fVerbose )
                clk = Abc_Clock();
            if ( p->pPars->fUseTtPerm )
                fChange = If_CutComputeTruthPerm( p, pCut, pCut0R, pCut1R, fFunc0R, fFunc1R );
            else
                fChange = If_CutComputeTruth( p, pCut, pCut0, pCut1, pObj->fCompl0, pObj->fCompl1 );
            if ( p->pPars->fVerbose )
                p->timeCache[4] += Abc_Clock() - clk;
            if ( !p->pPars->fSkipCutFilter && fChange && If_CutFilter( pCutSet, pCut, fSave0 ) )
                continue;
            if ( p->pPars->fLut6Filter && pCut->nLeaves == 6 && !If_CutCheckTruth6(p, pCut) )
                continue;
            if ( p->pPars->fUseDsd )
            {
                extern void If_ManCacheRecord( If_Man_t * p, int iDsd0, int iDsd1, int nShared, int iDsd );
                int truthId = Abc_Lit2Var(pCut->iCutFunc);
                if ( truthId >= Vec_IntSize(p->vTtDsds[pCut->nLeaves]) || Vec_IntEntry(p->vTtDsds[pCut->nLeaves], truthId) == -1 )
                {
                    while ( truthId >= Vec_IntSize(p->vTtDsds[pCut->nLeaves]) )
                    {
                        Vec_IntPush( p->vTtDsds[pCut->nLeaves], -1 );
                        for ( v = 0; v < Abc_MaxInt(6, pCut->nLeaves); v++ )
                            Vec_StrPush( p->vTtPerms[pCut->nLeaves], IF_BIG_CHAR );
                    }
                    iCutDsd = If_DsdManCompute( p->pIfDsdMan, If_CutTruthWR(p, pCut), pCut->nLeaves, (unsigned char *)If_CutDsdPerm(p, pCut), p->pPars->pLutStruct );
                    Vec_IntWriteEntry( p->vTtDsds[pCut->nLeaves], truthId, iCutDsd );
                }
                assert( If_DsdManSuppSize(p->pIfDsdMan, If_CutDsdLit(p, pCut)) == (int)pCut->nLeaves );
                //If_ManCacheRecord( p, If_CutDsdLit(p, pCut0), If_CutDsdLit(p, pCut1), nShared, If_CutDsdLit(p, pCut) );
            }
            // run user functions
            pCut->fUseless = 0;
            if ( p->pPars->pFuncCell || p->pPars->pFuncCell2 )
            {
                assert( p->pPars->fUseTtPerm == 0 );
                assert( pCut->nLimit >= 4 && pCut->nLimit <= 16 );
                pCut->Config = 0;
                if ( p->pPars->fUseDsd )
                    pCut->fUseless = If_DsdManCheckDec( p->pIfDsdMan, If_CutDsdLit(p, pCut) );
                else if ( p->pPars->pFuncCell2 )
                    pCut->fUseless = !p->pPars->pFuncCell2( p, (word *)If_CutTruthW(p, pCut), pCut->nLeaves, NULL, NULL );
                else
                {
                    int iLeaf;
                    // Expose current cut context for user callbacks.
                    p->pCutObjCur = pObj;
                    p->pCutCur = pCut;
                    p->nCutLeavesCur = pCut->nLeaves;
                    for ( iLeaf = 0; iLeaf < p->nCutLeavesCur; iLeaf++ )
                    {
                        If_Obj_t * pLeaf = If_CutLeaf( p, pCut, iLeaf );
                        if ( p->pPars->fEnableCheck07 && p->pPars->pCellLib && pCut->nLeaves > 1 )
                        {
                            If_Cut_t * pBestCut = If_ObjCutBest( pLeaf );
                            assert( pBestCut != NULL );
                            assert( pBestCut->fUseless == 0 );
                        }
                        p->pCutLeavesCur[iLeaf] = pLeaf->Id;
                        p->pCutLeafArrCur[iLeaf] = If_ObjArrTime( pLeaf );
                    }
                    pCut->fUseless = !p->pPars->pFuncCell( p, If_CutTruth(p, pCut), Abc_MaxInt(6, pCut->nLeaves), pCut->nLeaves, p->pPars->pLutStruct );
                }
                p->nCutsUselessAll += pCut->fUseless;
                p->nCutsUseless[pCut->nLeaves] += pCut->fUseless;
                p->nCutsCountAll++;
                p->nCutsCount[pCut->nLeaves]++;
                // skip 5-input cuts, which cannot be decomposed
                if ( (p->pPars->fEnableCheck75 || p->pPars->fEnableCheck75u) && pCut->nLeaves == 5 && pCut->nLimit == 5 )
                {
                    extern int If_CluCheckDecInAny( word t, int nVars );
                    extern int If_CluCheckDecOut( word t, int nVars );
                    unsigned TruthU = *If_CutTruth(p, pCut);
                    word Truth = (((word)TruthU << 32) | (word)TruthU);
                    p->nCuts5++;
                    if ( If_CluCheckDecInAny( Truth, 5 ) )
                        p->nCuts5a++;
                    else
                        continue;
                }
                else if ( p->pPars->fVerbose && pCut->nLeaves == 5 )
                {
                    extern int If_CluCheckDecInAny( word t, int nVars );
                    extern int If_CluCheckDecOut( word t, int nVars );
                    unsigned TruthU = *If_CutTruth(p, pCut);
                    word Truth = (((word)TruthU << 32) | (word)TruthU);
                    p->nCuts5++;
                    if ( If_CluCheckDecInAny( Truth, 5 ) || If_CluCheckDecOut( Truth, 5 ) )
                        p->nCuts5a++;
                }
            }
            else if ( p->pPars->fUseDsdTune )
            {
                pCut->fUseless = If_DsdManReadMark( p->pIfDsdMan, If_CutDsdLit(p, pCut) );
                p->nCutsUselessAll += pCut->fUseless;
                p->nCutsUseless[pCut->nLeaves] += pCut->fUseless;
                p->nCutsCountAll++;
                p->nCutsCount[pCut->nLeaves]++;
            }
            else if ( p->pPars->fUse34Spec )
            {
                assert( pCut->nLeaves <= 4 );
                if ( pCut->nLeaves == 4 && !Abc_Tt4Check( (int)(0xFFFF & *If_CutTruth(p, pCut)) ) )
                    pCut->fUseless = 1;
            }
            else 
            {
                if ( p->pPars->fUseAndVars )
                {
                    int iDecMask = -1, truthId = Abc_Lit2Var(pCut->iCutFunc);
                    assert( p->pPars->nLutSize <= 13 );
                    if ( truthId >= Vec_IntSize(p->vTtDecs[pCut->nLeaves]) || Vec_IntEntry(p->vTtDecs[pCut->nLeaves], truthId) == -1 )
                    {
                        while ( truthId >= Vec_IntSize(p->vTtDecs[pCut->nLeaves]) )
                            Vec_IntPush( p->vTtDecs[pCut->nLeaves], -1 );
                        if ( (int)pCut->nLeaves > p->pPars->nLutSize / 2 && (int)pCut->nLeaves <= 2 * (p->pPars->nLutSize / 2) )
                            iDecMask = Abc_TtProcessBiDec( If_CutTruthWR(p, pCut), (int)pCut->nLeaves, p->pPars->nLutSize / 2 );
                        else
                            iDecMask = 0;
                        Vec_IntWriteEntry( p->vTtDecs[pCut->nLeaves], truthId, iDecMask );
                    }
                    iDecMask = Vec_IntEntry(p->vTtDecs[pCut->nLeaves], truthId);
                    assert( iDecMask >= 0 );
                    pCut->fUseless = (int)(iDecMask == 0 && (int)pCut->nLeaves > p->pPars->nLutSize / 2);
                    p->nCutsUselessAll += pCut->fUseless;
                    p->nCutsUseless[pCut->nLeaves] += pCut->fUseless;
                    p->nCutsCountAll++;
                    p->nCutsCount[pCut->nLeaves]++;
                }
                if ( p->pPars->fUseCofVars && (!p->pPars->fUseAndVars || pCut->fUseless) )
                {
                    int iCofVar = -1, truthId = Abc_Lit2Var(pCut->iCutFunc);
                    if ( truthId >= Vec_StrSize(p->vTtVars[pCut->nLeaves]) || Vec_StrEntry(p->vTtVars[pCut->nLeaves], truthId) == (char)-1 )
                    {
                        while ( truthId >= Vec_StrSize(p->vTtVars[pCut->nLeaves]) )
                            Vec_StrPush( p->vTtVars[pCut->nLeaves], (char)-1 );
                        iCofVar = Abc_TtCheckCondDep( If_CutTruthWR(p, pCut), pCut->nLeaves, p->pPars->nLutSize / 2 );
                        Vec_StrWriteEntry( p->vTtVars[pCut->nLeaves], truthId, (char)iCofVar );
                    }
                    iCofVar = Vec_StrEntry(p->vTtVars[pCut->nLeaves], truthId);
                    assert( iCofVar >= 0 && iCofVar <= (int)pCut->nLeaves );
                    pCut->fUseless = (int)(iCofVar == (int)pCut->nLeaves && pCut->nLeaves > 0);
                    p->nCutsUselessAll += pCut->fUseless;
                    p->nCutsUseless[pCut->nLeaves] += pCut->fUseless;
                    p->nCutsCountAll++;
                    p->nCutsCount[pCut->nLeaves]++;
                }
            }
        }
        
        // compute the application-specific cost and depth
        pCut->fUser = (p->pPars->pFuncCost != NULL);
        pCut->Cost = p->pPars->pFuncCost? p->pPars->pFuncCost(p, pCut) : 0;
        if ( pCut->Cost == IF_COST_MAX )
            continue;
        // check if the cut satisfies the required times
        if ( p->pPars->fDelayOpt )
            pCut->Delay = If_CutSopBalanceEval( p, pCut, NULL );
        else if ( p->pPars->fDsdBalance )
            pCut->Delay = If_CutDsdBalanceEval( p, pCut, NULL );
        else if ( p->pPars->fEnableCheck07 && p->pPars->pCellLib )
        {
            int iLeaf, Intrinsic[IF_MAX_LUTSIZE];
            float Delay = -IF_FLOAT_LARGE;
            if ( pCut->nLeaves == 0 )
            {
                pCut->Delay = 0.0;
                pCut->fUseless = 0;
                goto IfMapCutEvalDone;
            }
            if ( pCut->nLeaves == 1 )
            {
                pLeaf = If_ManObj( p, pCut->pLeaves[0] );
                pCut->Delay = If_ObjArrTime( pLeaf );
                pCut->fUseless = 0;
                goto IfMapCutEvalDone;
            }
            assert( pCut->fUseless || pCut->Config != 0 );
            if ( pCut->fUseless )
                pCut->Delay = IF_FLOAT_LARGE;
            else
            {
                If_CutComputeIntrinsicJ( p, pCut->Config, pCut->nLeaves, Intrinsic );
                If_CutForEachLeaf( p, pCut, pLeaf, iLeaf )
                    Delay = IF_MAX( Delay, If_ObjArrTime(pLeaf) + (float)Intrinsic[iLeaf] );
                pCut->Delay = Delay;
            }
IfMapCutEvalDone:
            ;
        }
        else if ( p->pPars->fUserRecLib )
            pCut->Delay = If_CutDelayRecCost3( p, pCut, pObj );
        else if ( p->pPars->fUserLutDec )
        {
            if ( (int)pCut->nLeaves > p->pPars->nLutDecSize )
                p->nDecEvals++;
            pCut->Delay = If_LutDecEval( p, pCut, pObj, Mode == 0, fFirst );
            pCut->fUseless = pCut->Delay == ABC_INFINITY;
        }
        else if ( p->pPars->fUserLut2D )
        {
            pCut->Delay = If_Lut2DecEval( p, pCut, pObj, Mode == 0, fFirst );
            pCut->fUseless = pCut->Delay == ABC_INFINITY;
        }
        else if ( p->pPars->fUserSesLib )
        {
            int Cost = 0;
            pCut->fUser = 1;
            pCut->Delay = (float)Abc_ExactDelayCost( If_CutTruthW(p, pCut), If_CutLeaveNum(pCut), If_CutArrTimeProfile(p, pCut), If_CutPerm(pCut), &Cost, If_ManCutAigDelay(p, pObj, pCut) ); 
            if ( Cost == ABC_INFINITY )
            {
                for ( v = 0; v < If_CutLeaveNum(pCut); v++ )
                    If_CutPerm(pCut)[v] = IF_BIG_CHAR;
                pCut->Cost = IF_COST_MAX;
                pCut->fUseless = 1;
            }
        }
        else if ( p->pPars->fDelayOptLut )
            pCut->Delay = If_CutLutBalanceEval( p, pCut );
        else if( p->pPars->nGateSize > 0 )
            pCut->Delay = If_CutDelaySop( p, pCut );
        else 
            pCut->Delay = If_CutDelay( p, pObj, pCut );
        if ( pCut->Delay == -1 )
            continue;
        if ( Mode && pCut->Delay > pObj->Required + p->fEpsilon && pCutSet->nCuts > 0 )
            continue;
        // compute area of the cut (this area may depend on the application specific cost)
        pCut->Area = (Mode == 2)? If_CutAreaDerefed( p, pCut ) : If_CutAreaFlow( p, pCut );
        if ( p->pPars->fEdge )
            pCut->Edge = (Mode == 2)? If_CutEdgeDerefed( p, pCut ) : If_CutEdgeFlow( p, pCut );
        if ( p->pPars->fPower )
            pCut->Power = (Mode == 2)? If_CutPowerDerefed( p, pCut, pObj ) : If_CutPowerFlow( p, pCut, pObj );
//        pCut->AveRefs = (Mode == 0)? (float)0.0 : If_CutAverageRefs( p, pCut );
        if ( pCutSelFile && nCutSelSeen < IF_CUTSEL_MAX_SEEN )
        {
            CutSelCost[nCutSelSeen] = pCut->Cost;
            CutSelDelay[nCutSelSeen] = pCut->Delay;
            CutSelLeaves[nCutSelSeen] = pCut->nLeaves;
            nCutSelSeen++;
        }
        // insert the cut into storage
        If_CutSort( p, pCutSet, pCut );
//        If_CutTraverse( p, pObj, pCut );
        /* THE DELAY-BOUNDED EARLY EXIT (Flothow & Hochberger, ARC 2026).  TargetDelay is the
         * best arrival time this node could possibly achieve -- a decomposition can at best
         * absorb the node into the free set of a composition LUT, so it cannot beat the
         * later of its two fanins' arrivals.  Once (a) every non-decomposable cut has been
         * costed (iBucket > 0), (b) the priority list is full, and (c) even the WORST cut in
         * it already achieves TargetDelay, no remaining wide cut can improve the list on the
         * delay key, so the rest of the ACD calls are skipped.
         * (D2) The gate is written out explicitly (fFirst and SortMode == 0, folded into
         * fPreSortExit above) rather than inferred from a round counter. */
        if ( fPreSortExit && iBucket > 0 && pCutSet->nCuts == pCutSet->nCutsMax
             && pCutSet->ppCuts[pCutSet->nCuts - 1]->Delay <= TargetDelay + p->fEpsilon )
        {
            p->nDecExits++;
            break;
        }
    } 
    assert( pCutSet->nCuts > 0 );
//    If_CutVerifyCuts( pCutSet, !p->pPars->fUseTtPerm );

    // cut-selection instrumentation: kept cut versus the cheapest decomposition available
    if ( pCutSelFile && pCutSet->nCuts > 0 && pCutSet->ppCuts[0]->nLeaves > 1 )
    {
        If_Cut_t * pKeep = pCutSet->ppCuts[0];
        unsigned MinAny = IF_COST_MAX, MinFree = IF_COST_MAX;
        float DelayMinAny = 0;
        int LeavesMinFree = 0, s;
        for ( s = 0; s < nCutSelSeen; s++ )
        {
            if ( CutSelLeaves[s] <= 1 || CutSelCost[s] >= IF_COST_MAX )
                continue;
            if ( CutSelCost[s] < MinAny )
                MinAny = CutSelCost[s], DelayMinAny = CutSelDelay[s];
            if ( CutSelDelay[s] <= pKeep->Delay + p->fEpsilon && CutSelCost[s] < MinFree )
                MinFree = CutSelCost[s], LeavesMinFree = CutSelLeaves[s];
        }
        fprintf( pCutSelFile, "%d,%d,%d,%d,%d,%d,%.1f,%u,%.3f,%d,%d,%u,%.1f,%u,%d\n",
            If_CutSelPass, Mode, p->SortMode, pObj->Id, pObj->nRefs,
            (int)pKeep->nLeaves, pKeep->Delay,
            pKeep->Cost, pKeep->Area, pCutSet->nCuts, nCutSelSeen,
            MinAny, DelayMinAny, MinFree, LeavesMinFree );
    }
    // update the best cut
    if ( !fPreprocess || pCutSet->ppCuts[0]->Delay <= pObj->Required + p->fEpsilon )
    {
        If_CutCopy( p, If_ObjCutBest(pObj), pCutSet->ppCuts[0] );
        if ( p->pPars->fUserRecLib || p->pPars->fUserSesLib )
            assert(If_ObjCutBest(pObj)->Cost < IF_COST_MAX && If_ObjCutBest(pObj)->Delay < ABC_INFINITY);
    }
    if ( p->vCuts ) {
        extern void If_ManDumpCutsAndCost( If_Man_t * p, If_Obj_t * pObj, Vec_Int_t * vCuts, Vec_Int_t * vCutCosts );
        If_ManDumpCutsAndCost( p, pObj, p->vCuts, p->vCutCosts );
    }
    // add the trivial cut to the set
    if ( !pObj->fSkipCut && If_ObjCutBest(pObj)->nLeaves > 1 )
    {
        If_ManSetupCutTriv( p, pCutSet->ppCuts[pCutSet->nCuts++], pObj->Id );
        assert( pCutSet->nCuts <= pCutSet->nCutsMax+1 );
    }
//    if ( If_ObjCutBest(pObj)->nLeaves == 0 )
//        p->nBestCutSmall[0]++;
//    else if ( If_ObjCutBest(pObj)->nLeaves == 1 )
//        p->nBestCutSmall[1]++;

    // ref the selected cut
    if ( Mode && pObj->nRefs > 0 )
        If_CutAreaRef( p, If_ObjCutBest(pObj) );
    if ( If_ObjCutBest(pObj)->fUseless )
        Abc_Print( 1, "The best cut is useless.  Please increase the number of cuts used by the mapper, for example: \"&if -C 32\"\n" );
    // call the user specified function for each cut
    if ( p->pPars->pFuncUser )
        If_ObjForEachCut( pObj, pCut, i )
            p->pPars->pFuncUser( p, pObj, pCut );
    // free the cuts
    If_ManDerefNodeCutSet( p, pObj );
}

/**Function*************************************************************

  Synopsis    [Finds the best cut for the choice node.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
void If_ObjPerformMappingChoice( If_Man_t * p, If_Obj_t * pObj, int Mode, int fPreprocess )
{
    If_Set_t * pCutSet;
    If_Obj_t * pTemp;
    If_Cut_t * pCutTemp, * pCut;
    int i, fSave0 = p->pPars->fDelayOpt || p->pPars->fDelayOptLut || p->pPars->fDsdBalance || p->pPars->fUserRecLib || p->pPars->fUserSesLib || p->pPars->fUse34Spec || p->pPars->fUserLutDec || p->pPars->fUserLut2D || p->pPars->fEnableCheck07;
    assert( pObj->pEquiv != NULL );

    // prepare
    if ( Mode && pObj->nRefs > 0 )
        If_CutAreaDeref( p, If_ObjCutBest(pObj) );

    // remove elementary cuts
    for ( pTemp = pObj; pTemp; pTemp = pTemp->pEquiv )
        if ( pTemp != pObj || pTemp->pCutSet->nCuts > 1 )
            pTemp->pCutSet->nCuts--;

    // update the cutset of the node
    pCutSet = pObj->pCutSet;

    // generate cuts
    for ( pTemp = pObj->pEquiv; pTemp; pTemp = pTemp->pEquiv )
    {
        if ( pTemp->pCutSet->nCuts == 0 )
            continue;
        // go through the cuts of this node
        If_ObjForEachCut( pTemp, pCutTemp, i )
        {
            if ( pCutTemp->fUseless )
                continue;
            // get the next free cut
            assert( pCutSet->nCuts <= pCutSet->nCutsMax );
            pCut = pCutSet->ppCuts[pCutSet->nCuts];
            // copy the cut into storage
            If_CutCopy( p, pCut, pCutTemp );
            // check if this cut is contained in any of the available cuts
            if ( If_CutFilter( pCutSet, pCut, fSave0 ) )
                continue;
            // check if the cut satisfies the required times
//            assert( pCut->Delay == If_CutDelay( p, pTemp, pCut ) );
            if ( Mode && pCut->Delay > pObj->Required + p->fEpsilon && pCutSet->nCuts > 0 )
                continue;
            // set the phase attribute
            pCut->fCompl = pObj->fPhase ^ pTemp->fPhase;
            // compute area of the cut (this area may depend on the application specific cost)
            pCut->Area = (Mode == 2)? If_CutAreaDerefed( p, pCut ) : If_CutAreaFlow( p, pCut );
            if ( p->pPars->fEdge )
                pCut->Edge = (Mode == 2)? If_CutEdgeDerefed( p, pCut ) : If_CutEdgeFlow( p, pCut );
            if ( p->pPars->fPower )
                pCut->Power = (Mode == 2)? If_CutPowerDerefed( p, pCut, pObj ) : If_CutPowerFlow( p, pCut, pObj );
//            pCut->AveRefs = (Mode == 0)? (float)0.0 : If_CutAverageRefs( p, pCut );
            // insert the cut into storage
            If_CutSort( p, pCutSet, pCut );
        }
    } 
    assert( pCutSet->nCuts > 0 );

    // update the best cut
    if ( !fPreprocess || pCutSet->ppCuts[0]->Delay <= pObj->Required + p->fEpsilon )
        If_CutCopy( p, If_ObjCutBest(pObj), pCutSet->ppCuts[0] );
    // add the trivial cut to the set
    if ( !pObj->fSkipCut && If_ObjCutBest(pObj)->nLeaves > 1 )
    {
        If_ManSetupCutTriv( p, pCutSet->ppCuts[pCutSet->nCuts++], pObj->Id );
        assert( pCutSet->nCuts <= pCutSet->nCutsMax+1 );
    }

    // ref the selected cut
    if ( Mode && pObj->nRefs > 0 )
        If_CutAreaRef( p, If_ObjCutBest(pObj) );
    // free the cuts
    If_ManDerefChoiceCutSet( p, pObj );
}

/**Function*************************************************************

  Synopsis    [Performs one mapping pass over all nodes.]

  Description []
               
  SideEffects []

  SeeAlso     []

***********************************************************************/
int If_ManPerformMappingRound( If_Man_t * p, int nCutsUsed, int Mode, int fPreprocess, int fFirst, char * pLabel )
{
    ProgressBar * pProgress = NULL;
    If_Obj_t * pObj;
    int i;
    abctime clk = Abc_Clock();
    float arrTime;
    assert( Mode >= 0 && Mode <= 2 );
    If_CutSelPass++;
    p->nBestCutSmall[0] = p->nBestCutSmall[1] = 0;
    // set the sorting function
    if ( Mode || p->pPars->fArea ) // area
        p->SortMode = 1;
    else if ( p->pPars->fFancy )
        p->SortMode = 2;
    else
        p->SortMode = 0;
    // set the cut number
    p->nCutsUsed   = nCutsUsed;
    p->nCutsMerged = 0;
    p->nDecMerges  = 0;
    p->nDecEvals   = 0;
    p->nDecExits   = 0;
    // make sure the visit counters are all zero
    If_ManForEachNode( p, pObj, i )
        assert( pObj->nVisits == pObj->nVisitsCopy );
    // map the internal nodes
    if ( p->pManTim != NULL )
    {
        Tim_ManIncrementTravId( p->pManTim );
        If_ManForEachObj( p, pObj, i )
        {
            if ( If_ObjIsAnd(pObj) )
            {
                If_ObjPerformMappingAnd( p, pObj, Mode, fPreprocess, fFirst );
                if ( pObj->fRepr )
                    If_ObjPerformMappingChoice( p, pObj, Mode, fPreprocess );
            }
            else if ( If_ObjIsCi(pObj) )
            {
//Abc_Print( 1, "processing CI %d\n", pObj->Id );
                arrTime = Tim_ManGetCiArrival( p->pManTim, pObj->IdPio );
                If_ObjSetArrTime( pObj, arrTime );
            }
            else if ( If_ObjIsCo(pObj) )
            {
                arrTime = If_ObjArrTime( If_ObjFanin0(pObj) );
                Tim_ManSetCoArrival( p->pManTim, pObj->IdPio, arrTime );
            }
            else if ( If_ObjIsConst1(pObj) )
            {
                arrTime = -IF_INFINITY;
                If_ObjSetArrTime( pObj, arrTime );
            }
            else
                assert( 0 );
        }
//        Tim_ManPrint( p->pManTim );
    }
    else
    {
        pProgress = Extra_ProgressBarStart( stdout, If_ManObjNum(p) );
        If_ManForEachNode( p, pObj, i )
        {
            Extra_ProgressBarUpdate( pProgress, i, pLabel );
            If_ObjPerformMappingAnd( p, pObj, Mode, fPreprocess, fFirst );
            if ( pObj->fRepr )
                If_ObjPerformMappingChoice( p, pObj, Mode, fPreprocess );
        }
    }
    Extra_ProgressBarStop( pProgress );
    // make sure the visit counters are all zero
    If_ManForEachNode( p, pObj, i )
        assert( pObj->nVisits == 0 );
    /* IF_DECSTATS=1: one line per mapping round on stderr -- merges, the decomposition
     * evaluations that survived the pre-sort, and the nodes on which the early exit fired.
     * It only prints; it cannot change the netlist. */
    if ( If_DecStatsOn() && p->pPars->fUserLutDec )
        fprintf( stderr, "DECSTATS pass=%d mode=%d sortmode=%d first=%d presort=%d merges=%d decevals=%d exits=%d\n",
            If_CutSelPass, Mode, p->SortMode, fFirst, p->pPars->fDecPreSort,
            p->nDecMerges, p->nDecEvals, p->nDecExits );
    // compute required times and stats
    If_ManComputeRequired( p );
//    Tim_ManPrint( p->pManTim );
    if ( p->pPars->fVerbose )
    {
        char Symb = fPreprocess? 'P' : ((Mode == 0)? 'D' : ((Mode == 1)? 'F' : 'A'));
        Abc_Print( 1, "%c:  Del = %7.2f.  Ar = %9.1f.  Edge = %8d.  ", 
            Symb, p->RequiredGlo, p->AreaGlo, p->nNets );
        if ( p->dPower )
        Abc_Print( 1, "Switch = %7.2f.  ", p->dPower );
        Abc_Print( 1, "Cut = %8d.  ", p->nCutsMerged );
        Abc_PrintTime( 1, "T", Abc_Clock() - clk );
//    Abc_Print( 1, "Max number of cuts = %d. Average number of cuts = %5.2f.\n", 
//        p->nCutsMax, 1.0 * p->nCutsMerged / If_ManAndNum(p) );
    }
    return 1;
}


////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
