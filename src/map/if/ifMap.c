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
                                "mincost_any,delay_mincost_any,mincost_nopenalty,nleaves_mincost_nopenalty,"
                                "nwide,nwidefail,nwidert,nwideset,mincost_wide,maxcost_wide,required\n" );
        }
        else
            State = 0;
    }
    return State == 1 ? pFile : NULL;
}

/* ------------------------------------------------------------------------- *
 * Eviction attribution (agentic-synthesis, BACKLOG P1b).                      *
 *                                                                            *
 * The supply measurement (BACKLOG P1) established that pass 1 generates many  *
 * decomposable cuts per node and that on 14-66% of those nodes not one        *
 * survives the bounded priority list.  It did not establish WHAT discards     *
 * them: the attribution to the sharing-blind leaf-count key was inference     *
 * from reading the comparator, not measurement.                               *
 *                                                                            *
 * IF_EVICT_STATS names a CSV file.  For every (pass, node) at which the       *
 * generator produced at least one feasible decomposable cut, one record is    *
 * written giving, for the BEST such cut under the pass's own ranking:         *
 *                                                                            *
 *   key_rank0   the first comparison key on which it loses to the cut the     *
 *               mapper actually keeps (ppCuts[0]) -- the operative loss,      *
 *               because only ppCuts[0] survives the pass;                     *
 *   key_marg    the first key on which it loses to the WORST cut still in the *
 *               list -- the loss the P1 headline number counts;               *
 *   cf_*        whether it would have won each of those comparisons under the *
 *               noleaf / perlut / discount ranking rules;                     *
 *   arearatio   its area flow over ppCuts[0]'s, which is the quantity from    *
 *               which the discount rule's tau has to be chosen.               *
 *                                                                            *
 * Every comparison is made by If_ManSortCompareKeys -- the same function the  *
 * live sort calls -- so the attribution cannot drift from the ranking it is   *
 * attributing to.  Inert unless the variable is set.                          *
 * ------------------------------------------------------------------------- */
static FILE * If_EvictStatsFile()
{
    static FILE * pFile = NULL;
    static int State = -1;
    if ( State < 0 )
    {
        const char * pName = getenv( "IF_EVICT_STATS" );
        if ( pName != NULL && pName[0] != '\0' )
        {
            pFile = fopen( pName, "a" );
            State = (pFile != NULL);
            if ( State )
                fprintf( pFile, "#pass,mode,sortmode,objid,ncuts,nwide,nwidefail,nwidefilt,nwidert,"
                                "nwidebad,nwideset,keepwide,keepcost,keepleaves,bestcost,bestleaves,"
                                "key_rank0,key_marg,cf_noleaf_r0,cf_perlut_r0,cf_disc_r0,"
                                "cf_noleaf_m,cf_perlut_m,cf_disc_m,arearatio_r0,delaygap_r0,"
                                "cf_nocost_r0,cf_nocost_m,keeparea,bestarea\n" );
        }
        else
            State = 0;
    }
    return State == 1 ? pFile : NULL;
}

/* ------------------------------------------------------------------------- *
 * Multi-exposure decomposition mapping (agentic-synthesis, BACKLOG P1).       *
 *                                                                            *
 * ABC's cut generator emits cuts wider than the decomposition LUT size -- the *
 * only cuts that reach the Ashenhurst-Curtis decomposer -- in mapping pass 1  *
 * and nowhere else (see the guard in If_ObjPerformMappingAnd).  Within pass 1 *
 * those cuts are then ranked against ordinary k-LUT cuts by a delay-first     *
 * criterion and most of them are evicted from the bounded priority list.  The *
 * decomposer is therefore consulted once per node, in the pass whose          *
 * objective is delay and whose area estimate is the crudest of the schedule,  *
 * and the five area-recovery passes that follow can only delete a             *
 * decomposition, never improve one.                                           *
 *                                                                            *
 * The reserve is a bounded per-node store, filled at GENERATION time in pass  *
 * 1 -- so decomposable cuts never compete with ordinary cuts for a priority   *
 * slot -- and re-injected into the cut set of every later pass, where each    *
 * retained cut is re-exposed to the decomposer and re-costed under that       *
 * pass's own criterion.  Retention offers; the current pass's sort decides.   *
 *                                                                            *
 *   IF_DEC_RESERVE=r        r reserve slots per node (0 or unset: mechanism   *
 *                           off, and the mapper is line-for-line the stock    *
 *                           algorithm -- which is what makes the control arm  *
 *                           matched by construction).                         *
 *   IF_DEC_RESERVE_MODE=m   reserve ranking criterion:                        *
 *                             0  ACD cost, then area flow, then leaf count    *
 *                                (area-first: a criterion pass 1 does NOT     *
 *                                apply first, which is the point)             *
 *                             1  as 0, but at most one cut per leaf set       *
 *                                (diverse reserve)                            *
 *                             2  arrival time, then ACD cost (delay-first:    *
 *                                the mechanism-internal control -- pass 1     *
 *                                already ranks this way, so the reserve       *
 *                                mostly re-offers what pass 1 kept)           *
 *   IF_DEC_RESERVE_STATS=1  print reserve statistics at the end of mapping.   *
 * ------------------------------------------------------------------------- */
static int If_DecReserveNum()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_DEC_RESERVE" );
        Cached = ( pName != NULL && pName[0] != '\0' ) ? atoi(pName) : 0;
        if ( Cached < 0 ) Cached = 0;
        if ( Cached > 64 ) Cached = 64;
    }
    return Cached;
}
static int If_DecReserveMode()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_DEC_RESERVE_MODE" );
        Cached = ( pName != NULL && pName[0] != '\0' ) ? atoi(pName) : 0;
    }
    return Cached;
}
static int If_DecReserveStats()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_DEC_RESERVE_STATS" );
        Cached = ( pName != NULL && pName[0] != '\0' && atoi(pName) != 0 );
    }
    return Cached;
}

static inline If_Cut_t * If_ObjDecResCut( If_Man_t * p, int Id, int i )
{
    return (If_Cut_t *)( p->pDecResMem + ((size_t)Id * p->nDecRes + i) * p->nCutBytes );
}

void If_ManDecResAlloc( If_Man_t * p )
{
    p->nDecRes     = If_DecReserveNum();
    p->nDecResMode = If_DecReserveMode();
    if ( p->nDecRes == 0 || !p->pPars->fUserLutDec )
    {
        p->nDecRes = 0;
        return;
    }
    p->nDecResObjs = If_ManObjNum( p );
    p->pDecResMem  = ABC_CALLOC( char, (size_t)p->nDecResObjs * p->nDecRes * p->nCutBytes );
    p->pDecResNum  = ABC_CALLOC( unsigned char, p->nDecResObjs );
}

void If_ManDecResFree( If_Man_t * p )
{
    if ( If_DecReserveStats() && p->nDecRes > 0 )
        Abc_Print( 1, "Decomposition reserve: slots/node %d  mode %d  offered %d  kept %d  "
                      "re-injected %d  became-best %d\n",
                   p->nDecRes, p->nDecResMode, p->nDecResOffer, p->nDecResKeep,
                   p->nDecResInject, p->nDecResUsed );
    ABC_FREE( p->pDecResMem );
    ABC_FREE( p->pDecResNum );
    p->pDecResMem = NULL;
    p->pDecResNum = NULL;
    p->nDecResObjs = 0;
}

/* Strict ordering on reserve candidates: 1 if pNew ranks ahead of pOld. */
static int If_DecResBetter( If_Man_t * p, If_Cut_t * pNew, If_Cut_t * pOld )
{
    if ( p->nDecResMode == 2 )
    {
        if ( pNew->Delay < pOld->Delay - p->fEpsilon ) return 1;
        if ( pNew->Delay > pOld->Delay + p->fEpsilon ) return 0;
        if ( pNew->Cost != pOld->Cost )                return (int)( pNew->Cost < pOld->Cost );
        return (int)( pNew->Area < pOld->Area - p->fEpsilon );
    }
    if ( pNew->Cost != pOld->Cost )                    return (int)( pNew->Cost < pOld->Cost );
    if ( pNew->Area < pOld->Area - p->fEpsilon )       return 1;
    if ( pNew->Area > pOld->Area + p->fEpsilon )       return 0;
    return (int)( pNew->nLeaves < pOld->nLeaves );
}

/* Offer a freshly evaluated decomposable cut to the node's reserve, which is kept sorted
 * best-first so that eviction is always of the last entry. */
static void If_ObjDecResOffer( If_Man_t * p, If_Obj_t * pObj, If_Cut_t * pCut )
{
    int Id = pObj->Id, n, i, pos;
    If_Cut_t * pSlot;
    if ( Id >= p->nDecResObjs )
        return;
    p->nDecResOffer++;
    n = (int)p->pDecResNum[Id];
    if ( p->nDecResMode == 1 )
    {
        /* diverse reserve: at most one cut per leaf set */
        for ( i = 0; i < n; i++ )
        {
            pSlot = If_ObjDecResCut( p, Id, i );
            if ( pSlot->uSign != pCut->uSign || pSlot->nLeaves != pCut->nLeaves )
                continue;
            if ( memcmp( pSlot->pLeaves, pCut->pLeaves, sizeof(int) * pCut->nLeaves ) )
                continue;
            if ( If_DecResBetter( p, pCut, pSlot ) )
                If_CutCopy( p, pSlot, pCut );
            return;
        }
    }
    if ( n == p->nDecRes && !If_DecResBetter( p, pCut, If_ObjDecResCut( p, Id, n - 1 ) ) )
        return;
    /* insertion sort into a list of at most nDecRes entries */
    pos = ( n < p->nDecRes ) ? n : n - 1;
    while ( pos > 0 && If_DecResBetter( p, pCut, If_ObjDecResCut( p, Id, pos - 1 ) ) )
    {
        If_CutCopy( p, If_ObjDecResCut( p, Id, pos ), If_ObjDecResCut( p, Id, pos - 1 ) );
        pos--;
    }
    If_CutCopy( p, If_ObjDecResCut( p, Id, pos ), pCut );
    if ( n < p->nDecRes )
        p->pDecResNum[Id] = (unsigned char)( n + 1 );
    p->nDecResKeep++;
}

/* Allow cuts wider than nLutDecSize to be generated in every mapping pass, not just the
 * first one.  See the use site in If_ObjPerformMappingAnd. */
static int If_LutDecWideAll()
{
    static int Cached = -1;
    if ( Cached < 0 )
    {
        const char * pName = getenv( "IF_LUTDEC_WIDE_ALL" );
        Cached = ( pName != NULL && pName[0] != '\0' && atoi(pName) != 0 );
    }
    return Cached;
}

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
    int fSave0 = p->pPars->fDelayOpt || p->pPars->fDelayOptLut || p->pPars->fDsdBalance || p->pPars->fUserRecLib || p->pPars->fUserSesLib || p->pPars->fUserLutDec || p->pPars->fUserLut2D ||
        p->pPars->fUseDsdTune || p->pPars->fUseCofVars || p->pPars->fUseAndVars || p->pPars->fUse34Spec || p->pPars->pLutStruct || p->pPars->pFuncCell2 || p->pPars->fUseCheck1 || p->pPars->fUseCheck2 || p->pPars->fEnableCheck07;
    int fUseAndCut = (p->pPars->nAndDelay > 0) || (p->pPars->nAndArea > 0);
    /* decomposition reserve: the incumbent's leaf set, so that a change of decomposition
     * caused by re-exposure can be distinguished from merely carrying the incumbent */
    int DecResPrev[IF_MAX_LUTSIZE], nDecResPrev = -1;
    /* cut-selection instrumentation: every cut evaluated for this node, before eviction */
    FILE * pCutSelFile = (p->pPars->fUserLutDec || p->pPars->fUserLut2D) ? If_CutSelStatsFile() : NULL;
    static unsigned CutSelCost[IF_CUTSEL_MAX_SEEN];
    static float    CutSelDelay[IF_CUTSEL_MAX_SEEN];
    static int      CutSelLeaves[IF_CUTSEL_MAX_SEEN];
    int nCutSelSeen = 0;
    /* eviction attribution (BACKLOG P1b): the ranking keys of every feasible decomposable
     * cut this node generated, recorded before the priority list has a chance to drop it */
    FILE * pEvictFile = p->pPars->fUserLutDec ? If_EvictStatsFile() : NULL;
    static If_SortKey_t EvWide[IF_CUTSEL_MAX_SEEN];
    int nEvWide = 0, nEvFail = 0, nEvFilt = 0, nEvRT = 0, nEvBad = 0;
    assert( !If_ObjIsAnd(pObj->pFanin0) || pObj->pFanin0->pCutSet->nCuts > 0 );
    assert( !If_ObjIsAnd(pObj->pFanin1) || pObj->pFanin1->pCutSet->nCuts > 0 );

    // prepare
    if ( Mode == 0 )
        pObj->EstRefs = (float)pObj->nRefs;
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

    /* Re-expose this node's retained decomposable cuts (BACKLOG P1).  Each is copied into
     * the scratch slot, handed BACK to the Ashenhurst-Curtis decomposer under this pass's
     * context (If_LutDecEval, not the incumbent's cheap If_LutDecReEval, so the cut is
     * genuinely re-decomposed rather than merely re-timed), re-costed under this pass's
     * area model, and then offered to the cut set through the ordinary sort.
     *
     * Retained cuts take exactly the same filters as generated ones.  The required-time
     * test is the load-bearing one: an earlier retention experiment in this project
     * (knowledge/latex/methods/08-cut-retention.tex, Prop. retention-depth-unsafe) let
     * retained cuts bypass it, and most of the apparent gain was that bug. */
    if ( p->nDecRes > 0 && !fFirst && pObj->Id < p->nDecResObjs && p->pDecResNum[pObj->Id] )
    {
        int r, nRes = (int)p->pDecResNum[pObj->Id];
        nDecResPrev = (int)If_ObjCutBest(pObj)->nLeaves;
        if ( nDecResPrev > IF_MAX_LUTSIZE )
            nDecResPrev = -1;
        else
            memcpy( DecResPrev, If_ObjCutBest(pObj)->pLeaves, sizeof(int) * nDecResPrev );
        for ( r = 0; r < nRes; r++ )
        {
            assert( pCutSet->nCuts <= pCutSet->nCutsMax );
            pCut = pCutSet->ppCuts[pCutSet->nCuts];
            If_CutCopy( p, pCut, If_ObjDecResCut( p, pObj->Id, r ) );
            pCut->fUser = 1;
            pCut->Delay = If_LutDecEval( p, pCut, pObj, Mode == 0, fFirst );
            pCut->fUseless = pCut->Delay == ABC_INFINITY;
            if ( pCut->fUseless || pCut->Cost >= IF_COST_MAX || pCut->Delay == -1 )
                continue;
            if ( Mode && pCut->Delay > pObj->Required + p->fEpsilon && pCutSet->nCuts > 0 )
                continue;
            if ( !p->pPars->fSkipCutFilter && If_CutFilter( pCutSet, pCut, fSave0 ) )
                continue;
            pCut->Area = (Mode == 2)? If_CutAreaDerefed( p, pCut ) : If_CutAreaFlow( p, pCut );
            if ( p->pPars->fEdge )
                pCut->Edge = (Mode == 2)? If_CutEdgeDerefed( p, pCut ) : If_CutEdgeFlow( p, pCut );
            if ( p->pPars->fPower )
                pCut->Power = (Mode == 2)? If_CutPowerDerefed( p, pCut, pObj ) : If_CutPowerFlow( p, pCut, pObj );
            p->nDecResInject++;
            If_CutSort( p, pCutSet, pCut );
        }
    }

    // generate cuts
    If_ObjForEachCut( pObj->pFanin0, pCut0, i )
    If_ObjForEachCut( pObj->pFanin1, pCut1, k )
    {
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
             && !If_LutDecWideAll() )
            continue;
        if ( pObj->fSpec && pCut->nLeaves == (unsigned)p->pPars->nLutSize )
            continue;
        p->nCutsMerged++;
        p->nCutsTotal++;
        // check if this cut is contained in any of the available cuts
        if ( !p->pPars->fSkipCutFilter && If_CutFilter( pCutSet, pCut, fSave0 ) )
        {
            if ( pEvictFile && (int)pCut->nLeaves > p->pPars->nLutDecSize ) nEvFilt++;
            continue;
        }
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
            {
                if ( pEvictFile && (int)pCut->nLeaves > p->pPars->nLutDecSize ) nEvFilt++;
                continue;
            }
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
        {
            if ( pEvictFile && (int)pCut->nLeaves > p->pPars->nLutDecSize ) nEvBad++;
            continue;
        }
        if ( Mode && pCut->Delay > pObj->Required + p->fEpsilon && pCutSet->nCuts > 0 )
        {
            if ( pEvictFile && (int)pCut->nLeaves > p->pPars->nLutDecSize ) nEvRT++;
            continue;
        }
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
        if ( pEvictFile && (int)pCut->nLeaves > p->pPars->nLutDecSize )
        {
            if ( pCut->fUseless || pCut->Cost >= IF_COST_MAX )
                nEvFail++;
            else if ( nEvWide < IF_CUTSEL_MAX_SEEN )
                If_CutSortKeyFill( p, pCut, &EvWide[nEvWide++] );
        }
        /* Fill this node's decomposition reserve (BACKLOG P1).  Deliberately BEFORE
         * If_CutSort: the reserve must see every decomposable cut the generator produced,
         * not the few that survive the bounded priority list, because the priority list is
         * sorted by a delay-first criterion under which decomposable cuts lose to ordinary
         * k-LUT cuts on most nodes.  Retaining "the top N of the previous round" instead
         * would retain almost no decomposable cut at all. */
        if ( p->nDecRes > 0 && fFirst && (int)pCut->nLeaves > p->pPars->nLutDecSize
             && pCut->Cost < IF_COST_MAX && !pCut->fUseless )
            If_ObjDecResOffer( p, pObj, pCut );
        // insert the cut into storage
        If_CutSort( p, pCutSet, pCut );
//        If_CutTraverse( p, pObj, pCut );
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
        /* Supply side of the multi-exposure question (P1): how many DECOMPOSABLE cuts
         * -- cuts wider than the decomposition LUT size, which is exactly the population
         * that must go through ACD -- does the generator actually produce for this node
         * in this pass?  nWide counts those ACD decomposed successfully; nWideFail those
         * it rejected; nWideRT the subset of the successful ones that also meet the node's
         * required time (the retention-eligible population, per the required-time-safety
         * repair); nWideSet how many survived eviction into the priority list. */
        int nWide = 0, nWideFail = 0, nWideRT = 0, nWideSet = 0;
        unsigned MinWide = IF_COST_MAX, MaxWide = 0;
        int nDecSize = p->pPars->nLutDecSize;
        for ( s = 0; s < nCutSelSeen; s++ )
        {
            if ( CutSelLeaves[s] > nDecSize )
            {
                if ( CutSelCost[s] >= IF_COST_MAX )
                    nWideFail++;
                else
                {
                    nWide++;
                    if ( CutSelCost[s] < MinWide ) MinWide = CutSelCost[s];
                    if ( CutSelCost[s] > MaxWide ) MaxWide = CutSelCost[s];
                    if ( CutSelDelay[s] <= pObj->Required + p->fEpsilon )
                        nWideRT++;
                }
            }
            if ( CutSelLeaves[s] <= 1 || CutSelCost[s] >= IF_COST_MAX )
                continue;
            if ( CutSelCost[s] < MinAny )
                MinAny = CutSelCost[s], DelayMinAny = CutSelDelay[s];
            if ( CutSelDelay[s] <= pKeep->Delay + p->fEpsilon && CutSelCost[s] < MinFree )
                MinFree = CutSelCost[s], LeavesMinFree = CutSelLeaves[s];
        }
        for ( s = 0; s < pCutSet->nCuts; s++ )
            if ( (int)pCutSet->ppCuts[s]->nLeaves > nDecSize && pCutSet->ppCuts[s]->Cost < IF_COST_MAX )
                nWideSet++;
        fprintf( pCutSelFile, "%d,%d,%d,%d,%d,%d,%.1f,%u,%.3f,%d,%d,%u,%.1f,%u,%d,%d,%d,%d,%d,%u,%u,%.1f\n",
            If_CutSelPass, Mode, p->SortMode, pObj->Id, pObj->nRefs,
            (int)pKeep->nLeaves, pKeep->Delay,
            pKeep->Cost, pKeep->Area, pCutSet->nCuts, nCutSelSeen,
            MinAny, DelayMinAny, MinFree, LeavesMinFree,
            nWide, nWideFail, nWideRT, nWideSet, MinWide, MaxWide, pObj->Required );
    }
    /* eviction attribution (BACKLOG P1b) -- see If_EvictStatsFile above */
    if ( pEvictFile && nEvWide > 0 && pCutSet->nCuts > 0 && !p->pPars->fPower
         && ( p->SortMode == 0 || p->SortMode == 1 ) )
    {
        If_SortKey_t KeyBest, KeyRank0, KeyMarg;
        int s, iBest = 0, nWideSet = 0, Dec, KeyR0 = -1, KeyM = -1;
        int cf0[4], cfM[4], v;
        float Ratio0, DelayGap0;
        If_Cut_t * pKeep0 = pCutSet->ppCuts[0];
        for ( s = 1; s < nEvWide; s++ )
            if ( If_ManSortCompareKeys( p, &EvWide[s], &EvWide[iBest], IF_DECSORT_CUR, NULL ) < 0 )
                iBest = s;
        KeyBest = EvWide[iBest];
        for ( s = 0; s < pCutSet->nCuts; s++ )
            if ( (int)pCutSet->ppCuts[s]->nLeaves > p->pPars->nLutDecSize
                 && !pCutSet->ppCuts[s]->fUseless && pCutSet->ppCuts[s]->Cost < IF_COST_MAX )
                nWideSet++;
        If_CutSortKeyFill( p, pKeep0, &KeyRank0 );
        If_CutSortKeyFill( p, pCutSet->ppCuts[pCutSet->nCuts-1], &KeyMarg );
        if ( If_ManSortCompareKeys( p, &KeyBest, &KeyRank0, IF_DECSORT_CUR, &Dec ) > 0 ) KeyR0 = Dec;
        if ( If_ManSortCompareKeys( p, &KeyBest, &KeyMarg,  IF_DECSORT_CUR, &Dec ) > 0 ) KeyM  = Dec;
        for ( v = 0; v < 4; v++ )
        {
            int Var = (v == 0) ? IF_DECSORT_NOLEAF : ((v == 1) ? IF_DECSORT_PERLUT
                     : ((v == 2) ? IF_DECSORT_DISCOUNT : IF_DECSORT_NOCOST));
            cf0[v] = If_ManSortCompareKeys( p, &KeyBest, &KeyRank0, Var, NULL ) <= 0;
            cfM[v] = If_ManSortCompareKeys( p, &KeyBest, &KeyMarg,  Var, NULL ) <= 0;
        }
        Ratio0    = ( KeyRank0.Area > (float)1e-6 ) ? KeyBest.Area / KeyRank0.Area : (float)0.0;
        DelayGap0 = KeyBest.Delay - KeyRank0.Delay;
        fprintf( pEvictFile, "%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%u,%d,%u,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.5f,%.2f,%d,%d,%.4f,%.4f\n",
            If_CutSelPass, Mode, p->SortMode, pObj->Id, pCutSet->nCuts,
            nEvWide, nEvFail, nEvFilt, nEvRT, nEvBad, nWideSet,
            (int)KeyRank0.fDec, KeyRank0.Cost, KeyRank0.nLeaves, KeyBest.Cost, KeyBest.nLeaves,
            KeyR0, KeyM, cf0[0], cf0[1], cf0[2], cfM[0], cfM[1], cfM[2], Ratio0, DelayGap0,
            cf0[3], cfM[3], KeyRank0.Area, KeyBest.Area );
    }
    // update the best cut
    if ( !fPreprocess || pCutSet->ppCuts[0]->Delay <= pObj->Required + p->fEpsilon )
    {
        /* did re-exposure actually change this node's decomposition? */
        if ( nDecResPrev >= 0 && (int)pCutSet->ppCuts[0]->nLeaves > p->pPars->nLutDecSize
             && ( (int)pCutSet->ppCuts[0]->nLeaves != nDecResPrev
                  || memcmp( pCutSet->ppCuts[0]->pLeaves, DecResPrev, sizeof(int) * nDecResPrev ) ) )
            p->nDecResUsed++;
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
