/**CFile****************************************************************

  FileName    [lpkAcd.c]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Fast Boolean matching for LUT structures.]

  Synopsis    [Post-mapping resynthesis driven by Ashenhurst-Curtis decomposition.]

  Author      [agentic-synthesis, lever L2]

  Affiliation [TUM CDA]

  Date        [Ver. 1.0. Started - August 23, 2026.]

  Revision    [$Id: lpkAcd.c,v 1.00 2026/08/23 00:00:00 Exp $]

***********************************************************************/

/*
    Tempia Calvino, Mishchenko, De Micheli and Brayton (TCAD 2024), Section V:

        "While this work does not cover post-mapping resynthesis, its
         implementation would involve extracting cuts consisting of a few LUTs,
         computing the cut function as a truth table, and finally performing ACD."

    That is exactly what this file does, and it does it inside `lutpack` so that
    the ONLY thing that differs from the stock command is the decomposition
    engine.  The window enumeration (Lpk_NodeCuts), the MFFC test, the truth-table
    computation (Lpk_CutTruth), the required-time bound (Abc_ObjRequiredLevel) and
    the replacement (Abc_NtkUpdate) are all shared verbatim with
    Lpk_ResynthesizeNodeNew, so a paired comparison of `lutpack` against
    `lutpack -a` is matched by construction: one binary, one switch.

    The engine being replaced is the 2008 DSD + Shannon decomposer of
    Mishchenko, Brayton and Chatterjee (lpkAbcDec.c).  TCAD 2024 Table I clocks
    that engine at 897.55 s / 26.87% success on practical 11-input functions,
    against 16.58 s / 32.88% for ACD.

    Structural ceiling: a two-level Ashenhurst-Curtis decomposition into k-LUTs
    can only see windows of at most 2k-1 = 11 variables, because feasibility
    needs both P + ceil(log2 mu) <= k and N - P <= k.  Windows wider than that
    are declined here rather than mangled; they need the recursive form, which is
    a different pass.
*/

#include "lpkInt.h"

ABC_NAMESPACE_IMPL_START

////////////////////////////////////////////////////////////////////////
///                        DECLARATIONS                              ///
////////////////////////////////////////////////////////////////////////

extern Hop_Obj_t * Kit_TruthToHop( Hop_Man_t * pMan, unsigned * pTruth, int nVars, Vec_Int_t * vMemory );

/* the widest window a two-level AC decomposition into 6-LUTs can consume */
#define LPK_ACD_MAX_VARS   11
/* ABC's LUT-structure byte array is capped at 92 bytes by its consumers */
#define LPK_ACD_DEC_BYTES  92
/* the ACD engine emits at most 1 + ceil(log2 16) = 5 LUTs; 8 is slack */
#define LPK_ACD_MAX_LUTS   8

////////////////////////////////////////////////////////////////////////
///                     FUNCTION DEFINITIONS                         ///
////////////////////////////////////////////////////////////////////////

/**Function*************************************************************

  Synopsis    [Reads one LUT truth table out of the decomposition array.]

  Description [Byte layout is ABC's LUT-structure encoding, identical to the one
  Abc_DecRecordToHop() consumes: 2^(M-3) bytes per LUT truth table, LSB first,
  with sub-3-input tables stretched to a full byte.  The table is written into
  pTt as a 32-bit-replicated word so Kit_TruthToHop() can read it for any
  fanin count from 2 to 6.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static void Lpk_AcdReadTruth( unsigned char * pDec, int * pPos, int nFanins, word * pTt )
{
    int nWords = ( nFanins <= 6 ) ? 1 : ( 1 << ( nFanins - 6 ) );
    int nBytes = ( nFanins <= 3 ) ? 1 : ( 1 << ( Abc_MinInt( nFanins, 6 ) - 3 ) );
    int j, k, nBytesCur;
    for ( j = 0; j < nWords; j++ )
    {
        pTt[j] = 0;
        for ( k = 0; k < nBytes; k++ )
            pTt[j] |= ( (word)(pDec[(*pPos)++]) ) << ( k << 3 );
    }
    /* stretch tables of fewer than 5 variables to fill 32 bits */
    if ( nFanins == 2 )
        pTt[0] |= pTt[0] << 4;
    nBytesCur = nBytes;
    while ( nBytesCur < 4 )
    {
        pTt[0] |= pTt[0] << ( nBytesCur << 3 );
        nBytesCur <<= 1;
    }
}

/**Function*************************************************************

  Synopsis    [Validates a decomposition array and computes the level of its root.]

  Description [Returns -1 if the array is malformed or contains a LUT wider than
  the target LUT size, which must never happen but is checked because a silently
  over-wide LUT would produce an illegal netlist.  On success *pLevelMax holds
  the level the root LUT would have, computed from the levels of the window
  leaves, and *pnLuts the number of LUTs the structure costs.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
static int Lpk_AcdDecCheck( unsigned char * pDec, int nLeaves, int nLutSize, int * pLeafLevel, int * pLevelMax, int * pnLuts )
{
    int pLevel[LPK_ACD_MAX_LUTS];
    int nBytes = (int)pDec[0];
    int nLuts  = (int)pDec[1];
    int i, j, nFanins, nWords, nBytesTt, Fanin, Level, Pos = 2;

    if ( nBytes < 2 || nBytes > LPK_ACD_DEC_BYTES )
        return -1;
    if ( nLuts < 1 || nLuts > LPK_ACD_MAX_LUTS )
        return -1;

    for ( i = 0; i < nLuts; i++ )
    {
        if ( Pos >= nBytes )
            return -1;
        nFanins = (int)pDec[Pos++];
        /* 0- and 1-input LUTs are not representable downstream */
        if ( nFanins < 2 || nFanins > nLutSize )
            return -1;
        if ( Pos + nFanins > nBytes )
            return -1;
        Level = 0;
        for ( j = 0; j < nFanins; j++ )
        {
            Fanin = (int)pDec[Pos++];
            if ( Fanin < nLeaves )
                Level = Abc_MaxInt( Level, pLeafLevel[Fanin] );
            else
            {
                /* internal signals must be in topological order */
                if ( Fanin - nLeaves >= i )
                    return -1;
                Level = Abc_MaxInt( Level, pLevel[Fanin - nLeaves] );
            }
        }
        pLevel[i] = Level + 1;
        nWords   = ( nFanins <= 6 ) ? 1 : ( 1 << ( nFanins - 6 ) );
        nBytesTt = ( nFanins <= 3 ) ? 1 : ( 1 << ( Abc_MinInt( nFanins, 6 ) - 3 ) );
        Pos += nWords * nBytesTt;
        if ( Pos > nBytes )
            return -1;
    }
    if ( Pos != nBytes )
        return -1;

    *pLevelMax = pLevel[nLuts - 1];
    *pnLuts    = nLuts;
    return 0;
}

/**Function*************************************************************

  Synopsis    [Materialises the decomposition as nodes of the network.]

  Description [The last LUT of the array is the root of the structure and is
  returned; the caller substitutes it for the window root with Abc_NtkUpdate().
  The array has already been validated by Lpk_AcdDecCheck().]

  SideEffects [Creates nodes in pNtk.]

  SeeAlso     []

***********************************************************************/
static Abc_Obj_t * Lpk_AcdDecBuild( Abc_Ntk_t * pNtk, Vec_Ptr_t * vLeaves, unsigned char * pDec, Vec_Int_t * vCover )
{
    Abc_Obj_t * pNodes[LPK_ACD_MAX_LUTS];
    Abc_Obj_t * pObjNew = NULL, * pFanin;
    word pTt[4];
    int nLeaves = Vec_PtrSize( vLeaves );
    int nLuts   = (int)pDec[1];
    int i, j, nFanins, Fanin, Level, Pos = 2;

    assert( Abc_NtkHasAig(pNtk) );
    for ( i = 0; i < nLuts; i++ )
    {
        pObjNew = Abc_NtkCreateNode( pNtk );
        nFanins = (int)pDec[Pos++];
        Level = 0;
        for ( j = 0; j < nFanins; j++ )
        {
            Fanin  = (int)pDec[Pos++];
            pFanin = ( Fanin < nLeaves ) ? (Abc_Obj_t *)Vec_PtrEntry( vLeaves, Fanin ) : pNodes[Fanin - nLeaves];
            Abc_ObjAddFanin( pObjNew, pFanin );
            Level = Abc_MaxInt( Level, (int)pFanin->Level );
        }
        pObjNew->Level = Level + 1;
        Lpk_AcdReadTruth( pDec, &Pos, nFanins, pTt );
        pObjNew->pData = Kit_TruthToHop( (Hop_Man_t *)pNtk->pManFunc, (unsigned *)pTt, nFanins, vCover );
        pNodes[i] = pObjNew;
    }
    return pObjNew;
}

/**Function*************************************************************

  Synopsis    [Removes the variables the window function does not depend on.]

  Description [Shrinks pTruth in place onto its true support and deletes the
  corresponding entries of vLeaves, preserving order, so that variable i of the
  shrunk table is entry i of the shrunk leaf array.  Returns the support size.
  This matters because the ACD ceiling is 11 variables and the cut enumerator
  routinely offers wider cuts whose function has a narrower support.]

  SideEffects [Modifies pTruth and vLeaves.]

  SeeAlso     []

***********************************************************************/
static int Lpk_AcdShrinkSupport( unsigned * pTruth, unsigned * pTemp, int nLeaves, Vec_Ptr_t * vLeaves )
{
    unsigned uSupp = Kit_TruthSupport( pTruth, nLeaves );
    int i, k = 0, nSupp = Kit_WordCountOnes( uSupp );
    if ( nSupp == nLeaves )
        return nSupp;
    /* Kit_TruthShrink moves the support variables down to 0..nSupp-1, in order,
       and with fReturnIn = 1 leaves the answer in pTruth */
    Kit_TruthShrink( pTemp, pTruth, nSupp, nLeaves, uSupp, 1 );
    for ( i = 0; i < nLeaves; i++ )
        if ( uSupp & ( 1u << i ) )
            Vec_PtrWriteEntry( vLeaves, k++, Vec_PtrEntry( vLeaves, i ) );
    assert( k == nSupp );
    Vec_PtrShrink( vLeaves, nSupp );
    return nSupp;
}

/**Function*************************************************************

  Synopsis    [Performs ACD-driven resynthesis for one node.]

  Description [Same skeleton as Lpk_ResynthesizeNodeNew(); the decomposition
  engine is the only difference.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int Lpk_ResynthesizeNodeAcd( Lpk_Man_t * p )
{
    Abc_Obj_t * pObjNew;
    Lpk_Cut_t * pCut;
    unsigned char pDec[LPK_ACD_DEC_BYTES + 8];
    unsigned * pTruth;
    unsigned nLutsNew;
    int pLeafLevel[LPK_SIZE_MAX];
    int i, k, nCutNodes, nMffcSize, nSupp, LevelNew, nGain, nLutsDec;
    int Required = Abc_ObjRequiredLevel( p->pObj );
    abctime clk;

    /* compute the cuts */
clk = Abc_Clock();
    if ( !Lpk_NodeCuts( p ) )
    {
p->timeCuts += Abc_Clock() - clk;
        return 0;
    }
p->timeCuts += Abc_Clock() - clk;

    p->nCutsTotal  += p->nCuts;
    p->nCutsUseful += p->nEvals;

    for ( i = 0; i < p->nEvals; i++ )
    {
        pCut = p->pCuts + p->pEvals[i];
        if ( p->pPars->fFirst && i == 1 )
            break;

        /* the MFFC of the root under this cut must be exactly the cut's node set */
        for ( k = 0; k < (int)pCut->nLeaves; k++ )
            Abc_NtkObj(p->pNtk, pCut->pLeaves[k])->vFanouts.nSize++;
        nCutNodes = Abc_NodeMffcLabel( p->pObj, NULL );
        for ( k = 0; k < (int)pCut->nLeaves; k++ )
            Abc_NtkObj(p->pNtk, pCut->pLeaves[k])->vFanouts.nSize--;
        if ( nCutNodes != (int)pCut->nNodes - (int)pCut->nNodesDup )
            continue;

        nMffcSize = (int)pCut->nNodes - (int)pCut->nNodesDup;
        /* the cheapest structure ACD can return costs two LUTs */
        if ( nMffcSize < 2 + ( p->pPars->fZeroCost ? 0 : 1 ) )
            continue;

        /* collect the leaves */
        Vec_PtrClear( p->vLeaves );
        for ( k = 0; k < (int)pCut->nLeaves; k++ )
            Vec_PtrPush( p->vLeaves, Abc_NtkObj(p->pNtk, pCut->pLeaves[k]) );

        /* compute the truth table */
clk = Abc_Clock();
        pTruth = Lpk_CutTruth( p, pCut, 0 );
        p->timeTruth += Abc_Clock() - clk;

        /* work on a private copy: Lpk_CutTruth's storage is reused */
        Kit_TruthCopy( (unsigned *)p->pAcdTt, pTruth, pCut->nLeaves );
        nSupp = Lpk_AcdShrinkSupport( (unsigned *)p->pAcdTt, (unsigned *)p->pAcdTt2,
                                      (int)pCut->nLeaves, p->vLeaves );
        if ( nSupp < 2 )
            continue;
        if ( nSupp > LPK_ACD_MAX_VARS )
        {
            p->nAcdTooWide++;
            continue;
        }

        /* a window whose support already fits one LUT needs no decomposition at all;
           the stock engine collapses this case in Lpk_Decompose(), so the ACD arm must
           too, or the comparison would be measuring the collapse and not the engine */
        if ( nSupp <= p->pPars->nLutSize )
        {
            nGain = nMffcSize - 1;
            if ( !( nGain > 0 || ( p->pPars->fZeroCost && nGain == 0 ) ) )
                continue;
            LevelNew = 0;
            for ( k = 0; k < nSupp; k++ )
                LevelNew = Abc_MaxInt( LevelNew, Abc_ObjLevel( (Abc_Obj_t *)Vec_PtrEntry(p->vLeaves, k) ) );
            if ( LevelNew + 1 > Required )
            {
                p->nAcdRejLevel++;
                continue;
            }
            pObjNew = Abc_NtkCreateNode( p->pNtk );
            for ( k = 0; k < nSupp; k++ )
                Abc_ObjAddFanin( pObjNew, (Abc_Obj_t *)Vec_PtrEntry(p->vLeaves, k) );
            pObjNew->Level = LevelNew + 1;
            pObjNew->pData = Kit_TruthToHop( (Hop_Man_t *)p->pNtk->pManFunc,
                                             (unsigned *)p->pAcdTt, nSupp, p->vCover );
            p->nGainTotal += nGain;
            p->nChanges++;
            p->nAcdCollapse++;
            Abc_NtkUpdate( p->pObj, pObjNew, p->vLevels );
            break;
        }

        /* run Ashenhurst-Curtis decomposition */
clk = Abc_Clock();
        p->nAcdCalls++;
        if ( acd_area_decompose( p->pAcdTt, (unsigned)nSupp, p->pPars->nLutSize, &nLutsNew, pDec ) )
        {
            p->timeAcd += Abc_Clock() - clk;
            p->nAcdFailed++;
            continue;
        }
        p->timeAcd += Abc_Clock() - clk;

        /* cheapest-first: no point building a structure that cannot pay */
        nGain = nMffcSize - (int)nLutsNew;
        if ( !( nGain > 0 || ( p->pPars->fZeroCost && nGain == 0 ) ) )
        {
            p->nAcdRejGain++;
            continue;
        }

        /* validate the structure and price its depth before creating any node */
        for ( k = 0; k < nSupp; k++ )
            pLeafLevel[k] = Abc_ObjLevel( (Abc_Obj_t *)Vec_PtrEntry(p->vLeaves, k) );
        if ( Lpk_AcdDecCheck( pDec, nSupp, p->pPars->nLutSize, pLeafLevel, &LevelNew, &nLutsDec ) )
        {
            p->nAcdBadStruct++;
            continue;
        }
        assert( nLutsDec == (int)nLutsNew );
        if ( LevelNew > Required )
        {
            p->nAcdRejLevel++;
            continue;
        }

        /* commit */
        pObjNew = Lpk_AcdDecBuild( p->pNtk, p->vLeaves, pDec, p->vCover );
        assert( Abc_ObjLevel(pObjNew) <= Required );
        p->nGainTotal += nGain;
        p->nChanges++;
        p->nAcdOk++;
        if ( p->pPars->fVeryVerbose )
            printf( "ACD resynthesis: vars = %2d  mffc = %2d  luts = %2d  gain = %2d  level = %2d  req = %2d.\n",
                    nSupp, nMffcSize, (int)nLutsNew, nGain, Abc_ObjLevel(pObjNew), Required );
        Abc_NtkUpdate( p->pObj, pObjNew, p->vLevels );
        break;
    }
    return 1;
}

////////////////////////////////////////////////////////////////////////
///                       END OF FILE                                ///
////////////////////////////////////////////////////////////////////////


ABC_NAMESPACE_IMPL_END
