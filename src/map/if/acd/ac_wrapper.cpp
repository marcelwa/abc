/**C++File**************************************************************

  FileName    [ac_wrapper.cpp]

  SystemName  [ABC: Logic synthesis and verification system.]

  PackageName [Ashenhurst-Curtis decomposition.]

  Synopsis    [Interface with the FPGA mapping package.]

  Author      [Alessandro Tempia Calvino]
  
  Affiliation [EPFL]

  Date        [Ver. 1.0. Started - November 20, 2023.]

***********************************************************************/

#include "ac_wrapper.h"
#include "ac_decomposition.hpp"
#include "acd66.hpp"
#include "acdXX.hpp"

ABC_NAMESPACE_IMPL_START

int acd_evaluate( word * pTruth, unsigned nVars, int lutSize, unsigned *pdelay, unsigned *cost, int try_no_late_arrival )
{
  using namespace acd;

  ac_decomposition_params ps;
  ps.lut_size = lutSize;
  ps.use_first = false;
  ps.try_no_late_arrival = static_cast<bool>( try_no_late_arrival );
  ac_decomposition_stats st;

  ac_decomposition_impl acd( nVars, ps, &st );
  int val = acd.run( pTruth, *pdelay );

  if ( val < 0 )
  {
    *pdelay = 0;
    return -1;
  }

  *pdelay = acd.get_profile();
  *cost = st.num_luts;

  return val;
}

int acd_decompose( word * pTruth, unsigned nVars, int lutSize, unsigned *pdelay, unsigned char *decomposition )
{
  using namespace acd;

  ac_decomposition_params ps;
  ps.lut_size = lutSize;
  ps.use_first = true;
  ac_decomposition_stats st;

  ac_decomposition_impl acd( nVars, ps, &st );
  acd.run( pTruth, *pdelay );
  int val = acd.compute_decomposition();

  if ( val < 0 )
  {
    *pdelay = 0;
    return -1;
  }

  *pdelay = acd.get_profile();
  acd.get_decomposition( decomposition );
  return 0;
}

int acd2_evaluate( word * pTruth, unsigned nVars, int lutSize, unsigned *pdelay, unsigned *cost, int try_no_late_arrival )
{
  using namespace acd;

  acdXX_params ps;
  ps.lut_size = lutSize;
  ps.max_shared_vars = lutSize - 2;
  acdXX_impl acd( nVars, ps );
  int val = acd.run( pTruth, *pdelay );

  if ( val == 0 )
  {
    *pdelay = 0;
    return -1;
  }

  acd.compute_decomposition();
  *pdelay = acd.get_profile();
  *cost = 2;

  return val;
}

int acd2_decompose( word * pTruth, unsigned nVars, int lutSize, unsigned *pdelay, unsigned char *decomposition )
{
  using namespace acd;

  acdXX_params ps;
  ps.lut_size = lutSize;
  ps.max_shared_vars = lutSize - 2;
  acdXX_impl acd( nVars, ps );
  acd.run( pTruth, *pdelay );
  int val = acd.compute_decomposition();

  if ( val != 0 )
  {
    *pdelay = 0;
    return -1;
  }

  *pdelay = acd.get_profile();

  acd.get_decomposition( decomposition );
  return 0;
}

/**Function*************************************************************

  Synopsis    [Area-oriented Ashenhurst-Curtis decomposition of a truth table.]

  Description [Entry point used by post-mapping resynthesis (`lutpack -a`).
  Unlike the mapper's `acd_decompose`, there is no delay profile: after mapping
  every variable of the window is an already-placed LUT output, so no variable is
  singled out as late-arriving and the free set is chosen purely to minimise the
  column multiplicity, hence the LUT count.  `use_first` is off so the whole
  admissible range of free-set sizes is searched rather than the first feasible
  one, and `support_reducing_only` is forced on so that every bound-set block is
  guaranteed to fit a single LUT (N - P <= k); without it the engine may return a
  structure whose bound-set block has more than `lutSize` inputs, which cannot be
  realised.  Returns 0 and fills `decomposition` (ABC's LUT-structure byte array)
  and `pNumLuts` on success, -1 if the function does not decompose.]

  SideEffects []

  SeeAlso     []

***********************************************************************/
int acd_area_decompose( word * pTruth, unsigned nVars, int lutSize, unsigned *pNumLuts, unsigned char *decomposition )
{
  using namespace acd;

  *pNumLuts = 0;

  if ( lutSize < 3 || lutSize > 6 )
    return -1;

  ac_decomposition_params ps;
  ps.lut_size = static_cast<uint32_t>( lutSize );
  ps.max_free_set_vars = static_cast<uint32_t>( lutSize ) - 1;
  ps.support_reducing_only = true;
  ps.use_first = false;
  ps.try_no_late_arrival = false;
  ac_decomposition_stats st;

  ac_decomposition_impl acd( nVars, ps, &st );

  unsigned delay_profile = 0;
  if ( acd.run( pTruth, delay_profile ) < 0 )
    return -1;

  if ( acd.compute_decomposition() < 0 )
    return -1;

  /* get_decomposition() writes nothing if it bails out, so pre-clear the header */
  decomposition[0] = 0;
  decomposition[1] = 0;
  acd.get_decomposition( decomposition );

  /* an empty structure means get_decomposition() bailed out */
  if ( decomposition[0] < 2 || decomposition[1] == 0 )
    return -1;

  *pNumLuts = static_cast<unsigned>( decomposition[1] );
  return 0;
}

inline int acd66_evaluate( word * pTruth, unsigned nVars )
{
  using namespace acd;

  acd66_impl acd( nVars, true, false );

  if ( acd.run( pTruth ) == 0 )
    return 0;

  return 1;
}

int acdXX_evaluate( word * pTruth, unsigned lutSize, unsigned nVars )
{
  using namespace acd;

  if ( lutSize == 6 )
  {
    return acd66_evaluate( pTruth, nVars );
  }
  
  acdXX_params ps;
  ps.lut_size = lutSize;
  ps.max_shared_vars = lutSize - 2;
  acdXX_impl acd( nVars, ps );

  if ( acd.run( pTruth ) == 0 )
    return 0;

  return 1;
}

int acdXX_decompose( word * pTruth, unsigned lutSize, unsigned nVars, unsigned char *decomposition )
{
  using namespace acd;

  acdXX_params ps;
  ps.lut_size = lutSize;

  for ( int i = 0; i <= lutSize - 2; ++i )
  {
    ps.max_shared_vars = i;
    ps.min_shared_vars = i;
    acdXX_impl acd( nVars, ps );

    if ( acd.run( pTruth ) == 0 )
      continue;
    acd.compute_decomposition();
    acd.get_decomposition( decomposition );
    return 0;
  }

  return 1;
}

ABC_NAMESPACE_IMPL_END
