/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.RadiusComplete

/-! # The branch prefix bound for Lemma 4, independent of Siegel -/
set_option autoImplicit false
namespace Smale5

theorem unitDiscriminantRadius_all : UnitDiscriminantRadiusHyp :=
  unitDiscriminantRadiusHyp_of_series seriesUnitDiscRadius_all

theorem localRadiusBound_all : LocalRadiusBoundHyp :=
  localRadiusBoundHyp_of_unit_discriminant unitDiscriminantRadius_all

theorem branchInitialPrefix_all : BranchInitialPrefixHyp :=
  branchInitialPrefixHyp_of_monic
    (monicInitialPrefixHyp_of_local_valuation
      (localPrefixValuationHyp_of_radius_bound localRadiusBound_all))

end Smale5
