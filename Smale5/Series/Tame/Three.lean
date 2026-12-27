/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerDescent
import Smale5.Series.Cubic.Closure
import Smale5.Series.FiniteCorner
import Smale5.Series.TameWildSplit

/-! # Tame integrality through degree three -/
set_option autoImplicit false
namespace Smale5
open ResidueNewton

/-- The extra decay used inside the proof is supplied by the corner rescaling. -/
theorem tameSingleClusterCore_three : TameSingleClusterCoreHyp 3 :=
  tame_core_of_exclude_decaying_integral_split (by decide : 3 ≤ 3)
    (fun M hg hs _ => no_decaying_split_cubic M hg hs)

/-- For every number field, every tame finite place and every discriminant
order. No condition on the root beyond the original formal root equations. -/
theorem tameIntegralityForDeg_le_three {d : ℕ} (h1 : 1 ≤ d) (h3 : d ≤ 3) :
    TameIntegralityForDeg d := by
  refine tameIntegralityForDeg_up_to_of_core 3 ?_ d h1 h3
  intro m hm hm'
  have : m = 3 := le_antisymm hm' hm
  subst m
  exact tameSingleClusterCore_three

theorem tameIntegralityForDeg_three : TameIntegralityForDeg 3 :=
  tameIntegralityForDeg_le_three (by decide) le_rfl

theorem tameSingleClusterCore_all_of_ge_four
    (h : ∀ d : ℕ, 4 ≤ d → TameSingleClusterCoreHyp d) :
    ∀ d : ℕ, 3 ≤ d → TameSingleClusterCoreHyp d := by
  intro d hd
  rcases hd.eq_or_lt with rfl | hlt
  · exact tameSingleClusterCore_three
  · exact h d hlt

/-- Sufficient finite version of the higher-degree premise. -/
theorem tameSingleClusterCore_of_finite {d : ℕ} (hd : 3 ≤ d)
    (hf : FiniteSplitExclusion d) : TameSingleClusterCoreHyp d :=
  tame_core_of_exclude_decaying_integral_split hd
    (fun M hg hs _ => no_decaying_split_of_finite M hf hg hs)

end Smale5
