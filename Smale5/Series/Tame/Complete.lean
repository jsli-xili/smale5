/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.FormalRootTruncation
import Smale5.Series.Tame.Three

/-!
# Tame integrality in every degree

A proper collision produces a split simple fiber in a finite extension.
Only here is the lower-degree hypothesis used. Its integral roots forbid
the collision. In particular there is no assumption excluding arbitrary
strict corners, or any separate regularity hypothesis on repeated roots.
-/
set_option autoImplicit false
namespace Smale5
open TameBranches NumberField IsDedekindDomain

theorem integralAtUnit_of_smaller_degrees {d : ℕ} (hd : 2 ≤ d)
    (ih : ∀ i : ℕ, 1 ≤ i → i < d → TameIntegralityForDeg i) :
    AllIntegralAtUnit d := by
  intro K _ _ v hv F hm hdeg hint ht hu hpeak r hr
  let y := fun n => PowerSeries.coeff n r
  have htrace : v.valuation K (polyToSeries F (d-1) 0) < 1 := by
    unfold polyToSeries
    rw [ht,Polynomial.coeff_zero,map_zero]
    exact zero_lt_one
  have hdisc : IsUnitLeading (v.valuation K) (seriesDiscCoeff (polyToSeries F) d) 0 := by
    refine ⟨?_,fun i hi => (Nat.not_lt_zero i hi).elim,?_⟩
    · rw [seriesDiscCoeff_polyToSeries hdeg]
      exact hpeak.1
    · intro i
      rw [seriesDiscCoeff_polyToSeries hdeg,seriesDiscCoeff_polyToSeries hdeg]
      exact hpeak.2 i
  exact tameIntegralityForDeg_of_unit_const hd ih v (y := y) hv
    (isMonicSeries_polyToSeries hm hdeg) hint htrace hu hdisc (truncations_of_root hdeg hr)

theorem tameSingleClusterCore_all (d : ℕ) (hd : 3 ≤ d) : TameSingleClusterCoreHyp d := by
  intro ih
  have h2 : 2 ≤ d := by omega
  have hfinite := finite_exclusion_of_integral_at_unit h2 (integralAtUnit_of_smaller_degrees h2 ih)
  exact tameSingleClusterCore_of_finite hd hfinite ih

theorem tameIntegralityForDeg_all : ∀ d : ℕ, 1 ≤ d → TameIntegralityForDeg d :=
  tameIntegralityForDeg_all_of_core tameSingleClusterCore_all

theorem finiteSplitExclusion_all (d : ℕ) (hd : 2 ≤ d) : FiniteSplitExclusion d :=
  finite_exclusion_of_integral_at_unit hd
    (integralAtUnit_of_smaller_degrees hd (fun i hi _ => tameIntegralityForDeg_all i hi))

/-- All input hypotheses of the tame integrality theorem, expanded at the
point of use. No additional cluster or regularity assumption is required. -/
theorem tame_formal_root_integral
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} (hd : 1 ≤ d) (c : ℕ → ℕ → K) (y : ℕ → K)
    (htame : v.valuation K (d.factorial : K) = 1)
    (htop : ∀ i, c d i = if i = 0 then 1 else 0)
    (habove : ∀ j > d, ∀ i, c j i = 0)
    (hint : ∀ j i, v.valuation K (c j i) ≤ 1)
    (hne : seriesDiscCoeff c d ν ≠ 0)
    (hlow : ∀ i < ν, seriesDiscCoeff c d i = 0)
    (hmax : ∀ i, v.valuation K (seriesDiscCoeff c d i) ≤ v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 :=
  tameIntegralityForDeg_all d hd K v ν c y htame ⟨htop,habove⟩ hint ⟨hne,hlow,hmax⟩ hroot

end Smale5
