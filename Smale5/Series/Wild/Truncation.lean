/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.PowerSeriesValuation
import Smale5.Series.RootImage

/-! # Compatibility of truncation at every order -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {K : Type*} [Field K]

private abbrev modulus (K : Type*) [Field K] (M : ℕ) : Ideal (PowerSeries K) :=
  Ideal.span {PowerSeries.X ^ M}

private abbrev reduceAt (K : Type*) [Field K] (M : ℕ) :=
  Ideal.Quotient.mk (modulus K M)

private abbrev embedPS (K : Type*) [Field K] : K[X] →+* K⟦X⟧ :=
  coeToPowerSeries.ringHom

private theorem truncate_row (y : ℕ → K) (M : ℕ) :
    reduceAt K M (PowerSeries.mk y) = reduceAt K M (embedPS K (seqTrunc y M)) := by
  apply Ideal.Quotient.eq.mpr
  rw [modulus,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub,PowerSeries.coeff_mk]
  change y n - PowerSeries.coeff n ((seqTrunc y M : K[X]) : K⟦X⟧) = 0
  rw [coeff_coe,seqTrunc_coeff,ite_eq_left hn,sub_self]

private theorem truncate_polynomial (c : ℕ → ℕ → K) (d M : ℕ) :
    (powerSeriesBivPoly c d).map (reduceAt K M) =
      (bivTrunc c M d).map ((reduceAt K M).comp (embedPS K)) := by
  ext1 j
  rw [coeff_map,coeff_map,powerSeriesBivPoly_coeff,bivTrunc_coeff]
  split
  · exact truncate_row _ _
  · rw [map_zero,map_zero]

theorem resultant_coefficient (c : ℕ → ℕ → K) (d n : ℕ) :
    PowerSeries.coeff n (discrRes (powerSeriesBivPoly c d) d) = seriesDiscCoeff c d n := by
  let M := n+1
  let W := discrRes (bivTrunc c M d) d
  have he : reduceAt K M (discrRes (powerSeriesBivPoly c d) d) =
      reduceAt K M (embedPS K W) := by
    rw [discrRes_map,truncate_polynomial,← discrRes_map]
    rfl
  have h := Ideal.Quotient.eq.mp he
  rw [modulus,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff] at h
  have hh := h n (Nat.lt_succ_self _)
  rw [map_sub,sub_eq_zero] at hh
  exact hh.trans (coeff_coe W n)

theorem root_of_all_truncations (c : ℕ → ℕ → K) (d : ℕ) (y : ℕ → K)
    (hy : ∀ M, (X : K[X])^M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    (powerSeriesBivPoly c d).eval (PowerSeries.mk y) = 0 := by
  ext n
  let M := n+1
  have he : reduceAt K M ((powerSeriesBivPoly c d).eval (PowerSeries.mk y)) = 0 := by
    rw [← eval_map_apply,truncate_polynomial,truncate_row]
    change eval (((reduceAt K M).comp (embedPS K)) (seqTrunc y M)) _ = _
    rw [eval_map_apply,RingHom.comp_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [modulus,Ideal.mem_span_singleton]
    have h := map_dvd (embedPS K) (hy M)
    rw [map_pow] at h
    simpa only [show embedPS K X = PowerSeries.X from Polynomial.coe_X] using h
  rw [map_zero]
  have h := Ideal.Quotient.eq_zero_iff_mem.mp he
  rw [modulus,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff] at h
  exact h n (Nat.lt_succ_self _)

end Smale5.WildBranches
