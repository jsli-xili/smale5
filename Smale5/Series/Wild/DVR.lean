/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Scaled
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The wild scaled coefficient theorem over a DVR and its fraction field -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open TameBranches
open scoped PowerSeries Polynomial

section
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O]

theorem leading_dvd {f : O⟦X⟧} {ν : ℕ} (hn : coeff ν f ≠ 0)
    (hl : ∀ i < ν, coeff i f = 0) (hm : ∀ i, coeff ν f ∣ coeff i f) :
    f ∣ C (coeff ν f) * X^ν := by
  obtain ⟨w,hw⟩ := X_pow_dvd_iff.mpr hl
  have hd (i : ℕ) : coeff ν f ∣ coeff i w := by
    have he := hm (i+ν)
    rwa [hw,coeff_X_pow_mul,← hw] at he
  choose b hb using hd
  let B := PowerSeries.mk b
  have he : w = C (coeff ν f) * B := by
    ext i
    rw [coeff_C_mul,show coeff i B = b i from coeff_mk _ _,hb]
  have hb0 : constantCoeff B = 1 := by
    have hh := congrArg (coeff ν) hw
    have h0 : coeff ν (X^ν*w) = coeff 0 w := by simpa using coeff_X_pow_mul w ν 0
    rw [h0,he,coeff_C_mul,coeff_zero_eq_constantCoeff_apply] at hh
    exact mul_left_cancel₀ hn (hh.symm.trans (mul_one _).symm)
  obtain ⟨u,hu⟩ := (isUnit_iff_constantCoeff.mpr (hb0.symm ▸ isUnit_one)).exists_right_inv
  refine ⟨u,?_⟩
  conv_rhs => rw [hw,he,mul_assoc,mul_assoc,hu,mul_one,mul_comm]

end

open Polynomial
variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] {d ν : ℕ}

theorem scaled_coefficient (hw : ¬ IsUnit (d.factorial : O))
    {P : O⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d) (hd0 : 0 < d)
    (hn : PowerSeries.coeff ν (discrRes P d) ≠ 0)
    (hl : ∀ i < ν, PowerSeries.coeff i (discrRes P d) = 0)
    (hmax : ∀ i, PowerSeries.coeff ν (discrRes P d) ∣ PowerSeries.coeff i (discrRes P d))
    {y : K⟦X⟧} (hy : (P.map (PowerSeries.map (algebraMap O K))).eval y = 0) (n : ℕ) :
    ∃ b : O, algebraMap O K b = (d.factorial : K)^(d * cost d n) *
        ((diagonal d n : K) * PowerSeries.coeff n y) := by
  let k := AlgebraicClosure K
  let f := algebraMap K k
  let φ := f.comp (algebraMap O K)
  have hi : Function.Injective φ := f.injective.comp (IsFractionRing.injective _ _)
  have hy' : (P.map (PowerSeries.map φ)).eval (PowerSeries.map f y) = 0 := by
    have h := congrArg (PowerSeries.map f) hy
    rw [← eval_map_apply,Polynomial.map_map,map_zero] at h
    have he : (PowerSeries.map f).comp (PowerSeries.map (algebraMap O K)) =
        PowerSeries.map φ := by
      ext a i
      simp only [RingHom.comp_apply,PowerSeries.coeff_map,φ]
    rw [he] at h
    exact h
  obtain ⟨Q,hQ,hx⟩ := scaled_monic φ hi hw hm hd hd0 hn (leading_dvd hn hl hmax) hy' n
  apply IsIntegrallyClosed.isIntegral_iff.mp
  refine ⟨Q,hQ,?_⟩
  apply f.injective
  rw [eval₂_eq_eval_map,← eval_map_apply,Polynomial.map_map,map_zero,
    map_mul,map_pow,map_natCast,map_mul,map_natCast]
  rw [PowerSeries.coeff_map] at hx
  exact hx

end Smale5.WildBranches
