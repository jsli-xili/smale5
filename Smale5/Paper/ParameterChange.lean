/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Lemma4
import Mathlib.Tactic.LinearCombination

/-! # Invertible coordinate changes on the parameter line preserve birationality -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private theorem trans_parameter : Transcendental K ratFuncX := by
  rintro ⟨p,hp,hzero⟩
  have he : aeval ratFuncX p = algebraMap (Polynomial K) L p := by
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    rw [Polynomial.aeval_eq_sum_range,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def,map_mul,map_pow]
    rfl
  rw [he] at hzero
  exact hp (IsFractionRing.injective (Polynomial K) L (hzero.trans (map_zero _).symm))

private theorem scalar_alg (z : ℤ) : IsAlgebraic K (z : L) := by
  rw [← map_intCast (algebraMap K L) z]
  exact isAlgebraic_algebraMap _

theorem change_parameter (p q r s : ℤ) (hd : p*s-q*r ≠ 0) :
    let b := (r:L) * ratFuncX + s
    let t := ((p:L) * ratFuncX + q) / b
    b ≠ 0 ∧ ∃ φ : L →ₐ[K] L, φ ratFuncX = t ∧
      ∀ x y : L, IntermediateField.adjoin K ({x,y} : Set L) = ⊤ →
        IntermediateField.adjoin K ({φ x,φ y} : Set L) = ⊤ := by
  intro b t
  have hdL : (p:L)*s-(q:L)*r ≠ 0 := by exact_mod_cast hd
  have hb : b ≠ 0 := by
    intro hz
    by_cases hr : (r:L) = 0
    · have hsz : (s:L) = 0 := by simpa [b,hr] using hz
      apply hdL
      rw [hr,hsz,mul_zero,mul_zero,sub_zero]
    · have he : ratFuncX = -(s:L) / (r:L) := by
        apply (eq_div_iff hr).mpr
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left hz
      apply trans_parameter
      rw [he,div_eq_mul_inv]
      exact (scalar_alg s).neg.mul (scalar_alg r).inv
  have hden : (p:L)-r*t ≠ 0 := by
    intro hz
    apply hdL
    calc
      _ = ((p:L)-r*t)*b := by
        rw [sub_mul,mul_assoc,show t*b = (p:L)*ratFuncX+q from div_mul_cancel₀ _ hb]
        unfold b
        ring
      _ = 0 := by rw [hz,zero_mul]
  have hi : ratFuncX = ((s:L)*t - q) / ((p:L) - r*t) := by
    apply (eq_div_iff hden).mpr
    have hc : t * ((r:L)*ratFuncX+s) = (p:L)*ratFuncX+q := div_mul_cancel₀ _ hb
    linear_combination -hc
  have ht : Transcendental K t := by
    intro h
    apply trans_parameter
    rw [hi,div_eq_mul_inv]
    exact (((scalar_alg s).mul h).sub (scalar_alg q)).mul
      ((scalar_alg p).sub ((scalar_alg r).mul h)).inv
  have hj : Function.Injective (aeval t : K[X] →ₐ[K] L) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hn
    exact ht ⟨a,hn,ha⟩
  let φ : L →ₐ[K] L := IsFractionRing.liftAlgHom (g := (aeval t : K[X] →ₐ[K] L)) hj
  have hφ : φ ratFuncX = t :=
    (show φ ratFuncX = aeval t X from IsLocalization.lift_eq _ X).trans (aeval_X _)
  refine ⟨hb,φ,hφ,?_⟩
  intro x y he
  let S := IntermediateField.adjoin K ({φ x,φ y} : Set L)
  have hc : IntermediateField.adjoin K ({x,y} : Set L) ≤ S.comap φ := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    change φ z ∈ S
    rcases Set.mem_insert_iff.mp hz with hx | hy
    · rw [hx]; exact IntermediateField.mem_adjoin_pair_left K _ _
    · rw [Set.mem_singleton_iff.mp hy]; exact IntermediateField.mem_adjoin_pair_right K _ _
  have htS : t ∈ S := by
    rw [← hφ]
    exact hc (show ratFuncX ∈ IntermediateField.adjoin K ({x,y} : Set L) by rw [he]; trivial)
  apply adjoin_eq_top_of_ratFunc_X_mem
  change ratFuncX ∈ S
  rw [hi]
  exact div_mem (sub_mem (mul_mem (intCast_mem S s) htS) (intCast_mem S q))
    (sub_mem (intCast_mem S p) (mul_mem (intCast_mem S r) htS))

end Smale5.Paper
