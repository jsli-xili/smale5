/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! # The primitive defining relation, linear in the recovered coordinate -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial IsFractionRing

variable {R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
  [IsFractionRing R L]

section
variable [UniqueFactorizationMonoid R]

theorem primitive_relation (z : L) :
    (C (den R z : R) * X - C (num R z)).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro a ha
  have hc := (C_dvd_iff_dvd_coeff _ _).mp ha
  apply num_den_reduced R z
  · simpa [coeff_sub,coeff_C_mul] using hc 0
  · simpa [coeff_sub,coeff_C_mul] using hc 1

theorem primitive_relation_dvd {F : R[X]} {z : L} (hz : aeval z F = 0) :
    C (den R z : R) * X - C (num R z) ∣ F := by
  let i := algebraMap R L
  have hd : i (den R z : R) ≠ 0 :=
    (map_ne_zero_iff i (IsFractionRing.injective R L)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (den R z).2)
  have he : i (den R z : R) * z = i (num R z) := by
    rw [mul_comm]
    exact (eq_div_iff hd).mp (mk'_num_den' R z).symm
  have hl : (C (den R z : R) * X - C (num R z)).map i =
      C (i (den R z : R)) * (X - C z) := by
    rw [Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,map_X,mul_sub,← map_mul,he]
  have hdiv : X - C z ∣ F.map i := by
    rw [dvd_iff_isRoot,IsRoot,eval_map]
    exact hz
  apply (primitive_relation (R := R) z).dvd_of_fraction_map_dvd_fraction_map (K := L)
  rw [hl]
  obtain ⟨G,hG⟩ := hdiv
  refine ⟨C (i (den R z : R))⁻¹ * G,?_⟩
  change F.map i = _
  rw [hG,mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hd,map_one,one_mul]

end

/-- A zero constant coefficient gives no numerator bound. For a nonzero
root, delete all powers of X first and use the lowest nonzero coefficient. -/
theorem num_dvd_trailing [UniqueFactorizationMonoid R] {F : R[X]} {z : L}
    (hne : z ≠ 0) (hz : aeval z F = 0) : num R z ∣ F.coeff F.natTrailingDegree := by
  obtain ⟨G,hG⟩ : X ^ F.natTrailingDegree ∣ F :=
    X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h
  have he := coeff_X_pow_mul G F.natTrailingDegree 0
  rw [← hG,zero_add] at he
  rw [he]
  apply num_dvd_of_is_root (r := z)
  have hx := congrArg (aeval z) hG
  rw [hz,map_mul,map_pow,aeval_X] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left (pow_ne_zero _ hne)

end Smale5.Paper
