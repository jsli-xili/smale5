/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A proper polynomial divisor at a non-pure specialization -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries

/-- Injectivity in Weierstrass preparation turns power series divisibility
back into polynomial divisibility, so the next induction step stays monic. -/
theorem preparation_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {f g : A[X]} {u : A⟦X⟧}
    (h : PowerSeries.IsWeierstrassFactorization (f : A⟦X⟧) g u) : g ∣ f := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  apply h.algEquivQuotient.injective
  rw [map_zero]
  change Ideal.Quotient.mk (Ideal.span {(f : A⟦X⟧)}) (f : A⟦X⟧) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))

variable {k : Type*} [Field k] {d : ℕ}

theorem smaller_factor (f : Polynomial (PowerSeries k))
    (h0 : (f.map PowerSeries.constantCoeff).coeff 0 = 0)
    (hj : ∃ j < d, (f.map PowerSeries.constantCoeff).coeff j ≠ 0) :
    ∃ g : Polynomial (PowerSeries k), g.Monic ∧ 0 < g.natDegree ∧
      g.natDegree < d ∧ g ∣ f := by
  let A := PowerSeries k
  let _ : IsAdicComplete (IsLocalRing.maximalIdeal A) A := by
    unfold A
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  let R := PowerSeries.map (IsLocalRing.residue A) (f : PowerSeries A)
  have he (i : ℕ) : PowerSeries.coeff i R = 0 ↔
      (f.map PowerSeries.constantCoeff).coeff i = 0 := by
    unfold R
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, IsLocalRing.residue_eq_zero_iff,
      coeff_map, ← RingHom.mem_ker, PowerSeries.ker_coeff_eq_max_ideal]
  obtain ⟨j, hj, hj'⟩ := hj
  have hn := mt (he j).mp hj'
  have hr : R ≠ 0 := fun h => hn (by rw [h, map_zero])
  obtain ⟨g,u,h⟩ := PowerSeries.exists_isWeierstrassFactorization hr
  refine ⟨g,h.isDistinguishedAt.monic,?_,?_,preparation_dvd h⟩
  · rw [PowerSeries.IsWeierstrassFactorization.natDegree_eq_toNat_order_map h]
    change 0 < R.order.toNat
    apply Nat.pos_of_ne_zero
    intro hz
    exact PowerSeries.coeff_order hr (by rw [hz]; exact (he 0).mpr h0)
  · rw [PowerSeries.IsWeierstrassFactorization.natDegree_eq_toNat_order_map h]
    exact lt_of_le_of_lt (by exact_mod_cast
      (show (R.order.toNat : ℕ∞) ≤ (j : ℕ∞) by
        rw [PowerSeries.coe_toNat_order hr]; exact PowerSeries.order_le _ hn)) hj

end Smale5.TameBranches
