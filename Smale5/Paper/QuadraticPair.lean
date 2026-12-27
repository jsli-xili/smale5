/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Denominator
import Mathlib.Data.Rat.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-! # The real and imaginary alternatives in Sections 2 and 3 -/
set_option autoImplicit false
namespace Smale5.Paper

theorem no_rational_direction {D : ℤ} (hD : ¬ IsSquare D)
    (u v : ℚ) (hne : u ≠ 0 ∨ v ≠ 0) : u^2 - D*v^2 ≠ 0 := by
  intro he
  have hv : v ≠ 0 := by
    intro hz
    rw [hz] at he hne
    simp at he
    exact hne.elim (fun h => h he) (fun h => h rfl)
  apply hD
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨u/v,?_⟩
  rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hv)]
  exact (sub_eq_zero.mp he).symm

theorem real_direction_iff {D : ℤ} (hD : ¬ IsSquare D) :
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ u^2 - D*v^2 = 0) ↔ 0 < D := by
  have hn : D ≠ 0 := by
    intro h
    exact hD ⟨0,by rw [h,mul_zero]⟩
  constructor
  · rintro ⟨u,v,huv,he⟩
    have hv : v ≠ 0 := by
      intro hz
      rw [hz] at he huv
      simp at he
      exact huv.elim (fun h => h he) (fun h => h rfl)
    by_contra! h
    have hneg : (D:ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne h hn)
    exact (mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hv)).not_ge
      ((sq_nonneg u).trans_eq (sub_eq_zero.mp he))
  · intro h
    have hd : 0 ≤ (D:ℝ) := by exact_mod_cast h.le
    exact ⟨Real.sqrt D,1,Or.inr one_ne_zero,by rw [Real.sq_sqrt hd]; ring⟩

/-- Each projective direction meets the nonzero norm conic in at most
two points. The statement includes the directions with a zero coordinate. -/
theorem norm_fibre {R : Type*} [Field R] {u v x y D t : R} (ht : t ≠ 0)
    (hu : u^2 - D*v^2 = t) (hx : x^2 - D*y^2 = t) (hdir : x*v = u*y) :
    (x = u ∧ y = v) ∨ (x = -u ∧ y = -v) := by
  have hscale : ∃ k : R, x = k*u ∧ y = k*v := by
    by_cases h : u = 0
    · have h' : v ≠ 0 := fun h0 => ht (by rw [← hu,h,h0]; ring)
      have x0 : x = 0 := (mul_eq_zero.mp (hdir.trans (by rw [h,zero_mul]))).resolve_right h'
      exact ⟨y/v,by rw [x0,h,mul_zero],(div_mul_cancel₀ _ h').symm⟩
    · refine ⟨x/u,(div_mul_cancel₀ _ h).symm,?_⟩
      rw [div_mul_eq_mul_div,eq_div_iff h,mul_comm y]
      exact hdir.symm
  obtain ⟨k,rfl,rfl⟩ := hscale
  have hk : k^2 = 1 := by
    apply mul_right_cancel₀ ht
    calc
      _ = (k*u)^2 - D*(k*v)^2 := by rw [← hu]; ring
      _ = _ := by rw [hx,one_mul]
  rcases sq_eq_one_iff.mp hk with he|he
  · left; simp [he]
  · right; simp [he]

end Smale5.Paper
