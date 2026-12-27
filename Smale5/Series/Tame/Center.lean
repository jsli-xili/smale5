/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Centering the equation and separating a proper cluster -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {d : ℕ}

theorem shift_monic {A : Type*} [CommRing A] {f : A[X]} (h : f.Monic) (s : A) :
    (taylor s f).Monic := by
  rw [Monic, leadingCoeff_taylor]
  exact h

theorem shift_trace {A : Type*} [CommRing A] {f : A[X]} (h : f.Monic)
    (hf : f.natDegree = d) (hd : 0 < d) (s : A) :
    (taylor s f).coeff (d-1) = (d : A)*s + f.coeff (d-1) := by
  have he : hasseDeriv (d-1) f = C (d : A) * X + C (f.coeff (d-1)) := by
    ext i
    rw [hasseDeriv_coeff, coeff_add, coeff_C_mul_X, coeff_C]
    rcases i with _ | _ | i
    · simp
    · have hh := h.coeff_natDegree
      rw [hf] at hh
      have hc : d.choose (d-1) = d := by
        cases d with
        | zero => omega
        | succ n => exact Nat.choose_succ_self_right n
      simp only [show 1 + (d-1) = d by omega, hc, hh]
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.succ.succ + (d-1))]
      simp
  rw [taylor_coeff, he, eval_add, eval_mul, eval_C, eval_C, eval_X]

variable {k : Type*} [Field k]

theorem center {f : Polynomial (PowerSeries k)} (h : f.Monic) (hf : f.natDegree = d)
    (hd : 0 < d) (hk : (d : k) ≠ 0) :
    ∃ s, (taylor s f).coeff (d-1) = 0 := by
  refine ⟨PowerSeries.C (d : k)⁻¹ * (-f.coeff (d-1)), ?_⟩
  rw [shift_trace h hf hd, ← mul_assoc, ← map_natCast PowerSeries.C d, ← map_mul,
      mul_inv_cancel₀ hk, map_one, one_mul, neg_add_cancel]

/-- At every root of this specialization the translated polynomial has
a nonzero coefficient strictly below the top degree. -/
theorem shift_proper [IsAlgClosed k] {p : k[X]} (h : p.Monic) (hp : p.natDegree = d)
    (hd : 0 < d) (hk : (d : k) ≠ 0) (ht : p.coeff (d-1) = 0)
    (hb : ∃ j < d, p.coeff j ≠ 0) :
    ∃ x : k, (taylor x p).coeff 0 = 0 ∧ ∃ j < d, (taylor x p).coeff j ≠ 0 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree h.ne_zero, hp]; exact_mod_cast hd.ne')
  refine ⟨x, by rw [taylor_coeff_zero]; exact hx, ?_⟩
  by_cases he : x = 0
  · rwa [he, taylor_zero]
  · exact ⟨d-1, by omega, by rw [shift_trace h hp hd, ht, add_zero]; exact mul_ne_zero hk he⟩

end Smale5.TameBranches
