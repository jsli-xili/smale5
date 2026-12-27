/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GapResultant

/-! # The translated resultant and the ordinary derivative resultant -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] {d : ℕ}

omit [IsDomain A] in
theorem derivative_branch (r : Fin d → A) (i : Fin d) :
    (branchPoly r).derivative.eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  let f := fun j => X - C (r j)
  have he : branchPoly r = (X-C (r i)) * ∏ j ∈ Finset.univ.erase i, f j :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)).symm
  rw [he,derivative_mul,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self]
  simp [eval_prod,f]

theorem resultant_branch (r : Fin d → A) :
    (branchPoly r).resultant (branchPoly r).derivative d (d-1) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  let f := fun i => X - C (r i)
  have hdeg : (∏ i, f i).natDegree = d := by simp [f]
  have hg : (branchPoly r).derivative.natDegree ≤ d-1 := by
    simpa [branchPoly] using natDegree_derivative_le (branchPoly r)
  have hne : ∏ i, (f i).leadingCoeff ≠ 0 := by simp [f]
  have he := resultant_prod_left Finset.univ f (branchPoly r).derivative (d-1) hne hg
  rw [hdeg] at he
  refine he.trans (Finset.prod_congr rfl ?_)
  intro i _
  unfold f
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hg,derivative_branch]

theorem shiftRes_diagonal (r : Fin d → A) :
    shiftRes (branchPoly r) d =
      X ^ d * ∏ i, ∏ j ∈ Finset.univ.erase i, (X + C (r i - r j)) := by
  rw [shiftRes_split,Fintype.prod_prod_type]
  have he (i : Fin d) :
      ∏ j, (X + C (r i - r j)) =
        X * ∏ j ∈ Finset.univ.erase i, (X + C (r i - r j)) := by
    have ha := (Finset.mul_prod_erase Finset.univ (fun j => X + C (r i - r j))
      (Finset.mem_univ i)).symm
    rw [sub_self, map_zero, add_zero] at ha
    exact ha
  simp_rw [he]
  rw [Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,Fintype.card_fin]

theorem shiftRes_at_degree (r : Fin d → A) :
    (shiftRes (branchPoly r) d).coeff d =
      (branchPoly r).resultant (branchPoly r).derivative d (d-1) := by
  rw [shiftRes_diagonal,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,resultant_branch]
  simp [coeff_zero_prod]

variable {k : Type*} [Field k]

theorem eqCount_first (r : Fin d → PowerSeries k) (i : ℕ) (hi : i < eqCount r) :
    (shiftRes (branchPoly r) d).coeff i = 0 := by
  rw [shiftRes_factor r r (fun _ _ h => h),coeff_X_pow_mul',ite_eq_right hi.not_ge]

theorem degree_le_eqCount (r : Fin d → PowerSeries k) : d ≤ eqCount r := by
  by_contra! h
  have he := shiftRes_lead r
  rw [shiftRes_diagonal,coeff_X_pow_mul',ite_eq_right h.not_ge] at he
  exact reducedProduct_ne r he.symm

theorem eqCount_eq_degree_iff (r : Fin d → PowerSeries k) :
    eqCount r = d ↔ (branchPoly r).resultant (branchPoly r).derivative d (d-1) ≠ 0 := by
  rw [← shiftRes_at_degree]
  constructor
  · intro h
    rw [← show (shiftRes (branchPoly r) d).coeff (eqCount r) =
          (shiftRes (branchPoly r) d).coeff d by rw [h],shiftRes_lead]
    exact reducedProduct_ne r
  · intro h
    exact (degree_le_eqCount r).eq_of_not_lt (fun hlt => h (eqCount_first r d hlt)) |>.symm

end Smale5.TameBranches
