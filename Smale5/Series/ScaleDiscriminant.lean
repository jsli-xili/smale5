/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.RootImage
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Exact change in the derivative resultant under vertical scaling -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {d : ℕ}

theorem derivative_scale (P : A[X]) (s : A) :
    (P.scaleRoots s).derivative = P.derivative.scaleRoots s := by
  ext i
  rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,natDegree_derivative]
  rw [show P.natDegree-(i+1) = P.natDegree-1-i by omega,mul_right_comm]

theorem discrRes_scaleRoots {P : A[X]} (hd : P.natDegree = d) (s : A) :
    discrRes (P.scaleRoots s) d = s^(d*(d-1)) * discrRes P d := by
  have he := resultant_scaleRoots P P.derivative s
  rw [natDegree_scaleRoots,natDegree_scaleRoots,natDegree_derivative,hd] at he
  rw [discrRes,derivative_scale,discrRes]
  exact he

omit [CharZero A] in
theorem discrRes_X_power (hd : 2 ≤ d) : discrRes ((X : A[X])^d) d = 0 := by
  have ht := shiftRes_at_degree (fun _ : Fin d => (0 : A))
  have he : branchPoly (fun _ : Fin d => (0 : A)) = X^d := by simp [branchPoly]
  rw [← he,discrRes,← ht,shiftRes_split]
  simp only [sub_self,map_zero,add_zero,Finset.prod_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,coeff_X_pow]
  exact ite_eq_right (Nat.ne_of_lt (by
    calc d = d*1 := by rw [mul_one]
         _ < d*d := Nat.mul_lt_mul_of_pos_left hd (by omega)))

end Smale5.TameBranches
