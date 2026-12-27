/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.RootImage

/-! # The chain rule and simultaneous implicit derivatives over an arbitrary base ring -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
variable {A E : Type*} [CommRing A] [CommRing E] (g : A →+* E)
  (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
  (hA : ∀ a : A, ∃ a' : A, D (g a) = g a')

include hD in
theorem log_pow (z w : E) (m : ℕ) :
    z * D (z^m*w) = z^(m+1)*D w + (m : E)*D z*(z^m*w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ z m,mul_comm (z^m) z,mul_assoc z (z^m),
      hD z (z^m*w),mul_add,ih,Nat.cast_succ]
    ring

include hD hA in
theorem chain_polynomial (P : A[X]) :
    ∃ B : A[X], ∀ x : E, D ((P.map g).eval x) =
      (B.map g).eval x + ((P.derivative.map g).eval x) * D x := by
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨b,hb⟩ := hA a
    exact ⟨C b,fun x => by simp [hb]⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,fun x => ?_⟩
    simp only [Polynomial.map_add,eval_add,map_add,ha,hb]
    ring
  | monomial n a h =>
    obtain ⟨b,hb⟩ := h
    refine ⟨b*X,fun x => ?_⟩
    rw [pow_succ,← mul_assoc]
    generalize C a * X^n = Q at hb ⊢
    simp only [derivative_mul,derivative_X,mul_one,Polynomial.map_mul,map_X,eval_mul,
      eval_X,hD,hb,Polynomial.map_add,eval_add]
    ring

include hD hA in
theorem derivative_numerator {P : A[X]} {d : ℕ} (hd : P.natDegree = d) (hd0 : 0 < d) :
    ∃ V : A[X], ∀ x : E, (P.map g).eval x = 0 →
      (V.map g).eval x = g (discrRes P d) * D x := by
  obtain ⟨B,hB⟩ := chain_polynomial g D hD hA P
  obtain ⟨p,q,_,_,hp⟩ := exists_mul_add_mul_eq_C_resultant P P.derivative hd.le
    (by simpa [hd] using natDegree_derivative_le P : P.derivative.natDegree ≤ d-1)
    (Or.inl hd0.ne')
  refine ⟨-(B*q),fun x hx => ?_⟩
  have he := hB x
  rw [hx,map_zero] at he
  have hq := congrArg (fun z : A[X] => (z.map g).eval x) hp
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,hx,
    zero_mul,zero_add] at hq
  rw [discrRes,← hq,Polynomial.map_neg,Polynomial.map_mul,eval_neg,eval_mul,
    eq_neg_of_add_eq_zero_left he.symm]
  ring

end Smale5.WildBranches
