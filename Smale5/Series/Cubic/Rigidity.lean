/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rigidity of A P³ + B Q² = D X^n when one constant term is nonzero

Logarithmic differentiation gives two weighted Euler equations. Degree
comparison forces both to vanish. In positive characteristic the zero
derivatives allow descent by polynomial contraction with the characteristic.
No perfectness of the coefficient field is required.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicRigidity
open Polynomial
variable {k : Type*} [Field k] {P Q : k[X]} {A B D : k} {n : ℕ}

private lemma coprime_monomial (h : P.eval 0 ≠ 0) (hD : D ≠ 0) :
    IsCoprime P (C D * X^n) := by
  apply (isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hD).map C) _ _).mpr
  apply IsCoprime.pow_right
  apply IsCoprime.symm
  apply (irreducible_X.coprime_iff_not_dvd).mpr
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  exact h

private lemma coprime_pair (hD : D ≠ 0)
    (h0 : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0)
    (he : C A * P^3 + C B * Q^2 = C D * X^n) : IsCoprime P Q := by
  rcases h0 with hp | hq
  · have hc := coprime_monomial (n := n) hp hD
    rw [← he] at hc
    obtain ⟨u,v,h⟩ := hc
    refine ⟨u + v * C A * P^2, v * C B * Q, ?_⟩
    linear_combination h
  · have hc := coprime_monomial (n := n) hq hD
    rw [← he] at hc
    obtain ⟨u,v,h⟩ := hc
    refine ⟨v * C A * P^2, u + v * C B * Q, ?_⟩
    linear_combination h

private def euler (m n : ℕ) (p : k[X]) : k[X] :=
  C (m : k) * (X * derivative p) - C (n : k) * p

private lemma euler_degree (m n : ℕ) (p : k[X]) :
    (euler m n p).natDegree ≤ p.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_)
    (natDegree_C_mul_le _ _))
  by_cases hp : p.natDegree = 0
  · rw [derivative_of_natDegree_zero hp, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    have := natDegree_derivative_lt hp
    omega

private lemma euler_identity (he : C A * P^3 + C B * Q^2 = C D * X^n) :
    C A * P^2 * euler 3 n P + C B * Q * euler 2 n Q = 0 := by
  have ht : X * derivative (C D * X^n) = C (n : k) * (C D * X^n) := by
    cases n with
    | zero => simp
    | succ i =>
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, pow_succ]
      ring
  rw [← he, derivative_add, derivative_C_mul, derivative_C_mul,
    derivative_pow, derivative_pow] at ht
  unfold euler
  change X * (C A * (C ((3 : ℕ) : k) * P^2 * derivative P) +
    C B * (C ((2 : ℕ) : k) * Q^1 * derivative Q)) = _ at ht
  linear_combination ht

private lemma euler_vanish (hA : A ≠ 0) (hB : B ≠ 0)
    (hcop : IsCoprime P Q) (he : C A * P^3 + C B * Q^2 = C D * X^n)
    (hpos : 0 < P.natDegree + Q.natDegree) :
    euler 3 n P = 0 ∧ euler 2 n Q = 0 := by
  have heq := euler_identity he
  have hp : Q ∣ euler 3 n P := by
    have hc : IsCoprime Q (C A * P^2) :=
      (isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hA).map C) _ _).mpr
        hcop.symm.pow_right
    apply hc.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_left heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hq : P^2 ∣ euler 2 n Q := by
    have hc : IsCoprime (P^2) (C B * Q) :=
      (isCoprime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr hB).map C) _ _).mpr
        hcop.pow_left
    apply hc.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_right heq]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hleft : euler 3 n P = 0 ∨ euler 2 n Q = 0 := by
    by_contra! h
    have hp' := (natDegree_le_of_dvd hp h.1).trans (euler_degree 3 n P)
    have hq' := (natDegree_le_of_dvd hq h.2).trans (euler_degree 2 n Q)
    rw [natDegree_pow] at hq'
    omega
  rcases hleft with h | h
  · refine ⟨h, ?_⟩
    by_cases hz : Q = 0
    · simp [euler, hz]
    rw [h, mul_zero, zero_add] at heq
    exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (C_ne_zero.mpr hB) hz)
  · refine ⟨?_, h⟩
    by_cases hz : P = 0
    · simp [euler, hz]
    rw [h, mul_zero, add_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left
      (mul_ne_zero (C_ne_zero.mpr hA) (pow_ne_zero _ hz))

private lemma euler_at_zero {m : ℕ} (h : euler m n P = 0)
    (hp : P.eval 0 ≠ 0) : (n : k) = 0 := by
  have hv := congrArg (eval (0 : k)) h
  simp [euler, hp] at hv
  exact hv

private lemma derivative_vanish {m : ℕ} (h : euler m n P = 0)
    (hm : (m : k) ≠ 0) (hn : (n : k) = 0) : derivative P = 0 := by
  rw [euler, hn, map_zero, zero_mul, sub_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hm))).resolve_left X_ne_zero

/-- A nonzero monomial cannot be a weighted sum of a nonconstant cube and
square with no common zero at the origin, in characteristic prime to six. -/
theorem degree_sum_zero (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (h0 : P.eval 0 ≠ 0 ∨ Q.eval 0 ≠ 0)
    (he : C A * P^3 + C B * Q^2 = C D * X^n) :
    P.natDegree + Q.natDegree = 0 := by
  classical
  generalize hN : P.natDegree + Q.natDegree = N
  induction N using Nat.strong_induction_on generalizing P Q n with
  | h N ih =>
    by_contra hn
    have hpos : 0 < P.natDegree + Q.natDegree := hN.symm ▸ Nat.pos_of_ne_zero hn
    obtain ⟨hP,hQ⟩ := euler_vanish hA hB (coprime_pair hD h0 he) he hpos
    have hn0 : (n : k) = 0 := h0.elim (euler_at_zero hP) (euler_at_zero hQ)
    have hpd := derivative_vanish hP (by simpa using h3) hn0
    have hqd := derivative_vanish hQ (by simpa using h2) hn0
    let p := ringChar k
    have hp : p ≠ 0 := by
      intro hp0
      letI : CharZero k := (CharP.ringChar_zero_iff_CharZero k).mp hp0
      exact hn (hN.symm.trans (by rw [derivative_eq_zero.mp hpd, derivative_eq_zero.mp hqd]))
    have hprime := CharP.char_prime_of_ne_zero k hp
    have hdvd : p ∣ n := (CharP.cast_eq_zero_iff k p n).mp hn0
    let P' := contract p P
    let Q' := contract p Q
    have hp' : expand k p P' = P := expand_contract p hpd hp
    have hq' : expand k p Q' = Q := expand_contract p hqd hp
    have hN' : (P'.natDegree + Q'.natDegree) * p = N := by
      rw [add_mul, ← natDegree_expand p P', ← natDegree_expand p Q', hp', hq', hN]
    have hlt : P'.natDegree + Q'.natDegree < N := by
      have hsum : 0 < P'.natDegree + Q'.natDegree := Nat.pos_of_ne_zero (fun hz => by
        rw [hz, zero_mul] at hN'; exact hn hN'.symm)
      exact (lt_mul_of_one_lt_right hsum hprime.one_lt).trans_eq hN'
    have h0' : P'.eval 0 ≠ 0 ∨ Q'.eval 0 ≠ 0 := by
      rw [← hp', ← hq', expand_eval, expand_eval, zero_pow hp] at h0
      exact h0
    have he' : C A * P'^3 + C B * Q'^2 = C D * X^(n/p) := by
      apply expand_injective (R := k) (Nat.pos_of_ne_zero hp)
      rw [map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        expand_C, expand_C, expand_C, expand_X, hp', hq', ← pow_mul, Nat.mul_div_cancel' hdvd]
      exact he
    have hz := ih _ hlt h0' he' rfl
    rw [hz, zero_mul] at hN'
    exact hn hN'.symm

end Smale5.CubicRigidity
