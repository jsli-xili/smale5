/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalPrefixSingular
import Smale5.Local.HenselTailBound

/-! # Factorization at a formal root

Factoring off a formal root relates the order of the derivative to the order of the
discriminant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace Smale5

/-! ### 1. Linear-Factor Resultant and Synthetic Division Identities -/

/-- For any nontrivial commutative ring `R`, `a : R`, and `Q : R[X]` with `Q.natDegree ≤ n`,
`(X - C a).resultant Q 1 n = Q.eval a`. -/
lemma resultant_X_sub_C_left_eq_eval {R : Type*} [CommRing R] [Nontrivial R] (a : R) (Q : R[X])
    {n : ℕ} (hQ : Q.natDegree ≤ n) :
    (Polynomial.X - Polynomial.C a).resultant Q 1 n = Q.eval a := by
  have hmon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
  have hdeg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  rcases eq_or_ne n 0 with rfl | hn0
  · have hQ0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQ
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
    rw [hQC, Polynomial.resultant_C_right, Polynomial.eval_C]
    simp
  · have hdiv : Q = (Polynomial.X - Polynomial.C a) * (Q /ₘ (Polynomial.X - Polynomial.C a)) +
        Polynomial.C (Q.eval a) := by
      have h := (Polynomial.modByMonic_add_div Q (Polynomial.X - Polynomial.C a)).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
      exact h
    have hquot_deg : (Q /ₘ (Polynomial.X - Polynomial.C a)).natDegree + 1 ≤ n := by
      rw [Polynomial.natDegree_divByMonic Q hmon, hdeg]
      omega
    conv_lhs => rw [hdiv, add_comm]
    rw [Polynomial.resultant_add_mul_right (Polynomial.X - Polynomial.C a)
      (Polynomial.C (Q.eval a)) (Q /ₘ (Polynomial.X - Polynomial.C a)) 1 n hquot_deg (le_of_eq hdeg)]
    rw [Polynomial.resultant_C_right (f := Polynomial.X - Polynomial.C a) (r := Q.eval a)
      (m := 1) (n := n)]
    simp

/-- Exact derivative-quotient identity: for any polynomial `G : R[X]` and `a : R`,
`G.derivative.eval a = (G /ₘ (X - C a)).eval a`. -/
lemma deriv_eval_eq_divByMonic_eval {R : Type*} [CommRing R] (G : R[X]) (a : R) :
    G.derivative.eval a = (G /ₘ (Polynomial.X - Polynomial.C a)).eval a := by
  have hdiv : G = (Polynomial.X - Polynomial.C a) * (G /ₘ (Polynomial.X - Polynomial.C a)) +
      Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G (Polynomial.X - Polynomial.C a)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hderiv : G.derivative = (G /ₘ (Polynomial.X - Polynomial.C a)) +
      (Polynomial.X - Polynomial.C a) * (G /ₘ (Polynomial.X - Polynomial.C a)).derivative := by
    conv_lhs => rw [hdiv]
    simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C]
  rw [hderiv]
  simp [Polynomial.eval_add, Polynomial.eval_mul]

/-- The quotient `G /ₘ (X - C a)` of a monic polynomial `G` of degree `d ≥ 1` is monic of degree
`d - 1`. -/
lemma monic_and_natDegree_divByMonic_X_sub_C {R : Type*} [CommRing R] [Nontrivial R]
    {G : R[X]} {d : ℕ} (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d) (a : R) :
    (G /ₘ (Polynomial.X - Polynomial.C a)).Monic ∧
    (G /ₘ (Polynomial.X - Polynomial.C a)).natDegree = d - 1 := by
  have hL_mon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
  have hL_deg : (Polynomial.X - Polynomial.C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  have hQ_deg : (G /ₘ (Polynomial.X - Polynomial.C a)).natDegree = d - 1 := by
    rw [Polynomial.natDegree_divByMonic G hL_mon, hL_deg, hdeg]
  have hdiv : G = (Polynomial.X - Polynomial.C a) * (G /ₘ (Polynomial.X - Polynomial.C a)) +
      Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G (Polynomial.X - Polynomial.C a)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hQ_mon : (G /ₘ (Polynomial.X - Polynomial.C a)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
    have hc := congrArg (fun p : R[X] => p.coeff d) hdiv
    have hd_succ : d = (d - 1) + 1 := by omega
    rw [Polynomial.coeff_add, hd_succ, Polynomial.coeff_C_succ, add_zero, sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hc
    have hgt : (G /ₘ (Polynomial.X - Polynomial.C a)).coeff ((d - 1) + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; omega)
    rw [hgt, mul_zero, sub_zero] at hc
    have hGlc : G.coeff ((d - 1) + 1) = 1 := by
      rw [← hd_succ, ← hdeg]; exact hmon.leadingCoeff
    rw [hGlc] at hc
    exact hc.symm
  exact ⟨hQ_mon, hQ_deg⟩

/-! ### 2. Discriminant-Quotient Resultant Congruence Modulo `X^M` -/

/-- **Discriminant-Quotient Resultant Congruence**:
If `G ∈ K[T][Y]` is monic of degree `d ≥ 1` and `a : K[T]` satisfies `X^M ∣ G.eval a`, then letting
`Q = G /ₘ (Y - C a)` (monic of degree `d - 1`), we have:
`X^M ∣ G.resultant G.derivative d (d - 1) - (-1)^(d - 1) * (G.derivative.eval a)^2 * Q.resultant Q.derivative (d - 1) (d - 2)`. -/
theorem resultant_mod_X_pow_eq_deriv_sq_mul_quot {K : Type*} [Field K]
    {d M : ℕ} {G : Polynomial (Polynomial K)} {a : Polynomial K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hroot : (Polynomial.X : Polynomial K) ^ M ∣ G.eval a) :
    let Q := G /ₘ (Polynomial.X - Polynomial.C a)
    (Polynomial.X : Polynomial K) ^ M ∣
      G.resultant G.derivative d (d - 1) -
        (-1 : Polynomial K) ^ (d - 1) * (G.derivative.eval a) ^ 2 *
          Q.resultant Q.derivative (d - 1) (d - 2) := by
  intro Q
  set L : Polynomial (Polynomial K) := Polynomial.X - Polynomial.C a
  have hL_mon : L.Monic := Polynomial.monic_X_sub_C a
  have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C a
  obtain ⟨hQ_mon, hQ_deg⟩ := monic_and_natDegree_divByMonic_X_sub_C hd hmon hdeg a
  have hdiv : G = L * Q + Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G L).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hcongr : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ G.coeff j - (L * Q).coeff j := by
    intro j
    rw [hdiv, Polynomial.coeff_add, add_sub_cancel_left, Polynomial.coeff_C]
    split_ifs
    · exact hroot
    · exact dvd_zero _
  have hdvd_res := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := M) hcongr
  -- Compute `(L * Q).resultant (L * Q).derivative d (d - 1)` via `resultant_mul_deriv`.
  have hprod := resultant_mul_deriv (F := L) (H := Q) (m := 1) (n := d - 1)
    (le_refl 1) hL_mon hQ_mon hL_deg hQ_deg
  have h1d : 1 + (d - 1) = d := by omega
  rw [h1d] at hprod
  have hL_deriv_res : L.resultant L.derivative 1 0 = 1 := by
    have hLd : L.derivative = 1 := by simp [L]
    rw [hLd]
    simp
  have hLQ_res : L.resultant Q 1 (d - 1) = G.derivative.eval a := by
    rw [resultant_X_sub_C_left_eq_eval a Q (le_of_eq hQ_deg)]
    exact (deriv_eval_eq_divByMonic_eval G a).symm
  have hprod_simp : (L * Q).resultant (L * Q).derivative d (d - 1) =
      (-1 : Polynomial K) ^ (d - 1) * (G.derivative.eval a) ^ 2 *
        Q.resultant Q.derivative (d - 1) (d - 2) := by
    rw [hprod, one_mul, hL_deriv_res, mul_one, hLQ_res]
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [hsub]
    ring
  rw [hprod_simp] at hdvd_res
  exact hdvd_res

/-! ### 3. Universal Derivative-Order Bound `2 * r ≤ ν` and Leading-Coefficient Factorization -/

/-- **Universal Sharp Derivative-Order Bound (`2 * r ≤ ν`) & Exact Leading Factorization**:
For **all** `d ≥ 1`, **all** `ν : ℕ`, any monic `G ∈ K[T][Y]` of degree `d` with exact discriminant
order `ν`, and any formal power series root `y : ℕ → K` of `G`:
letting `r = ord_T(G'(T, y(T)))`, `c_r = [T^r] G'(T, y(T)) ≠ 0`, and
`Q = G /ₘ (Y - C (seqTrunc y (ν + 1)))`, we have:
1. `2 * r ≤ ν`,
2. `∀ k < ν - 2 * r, (Q.resultant Q.derivative (d - 1) (d - 2)).coeff k = 0`, and
3. `(G.resultant G.derivative d (d - 1)).coeff ν = (-1)^(d - 1) * c_r^2 * (Q.resultant Q.derivative (d - 1) (d - 2)).coeff (ν - 2 * r)`. -/
theorem formal_root_discriminant_factorization {K : Type*} [Field K]
    {d ν r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hr_ne : (G.derivative.eval (seqTrunc y (ν + 1))).coeff r ≠ 0)
    (hr_lt : ∀ k < r, (G.derivative.eval (seqTrunc y (ν + 1))).coeff k = 0) :
    let Q := G /ₘ (Polynomial.X - Polynomial.C (seqTrunc y (ν + 1)))
    let ΔQ := Q.resultant Q.derivative (d - 1) (d - 2)
    let c_r := (G.derivative.eval (seqTrunc y (ν + 1))).coeff r
    2 * r ≤ ν ∧
    (∀ k < ν - 2 * r, ΔQ.coeff k = 0) ∧
    (G.resultant G.derivative d (d - 1)).coeff ν = (-1 : K) ^ (d - 1) * c_r ^ 2 * ΔQ.coeff (ν - 2 * r) := by
  intro Q ΔQ c_r
  set a : Polynomial K := seqTrunc y (ν + 1)
  set P : Polynomial K := G.derivative.eval a
  set ΔG : Polynomial K := G.resultant G.derivative d (d - 1)
  have hdvd_congr : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣
      ΔG - (-1 : Polynomial K) ^ (d - 1) * P ^ 2 * ΔQ :=
    resultant_mod_X_pow_eq_deriv_sq_mul_quot hd hmon hdeg (hroot (ν + 1))
  have hcoeff_eq : ∀ k ≤ ν, ΔG.coeff k = ((-1 : Polynomial K) ^ (d - 1) * P ^ 2 * ΔQ).coeff k := by
    intro k hk
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd_congr) k (by omega)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  have hsign_coeff : ∀ (p : Polynomial K) (k : ℕ),
      ((-1 : Polynomial K) ^ (d - 1) * p).coeff k = (-1 : K) ^ (d - 1) * p.coeff k := by
    intro p k
    have h1 : (-1 : Polynomial K) ^ (d - 1) = Polynomial.C ((-1 : K) ^ (d - 1)) := by
      rw [map_pow, map_neg, map_one]
    rw [h1, Polynomial.coeff_C_mul]
  -- Write `P = X^r * P₁` with `P₁.coeff 0 = c_r`.
  have hP_dvd : (Polynomial.X : Polynomial K) ^ r ∣ P := by
    rw [Polynomial.X_pow_dvd_iff]; exact hr_lt
  obtain ⟨P₁, hP₁⟩ := hP_dvd
  have hP₁_0 : P₁.coeff 0 = c_r := by
    have h := congrArg (fun p : Polynomial K => p.coeff r) hP₁
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl r), Nat.sub_self] at h
    exact h.symm
  -- Rewrite `P^2 * ΔQ = X^(2 * r) * (P₁^2 * ΔQ)`.
  have hPsq : P ^ 2 * ΔQ = (Polynomial.X : Polynomial K) ^ (2 * r) * (P₁ ^ 2 * ΔQ) := by
    rw [hP₁, mul_pow, ← pow_mul, mul_comm r 2, mul_assoc]
  -- 1. Prove `2 * r ≤ ν`.
  have h2r_le : 2 * r ≤ ν := by
    by_contra hgt
    push Not at hgt
    have hν := hcoeff_eq ν (le_refl ν)
    rw [mul_assoc, hsign_coeff, hPsq, Polynomial.coeff_X_pow_mul'] at hν
    have hnot : ¬ (2 * r ≤ ν) := by omega
    rw [ite_eq_right hnot, mul_zero] at hν
    exact hΔ_ne hν
  -- 2. Prove `∀ k < ν - 2 * r, ΔQ.coeff k = 0` by strong induction on `k`.
  have hΔQ_lt : ∀ k < ν - 2 * r, ΔQ.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hidx_lt : 2 * r + k < ν := by omega
      have h0 : ΔG.coeff (2 * r + k) = 0 := hΔ_lt (2 * r + k) hidx_lt
      rw [hcoeff_eq (2 * r + k) (le_of_lt hidx_lt), mul_assoc, hsign_coeff, hPsq,
        Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right (2 * r) k),
        Nat.add_sub_cancel_left] at h0
      have hsign_ne : (-1 : K) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hprod0 : (P₁ ^ 2 * ΔQ).coeff k = 0 := (mul_eq_zero.mp h0).resolve_left hsign_ne
      rw [Polynomial.coeff_mul] at hprod0
      have hsum_single : ∑ x ∈ Finset.antidiagonal k, (P₁ ^ 2).coeff x.1 * ΔQ.coeff x.2 =
          (P₁ ^ 2).coeff 0 * ΔQ.coeff k := by
        rw [Finset.sum_eq_single (0, k)]
        · intro x hx hne
          rw [Finset.mem_antidiagonal] at hx
          have hx2_lt : x.2 < k := by
            rcases eq_or_ne x.1 0 with hx1 | hx1
            · exfalso; apply hne; ext
              · exact hx1
              · omega
            · omega
          rw [ih x.2 hx2_lt (by omega), mul_zero]
        · intro hmem
          exfalso; apply hmem
          rw [Finset.mem_antidiagonal]; omega
      rw [hsum_single] at hprod0
      have hP1sq0 : (P₁ ^ 2).coeff 0 = c_r ^ 2 := by
        rw [sq, Polynomial.mul_coeff_zero, hP₁_0, sq]
      rw [hP1sq0] at hprod0
      exact (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero 2 hr_ne)
  -- 3. Prove `ΔG.coeff ν = (-1)^(d - 1) * c_r^2 * ΔQ.coeff (ν - 2 * r)`.
  have hΔG_eq : ΔG.coeff ν = (-1 : K) ^ (d - 1) * c_r ^ 2 * ΔQ.coeff (ν - 2 * r) := by
    have hν := hcoeff_eq ν (le_refl ν)
    rw [mul_assoc, hsign_coeff, hPsq, Polynomial.coeff_X_pow_mul', ite_eq_left h2r_le] at hν
    rw [Polynomial.coeff_mul] at hν
    have hsum_single : ∑ x ∈ Finset.antidiagonal (ν - 2 * r), (P₁ ^ 2).coeff x.1 * ΔQ.coeff x.2 =
        (P₁ ^ 2).coeff 0 * ΔQ.coeff (ν - 2 * r) := by
      rw [Finset.sum_eq_single (0, ν - 2 * r)]
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        have hx2_lt : x.2 < ν - 2 * r := by
          rcases eq_or_ne x.1 0 with hx1 | hx1
          · exfalso; apply hne; ext
            · exact hx1
            · omega
          · omega
        rw [hΔQ_lt x.2 hx2_lt, mul_zero]
      · intro hmem
        exfalso; apply hmem
        rw [Finset.mem_antidiagonal]; omega
    rw [hsum_single] at hν
    have hP1sq0 : (P₁ ^ 2).coeff 0 = c_r ^ 2 := by
      rw [sq, Polynomial.mul_coeff_zero, hP₁_0, sq]
    rw [hP1sq0] at hν
    rw [hν, mul_assoc]
  exact ⟨h2r_le, hΔQ_lt, hΔG_eq⟩

/-- **Universal Sharp Bound `2 * r ≤ ν`** (standalone statement). -/
theorem two_mul_deriv_order_le_nu {K : Type*} [Field K]
    {d ν r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hr_ne : (G.derivative.eval (seqTrunc y (ν + 1))).coeff r ≠ 0)
    (hr_lt : ∀ k < r, (G.derivative.eval (seqTrunc y (ν + 1))).coeff k = 0) :
    2 * r ≤ ν :=
  (formal_root_discriminant_factorization hd hmon hdeg hΔ_ne hΔ_lt hroot hr_ne hr_lt).1

/-- Immediate corollary: for all `d ≥ 1` and all `ν ≤ 3`, the derivative order satisfies `r ≤ 1`. -/
theorem deriv_order_le_one_of_nu_le_three {K : Type*} [Field K]
    {d ν r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hν : ν ≤ 3)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hΔ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hr_ne : (G.derivative.eval (seqTrunc y (ν + 1))).coeff r ≠ 0)
    (hr_lt : ∀ k < r, (G.derivative.eval (seqTrunc y (ν + 1))).coeff k = 0) :
    r ≤ 1 := by
  have h2r := two_mul_deriv_order_le_nu hd hmon hdeg hΔ_ne hΔ_lt hroot hr_ne hr_lt
  omega

/-! ### 4. Valuation Bound on `P /ₘ (X - C a)` and Exact `ν = 2 * r` Bound for All `d ≥ 1`, All `r` -/

section ValBounds

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- If `P ∈ O_v[Y]` and `v a ≤ 1`, then the synthetic-division quotient `P /ₘ (Y - C a)` also
lies in `O_v[Y]`. -/
lemma val_divByMonic_X_sub_C_le_one {P : Polynomial K} {a : K}
    (hP : ∀ j, v (P.coeff j) ≤ 1) (ha : v a ≤ 1) :
    ∀ j, v ((P /ₘ (Polynomial.X - Polynomial.C a)).coeff j) ≤ 1 := by
  set Q := P /ₘ (Polynomial.X - Polynomial.C a)
  have hdiv : P = (Polynomial.X - Polynomial.C a) * Q + Polynomial.C (P.eval a) := by
    have h := (Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C a)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  -- Induct downward from `Q.natDegree + 1` using `P.coeff (j + 1) = Q.coeff j - a * Q.coeff (j + 1)`.
  have hstep : ∀ k, v (Q.coeff (Q.natDegree + 1 - k)) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      rw [Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), map_zero]
      exact zero_le
    | succ k ih =>
      by_cases hk : k ≤ Q.natDegree
      · set j := Q.natDegree + 1 - (k + 1)
        have hj1 : j + 1 = Q.natDegree + 1 - k := by omega
        have hcoeff := congrArg (fun p : Polynomial K => p.coeff (j + 1)) hdiv
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, sub_mul,
          Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hcoeff
        have hQj : Q.coeff j = P.coeff (j + 1) + a * Q.coeff (j + 1) := by
          linear_combination -hcoeff
        rw [hQj]
        refine le_trans (v.map_add _ _) (max_le (hP (j + 1)) ?_)
        rw [map_mul, hj1]
        simpa using mul_le_mul' ha ih
      · have hzero : Q.natDegree + 1 - (k + 1) = 0 := by omega
        have hzero_prev : Q.natDegree + 1 - k = 0 := by omega
        rw [hzero]
        rw [hzero_prev] at ih
        exact ih
  intro j
  by_cases hj : j ≤ Q.natDegree + 1
  · have h := hstep (Q.natDegree + 1 - j)
    have hsub : Q.natDegree + 1 - (Q.natDegree + 1 - j) = j := by omega
    rwa [hsub] at h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    exact zero_le

/-- **Exact Maximal-Derivative-Order Lower Bound (`ν = 2 * r`, all `d ≥ 1`, all `r : ℕ`)**:
Whenever `ν = 2 * r` (the maximal possible derivative order for discriminant order `ν`),
the leading coefficient `c_r = [T^r] G'(T, y(T))` unconditionally satisfies:
`v ((G.resultant G.derivative d (d - 1)).coeff (2 * r)) ≤ v c_r ^ 2`. -/
theorem val_delta_le_deriv_sq_of_nu_eq_two_mul_r
    {d r : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ_ne : (G.resultant G.derivative d (d - 1)).coeff (2 * r) ≠ 0)
    (hΔ_lt : ∀ k < 2 * r, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hr_ne : (G.derivative.eval (seqTrunc y (2 * r + 1))).coeff r ≠ 0)
    (hr_lt : ∀ k < r, (G.derivative.eval (seqTrunc y (2 * r + 1))).coeff k = 0) :
    v ((G.resultant G.derivative d (d - 1)).coeff (2 * r)) ≤
      v ((G.derivative.eval (seqTrunc y (2 * r + 1))).coeff r) ^ 2 := by
  have hfact := formal_root_discriminant_factorization hd hmon hdeg hΔ_ne hΔ_lt hroot
    hr_ne hr_lt
  obtain ⟨_, _, hδ_eq⟩ := hfact
  rw [Nat.sub_self] at hδ_eq
  set a : Polynomial K := seqTrunc y (2 * r + 1)
  set Q : Polynomial (Polynomial K) := G /ₘ (Polynomial.X - Polynomial.C a)
  -- `Q.map (evalRingHom 0) = (G.map (evalRingHom 0)) /ₘ (X - C (y 0))`.
  set ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
  have ha0 : ev0 a = y 0 := by
    change a.eval 0 = y 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
  have hdiv : G = (Polynomial.X - Polynomial.C a) * Q + Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G (Polynomial.X - Polynomial.C a)).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hGeval0 : ev0 (G.eval a) = 0 := by
    change (G.eval a).eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact (Polynomial.X_pow_dvd_iff.mp (hroot (2 * r + 1))) 0 (by omega)
  have hG0_root : (G.map ev0).eval (y 0) = 0 := by
    have h2 : (G.map ev0).eval (ev0 a) = ev0 (G.eval a) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [← ha0, h2, hGeval0]
  have hQ0_eq : Q.map ev0 = (G.map ev0) /ₘ (Polynomial.X - Polynomial.C (y 0)) := by
    have hmap_div := congrArg (Polynomial.map ev0) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C, ha0, hGeval0, map_zero, add_zero] at hmap_div
    have hL0_mon : (Polynomial.X - Polynomial.C (y 0)).Monic := Polynomial.monic_X_sub_C (y 0)
    have hdiv0 : G.map ev0 = (Polynomial.X - Polynomial.C (y 0)) *
        ((G.map ev0) /ₘ (Polynomial.X - Polynomial.C (y 0))) := by
      have h := (Polynomial.modByMonic_add_div (G.map ev0) (Polynomial.X - Polynomial.C (y 0))).symm
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hG0_root, map_zero, zero_add] at h
      exact h
    have hmul_eq : (Polynomial.X - Polynomial.C (y 0)) * (Q.map ev0) =
        (Polynomial.X - Polynomial.C (y 0)) *
          ((G.map ev0) /ₘ (Polynomial.X - Polynomial.C (y 0))) := by
      rw [← hmap_div, ← hdiv0]
    exact mul_left_cancel₀ hL0_mon.ne_zero hmul_eq
  -- Show `v (y 0) ≤ 1` since `y 0` is a root of the monic `O_v`-integral polynomial `G.map ev0`.
  have hG0_mon : (G.map ev0).Monic := hmon.map ev0
  have hG0_v : ∀ j, v ((G.map ev0).coeff j) ≤ 1 := by
    intro j; rw [Polynomial.coeff_map]
    change v ((G.coeff j).eval 0) ≤ 1
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hG j 0
  have hy0_v : v (y 0) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdeg0 : (G.map ev0).natDegree = d := by
      have hlc : G.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      have hle : (G.map ev0).natDegree ≤ d := by rw [← hdeg]; exact Polynomial.natDegree_map_le
      have hge : d ≤ (G.map ev0).natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Polynomial.coeff_map, hlc, map_one]; exact one_ne_zero
      omega
    have hsum : (y 0) ^ d = -(∑ j ∈ Finset.range d, (G.map ev0).coeff j * (y 0) ^ j) := by
      have hev := hG0_root
      rw [Polynomial.eval_eq_sum_range, hdeg0, Finset.sum_range_succ,
        show (G.map ev0).coeff d = 1 by rw [← hdeg0]; exact hG0_mon.leadingCoeff, one_mul] at hev
      linear_combination hev
    have hlt : v ((y 0) ^ d) < v ((y 0) ^ d) := by
      calc v ((y 0) ^ d)
          = v (-(∑ j ∈ Finset.range d, (G.map ev0).coeff j * (y 0) ^ j)) := by rw [hsum]
        _ = v (∑ j ∈ Finset.range d, (G.map ev0).coeff j * (y 0) ^ j) := v.map_neg _
        _ ≤ v (y 0) ^ (d - 1) := by
            refine val_finset_sum_le v _ _ fun j hj => ?_
            have hj_le : j ≤ d - 1 := by have := Finset.mem_range.mp hj; omega
            rw [map_mul, map_pow]
            calc v ((G.map ev0).coeff j) * v (y 0) ^ j
                ≤ 1 * v (y 0) ^ j := mul_le_mul_of_nonneg_right (hG0_v j) zero_le
              _ = v (y 0) ^ j := one_mul _
              _ ≤ v (y 0) ^ (d - 1) := pow_le_pow_right₀ (le_of_lt hgt) hj_le
        _ < v (y 0) ^ d := by
            have h1 : d = (d - 1) + 1 := by omega
            conv_rhs => rw [h1, pow_succ]
            have hpos : (0 : Γ₀) < v (y 0) ^ (d - 1) :=
              pow_pos (lt_of_le_of_lt zero_le hgt) _
            simpa using mul_lt_mul_of_pos_left hgt hpos
        _ = v ((y 0) ^ d) := (map_pow v _ _).symm
    exact lt_irrefl _ hlt
  -- Therefore `Q.map ev0` is `O_v`-integral, so its discriminant resultant has valuation `≤ 1`.
  have hQ0_v : ∀ j, v ((Q.map ev0).coeff j) ≤ 1 := by
    rw [hQ0_eq]; exact val_divByMonic_X_sub_C_le_one v hG0_v hy0_v
  have hΔQ0_eq : (Q.resultant Q.derivative (d - 1) (d - 2)).coeff 0 =
      (Q.map ev0).resultant (Q.map ev0).derivative (d - 1) (d - 2) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change ev0 (Q.resultant Q.derivative (d - 1) (d - 2)) = _
    rw [← Polynomial.resultant_map_map, Polynomial.derivative_map]
  have hΔQ0_v : v ((Q.resultant Q.derivative (d - 1) (d - 2)).coeff 0) ≤ 1 := by
    rw [hΔQ0_eq]
    have hQ0'_v : ∀ j, v ((Q.map ev0).derivative.coeff j) ≤ 1 := by
      intro j
      rw [Polynomial.coeff_derivative, map_mul]
      have hnat : v ((j + 1 : ℕ) : K) ≤ 1 := by
        have h1 : ∀ n : ℕ, v (n : K) ≤ 1 := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [Nat.cast_succ]
            exact le_trans (v.map_add _ _) (max_le ihn (by simp))
        exact h1 (j + 1)
      have hcast : ((j : K) + 1) = ((j + 1 : ℕ) : K) := by push_cast; rfl
      rw [hcast]
      simpa using mul_le_mul' (hQ0_v (j + 1)) hnat
    -- Every entry of the Sylvester matrix of `(Q.map ev0, (Q.map ev0).derivative)` has `v ≤ 1`.
    change v (Polynomial.sylvester (Q.map ev0) (Q.map ev0).derivative (d - 1) (d - 2)).det ≤ 1
    rw [Matrix.det_apply]
    refine val_finset_sum_le v _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, map_mul]
    have hsign : v (((Equiv.Perm.sign σ : ℤ) : K)) ≤ 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : v (∏ i, Polynomial.sylvester (Q.map ev0) (Q.map ev0).derivative (d - 1) (d - 2) (σ i) i) ≤ 1 := by
      rw [map_prod]
      refine Finset.prod_le_one fun i _ => ?_
      simp only [Polynomial.sylvester, Matrix.of_apply]
      refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) i
      · simp only [Fin.addCases_left]; split_ifs
        · exact hQ0'_v _
        · simp
      · simp only [Fin.addCases_right]; split_ifs
        · exact hQ0_v _
        · simp
    simpa using mul_le_mul' hsign hprod
  -- Combine `hδ_eq` with `hΔQ0_v`.
  rw [hδ_eq, map_mul, map_mul, map_pow, map_pow, v.map_neg, map_one, one_pow, one_mul]
  simpa using mul_le_mul_of_nonneg_left hΔQ0_v zero_le

end ValBounds

end Smale5
