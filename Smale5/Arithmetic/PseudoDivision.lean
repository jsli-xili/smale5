/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Smale5.Arithmetic.FactorHeightBound
import Smale5.Complexity.SingularCompleteness

/-! # Pseudo-division on a Pell conic

Pseudo-division checks a polynomial identity after a congruence substitution without
passing to rational coefficients.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial

/-- The congruence-lifted Pell polynomial `R(Z, W) = (M Z + a)^2 - D (M W + b)^2 - lam`
viewed as a bivariate polynomial in `ℤ[Z, W]`. -/
def pellPoly (D M a b lam : ℤ) : IntBivPoly :=
  (MvPolynomial.C M * varX + MvPolynomial.C a) ^ 2 -
    MvPolynomial.C D * (MvPolynomial.C M * varY + MvPolynomial.C b) ^ 2 -
    MvPolynomial.C lam

lemma evalInt_pellPoly (D M a b lam z w : ℤ) :
    evalInt (pellPoly D M a b lam) z w = (M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam := by
  unfold evalInt pellPoly varX varY
  simp

/-- `R(Z, W)` viewed in `ℤ[W][Z]` via `bivEquivZ`:
`C (M^2) * Z^2 + C (2 M a) * Z + (a^2 - D (M W + b)^2 - lam)`. -/
def pellPolyZ (D M a b lam : ℤ) : ℤ[X][X] :=
  Polynomial.C (Polynomial.C (M ^ 2)) * Polynomial.X ^ 2 +
  Polynomial.C (Polynomial.C (2 * M * a)) * Polynomial.X +
  Polynomial.C (Polynomial.C (a ^ 2 - lam) -
    Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2)

lemma bivEquivZ_pellPoly (D M a b lam : ℤ) :
    bivEquivZ (pellPoly D M a b lam) = pellPolyZ D M a b lam := by
  unfold pellPoly pellPolyZ varX varY
  simp only [map_sub, map_add, map_mul, map_pow, bivEquivZ_C, bivEquivZ_X0, bivEquivZ_X1]
  simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_add, Polynomial.C_ofNat]
  ring

/-- One-step pseudo-reduction of a polynomial `P ∈ ℤ[W][Z]` of `Z`-degree `≤ k + 2` by `pellPolyZ`:
replaces the degree `k + 2` term `c * Z^(k+2)` using
  `M^2 * Z^2 = R - (2 M a Z + r0(W))`. -/
def pseudoStep (D M a b lam : ℤ) (k : ℕ) (P : ℤ[X][X]) : ℤ[X][X] × ℤ[X][X] :=
  let c := P.coeff (k + 2)
  let r1 : ℤ[X] := Polynomial.C (2 * M * a)
  let r0 : ℤ[X] := Polynomial.C (a ^ 2 - lam) -
    Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2
  let qStep : ℤ[X][X] := Polynomial.monomial k c
  let pLow : ℤ[X][X] := P - Polynomial.monomial (k + 2) c
  let pNext : ℤ[X][X] :=
    Polynomial.C (Polynomial.C (M ^ 2)) * pLow -
      (Polynomial.C (c * r1) * Polynomial.X ^ (k + 1) +
       Polynomial.C (c * r0) * Polynomial.X ^ k)
  (qStep, pNext)

lemma pseudoStep_spec (D M a b lam : ℤ) (k : ℕ) (P : ℤ[X][X]) :
    let (qStep, pNext) := pseudoStep D M a b lam k P
    Polynomial.C (Polynomial.C (M ^ 2)) * P = pellPolyZ D M a b lam * qStep + pNext := by
  dsimp only [pseudoStep, pellPolyZ]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.C_mul]
  ring

lemma pseudoStep_natDegree_le (D M a b lam : ℤ) (k : ℕ) (P : ℤ[X][X])
    (hdeg : P.natDegree ≤ k + 2) :
    (pseudoStep D M a b lam k P).2.natDegree ≤ k + 1 := by
  dsimp only [pseudoStep]
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow]
  have hj1 : j ≠ k + 1 := by omega
  have hj0 : j ≠ k := by omega
  have hlow : P.coeff j - (if k + 2 = j then P.coeff (k + 2) else 0) = 0 := by
    by_cases h2 : k + 2 = j
    · subst h2; simp
    · rw [if_neg h2, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hlow, if_neg hj1, if_neg hj0]
  simp

/-- Parameter scale `B_pell` bounding all coefficients of `r1` and `r0`. -/
def pellParamScale (D M a b lam : ℤ) : ℕ :=
  let s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
  16 * s ^ 3

lemma maxCoeff1_C_le (z : ℤ) : maxCoeff1 (Polynomial.C z) ≤ z.natAbs := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro k _
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Polynomial.coeff_C_ne_zero hk]; simp

lemma maxCoeff1_sub_le (p q : ℤ[X]) : maxCoeff1 (p - q) ≤ maxCoeff1 p + maxCoeff1 q := by
  rw [sub_eq_add_neg]
  exact le_trans (maxCoeff1_add_le p (-q)) (by rw [maxCoeff1_neg])

lemma maxCoeff1_C_mul_le (z : ℤ) (p : ℤ[X]) : maxCoeff1 (Polynomial.C z * p) ≤ z.natAbs * maxCoeff1 p := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro k _
  rw [Polynomial.coeff_C_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (natAbs_coeff_le_maxCoeff1 p k)

/-- Bound on `r0` degree and `maxCoeff1` in terms of `pellParamScale`. -/
private lemma r0_bounds (D M a b lam : ℤ) :
    let r0 : ℤ[X] := Polynomial.C (a ^ 2 - lam) -
      Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2
    r0.natDegree ≤ 2 ∧ maxCoeff1 r0 ≤ pellParamScale D M a b lam := by
  intro r0
  set s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
  have hD : D.natAbs ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM : M.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ha : a.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hb : b.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hlam : lam.natAbs ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hs1 : 1 ≤ s := le_max_left _ _
  have hr0_eq : r0 = Polynomial.C (a ^ 2 - lam - D * b ^ 2) +
      Polynomial.C (-2 * D * M * b) * Polynomial.X +
      Polynomial.C (-D * M ^ 2) * Polynomial.X ^ 2 := by
    dsimp only [r0]
    simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_pow, Polynomial.C_ofNat]
    ring
  have hs_le_s3 : s ≤ s ^ 3 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by omega)
  have hs2_le_s3 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by omega)
  constructor
  · rw [hr0_eq]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_C]; omega
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X]; omega)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow])
  · rw [hr0_eq]
    have h1 : maxCoeff1 (Polynomial.C (a ^ 2 - lam - D * b ^ 2)) ≤ 3 * s ^ 3 := by
      refine le_trans (maxCoeff1_C_le _) ?_
      have ht1 : (a ^ 2 - lam - D * b ^ 2).natAbs ≤ (a ^ 2).natAbs + lam.natAbs + (D * b ^ 2).natAbs := by
        calc (a ^ 2 - lam - D * b ^ 2).natAbs
            ≤ (a ^ 2 - lam).natAbs + (D * b ^ 2).natAbs := Int.natAbs_sub_le _ _
          _ ≤ (a ^ 2).natAbs + lam.natAbs + (D * b ^ 2).natAbs :=
              Nat.add_le_add_right (Int.natAbs_sub_le _ _) _
      refine le_trans ht1 ?_
      rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow]
      have ha2 : a.natAbs ^ 2 ≤ s ^ 3 := le_trans (Nat.pow_le_pow_left ha 2) hs2_le_s3
      have hlam3 : lam.natAbs ≤ s ^ 3 := le_trans hlam hs_le_s3
      have hDb2 : D.natAbs * b.natAbs ^ 2 ≤ s ^ 3 := by
        calc D.natAbs * b.natAbs ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hb 2)
          _ = s ^ 3 := by ring
      omega
    have h2 : maxCoeff1 (Polynomial.C (-2 * D * M * b) * Polynomial.X) ≤ 2 * s ^ 3 := by
      have hX : maxCoeff1 (Polynomial.X : ℤ[X]) = 1 := by
        apply le_antisymm
        · unfold maxCoeff1; rw [Finset.sup_le_iff]; intro k _
          by_cases hk : k = 1
          · subst hk; simp
          · rw [Polynomial.coeff_X, if_neg (Ne.symm hk)]; simp
        · simpa using natAbs_coeff_le_maxCoeff1 (Polynomial.X : ℤ[X]) 1
      refine le_trans (maxCoeff1_C_mul_le _ _) ?_
      rw [hX, mul_one]
      have habs : (-2 * D * M * b).natAbs = 2 * D.natAbs * M.natAbs * b.natAbs := by
        simp [Int.natAbs_mul]
      rw [habs]
      calc 2 * D.natAbs * M.natAbs * b.natAbs
          = 2 * (D.natAbs * (M.natAbs * b.natAbs)) := by ring
        _ ≤ 2 * (s * (s * s)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD (Nat.mul_le_mul hM hb))
        _ = 2 * s ^ 3 := by ring
    have h3 : maxCoeff1 (Polynomial.C (-D * M ^ 2) * Polynomial.X ^ 2) ≤ s ^ 3 := by
      have hX2 : maxCoeff1 (Polynomial.X ^ 2 : ℤ[X]) = 1 := by
        apply le_antisymm
        · unfold maxCoeff1; rw [Finset.sup_le_iff]; intro k _
          by_cases hk : k = 2
          · subst hk; simp [Polynomial.coeff_X_pow]
          · rw [Polynomial.coeff_X_pow, if_neg hk]; simp
        · have h := natAbs_coeff_le_maxCoeff1 (Polynomial.X ^ 2 : ℤ[X]) 2
          rw [Polynomial.coeff_X_pow, if_pos rfl] at h
          simpa using h
      refine le_trans (maxCoeff1_C_mul_le _ _) ?_
      rw [hX2, mul_one]
      have habs : (-D * M ^ 2).natAbs = D.natAbs * M.natAbs ^ 2 := by
        simp [Int.natAbs_mul, Int.natAbs_pow]
      rw [habs]
      calc D.natAbs * M.natAbs ^ 2 ≤ s * s ^ 2 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hM 2)
        _ = s ^ 3 := by ring
    refine le_trans (maxCoeff1_add_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (maxCoeff1_add_le _ _) _) ?_
    change _ ≤ 16 * s ^ 3
    omega

/-- Coefficient and `W`-degree growth in a single `pseudoStep`. -/
lemma pseudoStep_coeff_bounds (D M a b lam : ℤ) (k : ℕ) (P : ℤ[X][X]) (Wdeg C : ℕ)
    (hW : ∀ j, (P.coeff j).natDegree ≤ Wdeg)
    (hC : ∀ j, maxCoeff1 (P.coeff j) ≤ C) :
    let B := pellParamScale D M a b lam
    (∀ j, ((pseudoStep D M a b lam k P).2.coeff j).natDegree ≤ Wdeg + 2) ∧
    (∀ j, maxCoeff1 ((pseudoStep D M a b lam k P).2.coeff j) ≤ 4 * B * C) := by
  intro B
  set r0 : ℤ[X] := Polynomial.C (a ^ 2 - lam) -
    Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2
  have ⟨hr0_deg, hr0_coeff⟩ := r0_bounds D M a b lam
  set s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
  have hM : M.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have ha : a.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs2_le_s3 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by omega)
  have hM2_le : (M ^ 2).natAbs ≤ B := by
    rw [Int.natAbs_pow]; change M.natAbs ^ 2 ≤ 16 * s ^ 3
    have : M.natAbs ^ 2 ≤ s ^ 3 := le_trans (Nat.pow_le_pow_left hM 2) hs2_le_s3
    omega
  have h2Ma_le : (2 * M * a).natAbs ≤ B := by
    have : (2 * M * a).natAbs = 2 * M.natAbs * a.natAbs := by simp [Int.natAbs_mul]
    rw [this]; change 2 * M.natAbs * a.natAbs ≤ 16 * s ^ 3
    have hma1 : M.natAbs * a.natAbs ≤ s ^ 2 := by
      calc M.natAbs * a.natAbs ≤ s * s := Nat.mul_le_mul hM ha
        _ = s ^ 2 := by ring
    have hma : M.natAbs * a.natAbs ≤ s ^ 3 := le_trans hma1 hs2_le_s3
    nlinarith
  constructor
  · intro j
    dsimp only [pseudoStep]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      split_ifs with h2
      · subst h2; rw [sub_self, Polynomial.natDegree_zero]; omega
      · rw [sub_zero]; exact le_trans (hW j) (by omega)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · split_ifs
        · exact le_trans (Polynomial.natDegree_mul_C_le _ _) (le_trans (hW (k + 2)) (by omega))
        · simp
      · split_ifs
        · exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (hW (k + 2)) hr0_deg)
        · simp
  · intro j
    dsimp only [pseudoStep]
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    have hlowC : maxCoeff1 (Polynomial.C (M ^ 2) * (P.coeff j - if k + 2 = j then P.coeff (k + 2) else 0)) ≤ B * C := by
      split_ifs with h2
      · subst h2; simp [maxCoeff1_zero]
      · rw [sub_zero]
        exact le_trans (maxCoeff1_C_mul_le _ _) (Nat.mul_le_mul hM2_le (hC j))
    have h1C : maxCoeff1 (if j = k + 1 then P.coeff (k + 2) * Polynomial.C (2 * M * a) else 0) ≤ B * C := by
      split_ifs
      · rw [mul_comm]
        exact le_trans (maxCoeff1_C_mul_le _ _) (Nat.mul_le_mul h2Ma_le (hC (k + 2)))
      · simp [maxCoeff1_zero]
    have h0C : maxCoeff1 (if j = k then P.coeff (k + 2) * r0 else 0) ≤ 3 * B * C := by
      split_ifs
      · rw [mul_comm]
        calc maxCoeff1 (r0 * P.coeff (k + 2))
            ≤ (r0.natDegree + 1) * maxCoeff1 r0 * maxCoeff1 (P.coeff (k + 2)) := maxCoeff1_mul_le _ _
          _ ≤ 3 * B * C := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hr0_deg 1) hr0_coeff) (hC (k + 2))
      · simp [maxCoeff1_zero]
    -- The two correction terms are supported at distinct indices, so at most one contributes.
    have hsum : maxCoeff1 ((if j = k + 1 then P.coeff (k + 2) * Polynomial.C (2 * M * a) else 0) +
        (if j = k then P.coeff (k + 2) * r0 else 0)) ≤ 3 * B * C := by
      by_cases hj1 : j = k + 1
      · have hj0 : j ≠ k := by omega
        rw [if_pos hj1, if_neg hj0, add_zero]
        rw [mul_comm]
        have := le_trans (maxCoeff1_C_mul_le _ _) (Nat.mul_le_mul h2Ma_le (hC (k + 2)))
        linarith
      · rw [if_neg hj1, zero_add]
        exact h0C
    refine le_trans (maxCoeff1_sub_le _ _) ?_
    linarith

/-- Iterated pseudo-division reducing a polynomial `P ∈ ℤ[W][Z]` of `Z`-degree `≤ n + 1`
down to `Z`-degree `≤ 1`. Returns `(Q, R_lin)` such that
`(M^2)^n * P = pellPolyZ * Q + R_lin` and `R_lin.natDegree ≤ 1`. -/
def pseudoDivLoop (D M a b lam : ℤ) : ℕ → ℤ[X][X] → ℤ[X][X] × ℤ[X][X]
  | 0, P => (0, P)
  | n + 1, P =>
    let (qStep, pNext) := pseudoStep D M a b lam n P
    let (qRec, rFinal) := pseudoDivLoop D M a b lam n pNext
    (Polynomial.C (Polynomial.C ((M ^ 2) ^ n)) * qStep + qRec, rFinal)

lemma pseudoDivLoop_spec (D M a b lam : ℤ) : ∀ (n : ℕ) (P : ℤ[X][X]),
    let (Q, Rlin) := pseudoDivLoop D M a b lam n P
    Polynomial.C (Polynomial.C ((M ^ 2) ^ n)) * P = pellPolyZ D M a b lam * Q + Rlin := by
  intro n
  induction n with
  | zero => intro P; simp [pseudoDivLoop]
  | succ n ih =>
    intro P
    dsimp only [pseudoDivLoop]
    have hstep := pseudoStep_spec D M a b lam n P
    set qStep := (pseudoStep D M a b lam n P).1
    set pNext := (pseudoStep D M a b lam n P).2
    have hrec := ih pNext
    set qRec := (pseudoDivLoop D M a b lam n pNext).1
    set rFinal := (pseudoDivLoop D M a b lam n pNext).2
    have hpow : Polynomial.C (Polynomial.C ((M ^ 2) ^ (n + 1))) * P =
        Polynomial.C (Polynomial.C ((M ^ 2) ^ n)) * (Polynomial.C (Polynomial.C (M ^ 2)) * P) := by
      rw [pow_succ, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    change Polynomial.C (Polynomial.C ((M ^ 2) ^ (n + 1))) * P =
      pellPolyZ D M a b lam * (Polynomial.C (Polynomial.C ((M ^ 2) ^ n)) * qStep + qRec) + rFinal
    have hstep' : Polynomial.C (Polynomial.C (M ^ 2)) * P = pellPolyZ D M a b lam * qStep + pNext := hstep
    have hrec' : Polynomial.C (Polynomial.C ((M ^ 2) ^ n)) * pNext = pellPolyZ D M a b lam * qRec + rFinal := hrec
    rw [hpow, hstep', mul_add, hrec']
    ring

lemma pseudoDivLoop_rem_deg (D M a b lam : ℤ) : ∀ (n : ℕ) (P : ℤ[X][X]),
    P.natDegree ≤ n + 1 → (pseudoDivLoop D M a b lam n P).2.natDegree ≤ 1 := by
  intro n
  induction n with
  | zero => intro P h; exact h
  | succ n ih =>
    intro P h
    dsimp only [pseudoDivLoop]
    exact ih _ (pseudoStep_natDegree_le D M a b lam n P h)

/-- Explicit degree and coefficient bounds for `pseudoDivLoop`. -/
lemma pseudoDivLoop_bounds (D M a b lam : ℤ) : ∀ (n : ℕ) (P : ℤ[X][X]) (Wdeg C : ℕ),
    (∀ j, (P.coeff j).natDegree ≤ Wdeg) →
    (∀ j, maxCoeff1 (P.coeff j) ≤ C) →
    let B := pellParamScale D M a b lam
    let (Q, Rlin) := pseudoDivLoop D M a b lam n P
    Q.natDegree ≤ n ∧
    (∀ j, (Q.coeff j).natDegree ≤ Wdeg + 2 * n) ∧
    (∀ j, maxCoeff1 (Q.coeff j) ≤ (4 * B) ^ n * C) ∧
    (∀ j, (Rlin.coeff j).natDegree ≤ Wdeg + 2 * n) ∧
    (∀ j, maxCoeff1 (Rlin.coeff j) ≤ (4 * B) ^ n * C) := by
  intro n
  induction n with
  | zero =>
    intro P Wdeg C hW hC
    dsimp only [pseudoDivLoop]
    refine ⟨by simp, fun _ => by simp, fun _ => by simp [maxCoeff1_zero],
      fun j => by simpa using hW j, fun j => by simpa using hC j⟩
  | succ n ih =>
    intro P Wdeg C hW hC
    dsimp only [pseudoDivLoop]
    set B := pellParamScale D M a b lam
    have ⟨hW1, hC1⟩ := pseudoStep_coeff_bounds D M a b lam n P Wdeg C hW hC
    have ⟨hQd, hQW, hQC, hRW, hRC⟩ := ih (pseudoStep D M a b lam n P).2 (Wdeg + 2) (4 * B * C) hW1 hC1
    set qStep := (pseudoStep D M a b lam n P).1
    set qRec := (pseudoDivLoop D M a b lam n (pseudoStep D M a b lam n P).2).1
    set rFinal := (pseudoDivLoop D M a b lam n (pseudoStep D M a b lam n P).2).2
    have hM2n : ((M ^ 2) ^ n).natAbs ≤ B ^ n := by
      rw [Int.natAbs_pow, Int.natAbs_pow]
      set s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
      have hM : M.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hs1 : 1 ≤ s := le_max_left _ _
      have hM2 : M.natAbs ^ 2 ≤ B := by
        change M.natAbs ^ 2 ≤ 16 * s ^ 3
        have : M.natAbs ^ 2 ≤ s ^ 3 := le_trans (Nat.pow_le_pow_left hM 2) (Nat.pow_le_pow_right hs1 (by omega))
        omega
      exact Nat.pow_le_pow_left hM2 n
    have hpow_eq : (4 * B) ^ n * (4 * B * C) = (4 * B) ^ (n + 1) * C := by rw [pow_succ]; ring
    have hqStep_deg : qStep.natDegree ≤ n := Polynomial.natDegree_monomial_le _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by omega)
    · intro j
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        dsimp only [qStep, pseudoStep]
        rw [Polynomial.coeff_monomial]
        split_ifs
        · exact le_trans (hW (n + 2)) (by omega)
        · simp
      · exact le_trans (hQW j) (by omega)
    · intro j
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      -- The recursive quotient has support below n. Its terms do not overlap the new
      -- coefficient at n.
      have hqRec_n : ∀ (m : ℕ) (Q0 : ℤ[X][X]) (j : ℕ), m ≤ j → (pseudoDivLoop D M a b lam m Q0).1.coeff j = 0 := by
        intro m
        induction m with
        | zero => intro Q0 j _; simp [pseudoDivLoop]
        | succ m ihm =>
          intro Q0 j hj
          dsimp only [pseudoDivLoop]
          rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, ihm _ j (by omega), add_zero]
          dsimp only [pseudoStep]
          rw [Polynomial.coeff_monomial, if_neg (by omega), mul_zero]
      by_cases hjn : j = n
      · have hq0 : qRec.coeff j = 0 := hqRec_n n _ j (by omega)
        rw [hq0, add_zero, hjn]
        dsimp only [qStep, pseudoStep]
        rw [Polynomial.coeff_monomial, if_pos rfl]
        refine le_trans (maxCoeff1_C_mul_le _ _) ?_
        have hBpos : 1 ≤ B := by
          dsimp only [B, pellParamScale]
          have h1 : 1 ≤ max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs)))) := le_max_left _ _
          have h3 : 1 ≤ (max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))) ^ 3 := Nat.one_le_pow 3 _ h1
          omega
        have hle : B ^ n ≤ (4 * B) ^ (n + 1) := by
          calc B ^ n ≤ (4 * B) ^ n := Nat.pow_le_pow_left (by omega) n
            _ ≤ (4 * B) ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact Nat.mul_le_mul (le_trans hM2n hle) (hC (n + 2))
      · have hq0 : qStep.coeff j = 0 := by
          dsimp only [qStep, pseudoStep]
          rw [Polynomial.coeff_monomial, if_neg (Ne.symm hjn)]
        rw [hq0, mul_zero, zero_add]
        exact le_trans (hQC j) (by rw [hpow_eq])
    · intro j; exact le_trans (hRW j) (by omega)
    · intro j; exact le_trans (hRC j) (by rw [hpow_eq])

/-- Full pseudo-division of `F ∈ ℤ[Z, W]` by `pellPoly D M a b lam` in the `(M Z + a)` basis:
`M^(2n + 1) * F(Z, W) = pellPoly * Q(Z, W) + A0(W) + (M Z + a) * A1(W)` where `n = F.totalDegree`,
together with explicit degree and coefficient bounds on `Q, A0, A1`. -/
theorem exists_pseudoDiv_pellPoly (D M a b lam : ℤ) (F : IntBivPoly) :
    let n := F.totalDegree
    let B := pellParamScale D M a b lam
    ∃ (Q : IntBivPoly) (A0 A1 : Polynomial ℤ),
      Q.totalDegree ≤ 4 * n ∧
      (∀ e : Fin 2 →₀ ℕ, (Q.coeff e).natAbs ≤ B * (4 * B) ^ n * maxCoeff2 F) ∧
      A0.natDegree ≤ 3 * n ∧
      maxCoeff1 A0 ≤ 2 * B * (4 * B) ^ n * maxCoeff2 F ∧
      A1.natDegree ≤ 3 * n ∧
      maxCoeff1 A1 ≤ (4 * B) ^ n * maxCoeff2 F ∧
      ∀ z w : ℤ,
        M ^ (2 * n + 1) * evalInt F z w =
          ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * evalInt Q z w +
            A0.eval w + (M * z + a) * A1.eval w := by
  intro n B
  set P := bivEquivZ F
  have hPdeg : P.natDegree ≤ n + 1 := by
    have h1 : P.natDegree = F.degreeOf 0 := natDegree_bivEquivZ F
    have h2 : F.degreeOf 0 ≤ F.totalDegree := MvPolynomial.degreeOf_le_totalDegree F 0
    omega
  set res := pseudoDivLoop D M a b lam n P
  have hspec := pseudoDivLoop_spec D M a b lam n P
  have hrdeg := pseudoDivLoop_rem_deg D M a b lam n P hPdeg
  have ⟨hQd, hQW, hQC, hRW, hRC⟩ := pseudoDivLoop_bounds D M a b lam n P n (maxCoeff2 F)
    (natDegree_coeff_bivEquivZ_le F) (maxCoeff1_coeff_bivEquivZ_le F)
  set QZ := res.1
  set Rlin := res.2
  set r0 : Polynomial ℤ := Rlin.coeff 0
  set r1 : Polynomial ℤ := Rlin.coeff 1
  have hRlin : Rlin = Polynomial.C r0 + Polynomial.C r1 * Polynomial.X := by
    apply Polynomial.ext; intro k
    match k with
    | 0 => simp [r0]
    | 1 => simp [r1]
    | k + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Rlin.natDegree < k + 2)]
      simp
  set Q : IntBivPoly := bivEquivZ.symm (Polynomial.C (Polynomial.C M) * QZ)
  set A0 : Polynomial ℤ := Polynomial.C M * r0 - Polynomial.C a * r1
  set A1 : Polynomial ℤ := r1
  have hM_le_B : M.natAbs ≤ B := by
    set s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
    have hM : M.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs3 : s ≤ s ^ 3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hs1 (by omega : 1 ≤ 3))
    change M.natAbs ≤ 16 * s ^ 3; omega
  have ha_le_B : a.natAbs ≤ B := by
    set s := max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))
    have ha : a.natAbs ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs3 : s ≤ s ^ 3 := le_trans (by rw [pow_one]) (Nat.pow_le_pow_right hs1 (by omega : 1 ≤ 3))
    change a.natAbs ≤ 16 * s ^ 3; omega
  have hQ_coeff_ij : ∀ i j, Q.coeff (monomialExp i j) = M * (QZ.coeff i).coeff j := by
    intro i j
    rw [← coeff_bivEquivZ Q i j]
    dsimp only [Q]
    rw [AlgEquiv.apply_symm_apply, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  refine ⟨Q, A0, A1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Q.totalDegree ≤ 4 * n`
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have he_eq : e = monomialExp (e 0) (e 1) := by ext k; fin_cases k <;> simp [monomialExp]
    have hne : Q.coeff (monomialExp (e 0) (e 1)) ≠ 0 := by rw [← he_eq]; exact MvPolynomial.mem_support_iff.mp he
    rw [hQ_coeff_ij] at hne
    have hQZ_ne : (QZ.coeff (e 0)).coeff (e 1) ≠ 0 := right_ne_zero_of_mul hne
    have hQZ_i_ne : QZ.coeff (e 0) ≠ 0 := fun h0 => hQZ_ne (by rw [h0, Polynomial.coeff_zero])
    have he0 : e 0 ≤ n := le_trans (Polynomial.le_natDegree_of_ne_zero hQZ_i_ne) hQd
    have he1 : e 1 ≤ n + 2 * n := le_trans (Polynomial.le_natDegree_of_ne_zero hQZ_ne) (hQW (e 0))
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    omega
  · -- `∀ e, (Q.coeff e).natAbs ≤ B * (4 * B)^n * maxCoeff2 F`
    intro e
    have he_eq : e = monomialExp (e 0) (e 1) := by ext k; fin_cases k <;> simp [monomialExp]
    rw [he_eq, hQ_coeff_ij, Int.natAbs_mul]
    calc M.natAbs * ((QZ.coeff (e 0)).coeff (e 1)).natAbs
        ≤ B * maxCoeff1 (QZ.coeff (e 0)) := Nat.mul_le_mul hM_le_B (natAbs_coeff_le_maxCoeff1 _ _)
      _ ≤ B * ((4 * B) ^ n * maxCoeff2 F) := Nat.mul_le_mul_left B (hQC (e 0))
      _ = B * (4 * B) ^ n * maxCoeff2 F := by ring
  · -- `A0.natDegree ≤ 3 * n`
    dsimp only [A0]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hRW 0) (by omega))
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hRW 1) (by omega))
  · -- `maxCoeff1 A0 ≤ 2 * B * (4 * B)^n * maxCoeff2 F`
    dsimp only [A0]
    refine le_trans (maxCoeff1_sub_le _ _) ?_
    have h0 : maxCoeff1 (Polynomial.C M * r0) ≤ B * ((4 * B) ^ n * maxCoeff2 F) :=
      le_trans (maxCoeff1_C_mul_le _ _) (Nat.mul_le_mul hM_le_B (hRC 0))
    have h1 : maxCoeff1 (Polynomial.C a * r1) ≤ B * ((4 * B) ^ n * maxCoeff2 F) :=
      le_trans (maxCoeff1_C_mul_le _ _) (Nat.mul_le_mul ha_le_B (hRC 1))
    linarith
  · -- `A1.natDegree ≤ 3 * n`
    exact le_trans (hRW 1) (by omega)
  · -- `maxCoeff1 A1 ≤ (4 * B)^n * maxCoeff2 F`
    exact hRC 1
  · -- Evaluation identity
    intro z w
    have hev := congrArg (fun p : ℤ[X][X] => (p.map (Polynomial.evalRingHom w)).eval z) hspec
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hev
    have hPF : (P.map (Polynomial.evalRingHom w)).eval z = evalInt F z w := eval_bivEquivZ F z w
    have hR : ((pellPolyZ D M a b lam).map (Polynomial.evalRingHom w)).eval z =
        (M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam := by
      rw [← bivEquivZ_pellPoly, eval_bivEquivZ, evalInt_pellPoly]
    have hQev : evalInt Q z w = M * (QZ.map (Polynomial.evalRingHom w)).eval z := by
      rw [← eval_bivEquivZ]
      dsimp only [Q]
      rw [AlgEquiv.apply_symm_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    have hRlin_ev : (Rlin.map (Polynomial.evalRingHom w)).eval z = r0.eval w + r1.eval w * z := by
      rw [hRlin]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      left; rfl
    rw [hPF, hR, hRlin_ev] at hev
    have hA0 : A0.eval w = M * r0.eval w - a * r1.eval w := by simp [A0]
    rw [hQev, hA0]
    have hMpow : M ^ (2 * n + 1) = M * (M ^ 2) ^ n := by rw [pow_succ, pow_mul]; ring
    rw [hMpow, mul_assoc, hev]
    dsimp only [A1, QZ, res]
    ring

/-! ### Zero-remainder and non-constancy lemmas on infinite Pell conics -/

/-- If `D > 0` is non-square, `M ≠ 0`, `S ⊆ ℤ × ℤ` is an infinite set of solutions to
`(M z + a)^2 - D (M w + b)^2 = lam`, and `A0(w) + (M z + a) * A1(w) = 0` for all `(z, w) ∈ S`,
then `A0 = 0` and `A1 = 0`. -/
theorem pell_rem_eq_zero_of_infinite {D M a b lam : ℤ} (hD : 0 < D)
    (hnonsq : ∀ q : ℤ, q ^ 2 ≠ D) (hM : M ≠ 0)
    (A0 A1 : Polynomial ℤ)
    (S : Set (ℤ × ℤ)) (hS_inf : S.Infinite)
    (hS_pell : ∀ p ∈ S, (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 - lam = 0)
    (hS_zero : ∀ p ∈ S, A0.eval p.2 + (M * p.1 + a) * A1.eval p.2 = 0) :
    A0 = 0 ∧ A1 = 0 := by
  -- The projection `S.image Prod.snd` is infinite (for each `w`, at most 2 values of `z`).
  have hW_inf : (Prod.snd '' S).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hfib : ∀ w ∈ Prod.snd '' S, (S ∩ { p : ℤ × ℤ | p.2 = w }).Finite := by
      intro w _
      set c := D * (M * w + b) ^ 2 + lam
      have hsub : S ∩ { p : ℤ × ℤ | p.2 = w } ⊆
          (Set.Icc (-(c.natAbs + a.natAbs : ℤ)) (c.natAbs + a.natAbs : ℤ)) ×ˢ {w} := by
        rintro ⟨z, w'⟩ ⟨hpS, rfl⟩
        have hp := hS_pell (z, w') hpS
        have hsq : (M * z + a) ^ 2 = c := by dsimp only [c]; linarith
        have hle1 : (M * z + a).natAbs ≤ c.natAbs := by
          have h1 : (M * z + a).natAbs ^ 2 = c.natAbs := by
            have := congrArg Int.natAbs hsq; simpa [Int.natAbs_pow] using this
          have h2 : (M * z + a).natAbs ≤ (M * z + a).natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
          omega
        have hz_le : z.natAbs ≤ c.natAbs + a.natAbs := by
          have hMz : (M * z).natAbs ≤ (M * z + a).natAbs + a.natAbs := by
            have := Int.natAbs_sub_le (M * z + a) a
            simpa using this
          have hM1 : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hM
          rw [Int.natAbs_mul] at hMz
          have hz_le1 : z.natAbs ≤ M.natAbs * z.natAbs := Nat.le_mul_of_pos_left _ hM1
          omega
        exact ⟨⟨by omega, by omega⟩, rfl⟩
      exact ((Set.finite_Icc _ _).prod (Set.finite_singleton w)).subset hsub
    have hSunion : S ⊆ ⋃ w ∈ Prod.snd '' S, (S ∩ { p : ℤ × ℤ | p.2 = w }) := by
      intro p hp
      exact Set.mem_biUnion ⟨p, hp, rfl⟩ ⟨hp, rfl⟩
    exact hS_inf ((hfin.biUnion hfib).subset hSunion)
  -- Define `G(W) = A0(W)^2 - (D * (M * W + b)^2 + lam) * A1(W)^2 ∈ ℤ[W]`.
  set Rw : Polynomial ℤ := Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2 + Polynomial.C lam
  set G : Polynomial ℤ := A0 ^ 2 - Rw * A1 ^ 2
  have hG_zero : ∀ w ∈ Prod.snd '' S, G.eval w = 0 := by
    rintro w ⟨⟨z, w'⟩, hpS, rfl⟩
    have hp := hS_pell (z, w') hpS
    have hz := hS_zero (z, w') hpS
    have hRw : Rw.eval w' = (M * z + a) ^ 2 := by
      simp only [Rw, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      linarith
    simp only [G, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hRw]
    linear_combination (A0.eval w' - (M * z + a) * A1.eval w') * hz
  have hG_eq_zero : G = 0 := by
    by_contra hGne
    have hsub : Prod.snd '' S ⊆ (G.roots.toFinset : Set ℤ) := by
      intro w hw
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hGne]
      exact hG_zero w hw
    exact hW_inf ((Finset.finite_toSet _).subset hsub)
  have hsq_poly : A0 ^ 2 = Rw * A1 ^ 2 := sub_eq_zero.mp hG_eq_zero
  -- If `A1 ≠ 0`, compare leading coefficients: `lc(A0)^2 = D * M^2 * lc(A1)^2`, contradicting `hnonsq`.
  have hA1 : A1 = 0 := by
    by_contra hA1_ne
    have hRw_eq : Rw = Polynomial.C (D * M ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * D * M * b) * Polynomial.X + Polynomial.C (D * b ^ 2 + lam) := by
      dsimp only [Rw]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    have hDM2_ne : D * M ^ 2 ≠ 0 := mul_ne_zero (ne_of_gt hD) (pow_ne_zero 2 hM)
    have hRw_deg : Rw.natDegree = 2 := by
      rw [hRw_eq]
      have h1 : (Polynomial.C (D * M ^ 2) * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul_X_pow 2 _ hDM2_ne]
      have h2 : (Polynomial.C (2 * D * M * b) * Polynomial.X + Polynomial.C (D * b ^ 2 + lam)).natDegree < 2 := by
        refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X]; omega)
        · rw [Polynomial.natDegree_C]; omega
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
      exact h1
    have hRw_lc : Rw.leadingCoeff = D * M ^ 2 := by
      rw [Polynomial.leadingCoeff, hRw_deg, hRw_eq]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    have hlc := congrArg Polynomial.leadingCoeff hsq_poly
    rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow, hRw_lc] at hlc
    have hA1_lc_ne : A1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA1_ne
    -- `A0.leadingCoeff ^ 2 = D * (M * A1.leadingCoeff) ^ 2`
    set u := A0.leadingCoeff
    set v := M * A1.leadingCoeff
    have hv_ne : v ≠ 0 := mul_ne_zero hM hA1_lc_ne
    have huv : u ^ 2 = D * v ^ 2 := by dsimp only [u, v]; linear_combination hlc
    -- Since `v^2 ∣ u^2` in `ℤ`, `v ∣ u`.
    have hvdvd : v ∣ u := by
      have hnat : v.natAbs ^ 2 ∣ u.natAbs ^ 2 := by
        refine ⟨D.natAbs, ?_⟩
        have := congrArg Int.natAbs huv
        simpa [Int.natAbs_pow, Int.natAbs_mul, mul_comm] using this
      have hnat1 : v.natAbs ∣ u.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat
      exact Int.natAbs_dvd_natAbs.mp hnat1
    obtain ⟨q, hq⟩ := hvdvd
    rw [hq, mul_pow, mul_comm (v ^ 2)] at huv
    have hq2 : q ^ 2 = D := mul_right_cancel₀ (pow_ne_zero 2 hv_ne) (by linarith)
    exact hnonsq q hq2
  have hA0 : A0 = 0 := by
    rw [hA1, zero_pow (by norm_num), mul_zero] at hsq_poly
    exact eq_zero_of_pow_eq_zero hsq_poly
  exact ⟨hA0, hA1⟩

/-- If `F` is non-constant on `S` (i.e. takes two distinct values on `S`), `M ≠ 0`, and
`M^(2n+1) * F = pellPoly * Q + A0 + (M z + a) * A1`, then `1 ≤ A0.natDegree ∨ A1 ≠ 0`. -/
theorem pell_rem_nonconst_of_nonconst {D M a b lam : ℤ} (hM : M ≠ 0) (n : ℕ)
    (F Q : IntBivPoly) (A0 A1 : Polynomial ℤ)
    (hrem : ∀ z w : ℤ,
      M ^ (2 * n + 1) * evalInt F z w =
        ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * evalInt Q z w +
          A0.eval w + (M * z + a) * A1.eval w)
    (z₁ w₁ z₂ w₂ : ℤ)
    (hp₁ : (M * z₁ + a) ^ 2 - D * (M * w₁ + b) ^ 2 - lam = 0)
    (hp₂ : (M * z₂ + a) ^ 2 - D * (M * w₂ + b) ^ 2 - lam = 0)
    (hne : evalInt F z₁ w₁ ≠ evalInt F z₂ w₂) :
    1 ≤ A0.natDegree ∨ A1 ≠ 0 := by
  by_contra h
  push Not at h
  have hA0deg : A0.natDegree = 0 := by omega
  have hA1 : A1 = 0 := h.2
  have hA0C : A0 = Polynomial.C (A0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hA0deg
  have h1 := hrem z₁ w₁
  have h2 := hrem z₂ w₂
  rw [hp₁, zero_mul, zero_add, hA1, Polynomial.eval_zero, mul_zero, add_zero, hA0C, Polynomial.eval_C] at h1
  rw [hp₂, zero_mul, zero_add, hA1, Polynomial.eval_zero, mul_zero, add_zero, hA0C, Polynomial.eval_C] at h2
  have heq : M ^ (2 * n + 1) * evalInt F z₁ w₁ = M ^ (2 * n + 1) * evalInt F z₂ w₂ := by rw [h1, h2]
  exact hne (mul_left_cancel₀ (pow_ne_zero _ hM) heq)

end Smale5
