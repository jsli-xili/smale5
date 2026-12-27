/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.CanonicalDenomReduce
import Smale5.Parametrization.ConicPullback

/-! # Bit lengths after changes of parameter

The estimates control the degrees and coefficient lengths of the forms after conic
pullback and denominator reduction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

/-! ### 1. Auxiliary Height and Bit-Length Lemmas -/

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma size_four_mul_add_one_le (L : ℕ) : (4 * L + 1).size ≤ L.size + 4 := by
  have h4sz : (4 : ℕ).size = 3 := by decide
  have h4 : (4 * L).size ≤ L.size + 3 := by
    calc
      (4 * L).size ≤ (4 : ℕ).size + L.size := nat_size_mul_le 4 L
      _ = 3 + L.size := by rw [h4sz]
      _ = L.size + 3 := by omega
  have h1 : (1 : ℕ).size = 1 := by decide
  calc
    (4 * L + 1).size ≤ max (4 * L).size (1 : ℕ).size + 1 := nat_size_add_le (4 * L) 1
    _ = max (4 * L).size 1 + 1 := by rw [h1]
    _ ≤ L.size + 4 := by omega

private lemma size_eight_mul_add_five_le (L : ℕ) : (8 * L + 5).size ≤ L.size + 5 := by
  have h8sz : (8 : ℕ).size = 4 := by decide
  have h8 : (8 * L).size ≤ L.size + 4 := by
    calc
      (8 * L).size ≤ (8 : ℕ).size + L.size := nat_size_mul_le 8 L
      _ = 4 + L.size := by rw [h8sz]
      _ = L.size + 4 := by omega
  have h5 : (5 : ℕ).size = 3 := by decide
  calc
    (8 * L + 5).size ≤ max (8 * L).size (5 : ℕ).size + 1 := nat_size_add_le (8 * L) 5
    _ = max (8 * L).size 3 + 1 := by rw [h5]
    _ ≤ L.size + 5 := by omega

private lemma size_two_mul_sq_le (L : ℕ) : (2 * L ^ 2).size ≤ 2 * L.size + 3 := by
  have h2 : (2 : ℕ).size = 2 := by decide
  have hsq : (L ^ 2).size ≤ 2 * L.size + 1 := nat_size_pow_le L 2
  calc
    (2 * L ^ 2).size ≤ (2 : ℕ).size + (L ^ 2).size := nat_size_mul_le 2 (L ^ 2)
    _ ≤ 2 + (2 * L.size + 1) := by rw [h2]; omega
    _ = 2 * L.size + 3 := by omega

private lemma size_five_mul_sq_add_one_le (L : ℕ) : (5 * L ^ 2 + 1).size ≤ 2 * L.size + 5 := by
  have h5 : (5 : ℕ).size = 3 := by decide
  have h1 : (1 : ℕ).size = 1 := by decide
  have hsq : (L ^ 2).size ≤ 2 * L.size + 1 := nat_size_pow_le L 2
  have h5sq : (5 * L ^ 2).size ≤ 2 * L.size + 4 := by
    calc
      (5 * L ^ 2).size ≤ (5 : ℕ).size + (L ^ 2).size := nat_size_mul_le 5 (L ^ 2)
      _ ≤ 3 + (2 * L.size + 1) := by rw [h5]; omega
      _ = 2 * L.size + 4 := by omega
  calc
    (5 * L ^ 2 + 1).size ≤ max (5 * L ^ 2).size (1 : ℕ).size + 1 := nat_size_add_le _ 1
    _ = max (5 * L ^ 2).size 1 + 1 := by rw [h1]
    _ ≤ 2 * L.size + 5 := by omega

/-- Evaluating a homogeneous bivariate polynomial of degree `m` at `(1, 0)` picks out `coeffIJ P m 0`,
hence has absolute value at most `maxCoeff2 P`. -/
theorem evalInt_one_zero_natAbs_le_maxCoeff2 {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m) :
    (evalInt P 1 0).natAbs ≤ maxCoeff2 P := by
  rw [evalInt_homog_eq_sum hP, Finset.sum_eq_single m]
  · simp only [one_pow, mul_one, Nat.sub_self, pow_zero]
    exact natAbs_coeff_le_maxCoeff2 P _
  · intro i hi hne
    have hlt : i < m := by
      have := Finset.mem_range.mp hi
      omega
    simp [zero_pow (by omega : m - i ≠ 0)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

/-- Evaluating a homogeneous bivariate polynomial of degree `m` at `(0, 1)` picks out `coeffIJ P 0 m`,
hence has absolute value at most `maxCoeff2 P`. -/
theorem evalInt_zero_one_natAbs_le_maxCoeff2 {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m) :
    (evalInt P 0 1).natAbs ≤ maxCoeff2 P := by
  rw [evalInt_homog_eq_sum hP, Finset.sum_eq_single 0]
  · simp only [pow_zero, mul_one, Nat.sub_zero, one_pow]
    exact natAbs_coeff_le_maxCoeff2 P _
  · intro i _ hne
    simp [zero_pow hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot

private lemma quadEvenSum_natAbs_le (A : IntBivPoly) (e : ℕ) (D : ℤ) :
    (quadEvenSum A (2 * e) D).natAbs ≤ (2 * e + 1) * maxCoeff2 A * (D.natAbs + 1) ^ e := by
  unfold quadEvenSum
  refine le_trans (natAbs_finset_sum_le _ _) ?_
  calc
    ∑ i ∈ Finset.range (2 * e + 1),
        (if i % 2 = 0 then coeffIJ A i (2 * e - i) * D ^ (i / 2) else 0).natAbs
      ≤ ∑ _i ∈ Finset.range (2 * e + 1), maxCoeff2 A * (D.natAbs + 1) ^ e := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_pow]
          have h1 : (coeffIJ A i (2 * e - i)).natAbs ≤ maxCoeff2 A :=
            natAbs_coeff_le_maxCoeff2 A _
          have h2 : D.natAbs ^ (i / 2) ≤ (D.natAbs + 1) ^ e :=
            le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
          exact Nat.mul_le_mul h1 h2
        · simp
    _ = (2 * e + 1) * (maxCoeff2 A * (D.natAbs + 1) ^ e) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (2 * e + 1) * maxCoeff2 A * (D.natAbs + 1) ^ e := by ring

private lemma quadOddSum_natAbs_le (A : IntBivPoly) (e : ℕ) (D : ℤ) :
    (quadOddSum A (2 * e) D).natAbs ≤ (2 * e + 1) * maxCoeff2 A * (D.natAbs + 1) ^ e := by
  unfold quadOddSum
  refine le_trans (natAbs_finset_sum_le _ _) ?_
  calc
    ∑ i ∈ Finset.range (2 * e + 1),
        (if i % 2 = 1 then coeffIJ A i (2 * e - i) * D ^ (i / 2) else 0).natAbs
      ≤ ∑ _i ∈ Finset.range (2 * e + 1), maxCoeff2 A * (D.natAbs + 1) ^ e := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ 2 * e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_pow]
          have h1 : (coeffIJ A i (2 * e - i)).natAbs ≤ maxCoeff2 A :=
            natAbs_coeff_le_maxCoeff2 A _
          have h2 : D.natAbs ^ (i / 2) ≤ (D.natAbs + 1) ^ e :=
            le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
          exact Nat.mul_le_mul h1 h2
        · simp
    _ = (2 * e + 1) * (maxCoeff2 A * (D.natAbs + 1) ^ e) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (2 * e + 1) * maxCoeff2 A * (D.natAbs + 1) ^ e := by ring

/-- Explicit absolute-value bound on the quadratic-norm Bézout constant `quadNormK A (2 * e) D`. -/
theorem quadNormK_natAbs_le (A : IntBivPoly) (e : ℕ) (D : ℤ) :
    (quadNormK A (2 * e) D).natAbs ≤
      (2 * e + 1) ^ 2 * (maxCoeff2 A) ^ 2 * (D.natAbs + 1) ^ (2 * e + 1) := by
  unfold quadNormK
  set M := (2 * e + 1) * maxCoeff2 A * (D.natAbs + 1) ^ e
  have h0 : (quadEvenSum A (2 * e) D).natAbs ≤ M := quadEvenSum_natAbs_le A e D
  have h1 : (quadOddSum A (2 * e) D).natAbs ≤ M := quadOddSum_natAbs_le A e D
  have hsq0 : (quadEvenSum A (2 * e) D ^ 2).natAbs ≤ M ^ 2 := by
    rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left h0 2
  have hsq1 : (D * quadOddSum A (2 * e) D ^ 2).natAbs ≤ D.natAbs * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
  calc
    (quadEvenSum A (2 * e) D ^ 2 - D * quadOddSum A (2 * e) D ^ 2).natAbs
      ≤ (quadEvenSum A (2 * e) D ^ 2).natAbs + (D * quadOddSum A (2 * e) D ^ 2).natAbs :=
        Int.natAbs_sub_le _ _
    _ ≤ M ^ 2 + D.natAbs * M ^ 2 := Nat.add_le_add hsq0 hsq1
    _ = (D.natAbs + 1) * M ^ 2 := by ring
    _ = (2 * e + 1) ^ 2 * (maxCoeff2 A) ^ 2 * (D.natAbs + 1) ^ (2 * e + 1) := by
        simp only [M]
        rw [mul_pow, mul_pow, ← pow_mul]
        have hexp : (D.natAbs + 1) * (D.natAbs + 1) ^ (e * 2) = (D.natAbs + 1) ^ (2 * e + 1) := by
          rw [← pow_succ', mul_comm]
        calc
          (D.natAbs + 1) * ((2 * e + 1) ^ 2 * maxCoeff2 A ^ 2 * (D.natAbs + 1) ^ (e * 2))
            = (2 * e + 1) ^ 2 * maxCoeff2 A ^ 2 * ((D.natAbs + 1) * (D.natAbs + 1) ^ (e * 2)) := by ring
          _ = (2 * e + 1) ^ 2 * maxCoeff2 A ^ 2 * (D.natAbs + 1) ^ (2 * e + 1) := by rw [hexp]

/-- Coefficient height bound under `linSubst` for a homogeneous degree-`m` polynomial. -/
theorem maxCoeff2_linSubst_homog_le {P : IntBivPoly} {m H L : ℕ}
    (hP : P.IsHomogeneous m) (hPH : maxCoeff2 P ≤ H)
    {p q r s : ℤ} (hp : p.natAbs ≤ L) (hq : q.natAbs ≤ L) (hr : r.natAbs ≤ L) (hs : s.natAbs ≤ L) :
    maxCoeff2 (linSubst p q r s P) ≤ (m + 1) ^ 2 * H * (4 * L + 1) ^ m := by
  have hdeg : P.totalDegree ≤ m := hP.totalDegree_le
  have h1 := maxCoeff2_linSubst_le p q r s P
  have hsum : p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1 ≤ 4 * L + 1 := by omega
  have hpow : (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree ≤ (4 * L + 1) ^ m :=
    le_trans (Nat.pow_le_pow_left hsum _) (Nat.pow_le_pow_right (Nat.succ_pos _) hdeg)
  have hsq : (P.totalDegree + 1) ^ 2 ≤ (m + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hdeg 1) 2
  exact le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul hsq hPH) hpow)

private lemma size_maxCoeff2_linSubst_homog_le {P : IntBivPoly} {m H L : ℕ}
    (hP : P.IsHomogeneous m) (hPH : maxCoeff2 P ≤ H)
    {p q r s : ℤ} (hp : p.natAbs ≤ L) (hq : q.natAbs ≤ L) (hr : r.natAbs ≤ L) (hs : s.natAbs ≤ L) :
    (maxCoeff2 (linSubst p q r s P)).size ≤ H.size + m * (L.size + 4) + 2 * m + 4 := by
  have hle := maxCoeff2_linSubst_homog_le hP hPH hp hq hr hs
  have hsq : ((m + 1) ^ 2).size ≤ 2 * m + 3 := by
    calc
      ((m + 1) ^ 2).size ≤ 2 * (m + 1).size + 1 := nat_size_pow_le (m + 1) 2
      _ ≤ 2 * (m + 1) + 1 := by have := nat_size_le_self (m + 1); omega
      _ = 2 * m + 3 := by omega
  have hpow : ((4 * L + 1) ^ m).size ≤ m * (L.size + 4) + 1 := by
    calc
      ((4 * L + 1) ^ m).size ≤ m * (4 * L + 1).size + 1 := nat_size_pow_le (4 * L + 1) m
      _ ≤ m * (L.size + 4) + 1 := by
          have := Nat.mul_le_mul_left m (size_four_mul_add_one_le L)
          omega
  calc
    (maxCoeff2 (linSubst p q r s P)).size
      ≤ ((m + 1) ^ 2 * H * (4 * L + 1) ^ m).size := Nat.size_le_size hle
    _ ≤ ((m + 1) ^ 2 * H).size + ((4 * L + 1) ^ m).size := nat_size_mul_le _ _
    _ ≤ ((m + 1) ^ 2).size + H.size + ((4 * L + 1) ^ m).size := by
        have := nat_size_mul_le ((m + 1) ^ 2) H; omega
    _ ≤ (2 * m + 3) + H.size + (m * (L.size + 4) + 1) := by omega
    _ = H.size + m * (L.size + 4) + 2 * m + 4 := by omega

/-! ### 2. Explicit `CanonicalParam.bitSize` Bounds for All Four Lemma 4 Cases -/

/-- **Lemma 4, Case (1) Bit-Size Bound**:
`canonicalParam_of_singleLinearForm` has bit-size linear in `H.size`, `Hc.size`, and `m * L.size`. -/
theorem bitSize_canonicalParam_of_singleLinearForm {g A B C : IntBivPoly} {m H Hc L : ℕ}
    (hm : 1 ≤ m) (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β : ℤ} (hc₀ : c₀ ≠ 0) (hc₀H : c₀.natAbs ≤ Hc)
    (hαL : α.natAbs ≤ L) (hβL : β.natAbs ≤ L) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α * u + β * v) ^ m)
    (hnoBase : evalInt A β (-α) ≠ 0 ∨ evalInt B β (-α) ≠ 0)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      α * u₁ + β * v₁ ≠ 0 ∧ α * u₂ + β * v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ m ≠ evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ m ∨
       evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ m ≠ evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ m)) :
    (canonicalParam_of_singleLinearForm hm hA hB hC hon hc₀ hαβ hC_eq hnoBase hnonconst).bitSize ≤
      3 * H.size + Hc.size + 5 * m * L.size + 22 * m + 15 := by
  set A' := linSubst β α (-α) β A
  set B' := linSubst β α (-α) β B
  have hnegα : (-α).natAbs ≤ L := by simpa [Int.natAbs_neg] using hαL
  have hA'_sz : (maxCoeff2 A').size ≤ H.size + m * (L.size + 4) + 2 * m + 4 :=
    size_maxCoeff2_linSubst_homog_le hA hAH hβL hαL hnegα hβL
  have hB'_sz : (maxCoeff2 B').size ≤ H.size + m * (L.size + 4) + 2 * m + 4 :=
    size_maxCoeff2_linSubst_homog_le hB hBH hβL hαL hnegα hβL
  have hA'_hom : A'.IsHomogeneous m := isHomogeneous_linSubst hA β α (-α) β
  have hB'_hom : B'.IsHomogeneous m := isHomogeneous_linSubst hB β α (-α) β
  have hK_sz : (if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0).natAbs.size ≤
      H.size + m * (L.size + 4) + 2 * m + 4 := by
    split_ifs
    · exact le_trans (Nat.size_le_size (evalInt_one_zero_natAbs_le_maxCoeff2 hA'_hom)) hA'_sz
    · exact le_trans (Nat.size_le_size (evalInt_one_zero_natAbs_le_maxCoeff2 hB'_hom)) hB'_sz
  have hdet_le : (α ^ 2 + β ^ 2).natAbs ≤ 2 * L ^ 2 := by
    have h1 : (α ^ 2).natAbs ≤ L ^ 2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hαL 2
    have h2 : (β ^ 2).natAbs ≤ L ^ 2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hβL 2
    have h3 := Int.natAbs_add_le (α ^ 2) (β ^ 2)
    omega
  have hc'_sz : (c₀ * (α ^ 2 + β ^ 2) ^ m).natAbs.size ≤ Hc.size + m * (2 * L.size + 3) + 1 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hpow : ((α ^ 2 + β ^ 2).natAbs ^ m).size ≤ m * (2 * L.size + 3) + 1 := by
      calc
        ((α ^ 2 + β ^ 2).natAbs ^ m).size
          ≤ ((2 * L ^ 2) ^ m).size := Nat.size_le_size (Nat.pow_le_pow_left hdet_le m)
        _ ≤ m * (2 * L ^ 2).size + 1 := nat_size_pow_le (2 * L ^ 2) m
        _ ≤ m * (2 * L.size + 3) + 1 := by
            have := Nat.mul_le_mul_left m (size_two_mul_sq_le L); omega
    calc
      (c₀.natAbs * (α ^ 2 + β ^ 2).natAbs ^ m).size
        ≤ c₀.natAbs.size + ((α ^ 2 + β ^ 2).natAbs ^ m).size := nat_size_mul_le _ _
      _ ≤ Hc.size + (m * (2 * L.size + 3) + 1) :=
          Nat.add_le_add (Nat.size_le_size hc₀H) hpow
      _ = Hc.size + m * (2 * L.size + 3) + 1 := by omega
  have hbit :
      (canonicalParam_of_singleLinearForm hm hA hB hC hon hc₀ hαβ hC_eq hnoBase hnonconst).bitSize =
        m + (maxCoeff2 A').size + (maxCoeff2 B').size +
          ((c₀ * (α ^ 2 + β ^ 2) ^ m).natAbs.size +
            (if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0).natAbs.size + 1) + 1 := rfl
  rw [hbit]
  linarith

/-- **Lemma 4, Case (2) Bit-Size Bound**:
`canonicalParam_of_splitLinearForm` has bit-size linear in `H.size`, `Hc.size`, and `m * L.size`. -/
theorem bitSize_canonicalParam_of_splitLinearForm {g A B C : IntBivPoly} {m a b H Hc L : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α₁ β₁ α₂ β₂ : ℤ} (hc₀ : c₀ ≠ 0) (hc₀H : c₀.natAbs ≤ Hc)
    (hα₁L : α₁.natAbs ≤ L) (hβ₁L : β₁.natAbs ≤ L) (hα₂L : α₂.natAbs ≤ L) (hβ₂L : β₂.natAbs ≤ L)
    (hΔ : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b)
    (hnoBase1 : evalInt A (-β₁) α₁ ≠ 0 ∨ evalInt B (-β₁) α₁ ≠ 0)
    (hnoBase2 : evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0) :
    (canonicalParam_of_splitLinearForm hm ha hb hab hA hB hC hon hc₀ hΔ hC_eq
        hnoBase1 hnoBase2).bitSize ≤
      4 * H.size + Hc.size + 6 * m * L.size + 29 * m + 19 := by
  set A' := linSubst β₂ (-β₁) (-α₂) α₁ A
  set B' := linSubst β₂ (-β₁) (-α₂) α₁ B
  have hnegβ₁ : (-β₁).natAbs ≤ L := by simpa [Int.natAbs_neg] using hβ₁L
  have hnegα₂ : (-α₂).natAbs ≤ L := by simpa [Int.natAbs_neg] using hα₂L
  have hA'_sz : (maxCoeff2 A').size ≤ H.size + m * (L.size + 4) + 2 * m + 4 :=
    size_maxCoeff2_linSubst_homog_le hA hAH hβ₂L hnegβ₁ hnegα₂ hα₁L
  have hB'_sz : (maxCoeff2 B').size ≤ H.size + m * (L.size + 4) + 2 * m + 4 :=
    size_maxCoeff2_linSubst_homog_le hB hBH hβ₂L hnegβ₁ hnegα₂ hα₁L
  have hA'_hom : A'.IsHomogeneous m := isHomogeneous_linSubst hA β₂ (-β₁) (-α₂) α₁
  have hB'_hom : B'.IsHomogeneous m := isHomogeneous_linSubst hB β₂ (-β₁) (-α₂) α₁
  have hKu_sz : (if evalInt A' 0 1 ≠ 0 then evalInt A' 0 1 else evalInt B' 0 1).natAbs.size ≤
      H.size + m * (L.size + 4) + 2 * m + 4 := by
    split_ifs
    · exact le_trans (Nat.size_le_size (evalInt_zero_one_natAbs_le_maxCoeff2 hA'_hom)) hA'_sz
    · exact le_trans (Nat.size_le_size (evalInt_zero_one_natAbs_le_maxCoeff2 hB'_hom)) hB'_sz
  have hKv_sz : (if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0).natAbs.size ≤
      H.size + m * (L.size + 4) + 2 * m + 4 := by
    split_ifs
    · exact le_trans (Nat.size_le_size (evalInt_one_zero_natAbs_le_maxCoeff2 hA'_hom)) hA'_sz
    · exact le_trans (Nat.size_le_size (evalInt_one_zero_natAbs_le_maxCoeff2 hB'_hom)) hB'_sz
  have hΔ_le : (α₁ * β₂ - α₂ * β₁).natAbs ≤ 2 * L ^ 2 := by
    have h1 : (α₁ * β₂).natAbs ≤ L ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hα₁L hβ₂L
    have h2 : (α₂ * β₁).natAbs ≤ L ^ 2 := by
      rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hα₂L hβ₁L
    have h3 := Int.natAbs_sub_le (α₁ * β₂) (α₂ * β₁)
    omega
  have hc'_sz : (c₀ * (α₁ * β₂ - α₂ * β₁) ^ m).natAbs.size ≤ Hc.size + m * (2 * L.size + 3) + 1 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hpow : ((α₁ * β₂ - α₂ * β₁).natAbs ^ m).size ≤ m * (2 * L.size + 3) + 1 := by
      calc
        ((α₁ * β₂ - α₂ * β₁).natAbs ^ m).size
          ≤ ((2 * L ^ 2) ^ m).size := Nat.size_le_size (Nat.pow_le_pow_left hΔ_le m)
        _ ≤ m * (2 * L ^ 2).size + 1 := nat_size_pow_le (2 * L ^ 2) m
        _ ≤ m * (2 * L.size + 3) + 1 := by
            have := Nat.mul_le_mul_left m (size_two_mul_sq_le L); omega
    calc
      (c₀.natAbs * (α₁ * β₂ - α₂ * β₁).natAbs ^ m).size
        ≤ c₀.natAbs.size + ((α₁ * β₂ - α₂ * β₁).natAbs ^ m).size := nat_size_mul_le _ _
      _ ≤ Hc.size + (m * (2 * L.size + 3) + 1) :=
          Nat.add_le_add (Nat.size_le_size hc₀H) hpow
      _ = Hc.size + m * (2 * L.size + 3) + 1 := by omega
  have hbit :
      (canonicalParam_of_splitLinearForm hm ha hb hab hA hB hC hon hc₀ hΔ hC_eq
          hnoBase1 hnoBase2).bitSize =
        m + (maxCoeff2 A').size + (maxCoeff2 B').size +
          (a + b + (c₀ * (α₁ * β₂ - α₂ * β₁) ^ m).natAbs.size +
            (if evalInt A' 0 1 ≠ 0 then evalInt A' 0 1 else evalInt B' 0 1).natAbs.size +
            (if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0).natAbs.size + 1) + 1 := rfl
  rw [hbit, hab]
  linarith

/-- **Lemma 4, Cases (3) & (4) Bit-Size Bound**:
`canonicalParam_of_quadForm` (both imaginary and real quadratic branches) has bit-size linear
in `H.size`, `Hc.size`, and `e * L.size`. -/
theorem bitSize_canonicalParam_of_quadForm {g A B C : IntBivPoly} {e H Hc L : ℕ}
    (he : 1 ≤ e)
    (hA : A.IsHomogeneous (2 * e)) (hB : B.IsHomogeneous (2 * e)) (hC : C.IsHomogeneous (2 * e))
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β γ : ℤ} (hc₀ : c₀ ≠ 0) (hα : α ≠ 0)
    (hc₀H : c₀.natAbs ≤ Hc) (hαL : α.natAbs ≤ L) (hβL : β.natAbs ≤ L) (hγL : γ.natAbs ≤ L)
    (hnonsq : ¬ IsSquare (β ^ 2 - 4 * α * γ))
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ e)
    (hnoBase :
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0))
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2 ≠ 0 ∧
      α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2 ≠ 0 ∧
      (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e ∨
       evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e)) :
    (canonicalParam_of_quadForm he hA hB hC hon hc₀ hα hnonsq hC_eq hnoBase hnonconst).bitSize ≤
      4 * H.size + Hc.size + (13 * e + 4) * L.size + 73 * e + 34 := by
  set A' := linSubst 1 (-β) 0 (2 * α) A
  set B' := linSubst 1 (-β) 0 (2 * α) B
  set D : ℤ := β ^ 2 - 4 * α * γ
  set K : ℤ := if quadNormK A' (2 * e) D ≠ 0 then quadNormK A' (2 * e) D else quadNormK B' (2 * e) D
  have h1L : (1 : ℤ).natAbs ≤ 2 * L + 1 := by omega
  have hnegβ : (-β).natAbs ≤ 2 * L + 1 := by rw [Int.natAbs_neg]; omega
  have h0L : (0 : ℤ).natAbs ≤ 2 * L + 1 := by omega
  have h2α : (2 * α).natAbs ≤ 2 * L + 1 := by
    have : (2 * α).natAbs = 2 * α.natAbs := by simp [Int.natAbs_mul]
    omega
  have hsub_bound : ∀ {P : IntBivPoly}, P.IsHomogeneous (2 * e) → maxCoeff2 P ≤ H →
      (maxCoeff2 (linSubst 1 (-β) 0 (2 * α) P)).size ≤ H.size + 2 * e * L.size + 14 * e + 4 := by
    intro P hP hPH
    have hle := maxCoeff2_linSubst_homog_le hP hPH h1L hnegβ h0L h2α
    have h4 : 4 * (2 * L + 1) + 1 = 8 * L + 5 := by ring
    rw [h4] at hle
    have hsq : ((2 * e + 1) ^ 2).size ≤ 4 * e + 3 := by
      calc
        ((2 * e + 1) ^ 2).size ≤ 2 * (2 * e + 1).size + 1 := nat_size_pow_le (2 * e + 1) 2
        _ ≤ 2 * (2 * e + 1) + 1 := by have := nat_size_le_self (2 * e + 1); omega
        _ = 4 * e + 3 := by omega
    have hpow : ((8 * L + 5) ^ (2 * e)).size ≤ 2 * e * (L.size + 5) + 1 := by
      calc
        ((8 * L + 5) ^ (2 * e)).size
          ≤ (2 * e) * (8 * L + 5).size + 1 := nat_size_pow_le (8 * L + 5) (2 * e)
        _ ≤ (2 * e) * (L.size + 5) + 1 := by
            have := Nat.mul_le_mul_left (2 * e) (size_eight_mul_add_five_le L); omega
    calc
      (maxCoeff2 (linSubst 1 (-β) 0 (2 * α) P)).size
        ≤ ((2 * e + 1) ^ 2 * H * (8 * L + 5) ^ (2 * e)).size := Nat.size_le_size hle
      _ ≤ ((2 * e + 1) ^ 2 * H).size + ((8 * L + 5) ^ (2 * e)).size := nat_size_mul_le _ _
      _ ≤ ((2 * e + 1) ^ 2).size + H.size + ((8 * L + 5) ^ (2 * e)).size := by
          have := nat_size_mul_le ((2 * e + 1) ^ 2) H; omega
      _ ≤ (4 * e + 3) + H.size + (2 * e * (L.size + 5) + 1) := by omega
      _ = H.size + 2 * e * L.size + 14 * e + 4 := by ring
  have hA'_sz : (maxCoeff2 A').size ≤ H.size + 2 * e * L.size + 14 * e + 4 := hsub_bound hA hAH
  have hB'_sz : (maxCoeff2 B').size ≤ H.size + 2 * e * L.size + 14 * e + 4 := hsub_bound hB hBH
  have hD_le : D.natAbs ≤ 5 * L ^ 2 := by
    have h1 : (β ^ 2).natAbs ≤ L ^ 2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hβL 2
    have h2 : (4 * α * γ).natAbs ≤ 4 * L ^ 2 := by
      have : (4 * α * γ).natAbs = 4 * (α.natAbs * γ.natAbs) := by
        simp [Int.natAbs_mul, mul_assoc]
      rw [this, sq]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hαL hγL)
    have h3 := Int.natAbs_sub_le (β ^ 2) (4 * α * γ)
    omega
  have hD1_sz : (D.natAbs + 1).size ≤ 2 * L.size + 5 :=
    le_trans (Nat.size_le_size (by omega : D.natAbs + 1 ≤ 5 * L ^ 2 + 1))
      (size_five_mul_sq_add_one_le L)
  have hD_sz : D.natAbs.size ≤ 2 * L.size + 5 :=
    le_trans (Nat.size_le_size (Nat.le_succ _)) hD1_sz
  have hc'_sz : (c₀ * α ^ e).natAbs.size ≤ Hc.size + e * L.size + 1 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    have hpow : (α.natAbs ^ e).size ≤ e * L.size + 1 := by
      calc
        (α.natAbs ^ e).size ≤ (L ^ e).size := Nat.size_le_size (Nat.pow_le_pow_left hαL e)
        _ ≤ e * L.size + 1 := nat_size_pow_le L e
    calc
      (c₀.natAbs * α.natAbs ^ e).size
        ≤ c₀.natAbs.size + (α.natAbs ^ e).size := nat_size_mul_le _ _
      _ ≤ Hc.size + (e * L.size + 1) := Nat.add_le_add (Nat.size_le_size hc₀H) hpow
      _ = Hc.size + e * L.size + 1 := by omega
  have hK_poly : ∀ P : IntBivPoly, (maxCoeff2 P).size ≤ H.size + 2 * e * L.size + 14 * e + 4 →
      (quadNormK P (2 * e) D).natAbs.size ≤ 2 * H.size + (8 * e + 2) * L.size + 42 * e + 18 := by
    intro P hPsz
    have hle := quadNormK_natAbs_le P e D
    have hsq1 : ((2 * e + 1) ^ 2).size ≤ 4 * e + 3 := by
      calc
        ((2 * e + 1) ^ 2).size ≤ 2 * (2 * e + 1).size + 1 := nat_size_pow_le (2 * e + 1) 2
        _ ≤ 2 * (2 * e + 1) + 1 := by have := nat_size_le_self (2 * e + 1); omega
        _ = 4 * e + 3 := by omega
    have hsq2 : ((maxCoeff2 P) ^ 2).size ≤ 2 * (maxCoeff2 P).size + 1 :=
      nat_size_pow_le (maxCoeff2 P) 2
    have hpowD : ((D.natAbs + 1) ^ (2 * e + 1)).size ≤ (2 * e + 1) * (2 * L.size + 5) + 1 := by
      calc
        ((D.natAbs + 1) ^ (2 * e + 1)).size
          ≤ (2 * e + 1) * (D.natAbs + 1).size + 1 := nat_size_pow_le (D.natAbs + 1) (2 * e + 1)
        _ ≤ (2 * e + 1) * (2 * L.size + 5) + 1 := by
            have := Nat.mul_le_mul_left (2 * e + 1) hD1_sz; omega
    calc
      (quadNormK P (2 * e) D).natAbs.size
        ≤ ((2 * e + 1) ^ 2 * (maxCoeff2 P) ^ 2 * (D.natAbs + 1) ^ (2 * e + 1)).size :=
          Nat.size_le_size hle
      _ ≤ ((2 * e + 1) ^ 2 * (maxCoeff2 P) ^ 2).size + ((D.natAbs + 1) ^ (2 * e + 1)).size :=
          nat_size_mul_le _ _
      _ ≤ ((2 * e + 1) ^ 2).size + ((maxCoeff2 P) ^ 2).size + ((D.natAbs + 1) ^ (2 * e + 1)).size := by
          have := nat_size_mul_le ((2 * e + 1) ^ 2) ((maxCoeff2 P) ^ 2); omega
      _ ≤ (4 * e + 3) + (2 * (maxCoeff2 P).size + 1) + ((2 * e + 1) * (2 * L.size + 5) + 1) := by omega
      _ ≤ 2 * H.size + (8 * e + 2) * L.size + 42 * e + 18 := by linarith
  have hK_sz : K.natAbs.size ≤ 2 * H.size + (8 * e + 2) * L.size + 42 * e + 18 := by
    dsimp only [K]
    split_ifs
    · exact hK_poly A' hA'_sz
    · exact hK_poly B' hB'_sz
  have hbit :
      (canonicalParam_of_quadForm he hA hB hC hon hc₀ hα hnonsq hC_eq hnoBase hnonconst).bitSize =
        2 * e + (maxCoeff2 A').size + (maxCoeff2 B').size +
          (e + (c₀ * α ^ e).natAbs.size + D.natAbs.size + K.natAbs.size + 1) + 1 := by
    unfold canonicalParam_of_quadForm
    dsimp only [K]
    split_ifs <;> rfl
  rw [hbit]
  linarith

/-! ### 3. Conic Pullback Bit-Size Bridge -/

/-- **Bit lengths after the denominator reduction.**
The bivariate forms `(A, B, C)` produced by `conicPullback_of_small_zero` have coefficient
bit-lengths explicitly bounded by a bilinear function of `k` and the input bit-lengths
`Hp.size, H.size, P.size, W.size`. -/
theorem size_maxCoeff2_conicPullback_le {g : IntBivPoly}
    (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ)
    (hp : ternaryQuad a b c d e f p = 0)
    (P₁ P₂ Q : IntTernPoly) {k H P W Hp : ℕ}
    (hP1 : P₁.IsHomogeneous k) (hP2 : P₂.IsHomogeneous k) (hQ : Q.IsHomogeneous k)
    (hP1H : maxCoeff3 P₁ ≤ Hp) (hP2H : maxCoeff3 P₂ ≤ Hp) (hQH : maxCoeff3 Q ≤ Hp)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H)
    (hd : d.natAbs ≤ H) (he : e.natAbs ≤ H) (hf : f.natAbs ≤ H)
    (hp1 : p.1.natAbs ≤ P) (hp2 : p.2.1.natAbs ≤ P) (hp3 : p.2.2.natAbs ≤ P)
    (hw11 : w₁.1.natAbs ≤ W) (hw12 : w₁.2.1.natAbs ≤ W) (hw13 : w₁.2.2.natAbs ≤ W)
    (hw21 : w₂.1.natAbs ≤ W) (hw22 : w₂.2.1.natAbs ≤ W) (hw23 : w₂.2.2.natAbs ≤ W)
    (hHpos : 1 ≤ H) (hPpos : 1 ≤ P) (hWpos : 1 ≤ W)
    (hmap : ∀ x y z : ℤ, ternaryQuad a b c d e f (x, y, z) = 0 →
      evalInt3 Q x y z ≠ 0 → evalInt3 Q x y z ∣ evalInt3 P₁ x y z →
      evalInt3 Q x y z ∣ evalInt3 P₂ x y z →
      evalInt g (evalInt3 P₁ x y z / evalInt3 Q x y z)
        (evalInt3 P₂ x y z / evalInt3 Q x y z) = 0) :
    let (U, V, Wp) := conicProjectPoly a b c d e f p w₁ w₂
    let A := pullback3 P₁ U V Wp
    let B := pullback3 P₂ U V Wp
    let C := pullback3 Q U V Wp
    (maxCoeff2 A).size ≤ Hp.size + k * (H.size + P.size + 2 * W.size + 11) + 3 * k + 5 ∧
    (maxCoeff2 B).size ≤ Hp.size + k * (H.size + P.size + 2 * W.size + 11) + 3 * k + 5 ∧
    (maxCoeff2 C).size ≤ Hp.size + k * (H.size + P.size + 2 * W.size + 11) + 3 * k + 5 := by
  have hcb := conicPullback_of_small_zero a b c d e f p w₁ w₂ hp P₁ P₂ Q
    hP1 hP2 hQ hP1H hP2H hQH ha hb hc hd he hf hp1 hp2 hp3 hw11 hw12 hw13 hw21 hw22 hw23
    hHpos hPpos hWpos hmap
  rcases hhom : conicProjectPoly a b c d e f p w₁ w₂ with ⟨U, V, Wp⟩
  rw [hhom] at hcb
  dsimp only at hcb ⊢
  rcases hcb with ⟨_, _, _, _, hA_le, hB_le, hC_le⟩
  have hceil : ((k + 1) ^ 3 * Hp * (648 * H * P * W ^ 2) ^ k).size ≤
      Hp.size + k * (H.size + P.size + 2 * W.size + 11) + 3 * k + 5 := by
    have h648 : (648 : ℕ).size = 10 := by decide
    have hbase : (648 * H * P * W ^ 2).size ≤ H.size + P.size + 2 * W.size + 11 := by
      have h1 := nat_size_mul_le (648 * H * P) (W ^ 2)
      have h2 := nat_size_mul_le (648 * H) P
      have h3 := nat_size_mul_le 648 H
      have h4 := nat_size_pow_le W 2
      omega
    have hpow : ((648 * H * P * W ^ 2) ^ k).size ≤
        k * (H.size + P.size + 2 * W.size + 11) + 1 := by
      calc
        ((648 * H * P * W ^ 2) ^ k).size
          ≤ k * (648 * H * P * W ^ 2).size + 1 := nat_size_pow_le _ k
        _ ≤ k * (H.size + P.size + 2 * W.size + 11) + 1 := by
            have := Nat.mul_le_mul_left k hbase; omega
    have hcube : ((k + 1) ^ 3).size ≤ 3 * k + 4 := by
      calc
        ((k + 1) ^ 3).size ≤ 3 * (k + 1).size + 1 := nat_size_pow_le (k + 1) 3
        _ ≤ 3 * (k + 1) + 1 := by have := nat_size_le_self (k + 1); omega
        _ = 3 * k + 4 := by omega
    have hm1 := nat_size_mul_le ((k + 1) ^ 3 * Hp) ((648 * H * P * W ^ 2) ^ k)
    have hm2 := nat_size_mul_le ((k + 1) ^ 3) Hp
    omega
  exact ⟨le_trans (Nat.size_le_size hA_le) hceil,
    le_trans (Nat.size_le_size hB_le) hceil,
    le_trans (Nat.size_le_size hC_le) hceil⟩

end Smale5
