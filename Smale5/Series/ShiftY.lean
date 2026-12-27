/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GaussNorm

/-! # Translation in the root variable

Translation by a power series preserves the discriminant. In the cubic case it gives the
normalization needed at tame places.
-/

open scoped BigOperators
open IsDedekindDomain NumberField

namespace Smale5

/-! ### 1. Arbitrary Formal Power-Series `Y`-Translation (`Y ↦ Y + a(T)`) -/

section SeriesShiftY

variable {K : Type*} [Field K]

/-- Arbitrary formal power-series `Y`-translation `G₁(T, Y) = G(T, Y + a(T))`. -/
noncomputable def seriesShiftY (a : ℕ → K) (c : ℕ → ℕ → K) (d : ℕ) : ℕ → ℕ → K :=
  fun j k =>
    (((bivTrunc c (k + 1) d).comp (Polynomial.X + Polynomial.C (seqTrunc a (k + 1)))).coeff j).coeff k

/-- Local helper: valuation of a `Finset.sum` is bounded by `B`. -/
private lemma val_finset_sum_le_sy {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K) (B : Γ₀)
    (hf : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (v.map_add _ _) (max_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Local helper: strict upper bound on a `Finset.sum` when `0 < B`. -/
private lemma val_finset_sum_lt_sy {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} (s : Finset ι) (f : ι → K) {B : Γ₀} (hB : 0 < B)
    (hf : ∀ i ∈ s, v (f i) < B) : v (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Local helper: valuation of polynomial product coefficients is `≤ 1` when factors are `v`-integral. -/
private lemma val_poly_mul_le_one_sy {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {p q : Polynomial K}
    (hp : ∀ k, v (p.coeff k) ≤ 1) (hq : ∀ k, v (q.coeff k) ≤ 1) (k : ℕ) :
    v ((p * q).coeff k) ≤ 1 := by
  rw [Polynomial.coeff_mul]
  refine val_finset_sum_le_sy v _ _ 1 fun x _ => ?_
  rw [map_mul]
  exact mul_le_one' (hp x.1) (hq x.2)

/-- Local helper: `X ^ M₁ ∣ seqTrunc f M₂ - seqTrunc f M₁` for `M₁ ≤ M₂`. -/
private lemma seqTrunc_sub_dvd_sy (f : ℕ → K) {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) :
    (Polynomial.X : Polynomial K) ^ M₁ ∣ seqTrunc f M₂ - seqTrunc f M₁ := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
    ite_eq_left (by omega), ite_eq_left hk, sub_self]

/-- Local helper: `X ^ M₁` divides every coefficient difference of
`(bivTrunc c M₂ d).comp (X + C (seqTrunc a M₂))` vs `M₁` for `M₁ ≤ M₂`. -/
private lemma bivTrunc_comp_shift_congr (a : ℕ → K) (c : ℕ → ℕ → K) (d : ℕ)
    {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) (j : ℕ) :
    (Polynomial.X : Polynomial K) ^ M₁ ∣
      ((bivTrunc c M₂ d).comp (Polynomial.X + Polynomial.C (seqTrunc a M₂))).coeff j -
      ((bivTrunc c M₁ d).comp (Polynomial.X + Polynomial.C (seqTrunc a M₁))).coeff j := by
  set P₂ := bivTrunc c M₂ d
  set P₁ := bivTrunc c M₁ d
  set s₂ := seqTrunc a M₂
  set s₁ := seqTrunc a M₁
  have hP_diff : ∀ i, (Polynomial.X : Polynomial K) ^ M₁ ∣ P₂.coeff i - P₁.coeff i := by
    intro i
    rw [bivTrunc_coeff, bivTrunc_coeff]
    split_ifs
    · exact seqTrunc_sub_dvd_sy (c i) hle
    · simp
  have hs_diff : (Polynomial.X : Polynomial K) ^ M₁ ∣ s₂ - s₁ := seqTrunc_sub_dvd_sy a hle
  have hpow_diff : ∀ i r, (Polynomial.X : Polynomial K) ^ M₁ ∣
      ((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff r -
      ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff r := by
    intro i
    induction i with
    | zero => intro r; simp
    | succ i ih =>
      intro r
      rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun x _ => ?_
      have hlin : (Polynomial.X : Polynomial K) ^ M₁ ∣
          (Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)).coeff x.2 -
          (Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)).coeff x.2 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_C]
        split_ifs <;> simp [hs_diff]
      have hsplit :
          ((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff x.1 *
            (Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)).coeff x.2 -
          ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff x.1 *
            (Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)).coeff x.2 =
          (((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff x.1 -
            ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff x.1) *
            (Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)).coeff x.2 +
          ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff x.1 *
            ((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)).coeff x.2 -
              (Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)).coeff x.2) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left (ih x.1) _) (dvd_mul_of_dvd_right hlin _)
  have hcomp_eq : ∀ (P : Polynomial (Polynomial K)) (s : Polynomial K),
      (∀ i > d, P.coeff i = 0) →
      (P.comp (Polynomial.X + Polynomial.C s)).coeff j =
        ∑ i ∈ Finset.range (d + 1),
          P.coeff i * ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff j := by
    intro P s hP_hi
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff]
    have hsum1 : ∑ i ∈ Finset.range (P.natDegree + 1),
        (Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C s) ^ i).coeff j =
        ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_C_mul]
    rw [hsum1]
    have hsub : ∀ n ≥ d + 1,
        ∑ i ∈ Finset.range n,
          P.coeff i * ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff j =
        ∑ i ∈ Finset.range (d + 1),
          P.coeff i * ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff j := by
      intro n hn
      symm
      refine Finset.sum_subset (Finset.range_mono hn) fun i _ hnot => ?_
      have hi : i > d := by
        rw [Finset.mem_range] at hnot; omega
      rw [hP_hi i hi, zero_mul]
    by_cases hle' : d + 1 ≤ P.natDegree + 1
    · exact hsub (P.natDegree + 1) hle'
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot => ?_
      have hi : P.natDegree < i := by
        rw [Finset.mem_range] at hnot; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
  have hP₂_hi : ∀ i > d, P₂.coeff i = 0 := fun i hi => by
    rw [bivTrunc_coeff, ite_eq_right (by omega)]
  have hP₁_hi : ∀ i > d, P₁.coeff i = 0 := fun i hi => by
    rw [bivTrunc_coeff, ite_eq_right (by omega)]
  rw [hcomp_eq P₂ s₂ hP₂_hi, hcomp_eq P₁ s₁ hP₁_hi, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have hsplit :
      P₂.coeff i * ((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff j -
      P₁.coeff i * ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff j =
      (P₂.coeff i - P₁.coeff i) *
        ((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff j +
      P₁.coeff i *
        (((Polynomial.X + Polynomial.C s₂ : Polynomial (Polynomial K)) ^ i).coeff j -
         ((Polynomial.X + Polynomial.C s₁ : Polynomial (Polynomial K)) ^ i).coeff j) := by ring
  rw [hsplit]
  exact dvd_add (dvd_mul_of_dvd_left (hP_diff i) _) (dvd_mul_of_dvd_right (hpow_diff i j) _)

/-- Coefficient-wise congruence between `bivTrunc (seriesShiftY a c d) M d` and
`(bivTrunc c M d).comp (X + C (seqTrunc a M))` modulo `X ^ M`. -/
lemma bivTrunc_seriesShiftY_congr (a : ℕ → K) (c : ℕ → ℕ → K) (d M j : ℕ) :
    (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc (seriesShiftY a c d) M d).coeff j -
      ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).coeff j := by
  by_cases hj : j ≤ d
  · rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, ite_eq_left ⟨hj, hk⟩]
    simp only [seriesShiftY]
    have hcon := bivTrunc_comp_shift_congr a c d (by omega : k + 1 ≤ M) j
    have h0 := (Polynomial.X_pow_dvd_iff.mp hcon) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    have heq := sub_eq_zero.mp h0
    rw [heq, sub_self]
  · rw [bivTrunc_coeff, ite_eq_right hj, zero_sub, dvd_neg]
    have hdeg_le : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).natDegree ≤ d := by
      have hP : (bivTrunc c M d).natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [bivTrunc_coeff, ite_eq_right (by omega)]
      calc ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).natDegree
          ≤ (bivTrunc c M d).natDegree * (Polynomial.X + Polynomial.C (seqTrunc a M)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ d * 1 := by
            rw [Polynomial.natDegree_X_add_C]; exact Nat.mul_le_mul_right 1 hP
        _ = d := mul_one d
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

/-- Explicit formula for the `(d - 1)`-th coefficient series of `seriesShiftY a c d`:
`(seriesShiftY a c d) (d - 1) k = c (d - 1) k + d * a k`. -/
theorem seriesShiftY_coeff_pred (a : ℕ → K) {c : ℕ → ℕ → K} {d : ℕ}
    (hd : 1 ≤ d) (hc_mon : IsMonicSeries c d) (k : ℕ) :
    seriesShiftY a c d (d - 1) k = c (d - 1) k + (d : K) * a k := by
  simp only [seriesShiftY]
  set G := bivTrunc c (k + 1) d
  set s := seqTrunc a (k + 1)
  have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
  have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
  have hcoeff_dm1 : (G.comp (Polynomial.X + Polynomial.C s)).coeff (d - 1) =
      G.coeff (d - 1) + (d : Polynomial K) * s := by
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, hG_d, Finset.sum_range_succ,
      Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hGd : G.coeff d = 1 := by rw [← hG_d]; exact hG_m.leadingCoeff
    have hpow_d : (Polynomial.C (G.coeff d) * (Polynomial.X + Polynomial.C s) ^ d).coeff (d - 1) =
        (d : Polynomial K) * s := by
      rw [hGd, map_one, one_mul, add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - 1)]
      · have hd1 : d - (d - 1) = 1 := by omega
        rw [hd1, pow_one, mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
          Nat.sub_self, Polynomial.coeff_C_mul, Polynomial.coeff_natCast_ite, ite_eq_left rfl,
          Nat.choose_symm_of_eq_add (by omega : d = d - 1 + 1), Nat.choose_one_right, mul_comm]
      · intro i hi hne
        have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc, Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · have hi_lt : i < d - 1 := by omega
          have hsub_ne : d - 1 - i ≠ 0 := by omega
          rw [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_natCast_ite,
            ite_eq_right hsub_ne, Nat.cast_zero, mul_zero]
        · rfl
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hsum_low : (∑ i ∈ Finset.range d,
        (Polynomial.C (G.coeff i) * (Polynomial.X + Polynomial.C s) ^ i).coeff (d - 1)) =
        G.coeff (d - 1) := by
      rw [Finset.sum_eq_single (d - 1)]
      · rw [Polynomial.coeff_C_mul]
        set P : Polynomial (Polynomial K) := (Polynomial.X + Polynomial.C s) ^ (d - 1)
        have hmon : P.Monic := (Polynomial.monic_X_add_C s).pow (d - 1)
        have hdeg : P.natDegree = d - 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        have hlc : P.coeff (d - 1) = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
        rw [hlc, mul_one]
      · intro i hi hne
        have hi_lt : i < d := Finset.mem_range.mp hi
        rw [Polynomial.coeff_C_mul]
        have hdeg : ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).natDegree = i := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.X + Polynomial.C s) ^ i)
          (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hpow_d, hsum_low, add_comm]
  rw [hcoeff_dm1, Polynomial.coeff_add]
  have hGd1 : (G.coeff (d - 1)).coeff k = c (d - 1) k := by
    rw [bivTrunc_coeff_coeff, ite_eq_left ⟨by omega, Nat.lt_succ_self k⟩]
  have hds : ((d : Polynomial K) * s).coeff k = (d : K) * a k := by
    rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, seqTrunc_coeff,
      ite_eq_left (Nat.lt_succ_self k)]
  rw [hGd1, hds]

/-- **Arbitrary Power-Series `Y`-Translation Theorem**:
for any `v`-integral shift `a : ℕ → K` (`∀ k, v (a k) ≤ 1`), `c₁ = seriesShiftY a c d` preserves
`IsMonicSeries`, `v`-integrality, exact `seriesDiscCoeff` (`∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k`),
`IsUnitLeading`, formal roots (`y₁ n = y n - a n`), exact `v`-integrality equivalence, and
arbitrary radius bounds (`R ≤ 1`, `1 ≤ B`). Works for all valuations including wild primes. -/
theorem seriesShiftY_unitDisc {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d ν : ℕ} {a : ℕ → K} {c : ℕ → ℕ → K} {y : ℕ → K}
    (_hd : 1 ≤ d)
    (ha_val : ∀ k, v (a k) ≤ 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesShiftY a c d
    let y₁ := fun n => y n - a n
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k) ∧
    IsUnitLeading v (seriesDiscCoeff c₁ d) ν ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) ∧
    ((∀ n, v (y₁ n) ≤ 1) ↔ (∀ n, v (y n) ≤ 1)) ∧
    (∀ (R B : Γ₀), R ≤ 1 → 1 ≤ B →
      (∀ n, v (y₁ n) * R ^ n ≤ B) → (∀ n, v (y n) * R ^ n ≤ B)) := by
  intro c₁ y₁
  -- 1. Monicity
  have hc₁_mon : IsMonicSeries c₁ d := by
    refine ⟨fun k => ?_, fun j hj k => ?_⟩
    · simp only [c₁, seriesShiftY]
      set G := bivTrunc c (k + 1) d
      set s := seqTrunc a (k + 1)
      have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hcomp_m : (G.comp (Polynomial.X + Polynomial.C s)).Monic :=
        hG_m.comp (Polynomial.monic_X_add_C s) (by rw [Polynomial.natDegree_X_add_C]; omega)
      have hcomp_d : (G.comp (Polynomial.X + Polynomial.C s)).natDegree = d := by
        rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      have hcoeff_d : (G.comp (Polynomial.X + Polynomial.C s)).coeff d = 1 := by
        rw [← hcomp_d]; exact hcomp_m.leadingCoeff
      rw [hcoeff_d, Polynomial.coeff_one]
    · simp only [c₁, seriesShiftY]
      set G := bivTrunc c (k + 1) d
      set s := seqTrunc a (k + 1)
      have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
      have hcomp_d : (G.comp (Polynomial.X + Polynomial.C s)).natDegree = d := by
        rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := G.comp (Polynomial.X + Polynomial.C s))
        (by omega), Polynomial.coeff_zero]
  -- 2. `v`-integrality
  have hc₁_val : ∀ j k, v (c₁ j k) ≤ 1 := by
    intro j k
    simp only [c₁, seriesShiftY]
    set G := bivTrunc c (k + 1) d
    set s := seqTrunc a (k + 1)
    have hG_int : ∀ i t, v ((G.coeff i).coeff t) ≤ 1 := fun i t => by
      rw [bivTrunc_coeff_coeff]
      split_ifs
      · exact hc_val i t
      · simp
    have hs_int : ∀ t, v (s.coeff t) ≤ 1 := fun t => by
      rw [seqTrunc_coeff]
      split_ifs
      · exact ha_val t
      · simp
    have hX_add_pow : ∀ i r t,
        v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff r).coeff t) ≤ 1 := by
      intro i
      induction i with
      | zero =>
        intro r t
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> simp
        · simp
      | succ i ih =>
        intro r t
        rw [pow_succ, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
        refine val_finset_sum_le_sy v _ _ 1 fun x _ => ?_
        refine val_poly_mul_le_one_sy v (ih x.1) (fun u => ?_) t
        rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs
        · rw [Polynomial.coeff_add]
          refine le_trans (v.map_add _ _) (max_le ?_ (hs_int u))
          rw [Polynomial.coeff_one]; split_ifs <;> simp
        · rw [add_zero, Polynomial.coeff_one]; split_ifs <;> simp
        · rw [zero_add]; exact hs_int u
        · simp
    rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine val_finset_sum_le_sy v _ _ 1 fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    exact val_poly_mul_le_one_sy v (hG_int i) (hX_add_pow i j) k
  -- 3. Exact discriminant invariance
  have hdisc_eq : ∀ k, seriesDiscCoeff c₁ d k = seriesDiscCoeff c d k := by
    intro k
    unfold seriesDiscCoeff
    dsimp only
    set G := bivTrunc c (k + 1) d
    set s := seqTrunc a (k + 1)
    set G_sh := G.comp (Polynomial.X + Polynomial.C s)
    have hcongr := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := k + 1)
      (bivTrunc_seriesShiftY_congr a c d (k + 1))
    have h0 := (Polynomial.X_pow_dvd_iff.mp hcongr) k (Nat.lt_succ_self k)
    rw [Polynomial.coeff_sub] at h0
    rw [sub_eq_zero.mp h0]
    have hG_m := bivTrunc_monic hc_mon (by omega : 1 ≤ k + 1)
    have hG_d := bivTrunc_natDegree hc_mon (by omega : 1 ≤ k + 1)
    have hG_sh_m : G_sh.Monic :=
      hG_m.comp (Polynomial.monic_X_add_C s) (by rw [Polynomial.natDegree_X_add_C]; omega)
    have hG_sh_d : G_sh.natDegree = d := by
      rw [Polynomial.natDegree_comp, hG_d, Polynomial.natDegree_X_add_C, mul_one]
    have hG_sh_taylor : G_sh = G.taylor s := by rw [Polynomial.taylor_apply]
    have hG_sh_deriv : G_sh.derivative = G.derivative.taylor s := by
      change (G.comp (Polynomial.X + Polynomial.C s)).derivative = _
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.taylor_apply]
    have hD_deg : G.derivative.natDegree ≤ d - 1 := by
      rw [← hG_d]; exact Polynomial.natDegree_derivative_le G
    have hD_eq : G_sh.derivative.natDegree = G.derivative.natDegree := by
      rw [hG_sh_deriv, Polynomial.taylor_apply, Polynomial.natDegree_comp,
        Polynomial.natDegree_X_add_C, mul_one]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hD_deg
    have hr1 : d - 1 = G_sh.derivative.natDegree + r := by omega
    have hL : G_sh.resultant G_sh.derivative d (d - 1) =
        G_sh.leadingCoeff ^ r * G_sh.resultant G_sh.derivative := by
      rw [hr1, ← hG_sh_d, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G_sh G_sh.derivative G_sh.natDegree G_sh.derivative.natDegree r le_rfl
    have hR : G.resultant G.derivative d (d - 1) =
        G.leadingCoeff ^ r * G.resultant G.derivative := by
      rw [hr, ← hG_d, Polynomial.leadingCoeff]
      exact Polynomial.resultant_add_right_deg G G.derivative G.natDegree G.derivative.natDegree r le_rfl
    have ht := Polynomial.resultant_taylor G G.derivative s
    rw [← hG_sh_taylor, ← hG_sh_deriv] at ht
    rw [hL, hR, hG_sh_m.leadingCoeff, hG_m.leadingCoeff, ht]
  -- 4. Unit-leading preservation
  have hΔ₁_ul : IsUnitLeading v (seriesDiscCoeff c₁ d) ν := by
    refine ⟨?_, fun k hk => ?_, fun k => ?_⟩
    · rw [hdisc_eq]; exact hΔ_ul.1
    · rw [hdisc_eq]; exact hΔ_ul.2.1 k hk
    · rw [hdisc_eq, hdisc_eq]; exact hΔ_ul.2.2 k
  -- 5. Formal root transfer
  have hroot₁ : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M) := by
    intro M
    have hsum_y : seqTrunc y₁ M + seqTrunc a M = seqTrunc y M := by
      ext k
      rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, seqTrunc_coeff]
      split_ifs
      · simp only [y₁]; ring
      · simp
    have hev_sh : ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).eval (seqTrunc y₁ M) =
        (bivTrunc c M d).eval (seqTrunc y M) := by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hsum_y]
    have hdiff : (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
        ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).eval (seqTrunc y₁ M) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      set N := max (bivTrunc c₁ M d).natDegree
        ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).natDegree + 1
      have hpad : ∀ (P : Polynomial (Polynomial K)), P.natDegree + 1 ≤ N →
          ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (seqTrunc y₁ M) ^ i =
          ∑ i ∈ Finset.range N, P.coeff i * (seqTrunc y₁ M) ^ i := by
        intro P hP
        refine Finset.sum_subset (Finset.range_mono hP) fun i _ hnot => ?_
        rw [Finset.mem_range] at hnot
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [hpad _ (by omega), hpad _ (by omega), ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (bivTrunc_seriesShiftY_congr a c d M i) _
    have hid : (bivTrunc c₁ M d).eval (seqTrunc y₁ M) =
        ((bivTrunc c₁ M d).eval (seqTrunc y₁ M) -
          ((bivTrunc c M d).comp (Polynomial.X + Polynomial.C (seqTrunc a M))).eval (seqTrunc y₁ M)) +
        (bivTrunc c M d).eval (seqTrunc y M) := by rw [hev_sh]; ring
    rw [hid]
    exact dvd_add hdiff (hroot M)
  -- 6. Exact integrality equivalence & radius bound transfer
  have hint_iff : (∀ n, v (y₁ n) ≤ 1) ↔ (∀ n, v (y n) ≤ 1) := by
    constructor
    · intro h1 n
      have heq : y n = y₁ n + a n := by simp [y₁]
      rw [heq]
      exact le_trans (v.map_add _ _) (max_le (h1 n) (ha_val n))
    · intro h n
      exact le_trans (v.map_sub _ _) (max_le (h n) (ha_val n))
  have hrad_tr : ∀ (R B : Γ₀), R ≤ 1 → 1 ≤ B →
      (∀ n, v (y₁ n) * R ^ n ≤ B) → (∀ n, v (y n) * R ^ n ≤ B) := by
    intro R B hR hB hy₁ n
    have heq : y n = y₁ n + a n := by simp [y₁]
    rw [heq]
    have hadd : v (y₁ n + a n) ≤ max (v (y₁ n)) (v (a n)) := v.map_add _ _
    have hmul_max : max (v (y₁ n)) (v (a n)) * R ^ n ≤ B := by
      rcases le_total (v (y₁ n)) (v (a n)) with hle | hle
      · rw [max_eq_right hle]
        calc v (a n) * R ^ n
            ≤ 1 * 1 := mul_le_mul' (ha_val n) (pow_le_one' hR n)
          _ = 1 := mul_one 1
          _ ≤ B := hB
      · rw [max_eq_left hle]
        exact hy₁ n
    exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le) hmul_max
  exact ⟨hc₁_mon, hc₁_val, hdisc_eq, hΔ₁_ul, hroot₁, hint_iff, hrad_tr⟩

/-- **General-Degree Tame Mod-`𝔪_v` Pure-Power Obstruction**:
for any depressed (`∀ k, c (d - 1) k = 0`), monic, `v`-integral series `c` of degree `d ≥ 2`
at a tame place (`v d = 1`) with at least one `v`-unit non-leading coefficient
(`∃ j < d, ∃ k, v (c j k) = 1`), there is no `v`-integral shift `a : ℕ → K` such that
`seriesShiftY a c d` has all non-leading coefficients in `𝔪_v`. -/
theorem tame_depressed_not_pure_power_mod_m
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (hd : 2 ≤ d) (hvd : v (d : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c (d - 1) k = 0)
    (hnontriv : ∃ j < d, ∃ k, v (c j k) = 1)
    (a : ℕ → K) :
    ¬ (∀ j < d, ∀ k, v (seriesShiftY a c d j k) < 1) := by
  intro hall_lt
  have ha_lt : ∀ k, v (a k) < 1 := by
    intro k
    have hlt := hall_lt (d - 1) (by omega) k
    rw [seriesShiftY_coeff_pred a (by omega) hc_mon k, hc_dep k, zero_add, map_mul, hvd, one_mul] at hlt
    exact hlt
  obtain ⟨j₀, hj₀, k₀, hunit⟩ := hnontriv
  have hdiff_lt : v (seriesShiftY a c d j₀ k₀ - c j₀ k₀) < 1 := by
    simp only [seriesShiftY]
    set G := bivTrunc c (k₀ + 1) d
    set s := seqTrunc a (k₀ + 1)
    have hG_int : ∀ i t, v ((G.coeff i).coeff t) ≤ 1 := fun i t => by
      rw [bivTrunc_coeff_coeff]
      split_ifs
      · exact hc_val i t
      · simp
    have hs_lt : ∀ t, v (s.coeff t) < 1 := fun t => by
      rw [seqTrunc_coeff]
      split_ifs
      · exact ha_lt t
      · simp
    have hpow_diff_lt : ∀ i r t,
        v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i -
            (Polynomial.X : Polynomial (Polynomial K)) ^ i).coeff r).coeff t) < 1 := by
      intro i
      induction i with
      | zero => intro r t; simp
      | succ i ih =>
        intro r t
        have hid : (Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ (i + 1) -
            Polynomial.X ^ (i + 1) =
            ((Polynomial.X + Polynomial.C s) ^ i - Polynomial.X ^ i) * Polynomial.X +
            (Polynomial.X + Polynomial.C s) ^ i * Polynomial.C s := by ring
        rw [hid, Polynomial.coeff_add, Polynomial.coeff_add]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
        · cases r with
          | zero => simp
          | succ r' => rw [Polynomial.coeff_mul_X]; exact ih r' t
        · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul]
          have hpow_le : ∀ u, v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff r).coeff u) ≤ 1 := by
            clear ih hid t
            induction i generalizing r with
            | zero =>
              intro u; rw [pow_zero, Polynomial.coeff_one]
              split_ifs
              · rw [Polynomial.coeff_one]; split_ifs <;> simp
              · simp
            | succ i ih' =>
              intro u
              rw [pow_succ, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
              refine val_finset_sum_le_sy v _ _ 1 fun x _ => ?_
              refine val_poly_mul_le_one_sy v (ih' x.1) (fun w => ?_) u
              rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
              split_ifs
              · rw [Polynomial.coeff_add]
                refine le_trans (v.map_add _ _) (max_le ?_ (le_of_lt (hs_lt w)))
                rw [Polynomial.coeff_one]; split_ifs <;> simp
              · rw [add_zero, Polynomial.coeff_one]; split_ifs <;> simp
              · rw [zero_add]; exact le_of_lt (hs_lt w)
              · simp
          refine val_finset_sum_lt_sy v _ _ zero_lt_one fun x _ => ?_
          rw [map_mul]
          calc v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i).coeff r).coeff x.1) *
                v (s.coeff x.2)
              ≤ 1 * v (s.coeff x.2) := mul_le_mul_of_nonneg_right (hpow_le x.1) zero_le
            _ = v (s.coeff x.2) := one_mul _
            _ < 1 := hs_lt x.2
    have hG_eq : c j₀ k₀ = (G.coeff j₀).coeff k₀ := by
      rw [bivTrunc_coeff_coeff, ite_eq_left ⟨by omega, Nat.lt_succ_self k₀⟩]
    rw [hG_eq, ← Polynomial.coeff_sub, ← Polynomial.coeff_sub]
    have hcomp_sub : G.comp (Polynomial.X + Polynomial.C s) - G =
        ∑ i ∈ Finset.range (G.natDegree + 1),
          Polynomial.C (G.coeff i) *
            ((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i - Polynomial.X ^ i) := by
      have hG_sum : G = ∑ i ∈ Finset.range (G.natDegree + 1),
          Polynomial.C (G.coeff i) * (Polynomial.X : Polynomial (Polynomial K)) ^ i :=
        Polynomial.as_sum_range_C_mul_X_pow G
      conv_lhs => rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
      conv_lhs => arg 2; rw [hG_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcomp_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine val_finset_sum_lt_sy v _ _ zero_lt_one fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul]
    refine val_finset_sum_lt_sy v _ _ zero_lt_one fun x _ => ?_
    rw [map_mul]
    calc v ((G.coeff i).coeff x.1) *
          v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i -
              (Polynomial.X : Polynomial (Polynomial K)) ^ i).coeff j₀).coeff x.2)
        ≤ 1 * v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i -
              (Polynomial.X : Polynomial (Polynomial K)) ^ i).coeff j₀).coeff x.2) :=
          mul_le_mul_of_nonneg_right (hG_int i x.1) zero_le
      _ = v ((((Polynomial.X + Polynomial.C s : Polynomial (Polynomial K)) ^ i -
              (Polynomial.X : Polynomial (Polynomial K)) ^ i).coeff j₀).coeff x.2) := one_mul _
      _ < 1 := hpow_diff_lt i j₀ x.2
  have hlt1 : v (c j₀ k₀) < 1 := by
    have heq : c j₀ k₀ = seriesShiftY a c d j₀ k₀ - (seriesShiftY a c d j₀ k₀ - c j₀ k₀) := by ring
    rw [heq]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt (hall_lt j₀ hj₀ k₀) hdiff_lt)
  rw [hunit] at hlt1
  exact lt_irrefl 1 hlt1

end SeriesShiftY

/-! ### 2. Tame Depressed Cubic Clean-Order Integrality (No `hvan` Hypothesis) -/

section TameCubicCleanOrder

/-- Local helper: leading coefficient of `cauchyPow f m` vanishes below `m * r`. -/
private lemma cauchyPow_eq_zero_of_lt_sy {K : Type*} [Field K] {f : ℕ → K} {r m k : ℕ}
    (hf : ∀ i < r, f i = 0) (hk : k < m * r) : cauchyPow f m k = 0 := by
  induction m generalizing k with
  | zero => simp at hk
  | succ m ih =>
    rw [cauchyPow]
    unfold cauchyMul
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < m * r
    · rw [ih h1, zero_mul]
    · have h2 : k - i < r := by
        have : (m + 1) * r = m * r + r := by ring
        omega
      rw [hf (k - i) h2, mul_zero]

private lemma cauchyPow_leading_sy {K : Type*} [Field K] {f : ℕ → K} {r : ℕ}
    (hf : ∀ i < r, f i = 0) (m : ℕ) :
    cauchyPow f m (m * r) = f r ^ m := by
  induction m with
  | zero => simp [cauchyPow]
  | succ m ih =>
    have hmul : (m + 1) * r = m * r + r := by ring
    rw [hmul, cauchyPow, cauchyMul_leading (fun k hk => cauchyPow_eq_zero_of_lt_sy hf hk) hf,
      ih, pow_succ]

/-- Local helper: for any tame depressed cubic over a number field `K` (`v 6 = 1`) satisfying
the clean Newton-blowup condition at `(j₀, a₀)`, every formal root is unconditionally `v`-integral. -/
private lemma tame_depressed_cubic_integral_of_blowup_data
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν j₀ a₀ : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hj₀ : j₀ < 3)
    (hunit : v.valuation K (c j₀ a₀) = 1)
    (hvan : ∀ j < 3, ∀ k, (3 - j₀) * k < (3 - j) * a₀ → c j k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv2 : v.valuation K (2 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6
    have h2 : v.valuation K (2 : K) ≤ 1 := by simpa using val_natCast_le_one (v.valuation K) 2
    have h3 : v.valuation K (3 : K) ≤ 1 := by simpa using val_natCast_le_one (v.valuation K) 3
    apply le_antisymm h2
    by_contra hlt
    push Not at hlt
    have hmul : v.valuation K (2 : K) * v.valuation K (3 : K) < 1 := by
      calc v.valuation K (2 : K) * v.valuation K (3 : K)
          ≤ v.valuation K (2 : K) * 1 := mul_le_mul_of_nonneg_left h3 zero_le
        _ = v.valuation K (2 : K) := mul_one _
        _ < 1 := hlt
    exact ne_of_lt hmul hv6
  have hv3 : v.valuation K (3 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul, hv2, one_mul] at hv6
    exact hv6
  obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, y₁, hw_refl, hd₁_ge, hd₁_lt, _,
      hc₁_mon, hc₁_val, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hy₁_root, hpull⟩ :=
    series_tame_depressed_newton_blowup_split v (d := 3) (by omega) hv3 hc_mon hc_val hc_dep
      hj₀ hunit hvan hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  apply hpull
  have hw2 : w.valuation L (2 : L) = 1 := by
    have h2_le : w.valuation L (2 : L) ≤ 1 := by simpa using val_natCast_le_one (w.valuation L) 2
    have h2_inv : w.valuation L (algebraMap K L (2 : K)⁻¹) ≤ 1 :=
      (hw_refl (2 : K)⁻¹).mpr (by rw [map_inv₀, hv2, inv_one])
    rw [map_inv₀, map_ofNat, map_inv₀] at h2_inv
    have h2_ne : w.valuation L (2 : L) ≠ 0 := by rw [Valuation.ne_zero_iff]; norm_num
    have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤ w.valuation L (2 : L) := by
      have h := mul_le_mul_of_nonneg_right h2_inv (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ w.valuation L (2 : L))
      rwa [inv_mul_cancel₀ h2_ne, one_mul] at h
    exact le_antisymm h2_le h1_le
  have hw_fac : w.valuation L (d₁.factorial : L) = 1 := by
    have hd_cases : d₁ = 1 ∨ d₁ = 2 := by omega
    rcases hd_cases with rfl | rfl
    · simp
    · simpa [Nat.factorial] using hw2
  intro n
  have hbd := series_unitDisc_of_degree_le_two (w.valuation L) hd₁_ge (by omega)
    hc₁_mon hc₁_val hΔ₁_ne hΔ₁_lt hΔ₁_unit hy₁_root n
  simpa [hw_fac] using hbd

/-- **Tame Depressed Cubic Integrality (`3 * r < 2 * s`, `v (Δ_ν) = 1`)** — no `hvan` assumption:
for any tame (`v 6 = 1`) depressed monic `v`-integral unit-discriminant cubic with exact `p`-order
`r` (`c 1 r ≠ 0`, `∀ k < r, c 1 k = 0`), `∀ k, 2 * k ≤ 3 * r → c 0 k = 0`, and `v (Δ_ν) = 1`, we
automatically get `ν = 3 * r`, `v (c 1 r) = 1`, and exact `v`-integrality `∀ n, v (y n) ≤ 1`. -/
theorem tame_depressed_cubic_integrality_of_p_dom
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν r : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp_ne : c 1 r ≠ 0)
    (hp_lt : ∀ k < r, c 1 k = 0)
    (hq_dom : ∀ k, 2 * k ≤ 3 * r → c 0 k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hΔ_u : v.valuation K (seriesDiscCoeff c 3 ν) = 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ν = 3 * r ∧ v.valuation K (c 1 r) = 1 ∧ ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv2 : v.valuation K (2 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6
    apply le_antisymm (by simpa using val_natCast_le_one (v.valuation K) 2)
    by_contra hlt; push Not at hlt
    have h3 : v.valuation K (3 : K) ≤ 1 := by simpa using val_natCast_le_one (v.valuation K) 3
    have hm : v.valuation K (2 : K) * v.valuation K (3 : K) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left h3 zero_le) hlt
    exact ne_of_lt hm hv6
  have hv4 : v.valuation K (4 : K) = 1 := by
    have h4 : (4 : K) = 2 * 2 := by norm_num
    rw [h4, map_mul, hv2, one_mul]
  have hΔ_lt_3r : ∀ k < 3 * r, seriesDiscCoeff c 3 k = 0 := by
    intro k hk
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep k]
    have hp0 : cauchyPow (c 1) 3 k = 0 := cauchyPow_eq_zero_of_lt_sy hp_lt hk
    have hq0 : cauchyPow (c 0) 2 k = 0 := by
      have hq_van : ∀ i < (3 * r) / 2 + 1, c 0 i = 0 := fun i hi => hq_dom i (by omega)
      exact cauchyPow_eq_zero_of_lt_sy hq_van (by omega)
    rw [hp0, hq0]; ring
  have hΔ_at_3r : seriesDiscCoeff c 3 (3 * r) = 4 * (c 1 r) ^ 3 := by
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep (3 * r), cauchyPow_leading_sy hp_lt 3]
    have hq0 : cauchyPow (c 0) 2 (3 * r) = 0 := by
      have hq_van : ∀ i < (3 * r) / 2 + 1, c 0 i = 0 := fun i hi => hq_dom i (by omega)
      exact cauchyPow_eq_zero_of_lt_sy hq_van (by omega)
    rw [hq0]; ring
  have hΔ3r_ne : seriesDiscCoeff c 3 (3 * r) ≠ 0 := by
    rw [hΔ_at_3r]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hp_ne)
  have hν_eq : ν = 3 * r := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hΔ_ul.1 (hΔ_lt_3r ν hlt)
    · exact hΔ3r_ne (hΔ_ul.2.1 (3 * r) hgt)
  have hunit_p : v.valuation K (c 1 r) = 1 := by
    have h1 : v.valuation K (4 * (c 1 r) ^ 3) = 1 := by
      rw [← hΔ_at_3r, ← hν_eq, hΔ_u]
    rw [map_mul, hv4, one_mul, map_pow] at h1
    apply le_antisymm (hc_val 1 r)
    by_contra hlt; push Not at hlt
    have hpow_lt : v.valuation K (c 1 r) ^ 3 < 1 := by
      calc v.valuation K (c 1 r) ^ 3
          = v.valuation K (c 1 r) * v.valuation K (c 1 r) ^ 2 := by rw [pow_succ']
        _ ≤ v.valuation K (c 1 r) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one' (hc_val 1 r) 2) zero_le
        _ = v.valuation K (c 1 r) := mul_one _
        _ < 1 := hlt
    exact ne_of_lt hpow_lt h1
  have hvan : ∀ j < 3, ∀ k, (3 - 1) * k < (3 - j) * r → c j k = 0 := by
    intro j hj k hk
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact hq_dom k (by omega)
    · exact hp_lt k (by omega)
    · exact hc_dep k
  exact ⟨hν_eq, hunit_p,
    tame_depressed_cubic_integral_of_blowup_data v hv6 hc_mon hc_val hc_dep
      (by omega) hunit_p hvan hΔ_ul hroot⟩

/-- **Tame Depressed Cubic Integrality (`2 * s < 3 * r`, `v (Δ_ν) = 1`)** — no `hvan` assumption:
for any tame (`v 6 = 1`) depressed monic `v`-integral unit-discriminant cubic with exact `q`-order
`s` (`c 0 s ≠ 0`, `∀ k < s, c 0 k = 0`), `∀ k, 3 * k ≤ 2 * s → c 1 k = 0`, and `v (Δ_ν) = 1`, we
automatically get `ν = 2 * s`, `v (c 0 s) = 1`, and exact `v`-integrality `∀ n, v (y n) ≤ 1`. -/
theorem tame_depressed_cubic_integrality_of_q_dom
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν s : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hq_ne : c 0 s ≠ 0)
    (hq_lt : ∀ k < s, c 0 k = 0)
    (hp_dom : ∀ k, 3 * k ≤ 2 * s → c 1 k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hΔ_u : v.valuation K (seriesDiscCoeff c 3 ν) = 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ν = 2 * s ∧ v.valuation K (c 0 s) = 1 ∧ ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv3 : v.valuation K (3 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6
    apply le_antisymm (by simpa using val_natCast_le_one (v.valuation K) 3)
    by_contra hlt; push Not at hlt
    have h2 : v.valuation K (2 : K) ≤ 1 := by simpa using val_natCast_le_one (v.valuation K) 2
    have hm : v.valuation K (2 : K) * v.valuation K (3 : K) < 1 :=
      lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right h2 zero_le) hlt
    exact ne_of_lt hm hv6
  have hv27 : v.valuation K (27 : K) = 1 := by
    have h27 : (27 : K) = 3 ^ 3 := by norm_num
    rw [h27, map_pow, hv3, one_pow]
  have hΔ_lt_2s : ∀ k < 2 * s, seriesDiscCoeff c 3 k = 0 := by
    intro k hk
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep k]
    have hq0 : cauchyPow (c 0) 2 k = 0 := cauchyPow_eq_zero_of_lt_sy hq_lt hk
    have hp0 : cauchyPow (c 1) 3 k = 0 := by
      have hp_van : ∀ i < (2 * s) / 3 + 1, c 1 i = 0 := fun i hi => hp_dom i (by omega)
      exact cauchyPow_eq_zero_of_lt_sy hp_van (by omega)
    rw [hp0, hq0]; ring
  have hΔ_at_2s : seriesDiscCoeff c 3 (2 * s) = 27 * (c 0 s) ^ 2 := by
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep (2 * s), cauchyPow_leading_sy hq_lt 2]
    have hp0 : cauchyPow (c 1) 3 (2 * s) = 0 := by
      have hp_van : ∀ i < (2 * s) / 3 + 1, c 1 i = 0 := fun i hi => hp_dom i (by omega)
      exact cauchyPow_eq_zero_of_lt_sy hp_van (by omega)
    rw [hp0]; ring
  have hΔ2s_ne : seriesDiscCoeff c 3 (2 * s) ≠ 0 := by
    rw [hΔ_at_2s]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hq_ne)
  have hν_eq : ν = 2 * s := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hΔ_ul.1 (hΔ_lt_2s ν hlt)
    · exact hΔ2s_ne (hΔ_ul.2.1 (2 * s) hgt)
  have hunit_q : v.valuation K (c 0 s) = 1 := by
    have h1 : v.valuation K (27 * (c 0 s) ^ 2) = 1 := by
      rw [← hΔ_at_2s, ← hν_eq, hΔ_u]
    rw [map_mul, hv27, one_mul, map_pow] at h1
    apply le_antisymm (hc_val 0 s)
    by_contra hlt; push Not at hlt
    have hpow_lt : v.valuation K (c 0 s) ^ 2 < 1 := by
      calc v.valuation K (c 0 s) ^ 2
          = v.valuation K (c 0 s) * v.valuation K (c 0 s) := by rw [sq]
        _ ≤ v.valuation K (c 0 s) * 1 := mul_le_mul_of_nonneg_left (hc_val 0 s) zero_le
        _ = v.valuation K (c 0 s) := mul_one _
        _ < 1 := hlt
    exact ne_of_lt hpow_lt h1
  have hvan : ∀ j < 3, ∀ k, (3 - 0) * k < (3 - j) * s → c j k = 0 := by
    intro j hj k hk
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact hq_lt k (by omega)
    · exact hp_dom k (by omega)
    · exact hc_dep k
  exact ⟨hν_eq, hunit_q,
    tame_depressed_cubic_integral_of_blowup_data v hv6 hc_mon hc_val hc_dep
      (by omega) hunit_q hvan hΔ_ul hroot⟩

/-- **Tame Depressed Cubic Integrality (`3 * r = 2 * s`, unit leading term, arbitrary `v (Δ_ν) ≤ 1`)**:
for any tame (`v 6 = 1`) depressed monic `v`-integral unit-discriminant cubic with
`∀ k < 2 * m, c 1 k = 0`, `∀ k < 3 * m, c 0 k = 0`, and `v (c 1 (2 * m)) = 1 ∨ v (c 0 (3 * m)) = 1`
(covering both `v (Δ_ν) = 1` and `v (Δ_ν) < 1`), every formal root is unconditionally `v`-integral. -/
theorem tame_depressed_cubic_integrality_of_balanced_unit
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν m : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp_lt : ∀ k < 2 * m, c 1 k = 0)
    (hq_lt : ∀ k < 3 * m, c 0 k = 0)
    (hunit : v.valuation K (c 1 (2 * m)) = 1 ∨ v.valuation K (c 0 (3 * m)) = 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  rcases hunit with hp_u | hq_u
  · refine tame_depressed_cubic_integral_of_blowup_data v hv6 hc_mon hc_val hc_dep
      (j₀ := 1) (a₀ := 2 * m) (by omega) hp_u ?_ hΔ_ul hroot
    intro j hj k hk
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact hq_lt k (by omega)
    · exact hp_lt k (by omega)
    · exact hc_dep k
  · refine tame_depressed_cubic_integral_of_blowup_data v hv6 hc_mon hc_val hc_dep
      (j₀ := 0) (a₀ := 3 * m) (by omega) hq_u ?_ hΔ_ul hroot
    intro j hj k hk
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact hq_lt k (by omega)
    · exact hp_lt k (by omega)
    · exact hc_dep k

end TameCubicCleanOrder

end Smale5
