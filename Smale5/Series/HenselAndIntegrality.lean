/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Transformations
import Smale5.Local.HenselTailBound

/-! # Integrality and Hensel tails

The coefficient bounds for a formal root reduce to estimates for the finite initial
segment and its Hensel tail.
-/

namespace Smale5

section TruncationInvariance

variable {R : Type*} [CommRing R]

/-- Truncation invariance of `(bivTrunc c M d).eval p` modulo `X^k`: coefficients `< min M₁ M₂`
agree for any `p : Polynomial R`. -/
lemma bivTrunc_eval_coeff_eq (c : ℕ → ℕ → R) (d : ℕ) (p : Polynomial R)
    {M₁ M₂ k : ℕ} (hk1 : k < M₁) (hk2 : k < M₂) :
    ((bivTrunc c M₁ d).eval p).coeff k = ((bivTrunc c M₂ d).eval p).coeff k := by
  have hdiff : (Polynomial.X : Polynomial R) ^ (k + 1) ∣
      (bivTrunc c M₁ d).eval p - (bivTrunc c M₂ d).eval p := by
    rw [← Polynomial.eval_sub,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (bivTrunc_natDegree_le c M₁ d) (bivTrunc_natDegree_le c M₂ d))))]
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.coeff_sub, Polynomial.X_pow_dvd_iff]
    intro t ht
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left ⟨hj, by omega⟩, sub_self]
    · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1), sub_self]
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdiff) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- Truncation invariance of `(bivTrunc c M d).derivative.eval p` modulo `X^k`. -/
lemma bivTrunc_deriv_eval_coeff_eq (c : ℕ → ℕ → R) (d : ℕ) (p : Polynomial R)
    {M₁ M₂ k : ℕ} (hk1 : k < M₁) (hk2 : k < M₂) :
    ((bivTrunc c M₁ d).derivative.eval p).coeff k =
      ((bivTrunc c M₂ d).derivative.eval p).coeff k := by
  have hdiff : (Polynomial.X : Polynomial R) ^ (k + 1) ∣
      (bivTrunc c M₁ d).derivative.eval p - (bivTrunc c M₂ d).derivative.eval p := by
    rw [← Polynomial.eval_sub,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (le_trans (Polynomial.natDegree_derivative_le _) (Nat.sub_le _ _ |>.trans (bivTrunc_natDegree_le c M₁ d)))
          (le_trans (Polynomial.natDegree_derivative_le _) (Nat.sub_le _ _ |>.trans (bivTrunc_natDegree_le c M₂ d))))))]
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
      ← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.X_pow_dvd_iff]
    intro t ht
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    by_cases hj : j + 1 ≤ d
    · rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left ⟨hj, by omega⟩, sub_self]
    · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1), sub_self]
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdiff) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

end TruncationInvariance

section BoundedImpliesIntegral

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma mul_lt_mul_of_pos_left_g0 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c : Γ₀} (ha : 0 < a) (hbc : b < c) : a * b < a * c :=
  lt_of_le_of_ne (mul_le_mul_of_nonneg_left (le_of_lt hbc) zero_le)
    (fun heq => ne_of_lt hbc (mul_left_cancel₀ (ne_of_gt ha) heq))

private lemma mul_lt_mul_of_pos_right_g0 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c : Γ₀} (hc : 0 < c) (hab : a < b) : a * c < b * c :=
  lt_of_le_of_ne (mul_le_mul_of_nonneg_right (le_of_lt hab) zero_le)
    (fun heq => ne_of_lt hab (mul_right_cancel₀ (ne_of_gt hc) heq))

private lemma val_finset_sum_lt {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) {B : Γ₀}
    (hB : 0 < B) (hf : ∀ i ∈ s, v (f i) < B) :
    v (∑ i ∈ s, f i) < B := by
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))


/-- The constant term `y 0` of any formal power series root of a monic `v`-integral series `c`
of degree `d ≥ 1` satisfies `v (y 0) ≤ 1`. -/
theorem val_series_root_const_le_one (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    v (y 0) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h0 := (Polynomial.X_pow_dvd_iff.mp (hroot 1)) 0 (Nat.zero_lt_one)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c 1 d)),
    Finset.sum_range_succ, bivTrunc_coeff_top hc_mon (by omega), one_mul,
    Polynomial.coeff_add, Polynomial.finsetSum_coeff] at h0
  have htop : ((seqTrunc y 1) ^ d).coeff 0 = y 0 ^ d := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left Nat.zero_lt_one]
  rw [htop] at h0
  have hsum_eq : y 0 ^ d = - ∑ j ∈ Finset.range d, ((bivTrunc c 1 d).coeff j * (seqTrunc y 1) ^ j).coeff 0 :=
    eq_neg_of_add_eq_zero_right h0
  have hval_lt : v (y 0 ^ d) < v (y 0) ^ d := by
    rw [hsum_eq, Valuation.map_neg]
    have hsum_le : v (∑ j ∈ Finset.range d, ((bivTrunc c 1 d).coeff j * (seqTrunc y 1) ^ j).coeff 0) ≤
        v (y 0) ^ (d - 1) := by
      refine val_finset_sum_le v _ _ fun j hj => ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        bivTrunc_coeff_coeff, ite_eq_left ⟨le_of_lt hj_lt, Nat.zero_lt_one⟩,
        seqTrunc_coeff, ite_eq_left Nat.zero_lt_one, map_mul, map_pow]
      calc v (c j 0) * v (y 0) ^ j
          ≤ 1 * v (y 0) ^ (d - 1) :=
            mul_le_mul' (hc_val j 0) (pow_le_pow_right₀ (le_of_lt hgt) (by omega))
        _ = v (y 0) ^ (d - 1) := one_mul _
    refine lt_of_le_of_lt hsum_le ?_
    have hpow_split : v (y 0) ^ d = v (y 0) ^ (d - 1) * v (y 0) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hpow_split]
    have hpos : 0 < v (y 0) ^ (d - 1) := pow_pos (lt_trans zero_lt_one hgt) (d - 1)
    calc v (y 0) ^ (d - 1) = v (y 0) ^ (d - 1) * 1 := (mul_one _).symm
      _ < v (y 0) ^ (d - 1) * v (y 0) := mul_lt_mul_of_pos_left_g0 hpos hgt
  rw [map_pow] at hval_lt
  exact lt_irrefl _ hval_lt

/-- Helper: if `∀ k, v (p.coeff k) ≤ M`, `∀ k < m, v (p.coeff k) < M`, and `M > 0`, then for any
`r ≥ 1`, `((p ^ r).coeff (r * m)) - (p.coeff m) ^ r` has valuation `< M ^ r`. -/
private lemma val_pow_coeff_sub_diag_lt (v : Valuation K Γ₀)
    {p : Polynomial K} {M : Γ₀} {m : ℕ}
    (hM_pos : 0 < M)
    (hle : ∀ k, v (p.coeff k) ≤ M)
    (hlt : ∀ k < m, v (p.coeff k) < M) :
    ∀ r : ℕ, 1 ≤ r →
      (∀ t < r * m, v ((p ^ r).coeff t) < M ^ r) ∧
      v ((p ^ r).coeff (r * m) - (p.coeff m) ^ r) < M ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r'
    · simp only [Nat.zero_add, one_mul, pow_one, sub_self, map_zero]
      exact ⟨fun t ht => hlt t ht, hM_pos⟩
    · have hr_pos : 1 ≤ r' + 1 := by omega
      obtain ⟨ih_lt, ih_diag⟩ := ih hr_pos
      have hle_pow : ∀ t, v ((p ^ (r' + 1)).coeff t) ≤ M ^ (r' + 1) :=
        val_poly_pow_le v hle (r' + 1)
      have hpow_succ : p ^ (r' + 1 + 1) = p ^ (r' + 1) * p := pow_succ p (r' + 1)
      constructor
      · intro t ht
        rw [hpow_succ, Polynomial.coeff_mul]
        have hlt_term : ∀ x ∈ Finset.antidiagonal t,
            v ((p ^ (r' + 1)).coeff x.1 * p.coeff x.2) < M ^ (r' + 1 + 1) := by
          intro x hx
          have hxsum : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
          rw [map_mul, pow_succ M]
          by_cases hx2 : x.2 < m
          · have h1 : v ((p ^ (r' + 1)).coeff x.1) ≤ M ^ (r' + 1) := hle_pow x.1
            have h2 : v (p.coeff x.2) < M := hlt x.2 hx2
            calc v ((p ^ (r' + 1)).coeff x.1) * v (p.coeff x.2)
                ≤ M ^ (r' + 1) * v (p.coeff x.2) := mul_le_mul_of_nonneg_right h1 zero_le
              _ < M ^ (r' + 1) * M := mul_lt_mul_of_pos_left_g0 (pow_pos hM_pos _) h2
          · have hx1 : x.1 < (r' + 1) * m := by
              have : (r' + 1 + 1) * m = (r' + 1) * m + m := by ring
              omega
            have h1 : v ((p ^ (r' + 1)).coeff x.1) < M ^ (r' + 1) := ih_lt x.1 hx1
            have h2 : v (p.coeff x.2) ≤ M := hle x.2
            calc v ((p ^ (r' + 1)).coeff x.1) * v (p.coeff x.2)
                ≤ v ((p ^ (r' + 1)).coeff x.1) * M := mul_le_mul_of_nonneg_left h2 zero_le
              _ < M ^ (r' + 1) * M := mul_lt_mul_of_pos_right_g0 hM_pos h1
        exact val_finset_sum_lt v _ _ (pow_pos hM_pos _) hlt_term
      · rw [hpow_succ, Polynomial.coeff_mul]
        have hmem : ((r' + 1) * m, m) ∈ Finset.antidiagonal ((r' + 1 + 1) * m) :=
          Finset.mem_antidiagonal.mpr (by ring)
        rw [← Finset.add_sum_erase _ _ hmem]
        have hsplit : (p ^ (r' + 1)).coeff ((r' + 1) * m) * p.coeff m +
              (∑ x ∈ (Finset.antidiagonal ((r' + 1 + 1) * m)).erase ((r' + 1) * m, m),
                (p ^ (r' + 1)).coeff x.1 * p.coeff x.2) - p.coeff m ^ (r' + 1 + 1) =
            ((p ^ (r' + 1)).coeff ((r' + 1) * m) - p.coeff m ^ (r' + 1)) * p.coeff m +
              (∑ x ∈ (Finset.antidiagonal ((r' + 1 + 1) * m)).erase ((r' + 1) * m, m),
                (p ^ (r' + 1)).coeff x.1 * p.coeff x.2) := by
          rw [pow_succ]; ring
        rw [hsplit]
        refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
        · rw [map_mul, pow_succ M]
          calc v ((p ^ (r' + 1)).coeff ((r' + 1) * m) - p.coeff m ^ (r' + 1)) * v (p.coeff m)
              ≤ v ((p ^ (r' + 1)).coeff ((r' + 1) * m) - p.coeff m ^ (r' + 1)) * M :=
                mul_le_mul_of_nonneg_left (hle m) zero_le
            _ < M ^ (r' + 1) * M := mul_lt_mul_of_pos_right_g0 hM_pos ih_diag
        · have hlt_term : ∀ x ∈ (Finset.antidiagonal ((r' + 1 + 1) * m)).erase ((r' + 1) * m, m),
              v ((p ^ (r' + 1)).coeff x.1 * p.coeff x.2) < M ^ (r' + 1 + 1) := by
            intro x hx
            have hne : x ≠ ((r' + 1) * m, m) := (Finset.mem_erase.mp hx).1
            have hxsum : x.1 + x.2 = (r' + 1 + 1) * m :=
              Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
            rw [map_mul, pow_succ M]
            by_cases hx2 : x.2 < m
            · calc v ((p ^ (r' + 1)).coeff x.1) * v (p.coeff x.2)
                  ≤ M ^ (r' + 1) * v (p.coeff x.2) := mul_le_mul_of_nonneg_right (hle_pow x.1) zero_le
                _ < M ^ (r' + 1) * M := mul_lt_mul_of_pos_left_g0 (pow_pos hM_pos _) (hlt x.2 hx2)
            · have hx1 : x.1 < (r' + 1) * m := by
                have hadd : (r' + 1 + 1) * m = (r' + 1) * m + m := by ring
                by_contra hge
                have hx1_eq : x.1 = (r' + 1) * m := by omega
                have hx2_eq : x.2 = m := by omega
                exact hne (Prod.ext hx1_eq hx2_eq)
              calc v ((p ^ (r' + 1)).coeff x.1) * v (p.coeff x.2)
                  ≤ v ((p ^ (r' + 1)).coeff x.1) * M := mul_le_mul_of_nonneg_left (hle x.2) zero_le
                _ < M ^ (r' + 1) * M := mul_lt_mul_of_pos_right_g0 hM_pos (ih_lt x.1 hx1)
          exact val_finset_sum_lt v _ _ (pow_pos hM_pos _) hlt_term

/-- **Ultrametric Maximum Principle for Algebraic Power Series**:
If `y : ℕ → K` is a formal power series root of a monic `v`-integral series `c` of degree `d ≥ 1`
and `v (y n)` attains its global maximum at some index `n₀`, then `∀ n, v (y n) ≤ 1`. -/
theorem val_series_root_le_one_of_max_attained (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hmax : ∃ n₀, ∀ n, v (y n) ≤ v (y n₀)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  classical
  obtain ⟨n₀, hn₀⟩ := hmax
  by_contra hnot
  push Not at hnot
  obtain ⟨n₁, hn₁⟩ := hnot
  set M := v (y n₀)
  have hM_gt : 1 < M := lt_of_lt_of_le hn₁ (hn₀ n₁)
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
  have hex_m : ∃ m, v (y m) = M := ⟨n₀, rfl⟩
  let m := Nat.find hex_m
  have hm_eq : v (y m) = M := Nat.find_spec hex_m
  have hm_lt : ∀ k < m, v (y k) < M := fun k hk =>
    lt_of_le_of_ne (hn₀ k) (Nat.find_min hex_m hk)
  set N := d * m + 1
  set p := seqTrunc y N
  have hp_le : ∀ k, v (p.coeff k) ≤ M := by
    intro k; rw [seqTrunc_coeff]; split_ifs
    · exact hn₀ k
    · rw [map_zero]; exact zero_le
  have hp_lt : ∀ k < m, v (p.coeff k) < M := by
    intro k hk; rw [seqTrunc_coeff]; split_ifs
    · exact hm_lt k hk
    · rw [map_zero]; exact hM_pos
  have hp_m : p.coeff m = y m := by
    have hm_lt_N : m < N := by
      have : m ≤ d * m := Nat.le_mul_of_pos_left m hd
      omega
    rw [seqTrunc_coeff, ite_eq_left hm_lt_N]
  have hdiag_lt : v ((p ^ d).coeff (d * m) - (y m) ^ d) < M ^ d := by
    rw [← hp_m]
    exact (val_pow_coeff_sub_diag_lt v hM_pos hp_le hp_lt d hd).2
  have hzero : ((bivTrunc c N d).eval p).coeff (d * m) = 0 :=
    (Polynomial.X_pow_dvd_iff.mp (hroot N)) (d * m) (Nat.lt_succ_self (d * m))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c N d)),
    Finset.sum_range_succ, bivTrunc_coeff_top hc_mon (by omega), one_mul,
    Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hzero
  have hpd_eq : (p ^ d).coeff (d * m) =
      - ∑ j ∈ Finset.range d, ((bivTrunc c N d).coeff j * p ^ j).coeff (d * m) :=
    eq_neg_of_add_eq_zero_right hzero
  have hyd_eq : (y m) ^ d =
      -((p ^ d).coeff (d * m) - (y m) ^ d) -
        ∑ j ∈ Finset.range d, ((bivTrunc c N d).coeff j * p ^ j).coeff (d * m) := by
    rw [hpd_eq]; ring
  have hlow_lt : v (∑ j ∈ Finset.range d, ((bivTrunc c N d).coeff j * p ^ j).coeff (d * m)) < M ^ d := by
    have hsum_le : v (∑ j ∈ Finset.range d, ((bivTrunc c N d).coeff j * p ^ j).coeff (d * m)) ≤ M ^ (d - 1) := by
      refine val_finset_sum_le v _ _ fun j hj => ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hcj : ∀ t, v (((bivTrunc c N d).coeff j).coeff t) ≤ 1 := by
        intro t; rw [bivTrunc_coeff_coeff]; split_ifs
        · exact hc_val j t
        · simp
      have hmul := val_poly_mul_le v hcj (val_poly_pow_le v hp_le j) (d * m)
      rw [one_mul] at hmul
      exact le_trans hmul (pow_le_pow_right₀ (le_of_lt hM_gt) (by omega))
    refine lt_of_le_of_lt hsum_le ?_
    have hsplit : M ^ d = M ^ (d - 1) * M := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [hsplit]
    calc M ^ (d - 1) = M ^ (d - 1) * 1 := (mul_one _).symm
      _ < M ^ (d - 1) * M := mul_lt_mul_of_pos_left_g0 (pow_pos hM_pos _) hM_gt
  have hval_lt : v ((y m) ^ d) < M ^ d := by
    rw [hyd_eq]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ hlow_lt)
    rw [Valuation.map_neg]
    exact hdiag_lt
  rw [map_pow, hm_eq] at hval_lt
  exact lt_irrefl _ hval_lt

/-- Any formal power series root of a monic `v`-integral series whose coefficients are eventually
`≤ 1` (`∃ N, ∀ n ≥ N, v (y n) ≤ 1`) is **globally `v`-integral** (`∀ n, v (y n) ≤ 1`). -/
theorem val_series_root_le_one_of_eventually_le_one (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hev : ∃ N, ∀ n ≥ N, v (y n) ≤ 1) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  obtain ⟨N, hN⟩ := hev
  by_cases hall : ∀ n < N, v (y n) ≤ 1
  · intro n
    by_cases hn : n < N
    · exact hall n hn
    · exact hN n (by omega)
  · push Not at hall
    obtain ⟨n₁, hn₁_lt, hn₁_gt⟩ := hall
    have hne : (Finset.range N).Nonempty := ⟨n₁, Finset.mem_range.mpr hn₁_lt⟩
    obtain ⟨n₀, _, hn₀_max⟩ := Finset.exists_max_image (Finset.range N) (fun n => v (y n)) hne
    have hn₀_gt : 1 < v (y n₀) := lt_of_lt_of_le hn₁_gt (hn₀_max n₁ (Finset.mem_range.mpr hn₁_lt))
    refine val_series_root_le_one_of_max_attained v hd hc_mon hc_val hroot ⟨n₀, fun n => ?_⟩
    by_cases hn : n < N
    · exact hn₀_max n (Finset.mem_range.mpr hn)
    · exact le_trans (hN n (by omega)) (le_of_lt hn₀_gt)

/-- **Bounded Implies Integral for Discrete Valuations (`ℤᵐ⁰`)**:
For any `ℤᵐ⁰`-valued valuation `v : Valuation K ℤᵐ⁰` (which includes every non-archimedean place
of a number field), if a formal root `y` of a monic `v`-integral series `c` of degree `d ≥ 1`
has bounded coefficient valuations `∃ B, ∀ n, v (y n) ≤ B`, then `∀ n, v (y n) ≤ 1`. -/
theorem val_series_root_le_one_of_bounded_int (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hbdd : ∃ B : WithZero (Multiplicative ℤ), ∀ n, v (y n) ≤ B) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  classical
  obtain ⟨B, hB⟩ := hbdd
  by_cases hall : ∀ n, v (y n) ≤ 1
  · exact hall
  · exfalso
    push Not at hall
    obtain ⟨n₁, hn₁⟩ := hall
    have hB_gt : (1 : WithZero (Multiplicative ℤ)) < B := lt_of_lt_of_le hn₁ (hB n₁)
    cases hB_eq : B with
    | zero =>
      rw [hB_eq] at hB_gt
      exact not_lt_of_ge (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ 1) hB_gt
    | coe b =>
      have hex_k : ∃ k : ℕ, ∃ n : ℕ,
          v (y n) = WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd b - (k : ℤ))) := by
        cases hyn₁ : v (y n₁) with
        | zero =>
          rw [hyn₁] at hn₁
          exact False.elim (not_lt_of_ge (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ 1) hn₁)
        | coe a =>
          have ha_le : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
            have h := hB n₁
            rw [hyn₁, hB_eq, WithZero.coe_le_coe] at h
            exact h
          refine ⟨Int.toNat (Multiplicative.toAdd b - Multiplicative.toAdd a), n₁, ?_⟩
          rw [hyn₁, Int.toNat_of_nonneg (by omega)]
          congr 1
          have hsub : Multiplicative.toAdd b - (Multiplicative.toAdd b - Multiplicative.toAdd a) =
              Multiplicative.toAdd a := by omega
          rw [hsub, ofAdd_toAdd]
      let k₀ := Nat.find hex_k
      obtain ⟨n₀, hn₀_eq⟩ := Nat.find_spec hex_k
      have hn₀_max : ∀ n, v (y n) ≤ v (y n₀) := by
        intro n
        cases hyn : v (y n) with
        | zero => exact zero_le
        | coe a =>
          have ha_le : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
            have h := hB n
            rw [hyn, hB_eq, WithZero.coe_le_coe] at h
            exact h
          let k := Int.toNat (Multiplicative.toAdd b - Multiplicative.toAdd a)
          have hk_spec : v (y n) =
              WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd b - (k : ℤ))) := by
            rw [hyn, Int.toNat_of_nonneg (by omega)]
            congr 1
            have hsub : Multiplicative.toAdd b - (Multiplicative.toAdd b - Multiplicative.toAdd a) =
                Multiplicative.toAdd a := by omega
            rw [hsub, ofAdd_toAdd]
          have hk₀_le : k₀ ≤ k := Nat.find_min' hex_k ⟨n, hk_spec⟩
          rw [← hyn, hk_spec, hn₀_eq, WithZero.coe_le_coe]
          change Multiplicative.toAdd b - (k : ℤ) ≤ Multiplicative.toAdd b - (k₀ : ℤ)
          omega
      have hall_le := val_series_root_le_one_of_max_attained v hd hc_mon hc_val hroot ⟨n₀, hn₀_max⟩
      exact not_le_of_gt hn₁ (hall_le n₁)

end BoundedImpliesIntegral

section SeriesHensel

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Exact Derivative Order `r ≤ ν` for Power Series**:
For any monic series `c` of degree `d ≥ 1` with `seriesDiscCoeff c d ν ≠ 0` and formal root `y`,
there exists a unique minimal `r ≤ ν` such that
`((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0`
and all lower coefficients `< r` vanish. -/
theorem series_deriv_ord_le_nu {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ r ≤ ν,
      (∀ k < r, ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff k = 0) ∧
      ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0 := by
  classical
  set G := bivTrunc c (ν + 1) d
  have hdeg : G.natDegree = d := bivTrunc_natDegree hc_mon (by omega)
  have hderiv_deg : G.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
  obtain ⟨U, V, _, _, hbez⟩ := sylvester_bezout_identity
    (f := G) (g := G.derivative) (m := d) (n := d - 1)
    (by omega) (le_of_eq hdeg) hderiv_deg
  set y_nu := seqTrunc y (ν + 1)
  have hev_bez : (U.eval y_nu) * (G.eval y_nu) + (V.eval y_nu) * (G.derivative.eval y_nu) =
      G.resultant G.derivative d (d - 1) := by
    have h := congrArg (fun P => P.eval y_nu) hbez
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
  have hex : ∃ r ≤ ν, (G.derivative.eval y_nu).coeff r ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdvd_deriv : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.derivative.eval y_nu := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      exact hall k (by omega)
    have hdvd_G : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.eval y_nu := hroot (ν + 1)
    have hdvd_Δ : (Polynomial.X : Polynomial K) ^ (ν + 1) ∣ G.resultant G.derivative d (d - 1) := by
      rw [← hev_bez]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_G _) (dvd_mul_of_dvd_right hdvd_deriv _)
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd_Δ) ν (Nat.lt_succ_self ν)
    rw [seriesDiscCoeff_eq_trunc c (Nat.lt_succ_self ν)] at h0
    exact hΔ_ne h0
  let r := Nat.find hex
  have hr_spec : r ≤ ν ∧ (G.derivative.eval y_nu).coeff r ≠ 0 := Nat.find_spec hex
  have hr_min : ∀ k < r, (G.derivative.eval y_nu).coeff k = 0 := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot (by omega)
  refine ⟨r, hr_spec.1, ?_, ?_⟩
  · intro k hk
    rw [bivTrunc_deriv_eval_coeff_eq c d (seqTrunc y (r + 1)) (by omega : k < r + 1) (by omega : k < ν + 1),
      eval_seqTrunc_coeff_eq G.derivative y (by omega : k < r + 1) (by omega : k < ν + 1)]
    exact hr_min k hk
  · rw [bivTrunc_deriv_eval_coeff_eq c d (seqTrunc y (r + 1)) (Nat.lt_succ_self r) (by omega : r < ν + 1),
      eval_seqTrunc_coeff_eq G.derivative y (Nat.lt_succ_self r) (by omega : r < ν + 1)]
    exact hr_spec.2

/-- **Sylvester Bézout Lower Bound on `v c_r` for Power Series**:
If `r ≤ ν` is the exact `T`-order of `∂_Y G(T, y(T))` with nonzero leading coefficient `c_r`,
`∀ k < ν, seriesDiscCoeff c d k = 0`, and `∀ k ≤ ν - r, v (y k) ≤ M` (`1 ≤ M`), then
`v (seriesDiscCoeff c d ν) ≤ M ^ (d - 1) * v c_r`. -/
theorem series_deriv_leading_val_ge (v : Valuation K Γ₀)
    {d ν r : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K} {M : Γ₀}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hr_le : r ≤ ν)
    (hderiv_zero : ∀ k < r, ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff k = 0)
    (hcr_ne : ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r ≠ 0)
    (hM : 1 ≤ M)
    (hy_pre : ∀ k ≤ ν - r, v (y k) ≤ M) :
    v (seriesDiscCoeff c d ν) ≤
      M ^ (d - 1) * v (((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r) := by
  set G := bivTrunc c (ν + 1) d
  have hdeg : G.natDegree = d := bivTrunc_natDegree hc_mon (by omega)
  have hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1 := by
    intro j k; rw [bivTrunc_coeff_coeff]; split_ifs
    · exact hc_val j k
    · simp
  let G₀ := ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : v.integer))
  have hmap_G₀ : mapBivPoly v.integer.subtype G₀ = G := by
    ext j k
    rw [mapBivPoly_coeff]
    simp only [G₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ G.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ≤ (G.coeff j).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro s _ hs; simp [hs]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (G.coeff j).natDegree < k)]
          · intro s hs
            have hs_lt : s < (G.coeff j).natDegree + 1 := Finset.mem_range.mp hs
            simp [show s ≠ k by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
      · intro i hi
        have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree ≤ d := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [hmap_G₀, hdeg] at h1; omega
  have hG₀_deriv_deg : G₀.derivative.natDegree ≤ d - 1 := by
    have h1 : (mapBivPoly v.integer.subtype G₀.derivative).natDegree = G₀.derivative.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀.derivative
    have hderiv_deg : G.derivative.natDegree ≤ d - 1 := by
      rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
    rw [← mapBivPoly_derivative, hmap_G₀] at h1; omega
  obtain ⟨U₀, V₀, _, hV₀_deg, hbez₀⟩ := sylvester_bezout_identity
    (f := G₀) (g := G₀.derivative) (m := d) (n := d - 1)
    (by omega) hG₀_deg hG₀_deriv_deg
  let U := mapBivPoly v.integer.subtype U₀
  let V := mapBivPoly v.integer.subtype V₀
  have hV_val : ∀ j k, v ((V.coeff j).coeff k) ≤ 1 := fun j k => by
    rw [mapBivPoly_coeff]; exact ((V₀.coeff j).coeff k).2
  have hV_deg : V.natDegree ≤ d - 1 := by
    have h1 : V.natDegree = V₀.natDegree := Polynomial.natDegree_map_eq_of_injective hmap_inj V₀
    omega
  have hbez : U * G + V * G.derivative = Polynomial.C (G.resultant G.derivative d (d - 1)) := by
    have h := congrArg (mapBivPoly v.integer.subtype) hbez₀
    rw [map_add, map_mul, map_mul, ← mapBivPoly_derivative, hmap_G₀] at h
    rw [h]
    change Polynomial.map (Polynomial.mapRingHom v.integer.subtype)
        (Polynomial.C (G₀.resultant G₀.derivative d (d - 1))) =
      Polynomial.C (G.resultant G.derivative d (d - 1))
    rw [Polynomial.map_C]
    congr 1
    change (G₀.resultant G₀.derivative d (d - 1)).map v.integer.subtype =
      G.resultant G.derivative d (d - 1)
    rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmap_G₀]
  set y_nu := seqTrunc y (ν + 1)
  have hev_bez : (U.eval y_nu) * (G.eval y_nu) + (V.eval y_nu) * (G.derivative.eval y_nu) =
      G.resultant G.derivative d (d - 1) := by
    have h := congrArg (fun P => P.eval y_nu) hbez
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
  have hUG_zero : ∀ k ≤ ν, ((U.eval y_nu) * (G.eval y_nu)).coeff k = 0 := fun k hk =>
    (Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hroot (ν + 1)) _)) k (by omega)
  have hderiv_nu_zero : ∀ k < r, (G.derivative.eval y_nu).coeff k = 0 := by
    intro k hk
    rw [← eval_seqTrunc_coeff_eq G.derivative y (by omega : k < r + 1) (by omega : k < ν + 1),
      ← bivTrunc_deriv_eval_coeff_eq c d (seqTrunc y (r + 1)) (by omega : k < r + 1) (by omega : k < ν + 1)]
    exact hderiv_zero k hk
  have hcr_eq : (G.derivative.eval y_nu).coeff r =
      ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r := by
    rw [← eval_seqTrunc_coeff_eq G.derivative y (Nat.lt_succ_self r) (by omega : r < ν + 1),
      ← bivTrunc_deriv_eval_coeff_eq c d (seqTrunc y (r + 1)) (Nat.lt_succ_self r) (by omega : r < ν + 1)]
  -- Show `(V.eval y_nu).coeff t = 0` for all `t < ν - r` by strong induction on `t`.
  have hV_low : ∀ t < ν - r, (V.eval y_nu).coeff t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      have htr_lt : t + r < ν := by omega
      have hprod0 : ((V.eval y_nu) * (G.derivative.eval y_nu)).coeff (t + r) = 0 := by
        have h1 := congrArg (fun P : Polynomial K => P.coeff (t + r)) hev_bez
        rw [Polynomial.coeff_add, hUG_zero (t + r) (by omega), zero_add,
          seriesDiscCoeff_eq_trunc c (by omega : t + r < ν + 1)] at h1
        rw [h1, hΔ_lt (t + r) htr_lt]
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (t, r)] at hprod0
      · rw [hcr_eq] at hprod0
        exact (mul_eq_zero.mp hprod0).resolve_right hcr_ne
      · intro x hx hne
        have hxsum : x.1 + x.2 = t + r := Finset.mem_antidiagonal.mp hx
        by_cases hx2 : x.2 < r
        · rw [hderiv_nu_zero x.2 hx2, mul_zero]
        · have hx1 : x.1 < t := by
            by_contra hge
            have h1 : x.1 = t := by omega
            have h2 : x.2 = r := by omega
            exact hne (Prod.ext h1 h2)
          rw [ih x.1 hx1 (by omega), zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  -- At `ν`, only `(ν - r, r)` survives in `(V.eval y_nu * G.derivative.eval y_nu).coeff ν`.
  have hΔ_eq : seriesDiscCoeff c d ν =
      (V.eval y_nu).coeff (ν - r) *
        ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r := by
    rw [← seriesDiscCoeff_eq_trunc c (Nat.lt_succ_self ν), ← hev_bez,
      Polynomial.coeff_add, hUG_zero ν (le_refl _), zero_add, Polynomial.coeff_mul,
      Finset.sum_eq_single (ν - r, r)]
    · rw [hcr_eq]
    · intro x hx hne
      have hxsum : x.1 + x.2 = ν := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 < r
      · rw [hderiv_nu_zero x.2 hx2, mul_zero]
      · have hx1 : x.1 < ν - r := by
          by_contra hge
          have h1 : x.1 = ν - r := by omega
          have h2 : x.2 = r := by omega
          exact hne (Prod.ext h1 h2)
        rw [hV_low x.1 hx1, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
  -- Bound `v ((V.eval y_nu).coeff (ν - r)) ≤ M ^ (d - 1)`.
  have hV_bound : v ((V.eval y_nu).coeff (ν - r)) ≤ M ^ (d - 1) := by
    rw [eval_seqTrunc_coeff_eq V y (by omega : ν - r < ν + 1) (Nat.lt_succ_self (ν - r))]
    set y_pre := seqTrunc y (ν - r + 1)
    have hy_pre_val : ∀ k, v (y_pre.coeff k) ≤ M := by
      intro k; rw [seqTrunc_coeff]; split_ifs with hk
      · exact hy_pre k (by omega)
      · rw [map_zero]; exact zero_le
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hV_deg), Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun j hj => ?_
    have hj_le : j ≤ d - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul := val_poly_mul_le v (hV_val j) (val_poly_pow_le v hy_pre_val j) (ν - r)
    rw [one_mul] at hmul
    exact le_trans hmul (pow_le_pow_right₀ hM hj_le)
  rw [hΔ_eq, map_mul]
  exact mul_le_mul_of_nonneg_right hV_bound zero_le

/-- **General Power-Series Hensel Tail Valuation Bound**:
For any monic `v`-integral series `c` of degree `d ≥ 1`, formal root `y : ℕ → K`, any `r : ℕ`
such that `∂_Y G(T, y(T))` has `T`-order `r` with leading coefficient `c_r`, and any `M ≥ 1`
bounding `v (y k) ≤ M` for `k ≤ r`, **every** tail coefficient `y (r + 1 + k)` (`k : ℕ`)
satisfies:
`v (c_r ^ (2 * k + 1) * y (r + 1 + k)) ≤ M ^ (d * (2 * k + 1))`. -/
theorem series_hensel_tail_bound (v : Valuation K Γ₀)
    {d r : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K} {M : Γ₀}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M'))
    (hderiv_zero : ∀ k < r, ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff k = 0)
    (hM : 1 ≤ M)
    (hy_pre : ∀ k ≤ r, v (y k) ≤ M) :
    ∀ k : ℕ,
      v ((((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r) ^ (2 * k + 1) *
          y (r + 1 + k)) ≤ M ^ (d * (2 * k + 1)) := by
  set y_r : Polynomial K := seqTrunc y (r + 1)
  set c_r : K := ((bivTrunc c (r + 1) d).derivative.eval y_r).coeff r
  set B : Γ₀ := M ^ d
  have hB_ge : 1 ≤ B := one_le_pow₀ hM
  have hy_r_val : ∀ k, v (y_r.coeff k) ≤ M := by
    intro k; rw [seqTrunc_coeff]; split_ifs with hk
    · exact hy_pre k (by omega)
    · rw [map_zero]; exact zero_le
  have hG_val : ∀ N j s, v (((bivTrunc c N d).coeff j).coeff s) ≤ 1 := by
    intro N j s; rw [bivTrunc_coeff_coeff]; split_ifs
    · exact hc_val j s
    · simp
  have hcr_le_B : v c_r ≤ B := by
    have hdeg_r : (bivTrunc c (r + 1) d).natDegree = d := bivTrunc_natDegree hc_mon (by omega)
    have h := val_taylorCoeff_le v hM (hG_val (r + 1)) hy_r_val 1 r
    rwa [hdeg_r, taylorCoeff_one] at h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set N := 2 * r + 1 + k
    set G := bivTrunc c (N + 1) d
    have hdeg : G.natDegree = d := bivTrunc_natDegree hc_mon (by omega)
    have htaylor_val : ∀ j s, v ((taylorCoeff G y_r j).coeff s) ≤ B := by
      intro j s
      have h := val_taylorCoeff_le v hM (hG_val (N + 1)) hy_r_val j s
      rwa [hdeg] at h
    have hG_deriv_zero : ∀ t < r, (G.derivative.eval y_r).coeff t = 0 := by
      intro t ht
      rw [bivTrunc_deriv_eval_coeff_eq c d y_r (by omega : t < N + 1) (by omega : t < r + 1)]
      exact hderiv_zero t ht
    have hG_cr : (G.derivative.eval y_r).coeff r = c_r :=
      bivTrunc_deriv_eval_coeff_eq c d y_r (by omega : r < N + 1) (Nat.lt_succ_self r)
    set y_ext : Polynomial K := seqTrunc y (N + 1)
    set z_poly : Polynomial K :=
      ∑ t ∈ Finset.range (N + 1 - (r + 1)), Polynomial.monomial t (y (r + 1 + t))
    have hz_coeff : ∀ t, z_poly.coeff t = if t < N + 1 - (r + 1) then y (r + 1 + t) else 0 := by
      intro t
      simp only [z_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      split_ifs with ht
      · rw [Finset.sum_eq_single t]
        · simp
        · intro i _ hi; simp [hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr ht))
      · rw [Finset.sum_eq_zero]
        intro i hi
        have hi_lt : i < N + 1 - (r + 1) := Finset.mem_range.mp hi
        simp [show i ≠ t by omega]
    have hy_ext_eq : y_ext = y_r + Polynomial.X ^ (r + 1) * z_poly := by
      ext s
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', seqTrunc_coeff, seqTrunc_coeff]
      by_cases hs : s < r + 1
      · have hsN : s < N + 1 := by omega
        have hnot : ¬ r + 1 ≤ s := by omega
        simp [hs, hsN, hnot]
      · have hge : r + 1 ≤ s := by omega
        simp only [hs, ↓reduceIte, zero_add, hge, hz_coeff]
        by_cases hsN : s < N + 1
        · rw [ite_eq_left hsN, ite_eq_left (by omega : s - (r + 1) < N + 1 - (r + 1)),
            show r + 1 + (s - (r + 1)) = s by omega]
        · rw [ite_eq_right hsN, ite_eq_right (by omega : ¬ s - (r + 1) < N + 1 - (r + 1))]
    have hev_zero : (G.eval y_ext).coeff N = 0 :=
      (Polynomial.X_pow_dvd_iff.mp (hroot (N + 1))) N (Nat.lt_succ_self N)
    rw [hy_ext_eq, eval_add_eq_sum_taylorCoeff, hdeg, Polynomial.finsetSum_coeff] at hev_zero
    have hsplit_j : ∑ j ∈ Finset.range (d + 1),
        (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N =
      (taylorCoeff G y_r 0).coeff N +
      (taylorCoeff G y_r 1 * (Polynomial.X ^ (r + 1) * z_poly)).coeff N +
      ∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
        (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N := by
      have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have h1_mem : 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have h1_er : 1 ∈ (Finset.range (d + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, h1_mem⟩
      rw [← Finset.add_sum_erase _ _ h1_er]
      simp only [pow_zero, mul_one, pow_one]
      rw [← add_assoc]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter]
      omega
    rw [hsplit_j] at hev_zero
    have hj1_split :
        (taylorCoeff G y_r 1 * (Polynomial.X ^ (r + 1) * z_poly)).coeff N =
          c_r * y (r + 1 + k) +
          ∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
            (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2 := by
      rw [taylorCoeff_one, Polynomial.coeff_mul]
      have hmem : (r, r + 1 + k) ∈ Finset.antidiagonal N :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      have hterm : (G.derivative.eval y_r).coeff r * (Polynomial.X ^ (r + 1) * z_poly).coeff (r + 1 + k) =
          c_r * y (r + 1 + k) := by
        rw [hG_cr, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r + 1 ≤ r + 1 + k),
          Nat.add_sub_cancel_left, hz_coeff, ite_eq_left (by omega : k < N + 1 - (r + 1))]
      rw [hterm]
    rw [hj1_split] at hev_zero
    have hcr_y_eq : c_r * y (r + 1 + k) =
        -( (taylorCoeff G y_r 0).coeff N +
           (∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
             (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2) +
           (∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
             (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N) ) := by
      have h0 : c_r * y (r + 1 + k) +
          ( (taylorCoeff G y_r 0).coeff N +
            (∑ x ∈ (Finset.antidiagonal N).erase (r, r + 1 + k),
              (G.derivative.eval y_r).coeff x.1 * (Polynomial.X ^ (r + 1) * z_poly).coeff x.2) +
            (∑ j ∈ (Finset.range (d + 1)).filter (fun j => 2 ≤ j),
              (taylorCoeff G y_r j * (Polynomial.X ^ (r + 1) * z_poly) ^ j).coeff N) ) = 0 := by
        linear_combination hev_zero
      exact eq_neg_of_add_eq_zero_left h0
    have hgoal_eq : c_r ^ (2 * k + 1) * y (r + 1 + k) = c_r ^ (2 * k) * (c_r * y (r + 1 + k)) := by
      rw [pow_succ]; ring
    rw [hgoal_eq, hcr_y_eq, mul_neg, Valuation.map_neg, mul_add, mul_add]
    have hB_pow : M ^ (d * (2 * k + 1)) = B ^ (2 * k + 1) := by simp only [B, pow_mul]
    rw [hB_pow]
    refine le_trans (v.map_add _ _) (max_le (le_trans (v.map_add _ _) (max_le ?_ ?_)) ?_)
    · -- Piece 1: `j = 0` term.
      rw [map_mul, map_pow]
      calc v c_r ^ (2 * k) * v ((taylorCoeff G y_r 0).coeff N)
          ≤ B ^ (2 * k) * B := mul_le_mul' (pow_le_pow_left' hcr_le_B _) (htaylor_val 0 N)
        _ = B ^ (2 * k + 1) := (pow_succ B (2 * k)).symm
    · -- Piece 2: `j = 1` lower terms (`t < k`).
      rw [Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun x hx => ?_
      have hne : x ≠ (r, r + 1 + k) := (Finset.mem_erase.mp hx).1
      have hxsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      by_cases hx1 : x.1 < r
      · rw [hG_deriv_zero x.1 hx1, zero_mul, mul_zero, map_zero]; exact zero_le
      · by_cases hx2 : x.2 < r + 1
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ r + 1 ≤ x.2),
            mul_zero, mul_zero, map_zero]
          exact zero_le
        · set t := x.2 - (r + 1)
          have ht_lt : t < k := by
            by_contra hge
            have hx1_eq : x.1 = r := by omega
            have hx2_eq : x.2 = r + 1 + k := by omega
            exact hne (Prod.ext hx1_eq hx2_eq)
          have hcoeff_x2 : (Polynomial.X ^ (r + 1) * z_poly).coeff x.2 = y (r + 1 + t) := by
            rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : r + 1 ≤ x.2),
              hz_coeff, ite_eq_left (by omega : t < N + 1 - (r + 1))]
          rw [hcoeff_x2]
          have hih := ih t ht_lt
          rw [map_mul, map_pow] at hih
          have hB_t : M ^ (d * (2 * t + 1)) = B ^ (2 * t + 1) := by simp only [B, pow_mul]
          rw [hB_t] at hih
          have hrem : 2 * k = (2 * t + 1) + (2 * k - (2 * t + 1)) := by omega
          have hderiv_val : v ((G.derivative.eval y_r).coeff x.1) ≤ B := by
            have h := htaylor_val 1 x.1; rwa [taylorCoeff_one] at h
          have hc_eq : c_r ^ (2 * k) = c_r ^ (2 * t + 1) * c_r ^ (2 * k - (2 * t + 1)) := by
            rw [← pow_add, ← hrem]
          have hB_eq : B ^ (2 * t + 1) * B ^ (2 * k - (2 * t + 1)) * B = B ^ (2 * k + 1) := by
            rw [← pow_add, ← hrem, ← pow_succ]
          rw [hc_eq, map_mul, map_mul, map_mul, map_pow, map_pow]
          calc v c_r ^ (2 * t + 1) * v c_r ^ (2 * k - (2 * t + 1)) *
                (v ((G.derivative.eval y_r).coeff x.1) * v (y (r + 1 + t)))
              = (v c_r ^ (2 * t + 1) * v (y (r + 1 + t))) *
                v c_r ^ (2 * k - (2 * t + 1)) * v ((G.derivative.eval y_r).coeff x.1) := by ac_rfl
            _ ≤ B ^ (2 * t + 1) * B ^ (2 * k - (2 * t + 1)) * B :=
                mul_le_mul' (mul_le_mul' hih (pow_le_pow_left' hcr_le_B _)) hderiv_val
            _ = B ^ (2 * k + 1) := hB_eq
    · -- Piece 3: `j ≥ 2` terms.
      rw [Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      rw [mul_pow, ← pow_mul, ← mul_assoc, Polynomial.coeff_mul, Finset.mul_sum]
      refine val_finset_sum_le v _ _ fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      rw [mul_comm (taylorCoeff G y_r j) _, Polynomial.coeff_X_pow_mul']
      by_cases hx1 : (r + 1) * j ≤ x.1
      · simp only [hx1, ↓reduceIte]
        have hx2_le : x.2 + (j - 1) ≤ k := by
          have : (r + 1) * j ≥ 2 * r + j := by nlinarith
          omega
        have hz_ih : ∀ t < k, v c_r ^ (2 * t + 1) * v (z_poly.coeff t) ≤ B ^ (2 * t + 1) := by
          intro t ht
          rw [hz_coeff, ite_eq_left (by omega : t < N + 1 - (r + 1))]
          have h := ih t ht
          rw [map_mul, map_pow] at h
          have hB_t : M ^ (d * (2 * t + 1)) = B ^ (2 * t + 1) := by simp only [B, pow_mul]
          rwa [hB_t] at h
        have hpow_z : ∀ m s, 1 ≤ m → s + (m - 1) ≤ k → m ≥ 2 →
            v c_r ^ (2 * s + m) * v ((z_poly ^ m).coeff s) ≤ B ^ (2 * s + m) := by
          intro m
          induction m with
          | zero => intro _ h1; omega
          | succ m ihm =>
            intro s _ hsm hm2
            rcases eq_or_ne m 1 with rfl | hm_ne
            · -- Base case `m + 1 = 2`.
              rw [show (1 + 1 : ℕ) = 2 from rfl, pow_two, Polynomial.coeff_mul]
              rw [← map_pow, ← map_mul, Finset.mul_sum]
              refine val_finset_sum_le v _ _ fun a ha => ?_
              have hasum := Finset.mem_antidiagonal.mp ha
              have ha1 : a.1 < k := by omega
              have ha2 : a.2 < k := by omega
              have hexp : 2 * s + 2 = (2 * a.1 + 1) + (2 * a.2 + 1) := by omega
              rw [hexp, pow_add, map_mul, map_mul, map_mul, map_pow, map_pow]
              calc v c_r ^ (2 * a.1 + 1) * v c_r ^ (2 * a.2 + 1) *
                    (v (z_poly.coeff a.1) * v (z_poly.coeff a.2))
                  = (v c_r ^ (2 * a.1 + 1) * v (z_poly.coeff a.1)) *
                    (v c_r ^ (2 * a.2 + 1) * v (z_poly.coeff a.2)) := by ac_rfl
                _ ≤ B ^ (2 * a.1 + 1) * B ^ (2 * a.2 + 1) :=
                    mul_le_mul' (hz_ih a.1 ha1) (hz_ih a.2 ha2)
                _ = B ^ ((2 * a.1 + 1) + (2 * a.2 + 1)) := (pow_add B _ _).symm
            · -- Inductive step `m ≥ 2`.
              rw [pow_succ, Polynomial.coeff_mul, ← map_pow, ← map_mul, Finset.mul_sum]
              refine val_finset_sum_le v _ _ fun a ha => ?_
              have hasum := Finset.mem_antidiagonal.mp ha
              have ha2 : a.2 < k := by omega
              have hexp : 2 * s + (m + 1) = (2 * a.1 + m) + (2 * a.2 + 1) := by omega
              rw [hexp, pow_add, map_mul, map_mul, map_mul, map_pow, map_pow]
              calc v c_r ^ (2 * a.1 + m) * v c_r ^ (2 * a.2 + 1) *
                    (v ((z_poly ^ m).coeff a.1) * v (z_poly.coeff a.2))
                  = (v c_r ^ (2 * a.1 + m) * v ((z_poly ^ m).coeff a.1)) *
                    (v c_r ^ (2 * a.2 + 1) * v (z_poly.coeff a.2)) := by ac_rfl
                _ ≤ B ^ (2 * a.1 + m) * B ^ (2 * a.2 + 1) :=
                    mul_le_mul' (ihm a.1 (by omega) (by omega) (by omega)) (hz_ih a.2 ha2)
                _ = B ^ ((2 * a.1 + m) + (2 * a.2 + 1)) := (pow_add B _ _).symm
        have hz_j := hpow_z j x.2 (by omega) hx2_le hj2
        have hexp_le : 2 * x.2 + j ≤ 2 * k := by omega
        have hrem : 2 * k = (2 * x.2 + j) + (2 * k - (2 * x.2 + j)) := by omega
        have hc_eq : c_r ^ (2 * k) = c_r ^ (2 * x.2 + j) * c_r ^ (2 * k - (2 * x.2 + j)) := by
          rw [← pow_add, ← hrem]
        have hB_eq : B ^ (2 * x.2 + j) * B ^ (2 * k - (2 * x.2 + j)) * B = B ^ (2 * k + 1) := by
          rw [← pow_add, ← hrem, ← pow_succ]
        rw [hc_eq, map_mul, map_mul, map_mul, map_pow, map_pow]
        calc v c_r ^ (2 * x.2 + j) * v c_r ^ (2 * k - (2 * x.2 + j)) *
              (v ((taylorCoeff G y_r j).coeff (x.1 - (r + 1) * j)) * v ((z_poly ^ j).coeff x.2))
            = (v c_r ^ (2 * x.2 + j) * v ((z_poly ^ j).coeff x.2)) *
              v c_r ^ (2 * k - (2 * x.2 + j)) *
              v ((taylorCoeff G y_r j).coeff (x.1 - (r + 1) * j)) := by ac_rfl
          _ ≤ B ^ (2 * x.2 + j) * B ^ (2 * k - (2 * x.2 + j)) * B :=
              mul_le_mul' (mul_le_mul' hz_j (pow_le_pow_left' hcr_le_B _)) (htaylor_val j _)
          _ = B ^ (2 * k + 1) := hB_eq
      · simp only [hx1, ↓reduceIte, zero_mul, mul_zero, map_zero]
        exact zero_le

/-- **Exact Radius-1 Integrality from Prefix `≤ 1` and Unit Discriminant** (All `d ≥ 1`, All `ν`,
All Places Including Wild Primes):
If `c` is monic `v`-integral of degree `d ≥ 1`, `v (seriesDiscCoeff c d ν) = 1`,
`∀ k < ν, seriesDiscCoeff c d k = 0`, and the prefix `k ≤ ν` is `v`-integral (`∀ k ≤ ν, v (y k) ≤ 1`),
then **every** coefficient of `y` is `v`-integral: `∀ n : ℕ, v (y n) ≤ 1`. -/
theorem series_integral_of_prefix_le_one_of_val_disc_eq_one (v : Valuation K Γ₀)
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_unit : v (seriesDiscCoeff c d ν) = 1)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hy_pre : ∀ k ≤ ν, v (y k) ≤ 1) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  have hΔ_ne : seriesDiscCoeff c d ν ≠ 0 := by
    intro h0; rw [h0, map_zero] at hΔ_unit; exact zero_ne_one hΔ_unit
  obtain ⟨r, hr_le, hderiv_zero, hcr_ne⟩ := series_deriv_ord_le_nu hd hc_mon hΔ_ne hroot
  set c_r := ((bivTrunc c (r + 1) d).derivative.eval (seqTrunc y (r + 1))).coeff r
  have hcr_ge : 1 ≤ v c_r := by
    have h := series_deriv_leading_val_ge v hd hc_mon hc_val hΔ_lt hroot hr_le hderiv_zero hcr_ne
      (M := 1) (le_refl 1) (fun k hk => hy_pre k (by omega))
    rwa [hΔ_unit, one_pow, one_mul] at h
  have htail := series_hensel_tail_bound v hd hc_mon hc_val hroot hderiv_zero
    (M := 1) (le_refl 1) (fun k hk => hy_pre k (by omega))
  intro n
  by_cases hn : n ≤ r
  · exact hy_pre n (by omega)
  · set k := n - (r + 1)
    have hn_eq : n = r + 1 + k := by omega
    rw [hn_eq]
    have hk := htail k
    rw [one_pow, map_mul, map_pow] at hk
    have hcr_pow_ge : 1 ≤ v c_r ^ (2 * k + 1) := one_le_pow₀ hcr_ge
    calc v (y (r + 1 + k)) = 1 * v (y (r + 1 + k)) := (one_mul _).symm
      _ ≤ v c_r ^ (2 * k + 1) * v (y (r + 1 + k)) := mul_le_mul_of_nonneg_right hcr_pow_ge zero_le
      _ ≤ 1 := hk

/-- **`ν = 0` Series Radius-1 Theorem** (All `d ≥ 1`, All Places Including Wild):
When `v (seriesDiscCoeff c d 0) = 1`, any formal power series root `y` of a monic `v`-integral
series `c` is globally `v`-integral: `∀ n : ℕ, v (y n) ≤ 1`. -/
theorem series_unitDisc_radius_bound_nu_zero (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_unit : v (seriesDiscCoeff c d 0) = 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) ≤ 1 := by
  refine series_integral_of_prefix_le_one_of_val_disc_eq_one v hd hc_mon hc_val hΔ_unit
    (fun _ h => by omega) hroot (fun k hk => ?_)
  have hk0 : k = 0 := by omega
  subst hk0
  exact val_series_root_const_le_one v hd hc_mon hc_val hroot

/-- **`ν = 0` General Series Radius Bound** (All `d ≥ 1`, All Places, Arbitrary
`seriesDiscCoeff c d 0 ≠ 0`):
`v (y n) * v (seriesDiscCoeff c d 0) ^ (2 * n) ≤ 1` for all `n : ℕ`. -/
theorem series_unitDisc_radius_bound_nu_zero_general (v : Valuation K Γ₀)
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d 0 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * v (seriesDiscCoeff c d 0) ^ (2 * n) ≤ 1 := by
  have hy0 : v (y 0) ≤ 1 := val_series_root_const_le_one v hd hc_mon hc_val hroot
  obtain ⟨r, hr_le, hderiv_zero, hcr_ne⟩ := series_deriv_ord_le_nu hd hc_mon hΔ_ne hroot
  have hr0 : r = 0 := by omega
  subst hr0
  set c_0 := ((bivTrunc c 1 d).derivative.eval (seqTrunc y 1)).coeff 0
  have hΔ_le_c0 : v (seriesDiscCoeff c d 0) ≤ v c_0 := by
    have h := series_deriv_leading_val_ge v hd hc_mon hc_val (fun _ h => by omega) hroot
      (le_refl 0) hderiv_zero hcr_ne (M := 1) (le_refl 1) (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; exact hy0)
    rwa [one_pow, one_mul] at h
  have hΔ_le_one : v (seriesDiscCoeff c d 0) ≤ 1 := val_seriesDiscCoeff_le_one v hc_val d 0
  have htail := series_hensel_tail_bound v hd hc_mon hc_val hroot hderiv_zero
    (M := 1) (le_refl 1) (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; exact hy0)
  intro n
  rcases n with _ | k
  · rw [mul_zero, pow_zero, mul_one]; exact hy0
  · have hk := htail k
    rw [one_pow, map_mul, map_pow] at hk
    have hle1 : v (seriesDiscCoeff c d 0) ^ (2 * (k + 1)) ≤ v c_0 ^ (2 * k + 1) := by
      have hexp : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hexp, pow_succ]
      calc v (seriesDiscCoeff c d 0) ^ (2 * k + 1) * v (seriesDiscCoeff c d 0)
          ≤ v (seriesDiscCoeff c d 0) ^ (2 * k + 1) * 1 :=
            mul_le_mul_of_nonneg_left hΔ_le_one zero_le
        _ = v (seriesDiscCoeff c d 0) ^ (2 * k + 1) := mul_one _
        _ ≤ v c_0 ^ (2 * k + 1) := pow_le_pow_left' hΔ_le_c0 _
    calc v (y (k + 1)) * v (seriesDiscCoeff c d 0) ^ (2 * (k + 1))
        ≤ v (y (k + 1)) * v c_0 ^ (2 * k + 1) := mul_le_mul_of_nonneg_left hle1 zero_le
      _ = v c_0 ^ (2 * k + 1) * v (y (0 + 1 + k)) := by rw [mul_comm, zero_add, add_comm 1 k]
      _ ≤ 1 := hk

end SeriesHensel

end Smale5
