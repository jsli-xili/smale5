/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.NewtonDiscBound

/-! # Tame depressed cubics

The cancellation and noncancellation estimates combine with rescaling to prove the tame
cubic bound.
-/

namespace Smale5

open IsDedekindDomain
open scoped NumberField

section MinUnitOrder

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- `minUnitOrder v f k` asserts that `k` is the smallest index where `f k` is a `v`-unit. -/
def minUnitOrder (v : Valuation K Γ₀) (f : ℕ → K) (k : ℕ) : Prop :=
  v (f k) = 1 ∧ ∀ n < k, v (f n) < 1

lemma minUnitOrder_unique {v : Valuation K Γ₀} {f : ℕ → K} {k₁ k₂ : ℕ}
    (h₁ : minUnitOrder v f k₁) (h₂ : minUnitOrder v f k₂) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ne_of_lt (h₂.2 k₁ hlt) h₁.1
  · exact ne_of_lt (h₁.2 k₂ hgt) h₂.1

lemma exists_minUnitOrder_of_integral {v : Valuation K Γ₀} {f : ℕ → K}
    (hf : ∀ n : ℕ, v (f n) ≤ 1) (hex : ∃ k : ℕ, v (f k) = 1) :
    ∃ k : ℕ, minUnitOrder v f k := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun n hn => ?_⟩
  exact lt_of_le_of_ne (hf n) (Nat.find_min hex hn)

private lemma val_two_and_three_of_six {v : Valuation K Γ₀} (hv6 : v (6 : K) = 1) :
    v (2 : K) = 1 ∧ v (3 : K) = 1 := by
  have hv2_le : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have hv3_le : v (3 : K) ≤ 1 := by simpa using val_natCast_le_one v 3
  have hmul : v (2 : K) * v (3 : K) = 1 := by
    have h6 : (6 : K) = 2 * 3 := by norm_num
    rw [h6, map_mul] at hv6; exact hv6
  refine ⟨le_antisymm hv2_le ?_, le_antisymm hv3_le ?_⟩
  · by_contra hlt; push Not at hlt
    exact ne_of_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hv3_le zero_le) hlt) hmul
  · by_contra hlt; push Not at hlt
    exact ne_of_lt (lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right hv2_le zero_le) hlt) hmul

private lemma val_four_and_twentyseven {v : Valuation K Γ₀} (hv6 : v (6 : K) = 1) :
    v (4 : K) = 1 ∧ v (27 : K) = 1 := by
  obtain ⟨hv2, hv3⟩ := val_two_and_three_of_six hv6
  refine ⟨?_, ?_⟩
  · have : (4 : K) = 2 ^ 2 := by norm_num
    rw [this, map_pow, hv2, one_pow]
  · have : (27 : K) = 3 ^ 3 := by norm_num
    rw [this, map_pow, hv3, one_pow]

private lemma val_eq_of_add_lt {v : Valuation K Γ₀} {a b : K} (hlt : v b < v a) :
    v (a + b) = v a := by
  rw [add_comm]
  exact v.map_add_eq_of_lt_right hlt

private lemma val_add_eq_left_of_lt_one {v : Valuation K Γ₀} {a b : K}
    (ha : v a = 1) (hb : v b < 1) : v (a + b) = 1 := by
  rw [val_eq_of_add_lt (by rwa [ha]), ha]

private lemma val_add_eq_right_of_lt_one {v : Valuation K Γ₀} {a b : K}
    (ha : v a < 1) (hb : v b = 1) : v (a + b) = 1 := by
  rw [add_comm, val_add_eq_left_of_lt_one hb ha]

private lemma val_cauchyPow_le_one {v : Valuation K Γ₀} {f : ℕ → K}
    (hf_int : ∀ n, v (f n) ≤ 1) : ∀ m n, v (cauchyPow f m n) ≤ 1 := by
  intro m; induction m with
  | zero => intro n; simp [cauchyPow]; split_ifs <;> simp
  | succ m ih =>
    intro n; simp only [cauchyPow]
    refine Valuation.map_sum_le v (fun i _ => ?_)
    rw [map_mul]
    exact mul_le_one' (ih i) (hf_int (n - i))

private lemma val_cauchyPow_eq_one_at_mul {v : Valuation K Γ₀} {f : ℕ → K}
    {m k : ℕ} (hf_int : ∀ n, v (f n) ≤ 1) (hfk : minUnitOrder v f k) :
    v (cauchyPow f m (m * k)) = 1 ∧ ∀ n < m * k, v (cauchyPow f m n) < 1 := by
  induction m with
  | zero =>
    simp only [zero_mul, Nat.not_lt_zero, IsEmpty.forall_iff, cauchyPow]
    simp
  | succ m ih =>
    have hmul_val : ∀ n, v (cauchyPow f m n) ≤ 1 := val_cauchyPow_le_one hf_int m
    have hlt_all : ∀ n < (m + 1) * k, v (cauchyPow f (m + 1) n) < 1 := by
      intro n hn
      simp only [cauchyPow]
      refine Valuation.map_sum_lt v one_ne_zero (fun i hi => ?_)
      rw [map_mul]
      have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i < m * k
      · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hf_int (n - i)) zero_le)
          (by simpa using ih.2 i h1)
      · push Not at h1
        have h2 : n - i < k := by
          have : (m + 1) * k = m * k + k := by ring
          omega
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hmul_val i) zero_le)
          (by simpa using hfk.2 (n - i) h2)
    have heq_at : v (cauchyPow f (m + 1) ((m + 1) * k)) = 1 := by
      change v (∑ i ∈ Finset.range ((m + 1) * k + 1),
        cauchyPow f m i * f ((m + 1) * k - i)) = 1
      have hmem : m * k ∈ Finset.range ((m + 1) * k + 1) := by
        rw [Finset.mem_range]
        have : (m + 1) * k = m * k + k := by ring
        omega
      rw [← Finset.add_sum_erase _ _ hmem]
      have hmain : v (cauchyPow f m (m * k) * f ((m + 1) * k - m * k)) = 1 := by
        have hsub : (m + 1) * k - m * k = k := by
          have : (m + 1) * k = m * k + k := by ring
          omega
        rw [hsub, map_mul, ih.1, hfk.1, mul_one]
      have hrest : v (∑ i ∈ (Finset.range ((m + 1) * k + 1)).erase (m * k),
          cauchyPow f m i * f ((m + 1) * k - i)) < 1 := by
        refine Valuation.map_sum_lt v one_ne_zero (fun i hi => ?_)
        have ⟨hne, hmem'⟩ := Finset.mem_erase.mp hi
        have hile : i ≤ (m + 1) * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem')
        rw [map_mul]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hf_int _) zero_le)
            (by simpa using ih.2 i hlt)
        · have hsub : (m + 1) * k - i < k := by
            have : (m + 1) * k = m * k + k := by ring
            omega
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hmul_val i) zero_le)
            (by simpa using hfk.2 _ hsub)
      exact val_add_eq_left_of_lt_one hmain hrest
    exact ⟨heq_at, hlt_all⟩

private lemma val_cauchyPow_lt_one_of_all_lt {v : Valuation K Γ₀} {f : ℕ → K}
    {m : ℕ} (hm : 1 ≤ m) (hf : ∀ n, v (f n) < 1) (n : ℕ) :
    v (cauchyPow f m n) < 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hle : ∀ t k, v (cauchyPow f t k) ≤ 1 :=
    val_cauchyPow_le_one (fun k => le_of_lt (hf k))
  simp only [cauchyPow]
  refine Valuation.map_sum_lt v one_ne_zero (fun i _ => ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hle m' i) zero_le)
    (by simpa using hf (n - i))

/-- If `v(6) = 1`, `p` has minimal unit order `k_p`, and `q ∈ 𝔪_v[[T]]`, then the
depressed cubic discriminant has minimal unit order `3 * k_p`. -/
theorem tame_cubic_disc_unit_of_p_unit_only
    {v : Valuation K Γ₀} {c : ℕ → ℕ → K} {k_p : ℕ}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp : minUnitOrder v (c 1) k_p)
    (hq : ∀ n, v (c 0 n) < 1) :
    minUnitOrder v (seriesDiscCoeff c 3) (3 * k_p) := by
  obtain ⟨hv4, hv27⟩ := val_four_and_twentyseven hv6
  have hp3 := val_cauchyPow_eq_one_at_mul (m := 3) (fun n => hc_val 1 n) hp
  have hq2 := val_cauchyPow_lt_one_of_all_lt (m := 2) (by omega) hq
  refine ⟨?_, fun n hn => ?_⟩
  · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
    refine val_add_eq_left_of_lt_one ?_ ?_
    · rw [map_mul, hv4, one_mul, hp3.1]
    · rw [map_mul, hv27, one_mul]; exact hq2 (3 * k_p)
  · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hv4, one_mul]; exact hp3.2 n hn
    · rw [map_mul, hv27, one_mul]; exact hq2 n

/-- If `v(6) = 1`, `q` has minimal unit order `k_q`, and `p ∈ 𝔪_v[[T]]`, then the
depressed cubic discriminant has minimal unit order `2 * k_q`. -/
theorem tame_cubic_disc_unit_of_q_unit_only
    {v : Valuation K Γ₀} {c : ℕ → ℕ → K} {k_q : ℕ}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp : ∀ n, v (c 1 n) < 1)
    (hq : minUnitOrder v (c 0) k_q) :
    minUnitOrder v (seriesDiscCoeff c 3) (2 * k_q) := by
  obtain ⟨hv4, hv27⟩ := val_four_and_twentyseven hv6
  have hp3 := val_cauchyPow_lt_one_of_all_lt (m := 3) (by omega) hp
  have hq2 := val_cauchyPow_eq_one_at_mul (m := 2) (fun n => hc_val 0 n) hq
  refine ⟨?_, fun n hn => ?_⟩
  · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
    refine val_add_eq_right_of_lt_one ?_ ?_
    · rw [map_mul, hv4, one_mul]; exact hp3 (2 * k_q)
    · rw [map_mul, hv27, one_mul, hq2.1]
  · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hv4, one_mul]; exact hp3 n
    · rw [map_mul, hv27, one_mul]; exact hq2.2 n hn

/-- **Tame Depressed Cubic Non-Cancellation Criterion**: if `v(6) = 1`, `p` and `q` have
minimal unit orders `k_p` and `k_q`, and `3 * k_p ≠ 2 * k_q`, then `Δ(T)` cannot cancel
at the leading unit term: it has minimal unit order `min (3 * k_p) (2 * k_q)`. -/
theorem tame_cubic_disc_unit_of_minUnitOrder_ne
    {v : Valuation K Γ₀} {c : ℕ → ℕ → K} {k_p k_q : ℕ}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp : minUnitOrder v (c 1) k_p)
    (hq : minUnitOrder v (c 0) k_q)
    (hne : 3 * k_p ≠ 2 * k_q) :
    minUnitOrder v (seriesDiscCoeff c 3) (min (3 * k_p) (2 * k_q)) := by
  obtain ⟨hv4, hv27⟩ := val_four_and_twentyseven hv6
  have hp3 := val_cauchyPow_eq_one_at_mul (m := 3) (fun n => hc_val 1 n) hp
  have hq2 := val_cauchyPow_eq_one_at_mul (m := 2) (fun n => hc_val 0 n) hq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.min_eq_left (le_of_lt hlt)]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
      refine val_add_eq_left_of_lt_one ?_ ?_
      · rw [map_mul, hv4, one_mul, hp3.1]
      · rw [map_mul, hv27, one_mul]; exact hq2.2 (3 * k_p) hlt
    · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hv4, one_mul]; exact hp3.2 n hn
      · rw [map_mul, hv27, one_mul]; exact hq2.2 n (lt_trans hn hlt)
  · rw [Nat.min_eq_right (le_of_lt hgt)]
    refine ⟨?_, fun n hn => ?_⟩
    · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
      refine val_add_eq_right_of_lt_one ?_ ?_
      · rw [map_mul, hv4, one_mul]; exact hp3.2 (2 * k_q) hgt
      · rw [map_mul, hv27, one_mul, hq2.1]
    · rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hv4, one_mul]; exact hp3.2 n (lt_trans hn hgt)
      · rw [map_mul, hv27, one_mul]; exact hq2.2 n hn

/-- Corollary: for any `IsUnitLeading` tame depressed cubic with `3 * k_p ≠ 2 * k_q`,
`v(Δ_ν) = 1` and `ν ≤ min (3 * k_p) (2 * k_q)` hold automatically. -/
theorem tame_cubic_disc_val_one_of_minUnitOrder_ne
    {v : Valuation K Γ₀} {c : ℕ → ℕ → K} {k_p k_q ν : ℕ}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp : minUnitOrder v (c 1) k_p)
    (hq : minUnitOrder v (c 0) k_q)
    (hne : 3 * k_p ≠ 2 * k_q)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c 3) ν) :
    ν ≤ min (3 * k_p) (2 * k_q) ∧ v (seriesDiscCoeff c 3 ν) = 1 := by
  have hm := tame_cubic_disc_unit_of_minUnitOrder_ne hv6 hc_mon hc_val hc_dep hp hq hne
  have hle1 : v (seriesDiscCoeff c 3 ν) ≤ 1 := by
    rw [seriesDiscCoeff_depressed_cubic hc_mon hc_dep]
    obtain ⟨hv4, hv27⟩ := val_four_and_twentyseven hv6
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul, hv4, one_mul]; exact val_cauchyPow_le_one (fun n => hc_val 1 n) 3 ν
    · rw [map_mul, hv27, one_mul]; exact val_cauchyPow_le_one (fun n => hc_val 0 n) 2 ν
  have hval1 : v (seriesDiscCoeff c 3 ν) = 1 :=
    le_antisymm hle1 (by rw [← hm.1]; exact hΔ_ul.2.2 (min (3 * k_p) (2 * k_q)))
  have hν_le : ν ≤ min (3 * k_p) (2 * k_q) := by
    by_contra hgt; push Not at hgt
    have := hΔ_ul.2.1 (min (3 * k_p) (2 * k_q)) hgt
    have : v (seriesDiscCoeff c 3 (min (3 * k_p) (2 * k_q))) = 0 := by
      rw [this, map_zero]
    exact one_ne_zero (hm.1.symm.trans this)
  exact ⟨hν_le, hval1⟩

/-- For a single-cluster depressed cubic (`v(p 0) < 1`, `v(q 0) < 1`) with `v(Δ_ν) = 1`,
necessarily `2 ≤ ν`. -/
theorem tame_depressed_cubic_unit_disc_nu_ge_two
    {v : Valuation K Γ₀} {c : ℕ → ℕ → K} {ν : ℕ}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_cluster : ∀ j < 3, v (c j 0) < 1)
    (hΔ_unit : v (seriesDiscCoeff c 3 ν) = 1) :
    2 ≤ ν :=
  series_unit_disc_nu_ge_deg_pred v (d := 3) (by omega) hc_val hc_cluster hΔ_unit

end MinUnitOrder

section DepressedCubicBlowupDescent

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Depressed Cubic Blowup Descent (`3r = 2s` peeling)**:
Given a monic `v`-integral depressed cubic `Y^3 + p(T) Y + q(T) = 0` with
`∀ k < 2*m, p k = 0` and `∀ k < 3*m, q k = 0`, blowing up `Y = T^m Z` produces a
monic `v`-integral depressed cubic with discriminant order strictly reduced by `6 * m`,
exact same maximum discriminant valuation, and `y(n) = 0` for `n < m`. -/
theorem tame_depressed_cubic_blowup_descent
    (v : Valuation K Γ₀)
    {m ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hp_van : ∀ k < 2 * m, c 1 k = 0)
    (hq_van : ∀ k < 3 * m, c 0 k = 0)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    let c₁ := seriesBlowupY m 3 c
    let y₁ := fun n => y (n + m)
    6 * m ≤ ν ∧
    IsMonicSeries c₁ 3 ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    (∀ k, c₁ 2 k = 0) ∧
    (∀ k, seriesDiscCoeff c₁ 3 k = seriesDiscCoeff c 3 (k + 6 * m)) ∧
    IsUnitLeading v (seriesDiscCoeff c₁ 3) (ν - 6 * m) ∧
    v (seriesDiscCoeff c₁ 3 (ν - 6 * m)) = v (seriesDiscCoeff c 3 ν) ∧
    (∀ n < m, y n = 0) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M 3).eval (seqTrunc y₁ M)) ∧
    ((∀ n, v (y₁ n) ≤ 1) → ∀ n, v (y n) ≤ 1) := by
  have hvan : ∀ j < 3, ∀ k < (3 - j) * m, c j k = 0 := by
    intro j hj k hk
    interval_cases j
    · exact hq_van k (by omega)
    · exact hp_van k (by omega)
    · exact hc_dep k
  have hb := seriesBlowupY_unitDisc v (a := m) (d := 3) (ν := ν) (by omega)
    hc_mon hc_val hvan hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  rcases hb with ⟨h6m, hmon₁, hval₁, hdisc_eq, hΔ₁_ne, hΔ₁_lt, hΔ₁_max, hy_van, hroot₁⟩
  have h6m' : 6 * m ≤ ν := by omega
  have hdisc_eq' : ∀ k, seriesDiscCoeff (seriesBlowupY m 3 c) 3 k =
      seriesDiscCoeff c 3 (k + 6 * m) := by
    intro k; simpa [show 3 * (3 - 1) * m = 6 * m by ring] using hdisc_eq k
  have hdep₁ : ∀ k, seriesBlowupY m 3 c 2 k = 0 := by
    intro k; simp [seriesBlowupY, hc_dep]
  have hΔ₁_ul : IsUnitLeading v (seriesDiscCoeff (seriesBlowupY m 3 c) 3) (ν - 6 * m) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [show 3 * (3 - 1) * m = 6 * m by ring] using hΔ₁_ne
    · intro k hk
      exact hΔ₁_lt k (by omega)
    · intro k
      simpa [show 3 * (3 - 1) * m = 6 * m by ring] using hΔ₁_max k
  have hΔ₁_val : v (seriesDiscCoeff (seriesBlowupY m 3 c) 3 (ν - 6 * m)) =
      v (seriesDiscCoeff c 3 ν) := by
    rw [hdisc_eq' (ν - 6 * m), Nat.sub_add_cancel h6m']
  have hint : (∀ n, v (y (n + m)) ≤ 1) → ∀ n, v (y n) ≤ 1 := by
    intro hy₁ n
    by_cases hnm : n < m
    · rw [hy_van n hnm, map_zero]; exact zero_le_one
    · have : n = (n - m) + m := by omega
      rw [this]; exact hy₁ (n - m)
  exact ⟨h6m', hmon₁, hval₁, hdep₁, hdisc_eq', hΔ₁_ul, hΔ₁_val, hy_van, hroot₁, hint⟩

/-- Inductive predicate capturing depressed cubics that reach any of the five
clean-leading regimes of `tame_depressed_cubic_integrality_of_clean_leading` after
finitely many balanced `(T^{2m}, T^{3m})` blowup steps. -/
inductive TameCubicCleanOrBlowup {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : (ℕ → ℕ → K) → ℕ → Prop
  | clean {c : ℕ → ℕ → K} {ν : ℕ}
      (h : (∀ k, c 1 k = 0) ∨
           (∀ k, c 0 k = 0) ∨
           (∃ r, c 1 r ≠ 0 ∧ (∀ k < r, c 1 k = 0) ∧ (∀ k, 2 * k ≤ 3 * r → c 0 k = 0) ∧
             v.valuation K (seriesDiscCoeff c 3 ν) = 1) ∨
           (∃ s, c 0 s ≠ 0 ∧ (∀ k < s, c 0 k = 0) ∧ (∀ k, 3 * k ≤ 2 * s → c 1 k = 0) ∧
             v.valuation K (seriesDiscCoeff c 3 ν) = 1) ∨
           (∃ m, (∀ k < 2 * m, c 1 k = 0) ∧ (∀ k < 3 * m, c 0 k = 0) ∧
             (v.valuation K (c 1 (2 * m)) = 1 ∨ v.valuation K (c 0 (3 * m)) = 1))) :
      TameCubicCleanOrBlowup v c ν
  | blowup {c : ℕ → ℕ → K} {ν m : ℕ}
      (hm : 1 ≤ m)
      (hp_van : ∀ k < 2 * m, c 1 k = 0)
      (hq_van : ∀ k < 3 * m, c 0 k = 0)
      (hnext : TameCubicCleanOrBlowup v (seriesBlowupY m 3 c) (ν - 6 * m)) :
      TameCubicCleanOrBlowup v c ν

/-- **Iterated Tame Depressed Cubic Integrality**:
Every formal root `y` of a tame (`v(6) = 1`) monic `v`-integral depressed cubic satisfying
`TameCubicCleanOrBlowup` is unconditionally `v`-integral. -/
theorem tame_depressed_cubic_integrality_of_scaled_clean_leading
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 2 k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M))
    (hcb : TameCubicCleanOrBlowup v c ν) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  induction hcb generalizing y with
  | clean h =>
    exact tame_depressed_cubic_integrality_of_clean_leading v hv6 hc_mon hc_val hc_dep hΔ_ul hroot h
  | blowup hm hp_van hq_van hnext ih =>
    have hd := tame_depressed_cubic_blowup_descent (v.valuation K)
      hc_mon hc_val hc_dep hp_van hq_van hΔ_ul hroot
    rcases hd with ⟨_, hmon₁, hval₁, hdep₁, _, hΔ₁_ul, _, _, hroot₁, hint⟩
    exact hint (ih hmon₁ hval₁ hdep₁ hΔ₁_ul hroot₁)

end DepressedCubicBlowupDescent

end Smale5
