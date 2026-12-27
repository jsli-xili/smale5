/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EisensteinHensel

/-! # Continuation to a larger disk

The estimates in the Tate algebra extend the series beyond a disk on which the weighted
coefficients tend to zero.
-/

open scoped BigOperators Classical
open Polynomial

namespace Smale5

/-! ### 1. `WithZero (Multiplicative ℚ)` Continuity and Ultrametric Helpers -/

section RatValHelpers

variable {K : Type*} [Field K]

private lemma valRat_finset_sum_mul_le_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) (c B : WithZero (Multiplicative ℚ))
    (hf : ∀ i ∈ s, valToRat (v (f i)) * c ≤ B) :
    valToRat (v (∑ i ∈ s, f i)) * c ≤ B := by
  have h1 : valRat v (∑ i ∈ s, f i) * c ≤ B := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hadd : valRat v (f a + ∑ i ∈ s, f i) ≤ max (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
      · rw [max_eq_left hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (hf a (Finset.mem_cons_self a s))
  simpa only [valRat_apply] using h1

private lemma valRat_finset_sum_mul_lt_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) (c B : WithZero (Multiplicative ℚ))
    (hB : 0 < B)
    (hf : ∀ i ∈ s, valToRat (v (f i)) * c < B) :
    valToRat (v (∑ i ∈ s, f i)) * c < B := by
  have h1 : valRat v (∑ i ∈ s, f i) * c < B := by
    induction s using Finset.cons_induction with
    | empty => simpa using hB
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hadd : valRat v (f a + ∑ i ∈ s, f i) ≤ max (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le)
          (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
      · rw [max_eq_left hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le)
          (hf a (Finset.mem_cons_self a s))
  simpa only [valRat_apply] using h1

private lemma val_natCast_le_one_tc
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (v.map_add _ _) (max_le ih (by simp))

private lemma val_deriv_biv_le_one_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {G : Polynomial (Polynomial K)}
    (hG : ∀ j m, v ((G.coeff j).coeff m) ≤ 1) :
    ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := by
  intro j m
  rw [Polynomial.coeff_derivative]
  have hcast : ((j : Polynomial K) + 1) = Polynomial.C ((j + 1 : ℕ) : K) := by
    rw [Polynomial.C_eq_natCast, Nat.cast_succ]
  rw [hcast, mul_comm, Polynomial.coeff_C_mul, Valuation.map_mul]
  calc v ((j + 1 : ℕ) : K) * v ((G.coeff (j + 1)).coeff m)
      ≤ 1 * 1 := mul_le_mul' (val_natCast_le_one_tc v (j + 1)) (hG (j + 1) m)
    _ = 1 := mul_one 1

private lemma exists_pow_lt_of_lt_one_tc {q ε : WithZero (Multiplicative ℚ)}
    (hq_pos : 0 < q) (hq_lt : q < 1) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ k ≥ L, q ^ k < ε := by
  cases q with
  | zero => exact False.elim (lt_irrefl 0 hq_pos)
  | coe qm =>
    cases ε with
    | zero => exact False.elim (lt_irrefl 0 hε)
    | coe em =>
      set qq : ℚ := Multiplicative.toAdd qm
      set eq : ℚ := Multiplicative.toAdd em
      have hqq_neg : qq < 0 := WithZero.coe_lt_coe.mp hq_lt
      have hr_pos : 0 < -qq := neg_pos.mpr hqq_neg
      obtain ⟨L, hL⟩ := exists_nat_gt ((-eq) / (-qq))
      refine ⟨L, fun k hk => ?_⟩
      have hk_gt : (-eq) / (-qq) < (k : ℚ) := lt_of_lt_of_le hL (Nat.cast_le.mpr hk)
      have hmul : -eq < (k : ℚ) * (-qq) := (div_lt_iff₀ hr_pos).mp hk_gt
      have hineq : (k : ℚ) * qq < eq := by linarith
      have hpow : (WithZero.coe qm : WithZero (Multiplicative ℚ)) ^ k =
          WithZero.coe (Multiplicative.ofAdd ((k : ℚ) * qq)) := by
        rw [← WithZero.coe_pow]; congr 1
      rw [hpow, WithZero.coe_lt_coe]
      exact hineq

private lemma exists_between_rat_tc {a b : WithZero (Multiplicative ℚ)}
    (ha : 0 < a) (hab : a < b) :
    ∃ m : WithZero (Multiplicative ℚ), a < m ∧ m < b := by
  cases a with
  | zero => exact False.elim (lt_irrefl 0 ha)
  | coe am =>
    cases b with
    | zero => exact False.elim (not_lt_of_ge zero_le hab)
    | coe bm =>
      have hlt : Multiplicative.toAdd am < Multiplicative.toAdd bm := WithZero.coe_lt_coe.mp hab
      let mid : ℚ := (Multiplicative.toAdd am + Multiplicative.toAdd bm) / 2
      refine ⟨WithZero.coe (Multiplicative.ofAdd mid),
        WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd am < mid; dsimp [mid]; linarith),
        WithZero.coe_lt_coe.mpr (by change mid < Multiplicative.toAdd bm; dsimp [mid]; linarith)⟩

private lemma exists_pow_eq_div_rat_tc {a b : WithZero (Multiplicative ℚ)} {m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    ∃ r : WithZero (Multiplicative ℚ), 0 < r ∧ a * r ^ m = b := by
  cases a with
  | zero => exact False.elim (lt_irrefl 0 ha)
  | coe am =>
    cases b with
    | zero => exact False.elim (lt_irrefl 0 hb)
    | coe bm =>
      let aq : ℚ := Multiplicative.toAdd am
      let bq : ℚ := Multiplicative.toAdd bm
      let rq : ℚ := (bq - aq) / (m : ℚ)
      refine ⟨WithZero.coe (Multiplicative.ofAdd rq), WithZero.zero_lt_coe _, ?_⟩
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (WithZero.coe (Multiplicative.ofAdd rq) : WithZero (Multiplicative ℚ)) ^ m =
          WithZero.coe (Multiplicative.ofAdd ((m : ℚ) * rq)) := by
        rw [← WithZero.coe_pow]; congr 1
      rw [hpow, ← WithZero.coe_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      change aq + (m : ℚ) * rq = bq
      dsimp only [rq]
      field_simp [hm_ne]
      ring

/-- Continuity of `R ↦ a * R ^ n` to the right of `R₀ > 0` in `WithZero (Multiplicative ℚ)`. -/
private lemma exists_radius_gt_single_lt {R₀ R_hi a B : WithZero (Multiplicative ℚ)} {n : ℕ}
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < R_hi)
    (hB : a * R₀ ^ n < B) :
    ∃ R₁ : WithZero (Multiplicative ℚ), R₀ < R₁ ∧ R₁ ≤ R_hi ∧ a * R₁ ^ n < B := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨R_hi, hR₀_lt, le_rfl, ?_⟩
    simpa using hB
  · by_cases hn : n = 0
    · subst hn
      refine ⟨R_hi, hR₀_lt, le_rfl, ?_⟩
      simpa using hB
    · have ha_pos : 0 < a := zero_lt_iff.mpr ha
      have hB_pos : 0 < B := lt_of_le_of_lt zero_le hB
      obtain ⟨r, hr_pos, hreq⟩ := exists_pow_eq_div_rat_tc ha_pos hB_pos (by omega : 1 ≤ n)
      have hR₀_lt_r : R₀ < r := by
        by_contra hge
        push Not at hge
        have hpow : r ^ n ≤ R₀ ^ n := pow_le_pow_left' hge n
        have hle : B ≤ a * R₀ ^ n := hreq ▸ mul_le_mul_of_nonneg_left hpow zero_le
        exact not_lt_of_ge hle hB
      let U := min R_hi r
      have hR₀_lt_U : R₀ < U := lt_min hR₀_lt hR₀_lt_r
      obtain ⟨R₁, hR₀_lt_R₁, hR₁_lt_U⟩ := exists_between_rat_tc hR₀_pos hR₀_lt_U
      refine ⟨R₁, hR₀_lt_R₁, le_of_lt (lt_of_lt_of_le hR₁_lt_U (min_le_left _ _)), ?_⟩
      have hR₁_lt_r : R₁ < r := lt_of_lt_of_le hR₁_lt_U (min_le_right _ _)
      have hpow : R₁ ^ n < r ^ n := pow_lt_pow_left₀ hR₁_lt_r zero_le (by omega)
      calc a * R₁ ^ n < a * r ^ n := (mul_lt_mul_iff_right₀ ha_pos).mpr hpow
        _ = B := hreq

/-- Finite-set version: if `a n * R₀ ^ n < B` for all `n ∈ S`, then there exists `R₁ ∈ (R₀, R_hi]`
preserving all strict inequalities simultaneously. -/
private lemma exists_radius_gt_finset_lt {R₀ R_hi B : WithZero (Multiplicative ℚ)}
    (S : Finset ℕ) (a : ℕ → WithZero (Multiplicative ℚ))
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < R_hi)
    (hS : ∀ n ∈ S, a n * R₀ ^ n < B) :
    ∃ R₁ : WithZero (Multiplicative ℚ), R₀ < R₁ ∧ R₁ ≤ R_hi ∧ ∀ n ∈ S, a n * R₁ ^ n < B := by
  induction S using Finset.induction_on generalizing R_hi with
  | empty => exact ⟨R_hi, hR₀_lt, le_rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert m s hm ih =>
    obtain ⟨R₂, hR₀_lt_R₂, hR₂_le, hs⟩ := ih hR₀_lt (fun n hn => hS n (Finset.mem_insert_of_mem hn))
    obtain ⟨R₁, hR₀_lt_R₁, hR₁_le, hm_lt⟩ :=
      exists_radius_gt_single_lt hR₀_pos hR₀_lt_R₂ (hS m (Finset.mem_insert_self m s))
    refine ⟨R₁, hR₀_lt_R₁, le_trans hR₁_le hR₂_le, fun n hn => ?_⟩
    rcases Finset.mem_insert.mp hn with rfl | hns
    · exact hm_lt
    · calc a n * R₁ ^ n ≤ a n * R₂ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hR₁_le n) zero_le
        _ < B := hs n hns

end RatValHelpers

/-! ### 2. `TendstoZeroAtRadius`, Finite Gauss-Norm Attainment and Polynomial Closure -/

section TendstoZero

variable {K : Type*} [Field K]

/-- A formal power series `f : ℕ → K` tends to zero at radius `R₀` if
`valToRat (v (f k)) * R₀ ^ k → 0` as `k → ∞`. -/
def TendstoZeroAtRadius (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R₀ : WithZero (Multiplicative ℚ)) (f : ℕ → K) : Prop :=
  ∀ ε : WithZero (Multiplicative ℚ), 0 < ε →
    ∃ N : ℕ, ∀ k ≥ N, valToRat (v (f k)) * R₀ ^ k < ε

/-- Any series tending to zero at `R₀` is disk-bounded at `R₀`. -/
theorem tendstoZeroAtRadius_isDiskBounded
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₀ : WithZero (Multiplicative ℚ)} {f : ℕ → K}
    (ht : TendstoZeroAtRadius v R₀ f) :
    IsDiskBounded v R₀ f := by
  obtain ⟨N, hN⟩ := ht 1 zero_lt_one
  let B : WithZero (Multiplicative ℚ) :=
    max 1 ((Finset.range N).sup (fun k => valToRat (v (f k)) * R₀ ^ k))
  refine ⟨B, fun k => ?_⟩
  by_cases hk : k < N
  · exact le_trans (Finset.le_sup (f := fun k => valToRat (v (f k)) * R₀ ^ k)
      (Finset.mem_range.mpr hk)) (le_max_right _ _)
  · exact le_trans (le_of_lt (hN k (by omega))) (le_max_left _ _)

/-- **Finite Attainment of Disk Gauss Norm at the Boundary `R₀`**:
any nonzero series satisfying `TendstoZeroAtRadius v R₀ f` attains `IsDiskGaussMax v R₀`. -/
theorem exists_isDiskGaussMax_of_tendstoZeroAtRadius
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₀ : WithZero (Multiplicative ℚ)} {f : ℕ → K}
    (hR₀_pos : 0 < R₀)
    (ht : TendstoZeroAtRadius v R₀ f)
    (hne : ∃ k₀ : ℕ, f k₀ ≠ 0) :
    ∃ (M : WithZero (Multiplicative ℚ)) (k_min k_max : ℕ),
      IsDiskGaussMax v R₀ f M k_min k_max := by
  classical
  obtain ⟨k₀, hk₀⟩ := hne
  set g : ℕ → WithZero (Multiplicative ℚ) := fun k => valToRat (v (f k)) * R₀ ^ k
  set ε : WithZero (Multiplicative ℚ) := g k₀
  have hε_pos : 0 < ε :=
    mul_pos ((valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hk₀)))
      (pow_pos hR₀_pos k₀)
  obtain ⟨N₀, hN₀⟩ := ht ε hε_pos
  set N : ℕ := max N₀ (k₀ + 1)
  have htail : ∀ k ≥ N, g k < ε := fun k hk => hN₀ k (le_trans (le_max_left _ _) hk)
  set M : WithZero (Multiplicative ℚ) := (Finset.range N).sup g
  have hk₀_mem : k₀ ∈ Finset.range N :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self k₀) (le_max_right _ _))
  have hε_le_M : ε ≤ M := Finset.le_sup (f := g) hk₀_mem
  have hM_pos : 0 < M := lt_of_lt_of_le hε_pos hε_le_M
  have hle_M : ∀ k, g k ≤ M := by
    intro k
    by_cases hk : k < N
    · exact Finset.le_sup (f := g) (Finset.mem_range.mpr hk)
    · exact le_of_lt (lt_of_lt_of_le (htail k (by omega)) hε_le_M)
  obtain ⟨k_att, hk_att_mem, hk_att_eq⟩ :=
    Finset.exists_mem_eq_sup (Finset.range N) ⟨k₀, hk₀_mem⟩ g
  let S : Finset ℕ := (Finset.range N).filter (fun k => g k = M)
  have hS_ne : S.Nonempty := ⟨k_att, Finset.mem_filter.mpr ⟨hk_att_mem, hk_att_eq.symm⟩⟩
  let k_min := S.min' hS_ne
  let k_max := S.max' hS_ne
  have hk_min_mem : k_min ∈ S := Finset.min'_mem S hS_ne
  have hk_max_mem : k_max ∈ S := Finset.max'_mem S hS_ne
  refine ⟨M, k_min, k_max, hM_pos, Finset.min'_le S k_max hk_max_mem, hle_M,
    (Finset.mem_filter.mp hk_min_mem).2, (Finset.mem_filter.mp hk_max_mem).2, ?_, ?_⟩
  · intro k hk
    by_contra hge
    have heq : g k = M := le_antisymm (hle_M k) (not_lt.mp hge)
    have hk_lt_N : k < N := lt_trans hk (Finset.mem_range.mp (Finset.mem_filter.mp hk_min_mem).1)
    have hk_S : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_N, heq⟩
    exact not_le_of_gt hk (Finset.min'_le S k hk_S)
  · intro k hk
    by_contra hge
    have heq : g k = M := le_antisymm (hle_M k) (not_lt.mp hge)
    have hk_lt_N : k < N := by
      by_contra hgeN
      exact ne_of_lt (lt_of_lt_of_le (htail k (by omega)) hε_le_M) heq
    have hk_S : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_N, heq⟩
    exact not_le_of_gt hk (Finset.le_max' S k hk_S)

private lemma valRat_poly_mul_le_one_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {p q : Polynomial K}
    (hp : ∀ m, valToRat (v (p.coeff m)) * ρ ^ m ≤ 1)
    (hq : ∀ m, valToRat (v (q.coeff m)) * ρ ^ m ≤ 1) :
    ∀ k, valToRat (v ((p * q).coeff k)) * ρ ^ k ≤ 1 := by
  intro k
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  refine valRat_finset_sum_mul_le_tc v _ _ (ρ ^ k) 1 fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
  calc (valToRat (v (p.coeff i)) * ρ ^ i) * (valToRat (v (q.coeff (k - i))) * ρ ^ (k - i))
      ≤ 1 * 1 := mul_le_mul' (hp i) (hq (k - i))
    _ = 1 := mul_one 1

private lemma valRat_poly_pow_le_one_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {a : Polynomial K}
    (ha : ∀ m, valToRat (v (a.coeff m)) * ρ ^ m ≤ 1) :
    ∀ n m, valToRat (v ((a ^ n).coeff m)) * ρ ^ m ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with hm
    · subst hm; simp
    · simp
  | succ n ih =>
    intro m
    rw [pow_succ]
    exact valRat_poly_mul_le_one_tc v ih ha m

/-- Tail decay for powers `a ^ n` of a polynomial with `R₀`-Gauss norm `≤ 1` and tail `< ε`. -/
private lemma valRat_poly_pow_tail_lt_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₀ ε : WithZero (Multiplicative ℚ)} (hε : 0 < ε)
    {a : Polynomial K} {N : ℕ}
    (ha_le : ∀ m, valToRat (v (a.coeff m)) * R₀ ^ m ≤ 1)
    (ha_tail : ∀ m ≥ N, valToRat (v (a.coeff m)) * R₀ ^ m < ε) :
    ∀ n m, n * N + 1 ≤ m → valToRat (v ((a ^ n).coeff m)) * R₀ ^ m < ε := by
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right (by omega : m ≠ 0)]
    simpa using hε
  | succ n ih =>
    intro m hm
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a ^ n).coeff i * a.coeff j)]
    refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ m) ε hε fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : R₀ ^ m = R₀ ^ i * R₀ ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le him]
    rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
    by_cases hi1 : n * N + 1 ≤ i
    · calc (valToRat (v ((a ^ n).coeff i)) * R₀ ^ i) * (valToRat (v (a.coeff (m - i))) * R₀ ^ (m - i))
          ≤ (valToRat (v ((a ^ n).coeff i)) * R₀ ^ i) * 1 :=
            mul_le_mul_of_nonneg_left (ha_le (m - i)) zero_le
        _ = valToRat (v ((a ^ n).coeff i)) * R₀ ^ i := mul_one _
        _ < ε := ih i hi1
    · have hmi : N ≤ m - i := by
        have hmul : (n + 1) * N + 1 = n * N + N + 1 := by ring
        omega
      calc (valToRat (v ((a ^ n).coeff i)) * R₀ ^ i) * (valToRat (v (a.coeff (m - i))) * R₀ ^ (m - i))
          ≤ 1 * (valToRat (v (a.coeff (m - i))) * R₀ ^ (m - i)) :=
            mul_le_mul_of_nonneg_right (valRat_poly_pow_le_one_tc v ha_le n i) zero_le
        _ = valToRat (v (a.coeff (m - i))) * R₀ ^ (m - i) := one_mul _
        _ < ε := ha_tail (m - i) hmi

/-- Tail decay for bivariate evaluation `P.eval a` when `P` is `v`-integral of `Y`-degree `≤ D`,
`0 < R₀ < 1`, and `a` has `R₀`-Gauss norm `≤ 1` and tail `< ε`. -/
private lemma valRat_poly_eval_tail_lt_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₀ ε : WithZero (Multiplicative ℚ)} (hR₀_le : R₀ ≤ 1) (hε : 0 < ε)
    {P : Polynomial (Polynomial K)} {a : Polynomial K} {D N L k : ℕ}
    (hP_deg : P.natDegree ≤ D)
    (hP_val : ∀ j m, v ((P.coeff j).coeff m) ≤ 1)
    (ha_le : ∀ m, valToRat (v (a.coeff m)) * R₀ ^ m ≤ 1)
    (ha_tail : ∀ m ≥ N, valToRat (v (a.coeff m)) * R₀ ^ m < ε)
    (hL : R₀ ^ L < ε)
    (hk : D * N + 1 + L ≤ k) :
    valToRat (v ((P.eval a).coeff k)) * R₀ ^ k < ε := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ k) ε hε fun j hj => ?_
  have hj_le : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i m => (P.coeff j).coeff i * (a ^ j).coeff m)]
  refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ k) ε hε fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : R₀ ^ k = R₀ ^ i * R₀ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
  by_cases hiL : L ≤ i
  · have hPi : valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i < ε := by
      calc valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i
          ≤ 1 * R₀ ^ i := mul_le_mul_of_nonneg_right ((valToRat_le_one_iff _).mpr (hP_val j i)) zero_le
        _ = R₀ ^ i := one_mul _
        _ ≤ R₀ ^ L := pow_le_pow_of_le_one zero_le hR₀_le hiL
        _ < ε := hL
    calc (valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i) * (valToRat (v ((a ^ j).coeff (k - i))) * R₀ ^ (k - i))
        ≤ (valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i) * 1 :=
          mul_le_mul_of_nonneg_left (valRat_poly_pow_le_one_tc v ha_le j (k - i)) zero_le
      _ = valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i := mul_one _
      _ < ε := hPi
  · have hjN : j * N ≤ D * N := Nat.mul_le_mul_right N hj_le
    have hki : j * N + 1 ≤ k - i := by omega
    have hPi_le : valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i ≤ 1 := by
      calc valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i
          ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hP_val j i)) (pow_le_one' hR₀_le i)
        _ = 1 := mul_one 1
    calc (valToRat (v ((P.coeff j).coeff i)) * R₀ ^ i) * (valToRat (v ((a ^ j).coeff (k - i))) * R₀ ^ (k - i))
        ≤ 1 * (valToRat (v ((a ^ j).coeff (k - i))) * R₀ ^ (k - i)) :=
          mul_le_mul_of_nonneg_right hPi_le zero_le
      _ = valToRat (v ((a ^ j).coeff (k - i))) * R₀ ^ (k - i) := one_mul _
      _ < ε := valRat_poly_pow_tail_lt_tc v hε ha_le ha_tail j (k - i) hki

/-- Closure of `TendstoZeroAtRadius` under `seriesBezoutCofactor` for `0 < R₀ < 1`. -/
theorem tendstoZeroAtRadius_seriesBezoutCofactor
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy_le : ∀ k, valToRat (v (y k)) * R₀ ^ k ≤ 1)
    (ht : TendstoZeroAtRadius v R₀ y) :
    TendstoZeroAtRadius v R₀ (seriesBezoutCofactor c y d) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one_tc hR₀_pos hR₀_lt hε
  refine ⟨(d - 1) * N + 1 + L, fun k hk => ?_⟩
  unfold seriesBezoutCofactor
  split_ifs with hd
  · set G := bivTrunc c (k + 1) d
    have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (k + 1) d
    have hGD_val : ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := val_deriv_biv_le_one_tc v hG_val
    have hV_val := val_sylvesterBezoutV_le_one v (m := d) (n := d - 1) (by omega) hG_val hGD_val
    have hV_deg := sylvesterBezoutV_natDegree_le G G.derivative d (d - 1) (by omega)
    have ha_le : ∀ m, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * R₀ ^ m ≤ 1 := by
      intro m; rw [seqTrunc_coeff]; split_ifs
      · exact hy_le m
      · simp
    have ha_tail : ∀ m ≥ N, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * R₀ ^ m < ε := by
      intro m hm; rw [seqTrunc_coeff]; split_ifs
      · exact hN m hm
      · simpa using hε
    exact valRat_poly_eval_tail_lt_tc v (le_of_lt hR₀_lt) hε hV_deg hV_val ha_le ha_tail
      (hL L le_rfl) hk
  · simpa using hε

/-- Closure of `TendstoZeroAtRadius` under `seriesDerivEval` for `0 < R₀ < 1`. -/
theorem tendstoZeroAtRadius_seriesDerivEval
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy_le : ∀ k, valToRat (v (y k)) * R₀ ^ k ≤ 1)
    (ht : TendstoZeroAtRadius v R₀ y) :
    TendstoZeroAtRadius v R₀ (seriesDerivEval c y d) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one_tc hR₀_pos hR₀_lt hε
  refine ⟨(d - 1) * N + 1 + L, fun k hk => ?_⟩
  unfold seriesDerivEval
  set G := bivTrunc c (k + 1) d
  have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (k + 1) d
  have hGD_val : ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := val_deriv_biv_le_one_tc v hG_val
  have hGD_deg : G.derivative.natDegree ≤ d - 1 :=
    le_trans (Polynomial.natDegree_derivative_le G) (Nat.sub_le_sub_right (bivTrunc_natDegree_le c (k + 1) d) 1)
  have ha_le : ∀ m, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * R₀ ^ m ≤ 1 := by
    intro m; rw [seqTrunc_coeff]; split_ifs
    · exact hy_le m
    · simp
  have ha_tail : ∀ m ≥ N, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * R₀ ^ m < ε := by
    intro m hm; rw [seqTrunc_coeff]; split_ifs
    · exact hN m hm
    · simpa using hε
  exact valRat_poly_eval_tail_lt_tc v (le_of_lt hR₀_lt) hε hGD_deg hGD_val ha_le ha_tail
    (hL L le_rfl) hk

end TendstoZero

/-! ### 3. Strict Singleton Disk Gauss Maximizer AT the Boundary `0 < R₀ < 1` -/

section BoundaryStrictMax

variable {K : Type*} [Field K]

/-- **Strict Singleton Disk Gauss Maximizer AT the Boundary `R₀`**:
if `0 < R₀ < 1`, `y` is disk-bounded on `(0, R₀)`, `IsUnitLeading v (seriesDiscCoeff c d) ν`, and
`TendstoZeroAtRadius v R₀ y`, then `f = seriesDerivEval c y d` attains a strict singleton
`IsDiskGaussMax v R₀ f (valToRat (v (f μ)) * R₀ ^ μ) μ μ` AT `R₀` itself. -/
theorem seriesDerivEval_strict_diskGaussMax_at_boundary
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y)
    (ht : TendstoZeroAtRadius v R₀ y) :
    ∃ μ ≤ ν,
      seriesDerivEval c y d μ ≠ 0 ∧
      (∀ k < μ, seriesDerivEval c y d k = 0) ∧
      IsDiskGaussMax v R₀ (seriesDerivEval c y d)
        (valToRat (v (seriesDerivEval c y d μ)) * R₀ ^ μ) μ μ := by
  let b := seriesBezoutCofactor c y d
  let f := seriesDerivEval c y d
  obtain ⟨μ, hμ_le, hfμ, hf_lt, _, hbd_f, _⟩ :=
    seriesDerivEval_diskGaussMax_of_open_disk v hd hR₀_pos (le_of_lt hR₀_lt)
      hc_mon hc_val hΔ_ul hroot hopen
  have hy_le : ∀ k, valToRat (v (y k)) * R₀ ^ k ≤ 1 :=
    series_open_disk_radius_implies_sharp_bound v hd hc_mon hc_val hroot hR₀_pos
      (le_of_lt hR₀_lt) hopen
  have ht_b : TendstoZeroAtRadius v R₀ b :=
    tendstoZeroAtRadius_seriesBezoutCofactor v hR₀_pos hR₀_lt hc_val hy_le ht
  have ht_f : TendstoZeroAtRadius v R₀ f :=
    tendstoZeroAtRadius_seriesDerivEval v hR₀_pos hR₀_lt hc_val hy_le ht
  have hmul : ∀ k, cauchyMul b f k = seriesDiscCoeff c d k :=
    cauchyMul_seriesBezoutCofactor_seriesDerivEval hd hroot
  have hb_ne : ∃ k, b k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : cauchyMul b f ν = 0 := by
      unfold cauchyMul
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    rw [hmul ν] at h0
    exact hΔ_ul.1 h0
  obtain ⟨M_b, a_b, b_b, hmax_b⟩ :=
    exists_isDiskGaussMax_of_tendstoZeroAtRadius v hR₀_pos ht_b hb_ne
  obtain ⟨M_f, a_f, b_f, hmax_f⟩ :=
    exists_isDiskGaussMax_of_tendstoZeroAtRadius v hR₀_pos ht_f ⟨μ, hfμ⟩
  have hmax_mul := isDiskGaussMax_cauchyMul v hR₀_pos hmax_b hmax_f
  have hmax_Δ : IsDiskGaussMax v R₀ (cauchyMul b f)
      (valToRat (v (seriesDiscCoeff c d ν)) * R₀ ^ ν) ν ν := by
    have hfun : cauchyMul b f = seriesDiscCoeff c d := funext hmul
    rw [hfun]
    exact isDiskGaussMax_of_isUnitLeading v hΔ_ul hR₀_pos hR₀_lt
  obtain ⟨_, ha_eq, hb_eq⟩ := isDiskGaussMax_unique hmax_mul hmax_Δ
  have hab_f : a_f = b_f := by have := hmax_b.2.1; have := hmax_f.2.1; omega
  subst hab_f
  have hMf_eq : M_f = valToRat (v (f μ)) * R₀ ^ μ :=
    le_antisymm (hmax_f.2.2.2.1 ▸ hbd_f a_f) (hmax_f.2.2.1 μ)
  have hμ_eq : a_f = μ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hmax_f.2.2.2.2.2.2 μ hlt) hMf_eq.symm
    · exact ne_of_lt (hmax_f.2.2.2.2.2.1 μ hgt) hMf_eq.symm
  rw [hμ_eq, hMf_eq] at hmax_f
  exact ⟨μ, hμ_le, hfμ, hf_lt, hmax_f⟩

end BoundaryStrictMax

/-! ### 4. Analytic Continuation Beyond `R₀ < 1` via Hasse–Taylor Recurrence -/

section TateContinuation

variable {K : Type*} [Field K]

/-- Difference bound for bivariate evaluation: if `P` is `v`-integral, `R₀ ≤ 1`,
`a, b` have `R₀`-Gauss norm `≤ 1`, and `a - b` has `R₀`-Gauss norm `< ε`, then
`P.eval a - P.eval b` has `R₀`-Gauss norm `< ε`. -/
private lemma valRat_poly_eval_sub_lt_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₀ ε : WithZero (Multiplicative ℚ)} (hR₀_le : R₀ ≤ 1) (hε : 0 < ε)
    {P : Polynomial (Polynomial K)} {a b : Polynomial K}
    (hP_val : ∀ j m, v ((P.coeff j).coeff m) ≤ 1)
    (ha_le : ∀ m, valToRat (v (a.coeff m)) * R₀ ^ m ≤ 1)
    (hb_le : ∀ m, valToRat (v (b.coeff m)) * R₀ ^ m ≤ 1)
    (hsub : ∀ m, valToRat (v ((a - b).coeff m)) * R₀ ^ m < ε) :
    ∀ k, valToRat (v ((P.eval a - P.eval b).coeff k)) * R₀ ^ k < ε := by
  have hmul_lt : ∀ {p q : Polynomial K},
      (∀ m, valToRat (v (p.coeff m)) * R₀ ^ m ≤ 1) →
      (∀ m, valToRat (v (q.coeff m)) * R₀ ^ m < ε) →
      ∀ k, valToRat (v ((p * q).coeff k)) * R₀ ^ k < ε := by
    intro p q hp hq k
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
    refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ k) ε hε fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : R₀ ^ k = R₀ ^ i * R₀ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
    rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
    calc (valToRat (v (p.coeff i)) * R₀ ^ i) * (valToRat (v (q.coeff (k - i))) * R₀ ^ (k - i))
        ≤ 1 * (valToRat (v (q.coeff (k - i))) * R₀ ^ (k - i)) :=
          mul_le_mul_of_nonneg_right (hp i) zero_le
      _ = valToRat (v (q.coeff (k - i))) * R₀ ^ (k - i) := one_mul _
      _ < ε := hq (k - i)
  have hpow_sub : ∀ j k, valToRat (v ((a ^ j - b ^ j).coeff k)) * R₀ ^ k < ε := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [pow_zero, sub_self, Polynomial.coeff_zero, map_zero, zero_mul]
      exact hε
    | succ j ih =>
      intro k
      have hid : a ^ (j + 1) - b ^ (j + 1) = a ^ j * (a - b) + (a ^ j - b ^ j) * b := by ring
      rw [hid, Polynomial.coeff_add]
      have h1 : valToRat (v ((a ^ j * (a - b)).coeff k)) * R₀ ^ k < ε :=
        hmul_lt (valRat_poly_pow_le_one_tc v ha_le j) hsub k
      have h2 : valToRat (v (((a ^ j - b ^ j) * b).coeff k)) * R₀ ^ k < ε := by
        rw [mul_comm (a ^ j - b ^ j) b]
        exact hmul_lt hb_le ih k
      have hadd : valRat v ((a ^ j * (a - b)).coeff k + ((a ^ j - b ^ j) * b).coeff k) ≤
          max (valRat v ((a ^ j * (a - b)).coeff k)) (valRat v (((a ^ j - b ^ j) * b).coeff k)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v ((a ^ j * (a - b)).coeff k))
          (valRat v (((a ^ j - b ^ j) * b).coeff k)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) h2
      · rw [max_eq_left hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) h1
  intro k
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib,
    Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ k) ε hε fun j _ => ?_
  rw [← mul_sub]
  refine hmul_lt (fun m => ?_) (hpow_sub j) k
  calc valToRat (v ((P.coeff j).coeff m)) * R₀ ^ m
      ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hP_val j m)) (pow_le_one' hR₀_le m)
    _ = 1 := mul_one 1

/-- Degree-cutoff tail bound for `P.eval a` when `P` is `v`-integral of `Y`-degree `≤ d`,
`a` has `T`-degree `< N` and `R₁`-Gauss norm `≤ 1`, and `R₁ ≤ 1`:
for all `n ≥ d * N`, `valToRat (v ((P.eval a).coeff n)) * R₁ ^ n ≤ R₁ ^ (n - d * N)`. -/
private lemma valRat_poly_eval_deg_cutoff_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₁ : WithZero (Multiplicative ℚ)} (hR₁_le : R₁ ≤ 1)
    {P : Polynomial (Polynomial K)} {a : Polynomial K} {d N n : ℕ}
    (hP_deg : P.natDegree ≤ d)
    (hP_val : ∀ j m, v ((P.coeff j).coeff m) ≤ 1)
    (ha_deg : ∀ m ≥ N, a.coeff m = 0)
    (ha_le : ∀ m, valToRat (v (a.coeff m)) * R₁ ^ m ≤ 1)
    (hn : d * N ≤ n) :
    valToRat (v ((P.eval a).coeff n)) * R₁ ^ n ≤ R₁ ^ (n - d * N) := by
  have ha_pow_zero : ∀ j m, j * N ≤ m → m ≠ 0 → (a ^ j).coeff m = 0 := by
    intro j
    induction j with
    | zero =>
      intro m _ hm0
      rw [pow_zero, Polynomial.coeff_one, ite_eq_right hm0]
    | succ j ih =>
      intro m hm hm0
      rw [pow_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : N ≤ x.2
      · rw [ha_deg x.2 hx2, mul_zero]
      · have hx1 : j * N ≤ x.1 := by
          have : (j + 1) * N = j * N + N := by ring
          omega
        by_cases hx10 : x.1 = 0
        · have hjN0 : j * N = 0 := by omega
          have hN0 : N = 0 ∨ j = 0 := by
            rcases Nat.mul_eq_zero.mp hjN0 with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
          rcases hN0 with rfl | rfl
          · omega
          · rw [pow_zero]
            have : x.2 = m := by omega
            have : N ≤ x.2 := by omega
            omega
        · rw [ih x.1 hx1 hx10, zero_mul]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_le_tc v _ _ (R₁ ^ n) (R₁ ^ (n - d * N)) fun j hj => ?_
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i m => (P.coeff j).coeff i * (a ^ j).coeff m)]
  refine valRat_finset_sum_mul_le_tc v _ _ (R₁ ^ n) (R₁ ^ (n - d * N)) fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi_ge : n - d * N ≤ i
  · have hpow : R₁ ^ n = R₁ ^ i * R₁ ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
    rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
    calc (valToRat (v ((P.coeff j).coeff i)) * R₁ ^ i) *
            (valToRat (v ((a ^ j).coeff (n - i))) * R₁ ^ (n - i))
        ≤ (1 * R₁ ^ i) * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_right ((valToRat_le_one_iff _).mpr (hP_val j i)) zero_le)
            (valRat_poly_pow_le_one_tc v ha_le j (n - i))
      _ = R₁ ^ i := by rw [one_mul, mul_one]
      _ ≤ R₁ ^ (n - d * N) := pow_le_pow_of_le_one zero_le hR₁_le hi_ge
  · have hni_gt : d * N < n - i := by omega
    have hjN_le : j * N ≤ d * N := Nat.mul_le_mul_right N hj_le
    have hzero : (a ^ j).coeff (n - i) = 0 := ha_pow_zero j (n - i) (by omega) (by omega)
    rw [hzero, mul_zero, map_zero, map_zero, zero_mul]
    exact zero_le

/-- Stability of `(bivTrunc c M d).eval P` coefficients for `n < M`. -/
private lemma bivTrunc_eval_coeff_indep_tc
    (c : ℕ → ℕ → K) (P : Polynomial K) {d M n : ℕ} (hnM : n < M) :
    ((bivTrunc c M d).eval P).coeff n = ((bivTrunc c (n + 1) d).eval P).coeff n := by
  have hdvd : (Polynomial.X : Polynomial K) ^ (n + 1) ∣
      (bivTrunc c M d).eval P - (bivTrunc c (n + 1) d).eval P := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c M d)),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bivTrunc_natDegree_le c (n + 1) d)),
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j hj => ?_
    rw [← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ite_eq_left ⟨hj_le, by omega⟩, ite_eq_left ⟨hj_le, hi⟩, sub_self]
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- Stability of `(bivTrunc c M d).derivative.eval P` coefficients for `n < M`. -/
private lemma bivTrunc_deriv_eval_coeff_indep_tc
    (c : ℕ → ℕ → K) (P : Polynomial K) {d M n : ℕ} (hnM : n < M) :
    ((bivTrunc c M d).derivative.eval P).coeff n =
      ((bivTrunc c (n + 1) d).derivative.eval P).coeff n := by
  have hdvd : (Polynomial.X : Polynomial K) ^ (n + 1) ∣
      (bivTrunc c M d).derivative.eval P - (bivTrunc c (n + 1) d).derivative.eval P := by
    have hdeg1 : (bivTrunc c M d).derivative.natDegree ≤ d :=
      le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) (bivTrunc_natDegree_le c M d))
    have hdeg2 : (bivTrunc c (n + 1) d).derivative.natDegree ≤ d :=
      le_trans (Polynomial.natDegree_derivative_le _) (le_trans (Nat.sub_le _ _) (bivTrunc_natDegree_le c (n + 1) d))
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg1),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg2),
      ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← sub_mul]
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [Polynomial.coeff_sub, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have hcast : ((j : Polynomial K) + 1) = Polynomial.C ((j + 1 : ℕ) : K) := by
      rw [Polynomial.C_eq_natCast, Nat.cast_succ]
    rw [hcast, mul_comm _ (Polynomial.C _), mul_comm _ (Polynomial.C _),
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← mul_sub,
      bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    by_cases hj1 : j + 1 ≤ d
    · rw [ite_eq_left ⟨hj1, by omega⟩, ite_eq_left ⟨hj1, hi⟩, sub_self, mul_zero]
    · rw [ite_eq_right (fun h => hj1 h.1), ite_eq_right (fun h => hj1 h.1), sub_self, mul_zero]
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) n (Nat.lt_succ_self n)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- For `μ ≥ 1`, under single-cluster strict contraction (`∀ k, valToRat (v (y k)) * R₀ ^ k < 1`)
and `0 < R₀ < 1`, we have `valToRat (v (seriesDerivEval c y d μ)) * R₀ ^ μ < 1` strictly. -/
private lemma deriv_leading_lt_one_of_pos_mu
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d μ : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hR₀_lt : R₀ < 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy_lt : ∀ k, valToRat (v (y k)) * R₀ ^ k < 1)
    (hμ_pos : 1 ≤ μ) :
    valToRat (v (seriesDerivEval c y d μ)) * R₀ ^ μ < 1 := by
  unfold seriesDerivEval
  set G := bivTrunc c (μ + 1) d
  set a := seqTrunc y (μ + 1)
  have ha_le : ∀ m, valToRat (v (a.coeff m)) * R₀ ^ m ≤ 1 := by
    intro m; rw [seqTrunc_coeff]; split_ifs
    · exact le_of_lt (hy_lt m)
    · simp
  have ha_lt : ∀ m, valToRat (v (a.coeff m)) * R₀ ^ m < 1 := by
    intro m; rw [seqTrunc_coeff]; split_ifs
    · exact hy_lt m
    · simp
  have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (μ + 1) d
  have hGD_val : ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := val_deriv_biv_le_one_tc v hG_val
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ μ) 1 zero_lt_one fun j _ => ?_
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i m => (G.derivative.coeff j).coeff i * (a ^ j).coeff m)]
  refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ μ) 1 zero_lt_one fun i hi => ?_
  have hiμ : i ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : R₀ ^ μ = R₀ ^ i * R₀ ^ (μ - i) := by rw [← pow_add, Nat.add_sub_of_le hiμ]
  rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
  cases j with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    by_cases hμi : μ - i = 0
    · have hi_eq : i = μ := by omega
      subst i
      simp only [Nat.sub_self, ↓reduceIte, map_one, pow_zero, mul_one]
      have hR₀μ_lt : R₀ ^ μ < 1 := by
        have : μ = (μ - 1) + 1 := by omega
        rw [this, pow_succ]
        calc R₀ ^ (μ - 1) * R₀ ≤ 1 * R₀ :=
              mul_le_mul_of_nonneg_right (pow_le_one' (le_of_lt hR₀_lt) _) zero_le
          _ = R₀ := one_mul _
          _ < 1 := hR₀_lt
      calc valToRat (v ((G.derivative.coeff 0).coeff μ)) * R₀ ^ μ
          ≤ 1 * R₀ ^ μ := mul_le_mul_of_nonneg_right ((valToRat_le_one_iff _).mpr (hGD_val 0 μ)) zero_le
        _ = R₀ ^ μ := one_mul _
        _ < 1 := hR₀μ_lt
    · rw [ite_eq_right hμi]; simp
  | succ j =>
    have hPi_le : valToRat (v ((G.derivative.coeff (j + 1)).coeff i)) * R₀ ^ i ≤ 1 := by
      calc valToRat (v ((G.derivative.coeff (j + 1)).coeff i)) * R₀ ^ i
          ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hGD_val (j + 1) i))
            (pow_le_one' (le_of_lt hR₀_lt) i)
        _ = 1 := mul_one 1
    have hapow_lt : valToRat (v ((a ^ (j + 1)).coeff (μ - i))) * R₀ ^ (μ - i) < 1 := by
      rw [pow_succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => (a ^ j).coeff r * a.coeff s)]
      refine valRat_finset_sum_mul_lt_tc v _ _ (R₀ ^ (μ - i)) 1 zero_lt_one fun r hr => ?_
      have hrle : r ≤ μ - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow2 : R₀ ^ (μ - i) = R₀ ^ r * R₀ ^ (μ - i - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrle]
      rw [map_mul, map_mul, hpow2, mul_mul_mul_comm]
      calc (valToRat (v ((a ^ j).coeff r)) * R₀ ^ r) *
              (valToRat (v (a.coeff (μ - i - r))) * R₀ ^ (μ - i - r))
          ≤ 1 * (valToRat (v (a.coeff (μ - i - r))) * R₀ ^ (μ - i - r)) :=
            mul_le_mul_of_nonneg_right (valRat_poly_pow_le_one_tc v ha_le j r) zero_le
        _ = valToRat (v (a.coeff (μ - i - r))) * R₀ ^ (μ - i - r) := one_mul _
        _ < 1 := ha_lt (μ - i - r)
    calc (valToRat (v ((G.derivative.coeff (j + 1)).coeff i)) * R₀ ^ i) *
            (valToRat (v ((a ^ (j + 1)).coeff (μ - i))) * R₀ ^ (μ - i))
        ≤ 1 * (valToRat (v ((a ^ (j + 1)).coeff (μ - i))) * R₀ ^ (μ - i)) :=
          mul_le_mul_of_nonneg_right hPi_le zero_le
      _ = valToRat (v ((a ^ (j + 1)).coeff (μ - i))) * R₀ ^ (μ - i) := one_mul _
      _ < 1 := hapow_lt

/-- Tail power bound for `(X ^ N * Z) ^ m` inside the strong induction step:
if `∀ i < k, valToRat (v (Z.coeff i)) * R₁ ^ (N + i) < r₁`, then for every `m ≥ 1` and every
`n` with `n < m * N + k`, `valToRat (v (((X ^ N * Z) ^ m).coeff n)) * R₁ ^ n < r₁ ^ m`. -/
private lemma valRat_X_pow_mul_tail_pow_lt_tc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {R₁ r₁ : WithZero (Multiplicative ℚ)} (hr₁_pos : 0 < r₁)
    {Z : Polynomial K} {N k : ℕ}
    (hZ : ∀ i < k, valToRat (v (Z.coeff i)) * R₁ ^ (N + i) < r₁) :
    ∀ m ≥ 1, ∀ n, n < m * N + k →
      valToRat (v (((Polynomial.X ^ N * Z) ^ m).coeff n)) * R₁ ^ n < r₁ ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro n hn
    cases m with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hNn
      · have hlt : n - N < k := by omega
        have hsum : N + (n - N) = n := Nat.add_sub_of_le hNn
        have h := hZ (n - N) hlt
        rwa [hsum] at h
      · simpa using hr₁_pos
    | succ m =>
      rw [pow_succ, Polynomial.coeff_mul]
      refine valRat_finset_sum_mul_lt_tc v _ _ (R₁ ^ n) (r₁ ^ (m + 1 + 1))
        (pow_pos hr₁_pos (m + 1 + 1)) fun x hx => ?_
      have hsum_x : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
      have hpow : R₁ ^ n = R₁ ^ x.1 * R₁ ^ x.2 := by rw [← pow_add, hsum_x]
      rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
      by_cases ha_ge : (m + 1) * N ≤ x.1
      · by_cases hb_ge : N ≤ x.2
        · have hN2 : (m + 1 + 1) * N = (m + 1) * N + N := by ring
          have ha_lt : x.1 < (m + 1) * N + k := by omega
          have hb_lt : x.2 - N < k := by omega
          have h1 : valToRat (v (((Polynomial.X ^ N * Z) ^ (m + 1)).coeff x.1)) * R₁ ^ x.1 <
              r₁ ^ (m + 1) := ih (by omega) x.1 ha_lt
          have h2 : valToRat (v ((Polynomial.X ^ N * Z).coeff x.2)) * R₁ ^ x.2 < r₁ := by
            rw [Polynomial.coeff_X_pow_mul', ite_eq_left hb_ge]
            have hsum : N + (x.2 - N) = x.2 := Nat.add_sub_of_le hb_ge
            have h := hZ (x.2 - N) hb_lt
            rwa [hsum] at h
          rw [pow_succ r₁ (m + 1)]
          calc (valToRat (v (((Polynomial.X ^ N * Z) ^ (m + 1)).coeff x.1)) * R₁ ^ x.1) *
                  (valToRat (v ((Polynomial.X ^ N * Z).coeff x.2)) * R₁ ^ x.2)
              ≤ r₁ ^ (m + 1) * (valToRat (v ((Polynomial.X ^ N * Z).coeff x.2)) * R₁ ^ x.2) :=
                mul_le_mul_of_nonneg_right (le_of_lt h1) zero_le
            _ < r₁ ^ (m + 1) * r₁ := (mul_lt_mul_iff_right₀ (pow_pos hr₁_pos (m + 1))).mpr h2
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_right hb_ge]
          simpa using pow_pos hr₁_pos (m + 2)
      · have hzero : ((Polynomial.X ^ N * Z) ^ (m + 1)).coeff x.1 = 0 := by
          rw [mul_pow, ← pow_mul, mul_comm N (m + 1), Polynomial.coeff_X_pow_mul', ite_eq_right ha_ge]
        rw [hzero]
        simpa using pow_pos hr₁_pos (m + 2)

/-- **General-Degree Tate Analytic Continuation Beyond `TendstoZeroAtRadius` Boundaries**:
for any `d ≥ 1`, any `ν : ℕ`, any `0 < R₀ < 1`, any monic `v`-integral single-cluster series `c`
(`∀ j < d, v (c j 0) < 1`) with `IsUnitLeading v (seriesDiscCoeff c d) ν`, and any formal root `y`
that is disk-bounded on `(0, R₀)` and satisfies `TendstoZeroAtRadius v R₀ y`, there exists `R₁`
with `R₀ < R₁ < 1` such that `IsDiskBounded v R₁ y` (in fact `∀ n, valToRat (v (y n)) * R₁ ^ n ≤ 1`). -/
theorem series_tate_continuation_of_tendsto_zero
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hlt0 : ∀ j < d, v (c j 0) < 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y)
    (ht : TendstoZeroAtRadius v R₀ y) :
    ∃ R₁ : WithZero (Multiplicative ℚ), R₀ < R₁ ∧ R₁ < 1 ∧ IsDiskBounded v R₁ y := by
  -- Step 1: Strict uniform contraction `< 1` for `y` at `R₀`.
  obtain ⟨hθ_lt, hcontr⟩ :=
    single_cluster_open_disk_strict_contraction v hd hR₀_pos hR₀_lt hc_mon hc_val hlt0 hroot hopen
  have hy_lt_R₀ : ∀ k, valToRat (v (y k)) * R₀ ^ k < 1 := by
    intro k
    by_contra hge
    push Not at hge
    have hpow : (1 : WithZero (Multiplicative ℚ)) ≤ (valToRat (v (y k)) * R₀ ^ k) ^ d := by
      simpa using pow_le_pow_left' hge d
    exact not_lt_of_ge (le_trans hpow (hcontr k)) hθ_lt
  have hy_le_R₀ : ∀ k, valToRat (v (y k)) * R₀ ^ k ≤ 1 := fun k => le_of_lt (hy_lt_R₀ k)
  -- Step 2: Strict singleton disk Gauss maximizer of `f = seriesDerivEval c y d` AT `R₀`.
  let f := seriesDerivEval c y d
  obtain ⟨μ, _hμ_le, hfμ, hf_lt, hmax_f⟩ :=
    seriesDerivEval_strict_diskGaussMax_at_boundary v hd hR₀_pos hR₀_lt
      hc_mon hc_val hΔ_ul hroot hopen ht
  set r₀ : WithZero (Multiplicative ℚ) := valToRat (v (f μ)) * R₀ ^ μ
  have hr₀_pos : 0 < r₀ := hmax_f.1
  have hr₀_le : r₀ ≤ 1 := diskGauss_seriesDerivEval_le_one v (le_of_lt hR₀_lt) hc_val hy_le_R₀ μ
  -- Step 3: Choose `N > μ` with `∀ k ≥ N, valToRat (v (y k)) * R₀ ^ k < r₀ ^ 2`.
  obtain ⟨N₀, hN₀⟩ := ht (r₀ ^ 2) (pow_pos hr₀_pos 2)
  set N : ℕ := max N₀ (μ + 1)
  have hμ_lt_N : μ < N := lt_of_lt_of_le (Nat.lt_succ_self μ) (le_max_right _ _)
  have hy_tail : ∀ k ≥ N, valToRat (v (y k)) * R₀ ^ k < r₀ ^ 2 :=
    fun k hk => hN₀ k (le_trans (le_max_left _ _) hk)
  set P : Polynomial K := seqTrunc y N
  -- Step 4: Define `gP n` and `gDP n` (coefficients of `G(P)` and `G_Y(P)`).
  let gP : ℕ → K := fun n => ((bivTrunc c (n + 1) d).eval P).coeff n
  let gDP : ℕ → K := fun n => ((bivTrunc c (n + 1) d).derivative.eval P).coeff n
  have hP_le_R₀ : ∀ m, valToRat (v (P.coeff m)) * R₀ ^ m ≤ 1 := by
    intro m; rw [seqTrunc_coeff]; split_ifs
    · exact hy_le_R₀ m
    · simp
  -- Step 4a: At `R₀`, `∀ n, valToRat (v (gP n)) * R₀ ^ n < r₀ ^ 2`.
  have hgP_R₀ : ∀ n, valToRat (v (gP n)) * R₀ ^ n < r₀ ^ 2 := by
    intro n
    have hroot_n : ((bivTrunc c (n + 1) d).eval (seqTrunc y (n + 1))).coeff n = 0 :=
      (Polynomial.X_pow_dvd_iff.mp (hroot (n + 1))) n (Nat.lt_succ_self n)
    by_cases hnN : n < N
    · have hdvd_P : (Polynomial.X : Polynomial K) ^ (n + 1) ∣ P - seqTrunc y (n + 1) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro m hm
        rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
          ite_eq_left (by omega : m < N), ite_eq_left hm, sub_self]
      have hdvd_eval : (Polynomial.X : Polynomial K) ^ (n + 1) ∣
          (bivTrunc c (n + 1) d).eval P - (bivTrunc c (n + 1) d).eval (seqTrunc y (n + 1)) :=
        dvd_trans hdvd_P (Polynomial.sub_dvd_eval_sub P (seqTrunc y (n + 1)) (bivTrunc c (n + 1) d))
      have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd_eval) n (Nat.lt_succ_self n)
      rw [Polynomial.coeff_sub, hroot_n, sub_zero] at h0
      change valToRat (v (((bivTrunc c (n + 1) d).eval P).coeff n)) * R₀ ^ n < r₀ ^ 2
      rw [h0]
      simpa using pow_pos hr₀_pos 2
    · have hsub_eq : gP n =
          ((bivTrunc c (n + 1) d).eval P - (bivTrunc c (n + 1) d).eval (seqTrunc y (n + 1))).coeff n := by
        rw [Polynomial.coeff_sub, hroot_n, sub_zero]
      rw [hsub_eq]
      have hseq_le : ∀ m, valToRat (v ((seqTrunc y (n + 1)).coeff m)) * R₀ ^ m ≤ 1 := by
        intro m; rw [seqTrunc_coeff]; split_ifs
        · exact hy_le_R₀ m
        · simp
      have hdiff_lt : ∀ m, valToRat (v ((P - seqTrunc y (n + 1)).coeff m)) * R₀ ^ m < r₀ ^ 2 := by
        intro m
        rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
        by_cases hmN : m < N
        · rw [ite_eq_left hmN, ite_eq_left (by omega : m < n + 1), sub_self]
          simpa using pow_pos hr₀_pos 2
        · by_cases hmn : m < n + 1
          · rw [ite_eq_right hmN, ite_eq_left hmn, zero_sub, Valuation.map_neg]
            exact hy_tail m (by omega)
          · rw [ite_eq_right hmN, ite_eq_right hmn, sub_self]
            simpa using pow_pos hr₀_pos 2
      exact valRat_poly_eval_sub_lt_tc v (le_of_lt hR₀_lt) (pow_pos hr₀_pos 2)
        (bivTrunc_val_le_one v hc_val (n + 1) d) hP_le_R₀ hseq_le hdiff_lt n
  -- Step 4b: At `R₀`, `∀ n > μ, valToRat (v (gDP n)) * R₀ ^ n < r₀`.
  have hgDP_R₀ : ∀ n, μ < n → valToRat (v (gDP n)) * R₀ ^ n < r₀ := by
    intro n hn
    by_cases hnN : n < N
    · have heq : gDP n = f n := by
        dsimp only [gDP]
        rw [← bivTrunc_deriv_eval_coeff_indep_tc c P hnN]
        exact bivTrunc_deriv_eval_seqTrunc_coeff_eq_seriesDerivEval c y hnN le_rfl
      rw [heq]
      exact hmax_f.2.2.2.2.2.2 n hn
    · have hGD_val : ∀ j m, v (((bivTrunc c (n + 1) d).derivative.coeff j).coeff m) ≤ 1 :=
        val_deriv_biv_le_one_tc v (bivTrunc_val_le_one v hc_val (n + 1) d)
      have hseq_le : ∀ m, valToRat (v ((seqTrunc y (n + 1)).coeff m)) * R₀ ^ m ≤ 1 := by
        intro m; rw [seqTrunc_coeff]; split_ifs
        · exact hy_le_R₀ m
        · simp
      have hdiff_lt : ∀ m, valToRat (v ((P - seqTrunc y (n + 1)).coeff m)) * R₀ ^ m < r₀ ^ 2 := by
        intro m
        rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
        by_cases hmN : m < N
        · rw [ite_eq_left hmN, ite_eq_left (by omega : m < n + 1), sub_self]
          simpa using pow_pos hr₀_pos 2
        · by_cases hmn : m < n + 1
          · rw [ite_eq_right hmN, ite_eq_left hmn, zero_sub, Valuation.map_neg]
            exact hy_tail m (by omega)
          · rw [ite_eq_right hmN, ite_eq_right hmn, sub_self]
            simpa using pow_pos hr₀_pos 2
      have hsub_lt : valToRat (v (gDP n - f n)) * R₀ ^ n < r₀ := by
        have hsub_eq : gDP n - f n =
            ((bivTrunc c (n + 1) d).derivative.eval P -
              (bivTrunc c (n + 1) d).derivative.eval (seqTrunc y (n + 1))).coeff n := by
          rw [Polynomial.coeff_sub]; rfl
        rw [hsub_eq]
        have h1 := valRat_poly_eval_sub_lt_tc v (le_of_lt hR₀_lt) (pow_pos hr₀_pos 2)
          hGD_val hP_le_R₀ hseq_le hdiff_lt n
        have hr02_le : r₀ ^ 2 ≤ r₀ := by
          rw [sq]
          calc r₀ * r₀ ≤ r₀ * 1 := mul_le_mul_of_nonneg_left hr₀_le zero_le
            _ = r₀ := mul_one r₀
        exact lt_of_lt_of_le h1 hr02_le
      have hf_lt_r0 : valToRat (v (f n)) * R₀ ^ n < r₀ := hmax_f.2.2.2.2.2.2 n hn
      have hdecomp : gDP n = (gDP n - f n) + f n := by ring
      rw [hdecomp]
      have hadd : valRat v ((gDP n - f n) + f n) ≤ max (valRat v (gDP n - f n)) (valRat v (f n)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (gDP n - f n)) (valRat v (f n)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) hf_lt_r0
      · rw [max_eq_left hle] at hadd
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) hsub_lt
  -- Step 5: Choose `R_hi ∈ (R₀, 1)` so `‖P‖_{R_hi} ≤ 1` and `|f μ| R_hi ^ μ ≤ 1`.
  obtain ⟨R_mid, hR₀_lt_mid, hmid_lt_one⟩ := exists_between_rat_tc hR₀_pos hR₀_lt
  obtain ⟨R_hi0, hR₀_lt_hi0, hhi0_le_mid, hP_hi0⟩ :=
    exists_radius_gt_finset_lt (Finset.range N) (fun n => valToRat (v (y n)))
      hR₀_pos hR₀_lt_mid (fun n _ => hy_lt_R₀ n)
  have hR_hi_exists : ∃ R_hi, R₀ < R_hi ∧ R_hi ≤ R_hi0 ∧
      valToRat (v (f μ)) * R_hi ^ μ ≤ 1 := by
    by_cases hμ0 : μ = 0
    · refine ⟨R_hi0, hR₀_lt_hi0, le_rfl, ?_⟩
      dsimp only [r₀] at hr₀_le
      simpa [hμ0] using hr₀_le
    · have hr₀_lt_one : r₀ < 1 :=
        deriv_leading_lt_one_of_pos_mu v hR₀_lt hc_val hy_lt_R₀ (by omega)
      obtain ⟨R_hi, h1, h2, h3⟩ :=
        exists_radius_gt_single_lt hR₀_pos hR₀_lt_hi0 hr₀_lt_one
      exact ⟨R_hi, h1, h2, le_of_lt h3⟩
  obtain ⟨R_hi, hR₀_lt_hi, hhi_le_hi0, hr_hi_le⟩ := hR_hi_exists
  have hR_hi_pos : 0 < R_hi := lt_trans hR₀_pos hR₀_lt_hi
  have hR_hi_lt_one : R_hi < 1 := lt_of_le_of_lt (le_trans hhi_le_hi0 hhi0_le_mid) hmid_lt_one
  -- Step 6: Pick tail cutoffs `L₁, L₂` at `R_hi` for `gP` (`< r₀^2`) and `gDP` (`< r₀`), then
  -- shrink `R₁ ∈ (R₀, R_hi]` to preserve all finitely many strict inequalities below the cutoffs.
  obtain ⟨L₁, hL₁⟩ := exists_pow_lt_of_lt_one_tc hR_hi_pos hR_hi_lt_one (pow_pos hr₀_pos 2)
  obtain ⟨L₂, hL₂⟩ := exists_pow_lt_of_lt_one_tc hR_hi_pos hR_hi_lt_one hr₀_pos
  set K₁ : ℕ := d * N + L₁
  set K₂ : ℕ := d * N + L₂
  obtain ⟨R₂, hR₀_lt_R₂, hR₂_le_hi, hgP_fin⟩ :=
    exists_radius_gt_finset_lt (Finset.range K₁) (fun n => valToRat (v (gP n)))
      hR₀_pos hR₀_lt_hi (fun n _ => hgP_R₀ n)
  obtain ⟨R₁, hR₀_lt_R₁, hR₁_le_R₂, hgDP_fin⟩ :=
    exists_radius_gt_finset_lt ((Finset.range K₂).filter (fun n => μ < n))
      (fun n => valToRat (v (gDP n)))
      hR₀_pos hR₀_lt_R₂ (fun n hn => hgDP_R₀ n (Finset.mem_filter.mp hn).2)
  have hR₁_le_hi : R₁ ≤ R_hi := le_trans hR₁_le_R₂ hR₂_le_hi
  have hR₁_lt_one : R₁ < 1 := lt_of_le_of_lt hR₁_le_hi hR_hi_lt_one
  -- Step 7: Verify all bounds at `R₁`.
  set r₁ : WithZero (Multiplicative ℚ) := valToRat (v (f μ)) * R₁ ^ μ
  have hr₀_le_r₁ : r₀ ≤ r₁ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left' (le_of_lt hR₀_lt_R₁) μ) zero_le
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr₀_pos hr₀_le_r₁
  have hr₁_le : r₁ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hR₁_le_hi μ) zero_le) hr_hi_le
  have hP_le_R₁ : ∀ m, valToRat (v (P.coeff m)) * R₁ ^ m ≤ 1 := by
    intro m
    rw [seqTrunc_coeff]
    split_ifs with hm
    · calc valToRat (v (y m)) * R₁ ^ m
          ≤ valToRat (v (y m)) * R_hi0 ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' (le_trans hR₁_le_hi hhi_le_hi0) m) zero_le
        _ ≤ 1 := le_of_lt (hP_hi0 m (Finset.mem_range.mpr hm))
    · simp
  have hP_deg : ∀ m ≥ N, P.coeff m = 0 := by
    intro m hm; rw [seqTrunc_coeff, ite_eq_right (by omega)]
  have hgP_R₁ : ∀ n, valToRat (v (gP n)) * R₁ ^ n < r₁ ^ 2 := by
    intro n
    by_cases hn : n < K₁
    · calc valToRat (v (gP n)) * R₁ ^ n
          ≤ valToRat (v (gP n)) * R₂ ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left' hR₁_le_R₂ n) zero_le
        _ < r₀ ^ 2 := hgP_fin n (Finset.mem_range.mpr hn)
        _ ≤ r₁ ^ 2 := pow_le_pow_left' hr₀_le_r₁ 2
    · have hcut := valRat_poly_eval_deg_cutoff_tc v (le_of_lt hR₁_lt_one)
        (bivTrunc_natDegree_le c (n + 1) d) (bivTrunc_val_le_one v hc_val (n + 1) d)
        hP_deg hP_le_R₁ (by omega : d * N ≤ n)
      calc valToRat (v (gP n)) * R₁ ^ n
          ≤ R₁ ^ (n - d * N) := hcut
        _ ≤ R_hi ^ (n - d * N) := pow_le_pow_left' hR₁_le_hi _
        _ < r₀ ^ 2 := hL₁ (n - d * N) (by omega)
        _ ≤ r₁ ^ 2 := pow_le_pow_left' hr₀_le_r₁ 2
  have hgDP_R₁ : ∀ n, μ < n → valToRat (v (gDP n)) * R₁ ^ n < r₁ := by
    intro n hn
    by_cases hn2 : n < K₂
    · exact lt_of_lt_of_le (hgDP_fin n (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn2, hn⟩))
        hr₀_le_r₁
    · have hGD_val : ∀ j m, v (((bivTrunc c (n + 1) d).derivative.coeff j).coeff m) ≤ 1 :=
        val_deriv_biv_le_one_tc v (bivTrunc_val_le_one v hc_val (n + 1) d)
      have hGD_deg : (bivTrunc c (n + 1) d).derivative.natDegree ≤ d :=
        le_trans (Polynomial.natDegree_derivative_le _)
          (le_trans (Nat.sub_le _ _) (bivTrunc_natDegree_le c (n + 1) d))
      have hcut := valRat_poly_eval_deg_cutoff_tc v (le_of_lt hR₁_lt_one)
        hGD_deg hGD_val hP_deg hP_le_R₁ (by omega : d * N ≤ n)
      calc valToRat (v (gDP n)) * R₁ ^ n
          ≤ R₁ ^ (n - d * N) := hcut
        _ ≤ R_hi ^ (n - d * N) := pow_le_pow_left' hR₁_le_hi _
        _ < r₀ := hL₂ (n - d * N) (by omega)
        _ ≤ r₁ := hr₀_le_r₁
  -- Step 8: Strong induction on `k` via `bivTrunc_taylor_step_eq`:
  -- `∀ k, valToRat (v (y (N + k))) * R₁ ^ (N + k) < r₁`.
  have hind : ∀ k : ℕ, valToRat (v (y (N + k))) * R₁ ^ (N + k) < r₁ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      set M : ℕ := N + μ + k + 1
      set G := bivTrunc c M d
      set Z := seqTail y N (μ + k + 1)
      have hstep := bivTrunc_taylor_step_eq (c := c) (y := y) (d := d) (N := N) (μ := μ) (k := k)
        hμ_lt_N hf_lt hroot
      dsimp only at hstep
      have hterm1 : valToRat (v (-((G.eval P).coeff (N + μ + k)))) * R₁ ^ (N + μ + k) < r₁ ^ 2 := by
        rw [Valuation.map_neg, bivTrunc_eval_coeff_indep_tc c P (by omega : N + μ + k < M)]
        exact hgP_R₁ (N + μ + k)
      have hterm2 :
          valToRat (v (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))) *
            R₁ ^ (N + μ + k) < r₁ ^ 2 := by
        refine valRat_finset_sum_mul_lt_tc v _ _ (R₁ ^ (N + μ + k)) (r₁ ^ 2)
          (pow_pos hr₁_pos 2) fun s hs => ?_
        have hs_ge : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hs_le : s ≤ k := (Finset.mem_Icc.mp hs).2
        have hpow : R₁ ^ (N + μ + k) = R₁ ^ (μ + s) * R₁ ^ (N + (k - s)) := by
          rw [← pow_add]; congr 1; omega
        rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
        rw [bivTrunc_deriv_eval_coeff_indep_tc c P (by omega : μ + s < M)]
        have h1 : valToRat (v (gDP (μ + s))) * R₁ ^ (μ + s) < r₁ := hgDP_R₁ (μ + s) (by omega)
        have h2 : valToRat (v (y (N + (k - s)))) * R₁ ^ (N + (k - s)) < r₁ := ih (k - s) (by omega)
        rw [sq]
        calc (valToRat (v (gDP (μ + s))) * R₁ ^ (μ + s)) *
                (valToRat (v (y (N + (k - s)))) * R₁ ^ (N + (k - s)))
            ≤ r₁ * (valToRat (v (y (N + (k - s)))) * R₁ ^ (N + (k - s))) :=
              mul_le_mul_of_nonneg_right (le_of_lt h1) zero_le
          _ < r₁ * r₁ := (mul_lt_mul_iff_right₀ hr₁_pos).mpr h2
      have hterm3 :
          valToRat (v (∑ j ∈ Finset.range (G.natDegree + 1),
            ∑ m ∈ Finset.Icc 2 j,
              (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
                (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k))) * R₁ ^ (N + μ + k) < r₁ ^ 2 := by
        refine valRat_finset_sum_mul_lt_tc v _ _ (R₁ ^ (N + μ + k)) (r₁ ^ 2)
          (pow_pos hr₁_pos 2) fun j _ => ?_
        refine valRat_finset_sum_mul_lt_tc v _ _ (R₁ ^ (N + μ + k)) (r₁ ^ 2)
          (pow_pos hr₁_pos 2) fun m hm => ?_
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        -- Factor into `Q * (X ^ N * Z) ^ m` where `Q` has `R₁`-Gauss norm `≤ 1`.
        have hQ_le : ∀ i,
            valToRat (v ((G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m))).coeff i)) *
              R₁ ^ i ≤ 1 := by
          refine valRat_poly_mul_le_one_tc v (fun i => ?_)
            (valRat_poly_mul_le_one_tc v (fun i => ?_) (valRat_poly_pow_le_one_tc v hP_le_R₁ (j - m)))
          · calc valToRat (v ((G.coeff j).coeff i)) * R₁ ^ i
                ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (bivTrunc_val_le_one v hc_val M d j i))
                  (pow_le_one' (le_of_lt hR₁_lt_one) i)
              _ = 1 := mul_one 1
          · rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C]
            split_ifs with hi0
            · subst hi0
              rw [pow_zero, mul_one]
              exact (valToRat_le_one_iff _).mpr (val_natCast_le_one_tc v (j.choose m))
            · simp
        have hZ_lt : ∀ i < k, valToRat (v (Z.coeff i)) * R₁ ^ (N + i) < r₁ := by
          intro i hi
          rw [seqTail_coeff, ite_eq_left (by omega : i < μ + k + 1)]
          exact ih i hi
        have hassoc :
            G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) * (Polynomial.X ^ N * Z) ^ m) =
            (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m))) * (Polynomial.X ^ N * Z) ^ m := by
          ring
        rw [hassoc, Polynomial.coeff_mul]
        refine valRat_finset_sum_mul_lt_tc v _ _ (R₁ ^ (N + μ + k)) (r₁ ^ 2)
          (pow_pos hr₁_pos 2) fun x hx => ?_
        have hsum_x : x.1 + x.2 = N + μ + k := Finset.mem_antidiagonal.mp hx
        have hpow : R₁ ^ (N + μ + k) = R₁ ^ x.1 * R₁ ^ x.2 := by rw [← pow_add, hsum_x]
        rw [map_mul, map_mul, hpow, mul_mul_mul_comm]
        have hlt_mNk : x.2 < m * N + k := by
          have : 2 * N ≤ m * N := Nat.mul_le_mul_right N hm2
          omega
        have htail_lt := valRat_X_pow_mul_tail_pow_lt_tc v hr₁_pos hZ_lt m (by omega) x.2 hlt_mNk
        have hrm_le : r₁ ^ m ≤ r₁ ^ 2 := pow_le_pow_of_le_one zero_le hr₁_le hm2
        calc (valToRat (v ((G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m))).coeff x.1)) * R₁ ^ x.1) *
                (valToRat (v (((Polynomial.X ^ N * Z) ^ m).coeff x.2)) * R₁ ^ x.2)
            ≤ 1 * (valToRat (v (((Polynomial.X ^ N * Z) ^ m).coeff x.2)) * R₁ ^ x.2) :=
              mul_le_mul_of_nonneg_right (hQ_le x.1) zero_le
          _ = valToRat (v (((Polynomial.X ^ N * Z) ^ m).coeff x.2)) * R₁ ^ x.2 := one_mul _
          _ < r₁ ^ m := htail_lt
          _ ≤ r₁ ^ 2 := hrm_le
      -- Combine the three terms via ultrametric inequality.
      have hlhs : valToRat (v (f μ * y (N + k))) * R₁ ^ (N + μ + k) < r₁ ^ 2 := by
        rw [hstep]
        have hsub12 :
            valToRat (v (-((G.eval P).coeff (N + μ + k)) -
              ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))) *
              R₁ ^ (N + μ + k) < r₁ ^ 2 := by
          have hadd := (valRat v).map_sub (-((G.eval P).coeff (N + μ + k)))
            (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))
          rcases le_total (valRat v (-((G.eval P).coeff (N + μ + k))))
              (valRat v (∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))))
            with hle | hle
          · rw [max_eq_right hle] at hadd
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) hterm2
          · rw [max_eq_left hle] at hadd
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd zero_le) hterm1
        have hadd2 := (valRat v).map_sub
          (-((G.eval P).coeff (N + μ + k)) -
            ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s)))
          (∑ j ∈ Finset.range (G.natDegree + 1),
            ∑ m ∈ Finset.Icc 2 j,
              (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
                (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k))
        rcases le_total
            (valRat v (-((G.eval P).coeff (N + μ + k)) -
              ∑ s ∈ Finset.Icc 1 k, (G.derivative.eval P).coeff (μ + s) * y (N + (k - s))))
            (valRat v (∑ j ∈ Finset.range (G.natDegree + 1),
              ∑ m ∈ Finset.Icc 2 j,
                (G.coeff j * ((j.choose m : Polynomial K) * P ^ (j - m) *
                  (Polynomial.X ^ N * Z) ^ m)).coeff (N + μ + k)))
          with hle | hle
        · rw [max_eq_right hle] at hadd2
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd2 zero_le) hterm3
        · rw [max_eq_left hle] at hadd2
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hadd2 zero_le) hsub12
      have hpow_lhs : R₁ ^ (N + μ + k) = R₁ ^ μ * R₁ ^ (N + k) := by
        rw [← pow_add]; congr 1; omega
      rw [map_mul, map_mul, hpow_lhs, mul_mul_mul_comm, sq] at hlhs
      exact (mul_lt_mul_iff_right₀ hr₁_pos).mp hlhs
  -- Step 9: Conclude `IsDiskBounded v R₁ y` with bound `B = 1`.
  refine ⟨R₁, hR₀_lt_R₁, hR₁_lt_one, ⟨1, fun n => ?_⟩⟩
  by_cases hn : n < N
  · have := hP_le_R₁ n
    rwa [seqTrunc_coeff, ite_eq_left hn] at this
  · have hkn : N + (n - N) = n := Nat.add_sub_of_le (by omega)
    rw [← hkn]
    exact le_trans (le_of_lt (hind (n - N))) hr₁_le

end TateContinuation

end Smale5
