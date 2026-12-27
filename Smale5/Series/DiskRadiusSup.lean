/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.TateContinuation

/-! # The supremum of convergence radii

The boundary estimates distinguish convergence up to a radius from extension to a larger
disk.
-/

open scoped BigOperators Classical
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. Rational Log-Radii and `minLogRadius` -/

section MinLogRadius

variable {K : Type*} [Field K]

/-- Map a rational log-radius `q : ℚ` to the multiplicative radius `exp(-q)` in
`WithZero (Multiplicative ℚ)`. -/
def ratRadius (q : ℚ) : WithZero (Multiplicative ℚ) :=
  WithZero.coe (Multiplicative.ofAdd (-q))

lemma ratRadius_pos (q : ℚ) : (0 : WithZero (Multiplicative ℚ)) < ratRadius q :=
  WithZero.zero_lt_coe _

lemma ratRadius_zero : ratRadius 0 = 1 := by
  change WithZero.coe (Multiplicative.ofAdd (-(0 : ℚ))) = (1 : WithZero (Multiplicative ℚ))
  simp

lemma ratRadius_lt_one_iff (q : ℚ) : ratRadius q < 1 ↔ 0 < q := by
  rw [← ratRadius_zero]
  change WithZero.coe (Multiplicative.ofAdd (-q)) < WithZero.coe (Multiplicative.ofAdd (-(0 : ℚ))) ↔ 0 < q
  rw [WithZero.coe_lt_coe]
  change (-q : ℚ) < -(0 : ℚ) ↔ 0 < q
  constructor <;> intro h <;> linarith

lemma ratRadius_le_iff {q₁ q₂ : ℚ} : ratRadius q₂ ≤ ratRadius q₁ ↔ q₁ ≤ q₂ := by
  change WithZero.coe (Multiplicative.ofAdd (-q₂)) ≤ WithZero.coe (Multiplicative.ofAdd (-q₁)) ↔ q₁ ≤ q₂
  rw [WithZero.coe_le_coe]
  change (-q₂ : ℚ) ≤ (-q₁ : ℚ) ↔ q₁ ≤ q₂
  constructor <;> intro h <;> linarith

lemma ratRadius_lt_iff {q₁ q₂ : ℚ} : ratRadius q₂ < ratRadius q₁ ↔ q₁ < q₂ := by
  change WithZero.coe (Multiplicative.ofAdd (-q₂)) < WithZero.coe (Multiplicative.ofAdd (-q₁)) ↔ q₁ < q₂
  rw [WithZero.coe_lt_coe]
  change (-q₂ : ℚ) < (-q₁ : ℚ) ↔ q₁ < q₂
  constructor <;> intro h <;> linarith

lemma ratRadius_pow (q : ℚ) (n : ℕ) : (ratRadius q) ^ n = ratRadius (n * q) := by
  change (WithZero.coe (Multiplicative.ofAdd (-q))) ^ n = WithZero.coe (Multiplicative.ofAdd (-(n * q)))
  rw [← WithZero.coe_pow]
  congr 1
  change Multiplicative.ofAdd ((n : ℤ) • (-q) : ℚ) = Multiplicative.ofAdd (-(n * q))
  congr 1
  simp [zsmul_eq_mul]

lemma exists_ratRadius_of_pos_lt_one {ρ : WithZero (Multiplicative ℚ)}
    (hpos : 0 < ρ) (hlt : ρ < 1) :
    ∃ q : ℚ, 0 < q ∧ ρ = ratRadius q := by
  cases ρ with
  | zero => exact False.elim (lt_irrefl 0 hpos)
  | coe r =>
    refine ⟨-(Multiplicative.toAdd r), ?_, ?_⟩
    · have hlt' : Multiplicative.toAdd r < 0 := by
        have h1 : WithZero.coe r < WithZero.coe (1 : Multiplicative ℚ) := hlt
        exact WithZero.coe_lt_coe.mp h1
      linarith
    · unfold ratRadius
      simp

/-- The set of positive rational log-radii (embedded in `ℝ`) at which `y` is disk-bounded. -/
def boundedLogRadiusSet (v : Valuation K (WithZero (Multiplicative ℤ))) (y : ℕ → K) : Set ℝ :=
  { x : ℝ | ∃ q : ℚ, 0 < q ∧ (q : ℝ) = x ∧ IsDiskBounded v (ratRadius q) y }

/-- The infimum of positive rational log-radii at which `y` is disk-bounded. -/
noncomputable def minLogRadius (v : Valuation K (WithZero (Multiplicative ℤ))) (y : ℕ → K) : ℝ :=
  sInf (boundedLogRadiusSet v y)

lemma boundedLogRadiusSet_bddBelow (v : Valuation K (WithZero (Multiplicative ℤ))) (y : ℕ → K) :
    BddBelow (boundedLogRadiusSet v y) := by
  refine ⟨0, fun x hx => ?_⟩
  rcases hx with ⟨q, hq, rfl, _⟩
  exact le_of_lt (Rat.cast_pos.mpr hq)

lemma minLogRadius_nonneg (v : Valuation K (WithZero (Multiplicative ℤ))) (y : ℕ → K) :
    0 ≤ minLogRadius v y := by
  unfold minLogRadius
  by_cases hne : (boundedLogRadiusSet v y).Nonempty
  · exact le_csInf hne fun x hx => by
      rcases hx with ⟨q, hq, rfl, _⟩
      exact le_of_lt (Rat.cast_pos.mpr hq)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma boundedLogRadiusSet_nonempty_of_exists_pos
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : ℕ → K}
    (hpos : ∃ ρ₀ : WithZero (Multiplicative ℚ), 0 < ρ₀ ∧ IsDiskBounded v ρ₀ y) :
    (boundedLogRadiusSet v y).Nonempty := by
  obtain ⟨ρ₀, hρ₀_pos, hB⟩ := hpos
  let ρ₁ : WithZero (Multiplicative ℚ) := min ρ₀ (ratRadius 1)
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ₀_pos (ratRadius_pos 1)
  have hρ₁_lt : ρ₁ < 1 := lt_of_le_of_lt (min_le_right _ _) ((ratRadius_lt_one_iff 1).mpr zero_lt_one)
  obtain ⟨q, hq_pos, hq_eq⟩ := exists_ratRadius_of_pos_lt_one hρ₁_pos hρ₁_lt
  refine ⟨(q : ℝ), q, hq_pos, rfl, ?_⟩
  rw [← hq_eq]
  exact isDiskBounded_mono v (min_le_left _ _) hB

/-- If `y` is bounded on some positive disk, then `y` is disk-bounded at every rational log-radius
strictly greater than `minLogRadius v y`. -/
theorem isDiskBounded_of_gt_minLogRadius
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : ℕ → K}
    (hpos : ∃ ρ₀ : WithZero (Multiplicative ℚ), 0 < ρ₀ ∧ IsDiskBounded v ρ₀ y)
    {q : ℚ} (hq : minLogRadius v y < (q : ℝ)) :
    IsDiskBounded v (ratRadius q) y := by
  have hne := boundedLogRadiusSet_nonempty_of_exists_pos v hpos
  obtain ⟨x, hx_mem, hx_lt⟩ := exists_lt_of_csInf_lt hne hq
  rcases hx_mem with ⟨q₀, _, rfl, hB₀⟩
  have hq₀_lt : q₀ < q := Rat.cast_lt.mp hx_lt
  exact isDiskBounded_mono v (ratRadius_le_iff.mpr (le_of_lt hq₀_lt)) hB₀

/-- `y` cannot be disk-bounded at any positive rational log-radius strictly less than
`minLogRadius v y`. -/
theorem not_isDiskBounded_of_lt_minLogRadius
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : ℕ → K}
    {q : ℚ} (hq_pos : 0 < q) (hq_lt : (q : ℝ) < minLogRadius v y) :
    ¬ IsDiskBounded v (ratRadius q) y := by
  intro hB
  have hmem : (q : ℝ) ∈ boundedLogRadiusSet v y := ⟨q, hq_pos, rfl, hB⟩
  have hle : minLogRadius v y ≤ (q : ℝ) := csInf_le (boundedLogRadiusSet_bddBelow v y) hmem
  exact not_lt_of_ge hle hq_lt

/-- **Open Unit-Disk Equivalence**: assuming `y` is bounded on at least one positive disk,
`minLogRadius v y = 0` holds if and only if `y` is disk-bounded on the entire open unit disk
`(0, 1)`. -/
theorem minLogRadius_eq_zero_iff_open_unit_disk
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : ℕ → K}
    (hpos : ∃ ρ₀ : WithZero (Multiplicative ℚ), 0 < ρ₀ ∧ IsDiskBounded v ρ₀ y) :
    minLogRadius v y = 0 ↔
      ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 → IsDiskBounded v ρ y := by
  constructor
  · intro hzero ρ hρ_pos hρ_lt
    obtain ⟨q, hq_pos, rfl⟩ := exists_ratRadius_of_pos_lt_one hρ_pos hρ_lt
    apply isDiskBounded_of_gt_minLogRadius v hpos
    rw [hzero]
    exact Rat.cast_pos.mpr hq_pos
  · intro hall
    refine le_antisymm ?_ (minLogRadius_nonneg v y)
    by_contra hgt
    push Not at hgt
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hgt
    have hq_pos' : 0 < q := Rat.cast_pos.mp hq_pos
    have hB : IsDiskBounded v (ratRadius q) y :=
      hall (ratRadius q) (ratRadius_pos q) ((ratRadius_lt_one_iff q).mpr hq_pos')
    exact not_isDiskBounded_of_lt_minLogRadius v hq_pos' hq_lt hB

end MinLogRadius

/-! ### 2. Boundary Non-Tendsto-Zero Dichotomy via `SeriesTateContinuation` -/

section BoundaryDichotomy

variable {K : Type*} [Field K]

/-- **Maximal-Radius Boundary Non-Tendsto-Zero Theorem**:
if `0 < R₀ < 1` is a maximal rational disk-boundedness radius of a formal root `y` of a monic
`v`-integral single-cluster unit-leading-discriminant series `c` of degree `d ≥ 1` (i.e., `y` is
disk-bounded on `(0, R₀)` and cannot be disk-bounded on any `R₁ ∈ (R₀, 1)`), then `y` **cannot**
satisfy `TendstoZeroAtRadius v R₀ y`. -/
theorem not_tendstoZeroAtRadius_of_minimal_rat
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hlt0 : ∀ j < d, v (c j 0) < 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y)
    (hmax : ¬ ∃ R₁ : WithZero (Multiplicative ℚ), R₀ < R₁ ∧ R₁ < 1 ∧ IsDiskBounded v R₁ y) :
    ¬ TendstoZeroAtRadius v R₀ y := by
  intro htend
  exact hmax (series_tate_continuation_of_tendsto_zero v hd hR₀_pos hR₀_lt hc_mon hc_val hlt0 hΔ_ul
    hroot hopen htend)

/-- Equivalent witness form of `not_tendstoZeroAtRadius_of_minimal_rat`: at any maximal rational
radius `0 < R₀ < 1`, there exists `ε > 0` such that infinitely many coefficients `y k` satisfy
`ε ≤ valToRat (v (y k)) * R₀ ^ k`. -/
theorem exists_infinitely_many_ge_at_maximal_radius
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hlt0 : ∀ j < d, v (c j 0) < 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < 1)
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y)
    (hmax : ¬ ∃ R₁ : WithZero (Multiplicative ℚ), R₀ < R₁ ∧ R₁ < 1 ∧ IsDiskBounded v R₁ y) :
    ∃ ε : WithZero (Multiplicative ℚ), 0 < ε ∧
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ε ≤ valToRat (v (y k)) * R₀ ^ k := by
  have hnt := not_tendstoZeroAtRadius_of_minimal_rat v hd hc_mon hc_val hlt0 hΔ_ul
    hroot hR₀_pos hR₀_lt hopen hmax
  unfold TendstoZeroAtRadius at hnt
  push Not at hnt
  exact hnt

end BoundaryDichotomy

/-! ### 3. Ramification Index and Disk-Boundedness Transfer Across Field Extensions -/

section ExtensionTransfer

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Ramification Index Identity for Extended Places**:
for any finite extension of number fields `L / K` and places `w ∣ v`
(`hwv : ∀ x, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1`), there exists a positive
integer `e ≥ 1` such that `w.valuation L (algebraMap K L x) = (v.valuation K x) ^ e` for every
`x : K`. -/
theorem exists_ramification_index_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) :
    ∃ e : ℕ, 1 ≤ e ∧
      ∀ x : K, w.valuation L (algebraMap K L x) = (v.valuation K x) ^ e := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hπ_lt : v.valuation K π < 1 := by
    rw [hπ]
    exact WithZero.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by omega)
  have hπ_ne : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hwπ_lt : w.valuation L (algebraMap K L π) < 1 :=
    (val_lt_one_iff_of_prime_over v w hwv π).mpr hπ_lt
  have hwπ_ne : w.valuation L (algebraMap K L π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hπ_ne)
  cases hval_wπ : w.valuation L (algebraMap K L π) with
  | zero => exact False.elim (hwπ_ne hval_wπ)
  | coe z =>
    have hz_neg : Multiplicative.toAdd z < 0 := by
      rw [hval_wπ] at hwπ_lt
      exact WithZero.coe_lt_coe.mp hwπ_lt
    let e : ℕ := (-Multiplicative.toAdd z).toNat
    have he_pos : 1 ≤ e := by
      dsimp only [e]; omega
    have he_cast : -(e : ℤ) = Multiplicative.toAdd z := by
      dsimp only [e]; omega
    have hwπ_eq : w.valuation L (algebraMap K L π) = (v.valuation K π) ^ e := by
      rw [hval_wπ, hπ]
      change WithZero.coe z = (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ e
      rw [← WithZero.coe_pow]
      congr 1
      change z = Multiplicative.ofAdd ((e : ℤ) • (-1 : ℤ))
      rw [smul_eq_mul, mul_neg_one, he_cast, ofAdd_toAdd]
    refine ⟨e, he_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [zero_pow (by omega : e ≠ 0)]
    · have hvx_ne : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
      cases hvx : v.valuation K x with
      | zero => exact False.elim (hvx_ne hvx)
      | coe a =>
        let k : ℤ := Multiplicative.toAdd a
        have hv_unit : v.valuation K (x * π ^ k) = 1 := by
          rw [map_mul, map_zpow₀, hvx, hπ]
          change WithZero.coe a * (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ k = 1
          rw [← WithZero.coe_zpow, ← WithZero.coe_mul]
          change WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd a + k * (-1 : ℤ))) =
            WithZero.coe (Multiplicative.ofAdd (0 : ℤ))
          congr 2; dsimp only [k]; ring
        have hw_unit : w.valuation L (algebraMap K L (x * π ^ k)) = 1 :=
          (val_eq_one_iff_of_prime_over v w hwv _).mpr hv_unit
        rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hwπ_eq] at hw_unit
        have hpow_ne : ((v.valuation K π) ^ e) ^ k ≠ 0 := by
          refine zpow_ne_zero k (pow_ne_zero e ?_)
          rw [hπ]; exact WithZero.coe_ne_zero
        have hmul_eq : w.valuation L (algebraMap K L x) * ((v.valuation K π) ^ e) ^ k =
            (v.valuation K x) ^ e * ((v.valuation K π) ^ e) ^ k := by
          rw [hw_unit]
          have h1 : (v.valuation K x) ^ e * ((v.valuation K π) ^ e) ^ k =
              (v.valuation K x * (v.valuation K π) ^ k) ^ e := by
            rw [mul_pow]
            congr 1
            rw [← zpow_natCast, ← zpow_mul, mul_comm (e : ℤ) k, zpow_mul, zpow_natCast]
          rw [h1, ← map_zpow₀, ← map_mul, hv_unit, one_pow]
        rw [← hvx]
        exact mul_right_cancel₀ hpow_ne hmul_eq

/-- Exact transfer of weighted disk boundedness along an extended place `w ∣ v` with ramification
index `e ≥ 1`. -/
theorem isDiskBounded_iff_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    {e : ℕ} (he : 1 ≤ e)
    (heq : ∀ x : K, w.valuation L (algebraMap K L x) = (v.valuation K x) ^ e)
    (ρ : WithZero (Multiplicative ℚ)) (y : ℕ → K) :
    IsDiskBounded (v.valuation K) ρ y ↔
      IsDiskBounded (w.valuation L) (ρ ^ e) (fun n => algebraMap K L (y n)) := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B ^ e, fun n => ?_⟩
    rw [heq (y n), map_pow, ← pow_mul, mul_comm e n, pow_mul, ← mul_pow]
    exact pow_le_pow_left' (hB n) e
  · rintro ⟨B, hB⟩
    cases B with
    | zero =>
      refine ⟨0, fun n => ?_⟩
      have h0 := hB n
      rw [heq (y n), map_pow, ← pow_mul, mul_comm e n, pow_mul, ← mul_pow, le_zero_iff] at h0
      exact le_of_eq (eq_zero_of_pow_eq_zero h0)
    | coe b =>
      let B₀ : WithZero (Multiplicative ℚ) :=
        WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd b / (e : ℚ)))
      have hB₀_pow : B₀ ^ e = WithZero.coe b := by
        dsimp only [B₀]
        rw [← WithZero.coe_pow]
        congr 1
        change Multiplicative.ofAdd ((e : ℤ) • (Multiplicative.toAdd b / (e : ℚ))) = b
        have heq0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcalc : (e : ℤ) • (Multiplicative.toAdd b / (e : ℚ)) = Multiplicative.toAdd b := by
          rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ heq0]
        rw [hcalc, ofAdd_toAdd]
      refine ⟨B₀, fun n => ?_⟩
      have hn := hB n
      rw [heq (y n), map_pow, ← pow_mul, mul_comm e n, pow_mul, ← mul_pow, ← hB₀_pow] at hn
      by_contra hgt
      push Not at hgt
      exact not_lt_of_ge hn (pow_lt_pow_left₀ hgt zero_le (by omega))

/-- **Open Unit-Disk Equivalence Across Number-Field Extensions**:
`y` is disk-bounded on the open unit disk `(0, 1)` over `(K, v)` if and only if
`fun n => algebraMap K L (y n)` is disk-bounded on `(0, 1)` over `(L, w)`. -/
theorem open_unit_disk_iff_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    (y : ℕ → K) :
    (∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 → IsDiskBounded (v.valuation K) ρ y) ↔
      (∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 →
        IsDiskBounded (w.valuation L) ρ (fun n => algebraMap K L (y n))) := by
  obtain ⟨e, he, heq⟩ := exists_ramification_index_of_prime_over v w hwv
  constructor
  · intro hK ρ hρ_pos hρ_lt
    obtain ⟨q, hq_pos, rfl⟩ := exists_ratRadius_of_pos_lt_one hρ_pos hρ_lt
    let q' : ℚ := q / (e : ℚ)
    have hq'_pos : 0 < q' := div_pos hq_pos (Nat.cast_pos.mpr (by omega))
    have hpow : (ratRadius q') ^ e = ratRadius q := by
      rw [ratRadius_pow]
      congr 1
      dsimp only [q']
      exact mul_div_cancel₀ q (Nat.cast_ne_zero.mpr (by omega))
    rw [← hpow]
    exact (isDiskBounded_iff_of_prime_over v w he heq (ratRadius q') y).mp
      (hK (ratRadius q') (ratRadius_pos q') ((ratRadius_lt_one_iff q').mpr hq'_pos))
  · intro hL ρ hρ_pos hρ_lt
    rw [isDiskBounded_iff_of_prime_over v w he heq ρ y]
    exact hL (ρ ^ e) (pow_pos hρ_pos e) (pow_lt_one₀ zero_le hρ_lt (by omega))

end ExtensionTransfer

end Smale5
