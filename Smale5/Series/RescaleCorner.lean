/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.UnitNewtonPolygon
import Smale5.Series.CornerGrowth

/-! # Rescaling at a Newton polygon corner

A change of variables isolates the terms on a face and gives a polynomial with strictly
dominant leading coefficient.
-/

open scoped BigOperators Classical
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. `StrictUnitLeading` and Scaling Transformation Laws -/

section StrictUnitLeadingDef

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Strict Unit-Leading Condition**: `Δ` vanishes below `ν`, is nonzero at `ν`, and has strictly
smaller valuation at every index `k > ν`. -/
def StrictUnitLeading (v : Valuation K Γ₀) (Δ : ℕ → K) (ν : ℕ) : Prop :=
  Δ ν ≠ 0 ∧ (∀ k < ν, Δ k = 0) ∧ (∀ k, ν < k → v (Δ k) < v (Δ ν))

lemma StrictUnitLeading.isUnitLeading {v : Valuation K Γ₀} {Δ : ℕ → K} {ν : ℕ}
    (h : StrictUnitLeading v Δ ν) : IsUnitLeading v Δ ν := by
  refine ⟨h.1, h.2.1, fun k => ?_⟩
  rcases lt_trichotomy k ν with hlt | rfl | hgt
  · rw [h.2.1 k hlt, map_zero]; exact zero_le
  · exact le_rfl
  · exact le_of_lt (h.2.2 k hgt)

/-- Horizontal `T`-scaling by any nonzero `lam` with `v lam < 1` upgrades `IsUnitLeading` into
`StrictUnitLeading`. -/
theorem strictUnitLeading_of_seriesScaleT
    (v : Valuation K Γ₀) {d ν : ℕ} {lam : K} {c : ℕ → ℕ → K}
    (hlam_ne : lam ≠ 0) (hlam_lt : v lam < 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν) :
    StrictUnitLeading v (seriesDiscCoeff (seriesScaleT lam c) d) ν := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seriesDiscCoeff_seriesScaleT]
    exact mul_ne_zero (pow_ne_zero ν hlam_ne) hΔ_ul.1
  · intro k hk
    rw [seriesDiscCoeff_seriesScaleT, hΔ_ul.2.1 k hk, mul_zero]
  · intro k hk
    rw [seriesDiscCoeff_seriesScaleT, seriesDiscCoeff_seriesScaleT, map_mul, map_mul,
      map_pow, map_pow]
    have hlam_pos : (0 : Γ₀) < v lam :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hlam_ne)
    have hΔν_pos : (0 : Γ₀) < v (seriesDiscCoeff c d ν) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hΔ_ul.1)
    have hpow_lt : v lam ^ k < v lam ^ ν := by
      have hk_eq : k = ν + (k - ν) := by omega
      rw [hk_eq, pow_add]
      have hsub_lt : v lam ^ (k - ν) < 1 := pow_lt_one₀ zero_le hlam_lt (by omega)
      calc v lam ^ ν * v lam ^ (k - ν)
          < v lam ^ ν * 1 := mul_lt_mul_of_pos_left hsub_lt (pow_pos hlam_pos ν)
        _ = v lam ^ ν := mul_one _
    calc v lam ^ k * v (seriesDiscCoeff c d k)
        ≤ v lam ^ k * v (seriesDiscCoeff c d ν) :=
          mul_le_mul_of_nonneg_left (hΔ_ul.2.2 k) zero_le
      _ < v lam ^ ν * v (seriesDiscCoeff c d ν) :=
          mul_lt_mul_of_pos_right hpow_lt hΔν_pos

/-- Vertical `Y`-scaling by any `π ≠ 0` preserves `StrictUnitLeading`. -/
theorem strictUnitLeading_of_seriesScaleY
    (v : Valuation K Γ₀) {d ν : ℕ} {π : K} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d) (hπ : π ≠ 0)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j < d, ∀ k, v (c j k) ≤ v π ^ (d - j))
    (hΔ_str : StrictUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    StrictUnitLeading v (seriesDiscCoeff (seriesScaleY π d c) d) ν := by
  have hΔ_ul := hΔ_str.isUnitLeading
  obtain ⟨_, _, hdisc_eq, hΔ₁_ne, hΔ₁_lt, _, _⟩ :=
    seriesScaleY_unitDisc v hd hπ hc_mon hc_val hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  refine ⟨hΔ₁_ne, hΔ₁_lt, fun k hk => ?_⟩
  rw [hdisc_eq k, hdisc_eq ν, map_mul, map_mul]
  have hscale_pos : (0 : Γ₀) < v (π⁻¹ ^ (d * (d - 1))) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (pow_ne_zero _ (inv_ne_zero hπ)))
  exact mul_lt_mul_of_pos_left (hΔ_str.2.2 k hk) hscale_pos

/-- Base change along a place extension `w ∣ v` preserves `IsUnitLeading`. -/
lemma isUnitLeading_of_prime_over
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    {d ν : ℕ} {c : ℕ → ℕ → K}
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν) :
    IsUnitLeading (w.valuation L) (seriesDiscCoeff (seriesMap (algebraMap K L) c) d) ν := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seriesDiscCoeff_seriesMap]
    exact (map_ne_zero (algebraMap K L)).mpr hΔ_ul.1
  · intro k hk
    rw [seriesDiscCoeff_seriesMap, hΔ_ul.2.1 k hk, map_zero]
  · intro k
    rw [seriesDiscCoeff_seriesMap, seriesDiscCoeff_seriesMap]
    exact (val_le_iff_of_prime_over v w hwv _ _).mpr (hΔ_ul.2.2 k)

end StrictUnitLeadingDef

/-! ### 2. `StrictUnitLeadingCornerModel` and Exact Sub-Polygon Corner Rescaling -/

section CornerRescale

/-- **Strict Unit-Leading Non-Homogeneous Corner Model** of degree `d` at a tame finite place:
a depressed `w`-integral monic series `c₁` of degree `d` over a number field `L` with
`w (d! : L) = 1`, `StrictUnitLeading w (seriesDiscCoeff c₁ d) ν`, polynomial reduction modulo
`𝔪_w` of weighted degree `≤ d * a` (slope `a / b` with `Nat.Coprime a b`, `1 ≤ a`, `1 ≤ b ≤ d`),
at least one `w`-unit on the top weighted face `b * k = (d - j) * a`, at least one `w`-unit
strictly below the top weighted face `b * k < (d - j) * a`, and an exact formal root `y₁`. -/
structure StrictUnitLeadingCornerModel (d : ℕ) where
  L : Type
  instField : Field L
  instNF : NumberField L
  w : HeightOneSpectrum (𝓞 L)
  ν : ℕ
  a : ℕ
  b : ℕ
  c₁ : ℕ → ℕ → L
  y₁ : ℕ → L
  ha : 1 ≤ a
  hb : 1 ≤ b
  hbd : b ≤ d
  hcop : Nat.Coprime a b
  hwfac : w.valuation L (d.factorial : L) = 1
  hc₁_mon : IsMonicSeries c₁ d
  hc₁_val : ∀ j k, w.valuation L (c₁ j k) ≤ 1
  hc₁_tr : ∀ k, c₁ (d - 1) k = 0
  hΔ₁_str : StrictUnitLeading (w.valuation L) (seriesDiscCoeff c₁ d) ν
  habove_lt : ∀ j < d, ∀ k : ℕ, (d - j) * a < b * k → w.valuation L (c₁ j k) < 1
  htop_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ w.valuation L (c₁ j k) = 1
  hlow_unit : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ w.valuation L (c₁ j k) = 1
  hroot₁ : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)

attribute [instance] StrictUnitLeadingCornerModel.instField StrictUnitLeadingCornerModel.instNF

private lemma pow_inj_withZero_rat {x y : WithZero (Multiplicative ℚ)} {n : ℕ} (hn : 1 ≤ n)
    (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact False.elim (ne_of_lt (pow_lt_pow_left₀ hlt zero_le (by omega)) h)
  · exact heq
  · exact False.elim (ne_of_gt (pow_lt_pow_left₀ hgt zero_le (by omega)) h)

private lemma pow_le_iff_withZero_rat {x y : WithZero (Multiplicative ℚ)} {n : ℕ} (hn : 1 ≤ n) :
    x ^ n ≤ y ^ n ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h (pow_lt_pow_left₀ hlt zero_le (by omega))
  · intro h
    exact pow_le_pow_left' h n

private lemma pow_lt_iff_withZero_rat {x y : WithZero (Multiplicative ℚ)} {n : ℕ} (hn : 1 ≤ n) :
    x ^ n < y ^ n ↔ x < y := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact not_le_of_gt h (pow_le_pow_left' hle n)
  · intro h
    exact pow_lt_pow_left₀ h zero_le (by omega)

private lemma valToRat_eq_one_iff (x : WithZero (Multiplicative ℤ)) :
    valToRat x = 1 ↔ x = 1 := by
  constructor
  · intro h
    exact le_antisymm ((valToRat_le_one_iff x).mp (le_of_eq h))
      (by
        by_contra hlt
        push Not at hlt
        exact ne_of_lt ((valToRat_lt_one_iff x).mpr hlt) h)
  · intro h; rw [h, map_one]

/-- **General-Degree Sub-Polygon Corner Rescaling**:
given any depressed tame monic `v`-integral series `c` of degree `d ≥ 1` with minimal unit Newton
slope `(a, b)` and rational sub-polygon corner radius `ρ_* ∈ (0, 1)` (the `Or.inr` branch of
`tameSingleClusterCore_dichotomy`), there exists a finite number-field extension `L / K` with
extended place `w ∣ v` and rescaled corner model `StrictUnitLeadingCornerModel d`. -/
theorem exists_geometric_corner_rescale
    {d : ℕ} (hd : 1 ≤ d)
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν a b : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbd : b ≤ d) (hcop : Nat.Coprime a b)
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (htr : ∀ k, c (d - 1) k = 0)
    (hface_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v.valuation K (c j k) = 1)
    {ρ_star : WithZero (Multiplicative ℚ)}
    (hρ_pos : 0 < ρ_star) (hρ_lt : ρ_star < 1)
    (hρ_le : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a →
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b ≤ ρ_star ^ ((d - j) * a))
    (hρ_eq : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0 ∧
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b = ρ_star ^ ((d - j) * a))
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ N : StrictUnitLeadingCornerModel d, N.a = a ∧ N.b = b ∧
      GeometricBound (N.w.valuation N.L) N.c₁ d := by
  -- Step 1: Write `ρ_star = ratRadius q` with `q = r / s > 0`, `r, s : ℕ`, `1 ≤ r, s`.
  obtain ⟨q, hq_pos, hρ_eq_q⟩ := exists_ratRadius_of_pos_lt_one hρ_pos hρ_lt
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let r : ℕ := q.num.toNat
  let s : ℕ := q.den
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hs_pos : 1 ≤ s := q.pos
  have hq_div : q = (r : ℚ) / (s : ℚ) := by
    have hnum_cast : (r : ℚ) = (q.num : ℚ) := by
      dsimp only [r]
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hq_num_pos)
    rw [hnum_cast]
    exact (Rat.num_div_den q).symm
  -- Step 2: Uniformizer `π₀` of `(K, v)` and `(b * s)`-th root `ϖ` in finite extension `(L, w)`.
  obtain ⟨π₀, hπ₀_val⟩ := v.valuation_exists_uniformizer K
  have hπ₀_ne : π₀ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ₀_val; exact WithZero.zero_ne_coe hπ₀_val
  have hbs_pos : 1 ≤ b * s := Nat.mul_pos hb hs_pos
  obtain ⟨L, _, _, _, w, ϖ, hwv, hϖ_pow⟩ :=
    exists_root_ext_of_prime_over v π₀ hbs_pos
  obtain ⟨e, he_pos, hw_ram⟩ := exists_ramification_index_of_prime_over v w hwv
  -- Step 3: Set `π_T = ϖ ^ (b * r)` and `π_Y = ϖ ^ (a * r)` so `π_T ^ a = π_Y ^ b`.
  let π_T : L := ϖ ^ (b * r)
  let π_Y : L := ϖ ^ (a * r)
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    have hpow0 : ϖ ^ (b * s) = 0 := by rw [h0, zero_pow (by omega)]
    rw [hϖ_pow] at hpow0
    exact (map_ne_zero (algebraMap K L)).mpr hπ₀_ne hpow0
  have hπT_ne : π_T ≠ 0 := pow_ne_zero _ hϖ_ne
  have hπY_ne : π_Y ≠ 0 := pow_ne_zero _ hϖ_ne
  have hpow_rel : π_T ^ a = π_Y ^ b := by
    dsimp only [π_T, π_Y]
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  -- Step 4: Exact valuation identity `valToRat (w π_T) = ρ_star ^ e`.
  have hval_π₀ : valToRat (v.valuation K π₀) = ratRadius 1 := by
    rw [hπ₀_val]
    rfl
  have hval_ϖ_pow : (valToRat (w.valuation L ϖ)) ^ (b * s) = ratRadius (e : ℚ) := by
    rw [← map_pow, ← map_pow, hϖ_pow, hw_ram π₀, map_pow, hval_π₀, ratRadius_pow, mul_one]
  have hval_πT : valToRat (w.valuation L π_T) = ρ_star ^ e := by
    apply pow_inj_withZero_rat hs_pos
    rw [hρ_eq_q, ← pow_mul, ratRadius_pow]
    have hlhs : (valToRat (w.valuation L π_T)) ^ s =
        ((valToRat (w.valuation L ϖ)) ^ (b * s)) ^ r := by
      dsimp only [π_T]
      rw [map_pow, map_pow, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hlhs, hval_ϖ_pow, ratRadius_pow]
    congr 1
    rw [hq_div, Nat.cast_mul]
    have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hs_ne]
  have hval_πY_pow : (valToRat (w.valuation L π_Y)) ^ b = (ρ_star ^ e) ^ a := by
    rw [← map_pow, ← map_pow, ← hpow_rel, map_pow, map_pow, hval_πT]
  have hπT_lt : w.valuation L π_T < 1 := by
    rw [← valToRat_lt_one_iff, hval_πT]
    exact pow_lt_one₀ zero_le hρ_lt (by omega)
  -- Step 5: Construct `c_L → c_T → c₁` and prove the exact termwise `w`-valuation formula.
  let c_L := seriesMap (algebraMap K L) c
  let c_T := seriesScaleT π_T c_L
  let c₁ := seriesScaleY π_Y d c_T
  let y₁ : ℕ → L := fun n => π_Y⁻¹ * (π_T ^ n * algebraMap K L (y n))
  -- Exact `b`-th power comparison for every `(j, k)` with `j < d`:
  -- `valToRat (w (c_T j k)) ^ b` vs `valToRat (w π_Y) ^ ((d - j) * b)`.
  have hterm_eq : ∀ j < d, ∀ k : ℕ,
      (valToRat (w.valuation L (c_T j k))) ^ b =
        ((valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b) ^ e := by
    intro j _ k
    change (valToRat (w.valuation L (π_T ^ k * algebraMap K L (c j k)))) ^ b = _
    have h1 : valToRat (w.valuation L (π_T ^ k)) = (ρ_star ^ e) ^ k := by
      rw [map_pow, map_pow, hval_πT]
    have h2 : valToRat (w.valuation L (algebraMap K L (c j k))) =
        (valToRat (v.valuation K (c j k))) ^ e := by
      rw [hw_ram (c j k), map_pow]
    rw [map_mul, map_mul, h1, h2]
    rw [mul_comm, ← pow_mul, mul_comm e k, pow_mul, ← mul_pow, ← pow_mul, mul_comm e b, pow_mul]
  have hdenom_eq : ∀ j < d,
      (valToRat (w.valuation L (π_Y ^ (d - j)))) ^ b = (ρ_star ^ ((d - j) * a)) ^ e := by
    intro j _
    rw [map_pow, map_pow, ← pow_mul, mul_comm (d - j) b, pow_mul, hval_πY_pow,
      ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1; ring
  -- Bound `w (c_T j k) ≤ w π_Y ^ (d - j)` for all `j < d` and all `k`.
  have hcT_bound : ∀ j < d, ∀ k : ℕ,
      w.valuation L (c_T j k) ≤ w.valuation L π_Y ^ (d - j) := by
    intro j hj k
    rw [← map_pow]
    have hle_rat : valToRat (w.valuation L (c_T j k)) ≤
        valToRat (w.valuation L (π_Y ^ (d - j))) := by
      rw [← pow_le_iff_withZero_rat hb, hterm_eq j hj k, hdenom_eq j hj,
        pow_le_iff_withZero_rat he_pos]
      by_cases hbk : b * k < (d - j) * a
      · exact hρ_le j hj k hbk
      · have hbk_ge : (d - j) * a ≤ b * k := by omega
        have hc_le : valToRat (v.valuation K (c j k)) ≤ 1 :=
          (valToRat_le_one_iff _).mpr (hc_val j k)
        calc (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b
            ≤ (1 * ρ_star ^ k) ^ b :=
              pow_le_pow_left' (mul_le_mul_of_nonneg_right hc_le zero_le) b
          _ = ρ_star ^ (b * k) := by rw [one_mul, ← pow_mul, mul_comm]
          _ ≤ ρ_star ^ ((d - j) * a) := by
              have hsplit : b * k = (d - j) * a + (b * k - (d - j) * a) := by omega
              rw [hsplit, pow_add]
              calc ρ_star ^ ((d - j) * a) * ρ_star ^ (b * k - (d - j) * a)
                  ≤ ρ_star ^ ((d - j) * a) * 1 :=
                    mul_le_mul_of_nonneg_left (pow_le_one' (le_of_lt hρ_lt) _) zero_le
                _ = ρ_star ^ ((d - j) * a) := mul_one _
    -- Convert `valToRat (w x) ≤ valToRat (w y)` back to `w x ≤ w y`.
    have hdiv : w.valuation L (c_T j k * (π_Y ^ (d - j))⁻¹) ≤ 1 := by
      rw [← valToRat_le_one_iff, map_mul, map_inv₀, map_mul, map_inv₀]
      have hne : valToRat (w.valuation L (π_Y ^ (d - j))) ≠ 0 := by
        have hw_ne : w.valuation L (π_Y ^ (d - j)) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hπY_ne)
        cases hval : w.valuation L (π_Y ^ (d - j)) with
        | zero => exact False.elim (hw_ne hval)
        | coe _ => exact WithZero.coe_ne_zero
      have h1 := mul_le_mul_of_nonneg_right hle_rat
        (zero_le : 0 ≤ (valToRat (w.valuation L (π_Y ^ (d - j))))⁻¹)
      rwa [mul_inv_cancel₀ hne] at h1
    rw [map_mul, map_inv₀] at hdiv
    have hw_ne : w.valuation L (π_Y ^ (d - j)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hπY_ne)
    have h2 := mul_le_mul_of_nonneg_right hdiv (zero_le : 0 ≤ w.valuation L (π_Y ^ (d - j)))
    rwa [one_mul, inv_mul_cancel_right₀ hw_ne] at h2
  -- Step 6: Chain `seriesMap → seriesScaleT → seriesScaleY`.
  have hcL_mon : IsMonicSeries c_L d := isMonicSeries_seriesMap (algebraMap K L) hc_mon
  have hcL_val : ∀ j k, w.valuation L (c_L j k) ≤ 1 := fun j k =>
    (hwv (c j k)).mpr (hc_val j k)
  have hcL_Δul : IsUnitLeading (w.valuation L) (seriesDiscCoeff c_L d) ν :=
    isUnitLeading_of_prime_over v w hwv hΔ_ul
  have hcL_root : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
      (bivTrunc c_L M d).eval (seqTrunc (fun n => algebraMap K L (y n)) M) :=
    seriesMap_root (algebraMap K L) hroot
  have hcT_mon : IsMonicSeries c_T d := isMonicSeries_seriesScaleT π_T hcL_mon
  have hcT_Δstr : StrictUnitLeading (w.valuation L) (seriesDiscCoeff c_T d) ν :=
    strictUnitLeading_of_seriesScaleT (w.valuation L) hπT_ne hπT_lt hcL_Δul
  have hcT_root : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
      (bivTrunc c_T M d).eval (seqTrunc (fun n => π_T ^ n * algebraMap K L (y n)) M) :=
    seriesScaleT_root π_T hcL_root
  have hcT_Δul := hcT_Δstr.isUnitLeading
  obtain ⟨hc₁_mon, hc₁_val, _, _, _, _, hc₁_root⟩ :=
    seriesScaleY_unitDisc (w.valuation L) hd hπY_ne hcT_mon hcT_bound
      hcT_Δul.1 hcT_Δul.2.1 hcT_Δul.2.2 hcT_root
  have hc₁_Δstr : StrictUnitLeading (w.valuation L) (seriesDiscCoeff c₁ d) ν :=
    strictUnitLeading_of_seriesScaleY (w.valuation L) hd hπY_ne hcT_mon hcT_bound hcT_Δstr hcT_root
  -- Helper expressing `valToRat (w (c₁ j k)) ^ b` directly as a ratio.
  have hc₁_val_pow : ∀ j < d, ∀ k : ℕ,
      (valToRat (w.valuation L (c₁ j k))) ^ b * (ρ_star ^ ((d - j) * a)) ^ e =
        ((valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b) ^ e := by
    intro j hj k
    have hc₁_eq : c₁ j k = π_Y⁻¹ ^ (d - j) * c_T j k := by
      simp [c₁, seriesScaleY, show j ≤ d by omega]
    rw [hc₁_eq, map_mul, map_mul, mul_pow, ← hdenom_eq j hj, ← hterm_eq j hj k]
    have hinv : π_Y⁻¹ ^ (d - j) * π_Y ^ (d - j) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hπY_ne, one_pow]
    rw [mul_right_comm, ← mul_pow, ← map_mul, ← map_mul, hinv, map_one, map_one, one_pow, one_mul]
  -- Step 7: Verify all fields of `StrictUnitLeadingCornerModel d`.
  have hwfac : w.valuation L (d.factorial : L) = 1 := by
    have hcast : (d.factorial : L) = algebraMap K L (d.factorial : K) :=
      (map_natCast (algebraMap K L) d.factorial).symm
    rw [hcast]
    exact (val_eq_one_iff_of_prime_over v w hwv (d.factorial : K)).mpr hvfac
  have hc₁_tr : ∀ k, c₁ (d - 1) k = 0 := by
    intro k
    simp only [c₁, c_T, c_L, seriesScaleY, seriesScaleT, seriesMap, show d - 1 ≤ d by omega,
      ↓reduceIte, htr k, map_zero, mul_zero]
  have habove_lt : ∀ j < d, ∀ k : ℕ, (d - j) * a < b * k → w.valuation L (c₁ j k) < 1 := by
    intro j hj k hgt
    rw [← valToRat_lt_one_iff, ← pow_lt_iff_withZero_rat hb, one_pow]
    have hden_pos : (0 : WithZero (Multiplicative ℚ)) < (ρ_star ^ ((d - j) * a)) ^ e :=
      pow_pos (pow_pos hρ_pos _) e
    have hmul_lt : (valToRat (w.valuation L (c₁ j k))) ^ b * (ρ_star ^ ((d - j) * a)) ^ e <
        1 * (ρ_star ^ ((d - j) * a)) ^ e := by
      rw [hc₁_val_pow j hj k, one_mul, pow_lt_iff_withZero_rat he_pos]
      have hc_le : valToRat (v.valuation K (c j k)) ≤ 1 :=
        (valToRat_le_one_iff _).mpr (hc_val j k)
      have hpow_lt : ρ_star ^ (b * k) < ρ_star ^ ((d - j) * a) := by
        have hsplit : b * k = (d - j) * a + (b * k - (d - j) * a) := by omega
        rw [hsplit, pow_add]
        calc ρ_star ^ ((d - j) * a) * ρ_star ^ (b * k - (d - j) * a)
            < ρ_star ^ ((d - j) * a) * 1 :=
              mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hρ_lt (by omega)) (pow_pos hρ_pos _)
          _ = ρ_star ^ ((d - j) * a) := mul_one _
      calc (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b
          ≤ (1 * ρ_star ^ k) ^ b :=
            pow_le_pow_left' (mul_le_mul_of_nonneg_right hc_le zero_le) b
        _ = ρ_star ^ (b * k) := by rw [one_mul, ← pow_mul, mul_comm]
        _ < ρ_star ^ ((d - j) * a) := hpow_lt
    by_contra hge
    push Not at hge
    exact not_le_of_gt hmul_lt (mul_le_mul_of_nonneg_right hge zero_le)
  have htop_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ w.valuation L (c₁ j k) = 1 := by
    obtain ⟨j, hj, k, hbk, hval⟩ := hface_unit
    refine ⟨j, hj, k, hbk, ?_⟩
    rw [← valToRat_eq_one_iff]
    apply pow_inj_withZero_rat hb
    rw [one_pow]
    have hden_ne : (ρ_star ^ ((d - j) * a)) ^ e ≠ 0 :=
      ne_of_gt (pow_pos (pow_pos hρ_pos _) e)
    have hmul_eq : (valToRat (w.valuation L (c₁ j k))) ^ b * (ρ_star ^ ((d - j) * a)) ^ e =
        1 * (ρ_star ^ ((d - j) * a)) ^ e := by
      rw [hc₁_val_pow j hj k, one_mul, hval, map_one, one_mul, ← pow_mul, ← pow_mul, ← mul_assoc,
        mul_comm k b, hbk, pow_mul]
    exact mul_right_cancel₀ hden_ne hmul_eq
  have hlow_unit : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ w.valuation L (c₁ j k) = 1 := by
    obtain ⟨j, hj, k, hbk, _, heq⟩ := hρ_eq
    refine ⟨j, hj, k, hbk, ?_⟩
    rw [← valToRat_eq_one_iff]
    apply pow_inj_withZero_rat hb
    rw [one_pow]
    have hden_ne : (ρ_star ^ ((d - j) * a)) ^ e ≠ 0 :=
      ne_of_gt (pow_pos (pow_pos hρ_pos _) e)
    have hmul_eq : (valToRat (w.valuation L (c₁ j k))) ^ b * (ρ_star ^ ((d - j) * a)) ^ e =
        1 * (ρ_star ^ ((d - j) * a)) ^ e := by
      rw [hc₁_val_pow j hj k, one_mul, heq]
    exact mul_right_cancel₀ hden_ne hmul_eq
  have hgrowth : GeometricBound (w.valuation L) c₁ d := by
    refine geometricBound_scale hπT_ne hπY_ne hπT_lt hcL_val ?_
    intro j hj k
    simp [c₁, c_T, seriesScaleY, seriesScaleT, hj.le]
  exact ⟨{
    L := L
    instField := inferInstance
    instNF := inferInstance
    w := w
    ν := ν
    a := a
    b := b
    c₁ := c₁
    y₁ := y₁
    ha := ha
    hb := hb
    hbd := hbd
    hcop := hcop
    hwfac := hwfac
    hc₁_mon := hc₁_mon
    hc₁_val := hc₁_val
    hc₁_tr := hc₁_tr
    hΔ₁_str := hc₁_Δstr
    habove_lt := habove_lt
    htop_unit := htop_unit
    hlow_unit := hlow_unit
    hroot₁ := hc₁_root
  }, rfl, rfl, hgrowth⟩

/-- Compatibility interface. The full rescaling result also gives geometric decay. -/
theorem exists_corner_rescale_of_subpolygon_with_slope
    {d : ℕ} (hd : 1 ≤ d)
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν a b : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbd : b ≤ d) (hcop : Nat.Coprime a b)
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (htr : ∀ k, c (d - 1) k = 0)
    (hface_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v.valuation K (c j k) = 1)
    {ρ_star : WithZero (Multiplicative ℚ)}
    (hρ_pos : 0 < ρ_star) (hρ_lt : ρ_star < 1)
    (hρ_le : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a →
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b ≤ ρ_star ^ ((d - j) * a))
    (hρ_eq : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0 ∧
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b = ρ_star ^ ((d - j) * a))
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ N : StrictUnitLeadingCornerModel d, N.a = a ∧ N.b = b := by
  obtain ⟨N, ha', hb', _⟩ := exists_geometric_corner_rescale hd v ha hb hbd hcop
    hvfac hc_mon hc_val htr hface_unit hρ_pos hρ_lt hρ_le hρ_eq hΔ_ul hroot
  exact ⟨N, ha', hb'⟩

/-- Original public interface, forgetting the two slope coordinates. -/
theorem exists_corner_rescale_of_subpolygon
    {d : ℕ} (hd : 1 ≤ d)
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν a b : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbd : b ≤ d) (hcop : Nat.Coprime a b)
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (htr : ∀ k, c (d - 1) k = 0)
    (hface_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v.valuation K (c j k) = 1)
    {ρ_star : WithZero (Multiplicative ℚ)}
    (hρ_pos : 0 < ρ_star) (hρ_lt : ρ_star < 1)
    (hρ_le : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a →
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b ≤ ρ_star ^ ((d - j) * a))
    (hρ_eq : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0 ∧
      (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b = ρ_star ^ ((d - j) * a))
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    Nonempty (StrictUnitLeadingCornerModel d) := by
  obtain ⟨N, _, _⟩ := exists_corner_rescale_of_subpolygon_with_slope hd v ha hb hbd hcop
    hvfac hc_mon hc_val htr hface_unit hρ_pos hρ_lt hρ_le hρ_eq hΔ_ul hroot
  exact ⟨N⟩

end CornerRescale

end Smale5
