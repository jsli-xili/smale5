/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.DiskRadiusSup
import Smale5.Series.GeneralTameInduction

/-! # The Newton polygon at unit radius

The unit face controls the tame coefficient estimates. The other cases reduce to a
smaller part of the Newton polygon.
-/

open scoped BigOperators Classical
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. Minimal Unit Newton Slope (All `d ≥ 1`, All Places) -/

section MinimalUnitSlope

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Minimal Unit Newton Slope Extraction**:
for any `v`-integral series `c` of degree `d ≥ 1` with `∀ j < d, v (c j 0) < 1` and
`∃ j < d, ∃ k, v (c j k) = 1`, there exist coprime `a, b : ℕ` (`1 ≤ a`, `1 ≤ b ≤ d`) such that:
- every term `(j, k)` strictly below slope `a / b` (`b * k < (d - j) * a`) satisfies `v (c j k) < 1`,
- at least one term `(j, k)` on the face (`b * k = (d - j) * a`) satisfies `v (c j k) = 1`. -/
theorem exists_minimal_unit_newton_slope
    (v : Valuation K Γ₀) {d : ℕ} {c : ℕ → ℕ → K}
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hlt0 : ∀ j < d, v (c j 0) < 1)
    (hunit : ∃ j < d, ∃ k, v (c j k) = 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧
      (∀ j < d, ∀ k : ℕ, b * k < (d - j) * a → v (c j k) < 1) ∧
      (∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v (c j k) = 1) := by
  let S : Finset ℕ := (Finset.range d).filter (fun j => ∃ k, v (c j k) = 1)
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj, k, hk⟩ := hunit
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, k, hk⟩⟩
  let minIdx : ℕ → ℕ := fun j =>
    if h : ∃ k, v (c j k) = 1 then Nat.find h else 0
  have hminIdx_spec : ∀ j ∈ S, v (c j (minIdx j)) = 1 ∧
      (∀ k < minIdx j, v (c j k) < 1) ∧ 1 ≤ minIdx j := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_ex : ∃ k, v (c j k) = 1 := (Finset.mem_filter.mp hj).2
    have hspec : v (c j (minIdx j)) = 1 := by
      dsimp only [minIdx]
      rw [dite_eq_left hj_ex]
      exact Nat.find_spec hj_ex
    have hlt_prev : ∀ k < minIdx j, v (c j k) < 1 := by
      intro k hk
      dsimp only [minIdx] at hk
      rw [dite_eq_left hj_ex] at hk
      exact lt_of_le_of_ne (hc_val j k) (Nat.find_min hj_ex hk)
    have hpos : 1 ≤ minIdx j := by
      by_contra h0
      have hz : minIdx j = 0 := by omega
      rw [hz] at hspec
      exact ne_of_lt (hlt0 j hj_lt) hspec
    exact ⟨hspec, hlt_prev, hpos⟩
  let slope : ℕ → ℚ := fun j => (minIdx j : ℚ) / ((d - j : ℕ) : ℚ)
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image S slope hS_ne
  have hj₀_lt : j₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_mem).1
  obtain ⟨hval₀, _, hpos₀⟩ := hminIdx_spec j₀ hj₀_mem
  let g : ℕ := Nat.gcd (minIdx j₀) (d - j₀)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (d - j₀) (by omega)
  let a : ℕ := minIdx j₀ / g
  let b : ℕ := (d - j₀) / g
  have hga : g * a = minIdx j₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = d - j₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by
    rw [ha0, mul_zero] at hga
    omega
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by
    rw [hb0, mul_zero] at hgb
    omega
  have hb_le : b ≤ d := by
    calc b ≤ g * b := Nat.le_mul_of_pos_left b hg_pos
      _ = d - j₀ := hgb
      _ ≤ d := Nat.sub_le d j₀
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hface₀ : b * minIdx j₀ = (d - j₀) * a := by
    have h1 : g * (b * minIdx j₀) = g * ((d - j₀) * a) := by
      calc g * (b * minIdx j₀) = (g * b) * minIdx j₀ := by ring
        _ = (d - j₀) * (g * a) := by rw [hgb, hga]
        _ = g * ((d - j₀) * a) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  refine ⟨a, b, ha_pos, hb_pos, hb_le, hcop, ?_, j₀, hj₀_lt, minIdx j₀, hface₀, hval₀⟩
  intro j hj k hlt
  by_contra hge
  have hv1 : v (c j k) = 1 := le_antisymm (hc_val j k) (le_of_not_gt hge)
  have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, k, hv1⟩
  have hle_slope : slope j₀ ≤ slope j := hj₀_min j hj_mem
  have hmin_le : minIdx j ≤ k := by
    by_contra hgt
    push Not at hgt
    exact ne_of_lt ((hminIdx_spec j hj_mem).2.1 k hgt) hv1
  have hdj_pos : (0 : ℚ) < ((d - j : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hdj0_pos : (0 : ℚ) < ((d - j₀ : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hb_qpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsl0 : slope j₀ = (a : ℚ) / (b : ℚ) := by
    dsimp only [slope]
    rw [div_eq_div_iff (ne_of_gt hdj0_pos) (ne_of_gt hb_qpos)]
    have hcomm : minIdx j₀ * b = a * (d - j₀) := by
      rw [mul_comm, hface₀, mul_comm]
    exact_mod_cast hcomm
  have hsl_le : (a : ℚ) / (b : ℚ) ≤ (k : ℚ) / ((d - j : ℕ) : ℚ) := by
    calc (a : ℚ) / (b : ℚ) = slope j₀ := hsl0.symm
      _ ≤ slope j := hle_slope
      _ = (minIdx j : ℚ) / ((d - j : ℕ) : ℚ) := rfl
      _ ≤ (k : ℚ) / ((d - j : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin_le) (le_of_lt hdj_pos)
  rw [div_le_div_iff₀ hb_qpos hdj_pos] at hsl_le
  have hnat_le : a * (d - j) ≤ k * b := by exact_mod_cast hsl_le
  rw [mul_comm a, mul_comm k] at hnat_le
  omega

end MinimalUnitSlope

/-! ### 2. General-Degree Clean-Face Tame Closure (`∀ d ≥ 3`) -/

section CleanFaceTameClosure

/-- **General-Degree Clean-Face Tame Integrality (`∀ d ≥ 3`)**:
assuming `hIH` on `< d`, whenever `c` satisfies the hypotheses of `TameSingleClusterCoreHyp d`
and has **no** nonzero terms strictly below its minimal unit Newton slope `(a, b)`, every formal
root `y` of `c` is unconditionally `v`-integral (`∀ n, v (y n) ≤ 1`). -/
theorem tameIntegralityForDeg_of_no_subpolygon_terms
    {d : ℕ} (hd : 3 ≤ d)
    (hIH : ∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d')
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν a b : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (htr : ∀ k, c (d - 1) k = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hb : 1 ≤ b)
    (hclean : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a → c j k = 0)
    (hface_unit : ∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v.valuation K (c j k) = 1) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  -- Step 1: Ramify `T = U^b`.
  obtain ⟨hc₁_mon, hc₁_val, _, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ :=
    seriesRamifyT_unitDisc (v.valuation K) hb hc_mon hc_val hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  set c₁ := seriesRamifyT b c
  set y₁ : ℕ → K := fun n => if b ∣ n then y (n / b) else 0
  -- Step 2: Verify vanishing below slope `a` for `c₁`.
  have hvan₁ : ∀ j < d, ∀ m < (d - j) * a, c₁ j m = 0 := by
    intro j hj m hm
    dsimp only [c₁, seriesRamifyT]
    by_cases hdiv : b ∣ m
    · rw [ite_eq_left hdiv]
      exact hclean j hj (m / b) (by rwa [Nat.mul_div_cancel' hdiv])
    · rw [ite_eq_right hdiv]
  -- Step 3: Blow up `Y = U^a * Z`.
  obtain ⟨_, hc₂_mon, hc₂_val, _, hΔ₂_ne, hΔ₂_lt, hΔ₂_unit, hy₁_zero, hroot₂⟩ :=
    seriesBlowupY_unitDisc (v.valuation K) (by omega : 1 ≤ d) hc₁_mon hc₁_val hvan₁
      hΔ₁_ne hΔ₁_lt hΔ₁_unit hroot₁
  set c₂ := seriesBlowupY a d c₁
  set y₂ : ℕ → K := fun n => y₁ (n + a)
  -- Step 4: Verify trace-zero (`v(c₂ (d - 1) 0) < 1`) and unit constant term (`∃ j < d, v(c₂ j 0) = 1`).
  have hc₂_tr0 : v.valuation K (c₂ (d - 1) 0) < 1 := by
    have h0 : c₂ (d - 1) 0 = 0 := by
      dsimp only [c₂, seriesBlowupY, c₁, seriesRamifyT]
      rw [ite_eq_left (by omega : d - 1 ≤ d)]
      split_ifs
      · exact htr _
      · rfl
    rw [h0, map_zero]
    exact zero_lt_one
  have hc₂_unit0 : ∃ j < d, v.valuation K (c₂ j 0) = 1 := by
    obtain ⟨j₀, hj₀, k₀, hbk₀, hv₀⟩ := hface_unit
    refine ⟨j₀, hj₀, ?_⟩
    have hcoeff : c₂ j₀ 0 = c j₀ k₀ := by
      dsimp only [c₂, seriesBlowupY, c₁, seriesRamifyT]
      rw [ite_eq_left (by omega : j₀ ≤ d), zero_add, ← hbk₀,
        ite_eq_left (dvd_mul_right b k₀), Nat.mul_div_cancel_left k₀ (by omega)]
    rwa [hcoeff]
  -- Step 5: Apply the general-degree unit-constant Hensel splitting step (`tameIntegralityForDeg_of_unit_const`).
  have hy₂_le : ∀ n : ℕ, v.valuation K (y₂ n) ≤ 1 :=
    tameIntegralityForDeg_of_unit_const (by omega : 2 ≤ d) hIH v hvfac hc₂_mon hc₂_val
      hc₂_tr0 hc₂_unit0 ⟨hΔ₂_ne, hΔ₂_lt, hΔ₂_unit⟩ hroot₂
  -- Step 6: Pull back `v`-integrality from `y₂` to `y₁` and then to `y`.
  intro m
  by_cases hbm : b * m < a
  · have hz := hy₁_zero (b * m) hbm
    dsimp only [y₁] at hz
    rw [ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega)] at hz
    rw [hz, map_zero]
    exact zero_le
  · have hle : a ≤ b * m := by omega
    have hspec := hy₂_le (b * m - a)
    have heq : y₂ (b * m - a) = y m := by
      dsimp only [y₂, y₁]
      rw [Nat.sub_add_cancel hle, ite_eq_left (dvd_mul_right b m),
        Nat.mul_div_cancel_left m (by omega)]
    rwa [heq] at hspec

end CleanFaceTameClosure

/-! ### 3. Exact Rational Sub-Polygon Corner Radius (All `d ≥ 1`, All Places) -/

section SubpolygonCornerRadius

variable {K : Type*} [Field K]

/-- **Exact Rational Sub-Polygon Transition Radius**:
if `c` is `v`-integral of degree `d ≥ 1` with minimal unit Newton slope `(a, b)` (`1 ≤ a`, `1 ≤ b`),
every sub-polygon term (`j < d`, `b * k < (d - j) * a`) satisfies `v (c j k) < 1`, and at least one
sub-polygon term is nonzero, then there exists an exact rational radius
`ρ_* : WithZero (Multiplicative ℚ)` with `0 < ρ_* < 1` such that:
- every sub-polygon term `(j, k)` satisfies
  `(valToRat (v (c j k)) * ρ_* ^ k) ^ b ≤ ρ_* ^ ((d - j) * a)`, and
- at least one sub-polygon term `(j₁, k₁)` attains **exact equality**
  `(valToRat (v (c j₁ k₁)) * ρ_* ^ k₁) ^ b = ρ_* ^ ((d - j₁) * a)`. -/
theorem exists_subpolygon_corner_radius
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d a b : ℕ} {c : ℕ → ℕ → K}
    (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsub_lt : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a → v (c j k) < 1)
    (hsub_ne : ∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0) :
    ∃ ρ_star : WithZero (Multiplicative ℚ),
      0 < ρ_star ∧ ρ_star < 1 ∧
      (∀ j < d, ∀ k : ℕ, b * k < (d - j) * a →
        (valToRat (v (c j k)) * ρ_star ^ k) ^ b ≤ ρ_star ^ ((d - j) * a)) ∧
      (∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0 ∧
        (valToRat (v (c j k)) * ρ_star ^ k) ^ b = ρ_star ^ ((d - j) * a)) := by
  -- Every sub-polygon pair `(j, k)` lies in the finite box `Finset.range d ×ˢ Finset.range (d * a)`.
  let box : Finset (ℕ × ℕ) :=
    (Finset.range d ×ˢ Finset.range (d * a)).filter
      (fun p => b * p.2 < (d - p.1) * a ∧ c p.1 p.2 ≠ 0)
  have hmem_box : ∀ j k, j < d → b * k < (d - j) * a → c j k ≠ 0 → (j, k) ∈ box := by
    intro j k hj hbk hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
      Finset.mem_range.mpr ?_⟩, hbk, hne⟩
    calc k ≤ b * k := Nat.le_mul_of_pos_left k (by omega)
      _ < (d - j) * a := hbk
      _ ≤ d * a := Nat.mul_le_mul_right a (Nat.sub_le d j)
  have hbox_ne : box.Nonempty := by
    obtain ⟨j, hj, k, hbk, hne⟩ := hsub_ne
    exact ⟨(j, k), hmem_box j k hj hbk hne⟩
  -- For each `(j, k) ∈ box`, let `addVal (j, k) : ℤ` be `toAdd` of `v (c j k) < 1`, so `addVal < 0`.
  -- The exact balancing log-radius is `q(j, k) = (-addVal * b) / ((d - j) * a - b * k) > 0`.
  let addVal : ℕ × ℕ → ℤ := fun p =>
    match v (c p.1 p.2) with
    | 0 => 0
    | WithZero.coe z => Multiplicative.toAdd z
  have haddVal_eq : ∀ p ∈ box,
      valToRat (v (c p.1 p.2)) = WithZero.coe (Multiplicative.ofAdd (addVal p : ℚ)) ∧
      addVal p < 0 := by
    intro p hp
    have hfilt := Finset.mem_filter.mp hp
    have hj : p.1 < d := Finset.mem_range.mp (Finset.mem_product.mp hfilt.1).1
    have hlt := hsub_lt p.1 hj p.2 hfilt.2.1
    have hne : v (c p.1 p.2) ≠ 0 := (Valuation.ne_zero_iff v).mpr hfilt.2.2
    cases hv : v (c p.1 p.2) with
    | zero => exact False.elim (hne hv)
    | coe z =>
      have hz_neg : Multiplicative.toAdd z < 0 := by
        rw [hv] at hlt
        exact WithZero.coe_lt_coe.mp hlt
      have hadd_eq : addVal p = Multiplicative.toAdd z := by
        dsimp only [addVal]; rw [hv]
      refine ⟨?_, by rwa [hadd_eq]⟩
      rw [hadd_eq]
      rw [← ofAdd_toAdd z]
      rfl
  let logQ : ℕ × ℕ → ℚ := fun p =>
    (-(addVal p : ℚ) * (b : ℚ)) / (((d - p.1) * a - b * p.2 : ℕ) : ℚ)
  -- Pick `p₀ ∈ box` **minimizing** `logQ p` (equivalently **maximizing** `ρ = exp(-logQ p)`).
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image box logQ hbox_ne
  have hp₀_filt := Finset.mem_filter.mp hp₀_mem
  have hp₀_j : p₀.1 < d := Finset.mem_range.mp (Finset.mem_product.mp hp₀_filt.1).1
  have hp₀_bk : b * p₀.2 < (d - p₀.1) * a := hp₀_filt.2.1
  have hp₀_ne : c p₀.1 p₀.2 ≠ 0 := hp₀_filt.2.2
  obtain ⟨hval₀, hneg₀⟩ := haddVal_eq p₀ hp₀_mem
  have hden₀_pos : (0 : ℚ) < (((d - p₀.1) * a - b * p₀.2 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (by omega)
  have hq₀_pos : 0 < logQ p₀ := by
    dsimp only [logQ]
    refine div_pos ?_ hden₀_pos
    have h1 : (0 : ℚ) < -(addVal p₀ : ℚ) := by
      have : (addVal p₀ : ℚ) < 0 := Int.cast_lt_zero.mpr hneg₀
      linarith
    exact mul_pos h1 (Nat.cast_pos.mpr (by omega))
  let ρ_star : WithZero (Multiplicative ℚ) := ratRadius (logQ p₀)
  -- Helper: compute `(valToRat (v (c j k)) * (ratRadius q)^k)^b` vs `(ratRadius q)^((d - j) * a)`.
  have hpow_lhs : ∀ p ∈ box,
      (valToRat (v (c p.1 p.2)) * ρ_star ^ p.2) ^ b =
        WithZero.coe (Multiplicative.ofAdd ((b : ℚ) * ((addVal p : ℚ) - (p.2 : ℚ) * logQ p₀))) := by
    intro p hp
    obtain ⟨hval_p, _⟩ := haddVal_eq p hp
    rw [hval_p]
    dsimp only [ρ_star]
    rw [ratRadius_pow]
    change (WithZero.coe (Multiplicative.ofAdd (addVal p : ℚ)) *
      WithZero.coe (Multiplicative.ofAdd (-((p.2 : ℚ) * logQ p₀)))) ^ b = _
    rw [← WithZero.coe_mul, ← WithZero.coe_pow]
    congr 1
    change Multiplicative.ofAdd ((b : ℤ) • ((addVal p : ℚ) + -((p.2 : ℚ) * logQ p₀))) = _
    congr 1
    rw [zsmul_eq_mul, Int.cast_natCast]
    ring
  have hpow_rhs : ∀ j : ℕ,
      ρ_star ^ ((d - j) * a) =
        WithZero.coe (Multiplicative.ofAdd (-(((d - j) * a : ℕ) : ℚ) * logQ p₀)) := by
    intro j
    dsimp only [ρ_star]
    rw [ratRadius_pow]
    unfold ratRadius
    congr 2
    ring
  refine ⟨ρ_star, ratRadius_pos (logQ p₀), (ratRadius_lt_one_iff (logQ p₀)).mpr hq₀_pos, ?_, ?_⟩
  · intro j hj k hbk
    by_cases hcz : c j k = 0
    · rw [hcz, map_zero, map_zero, zero_mul, zero_pow (by omega)]
      exact zero_le
    · have hp_mem : (j, k) ∈ box := hmem_box j k hj hbk hcz
      rw [hpow_lhs (j, k) hp_mem, hpow_rhs j, WithZero.coe_le_coe]
      change (b : ℚ) * ((addVal (j, k) : ℚ) - (k : ℚ) * logQ p₀) ≤
        -(((d - j) * a : ℕ) : ℚ) * logQ p₀
      have hmin_le : logQ p₀ ≤ logQ (j, k) := hp₀_min (j, k) hp_mem
      have hden_pos : (0 : ℚ) < (((d - j) * a - b * k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have hsub_cast : (((d - j) * a - b * k : ℕ) : ℚ) =
          (((d - j) * a : ℕ) : ℚ) - (b : ℚ) * (k : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hbk), Nat.cast_mul, Nat.cast_mul]
      dsimp only [logQ] at hmin_le
      rw [le_div_iff₀ hden_pos, hsub_cast] at hmin_le
      linarith
  · refine ⟨p₀.1, hp₀_j, p₀.2, hp₀_bk, hp₀_ne, ?_⟩
    rw [hpow_lhs p₀ hp₀_mem, hpow_rhs p₀.1]
    congr 2
    have hsub_cast : (((d - p₀.1) * a - b * p₀.2 : ℕ) : ℚ) =
        (((d - p₀.1) * a : ℕ) : ℚ) - (b : ℚ) * (p₀.2 : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hp₀_bk), Nat.cast_mul, Nat.cast_mul]
    have hmul : logQ p₀ * ((((d - p₀.1) * a : ℕ) : ℚ) - (b : ℚ) * (p₀.2 : ℚ)) =
        -(addVal p₀ : ℚ) * (b : ℚ) := by
      rw [← hsub_cast]
      dsimp only [logQ]
      exact div_mul_cancel₀ _ (ne_of_gt hden₀_pos)
    linarith

/-- **General-Degree Tame Single-Cluster Dichotomy (`∀ d ≥ 3`)**:
under `hIH` on `< d`, every instance of `TameSingleClusterCoreHyp d` either has its formal root `y`
already unconditionally `v`-integral (`∀ n, v (y n) ≤ 1`), OR admits an explicit coprime minimal
unit Newton slope `(a, b)` (`1 ≤ a`, `1 ≤ b ≤ d`) and an exact rational sub-polygon corner radius
`ρ_* ∈ (0, 1)` where at least one nonzero sub-polygon term balances the unit Newton face. -/
theorem tameSingleClusterCore_dichotomy
    {d : ℕ} (hd : 3 ≤ d)
    (hIH : ∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d')
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (htr : ∀ k, c (d - 1) k = 0)
    (hlt0 : ∀ j < d, v.valuation K (c j 0) < 1)
    (hunit : ∃ j < d, ∃ k, v.valuation K (c j k) = 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    (∀ n : ℕ, v.valuation K (y n) ≤ 1) ∨
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ b ≤ d ∧ Nat.Coprime a b ∧
      (∀ j < d, ∀ k : ℕ, b * k < (d - j) * a → v.valuation K (c j k) < 1) ∧
      (∃ j < d, ∃ k : ℕ, b * k = (d - j) * a ∧ v.valuation K (c j k) = 1) ∧
      ∃ ρ_star : WithZero (Multiplicative ℚ),
        0 < ρ_star ∧ ρ_star < 1 ∧
        (∀ j < d, ∀ k : ℕ, b * k < (d - j) * a →
          (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b ≤ ρ_star ^ ((d - j) * a)) ∧
        (∃ j < d, ∃ k : ℕ, b * k < (d - j) * a ∧ c j k ≠ 0 ∧
          (valToRat (v.valuation K (c j k)) * ρ_star ^ k) ^ b = ρ_star ^ ((d - j) * a))) := by
  obtain ⟨a, b, ha, hb, hbd, hcop, hbelow_lt, hface_unit⟩ :=
    exists_minimal_unit_newton_slope (v.valuation K) hc_val hlt0 hunit
  by_cases hclean : ∀ j < d, ∀ k : ℕ, b * k < (d - j) * a → c j k = 0
  · exact Or.inl (tameIntegralityForDeg_of_no_subpolygon_terms hd hIH v hvfac hc_mon hc_val
      htr hΔ_ul hroot hb hclean hface_unit)
  · push Not at hclean
    obtain ⟨ρ_star, hρ_pos, hρ_lt, hρ_le, hρ_eq⟩ :=
      exists_subpolygon_corner_radius (v.valuation K) ha hb hbelow_lt hclean
    exact Or.inr ⟨a, b, ha, hb, hbd, hcop, hbelow_lt, hface_unit,
      ρ_star, hρ_pos, hρ_lt, hρ_le, hρ_eq⟩

end SubpolygonCornerRadius

end Smale5
