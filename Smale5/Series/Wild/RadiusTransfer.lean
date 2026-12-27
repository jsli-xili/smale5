/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.CubicComplete

/-! # Radius estimates at wild places

Rescaling and translation convert bounds on a disk into coefficient bounds, including
the case in which the residue characteristic divides the degree.
-/

namespace Smale5

section DiskBoundedAlgebra

variable {K : Type*} [Field K]

/-- The zero series is bounded on every disk of radius `ρ`. -/
lemma isDiskBounded_zero (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℚ)) :
    IsDiskBounded v ρ (fun _ => 0) :=
  ⟨0, fun _ => by simp⟩

/-- A constant power series is bounded on every disk of radius `ρ`. -/
lemma isDiskBounded_const (v : Valuation K (WithZero (Multiplicative ℤ)))
    (ρ : WithZero (Multiplicative ℚ)) (a : K) :
    IsDiskBounded v ρ (fun n => if n = 0 then a else 0) := by
  refine ⟨valToRat (v a), fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Every `v`-integral series is bounded on every disk of radius `ρ ≤ 1`. -/
lemma isDiskBounded_of_integral (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} (hρ : ρ ≤ 1)
    {f : ℕ → K} (hf : ∀ n, v (f n) ≤ 1) :
    IsDiskBounded v ρ f := by
  refine ⟨1, fun k => ?_⟩
  have h1 : valToRat (v (f k)) ≤ 1 := (valToRat_le_one_iff _).mpr (hf k)
  exact mul_le_one' h1 (pow_le_one' hρ k)

/-- Monotonicity of `IsDiskBounded` in the radius: smaller radius preserves boundedness. -/
lemma isDiskBounded_mono (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ₁ ρ₂ : WithZero (Multiplicative ℚ)} (hρ : ρ₁ ≤ ρ₂)
    {f : ℕ → K} (hf : IsDiskBounded v ρ₂ f) :
    IsDiskBounded v ρ₁ f := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨B, fun k => ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hρ k) zero_le) (hB k)

/-- Scalar multiplication preserves `IsDiskBounded v ρ`. -/
lemma isDiskBounded_smul (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} (a : K)
    {f : ℕ → K} (hf : IsDiskBounded v ρ f) :
    IsDiskBounded v ρ (fun n => a * f n) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨valToRat (v a) * B, fun k => ?_⟩
  rw [map_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB k) zero_le

/-- Cauchy product preserves `IsDiskBounded v ρ`. -/
lemma isDiskBounded_cauchyMul (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {f g : ℕ → K} (hf : IsDiskBounded v ρ f) (hg : IsDiskBounded v ρ g) :
    IsDiskBounded v ρ (cauchyMul f g) := by
  obtain ⟨Bf, hBf⟩ := hf
  obtain ⟨Bg, hBg⟩ := hg
  refine ⟨Bf * Bg, fun k => ?_⟩
  have hsum : v (cauchyMul f g k) ≤
      Finset.sup' (Finset.range (k + 1)) (by simp) (fun i => v (f i * g (k - i))) := by
    change v (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) ≤ _
    exact Valuation.map_sum_le v (fun i hi =>
      Finset.le_sup' (f := fun j => v (f j * g (k - j))) hi)
  have hrat : valToRat (v (cauchyMul f g k)) ≤
      Finset.sup' (Finset.range (k + 1)) (by simp) (fun i => valToRat (v (f i * g (k - i)))) := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (k + 1)).Nonempty)
      (fun j => v (f j * g (k - j)))
    rw [hmax] at hsum
    exact le_trans ((valToRat_le_iff _ _).mpr hsum)
      (Finset.le_sup' (f := fun j => valToRat (v (f j * g (k - j)))) hi)
  calc valToRat (v (cauchyMul f g k)) * ρ ^ k
      ≤ (Finset.sup' (Finset.range (k + 1)) (by simp)
          (fun i => valToRat (v (f i * g (k - i))))) * ρ ^ k :=
        mul_le_mul_of_nonneg_right hrat zero_le
    _ ≤ Bf * Bg := by
        obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' (by simp : (Finset.range (k + 1)).Nonempty)
          (fun j => valToRat (v (f j * g (k - j))))
        rw [hmax]
        have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsplit : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hile]
        rw [map_mul, map_mul, hsplit]
        have hre : valToRat (v (f i)) * valToRat (v (g (k - i))) * (ρ ^ i * ρ ^ (k - i)) =
            (valToRat (v (f i)) * ρ ^ i) * (valToRat (v (g (k - i))) * ρ ^ (k - i)) := by exact mul_mul_mul_comm _ _ _ _
        rw [hre]
        exact mul_le_mul' (hBf i) (hBg (k - i))

/-- Cauchy powers preserve `IsDiskBounded v ρ`. -/
lemma isDiskBounded_cauchyPow (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {f : ℕ → K} (hf : IsDiskBounded v ρ f) (m : ℕ) :
    IsDiskBounded v ρ (cauchyPow f m) := by
  induction m with
  | zero =>
    simpa [cauchyPow] using isDiskBounded_const v ρ 1
  | succ m ih =>
    change IsDiskBounded v ρ (cauchyMul (cauchyPow f m) f)
    exact isDiskBounded_cauchyMul v ih hf

/-- Shifting indices preserves `IsDiskBounded v ρ` for every positive radius `ρ > 0`. -/
lemma isDiskBounded_shift (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} (hρ : 0 < ρ)
    {f : ℕ → K} (hf : IsDiskBounded v ρ f) (k : ℕ) :
    IsDiskBounded v ρ (fun n => f (n + k)) := by
  obtain ⟨B, hB⟩ := hf
  have hρk : ρ ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hρ)
  refine ⟨B * (ρ ^ k)⁻¹, fun n => ?_⟩
  have h := hB (n + k)
  rw [pow_add] at h
  calc valToRat (v (f (n + k))) * ρ ^ n
      = (valToRat (v (f (n + k))) * (ρ ^ n * ρ ^ k)) * (ρ ^ k)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hρk, mul_one]
    _ ≤ B * (ρ ^ k)⁻¹ := mul_le_mul_of_nonneg_right h zero_le

end DiskBoundedAlgebra

section IntBoundBridge

variable {K : Type*} [Field K]

private lemma valToRat_pow (a : WithZero (Multiplicative ℤ)) (n : ℕ) :
    valToRat (a ^ n) = (valToRat a) ^ n :=
  map_pow valToRat a n

/-- Exact equivalence between `IsDiskBounded v (valToRat r)` and a uniform bound in
`WithZero (Multiplicative ℤ)`. -/
theorem isDiskBounded_iff_exists_int_bound
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (r : WithZero (Multiplicative ℤ)) (f : ℕ → K) :
    IsDiskBounded v (valToRat r) f ↔
      ∃ B : WithZero (Multiplicative ℤ), ∀ n : ℕ, v (f n) * r ^ n ≤ B := by
  constructor
  · rintro ⟨B, hB⟩
    rcases eq_or_ne B 0 with rfl | hBne
    · refine ⟨0, fun n => ?_⟩
      have h := hB n
      rw [← valToRat_pow, ← map_mul] at h
      exact (valToRat_le_iff _ _).mp (by simpa using h)
    · lift B to Multiplicative ℚ using hBne
      set q : ℚ := Multiplicative.toAdd B
      set z : ℤ := ⌈q⌉
      refine ⟨WithZero.coe (Multiplicative.ofAdd z), fun n => ?_⟩
      have h := hB n
      rw [← valToRat_pow, ← map_mul] at h
      have hz : (B : WithZero (Multiplicative ℚ)) ≤
          valToRat (WithZero.coe (Multiplicative.ofAdd z)) := by
        rw [valToRat_coe]
        exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (Int.le_ceil q))
      exact (valToRat_le_iff _ _).mp (le_trans h hz)
  · rintro ⟨B, hB⟩
    refine ⟨valToRat B, fun n => ?_⟩
    rw [← valToRat_pow, ← map_mul]
    exact (valToRat_le_iff _ _).mpr (hB n)

/-- Forward helper from `IsDiskBounded v (valToRat r)` to a uniform `WithZero (Multiplicative ℤ)`
radius bound. -/
theorem exists_int_bound_of_isDiskBounded
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {r : WithZero (Multiplicative ℤ)} {f : ℕ → K}
    (hf : IsDiskBounded v (valToRat r) f) :
    ∃ B : WithZero (Multiplicative ℤ), ∀ n : ℕ, v (f n) * r ^ n ≤ B :=
  (isDiskBounded_iff_exists_int_bound v r f).mp hf

end IntBoundBridge

section TransformationRadiusTransfer

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Scaling `Y = π * Z` (`y n = π * z n`) preserves every radius bound `r`. -/
theorem radius_bound_of_seriesScaleY
    (v : Valuation K Γ₀) {r : Γ₀} {π : K} {y z : ℕ → K}
    (hrel : ∀ n, y n = π * z n)
    (hz : ∃ B : Γ₀, ∀ n, v (z n) * r ^ n ≤ B) :
    ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := by
  obtain ⟨B, hB⟩ := hz
  refine ⟨v π * B, fun n => ?_⟩
  rw [hrel n, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB n) zero_le

/-- Ramifying `T ↦ T^e` (`e ≥ 1`, `z (e * n) = y n`) transfers a radius-`r` bound for `z`
to a radius-`r^e` bound for `y`. -/
theorem radius_bound_of_seriesRamifyT
    (v : Valuation K Γ₀) {e : ℕ} {r : Γ₀} {y z : ℕ → K}
    (hrel : ∀ n, z (e * n) = y n)
    (hz : ∃ B : Γ₀, ∀ n, v (z n) * r ^ n ≤ B) :
    ∃ B : Γ₀, ∀ n, v (y n) * (r ^ e) ^ n ≤ B := by
  obtain ⟨B, hB⟩ := hz
  refine ⟨B, fun n => ?_⟩
  rw [← hrel n, ← pow_mul]
  exact hB (e * n)

/-- Blowing up `Y = T^a * Z` (`∀ n < a, y n = 0`, `z n = y (n + a)`) preserves every
radius bound `r ≤ 1`. -/
theorem radius_bound_of_seriesBlowupY
    (v : Valuation K Γ₀) {a : ℕ} {r : Γ₀} (hr : r ≤ 1)
    {y z : ℕ → K}
    (hy_van : ∀ n < a, y n = 0)
    (hrel : ∀ n, z n = y (n + a))
    (hz : ∃ B : Γ₀, ∀ n, v (z n) * r ^ n ≤ B) :
    ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := by
  obtain ⟨B, hB⟩ := hz
  refine ⟨B, fun n => ?_⟩
  by_cases hna : n < a
  · rw [hy_van n hna, map_zero, zero_mul]; exact zero_le
  · have hn : n = (n - a) + a := by omega
    rw [hn, ← hrel (n - a), pow_add]
    calc v (z (n - a)) * (r ^ (n - a) * r ^ a)
        = (v (z (n - a)) * r ^ (n - a)) * r ^ a := by rw [mul_assoc]
      _ ≤ B * 1 := mul_le_mul' (hB (n - a)) (pow_le_one' hr a)
      _ = B := mul_one B

/-- Shifting `Y = Z + a` (`y n = z n + a n`) preserves every radius bound `r` satisfied by `a`. -/
theorem radius_bound_of_seriesShiftY
    (v : Valuation K Γ₀) {r : Γ₀} {y z a : ℕ → K}
    (hrel : ∀ n, y n = z n + a n)
    (ha : ∃ Ba : Γ₀, ∀ n, v (a n) * r ^ n ≤ Ba)
    (hz : ∃ Bz : Γ₀, ∀ n, v (z n) * r ^ n ≤ Bz) :
    ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := by
  obtain ⟨Ba, hBa⟩ := ha
  obtain ⟨Bz, hBz⟩ := hz
  refine ⟨max Bz Ba, fun n => ?_⟩
  rw [hrel n]
  calc v (z n + a n) * r ^ n
      ≤ max (v (z n)) (v (a n)) * r ^ n :=
        mul_le_mul_of_nonneg_right (Valuation.map_add v _ _) zero_le
    _ ≤ max (v (z n) * r ^ n) (v (a n) * r ^ n) := by
        rcases le_total (v (z n)) (v (a n)) with h | h
        · rw [max_eq_right h]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _
    _ ≤ max Bz Ba := max_le_max (hBz n) (hBa n)

/-- Tschirnhaus shift `Y = Z - c_{d-1} / d` preserves every radius bound `r ≤ 1` whenever
`c_{d-1}` is `v`-integral — **valid even at wild primes where `v(d) < 1`** because `(v d)⁻¹`
is absorbed into the uniform constant `B`. -/
theorem radius_bound_of_seriesTschirnhaus
    (v : Valuation K Γ₀) {d : ℕ} {r : Γ₀} (hr : r ≤ 1)
    {y z cd : ℕ → K}
    (hcd_int : ∀ n, v (cd n) ≤ 1)
    (hrel : ∀ n, y n = z n - (d : K)⁻¹ * cd n)
    (hz : ∃ Bz : Γ₀, ∀ n, v (z n) * r ^ n ≤ Bz) :
    ∃ B : Γ₀, ∀ n, v (y n) * r ^ n ≤ B := by
  obtain ⟨Bz, hBz⟩ := hz
  refine ⟨max Bz (v ((d : K)⁻¹)), fun n => ?_⟩
  rw [hrel n]
  have hterm : v ((d : K)⁻¹ * cd n) * r ^ n ≤ v ((d : K)⁻¹) := by
    rw [map_mul, mul_assoc]
    calc v ((d : K)⁻¹) * (v (cd n) * r ^ n)
        ≤ v ((d : K)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left (mul_le_one' (hcd_int n) (pow_le_one' hr n)) zero_le
      _ = v ((d : K)⁻¹) := mul_one _
  calc v (z n - (d : K)⁻¹ * cd n) * r ^ n
      ≤ max (v (z n)) (v ((d : K)⁻¹ * cd n)) * r ^ n :=
        mul_le_mul_of_nonneg_right (Valuation.map_sub v _ _) zero_le
    _ ≤ max (v (z n) * r ^ n) (v ((d : K)⁻¹ * cd n) * r ^ n) := by
        rcases le_total (v (z n)) (v ((d : K)⁻¹ * cd n)) with h | h
        · rw [max_eq_right h]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _
    _ ≤ max Bz (v ((d : K)⁻¹)) := max_le_max (hBz n) hterm

/-- If the scaled power series `n ↦ π ^ (a * n) * y n` is `v`-integral, then `y` satisfies
the exact radius bound `v (y n) * (v π) ^ (a * n) ≤ 1` for all `n`. -/
theorem radius_bound_of_integral_scaled_root
    (v : Valuation K Γ₀) {π : K} {a : ℕ} {y : ℕ → K}
    (hint : ∀ n : ℕ, v (π ^ (a * n) * y n) ≤ 1) :
    ∀ n : ℕ, v (y n) * ((v π) ^ a) ^ n ≤ 1 := by
  intro n
  have h := hint n
  rw [map_mul, map_pow, pow_mul, mul_comm] at h
  exact h

/-- Direct packaging lemma for `NormalizedSingleClusterHyp`: any `IsDiskBounded` bound at
radius `valToRat (v ((d! : K) ^ (C * (d + ν + 1) ^ e)))` immediately yields the exact
`WithZero (Multiplicative ℤ)` conclusion required by `NormalizedSingleClusterHyp`. -/
theorem normalized_radius_bound_of_diskBounded
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν C e : ℕ} {y : ℕ → K}
    (hdb : IsDiskBounded v (valToRat (v ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)))) y) :
    ∃ B : WithZero (Multiplicative ℤ),
      ∀ n : ℕ,
        v (y n) * (v ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B :=
  exists_int_bound_of_isDiskBounded v hdb

end TransformationRadiusTransfer

end Smale5
