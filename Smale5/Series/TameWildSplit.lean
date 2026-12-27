/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GeneralTameInduction
import Smale5.Series.GaussNormDisk
import Smale5.Series.DiscriminantODE

/-! # Tame and wild places

At a tame place the factorial of the degree is a unit. At a wild place its valuation
enters the radius bound. Together the two estimates give the bound for a normalized
cluster.
-/

namespace Smale5

open IsDedekindDomain NumberField

section TameWildSplit

/-- If `v (d! : K) < 1`, then some prime `p ≤ d` satisfies `v (p : K) < 1`. -/
theorem exists_prime_le_val_lt_one_of_factorial_lt_one
    {K : Type*} [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d : ℕ}
    (hfac : v (d.factorial : K) < 1) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ d ∧ v (p : K) < 1 := by
  by_contra hno
  push Not at hno
  -- Show by induction on `n` that every `n` whose prime factors all lie in `≤ d` has `v(n) = 1`.
  have hall_prime : ∀ p : ℕ, Nat.Prime p → p ≤ d → v (p : K) = 1 := fun p hp hpd =>
    le_antisymm (val_natCast_le_one v p) (hno p hp hpd)
  have hmul_eq : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, Nat.Prime p → p ∣ n → p ≤ d) →
      v (n : K) = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn0 hpf
      by_cases hn1 : n = 1
      · subst hn1; simp
      · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hpdvd
        have hm0 : m ≠ 0 := fun hm => hn0 (by simp [hm])
        have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
        have hpm_le : p ≤ d := hpf p hp (dvd_mul_right p m)
        have hvp : v (p : K) = 1 := hall_prime p hp hpm_le
        have hvm : v (m : K) = 1 := ih m hm_lt hm0 fun q hq hqm =>
          hpf q hq (dvd_mul_of_dvd_right hqm p)
        rw [Nat.cast_mul, map_mul, hvp, hvm, one_mul]
  have hdvd_fac_le : ∀ m p : ℕ, Nat.Prime p → p ∣ m.factorial → p ≤ m := by
    intro m
    induction m with
    | zero =>
      intro p hp hdvd
      rw [Nat.factorial_zero] at hdvd
      exact False.elim (hp.not_dvd_one hdvd)
    | succ m ihm =>
      intro p hp hdvd
      rw [Nat.factorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos m) h1
      · exact le_trans (ihm p hp h2) (Nat.le_succ m)
  have hv1 : v (d.factorial : K) = 1 :=
    hmul_eq d.factorial (Nat.factorial_ne_zero d) fun p hp hpdvd =>
      hdvd_fac_le d p hp hpdvd
  rw [hv1] at hfac
  exact lt_irrefl _ hfac

/-- **Wild-Prime Single-Cluster Radius Hypothesis**:
restricts `NormalizedSingleClusterHyp` strictly to wild places (`v (d! : K) < 1`, i.e.,
residue characteristic `p ≤ d`). -/
def WildSingleClusterHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (𝓞 K))
      (d ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
      3 ≤ d →
      v.valuation K (d.factorial : K) < 1 →
      IsMonicSeries c d →
      (∀ j k, v.valuation K (c j k) ≤ 1) →
      (∀ j < d, v.valuation K (c j 0) < 1) →
      (∃ j < d, ∃ k, v.valuation K (c j k) = 1) →
      (v.valuation K (d : K) = 1 → ∀ k, c (d - 1) k = 0) →
      seriesDiscCoeff c d ν ≠ 0 →
      (∀ k < ν, seriesDiscCoeff c d k = 0) →
      (∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
            v.valuation K (seriesDiscCoeff c d ν)) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B

/-- **General-Degree Tame + Wild Decomposition of `NormalizedSingleClusterHyp`**:
combining `∀ d ≥ 3, TameSingleClusterCoreHyp d` (tame places `v(d!) = 1`) with
`WildSingleClusterHyp` (wild places `v(d!) < 1`) yields `NormalizedSingleClusterHyp`. -/
theorem normalizedSingleClusterHyp_of_tame_and_wild
    (htame : ∀ d : ℕ, 3 ≤ d → TameSingleClusterCoreHyp d)
    (hwild : WildSingleClusterHyp) :
    NormalizedSingleClusterHyp := by
  have htame_all : ∀ d : ℕ, 1 ≤ d → TameIntegralityForDeg d :=
    tameIntegralityForDeg_all_of_core htame
  obtain ⟨C, e, hW⟩ := hwild
  refine ⟨C, e, ?_⟩
  intro K _ _ v d ν c y hd hc_mon hc_val hlt0 hunit htr hΔ_ne hΔ_lt hΔ_unit hroot
  by_cases hvfac : v.valuation K (d.factorial : K) = 1
  · -- Tame place (`v(d!) = 1`): exact `v`-integrality with sharp constant `B = 1`.
    have hy_int : ∀ n : ℕ, v.valuation K (y n) ≤ 1 :=
      htame_all d (by omega) K v ν c y hvfac hc_mon hc_val ⟨hΔ_ne, hΔ_lt, hΔ_unit⟩ hroot
    refine ⟨1, fun n => ?_⟩
    rw [map_pow, hvfac, one_pow, one_pow, mul_one]
    exact hy_int n
  · -- Wild place (`v(d!) < 1`): handled directly by `WildSingleClusterHyp`.
    have hvfac_lt : v.valuation K (d.factorial : K) < 1 :=
      lt_of_le_of_ne (val_natCast_le_one (v.valuation K) d.factorial) hvfac
    exact hW K v d ν c y hd hvfac_lt hc_mon hc_val hlt0 hunit htr hΔ_ne hΔ_lt hΔ_unit hroot

/-- **General-Degree Tame + Wild Reduction of `SeriesUnitDiscRadiusHyp`**. -/
theorem seriesUnitDiscRadiusHyp_of_tame_and_wild
    (htame : ∀ d : ℕ, 3 ≤ d → TameSingleClusterCoreHyp d)
    (hwild : WildSingleClusterHyp) :
    SeriesUnitDiscRadiusHyp :=
  seriesUnitDiscRadiusHyp_of_normalized (normalizedSingleClusterHyp_of_tame_and_wild htame hwild)

end TameWildSplit

section OpenDiskReduction

/-- **Positive-Radius Disk Boundedness** (all `d ≥ 1`, all `ν`, all places):
every formal root `y` of a monic `v`-integral series `c` with `seriesDiscCoeff c d ν ≠ 0` and
`∀ k < ν, seriesDiscCoeff c d k = 0` is disk-bounded on some explicit `0 < ρ₀ ≤ 1`. -/
theorem series_pos_radius_diskBounded
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hroot : ∀ M', (Polynomial.X : Polynomial K) ^ M' ∣ (bivTrunc c M' d).eval (seqTrunc y M')) :
    ∃ ρ₀ : WithZero (Multiplicative ℚ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 ∧ IsDiskBounded (v.valuation K) ρ₀ y := by
  obtain ⟨ρ, B, hρ_pos, hB⟩ :=
    series_positive_radius_of_disc_ne_zero v hd hc_mon hc_val hΔ_ne hΔ_lt hroot
  let ρ₀ : WithZero (Multiplicative ℚ) := min 1 (valToRat ρ)
  refine ⟨ρ₀, lt_min zero_lt_one ((valToRat_pos_iff ρ).mpr hρ_pos), min_le_left _ _,
    valToRat B, fun k => ?_⟩
  have hρ₀_le : ρ₀ ≤ valToRat ρ := min_le_right _ _
  calc valToRat (v.valuation K (y k)) * ρ₀ ^ k
      ≤ valToRat (v.valuation K (y k)) * (valToRat ρ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hρ₀_le k) zero_le
    _ = valToRat (v.valuation K (y k) * ρ ^ k) := by rw [map_mul, map_pow]
    _ ≤ valToRat B := (valToRat_le_iff _ _).mpr (hB k)

/-- **Open Unit-Disk Criterion for `TameSingleClusterCoreHyp d`**:
to establish `TameSingleClusterCoreHyp d` for any `d ≥ 3`, it suffices to prove open unit-disk
boundedness `∀ ρ ∈ (0, 1), IsDiskBounded (v.valuation K) ρ y`. -/
theorem tameSingleClusterCoreHyp_of_open_unit_disk
    {d : ℕ} (hd : 3 ≤ d)
    (hopen :
      (∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d') →
      ∀ (K : Type) [Field K] [NumberField K]
        (v : HeightOneSpectrum (𝓞 K))
        (ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
        v.valuation K (d.factorial : K) = 1 →
        IsMonicSeries c d →
        (∀ j k, v.valuation K (c j k) ≤ 1) →
        (∀ k, c (d - 1) k = 0) →
        (∀ j < d, v.valuation K (c j 0) < 1) →
        (∃ j < d, ∃ k, v.valuation K (c j k) = 1) →
        IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν →
        (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
        ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 →
          IsDiskBounded (v.valuation K) ρ y) :
    TameSingleClusterCoreHyp d := by
  intro hIH K _ _ v ν c y hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot
  exact series_open_unit_disk_implies_integral (v.valuation K) (by omega) hc_mon hc_val hroot
    (hopen hIH K v ν c y hvfac hc_mon hc_val htr hlt0 hunit hΔ_ul hroot)

/-- **Open-Disk Radius Criterion for `WildSingleClusterHyp`**:
to establish `WildSingleClusterHyp` with universal `(C, e)`, it suffices to prove open-disk
boundedness on `|T|_v < valToRat (v ((d!)^(C * (d + ν + 1)^e)))`, automatically yielding the
sharp constant `B = 1` in `WithZero (Multiplicative ℤ)`. -/
theorem wildSingleClusterHyp_of_open_disk_radius
    {C e : ℕ}
    (hopen :
      ∀ (K : Type) [Field K] [NumberField K]
        (v : HeightOneSpectrum (𝓞 K))
        (d ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
        3 ≤ d →
        v.valuation K (d.factorial : K) < 1 →
        IsMonicSeries c d →
        (∀ j k, v.valuation K (c j k) ≤ 1) →
        (∀ j < d, v.valuation K (c j 0) < 1) →
        (∃ j < d, ∃ k, v.valuation K (c j k) = 1) →
        (v.valuation K (d : K) = 1 → ∀ k, c (d - 1) k = 0) →
        seriesDiscCoeff c d ν ≠ 0 →
        (∀ k < ν, seriesDiscCoeff c d k = 0) →
        (∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
              v.valuation K (seriesDiscCoeff c d ν)) →
        (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
        ∀ ρ : WithZero (Multiplicative ℚ),
          0 < ρ →
          ρ < valToRat (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) →
          IsDiskBounded (v.valuation K) ρ y) :
    WildSingleClusterHyp := by
  refine ⟨C, e, ?_⟩
  intro K _ _ v d ν c y hd hvfac_lt hc_mon hc_val hlt0 hunit htr hΔ_ne hΔ_lt hΔ_unit hroot
  let r : WithZero (Multiplicative ℤ) :=
    v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [map_pow]
    refine pow_pos ?_ _
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff (v.valuation K)).mpr
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)))
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    rw [map_pow]
    exact pow_le_one' (val_natCast_le_one (v.valuation K) d.factorial) _
  have hsharp := series_open_disk_radius_implies_sharp_bound (v.valuation K) (by omega)
    hc_mon hc_val hroot ((valToRat_pos_iff r).mpr hr_pos) ((valToRat_le_one_iff r).mpr hr_le)
    (hopen K v d ν c y hd hvfac_lt hc_mon hc_val hlt0 hunit htr hΔ_ne hΔ_lt hΔ_unit hroot)
  refine ⟨1, fun n => ?_⟩
  have hn := hsharp n
  rw [← map_pow valToRat, ← map_mul valToRat, valToRat_le_one_iff] at hn
  exact hn

end OpenDiskReduction

end Smale5
