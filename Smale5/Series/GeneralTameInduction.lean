/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.CubicCancel

/-! # Induction on the degree at tame places

Lower-degree integrality estimates apply to the factors obtained from a splitting of the
polynomial.
-/

namespace Smale5

open IsDedekindDomain NumberField

section GeneralTameInduction

/-- Divisibility inheritance of tameness: if `m ∣ n` and `v (n : K) = 1`, then `v (m : K) = 1`. -/
lemma val_natCast_eq_one_of_dvd {K : Type*} [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {m n : ℕ} (hdvd : m ∣ n) (hvn : v (n : K) = 1) :
    v (m : K) = 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hm_le : v (m : K) ≤ 1 := val_natCast_le_one v m
  have hq_le : v (q : K) ≤ 1 := val_natCast_le_one v q
  have hmul : v (m : K) * v (q : K) = 1 := by
    rw [← map_mul, ← Nat.cast_mul]; exact hvn
  refine le_antisymm hm_le ?_
  calc (1 : Γ₀) = v (m : K) * v (q : K) := hmul.symm
    _ ≤ v (m : K) * 1 := mul_le_mul_of_nonneg_left hq_le zero_le
    _ = v (m : K) := mul_one _

/-- **General-Degree Tame Integrality Predicate**:
for a fixed degree `d`, every formal root `y` of every monic `v`-integral series `c` of degree `d`
with `IsUnitLeading v (seriesDiscCoeff c d) ν` at any tame finite place `v (d! : K) = 1` of any
number field `K` is globally `v`-integral (`∀ n, v (y n) ≤ 1`). -/
def TameIntegralityForDeg (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    (ν : ℕ) (c : ℕ → ℕ → K) (y : ℕ → K),
    v.valuation K (d.factorial : K) = 1 →
    IsMonicSeries c d →
    (∀ j k, v.valuation K (c j k) ≤ 1) →
    IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν →
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) →
    ∀ n : ℕ, v.valuation K (y n) ≤ 1

/-- Unconditional base cases `d = 1` and `d = 2` for `TameIntegralityForDeg`. -/
theorem tameIntegralityForDeg_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) :
    TameIntegralityForDeg d := by
  intro K _ _ v ν c y hvfac hc_mon hc_val hΔ_ul hroot n
  have h := series_unitDisc_of_degree_le_two (v.valuation K) hd1 hd2 hc_mon hc_val
    hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot n
  rw [hvfac, one_pow, one_pow, mul_one, inv_one] at h
  exact h

/-- **General-Degree Tame Unit-Constant Inductive Step**:
assuming `TameIntegralityForDeg d'` for all `1 ≤ d' < d`, any tame (`v(d!) = 1`) monic `v`-integral
series `c` of degree `d ≥ 2` with `v(c (d - 1) 0) < 1` and `∃ j < d, v(c j 0) = 1` has every
formal root `y` globally `v`-integral. -/
theorem tameIntegralityForDeg_of_unit_const
    {d : ℕ} (hd : 2 ≤ d)
    (hIH : ∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d')
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_trace : v.valuation K (c (d - 1) 0) < 1)
    (hc_unit : ∃ j < d, v.valuation K (c j 0) = 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hvd : v.valuation K (d : K) = 1 :=
    val_natCast_eq_one_of_dvd (v.valuation K) (Nat.dvd_factorial (by omega) le_rfl) hvfac
  obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, hwv, hd₁_pos, hd₁_lt, _, hc₁_mon, hc₁_val,
      hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ :=
    tame_split_of_unit_const_coeff v hd hvd hc_mon hc_val hc_trace hc_unit
      hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  have hvd₁ : v.valuation K (d₁.factorial : K) = 1 :=
    val_natCast_eq_one_of_dvd (v.valuation K) (Nat.factorial_dvd_factorial (by omega)) hvfac
  have hwd₁ : w.valuation L (d₁.factorial : L) = 1 := by
    have hcast : (d₁.factorial : L) = algebraMap K L (d₁.factorial : K) :=
      (map_natCast (algebraMap K L) d₁.factorial).symm
    rw [hcast]
    exact (val_eq_one_iff_of_prime_over v w hwv (d₁.factorial : K)).mpr hvd₁
  have hyL_le : ∀ n : ℕ, w.valuation L (algebraMap K L (y n)) ≤ 1 :=
    hIH d₁ hd₁_pos hd₁_lt L w ν₁ c₁ (fun n => algebraMap K L (y n))
      hwd₁ hc₁_mon hc₁_val ⟨hΔ₁_ne, hΔ₁_lt, hΔ₁_unit⟩ hroot₁
  exact pullback_series_le_one v w hwv hyL_le

/-- **General-Degree Tame Zero-Constant Unit-Newton-Face Inductive Step**:
assuming `TameIntegralityForDeg d'` for all `1 ≤ d' < d`, any tame (`v(d!) = 1`) monic `v`-integral
series `c` of degree `d ≥ 2` with `∀ j < d, c j 0 = 0` whose minimal Newton blowup `(a, b)` of
`seriesTschirnhaus d c` has a `v`-unit constant term (`∃ j < d, v(c_blow j 0) = 1`) has every
formal root `y` globally `v`-integral. -/
theorem tameIntegralityForDeg_of_zero_const_unit_face
    {d : ℕ} (hd : 2 ≤ d)
    (hIH : ∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d')
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hvfac : v.valuation K (d.factorial : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hconst0 : ∀ j < d, c j 0 = 0)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hunit_face : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ d → Nat.Coprime a b →
      (∃ j < d, seriesBlowupY a d (seriesRamifyT b (seriesTschirnhaus d c)) j 0 ≠ 0) →
      (∀ j k, v.valuation K (seriesBlowupY a d (seriesRamifyT b (seriesTschirnhaus d c)) j k) ≤ 1) →
      ∃ j < d, v.valuation K (seriesBlowupY a d (seriesRamifyT b (seriesTschirnhaus d c)) j 0) = 1) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hvd : v.valuation K (d : K) = 1 :=
    val_natCast_eq_one_of_dvd (v.valuation K) (Nat.dvd_factorial (by omega) le_rfl) hvfac
  obtain ⟨a, b, ha, hb, hbd, hcop, _, _, hcb_val, _, hcb_nz, hyb_zero, hsplit⟩ :=
    tame_newton_blowup_split v hd hvd hc_mon hc_val hconst0
      hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
  have hunit := hunit_face a b ha hb hbd hcop hcb_nz hcb_val
  obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, hwv, hd₁_pos, hd₁_lt, _, hc₁_mon, hc₁_val,
      hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ := hsplit hunit
  have hvd₁ : v.valuation K (d₁.factorial : K) = 1 :=
    val_natCast_eq_one_of_dvd (v.valuation K) (Nat.factorial_dvd_factorial (by omega)) hvfac
  have hwd₁ : w.valuation L (d₁.factorial : L) = 1 := by
    have hcast : (d₁.factorial : L) = algebraMap K L (d₁.factorial : K) :=
      (map_natCast (algebraMap K L) d₁.factorial).symm
    rw [hcast]
    exact (val_eq_one_iff_of_prime_over v w hwv (d₁.factorial : K)).mpr hvd₁
  let y_t : ℕ → K := fun n => y n + (d : K)⁻¹ * c (d - 1) n
  let y_blow : ℕ → K := fun n => if b ∣ (n + a) then y_t ((n + a) / b) else 0
  have hybL_le : ∀ n : ℕ, w.valuation L (algebraMap K L (y_blow n)) ≤ 1 :=
    hIH d₁ hd₁_pos hd₁_lt L w ν₁ c₁ (fun n => algebraMap K L (y_blow n))
      hwd₁ hc₁_mon hc₁_val ⟨hΔ₁_ne, hΔ₁_lt, hΔ₁_unit⟩ hroot₁
  have hyb_le : ∀ n : ℕ, v.valuation K (y_blow n) ≤ 1 :=
    pullback_series_le_one v w hwv hybL_le
  have hyt_le : ∀ m : ℕ, v.valuation K (y_t m) ≤ 1 := by
    intro m
    by_cases hbm : b * m < a
    · have hz := hyb_zero (b * m) hbm
      rw [ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega)] at hz
      have hyt0 : y_t m = 0 := hz
      rw [hyt0, map_zero]; exact zero_le
    · have hle : a ≤ b * m := by omega
      have hspec := hyb_le (b * m - a)
      have hadd : (b * m - a) + a = b * m := Nat.sub_add_cancel hle
      have heq : y_blow (b * m - a) = y_t m := by
        dsimp only [y_blow]
        rw [hadd, ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega)]
      rwa [heq] at hspec
  intro m
  have hrew : y m = y_t m - (d : K)⁻¹ * c (d - 1) m := by simp [y_t]
  rw [hrew]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (hyt_le m) ?_)
  rw [map_mul, map_inv₀, hvd, inv_one, one_mul]
  exact hc_val (d - 1) m

/-- **Irreducible Tame Single-Cluster Core Predicate for Degree `d`**:
restricts `TameIntegralityForDeg d` (assuming IH on `< d`) to the exact normalized core:
`c (d - 1) = 0`, `∀ j < d, v(c j 0) < 1`, and `∃ j < d, ∃ k, v(c j k) = 1`. -/
def TameSingleClusterCoreHyp (d : ℕ) : Prop :=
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
    ∀ n : ℕ, v.valuation K (y n) ≤ 1

/-- Tame integrality up to a finite cutoff. A proof for a low degree does
not require a core theorem for any higher degree. -/
theorem tameIntegralityForDeg_up_to_of_core (D : ℕ)
    (hcore : ∀ d : ℕ, 3 ≤ d → d ≤ D → TameSingleClusterCoreHyp d) :
    ∀ d : ℕ, 1 ≤ d → d ≤ D → TameIntegralityForDeg d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd1 hdD
    by_cases hd2 : d ≤ 2
    · exact tameIntegralityForDeg_le_two hd1 hd2
    · have hd3 : 3 ≤ d := by omega
      have ih' : ∀ d' : ℕ, 1 ≤ d' → d' < d → TameIntegralityForDeg d' :=
        fun d' h1 hlt => ih d' hlt h1 (hlt.le.trans hdD)
      intro K _ _ v ν c y hvfac hc_mon hc_val hΔ_ul hroot
      have hvd : v.valuation K (d : K) = 1 :=
        val_natCast_eq_one_of_dvd (v.valuation K) (Nat.dvd_factorial (by omega) le_rfl) hvfac
      -- Step 1: Tschirnhaus depress `c` to `c_t` with `c_t (d - 1) = 0`.
      let c_t := seriesTschirnhaus d c
      let y_t : ℕ → K := fun n => y n + (d : K)⁻¹ * c (d - 1) n
      obtain ⟨hct_mon, hct_tr, hct_val, _, hct_Δne, hct_Δlt, hct_Δunit, hct_root⟩ :=
        seriesTschirnhaus_unitDisc (v.valuation K) (by omega) hvd hc_mon hc_val
          hΔ_ul.1 hΔ_ul.2.1 hΔ_ul.2.2 hroot
      have hyt_int : ∀ n : ℕ, v.valuation K (y_t n) ≤ 1 := by
        -- Step 2: Check whether all non-leading coefficients lie in `𝔪_v`.
        by_cases hunit_any : ∃ j < d, ∃ k, v.valuation K (c_t j k) = 1
        · -- Step 3: Either `∃ j < d, v(c_t j 0) = 1` (Hensel split) or core.
          by_cases hunit0 : ∃ j < d, v.valuation K (c_t j 0) = 1
          · exact tameIntegralityForDeg_of_unit_const (by omega) ih' v hvfac hct_mon hct_val
              (by rw [hct_tr 0, map_zero]; exact zero_lt_one) hunit0
              ⟨hct_Δne, hct_Δlt, hct_Δunit⟩ hct_root
          · push Not at hunit0
            have hlt0 : ∀ j < d, v.valuation K (c_t j 0) < 1 := fun j hj =>
              lt_of_le_of_ne (hct_val j 0) (hunit0 j hj)
            exact hcore d hd3 hdD ih' K v ν c_t y_t hvfac hct_mon hct_val hct_tr hlt0 hunit_any
              ⟨hct_Δne, hct_Δlt, hct_Δunit⟩ hct_root
        · -- All non-leading coefficients lie in `𝔪_v`: scale via `series_maximal_ideal_scale_descent`.
          push Not at hunit_any
          have hall_lt : ∀ j < d, ∀ k, v.valuation K (c_t j k) < 1 := fun j hj k =>
            lt_of_le_of_ne (hct_val j k) (hunit_any j hj k)
          obtain ⟨L, _, _, _, w, ϖ, hwv, hϖ_ne, hϖ_lt, hc₁_mon, hc₁_val, hc₁_unit,
              hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ :=
            series_maximal_ideal_scale_descent v (by omega) hct_mon hall_lt
              hct_Δne hct_Δlt hct_Δunit hct_root
          let c₁ := seriesScaleY ϖ d (seriesMap (algebraMap K L) c_t)
          let y₁ : ℕ → L := fun n => ϖ⁻¹ * algebraMap K L (y_t n)
          have hwfac : w.valuation L (d.factorial : L) = 1 := by
            have hcast : (d.factorial : L) = algebraMap K L (d.factorial : K) :=
              (map_natCast (algebraMap K L) d.factorial).symm
            rw [hcast]
            exact (val_eq_one_iff_of_prime_over v w hwv (d.factorial : K)).mpr hvfac
          have hc₁_tr0 : ∀ k, c₁ (d - 1) k = 0 := by
            intro k
            dsimp only [c₁, c_t, seriesScaleY, seriesMap]
            rw [hct_tr k, map_zero, mul_zero]; simp
          have hy₁_int : ∀ n : ℕ, w.valuation L (y₁ n) ≤ 1 := by
            by_cases hunit0 : ∃ j < d, w.valuation L (c₁ j 0) = 1
            · exact tameIntegralityForDeg_of_unit_const (by omega) ih' w hwfac hc₁_mon hc₁_val
                (by change w.valuation L (c₁ (d - 1) 0) < 1; rw [hc₁_tr0 0, map_zero]; exact zero_lt_one) hunit0
                ⟨hΔ₁_ne, hΔ₁_lt, hΔ₁_unit⟩ hroot₁
            · push Not at hunit0
              have hlt0 : ∀ j < d, w.valuation L (c₁ j 0) < 1 := fun j hj =>
                lt_of_le_of_ne (hc₁_val j 0) (hunit0 j hj)
              exact hcore d hd3 hdD ih' L w ν c₁ y₁ hwfac hc₁_mon hc₁_val hc₁_tr0 hlt0 hc₁_unit
                ⟨hΔ₁_ne, hΔ₁_lt, hΔ₁_unit⟩ hroot₁
          have hytL_int : ∀ n : ℕ, w.valuation L (algebraMap K L (y_t n)) ≤ 1 := by
            intro n
            have hmul : algebraMap K L (y_t n) = ϖ * y₁ n := by
              dsimp [y₁]; rw [mul_inv_cancel_left₀ hϖ_ne]
            rw [hmul, map_mul]
            exact mul_le_one' (le_of_lt hϖ_lt) (hy₁_int n)
          exact pullback_series_le_one v w hwv hytL_int
      -- Transfer integrality back from `y_t` to `y`.
      intro n
      have hrew : y n = y_t n - (d : K)⁻¹ * c (d - 1) n := by simp [y_t]
      rw [hrew]
      refine le_trans (Valuation.map_sub _ _ _) (max_le (hyt_int n) ?_)
      rw [map_mul, map_inv₀, hvd, inv_one, one_mul]
      exact hc_val (d - 1) n

/-- **Strong Induction Reduction of General-Degree Tame Integrality**:
if `TameSingleClusterCoreHyp d` holds for every `d ≥ 3`, then `TameIntegralityForDeg d` holds
unconditionally for **every** `d ≥ 1` (all tame places `v(d!) = 1`, all `ν : ℕ`). -/
theorem tameIntegralityForDeg_all_of_core
    (hcore : ∀ d : ℕ, 3 ≤ d → TameSingleClusterCoreHyp d) :
    ∀ d : ℕ, 1 ≤ d → TameIntegralityForDeg d := by
  intro d hd1
  exact tameIntegralityForDeg_up_to_of_core d (fun m hm _ => hcore m hm) d hd1 le_rfl

/-- **Cubic case.**
every tame (`v(6) = 1`) monic `v`-integral depressed cubic with `∃ j < 3, v(c j 0) = 1`
(including the balanced-cancellation double-root branch) is unconditionally `v`-integral. -/
theorem tame_deg_three_unit_const_complete
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_trace : v.valuation K (c 2 0) < 1)
    (hc_unit : ∃ j < 3, v.valuation K (c j 0) = 1)
    (hΔ_ul : IsUnitLeading (v.valuation K) (seriesDiscCoeff c 3) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 :=
  tameIntegralityForDeg_of_unit_const (d := 3) (by omega)
    (fun d' hd1 hd3 => tameIntegralityForDeg_le_two hd1 (by omega))
    v (by simpa [Nat.factorial] using hv6) hc_mon hc_val hc_trace hc_unit hΔ_ul hroot

end GeneralTameInduction

end Smale5
