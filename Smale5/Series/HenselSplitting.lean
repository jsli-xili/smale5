import Smale5.Series.RootDeflation
import Smale5.Series.GaussIntegrality

/-! # Hensel splitting and deflation

A rescaling determined by the Newton polygon separates factors at a tame place.
Successive deflations control the radii of the remaining factors.
-/

namespace Smale5

open IsDedekindDomain NumberField

/-! ### 1. Degree-`≤ 2` Radius Bound -/

section DegreeLeTwo

variable {K : Type*} [Field K]

/-- Unified unconditional radius bound for all `d ∈ {1, 2}`, all `ν : ℕ`, and all non-archimedean
places (including wild `p = 2`):
`∀ n, v (y n) * (v (d.factorial : K) ^ 2) ^ n ≤ (v (d.factorial : K))⁻¹`. -/
theorem series_unitDisc_of_degree_le_two
    [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * (v (d.factorial : K) ^ 2) ^ n ≤ (v (d.factorial : K))⁻¹ := by
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl
  · intro n
    have hy := series_unitDisc_radius_bound_deg_one v hc_mon hc_val hroot n
    simpa using hy
  · intro n
    have h2 := series_unitDisc_radius_bound_deg_two v hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot n
    rw [map_inv₀] at h2
    simpa [Nat.factorial] using h2

end DegreeLeTwo

/-! ### 2. Iterative Deflation Chain and General-Degree `d - 2` Integral Roots Theorem -/

section DeflationChain

variable {K : Type*} [Field K]

/-- Iteratively deflate a list `ys` of formal roots from a monic series `c` of degree `d`.
Each step decreases the degree by `1`. -/
def seriesDeflateChain (c : ℕ → ℕ → K) : ℕ → List (ℕ → K) → ℕ → ℕ → K
  | _, [] => c
  | d, y :: ys => seriesDeflateChain (seriesDeflateRoot c y (d - 1)) (d - 1) ys

/-- **Iterative Deflation Chain Theorem**:
if `ys` is a list of `k ≤ d` pairwise distinct `v`-integral formal roots of a monic `v`-integral
unit-discriminant series `c` of degree `d`, then `q = seriesDeflateChain c d ys` is a monic
`v`-integral unit-discriminant series of degree `d - k` with `ν_q ≤ ν`, and every formal root
`z` of `c` not in `ys` is a formal root of `q`. -/
theorem seriesDeflateChain_unitDisc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} (ys : List (ℕ → K))
    (hlen : ys.length ≤ d)
    (hnodup : ys.Nodup)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hys_val : ∀ y ∈ ys, ∀ k, v (y k) ≤ 1)
    (hys_root : ∀ y ∈ ys, ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c M d).eval (seqTrunc y M)) :
    let q := seriesDeflateChain c d ys
    IsMonicSeries q (d - ys.length) ∧
    (∀ j k, v (q j k) ≤ 1) ∧
    (∃ ν_q ≤ ν,
      seriesDiscCoeff q (d - ys.length) ν_q ≠ 0 ∧
      (∀ k < ν_q, seriesDiscCoeff q (d - ys.length) k = 0) ∧
      (∀ k, v (seriesDiscCoeff q (d - ys.length) k) ≤
            v (seriesDiscCoeff q (d - ys.length) ν_q))) ∧
    (∀ z : ℕ → K, z ∉ ys →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc z M)) →
      ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc q M (d - ys.length)).eval (seqTrunc z M)) := by
  induction ys generalizing d ν c with
  | nil =>
    simp only [seriesDeflateChain, List.length_nil, Nat.sub_zero]
    exact ⟨hc_mon, hc_val, ⟨ν, le_refl ν, hΔ_ne, hΔ_lt, hΔ_unit⟩, fun _ _ hz => hz⟩
  | cons y ys ih =>
    simp only [List.length_cons, List.nodup_cons] at hlen hnodup ⊢
    have hd1 : 1 ≤ d := by omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [seriesDeflateChain, Nat.add_sub_cancel]
    have hy_val : ∀ k, v (y k) ≤ 1 := hys_val y (by simp)
    have hy_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c M (d' + 1)).eval (seqTrunc y M) := hys_root y (by simp)
    obtain ⟨hq_mon, hq_val, ν_q, hνq_le, hΔq_ne, hΔq_lt, hΔq_unit⟩ :=
      seriesDeflateRoot_unitDisc v hc_mon hc_val hy_val hΔ_ne hΔ_lt hΔ_unit hy_root
    have hys_val' : ∀ w ∈ ys, ∀ k, v (w k) ≤ 1 := fun w hw => hys_val w (by simp [hw])
    have hys_root' : ∀ w ∈ ys, ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc (seriesDeflateRoot c y d') M d').eval (seqTrunc w M) := by
      intro w hw
      have hne_wy : w ≠ y := fun h => hnodup.1 (h ▸ hw)
      have hne_ex : ∃ m, w m ≠ y m := by
        by_contra hall; push Not at hall; exact hne_wy (funext hall)
      exact seriesDeflateRoot_other_root hc_mon hy_root (hys_root w (by simp [hw])) hne_ex
    have hsub_eq : d' + 1 - (ys.length + 1) = d' - ys.length := by omega
    rw [hsub_eq]
    obtain ⟨hm, hv, ⟨ν₂, hν₂_le, hΔ₂_ne, hΔ₂_lt, hΔ₂_unit⟩, hrt⟩ :=
      ih (by omega) hnodup.2 hq_mon hq_val hΔq_ne hΔq_lt hΔq_unit hys_val' hys_root'
    refine ⟨hm, hv, ⟨ν₂, le_trans hν₂_le hνq_le, hΔ₂_ne, hΔ₂_lt, hΔ₂_unit⟩, ?_⟩
    intro z hz_not hz_root
    simp only [List.mem_cons, not_or] at hz_not
    have hne_zy : ∃ m, z m ≠ y m := by
      by_contra hall; push Not at hall; exact hz_not.1 (funext hall)
    exact hrt z hz_not.2 (seriesDeflateRoot_other_root hc_mon hy_root hz_root hne_zy)

/-- **General-Degree (`d ≥ 2`) Unconditional Radius Bound from `d - 2` Distinct `v`-Integral Roots**
(all `ν : ℕ`, all places including wild primes):
if a monic `v`-integral unit-discriminant series `c` of degree `d ≥ 2` admits a list `ys` of
`d - 2` pairwise distinct `v`-integral formal roots, then **every** formal root `y` of `c`
satisfies `∀ n, v (y n) * v (2 : K) ^ (2 * n) ≤ (v (2 : K))⁻¹`. -/
theorem series_radius_bound_of_d_sub_two_integral_roots
    [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} (ys : List (ℕ → K)) {y : ℕ → K}
    (hd : 2 ≤ d)
    (hlen : ys.length = d - 2)
    (hnodup : ys.Nodup)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hys_val : ∀ r ∈ ys, ∀ k, v (r k) ≤ 1)
    (hys_root : ∀ r ∈ ys, ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c M d).eval (seqTrunc r M))
    (hy_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * v (2 : K) ^ (2 * n) ≤ (v (2 : K))⁻¹ := by
  have hv2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have hv2_ne : v (2 : K) ≠ 0 := by rw [Valuation.ne_zero_iff]; norm_num
  have h1_le_inv : (1 : WithZero (Multiplicative ℤ)) ≤ (v (2 : K))⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hv2 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (v (2 : K))⁻¹)
    rwa [mul_inv_cancel₀ hv2_ne, one_mul] at h
  by_cases hmem : y ∈ ys
  · intro n
    calc v (y n) * v (2 : K) ^ (2 * n)
        ≤ 1 * 1 := mul_le_mul' (hys_val y hmem n) (pow_le_one' hv2 (2 * n))
      _ = 1 := mul_one 1
      _ ≤ (v (2 : K))⁻¹ := h1_le_inv
  · obtain ⟨hq_mon, hq_val, ⟨ν_q, _, hΔq_ne, hΔq_lt, hΔq_unit⟩, hq_root⟩ :=
      seriesDeflateChain_unitDisc v ys (by omega) hnodup hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit
        hys_val hys_root
    have hdeg2 : d - ys.length = 2 := by omega
    rw [hdeg2] at hq_mon hΔq_ne hΔq_lt hΔq_unit hq_root
    have hy_q := hq_root y hmem hy_root
    intro n
    have h2 := series_unitDisc_radius_bound_deg_two v hq_mon hq_val hΔq_ne hΔq_lt hΔq_unit hy_q n
    rw [← pow_mul, map_inv₀] at h2
    exact h2

end DeflationChain

/-! ### 3. General-Degree Tame Newton-Polygon Blowup and Splitting -/

section TameGeneralBlowupSplit

/-- **General-Degree (`d ≥ 2`) Tame Newton-Polygon Blowup Splitting Theorem**:
for any number field `K : Type` with `v : HeightOneSpectrum (𝓞 K)` satisfying
`v.valuation K (d : K) = 1`, any depressed (`∀ k, c (d - 1) k = 0`) monic `v`-integral
unit-discriminant series `c` of degree `d ≥ 2`, and any formal root `y`:
if there exist `j₀ < d` and `a₀ ≥ 1` such that `v (c j₀ a₀) = 1` and all coefficients strictly
below the Newton slope `a₀ / (d - j₀)` vanish (`∀ j < d, ∀ k, (d - j₀) * k < (d - j) * a₀ → c j k = 0`),
then after `T`-ramification by `b = d - j₀` and `Y`-blowup by `a₀`, the blown-up series splits
over a finite extension `L/K` with extended prime `w | v` into a strictly smaller degree
`1 ≤ d₁ < d` monic `w`-integral unit-discriminant series `c₁` (with `ν₁ ≤ b * ν`) whose
`w`-integrality pulls back to exact `v`-integrality of `y` (`∀ n, v (y n) ≤ 1`). -/
theorem series_tame_depressed_newton_blowup_split
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν j₀ a₀ : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 2 ≤ d)
    (hvd : v.valuation K (d : K) = 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c (d - 1) k = 0)
    (hj₀ : j₀ < d)
    (hunit : v.valuation K (c j₀ a₀) = 1)
    (hvan : ∀ j < d, ∀ k, (d - j₀) * k < (d - j) * a₀ → c j k = 0)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
          v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (d₁ ν₁ : ℕ) (c₁ : ℕ → ℕ → L) (y₁ : ℕ → L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      1 ≤ d₁ ∧ d₁ < d ∧ ν₁ ≤ (d - j₀) * ν ∧
      IsMonicSeries c₁ d₁ ∧
      (∀ j k, w.valuation L (c₁ j k) ≤ 1) ∧
      seriesDiscCoeff c₁ d₁ ν₁ ≠ 0 ∧
      (∀ k < ν₁, seriesDiscCoeff c₁ d₁ k = 0) ∧
      (∀ k, w.valuation L (seriesDiscCoeff c₁ d₁ k) ≤
            w.valuation L (seriesDiscCoeff c₁ d₁ ν₁)) ∧
      (∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc c₁ M d₁).eval (seqTrunc y₁ M)) ∧
      ((∀ n, w.valuation L (y₁ n) ≤ 1) → ∀ n, v.valuation K (y n) ≤ 1) := by
  set b := d - j₀
  have hb : 1 ≤ b := by omega
  -- Step 1: `T`-ramification `T ↦ T ^ b`.
  set c_ram := seriesRamifyT b c
  set y_ram := fun k => if b ∣ k then y (k / b) else 0
  obtain ⟨hram_mon, hram_val, _, hram_ne, hram_lt, hram_unit, hram_root⟩ :=
    seriesRamifyT_unitDisc (v.valuation K) hb hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
  -- Step 2: Check vanishing condition for `Y`-blowup by `a₀` on `c_ram`.
  have hram_van : ∀ j < d, ∀ k < (d - j) * a₀, c_ram j k = 0 := by
    intro j hj k hk
    simp only [c_ram, seriesRamifyT]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left q (by omega)]
      exact hvan j hj q hk
    · rfl
  -- Step 3: `Y`-blowup by `a₀` on `c_ram`.
  set c_blow := seriesBlowupY a₀ d c_ram
  set y_blow := fun n => y_ram (n + a₀)
  obtain ⟨_, hblow_mon, hblow_val, _, hblow_ne, hblow_lt, hblow_unit, _, hblow_root⟩ :=
    seriesBlowupY_unitDisc (v.valuation K) (by omega : 1 ≤ d) hram_mon hram_val hram_van
      hram_ne hram_lt hram_unit hram_root
  -- Step 4: Verify `c_blow` is depressed (`c_blow (d - 1) 0 = 0`) and has a `v`-unit at `(j₀, 0)`.
  have hblow_trace : v.valuation K (c_blow (d - 1) 0) < 1 := by
    have h0 : c_blow (d - 1) 0 = 0 := by
      simp only [c_blow, seriesBlowupY, show d - 1 ≤ d by omega, ↓reduceIte, seriesRamifyT, c_ram]
      split_ifs
      · exact hc_dep _
      · rfl
    rw [h0, map_zero]
    exact zero_lt_one
  have hblow_unit_const : ∃ j < d, v.valuation K (c_blow j 0) = 1 := by
    refine ⟨j₀, hj₀, ?_⟩
    have heq : c_blow j₀ 0 = c j₀ a₀ := by
      simp only [c_blow, seriesBlowupY, show j₀ ≤ d by omega, ↓reduceIte, zero_add, c_ram,
        seriesRamifyT]
      have hdiv : b ∣ b * a₀ := dvd_mul_right b a₀
      rw [ite_eq_left hdiv, Nat.mul_div_cancel_left a₀ (by omega)]
    rw [heq]
    exact hunit
  -- Step 5: Apply `tame_split_of_unit_const_coeff` to split `c_blow` into degree `d₁ < d`.
  obtain ⟨L, hFL, hNFL, hAlg, w, d₁, ν₁, c₁, hw_refl, hd₁_ge, hd₁_lt, hν₁_le,
    hc₁_mon, hc₁_val, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hc₁_root⟩ :=
    tame_split_of_unit_const_coeff v hd hvd hblow_mon hblow_val hblow_trace hblow_unit_const
      hblow_ne hblow_lt hblow_unit hblow_root
  refine ⟨L, hFL, hNFL, hAlg, w, d₁, ν₁, c₁, fun n => algebraMap K L (y_blow n),
    hw_refl, hd₁_ge, hd₁_lt, le_trans hν₁_le (Nat.sub_le _ _),
    hc₁_mon, hc₁_val, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hc₁_root, ?_⟩
  -- Step 6: Pull back `w`-integrality of `y₁` to exact `v`-integrality of `y`.
  intro hy₁_int
  have hy_blow_int : ∀ n, v.valuation K (y_blow n) ≤ 1 := fun n => (hw_refl (y_blow n)).mp (hy₁_int n)
  have hy_ev : ∃ N₀ : ℕ, ∀ n ≥ N₀, v.valuation K (y n) ≤ 1 := by
    refine ⟨a₀, fun n hn => ?_⟩
    have hbn_ge : a₀ ≤ b * n := by
      calc a₀ = 1 * a₀ := (one_mul a₀).symm
        _ ≤ b * n := Nat.mul_le_mul hb hn
    have h1 := hy_blow_int (b * n - a₀)
    simp only [y_blow, Nat.sub_add_cancel hbn_ge, y_ram] at h1
    rw [ite_eq_left (dvd_mul_right b n), Nat.mul_div_cancel_left n (by omega)] at h1
    exact h1
  exact val_series_root_le_one_of_eventually_le_one (v.valuation K) (by omega) hc_mon hc_val hroot hy_ev

/-- **Depressed Quartic Clean-Weierstrass Reduction** (`d = 4`, all odd primes
`v 2 = 1`): any depressed monic `v`-integral unit-discriminant quartic whose minimal Newton
slope is attained at a `v`-unit coefficient with vanishing sub-face either has **exact
`v`-integrality** (`∀ n, v (y n) ≤ 1`, when the Hensel split lands in degree `1` or `2`), or
reduces to a monic `w`-integral unit-discriminant **cubic** over a finite extension `L/K`
with `w | v` whose `w`-integrality pulls back to exact `v`-integrality of `y`. -/
theorem series_tame_deg_four_clean_split_or_integral
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {ν j₀ a₀ : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv2 : v.valuation K (2 : K) = 1)
    (hc_mon : IsMonicSeries c 4)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hc_dep : ∀ k, c 3 k = 0)
    (hj₀ : j₀ < 4)
    (hunit : v.valuation K (c j₀ a₀) = 1)
    (hvan : ∀ j < 4, ∀ k, (4 - j₀) * k < (4 - j) * a₀ → c j k = 0)
    (hΔ_ne : seriesDiscCoeff c 4 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 4 k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c 4 k) ≤
          v.valuation K (seriesDiscCoeff c 4 ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 4).eval (seqTrunc y M)) :
    (∀ n, v.valuation K (y n) ≤ 1) ∨
    (∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (ν₁ : ℕ) (c₁ : ℕ → ℕ → L) (y₁ : ℕ → L),
      ν₁ ≤ (4 - j₀) * ν ∧
      IsMonicSeries c₁ 3 ∧
      (∀ j k, w.valuation L (c₁ j k) ≤ 1) ∧
      seriesDiscCoeff c₁ 3 ν₁ ≠ 0 ∧
      (∀ k < ν₁, seriesDiscCoeff c₁ 3 k = 0) ∧
      (∀ k, w.valuation L (seriesDiscCoeff c₁ 3 k) ≤
            w.valuation L (seriesDiscCoeff c₁ 3 ν₁)) ∧
      (∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc c₁ M 3).eval (seqTrunc y₁ M)) ∧
      ((∀ n, w.valuation L (y₁ n) ≤ 1) → ∀ n, v.valuation K (y n) ≤ 1)) := by
  have hv4 : v.valuation K ((4 : ℕ) : K) = 1 := by
    have h4 : ((4 : ℕ) : K) = (2 : K) * (2 : K) := by norm_num
    rw [h4, map_mul, hv2, mul_one]
  obtain ⟨L, hFL, hNFL, hAlg, w, d₁, ν₁, c₁, y₁, hw_refl, hd₁_ge, hd₁_lt, hν₁_le,
    hc₁_mon, hc₁_val, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hc₁_root, hpull⟩ :=
    series_tame_depressed_newton_blowup_split v (by omega : 2 ≤ 4) hv4 hc_mon hc_val hc_dep
      hj₀ hunit hvan hΔ_ne hΔ_lt hΔ_unit hroot
  have hd_cases : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · left
    exact hpull (series_unitDisc_radius_bound_deg_one (w.valuation L) hc₁_mon hc₁_val hc₁_root)
  · left
    have hw2 : w.valuation L (2 : L) = 1 := by
      have h2_le : w.valuation L (2 : L) ≤ 1 := by simpa using val_natCast_le_one (w.valuation L) 2
      have h2_inv : w.valuation L ((2 : L)⁻¹) ≤ 1 := by
        have h := (hw_refl ((2 : K)⁻¹)).mpr (by rw [map_inv₀, hv2, inv_one])
        simpa [map_inv₀, map_ofNat] using h
      have hge : (1 : WithZero (Multiplicative ℤ)) ≤ w.valuation L (2 : L) := by
        have hm := mul_le_mul_of_nonneg_left h2_inv (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ w.valuation L (2 : L))
        rw [← map_mul, mul_inv_cancel₀ (by norm_num : (2 : L) ≠ 0), map_one, mul_one] at hm
        exact hm
      exact le_antisymm h2_le hge
    refine hpull fun n => ?_
    have h2 := series_unitDisc_radius_bound_deg_two (w.valuation L) hc₁_mon hc₁_val
      hΔ₁_ne hΔ₁_lt hΔ₁_unit hc₁_root n
    rw [map_inv₀, hw2, one_pow, one_pow, mul_one, inv_one] at h2
    exact h2
  · right
    exact ⟨L, hFL, hNFL, hAlg, w, ν₁, c₁, y₁, hν₁_le,
      hc₁_mon, hc₁_val, hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hc₁_root, hpull⟩

end TameGeneralBlowupSplit

end Smale5
