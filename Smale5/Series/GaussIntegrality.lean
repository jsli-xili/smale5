/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Descent

/-! # Integrality on the unit disk

Horizontal scaling reduces the coefficient estimates to radius one. The cubic case uses
the discriminant of a depressed cubic.
-/

open scoped BigOperators
open NumberField IsDedekindDomain

namespace Smale5

/-! ### 1. Horizontal `T`-Scaling (`T ↦ λ * T`) -/

section SeriesScaleT

variable {R : Type*} [CommRing R]

/-- Horizontal `T`-scaling `G₁(T, Y) = G(λ * T, Y)` at the coefficient level. -/
def seriesScaleT (lam : R) (c : ℕ → ℕ → R) : ℕ → ℕ → R :=
  fun j k => lam ^ k * c j k

/-- Ring homomorphism `Polynomial R →+* Polynomial R` sending `X ↦ C lam * X`. -/
noncomputable def polyScaleX (lam : R) : Polynomial R →+* Polynomial R :=
  Polynomial.aeval (Polynomial.C lam * Polynomial.X) |>.toRingHom

lemma polyScaleX_coeff (lam : R) (p : Polynomial R) (k : ℕ) :
    (polyScaleX lam p).coeff k = lam ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    change (Polynomial.aeval (Polynomial.C lam * Polynomial.X) (Polynomial.monomial n a)).coeff k =
      lam ^ k * (Polynomial.monomial n a).coeff k
    rw [Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C_pow,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma polyScaleX_X (lam : R) : polyScaleX lam Polynomial.X = Polynomial.C lam * Polynomial.X := by
  change Polynomial.aeval (Polynomial.C lam * Polynomial.X) Polynomial.X = _
  simp

lemma polyScaleX_seqTrunc (lam : R) (y : ℕ → R) (M : ℕ) :
    polyScaleX lam (seqTrunc y M) = seqTrunc (fun n => lam ^ n * y n) M := by
  ext k
  rw [polyScaleX_coeff, seqTrunc_coeff, seqTrunc_coeff]
  split_ifs <;> simp

lemma bivTrunc_seriesScaleT (lam : R) (c : ℕ → ℕ → R) (M d : ℕ) :
    bivTrunc (seriesScaleT lam c) M d = (bivTrunc c M d).map (polyScaleX lam) := by
  ext j k
  rw [Polynomial.coeff_map, polyScaleX_coeff, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
  split_ifs <;> simp [seriesScaleT]

lemma isMonicSeries_seriesScaleT (lam : R) {c : ℕ → ℕ → R} {d : ℕ}
    (hc : IsMonicSeries c d) : IsMonicSeries (seriesScaleT lam c) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · simp only [seriesScaleT, hc.1 k]
    split_ifs with hk
    · subst hk; simp
    · simp
  · simp [seriesScaleT, hc.2 j hj k]

lemma val_seriesScaleT_le_one {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {lam : K} (hlam : v lam ≤ 1) {c : ℕ → ℕ → K} (hc : ∀ j k, v (c j k) ≤ 1) :
    ∀ j k, v (seriesScaleT lam c j k) ≤ 1 := by
  intro j k
  simp only [seriesScaleT, map_mul, map_pow]
  calc v lam ^ k * v (c j k)
      ≤ 1 * 1 := mul_le_mul' (pow_le_one' hlam k) (hc j k)
    _ = 1 := mul_one 1

lemma seriesDiscCoeff_seriesScaleT {K : Type*} [Field K]
    (lam : K) (c : ℕ → ℕ → K) (d k : ℕ) :
    seriesDiscCoeff (seriesScaleT lam c) d k = lam ^ k * seriesDiscCoeff c d k := by
  unfold seriesDiscCoeff
  dsimp only
  rw [bivTrunc_seriesScaleT, Polynomial.derivative_map]
  have hsyl : ((bivTrunc c (k + 1) d).map (polyScaleX lam)).sylvester
      ((bivTrunc c (k + 1) d).derivative.map (polyScaleX lam)) d (d - 1) =
      (polyScaleX lam).mapMatrix
        ((bivTrunc c (k + 1) d).sylvester (bivTrunc c (k + 1) d).derivative d (d - 1)) := by
    ext i j
    simp only [Polynomial.sylvester, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) j
    · simp only [Fin.addCases_left, Polynomial.coeff_map]; split_ifs <;> simp
    · simp only [Fin.addCases_right, Polynomial.coeff_map]; split_ifs <;> simp
  have hmap : ((bivTrunc c (k + 1) d).map (polyScaleX lam)).resultant
      ((bivTrunc c (k + 1) d).derivative.map (polyScaleX lam)) d (d - 1) =
      polyScaleX lam ((bivTrunc c (k + 1) d).resultant (bivTrunc c (k + 1) d).derivative d (d - 1)) := by
    rw [Polynomial.resultant, Polynomial.resultant, hsyl]
    exact (RingHom.map_det (polyScaleX lam) _).symm
  rw [hmap, polyScaleX_coeff]

lemma seriesScaleT_root (lam : R) {c : ℕ → ℕ → R} {y : ℕ → R} {d : ℕ}
    (hroot : ∀ M, (Polynomial.X : Polynomial R) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ M, (Polynomial.X : Polynomial R) ^ M ∣
      (bivTrunc (seriesScaleT lam c) M d).eval (seqTrunc (fun n => lam ^ n * y n) M) := by
  intro M
  rw [bivTrunc_seriesScaleT, ← polyScaleX_seqTrunc, Polynomial.eval_map_apply]
  obtain ⟨q, hq⟩ := hroot M
  have hmap := congrArg (polyScaleX lam) hq
  rw [map_mul, map_pow, polyScaleX_X, mul_pow] at hmap
  refine ⟨Polynomial.C lam ^ M * polyScaleX lam q, ?_⟩
  rw [hmap]; ring

/-- Horizontal `T`-scaling by `lam ≠ 0` with `v lam ≤ 1` preserves monicity, `v`-integrality,
discriminant order `ν`, the unit-discriminant condition, and formal roots. -/
theorem seriesScaleT_unitDisc {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {d ν : ℕ} {lam : K} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hlam_ne : lam ≠ 0) (hlam_le : v lam ≤ 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c d k) ≤ v (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let c₁ := seriesScaleT lam c
    let y₁ := fun n => lam ^ n * y n
    IsMonicSeries c₁ d ∧
    (∀ j k, v (c₁ j k) ≤ 1) ∧
    seriesDiscCoeff c₁ d ν ≠ 0 ∧
    (∀ k < ν, seriesDiscCoeff c₁ d k = 0) ∧
    (∀ k, v (seriesDiscCoeff c₁ d k) ≤ v (seriesDiscCoeff c₁ d ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c₁ M d).eval (seqTrunc y₁ M)) := by
  refine ⟨isMonicSeries_seriesScaleT lam hc_mon, val_seriesScaleT_le_one v hlam_le hc_val, ?_, ?_, ?_,
    seriesScaleT_root lam hroot⟩
  · rw [seriesDiscCoeff_seriesScaleT]
    exact mul_ne_zero (pow_ne_zero ν hlam_ne) hΔ_ne
  · intro k hk
    rw [seriesDiscCoeff_seriesScaleT, hΔ_lt k hk, mul_zero]
  · intro k
    rw [seriesDiscCoeff_seriesScaleT, seriesDiscCoeff_seriesScaleT, map_mul, map_mul,
      map_pow, map_pow]
    by_cases hk : k < ν
    · rw [hΔ_lt k hk, map_zero, mul_zero]; exact zero_le
    · have hpow_le : v lam ^ k ≤ v lam ^ ν := by
        have hdiff : k = ν + (k - ν) := by omega
        rw [hdiff, pow_add]
        calc v lam ^ ν * v lam ^ (k - ν)
            ≤ v lam ^ ν * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hlam_le _) zero_le
          _ = v lam ^ ν := mul_one _
      exact mul_le_mul' hpow_le (hΔ_unit k)

end SeriesScaleT

/-! ### 2. Radius-`≥ 1` Implies Exact `v`-Integrality -/

section RadiusGeOneIntegrality

/-- **Radius-`≥ 1` Implies Exact `v`-Integrality** (all `d ≥ 1`, all places including wild):
if `y` is a formal power series root of a monic `v`-integral series `c` over a number field `K`,
and for every `N ≥ 1` the sequence `v (y n) ^ N * (ofAdd (-1 : ℤ)) ^ n` is bounded, then
`∀ n, v (y n) ≤ 1`. -/
theorem series_radius_ge_one_implies_integral
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hradius : ∀ N : ℕ, 1 ≤ N →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ, v.valuation K (y n) ^ N *
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n ≤ B) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  obtain ⟨π, hπ_val⟩ := v.valuation_exists_uniformizer K
  have hpow_le : ∀ (N : ℕ), 1 ≤ N → ∀ n : ℕ,
      v.valuation K (y n) ^ N * (v.valuation K π) ^ n ≤ 1 := by
    intro N hN
    obtain ⟨B, hB⟩ := hradius N hN
    obtain ⟨L, _, _, _, w, ϖ, hwv, hϖ_pow⟩ :=
      exists_root_ext_of_prime_over v π (by omega : 0 < N)
    have hϖ_le : w.valuation L ϖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 : WithZero (Multiplicative ℤ)) < w.valuation L ϖ ^ N :=
        one_lt_pow₀ hgt (by omega : N ≠ 0)
      rw [← map_pow, hϖ_pow] at h1
      have hle : w.valuation L (algebraMap K L π) ≤ 1 :=
        (hwv π).mpr (by rw [hπ_val]; exact WithZero.coe_le_coe.mpr (by decide))
      exact not_lt_of_ge hle h1
    let cL := seriesMap (algebraMap K L) c
    let yL := fun n => algebraMap K L (y n)
    have hcL_mon : IsMonicSeries cL d := isMonicSeries_seriesMap _ hc_mon
    have hcL_val : ∀ j k, w.valuation L (cL j k) ≤ 1 := fun j k => (hwv (c j k)).mpr (hc_val j k)
    have hrootL : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
        (bivTrunc cL M d).eval (seqTrunc yL M) := seriesMap_root (algebraMap K L) hroot
    let c_sc := seriesScaleT ϖ cL
    let y_sc := fun n => ϖ ^ n * yL n
    have hcsc_mon : IsMonicSeries c_sc d := isMonicSeries_seriesScaleT ϖ hcL_mon
    have hcsc_val : ∀ j k, w.valuation L (c_sc j k) ≤ 1 :=
      val_seriesScaleT_le_one (w.valuation L) hϖ_le hcL_val
    have hroot_sc : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣
        (bivTrunc c_sc M d).eval (seqTrunc y_sc M) := seriesScaleT_root ϖ hrootL
    have hB_K : ∃ b : K, ∀ n : ℕ, v.valuation K (y n) ^ N * v.valuation K π ^ n ≤ v.valuation K b := by
      by_cases hB0 : B = 0
      · subst hB0
        refine ⟨1, fun n => ?_⟩
        have h0 : v.valuation K (y n) ^ N * v.valuation K π ^ n = 0 :=
          le_antisymm (by rw [hπ_val]; exact hB n) zero_le
        rw [h0]; exact zero_le
      · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hB0
        let e_g : ℤ := Multiplicative.toAdd g
        refine ⟨π ^ (-e_g), fun n => ?_⟩
        rw [map_zpow₀, hπ_val]
        have hEq : (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (-e_g) = WithZero.coe g := by
          rw [← WithZero.coe_zpow, ← ofAdd_zsmul]
          congr 1
          simp [e_g]
        change v.valuation K (y n) ^ N *
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n ≤
          (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ (-e_g)
        rw [hEq]
        exact hB n
    obtain ⟨b, hb⟩ := hB_K
    have hbounded : ∃ B_L : WithZero (Multiplicative ℤ), ∀ n : ℕ, w.valuation L (y_sc n) ≤ B_L := by
      refine ⟨max 1 (w.valuation L (algebraMap K L b)), fun n => ?_⟩
      by_cases hle1 : w.valuation L (y_sc n) ≤ 1
      · exact le_trans hle1 (le_max_left _ _)
      · push Not at hle1
        have hle_pow : w.valuation L (y_sc n) ≤ w.valuation L (y_sc n) ^ N := by
          calc w.valuation L (y_sc n) = w.valuation L (y_sc n) ^ 1 := (pow_one _).symm
            _ ≤ w.valuation L (y_sc n) ^ N := pow_le_pow_right₀ (le_of_lt hle1) hN
        have hpow_eq : w.valuation L (y_sc n) ^ N =
            w.valuation L (algebraMap K L (y n ^ N * π ^ n)) := by
          simp only [y_sc, yL, map_mul, map_pow, mul_pow]
          rw [← pow_mul, mul_comm n N, pow_mul, ← map_pow, hϖ_pow, mul_comm]
        have hle_b : w.valuation L (algebraMap K L (y n ^ N * π ^ n)) ≤
            w.valuation L (algebraMap K L b) := by
          rw [val_le_iff_of_prime_over v w hwv, map_mul, map_pow, map_pow]
          exact hb n
        exact le_trans hle_pow (by rw [hpow_eq]; exact le_trans hle_b (le_max_right _ _))
    have hysc_le : ∀ n : ℕ, w.valuation L (y_sc n) ≤ 1 :=
      val_series_root_le_one_of_bounded_int (w.valuation L) hd hcsc_mon hcsc_val hroot_sc hbounded
    intro n
    have h1 : w.valuation L (y_sc n) ^ N ≤ 1 := pow_le_one' (hysc_le n) N
    have hpow_eq : w.valuation L (y_sc n) ^ N =
        w.valuation L (algebraMap K L (y n ^ N * π ^ n)) := by
      simp only [y_sc, yL, map_mul, map_pow, mul_pow]
      rw [← pow_mul, mul_comm n N, pow_mul, ← map_pow, hϖ_pow, mul_comm]
    rw [hpow_eq, hwv, map_mul, map_pow, map_pow] at h1
    exact h1
  intro n
  by_contra hgt
  push Not at hgt
  have hne : v.valuation K (y n) ≠ 0 := ne_of_gt (lt_trans (WithZero.zero_lt_coe 1) hgt)
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hne
  have hg_pos : (1 : ℤ) ≤ Multiplicative.toAdd g := by
    have h1 : (1 : Multiplicative ℤ) < g := WithZero.coe_lt_coe.mp (hg ▸ hgt)
    have h2 : (0 : ℤ) < Multiplicative.toAdd g := h1
    omega
  have hbound := hpow_le (n + 1) (by omega) n
  rw [← hg, hπ_val] at hbound
  have hge_one : WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ≤
      (WithZero.coe g) ^ (n + 1) * (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n := by
    rw [← WithZero.coe_pow, ← WithZero.coe_pow, ← WithZero.coe_mul]
    refine WithZero.coe_le_coe.mpr ?_
    change (1 : ℤ) ≤ (n + 1 : ℕ) • Multiplicative.toAdd g + n • (-1 : ℤ)
    simp only [nsmul_eq_mul]
    push_cast
    nlinarith
  have hcontra : WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ≤ (1 : WithZero (Multiplicative ℤ)) :=
    le_trans hge_one hbound
  have hcontra' : (1 : ℤ) ≤ 0 := WithZero.coe_le_coe.mp hcontra
  omega

end RadiusGeOneIntegrality

/-! ### 3. Minimal Unit-Index Lemmas for Cauchy Powers -/

section CauchyPowUnitIndex

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma val_add_eq_of_lt (v : Valuation K Γ₀) {a b : K} (h : v a < v b) :
    v (a + b) = v b := by
  refine le_antisymm (le_trans (v.map_add a b) (max_le (le_of_lt h) (le_refl _))) ?_
  by_contra hlt
  push Not at hlt
  have hrew : b = (a + b) + (-a) := by ring
  have hle : v b ≤ max (v (a + b)) (v a) := by
    conv_lhs => rw [hrew]
    simpa [Valuation.map_neg] using v.map_add (a + b) (-a)
  exact not_lt_of_ge hle (max_lt hlt h)

private lemma val_finset_sum_lt' (v : Valuation K Γ₀) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K) {B : Γ₀} (hB : 0 < B) (hf : ∀ i ∈ s, v (f i) < B) :
    v (∑ i ∈ s, f i) < B := by
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _)
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma val_cauchyPow_le_one (v : Valuation K Γ₀) {f : ℕ → K}
    (hf : ∀ k, v (f k) ≤ 1) (m n : ℕ) : v (cauchyPow f m n) ≤ 1 := by
  induction m generalizing n with
  | zero =>
    rw [cauchyPow_zero_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [cauchyPow_succ_apply]
    refine val_finset_sum_le v _ _ fun k _ => ?_
    rw [map_mul]
    calc v (cauchyPow f m k) * v (f (n - k))
        ≤ 1 * 1 := mul_le_mul' (ih k) (hf (n - k))
      _ = 1 := mul_one 1

/-- If `f` is `v`-integral and `∀ k < a, v (f k) < 1`, then for every `m ≥ 1` and every
`n < m * a`, `v (cauchyPow f m n) < 1`. -/
theorem val_cauchyPow_lt_one_of_lt_minUnit (v : Valuation K Γ₀) {f : ℕ → K} {a : ℕ}
    (hf : ∀ k, v (f k) ≤ 1) (hlt : ∀ k < a, v (f k) < 1) :
    ∀ m n : ℕ, n < m * a → v (cauchyPow f m n) < 1 := by
  intro m
  induction m with
  | zero =>
    intro n hn
    simp at hn
  | succ m ih =>
    intro n hn
    rw [cauchyPow_succ_apply]
    refine val_finset_sum_lt' v _ _ zero_lt_one fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_mul]
    by_cases hka : k < m * a
    · calc v (cauchyPow f m k) * v (f (n - k))
          ≤ v (cauchyPow f m k) * 1 := mul_le_mul_of_nonneg_left (hf (n - k)) zero_le
        _ = v (cauchyPow f m k) := mul_one _
        _ < 1 := ih k hka
    · have hsub : n - k < a := by
        rw [Nat.succ_mul] at hn
        omega
      calc v (cauchyPow f m k) * v (f (n - k))
          ≤ 1 * v (f (n - k)) := mul_le_mul_of_nonneg_right (val_cauchyPow_le_one v hf m k) zero_le
        _ = v (f (n - k)) := one_mul _
        _ < 1 := hlt (n - k) hsub

/-- If `f` is `v`-integral, `∀ k < a, v (f k) < 1`, and `v (f a) = 1`, then
`v (cauchyPow f m (m * a) - f a ^ m) < 1`, and hence `v (cauchyPow f m (m * a)) = 1`. -/
theorem val_cauchyPow_eq_one_at_minUnit (v : Valuation K Γ₀) {f : ℕ → K} {a : ℕ}
    (hf : ∀ k, v (f k) ≤ 1) (hlt : ∀ k < a, v (f k) < 1) (heq : v (f a) = 1) (m : ℕ) :
    v (cauchyPow f m (m * a) - f a ^ m) < 1 ∧ v (cauchyPow f m (m * a)) = 1 := by
  have hdiff : ∀ m : ℕ, v (cauchyPow f m (m * a) - f a ^ m) < 1 := by
    intro m
    induction m with
    | zero =>
      simp [cauchyPow_zero_apply]
    | succ m ih =>
      rw [cauchyPow_succ_apply, cauchyMul, pow_succ]
      have hma_mem : m * a ∈ Finset.range ((m + 1) * a + 1) := by
        rw [Finset.mem_range, Nat.succ_mul]; omega
      rw [← Finset.add_sum_erase _ _ hma_mem]
      have hsub_eq : (m + 1) * a - m * a = a := by rw [Nat.succ_mul]; omega
      rw [hsub_eq]
      have hrew : cauchyPow f m (m * a) * f a +
          ∑ x ∈ (Finset.range ((m + 1) * a + 1)).erase (m * a),
            cauchyPow f m x * f ((m + 1) * a - x) - f a ^ m * f a =
          (cauchyPow f m (m * a) - f a ^ m) * f a +
          ∑ x ∈ (Finset.range ((m + 1) * a + 1)).erase (m * a),
            cauchyPow f m x * f ((m + 1) * a - x) := by ring
      rw [hrew]
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul, heq, mul_one]; exact ih
      · refine val_finset_sum_lt' v _ _ zero_lt_one fun x hx => ?_
        rw [Finset.mem_erase, Finset.mem_range] at hx
        rw [map_mul]
        by_cases hlt_x : x < m * a
        · calc v (cauchyPow f m x) * v (f ((m + 1) * a - x))
              ≤ v (cauchyPow f m x) * 1 := mul_le_mul_of_nonneg_left (hf _) zero_le
            _ = v (cauchyPow f m x) := mul_one _
            _ < 1 := val_cauchyPow_lt_one_of_lt_minUnit v hf hlt m x hlt_x
        · have hsub_lt : (m + 1) * a - x < a := by rw [Nat.succ_mul]; omega
          calc v (cauchyPow f m x) * v (f ((m + 1) * a - x))
              ≤ 1 * v (f ((m + 1) * a - x)) :=
                mul_le_mul_of_nonneg_right (val_cauchyPow_le_one v hf m x) zero_le
            _ = v (f ((m + 1) * a - x)) := one_mul _
            _ < 1 := hlt _ hsub_lt
  refine ⟨hdiff m, ?_⟩
  have hpow1 : v (f a ^ m) = 1 := by rw [map_pow, heq, one_pow]
  have hadd : cauchyPow f m (m * a) = (cauchyPow f m (m * a) - f a ^ m) + f a ^ m := by ring
  rw [hadd, val_add_eq_of_lt v (by rw [hpow1]; exact hdiff m), hpow1]

end CauchyPowUnitIndex

/-! ### 4. Exact Depressed-Cubic Discriminant and Trichotomy -/

section DepressedCubic

/-- Exact algebraic formula for the resultant `Res_Y(Y^3 + p Y + q, 3 Y^2 + p, 3, 2)`
over any commutative ring `R`: `4 * p^3 + 27 * q^2`. -/
theorem resultant_depressed_cubic {R : Type*} [CommRing R] (p q : R) :
    let G : Polynomial R :=
      Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q
    G.resultant G.derivative 3 2 = 4 * p ^ 3 + 27 * q ^ 2 := by
  intro G
  have hG_coeff : ∀ i, G.coeff i =
      if i = 3 then 1 else if i = 1 then p else if i = 0 then q else 0 := by
    intro i
    simp only [G, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    rcases i with _ | _ | _ | _ | i <;> simp
  have hGd_eq : G.derivative =
      Polynomial.C (3 : R) * Polynomial.X ^ 2 + Polynomial.C p := by
    simp only [G, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    norm_num
  have hGd_coeff : ∀ i, G.derivative.coeff i =
      if i = 2 then 3 else if i = 0 then p else 0 := by
    intro i
    rw [hGd_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    rcases i with _ | _ | _ | i <;> simp
  have hM : G.sylvester G.derivative 3 2 =
      !![p, 0, 0, q, 0;
         0, p, 0, p, q;
         3, 0, p, 0, p;
         0, 3, 0, 1, 0;
         0, 0, 3, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, hG_coeff, hGd_coeff]
  rw [Polynomial.resultant, hM]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Fin.succAbove, Fin.castSucc_zero,
    Fin.val_zero, Fin.val_succ, Fin.isValue, Fin.lt_def, pow_zero, pow_one,
    one_mul, neg_mul, zero_mul, mul_zero, add_zero, zero_add]
  norm_num
  ring

/-- For any depressed monic cubic power series (`IsMonicSeries c 3` and `∀ k, c 2 k = 0`),
`seriesDiscCoeff c 3 k = 4 * cauchyPow (c 1) 3 k + 27 * cauchyPow (c 0) 2 k`. -/
theorem seriesDiscCoeff_depressed_cubic {K : Type*} [Field K]
    {c : ℕ → ℕ → K} (hc_mon : IsMonicSeries c 3) (hc2 : ∀ k, c 2 k = 0) (k : ℕ) :
    seriesDiscCoeff c 3 k = 4 * cauchyPow (c 1) 3 k + 27 * cauchyPow (c 0) 2 k := by
  unfold seriesDiscCoeff
  dsimp only
  set p : Polynomial K := seqTrunc (c 1) (k + 1)
  set q : Polynomial K := seqTrunc (c 0) (k + 1)
  have hbiv : bivTrunc c (k + 1) 3 =
      Polynomial.X ^ 3 + Polynomial.C p * Polynomial.X + Polynomial.C q := by
    apply Polynomial.ext
    intro j
    rw [bivTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    rcases j with _ | _ | _ | _ | j
    · simp [q]
    · simp [p]
    · have hc2_tr : seqTrunc (c 2) (k + 1) = 0 := by
        ext t; rw [seqTrunc_coeff]; split_ifs <;> simp [hc2]
      simp [hc2_tr]
    · have hc3_tr : seqTrunc (c 3) (k + 1) = 1 := by
        ext t
        rw [seqTrunc_coeff, Polynomial.coeff_one]
        split_ifs with ht1 ht2
        · subst ht2; simp [hc_mon.1 0]
        · simp [hc_mon.1 t, ht2]
        · omega
        · rfl
      simp [hc3_tr]
    · simp
  rw [hbiv, resultant_depressed_cubic p q, Polynomial.coeff_add]
  have h4 : ((4 : Polynomial K) * p ^ 3).coeff k = 4 * (p ^ 3).coeff k := by
    rw [show (4 : Polynomial K) = Polynomial.C (4 : K) from (map_ofNat Polynomial.C 4).symm,
      Polynomial.coeff_C_mul]
  have h27 : ((27 : Polynomial K) * q ^ 2).coeff k = 27 * (q ^ 2).coeff k := by
    rw [show (27 : Polynomial K) = Polynomial.C (27 : K) from (map_ofNat Polynomial.C 27).symm,
      Polynomial.coeff_C_mul]
  rw [h4, h27, coeff_pow_seqTrunc_eq (c 1) 3 (Nat.lt_succ_self k),
    coeff_pow_seqTrunc_eq (c 0) 2 (Nat.lt_succ_self k)]

/-- **Unit-Discriminant Order Trichotomy for Tame Depressed Cubics (`v 6 = 1`)**:
for any monic `v`-integral depressed cubic (`IsMonicSeries c 3`, `∀ k, c 2 k = 0`) at a tame
place `v 6 = 1` with `∃ j < 3, ∃ k, v (c j k) = 1` and unit-discriminant order `ν`, either:
1. `v (seriesDiscCoeff c 3 ν) = 1`, OR
2. `v (seriesDiscCoeff c 3 ν) < 1`, both `c 1` and `c 0` have `v`-unit coefficients whose minimal
   unit indices satisfy `a_p = 2 * m` and `a_q = 3 * m` for some `m : ℕ`, and every discriminant
   coefficient lies strictly in the maximal ideal (`∀ k, v (seriesDiscCoeff c 3 k) < 1`). -/
theorem tame_depressed_cubic_unit_disc_trichotomy
    {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {ν : ℕ} {c : ℕ → ℕ → K}
    (hv6 : v (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc2 : ∀ k, c 2 k = 0)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hunit_ex : ∃ j < 3, ∃ k, v (c j k) = 1)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c 3 k) ≤ v (seriesDiscCoeff c 3 ν)) :
    v (seriesDiscCoeff c 3 ν) = 1 ∨
      (v (seriesDiscCoeff c 3 ν) < 1 ∧
        (∀ k, v (seriesDiscCoeff c 3 k) < 1) ∧
        ∃ m : ℕ,
          v (c 1 (2 * m)) = 1 ∧ (∀ k < 2 * m, v (c 1 k) < 1) ∧
          v (c 0 (3 * m)) = 1 ∧ (∀ k < 3 * m, v (c 0 k) < 1)) := by
  have hv2 : v (2 : K) = 1 := by
    have h6 : v (2 : K) * v (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    exact le_antisymm (val_natCast_le_one v 2)
      (by
        by_contra hlt
        push Not at hlt
        have : v (2 : K) * v (3 : K) < 1 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left (val_natCast_le_one v 3) zero_le)
            (by rw [mul_one]; exact hlt)
        rw [h6] at this; exact lt_irrefl _ this)
  have hv3 : v (3 : K) = 1 := by
    have h6 : v (2 : K) * v (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    rw [hv2, one_mul] at h6; exact h6
  have hv4 : v (4 : K) = 1 := by
    have : (4 : K) = (2 : K) ^ 2 := by norm_num
    rw [this, map_pow, hv2, one_pow]
  have hv27 : v (27 : K) = 1 := by
    have : (27 : K) = (3 : K) ^ 3 := by norm_num
    rw [this, map_pow, hv3, one_pow]
  have hΔ_le1 : v (seriesDiscCoeff c 3 ν) ≤ 1 := val_seriesDiscCoeff_le_one v hc_val 3 ν
  by_cases hΔ1 : v (seriesDiscCoeff c 3 ν) = 1
  · exact Or.inl hΔ1
  · right
    have hΔ_lt1 : v (seriesDiscCoeff c 3 ν) < 1 := lt_of_le_of_ne hΔ_le1 hΔ1
    have hall_lt1 : ∀ k, v (seriesDiscCoeff c 3 k) < 1 := fun k =>
      lt_of_le_of_lt (hΔ_unit k) hΔ_lt1
    have hcontra_p : ∀ a_p : ℕ, v (c 1 a_p) = 1 → (∀ k < a_p, v (c 1 k) < 1) →
        v (cauchyPow (c 0) 2 (3 * a_p)) < 1 → False := by
      intro a_p hap_eq hap_lt hq_lt
      have hp3_eq : v (4 * cauchyPow (c 1) 3 (3 * a_p)) = 1 := by
        rw [map_mul, hv4, one_mul]
        exact (val_cauchyPow_eq_one_at_minUnit v (hc_val 1) hap_lt hap_eq 3).2
      have hq2_lt : v (27 * cauchyPow (c 0) 2 (3 * a_p)) < 1 := by
        rw [map_mul, hv27, one_mul]; exact hq_lt
      have hΔ_eq1 : v (seriesDiscCoeff c 3 (3 * a_p)) = 1 := by
        rw [seriesDiscCoeff_depressed_cubic hc_mon hc2 (3 * a_p), add_comm,
          val_add_eq_of_lt v (hp3_eq ▸ hq2_lt), hp3_eq]
      exact ne_of_lt (hall_lt1 (3 * a_p)) hΔ_eq1
    have hcontra_q : ∀ a_q : ℕ, v (c 0 a_q) = 1 → (∀ k < a_q, v (c 0 k) < 1) →
        v (cauchyPow (c 1) 3 (2 * a_q)) < 1 → False := by
      intro a_q haq_eq haq_lt hp_lt
      have hq2_eq : v (27 * cauchyPow (c 0) 2 (2 * a_q)) = 1 := by
        rw [map_mul, hv27, one_mul]
        exact (val_cauchyPow_eq_one_at_minUnit v (hc_val 0) haq_lt haq_eq 2).2
      have hp3_lt : v (4 * cauchyPow (c 1) 3 (2 * a_q)) < 1 := by
        rw [map_mul, hv4, one_mul]; exact hp_lt
      have hΔ_eq1 : v (seriesDiscCoeff c 3 (2 * a_q)) = 1 := by
        rw [seriesDiscCoeff_depressed_cubic hc_mon hc2 (2 * a_q),
          val_add_eq_of_lt v (hq2_eq ▸ hp3_lt), hq2_eq]
      exact ne_of_lt (hall_lt1 (2 * a_q)) hΔ_eq1
    have hp_or_q : (∃ k, v (c 1 k) = 1) ∨ (∃ k, v (c 0 k) = 1) := by
      obtain ⟨j, hj, k, hjk⟩ := hunit_ex
      interval_cases j
      · exact Or.inr ⟨k, hjk⟩
      · exact Or.inl ⟨k, hjk⟩
      · rw [hc2 k, map_zero] at hjk; exact False.elim (zero_ne_one hjk)
    have hboth : (∃ k, v (c 1 k) = 1) ∧ (∃ k, v (c 0 k) = 1) := by
      rcases hp_or_q with hp_ex | hq_ex
      · refine ⟨hp_ex, ?_⟩
        by_contra hq_none
        push Not at hq_none
        have hq_all_lt : ∀ k, v (c 0 k) < 1 := fun k => lt_of_le_of_ne (hc_val 0 k) (hq_none k)
        classical
        let a_p := Nat.find hp_ex
        have hap_eq : v (c 1 a_p) = 1 := Nat.find_spec hp_ex
        have hap_lt : ∀ k < a_p, v (c 1 k) < 1 := fun k hk =>
          lt_of_le_of_ne (hc_val 1 k) (Nat.find_min hp_ex hk)
        have hq2_lt : v (cauchyPow (c 0) 2 (3 * a_p)) < 1 :=
          val_cauchyPow_lt_one_of_lt_minUnit v (hc_val 0)
            (fun k _ => hq_all_lt k) 2 (3 * a_p) (by omega : 3 * a_p < 2 * (3 * a_p + 1))
        exact hcontra_p a_p hap_eq hap_lt hq2_lt
      · refine ⟨?_, hq_ex⟩
        by_contra hp_none
        push Not at hp_none
        have hp_all_lt : ∀ k, v (c 1 k) < 1 := fun k => lt_of_le_of_ne (hc_val 1 k) (hp_none k)
        classical
        let a_q := Nat.find hq_ex
        have haq_eq : v (c 0 a_q) = 1 := Nat.find_spec hq_ex
        have haq_lt : ∀ k < a_q, v (c 0 k) < 1 := fun k hk =>
          lt_of_le_of_ne (hc_val 0 k) (Nat.find_min hq_ex hk)
        have hp3_lt : v (cauchyPow (c 1) 3 (2 * a_q)) < 1 :=
          val_cauchyPow_lt_one_of_lt_minUnit v (hc_val 1)
            (fun k _ => hp_all_lt k) 3 (2 * a_q) (by omega : 2 * a_q < 3 * (2 * a_q + 1))
        exact hcontra_q a_q haq_eq haq_lt hp3_lt
    classical
    let a_p := Nat.find hboth.1
    let a_q := Nat.find hboth.2
    have hap_eq : v (c 1 a_p) = 1 := Nat.find_spec hboth.1
    have hap_lt : ∀ k < a_p, v (c 1 k) < 1 := fun k hk =>
      lt_of_le_of_ne (hc_val 1 k) (Nat.find_min hboth.1 hk)
    have haq_eq : v (c 0 a_q) = 1 := Nat.find_spec hboth.2
    have haq_lt : ∀ k < a_q, v (c 0 k) < 1 := fun k hk =>
      lt_of_le_of_ne (hc_val 0 k) (Nat.find_min hboth.2 hk)
    have hrel : 3 * a_p = 2 * a_q := by
      rcases lt_trichotomy (3 * a_p) (2 * a_q) with hlt | heq | hgt
      · exact False.elim (hcontra_p a_p hap_eq hap_lt
          (val_cauchyPow_lt_one_of_lt_minUnit v (hc_val 0) haq_lt 2 (3 * a_p) hlt))
      · exact heq
      · exact False.elim (hcontra_q a_q haq_eq haq_lt
          (val_cauchyPow_lt_one_of_lt_minUnit v (hc_val 1) hap_lt 3 (2 * a_q) hgt))
    refine ⟨hΔ_lt1, hall_lt1, a_q - a_p, ?_, ?_, ?_, ?_⟩
    · have : 2 * (a_q - a_p) = a_p := by omega
      rwa [this]
    · have : 2 * (a_q - a_p) = a_p := by omega
      rwa [this]
    · have : 3 * (a_q - a_p) = a_q := by omega
      rwa [this]
    · have : 3 * (a_q - a_p) = a_q := by omega
      rwa [this]

/-- **Exact Radius-1 Integrality for Clean-Weierstrass Tame Depressed Cubics**:
if `c` is a monic `v`-integral depressed cubic at a tame place `v 6 = 1` (`p ≥ 5`) with
`c 1 0 = 0`, `c 0 0 = 0`, and both `c 1` and `c 0` vanish below their minimal unit indices
(`∀ j < 3, ∀ k, c j k ≠ 0 → ∃ k' ≤ k, v (c j k') = 1`), then every formal power series root
`y` is globally `v`-integral (`∀ n, v (y n) ≤ 1`). -/
theorem tame_deg_three_clean_weierstrass_radius_one
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hv6 : v.valuation K (6 : K) = 1)
    (hc_mon : IsMonicSeries c 3)
    (hc2 : ∀ k, c 2 k = 0)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hclean : ∀ j < 3, ∀ k, c j k ≠ 0 → ∃ k' ≤ k, v.valuation K (c j k') = 1)
    (hΔ_ne : seriesDiscCoeff c 3 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 3 k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c 3 k) ≤ v.valuation K (seriesDiscCoeff c 3 ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v.valuation K (y n) ≤ 1 := by
  have hv2 : v.valuation K (2 : K) = 1 := by
    have h6 : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    exact le_antisymm (val_natCast_le_one (v.valuation K) 2) (by
      by_contra hlt; push Not at hlt
      have : v.valuation K (2 : K) * v.valuation K (3 : K) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (val_natCast_le_one (v.valuation K) 3) zero_le)
          (by rw [mul_one]; exact hlt)
      rw [h6] at this; exact lt_irrefl _ this)
  have hv3 : v.valuation K (3 : K) = 1 := by
    have h6 : v.valuation K (2 : K) * v.valuation K (3 : K) = 1 := by
      rw [← map_mul]; norm_num; exact hv6
    rw [hv2, one_mul] at h6; exact h6
  -- Helper: given `(a, b)` with `b ≥ 1`, vanishing below `(3 - j) * a` for `seriesRamifyT b c`,
  -- and a `v`-unit at `(j₀, 0)` of the blowup, conclude `∀ m, v (y m) ≤ 1`.
  have hfinish : ∀ (a b : ℕ), 1 ≤ b →
      (∀ j < 3, ∀ k < (3 - j) * a, seriesRamifyT b c j k = 0) →
      (∃ j < 3, v.valuation K (seriesBlowupY a 3 (seriesRamifyT b c) j 0) = 1) →
      ∀ m : ℕ, v.valuation K (y m) ≤ 1 := by
    intro a b hb hvan hunit0
    obtain ⟨hcr_mon, hcr_val, _, hΔr_ne, hΔr_lt, hΔr_unit, hrootr⟩ :=
      seriesRamifyT_unitDisc (v.valuation K) hb hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
    let c_r := seriesRamifyT b c
    let y_r : ℕ → K := fun n => if b ∣ n then y (n / b) else 0
    obtain ⟨_, hcb_mon, hcb_val, _, hΔb_ne, hΔb_lt, hΔb_unit, hyb_zero, hrootb⟩ :=
      seriesBlowupY_unitDisc (v.valuation K) (by omega : 1 ≤ 3) hcr_mon hcr_val hvan
        hΔr_ne hΔr_lt hΔr_unit hrootr
    let c_b := seriesBlowupY a 3 c_r
    let y_b : ℕ → K := fun n => y_r (n + a)
    have hcb_tr0 : v.valuation K (c_b 2 0) < 1 := by
      have hc2_zero : c_b 2 0 = 0 := by
        simp only [c_b, c_r, seriesBlowupY, show (2 : ℕ) ≤ 3 by omega, ↓reduceIte, seriesRamifyT]
        split_ifs <;> simp [hc2]
      rw [hc2_zero, map_zero]; exact zero_lt_one
    obtain ⟨L, _, _, _, w, d₁, ν₁, c₁, hwv, hd₁_pos, hd₁_lt, _, hc₁_mon, hc₁_val,
        hΔ₁_ne, hΔ₁_lt, hΔ₁_unit, hroot₁⟩ :=
      tame_split_of_unit_const_coeff v (d := 3) (by omega) hv3 hcb_mon hcb_val hcb_tr0 hunit0
        hΔb_ne hΔb_lt hΔb_unit hrootb
    have hybL_le : ∀ n : ℕ, w.valuation L (algebraMap K L (y_b n)) ≤ 1 := by
      have hd12 : d₁ = 1 ∨ d₁ = 2 := by omega
      rcases hd12 with rfl | rfl
      · exact series_unitDisc_radius_bound_deg_one (w.valuation L) hc₁_mon hc₁_val hroot₁
      · have hw2 : w.valuation L (2 : L) = 1 := by
          have hcast : (2 : L) = algebraMap K L (2 : K) := (map_ofNat (algebraMap K L) 2).symm
          rw [hcast]
          exact (val_eq_one_iff_of_prime_over v w hwv (2 : K)).mpr hv2
        have hdeg2 := series_unitDisc_radius_bound_deg_two (w.valuation L) hc₁_mon hc₁_val
          hΔ₁_ne hΔ₁_lt hΔ₁_unit hroot₁
        intro n
        have hn := hdeg2 n
        rw [hw2, one_pow, one_pow, mul_one, map_inv₀, hw2, inv_one] at hn
        exact hn
    have hyb_le : ∀ n : ℕ, v.valuation K (y_b n) ≤ 1 :=
      pullback_series_le_one v w hwv hybL_le
    intro m
    by_cases hbm : b * m < a
    · have hz := hyb_zero (b * m) hbm
      simp only [ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m (by omega : 0 < b)] at hz
      rw [hz, map_zero]; exact zero_le
    · have hle : a ≤ b * m := by omega
      have hspec := hyb_le (b * m - a)
      have hadd : (b * m - a) + a = b * m := Nat.sub_add_cancel hle
      have heq : y_b (b * m - a) = y m := by
        simp only [y_b, y_r, hadd, ite_eq_left (dvd_mul_right b m)]
        rw [Nat.mul_div_cancel_left m (by omega : 0 < b)]
      rwa [heq] at hspec
  -- Not both `c 1` and `c 0` can vanish identically (since `Δ_ν ≠ 0`).
  have hne_pq : (∃ k, c 1 k ≠ 0) ∨ (∃ k, c 0 k ≠ 0) := by
    by_contra hboth
    push Not at hboth
    have hΔ0 : seriesDiscCoeff c 3 ν = 0 := by
      rw [seriesDiscCoeff_depressed_cubic hc_mon hc2 ν]
      have hp3 : cauchyPow (c 1) 3 ν = 0 := by
        have hzero : seqTrunc (c 1) (ν + 1) = 0 := by
          ext k; rw [seqTrunc_coeff]; split_ifs <;> simp [hboth.1]
        rw [← coeff_pow_seqTrunc_eq (c 1) 3 (Nat.lt_succ_self ν), hzero, zero_pow (by omega),
          Polynomial.coeff_zero]
      have hq2 : cauchyPow (c 0) 2 ν = 0 := by
        have hzero : seqTrunc (c 0) (ν + 1) = 0 := by
          ext k; rw [seqTrunc_coeff]; split_ifs <;> simp [hboth.2]
        rw [← coeff_pow_seqTrunc_eq (c 0) 2 (Nat.lt_succ_self ν), hzero, zero_pow (by omega),
          Polynomial.coeff_zero]
      rw [hp3, hq2]; ring
    exact hΔ_ne hΔ0
  -- Case split on whether `c 1` or `c 0` achieves the minimal Newton slope.
  classical
  by_cases hp_ex : ∃ k, c 1 k ≠ 0
  · let a_p := Nat.find hp_ex
    have hap_ne : c 1 a_p ≠ 0 := Nat.find_spec hp_ex
    have hap_min : ∀ k < a_p, c 1 k = 0 := fun k hk => of_not_not (Nat.find_min hp_ex hk)
    have hap_unit : v.valuation K (c 1 a_p) = 1 := by
      obtain ⟨k', hk'_le, hk'_unit⟩ := hclean 1 (by omega) a_p hap_ne
      have hk'_ne : c 1 k' ≠ 0 := fun h0 => by rw [h0, map_zero] at hk'_unit; exact zero_ne_one hk'_unit
      have hk'_eq : k' = a_p := le_antisymm hk'_le (not_lt.mp fun hlt => hk'_ne (hap_min k' hlt))
      rwa [← hk'_eq]
    by_cases hq_dom : ∃ k, c 0 k ≠ 0 ∧ 2 * k < 3 * a_p
    · have hq_ex : ∃ k, c 0 k ≠ 0 := let ⟨k, hk, _⟩ := hq_dom; ⟨k, hk⟩
      let a_q := Nat.find hq_ex
      have haq_ne : c 0 a_q ≠ 0 := Nat.find_spec hq_ex
      have haq_min : ∀ k < a_q, c 0 k = 0 := fun k hk => of_not_not (Nat.find_min hq_ex hk)
      have haq_lt : 2 * a_q < 3 * a_p := by
        obtain ⟨k, hk_ne, hk_lt⟩ := hq_dom
        have : a_q ≤ k := Nat.find_min' hq_ex hk_ne
        omega
      have haq_unit : v.valuation K (c 0 a_q) = 1 := by
        obtain ⟨k', hk'_le, hk'_unit⟩ := hclean 0 (by omega) a_q haq_ne
        have hk'_ne : c 0 k' ≠ 0 := fun h0 => by rw [h0, map_zero] at hk'_unit; exact zero_ne_one hk'_unit
        have hk'_eq : k' = a_q := le_antisymm hk'_le (not_lt.mp fun hlt => hk'_ne (haq_min k' hlt))
        rwa [← hk'_eq]
      refine hfinish a_q 3 (by omega) ?_ ?_
      · intro j hj k hk
        simp only [seriesRamifyT]
        split_ifs with hdvd
        · interval_cases j
          · exact haq_min (k / 3) (by omega)
          · exact hap_min (k / 3) (by omega)
          · exact hc2 _
        · rfl
      · refine ⟨0, by omega, ?_⟩
        simp only [seriesBlowupY, show (0 : ℕ) ≤ 3 by omega, ↓reduceIte, seriesRamifyT,
          Nat.zero_add, Nat.sub_zero, dvd_mul_right, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
        exact haq_unit
    · push Not at hq_dom
      refine hfinish a_p 2 (by omega) ?_ ?_
      · intro j hj k hk
        simp only [seriesRamifyT]
        split_ifs with hdvd
        · interval_cases j
          · by_contra hne0
            have hge := hq_dom (k / 2) hne0
            omega
          · exact hap_min (k / 2) (by omega)
          · exact hc2 _
        · rfl
      · refine ⟨1, by omega, ?_⟩
        simp only [seriesBlowupY, show (1 : ℕ) ≤ 3 by omega, ↓reduceIte, seriesRamifyT,
          Nat.zero_add, show 3 - 1 = 2 by omega, dvd_mul_right,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        exact hap_unit
  · have hq_ex : ∃ k, c 0 k ≠ 0 := hne_pq.resolve_left hp_ex
    push Not at hp_ex
    let a_q := Nat.find hq_ex
    have haq_ne : c 0 a_q ≠ 0 := Nat.find_spec hq_ex
    have haq_min : ∀ k < a_q, c 0 k = 0 := fun k hk => of_not_not (Nat.find_min hq_ex hk)
    have haq_unit : v.valuation K (c 0 a_q) = 1 := by
      obtain ⟨k', hk'_le, hk'_unit⟩ := hclean 0 (by omega) a_q haq_ne
      have hk'_ne : c 0 k' ≠ 0 := fun h0 => by rw [h0, map_zero] at hk'_unit; exact zero_ne_one hk'_unit
      have hk'_eq : k' = a_q := le_antisymm hk'_le (not_lt.mp fun hlt => hk'_ne (haq_min k' hlt))
      rwa [← hk'_eq]
    refine hfinish a_q 3 (by omega) ?_ ?_
    · intro j hj k hk
      simp only [seriesRamifyT]
      split_ifs with hdvd
      · interval_cases j
        · exact haq_min (k / 3) (by omega)
        · exact hp_ex _
        · exact hc2 _
      · rfl
    · refine ⟨0, by omega, ?_⟩
      simp only [seriesBlowupY, show (0 : ℕ) ≤ 3 by omega, ↓reduceIte, seriesRamifyT,
        Nat.zero_add, Nat.sub_zero, dvd_mul_right, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
      exact haq_unit

end DepressedCubic

end Smale5
