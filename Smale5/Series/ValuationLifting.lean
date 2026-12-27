/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Transformations

/-! # Valuation extension and rescaling

Base change to a valued extension and scaling by an element of the maximal ideal
transfer the power series estimates between fields.
-/

open scoped BigOperators
open NumberField IsDedekindDomain

namespace Smale5

section SeriesBaseChange

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of a formal power series coefficient family `c : ℕ → ℕ → R` along a ring
homomorphism `f : R →+* S`. -/
def seriesMap (f : R →+* S) (c : ℕ → ℕ → R) : ℕ → ℕ → S :=
  fun j k => f (c j k)

lemma bivTrunc_seriesMap (f : R →+* S) (c : ℕ → ℕ → R) (M d : ℕ) :
    bivTrunc (seriesMap f c) M d = mapBivPoly f (bivTrunc c M d) := by
  ext j k
  rw [mapBivPoly_coeff, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
  split_ifs <;> simp [seriesMap]

lemma isMonicSeries_seriesMap (f : R →+* S) {c : ℕ → ℕ → R} {d : ℕ}
    (hc : IsMonicSeries c d) : IsMonicSeries (seriesMap f c) d := by
  refine ⟨fun k => ?_, fun j hj k => ?_⟩
  · simp only [seriesMap, hc.1 k]
    split_ifs <;> simp
  · simp only [seriesMap, hc.2 j hj k, map_zero]

lemma seriesDiscCoeff_seriesMap {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (c : ℕ → ℕ → K) (d k : ℕ) :
    seriesDiscCoeff (seriesMap f c) d k = f (seriesDiscCoeff c d k) := by
  unfold seriesDiscCoeff
  dsimp only
  rw [bivTrunc_seriesMap, mapBivPoly_derivative, mapBivPoly_resultant, Polynomial.coeff_map]

lemma seriesMap_root (f : R →+* S) {c : ℕ → ℕ → R} {y : ℕ → R} {d : ℕ}
    (hroot : ∀ M, (Polynomial.X : Polynomial R) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ M, (Polynomial.X : Polynomial S) ^ M ∣
      (bivTrunc (seriesMap f c) M d).eval (seqTrunc (fun n => f (y n)) M) := by
  intro M
  rw [bivTrunc_seriesMap]
  have htrunc : seqTrunc (fun n => f (y n)) M = (seqTrunc y M).map f := by
    ext k
    rw [Polynomial.coeff_map, seqTrunc_coeff, seqTrunc_coeff]
    split_ifs <;> simp
  rw [htrunc]
  change (Polynomial.X : Polynomial S) ^ M ∣
    ((bivTrunc c M d).map (Polynomial.mapRingHom f)).eval ((Polynomial.mapRingHom f) (seqTrunc y M))
  rw [Polynomial.eval_map_apply]
  obtain ⟨q, hq⟩ := hroot M
  refine ⟨q.map f, ?_⟩
  have hmap := congrArg (Polynomial.map f) hq
  simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] using hmap

end SeriesBaseChange

section ValuationOrderReflection

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Exact valuation order reflection along an extended place `w ∣ v` (for all `a, b : K`). -/
theorem val_le_iff_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    (a b : K) :
    w.valuation L (algebraMap K L a) ≤ w.valuation L (algebraMap K L b) ↔
      v.valuation K a ≤ v.valuation K b := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, map_eq_zero]
  · have hwb_ne : w.valuation L (algebraMap K L b) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hb)
    have hvb_ne : v.valuation K b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    have h1 : w.valuation L (algebraMap K L (a / b)) ≤ 1 ↔ v.valuation K (a / b) ≤ 1 := hwv (a / b)
    rw [map_div₀, map_div₀, map_div₀] at h1
    constructor
    · intro h
      have hdiv : w.valuation L (algebraMap K L a) / w.valuation L (algebraMap K L b) ≤ 1 := by
        rw [div_eq_mul_inv]
        have h' := mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ (w.valuation L (algebraMap K L b))⁻¹)
        rwa [mul_inv_cancel₀ hwb_ne] at h'
      have hvdiv := h1.mp hdiv
      rw [div_eq_mul_inv] at hvdiv
      have h' := mul_le_mul_of_nonneg_right hvdiv (zero_le : 0 ≤ v.valuation K b)
      rwa [mul_assoc, inv_mul_cancel₀ hvb_ne, mul_one, one_mul] at h'
    · intro h
      have hdiv : v.valuation K a / v.valuation K b ≤ 1 := by
        rw [div_eq_mul_inv]
        have h' := mul_le_mul_of_nonneg_right h (zero_le : 0 ≤ (v.valuation K b)⁻¹)
        rwa [mul_inv_cancel₀ hvb_ne] at h'
      have hwdiv := h1.mpr hdiv
      rw [div_eq_mul_inv] at hwdiv
      have h' := mul_le_mul_of_nonneg_right hwdiv (zero_le : 0 ≤ w.valuation L (algebraMap K L b))
      rwa [mul_assoc, inv_mul_cancel₀ hwb_ne, mul_one, one_mul] at h'

lemma val_lt_one_iff_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    (x : K) :
    w.valuation L (algebraMap K L x) < 1 ↔ v.valuation K x < 1 := by
  have h1 := val_le_iff_of_prime_over v w hwv 1 x
  simp only [map_one] at h1
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (h1.mpr hge) hlt
  · intro hlt
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (h1.mp hge) hlt

lemma val_eq_one_iff_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    (x : K) :
    w.valuation L (algebraMap K L x) = 1 ↔ v.valuation K x = 1 := by
  have hle := hwv x
  have hge := val_le_iff_of_prime_over v w hwv 1 x
  simp only [map_one] at hge
  constructor
  · intro h
    exact le_antisymm (hle.mp (le_of_eq h)) (hge.mp (le_of_eq h.symm))
  · intro h
    exact le_antisymm (hle.mpr (le_of_eq h)) (hge.mpr (le_of_eq h.symm))

/-- Base change of a monic `v`-integral unit-discriminant power series along an extended place
`w ∣ v` preserves monicity, `w`-integrality, discriminant order `ν`, the unit-discriminant
condition, and formal roots. -/
theorem seriesMap_unitDisc_of_prime_over
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v.valuation K (c j k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
      v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    let cL := seriesMap (algebraMap K L) c
    let yL := fun n => algebraMap K L (y n)
    IsMonicSeries cL d ∧
    (∀ j k, w.valuation L (cL j k) ≤ 1) ∧
    seriesDiscCoeff cL d ν ≠ 0 ∧
    (∀ k < ν, seriesDiscCoeff cL d k = 0) ∧
    (∀ k, w.valuation L (seriesDiscCoeff cL d k) ≤ w.valuation L (seriesDiscCoeff cL d ν)) ∧
    (∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc cL M d).eval (seqTrunc yL M)) := by
  dsimp only
  refine ⟨isMonicSeries_seriesMap _ hc_mon,
    fun j k => (hwv (c j k)).mpr (hc_val j k),
    ?_, ?_, ?_, seriesMap_root _ hroot⟩
  · rw [seriesDiscCoeff_seriesMap]
    exact (map_ne_zero (algebraMap K L)).mpr hΔ_ne
  · intro k hk
    rw [seriesDiscCoeff_seriesMap, hΔ_lt k hk, map_zero]
  · intro k
    rw [seriesDiscCoeff_seriesMap, seriesDiscCoeff_seriesMap]
    exact (val_le_iff_of_prime_over v w hwv _ _).mpr (hΔ_unit k)

/-- Pull back a uniform radius bound from an extended place `w ∣ v` on a finite extension `L / K`
back to `v` on `K`. -/
theorem pullback_series_radius_bound
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    {y : ℕ → K} {r : K} {B_L : WithZero (Multiplicative ℤ)}
    (hB_L : ∀ n : ℕ, w.valuation L (algebraMap K L (y n)) *
      (w.valuation L (algebraMap K L r)) ^ n ≤ B_L) :
    ∃ B : WithZero (Multiplicative ℤ),
      ∀ n : ℕ, v.valuation K (y n) * (v.valuation K r) ^ n ≤ B := by
  obtain ⟨π₀, hπ₀_mem, hπ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let π : K := algebraMap (𝓞 K) K π₀
  have hπ_ne : π ≠ 0 :=
    fun h0 => hπ₀_ne (IsFractionRing.injective (𝓞 K) K (by simpa [π] using h0))
  have hvπ_lt : v.valuation K π < 1 :=
    (HeightOneSpectrum.valuation_lt_one_iff_mem v π₀).mpr hπ₀_mem
  have hwπ_lt : w.valuation L (algebraMap K L π) < 1 :=
    (val_lt_one_iff_of_prime_over v w hwv π).mpr hvπ_lt
  have hwπ_ne : w.valuation L (algebraMap K L π) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hπ_ne)
  have hex_k : ∃ k : ℕ, B_L ≤ w.valuation L (algebraMap K L (π⁻¹ ^ k)) := by
    cases hBL : B_L with
    | zero => exact ⟨0, zero_le⟩
    | coe bL =>
      cases hπw : w.valuation L (algebraMap K L π) with
      | zero => exact False.elim (hwπ_ne hπw)
      | coe aπ =>
        have ha_neg : Multiplicative.toAdd aπ < 0 := by
          rw [hπw] at hwπ_lt
          exact WithZero.coe_lt_coe.mp hwπ_lt
        let k : ℕ := (max (Multiplicative.toAdd bL) 0).toNat
        refine ⟨k, ?_⟩
        rw [map_pow, map_inv₀, map_pow, map_inv₀, hπw]
        change WithZero.coe bL ≤ WithZero.coe ((aπ⁻¹) ^ k)
        refine WithZero.coe_le_coe.mpr ?_
        show Multiplicative.toAdd bL ≤ Multiplicative.toAdd ((aπ⁻¹) ^ k)
        rw [toAdd_pow, toAdd_inv, nsmul_eq_mul]
        have : (k : ℤ) ≥ Multiplicative.toAdd bL := by omega
        nlinarith
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨v.valuation K (π⁻¹ ^ k), fun n => ?_⟩
  have hwn : w.valuation L (algebraMap K L (y n * r ^ n)) ≤
      w.valuation L (algebraMap K L (π⁻¹ ^ k)) := by
    rw [map_mul, map_pow, map_mul, map_pow]
    exact le_trans (hB_L n) hk
  have hvn := (val_le_iff_of_prime_over v w hwv _ _).mp hwn
  rwa [map_mul, map_pow] at hvn

/-- Pull back exact `w`-integrality `∀ n, w (algebraMap (y n)) ≤ 1` to `∀ n, v (y n) ≤ 1`. -/
lemma pullback_series_le_one
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hwv : ∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1)
    {y : ℕ → K}
    (hy : ∀ n, w.valuation L (algebraMap K L (y n)) ≤ 1) :
    ∀ n, v.valuation K (y n) ≤ 1 :=
  fun n => (hwv (y n)).mp (hy n)

end ValuationOrderReflection

section RootExtractionAndScalingDescent

/-- Extract an `m`-th root `ϖ^m = algebraMap K L a` in a finite number-field extension `L / K`
equipped with an extended place `w ∣ v`. -/
theorem exists_root_ext_of_prime_over
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a : K) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (ϖ : L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      ϖ ^ m = algebraMap K L a := by
  let P : Polynomial K := Polynomial.X ^ m - Polynomial.C a
  let L := P.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have : NumberField L := { to_finiteDimensional := inferInstance }
  obtain ⟨w, hwv, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
  have hP_deg : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hmap_deg : (P.map (algebraMap K L)).natDegree = m := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hP_deg]
  have hsplits : (P.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits P
  have hcard : (P.map (algebraMap K L)).roots.card = m := by
    rw [← hsplits.natDegree_eq_card_roots, hmap_deg]
  obtain ⟨ϖ, hϖ_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (P.map (algebraMap K L)).roots.card)
  have hϖ_root : (P.map (algebraMap K L)).IsRoot ϖ := Polynomial.isRoot_of_mem_roots hϖ_mem
  have hϖ_eq : ϖ ^ m = algebraMap K L a := by
    have hev : (P.map (algebraMap K L)).eval ϖ = 0 := hϖ_root
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hev
    exact hev
  exact ⟨L, inferInstance, inferInstance, inferInstance, w, ϖ, hwv, hϖ_eq⟩

private lemma le_of_pow_le_pow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {x y : Γ₀} {b : ℕ} (hb : 1 ≤ b) (h : x ^ b ≤ y ^ b) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (pow_lt_pow_left₀ hlt zero_le (by omega))

/-- **One-Shot Maximal-Ideal Scaling Descent**:
Given a monic `v`-integral power series `c` of degree `d ≥ 1` whose non-leading coefficients all
lie strictly in the maximal ideal (`∀ j < d, ∀ k, v (c j k) < 1`), with unit-normalized
discriminant of order `ν` and formal root `y`, there exists a finite number-field extension
`L / K`, an extended place `w ∣ v`, and a nonzero scalar `ϖ : L` with `w ϖ < 1` such that
`c_sc := seriesScaleY ϖ d (seriesMap (algebraMap K L) c)` and
`y_sc := fun n => ϖ⁻¹ * algebraMap K L (y n)` satisfy:
1. `IsMonicSeries c_sc d` and `∀ j k, w (c_sc j k) ≤ 1`,
2. **`∃ j < d, ∃ k, w (c_sc j k) = 1`** (achieves a `w`-unit coefficient in one step),
3. `seriesDiscCoeff c_sc d ν ≠ 0`, `∀ k < ν, seriesDiscCoeff c_sc d k = 0`, and
   `∀ k, w (seriesDiscCoeff c_sc d k) ≤ w (seriesDiscCoeff c_sc d ν)`,
4. `y_sc` is a formal power series root of `c_sc`,
5. any constant `y 0 = 0` is preserved (`y_sc 0 = 0`), and any vanishing `c j 0 = 0` is preserved
   (`c_sc j 0 = 0`). -/
theorem series_maximal_ideal_scale_descent
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 2 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_lt : ∀ j < d, ∀ k, v.valuation K (c j k) < 1)
    (hΔ_ne : seriesDiscCoeff c d ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c d k = 0)
    (hΔ_unit : ∀ k, v.valuation K (seriesDiscCoeff c d k) ≤
      v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (w : HeightOneSpectrum (𝓞 L)) (ϖ : L),
      (∀ x : K, w.valuation L (algebraMap K L x) ≤ 1 ↔ v.valuation K x ≤ 1) ∧
      ϖ ≠ 0 ∧ w.valuation L ϖ < 1 ∧
      let c_sc := seriesScaleY ϖ d (seriesMap (algebraMap K L) c)
      let y_sc : ℕ → L := fun n => ϖ⁻¹ * algebraMap K L (y n)
      IsMonicSeries c_sc d ∧
      (∀ j k, w.valuation L (c_sc j k) ≤ 1) ∧
      (∃ j < d, ∃ k, w.valuation L (c_sc j k) = 1) ∧
      seriesDiscCoeff c_sc d ν ≠ 0 ∧
      (∀ k < ν, seriesDiscCoeff c_sc d k = 0) ∧
      (∀ k, w.valuation L (seriesDiscCoeff c_sc d k) ≤
        w.valuation L (seriesDiscCoeff c_sc d ν)) ∧
      (∀ M, (Polynomial.X : Polynomial L) ^ M ∣ (bivTrunc c_sc M d).eval (seqTrunc y_sc M)) := by
  classical
  -- Step 1: Some non-leading coefficient `c j k` (`j < d`) is nonzero, otherwise `Δ_G = 0`.
  have hex_nz : ∃ j < d, ∃ k, c j k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hG_eq : bivTrunc c (ν + 1) d = Polynomial.X ^ d := by
      ext j k
      rw [bivTrunc_coeff_coeff, Polynomial.coeff_X_pow]
      by_cases hjeq : j = d
      · subst hjeq
        rw [ite_eq_left rfl, Polynomial.coeff_one]
        by_cases hk : k < ν + 1
        · rw [ite_eq_left ⟨le_refl _, hk⟩, hc_mon.1 k]
        · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (by omega : k ≠ 0)]
      · rw [ite_eq_right hjeq, Polynomial.coeff_zero]
        split_ifs with h
        · exact hall j (by omega) k
        · rfl
    have hΔ0 : seriesDiscCoeff c d ν = 0 := by
      unfold seriesDiscCoeff
      dsimp only
      rw [hG_eq, Polynomial.derivative_X_pow]
      have hres0 : ((Polynomial.X : Polynomial (Polynomial K)) ^ d).resultant
          (Polynomial.C (d : Polynomial K) * Polynomial.X ^ (d - 1)) d (d - 1) = 0 := by
        rw [Polynomial.resultant]
        refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j => ?_
        refine Fin.addCases (fun c₀ => ?_) (fun c₀ => ?_) j
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
          split_ifs with h
          · have hc0 : c₀.1 = 0 := by omega
            rw [hc0, Nat.sub_zero, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ d - 1), mul_zero]
          · rfl
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
          split_ifs with h
          · have hc0 : c₀.1 = 0 := by omega
            rw [hc0, Nat.sub_zero, Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ d)]
          · rfl
      rw [hres0, Polynomial.coeff_zero]
    exact hΔ_ne hΔ0
  -- Step 2: For any nonzero `x : K` with `v x < 1`, define its positive integer additive valuation
  -- `addOrd x : ℕ` so that `v x = WithZero.coe (Multiplicative.ofAdd (-(addOrd x : ℤ)))`.
  let addOrd : K → ℕ := fun x =>
    match v.valuation K x with
    | 0 => 0
    | (a : Multiplicative ℤ) => (- Multiplicative.toAdd a).toNat
  have haddOrd_spec : ∀ x : K, x ≠ 0 → v.valuation K x < 1 →
      1 ≤ addOrd x ∧
      v.valuation K x = WithZero.coe (Multiplicative.ofAdd (-(addOrd x : ℤ))) := by
    intro x hx hlt
    have hv_ne : v.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    cases hvx : v.valuation K x with
    | zero => exact False.elim (hv_ne hvx)
    | coe a =>
      have ha_neg : Multiplicative.toAdd a < 0 := by
        rw [hvx] at hlt
        exact WithZero.coe_lt_coe.mp hlt
      have hpos : 1 ≤ (- Multiplicative.toAdd a).toNat := by omega
      have heq : (-( (- Multiplicative.toAdd a).toNat : ℤ)) = Multiplicative.toAdd a := by omega
      refine ⟨by simpa [addOrd, hvx] using hpos, ?_⟩
      simp only [addOrd, hvx, heq, ofAdd_toAdd]
  -- Step 3: Minimize the scaled integer slope `s(j, k) = addOrd (c j k) * (d! / (d - j))`
  -- over all `(j, k)` with `j < d` and `c j k ≠ 0` using `Nat.find`.
  let P_slope : ℕ → Prop := fun s =>
    ∃ j < d, ∃ k, c j k ≠ 0 ∧ addOrd (c j k) * (d.factorial / (d - j)) = s
  have hP_ex : ∃ s, P_slope s := by
    obtain ⟨j, hj, k, hnz⟩ := hex_nz
    exact ⟨addOrd (c j k) * (d.factorial / (d - j)), j, hj, k, hnz, rfl⟩
  let s_min := Nat.find hP_ex
  obtain ⟨j₀, hj₀, k₀, hnz₀, hs₀⟩ := Nat.find_spec hP_ex
  have hs_min : ∀ j < d, ∀ k, c j k ≠ 0 →
      addOrd (c j₀ k₀) * (d.factorial / (d - j₀)) ≤ addOrd (c j k) * (d.factorial / (d - j)) := by
    intro j hj k hnz
    rw [hs₀]
    exact Nat.find_min' hP_ex ⟨j, hj, k, hnz, rfl⟩
  -- Step 4: Extract a `b`-th root `ϖ` of `c j₀ k₀` where `b = d - j₀ ≥ 1`.
  let b : ℕ := d - j₀
  have hb_pos : 1 ≤ b := by omega
  obtain ⟨L, hFL, hNFL, hAlg, w, ϖ, hwv, hϖ_pow⟩ :=
    exists_root_ext_of_prime_over v (c j₀ k₀) hb_pos
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    have hpow0 : ϖ ^ b = 0 := by rw [h0, zero_pow (by omega)]
    rw [hϖ_pow] at hpow0
    exact hnz₀ ((map_eq_zero (algebraMap K L)).mp hpow0)
  have hwϖ_lt : w.valuation L ϖ < 1 := by
    have hlt_pow : (w.valuation L ϖ) ^ b < 1 := by
      rw [← map_pow, hϖ_pow]
      exact (val_lt_one_iff_of_prime_over v w hwv (c j₀ k₀)).mpr (hc_lt j₀ hj₀ k₀)
    by_contra hge
    push Not at hge
    have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ (w.valuation L ϖ) ^ b := one_le_pow₀ hge
    exact not_lt_of_ge h1 hlt_pow
  -- Step 5: Base-change `c` to `L` and verify the scaling condition `w (cL j k) ≤ w ϖ ^ (d - j)`.
  have hc_val : ∀ j k, v.valuation K (c j k) ≤ 1 := by
    intro j k
    by_cases hj : j < d
    · exact le_of_lt (hc_lt j hj k)
    · by_cases hjeq : j = d
      · subst hjeq
        rw [hc_mon.1 k]
        split_ifs <;> simp
      · rw [hc_mon.2 j (by omega) k, map_zero]
        exact zero_le
  obtain ⟨hcL_mon, _, hΔL_ne, hΔL_lt, hΔL_unit, hrootL⟩ :=
    seriesMap_unitDisc_of_prime_over v w hwv hc_mon hc_val hΔ_ne hΔ_lt hΔ_unit hroot
  have hscale_cond : ∀ j < d, ∀ k,
      w.valuation L (seriesMap (algebraMap K L) c j k) ≤ (w.valuation L ϖ) ^ (d - j) := by
    intro j hj k
    by_cases hnz : c j k = 0
    · simp only [seriesMap, hnz, map_zero]; exact zero_le
    · -- Prove `(w (cL j k)) ^ b ≤ (w ϖ ^ (d - j)) ^ b = (w (cL j₀ k₀)) ^ (d - j)`.
      refine le_of_pow_le_pow hb_pos ?_
      have hrhs : ((w.valuation L ϖ) ^ (d - j)) ^ b =
          (w.valuation L (algebraMap K L (c j₀ k₀))) ^ (d - j) := by
        rw [← pow_mul, mul_comm (d - j) b, pow_mul, ← map_pow, hϖ_pow]
      dsimp only [seriesMap]
      rw [hrhs, ← map_pow, ← map_pow, ← map_pow, ← map_pow]
      refine (val_le_iff_of_prime_over v w hwv _ _).mpr ?_
      rw [map_pow, map_pow]
      obtain ⟨_, hv0⟩ := haddOrd_spec (c j₀ k₀) hnz₀ (hc_lt j₀ hj₀ k₀)
      obtain ⟨_, hv⟩ := haddOrd_spec (c j k) hnz (hc_lt j hj k)
      rw [hv0, hv]
      change WithZero.coe ((Multiplicative.ofAdd (-(addOrd (c j k) : ℤ))) ^ b) ≤
        WithZero.coe ((Multiplicative.ofAdd (-(addOrd (c j₀ k₀) : ℤ))) ^ (d - j))
      refine WithZero.coe_le_coe.mpr ?_
      show Multiplicative.toAdd ((Multiplicative.ofAdd (-(addOrd (c j k) : ℤ))) ^ b) ≤
        Multiplicative.toAdd ((Multiplicative.ofAdd (-(addOrd (c j₀ k₀) : ℤ))) ^ (d - j))
      rw [toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, nsmul_eq_mul]
      -- From `addOrd (c j₀ k₀) * (d! / b) ≤ addOrd (c j k) * (d! / (d - j))`,
      -- multiply by `b * (d - j)` and cancel `d! > 0`.
      have hmin_ineq := hs_min j hj k hnz
      have hdiv_b : b ∣ d.factorial := Nat.dvd_factorial hb_pos (by omega)
      have hdiv_dj : (d - j) ∣ d.factorial := Nat.dvd_factorial (by omega) (by omega)
      have hfac_pos : 0 < d.factorial := Nat.factorial_pos d
      have hmul_ineq : addOrd (c j₀ k₀) * (d - j) * d.factorial ≤
          addOrd (c j k) * b * d.factorial := by
        have h1 : addOrd (c j₀ k₀) * (d - j) * d.factorial =
            (addOrd (c j₀ k₀) * (d.factorial / b)) * (b * (d - j)) := by
          calc addOrd (c j₀ k₀) * (d - j) * d.factorial
              = addOrd (c j₀ k₀) * (d - j) * (d.factorial / b * b) := by
                  rw [Nat.div_mul_cancel hdiv_b]
            _ = (addOrd (c j₀ k₀) * (d.factorial / b)) * (b * (d - j)) := by ring
        have h2 : addOrd (c j k) * b * d.factorial =
            (addOrd (c j k) * (d.factorial / (d - j))) * (b * (d - j)) := by
          calc addOrd (c j k) * b * d.factorial
              = addOrd (c j k) * b * (d.factorial / (d - j) * (d - j)) := by
                  rw [Nat.div_mul_cancel hdiv_dj]
            _ = (addOrd (c j k) * (d.factorial / (d - j))) * (b * (d - j)) := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right (b * (d - j)) hmin_ineq
      have hnat : addOrd (c j₀ k₀) * (d - j) ≤ addOrd (c j k) * b :=
        Nat.le_of_mul_le_mul_right hmul_ineq hfac_pos
      have hint : (addOrd (c j₀ k₀) : ℤ) * (d - j : ℕ) ≤ (addOrd (c j k) : ℤ) * (b : ℕ) := by
        exact_mod_cast hnat
      linarith
  -- Step 6: Apply `seriesScaleY_unitDisc` and check `w (c_sc j₀ k₀) = 1`.
  obtain ⟨hcsc_mon, hcsc_val, _, hΔsc_ne, hΔsc_lt, hΔsc_unit, hroot_sc⟩ :=
    seriesScaleY_unitDisc (w.valuation L) (by omega) hϖ_ne hcL_mon hscale_cond
      hΔL_ne hΔL_lt hΔL_unit hrootL
  have hunit_ex : ∃ j < d, ∃ k, w.valuation L (seriesScaleY ϖ d (seriesMap (algebraMap K L) c) j k) = 1 := by
    refine ⟨j₀, hj₀, k₀, ?_⟩
    simp only [seriesScaleY, seriesMap, ite_eq_left (by omega : j₀ ≤ d), map_mul, map_pow, map_inv₀]
    change (w.valuation L ϖ)⁻¹ ^ b * w.valuation L (algebraMap K L (c j₀ k₀)) = 1
    rw [← hϖ_pow, map_pow, ← mul_pow, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr hϖ_ne), one_pow]
  exact ⟨L, hFL, hNFL, hAlg, w, ϖ, hwv, hϖ_ne, hwϖ_lt,
    hcsc_mon, hcsc_val, hunit_ex, hΔsc_ne, hΔsc_lt, hΔsc_unit, hroot_sc⟩

end RootExtractionAndScalingDescent

end Smale5
