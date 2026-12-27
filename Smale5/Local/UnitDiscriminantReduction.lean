import Smale5.Local.GaussValuationBound
import Smale5.Local.FormalRootFactor

/-! # Reduction to a unit discriminant

Rescale the parameter by the first nonzero coefficient of the discriminant. The
normalized discriminant then has constant coefficient one.
-/

namespace Smale5

open Polynomial IsDedekindDomain

section UnitDiscFactor

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Normalized discriminant factor `R*(T) = δ_ν⁻¹ * (Δ(T) / T^ν)` for a polynomial
`Δ ∈ K[T]` of `T`-order `ν`. -/
noncomputable def unitDiscFactor (Δ : Polynomial K) (ν : ℕ) : Polynomial K :=
  Polynomial.C (Δ.coeff ν)⁻¹ * (Δ /ₘ (Polynomial.X : Polynomial K) ^ ν)

lemma X_pow_dvd_of_coeff_lt_eq_zero {R : Type*} [CommRing R] {p : Polynomial R} {ν : ℕ}
    (h : ∀ k < ν, p.coeff k = 0) :
    (Polynomial.X : Polynomial R) ^ ν ∣ p :=
  Polynomial.X_pow_dvd_iff.mpr h

lemma divByMonic_X_pow_coeff {R : Type*} [CommRing R] {p : Polynomial R} {ν : ℕ}
    (h : ∀ k < ν, p.coeff k = 0) (k : ℕ) :
    (p /ₘ (Polynomial.X : Polynomial R) ^ ν).coeff k = p.coeff (ν + k) := by
  obtain ⟨q, hq⟩ := X_pow_dvd_of_coeff_lt_eq_zero h
  have hdiv : p /ₘ (Polynomial.X : Polynomial R) ^ ν = q := by
    rw [hq, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow ν)]
  rw [hdiv]
  have hc := congrArg (fun f : Polynomial R => f.coeff (ν + k)) hq
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right ν k),
    Nat.add_sub_cancel_left] at hc
  exact hc.symm

lemma unitDiscFactor_coeff {Δ : Polynomial K} {ν : ℕ}
    (h_lt : ∀ k < ν, Δ.coeff k = 0) (k : ℕ) :
    (unitDiscFactor Δ ν).coeff k = (Δ.coeff ν)⁻¹ * Δ.coeff (ν + k) := by
  rw [unitDiscFactor, Polynomial.coeff_C_mul, divByMonic_X_pow_coeff h_lt]

lemma unitDiscFactor_coeff_zero {Δ : Polynomial K} {ν : ℕ}
    (h_lt : ∀ k < ν, Δ.coeff k = 0) (h_ne : Δ.coeff ν ≠ 0) :
    (unitDiscFactor Δ ν).coeff 0 = 1 := by
  rw [unitDiscFactor_coeff h_lt 0, add_zero, inv_mul_cancel₀ h_ne]

lemma eq_C_mul_X_pow_mul_unitDiscFactor {Δ : Polynomial K} {ν : ℕ}
    (h_lt : ∀ k < ν, Δ.coeff k = 0) (h_ne : Δ.coeff ν ≠ 0) :
    Δ = Polynomial.C (Δ.coeff ν) * (Polynomial.X : Polynomial K) ^ ν * unitDiscFactor Δ ν := by
  obtain ⟨q, hq⟩ := X_pow_dvd_of_coeff_lt_eq_zero h_lt
  have hdiv : Δ /ₘ (Polynomial.X : Polynomial K) ^ ν = q := by
    rw [hq, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow ν)]
  rw [unitDiscFactor, hdiv]
  calc Δ = (Polynomial.X : Polynomial K) ^ ν * q := hq
    _ = Polynomial.C (Δ.coeff ν * (Δ.coeff ν)⁻¹) * ((Polynomial.X : Polynomial K) ^ ν * q) := by
          rw [mul_inv_cancel₀ h_ne, map_one, one_mul]
    _ = Polynomial.C (Δ.coeff ν) * (Polynomial.X : Polynomial K) ^ ν *
          (Polynomial.C (Δ.coeff ν)⁻¹ * q) := by
          rw [map_mul]; ring

lemma unitDiscFactor_val_le_one_iff (v : Valuation K Γ₀) {Δ : Polynomial K} {ν : ℕ}
    (h_lt : ∀ k < ν, Δ.coeff k = 0) (h_ne : Δ.coeff ν ≠ 0) :
    (∀ k, v ((unitDiscFactor Δ ν).coeff k) ≤ 1) ↔
      (∀ k, v (Δ.coeff k) ≤ v (Δ.coeff ν)) := by
  have hν_pos : v (Δ.coeff ν) ≠ 0 := (v.ne_zero_iff).mpr h_ne
  constructor
  · intro hR k
    by_cases hk : k < ν
    · rw [h_lt k hk, map_zero]; exact zero_le
    · have hk_eq : k = ν + (k - ν) := by omega
      have h1 := hR (k - ν)
      rw [unitDiscFactor_coeff h_lt, map_mul, map_inv₀] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : Γ₀) ≤ v (Δ.coeff ν))
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hν_pos, one_mul, ← hk_eq] at h2
      exact h2
  · intro hΔ k
    rw [unitDiscFactor_coeff h_lt, map_mul, map_inv₀]
    have h1 := mul_le_mul_of_nonneg_left (hΔ (ν + k)) (zero_le : (0 : Γ₀) ≤ (v (Δ.coeff ν))⁻¹)
    rw [inv_mul_cancel₀ hν_pos] at h1
    exact h1

lemma gaussVal_unitDiscFactor_eq_one (v : Valuation K Γ₀) {Δ : Polynomial K} {ν : ℕ}
    (h_lt : ∀ k < ν, Δ.coeff k = 0) (h_ne : Δ.coeff ν ≠ 0)
    (h_unit : ∀ k, v (Δ.coeff k) ≤ v (Δ.coeff ν)) :
    gaussVal v 1 (unitDiscFactor Δ ν) = 1 := by
  apply le_antisymm
  · rw [gaussVal_le_iff]
    intro k
    rw [one_pow, mul_one]
    exact (unitDiscFactor_val_le_one_iff v h_lt h_ne).mpr h_unit k
  · have h0 := le_gaussVal v 1 (unitDiscFactor Δ ν) 0
    rw [unitDiscFactor_coeff_zero h_lt h_ne, map_one, one_pow, mul_one] at h0
    exact h0

end UnitDiscFactor

/-! ### 1. Rescaling `T ↦ δ_ν * T` Yields a Unit Discriminant Factor -/

section RescaleToUnitDisc

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Rescaling to Unit Discriminant**:
For any monic `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` whose discriminant `Δ = Res_Y(G, G')`
has `T`-order `ν` and leading coefficient `δ := Δ.coeff ν ≠ 0`, the rescaled polynomial
`G₁ = rescaleT δ G` is monic, `v`-integral, of degree `d`, with:
- `Δ_{G₁}.coeff k = 0` for all `k < ν`,
- `Δ_{G₁}.coeff ν = δ ^ (ν + 1) ≠ 0`,
- `∀ k, v (Δ_{G₁}.coeff k) ≤ v (Δ_{G₁}.coeff ν)` (so `unitDiscFactor Δ_{G₁} ν ∈ 1 + T O_v[T]`). -/
theorem rescaleT_delta_unitDisc (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) :
    let δ := (G.resultant G.derivative d (d - 1)).coeff ν
    let G₁ := rescaleT δ G
    G₁.Monic ∧
    G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν = δ ^ (ν + 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 ∧
    (∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν)) := by
  intro δ G₁
  have hD_int : ∀ j k, v ((G.derivative.coeff j).coeff k) ≤ 1 := val_deriv_biv_le_one v hG
  have hΔ_int : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤ 1 :=
    val_resultant_le_one v hG hD_int
  have hδ_le : v δ ≤ 1 := hΔ_int ν
  have hG₁_mon : G₁.Monic := rescaleT_monic δ hmon
  have hG₁_deg : G₁.natDegree = d := by rw [rescaleT_natDegree δ hmon, hdeg]
  have hG₁_int : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := rescaleT_integral v hG hδ_le
  have hcoeff_ν : (G₁.resultant G₁.derivative d (d - 1)).coeff ν = δ ^ (ν + 1) := by
    rw [rescaleT_resultant_coeff, pow_succ]
  have hcoeff_ν_ne : (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 := by
    rw [hcoeff_ν]
    exact pow_ne_zero (ν + 1) hδ_ne
  have hcoeff_lt : ∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    rw [rescaleT_resultant_coeff, hδ_lt k hk, mul_zero]
  have hunit : ∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
      v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν) := by
    intro k
    rw [hcoeff_ν, rescaleT_resultant_coeff]
    by_cases hk : k < ν
    · rw [hδ_lt k hk, mul_zero, map_zero]; exact zero_le
    · by_cases hkeq : k = ν
      · subst hkeq
        rw [← pow_succ]
      · have hk_ge : ν + 1 ≤ k := by omega
        have hsplit : δ ^ k = δ ^ (ν + 1) * δ ^ (k - (ν + 1)) := by
          rw [← pow_add, Nat.add_sub_of_le hk_ge]
        rw [hsplit, mul_assoc, map_mul, map_mul, map_pow, map_pow]
        calc v δ ^ (ν + 1) * (v δ ^ (k - (ν + 1)) * v ((G.resultant G.derivative d (d - 1)).coeff k))
            ≤ v δ ^ (ν + 1) * (1 ^ (k - (ν + 1)) * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              exact mul_le_mul' (pow_le_pow_left' hδ_le _) (hΔ_int k)
          _ = v δ ^ (ν + 1) := by simp
  exact ⟨hG₁_mon, hG₁_deg, hG₁_int, hcoeff_ν, hcoeff_ν_ne, hcoeff_lt, hunit⟩

end RescaleToUnitDisc

/-! ### 2. Reduction of the local radius bound -/

section Theorem2Reduction

/-- **Unit-Discriminant Local Radius Hypothesis**:
The strengthened-hypothesis version of `LocalRadiusBoundHyp` where the discriminant
already satisfies the unit-discriminant condition `∀ k, v(Δ.coeff k) ≤ v(Δ.coeff ν)`
and the radius depends **only** on `d!` (independent of `δ_ν`). -/
def UnitDiscriminantRadiusHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
      (d ν : ℕ) (G : Polynomial (Polynomial K)) (y : ℕ → K),
      1 ≤ d →
      G.Monic → G.natDegree = d →
      (∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1) →
      (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) →
      (∀ k, v.valuation K ((G.resultant G.derivative d (d - 1)).coeff k) ≤
            v.valuation K ((G.resultant G.derivative d (d - 1)).coeff ν)) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) →
      ∃ B : WithZero (Multiplicative ℤ),
        ∀ n : ℕ,
          v.valuation K (y n) *
            (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B

/-- **Elimination of `δ_ν` from `LocalRadiusBoundHyp`**:
`UnitDiscriminantRadiusHyp` implies `LocalRadiusBoundHyp` with `C' = max C 1` and the
same exponent `e`. -/
private lemma pow_le_pow_of_le_one_aux {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a : Γ₀} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc a ^ m * a ^ k ≤ a ^ m * 1 := mul_le_mul_of_nonneg_left (pow_le_one' ha k) zero_le
    _ = a ^ m := mul_one _

theorem localRadiusBoundHyp_of_unit_discriminant (h : UnitDiscriminantRadiusHyp) :
    LocalRadiusBoundHyp := by
  obtain ⟨C, e, hunit_rad⟩ := h
  refine ⟨max C 1, e, ?_⟩
  intro K _ _ v d ν G y hd hmon hdeg hG hδ_ne hδ_lt hroot
  set δ := (G.resultant G.derivative d (d - 1)).coeff ν
  set G₁ := rescaleT δ G
  set y₁ : ℕ → K := fun n => δ ^ n * y n
  obtain ⟨hG₁_mon, hG₁_deg, hG₁_int, _, hG₁_ne, hG₁_lt, hG₁_unit⟩ :=
    rescaleT_delta_unitDisc (v.valuation K) hmon hdeg hG hδ_ne hδ_lt
  have hG₁_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) :=
    rescaleT_formal_root δ hroot
  obtain ⟨B, hB⟩ := hunit_rad K v d ν G₁ y₁ hd hG₁_mon hG₁_deg hG₁_int hG₁_ne hG₁_lt hG₁_unit hG₁_root
  refine ⟨B, fun n => ?_⟩
  have hδ_le : v.valuation K δ ≤ 1 :=
    val_resultant_le_one (v.valuation K) hG (val_deriv_biv_le_one (v.valuation K) hG) ν
  have hfac_le : v.valuation K (d.factorial : K) ≤ 1 :=
    val_natCast_le_one (v.valuation K) d.factorial
  have hE_ge_one : 1 ≤ max C 1 * (d + ν + 1) ^ e := by
    have h1 : 1 ≤ max C 1 := le_max_right C 1
    have h2 : 1 ≤ (d + ν + 1) ^ e := Nat.one_le_pow e (d + ν + 1) (by omega)
    exact Nat.mul_le_mul h1 h2
  have hE_ge_C : C * (d + ν + 1) ^ e ≤ max C 1 * (d + ν + 1) ^ e :=
    Nat.mul_le_mul_right _ (le_max_left C 1)
  have hrad_le :
      v.valuation K ((δ * (d.factorial : K)) ^ (max C 1 * (d + ν + 1) ^ e)) ≤
        v.valuation K δ * v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e)) := by
    rw [map_pow, map_mul, mul_pow, map_pow]
    refine mul_le_mul' ?_ ?_
    · calc (v.valuation K δ) ^ (max C 1 * (d + ν + 1) ^ e)
          ≤ (v.valuation K δ) ^ 1 := pow_le_pow_of_le_one_aux hδ_le hE_ge_one
        _ = v.valuation K δ := pow_one _
    · exact pow_le_pow_of_le_one_aux hfac_le hE_ge_C
  have hBn := hB n
  change v.valuation K (δ ^ n * y n) *
    (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n ≤ B at hBn
  rw [map_mul, map_pow] at hBn
  calc v.valuation K (y n) *
        (v.valuation K ((δ * (d.factorial : K)) ^ (max C 1 * (d + ν + 1) ^ e))) ^ n
      ≤ v.valuation K (y n) *
        (v.valuation K δ * v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hrad_le n) zero_le
    _ = (v.valuation K δ) ^ n * v.valuation K (y n) *
        (v.valuation K ((d.factorial : K) ^ (C * (d + ν + 1) ^ e))) ^ n := by
        rw [mul_pow, ← mul_assoc, mul_comm (v.valuation K (y n))]
    _ ≤ B := hBn

end Theorem2Reduction

/-! ### 3. Gauss's Lemma Unit-Factor Stability and Transformation Invariance -/

section UnitFactorStability

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Unit-Factor Stability (Gauss's Lemma at `ρ = 1`)**:
If `P * Q = R` in `K[T]` with `P(0) = Q(0) = 1` and `R ∈ O_v[T]`, then both `P` and `Q`
have Gauss norm `1` and lie in `O_v[T]`. -/
theorem unit_poly_factor_of_mul (v : Valuation K Γ₀) {P Q R : Polynomial K}
    (hmul : P * Q = R)
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hR : ∀ k, v (R.coeff k) ≤ 1) :
    gaussVal v 1 P = 1 ∧ gaussVal v 1 Q = 1 ∧
      (∀ k, v (P.coeff k) ≤ 1) ∧ (∀ k, v (Q.coeff k) ≤ 1) := by
  have hP_ge : 1 ≤ gaussVal v 1 P := by
    have h0 := le_gaussVal v 1 P 0
    rwa [hP0, map_one, one_pow, mul_one] at h0
  have hQ_ge : 1 ≤ gaussVal v 1 Q := by
    have h0 := le_gaussVal v 1 Q 0
    rwa [hQ0, map_one, one_pow, mul_one] at h0
  have hR_le : gaussVal v 1 R ≤ 1 := by
    rw [gaussVal_le_iff]
    intro k
    rw [one_pow, mul_one]
    exact hR k
  have hprod : gaussVal v 1 P * gaussVal v 1 Q ≤ 1 := by
    rw [← gaussVal_mul v one_ne_zero P Q, hmul]
    exact hR_le
  have hP_le : gaussVal v 1 P ≤ 1 := by
    calc gaussVal v 1 P = gaussVal v 1 P * 1 := (mul_one _).symm
      _ ≤ gaussVal v 1 P * gaussVal v 1 Q := mul_le_mul_of_nonneg_left hQ_ge zero_le
      _ ≤ 1 := hprod
  have hQ_le : gaussVal v 1 Q ≤ 1 := by
    calc gaussVal v 1 Q = 1 * gaussVal v 1 Q := (one_mul _).symm
      _ ≤ gaussVal v 1 P * gaussVal v 1 Q := mul_le_mul_of_nonneg_right hP_ge zero_le
      _ ≤ 1 := hprod
  have hP_eq : gaussVal v 1 P = 1 := le_antisymm hP_le hP_ge
  have hQ_eq : gaussVal v 1 Q = 1 := le_antisymm hQ_le hQ_ge
  refine ⟨hP_eq, hQ_eq, ?_, ?_⟩
  · intro k
    have hk := le_gaussVal v 1 P k
    rw [one_pow, mul_one, hP_eq] at hk
    exact hk
  · intro k
    have hk := le_gaussVal v 1 Q k
    rw [one_pow, mul_one, hQ_eq] at hk
    exact hk

/-- **Invariance of Unit Discriminant under Integral `Y`-Shift**:
Shifting `Y ↦ Y + c` (`v c ≤ 1`) leaves the discriminant `Δ_G` and hence the
unit-discriminant condition completely unchanged. -/
theorem unitDisc_preserved_by_y_shift (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K} {c : K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) (hc : v c ≤ 1)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C c))
    let y₁ : ℕ → K := fun n => if n = 0 then y 0 - c else y n
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν ≠ 0 ∧
    (∀ k < ν, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) := by
  intro G₁ y₁
  obtain ⟨h1, h2, h3, hres, h5⟩ := local_y_shift_invariance v hmon hdeg hG hc hroot
  refine ⟨h1, h2, h3, ?_, ?_, ?_, h5⟩
  · rw [hres]; exact hδ_ne
  · intro k hk; rw [hres]; exact hδ_lt k hk
  · intro k; rw [hres]; exact hunit k

/-- **Preservation of Unit Discriminant under Monic `T`-Blowup (`Y = T Z`)**:
When `X^(d - j) ∣ G.coeff j` for all `j < d`, passing to `G₁(T, Z) = T^(-d) G(T, T Z)`
preserves the unit-discriminant condition and strictly drops the discriminant order
from `ν` to `ν - d * (d - 1)` (with the exact same leading coefficient `δ_ν` and
normalized factor `R*`). -/
theorem unitDisc_preserved_by_t_blowup (v : Valuation K Γ₀)
    {d ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hdiv : ∀ j < d, (Polynomial.X : Polynomial K) ^ (d - j) ∣ G.coeff j)
    (hδ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative d (d - 1)).coeff k) ≤
                  v ((G.resultant G.derivative d (d - 1)).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    let G₁ : Polynomial (Polynomial K) :=
      Polynomial.X ^ d + ∑ j ∈ Finset.range d,
        Polynomial.monomial j ((G.coeff j) /ₘ (Polynomial.X : Polynomial K) ^ (d - j))
    let y₁ : ℕ → K := fun n => y (n + 1)
    let ν₁ : ℕ := ν - d * (d - 1)
    d * (d - 1) ≤ ν ∧
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, v ((G₁.coeff j).coeff k) ≤ 1) ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν₁ =
      (G.resultant G.derivative d (d - 1)).coeff ν ∧
    (G₁.resultant G₁.derivative d (d - 1)).coeff ν₁ ≠ 0 ∧
    (∀ k < ν₁, (G₁.resultant G₁.derivative d (d - 1)).coeff k = 0) ∧
    (∀ k, v ((G₁.resultant G₁.derivative d (d - 1)).coeff k) ≤
          v ((G₁.resultant G₁.derivative d (d - 1)).coeff ν₁)) ∧
    (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M)) := by
  intro G₁ y₁ ν₁
  obtain ⟨h1, h2, h3, hres, h5⟩ := local_t_shift_descent v hmon hdeg hG hdiv hroot
  have hshift_coeff : ∀ k, (G.resultant G.derivative d (d - 1)).coeff (d * (d - 1) + k) =
      (G₁.resultant G₁.derivative d (d - 1)).coeff k := by
    intro k
    have hc := congrArg (fun p : Polynomial K => p.coeff (d * (d - 1) + k)) hres
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at hc
    exact hc
  have hdd_le : d * (d - 1) ≤ ν := by
    by_contra hlt
    push Not at hlt
    have hc := congrArg (fun p : Polynomial K => p.coeff ν) hres
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ d * (d - 1) ≤ ν)] at hc
    exact hδ_ne hc
  have hν_eq : d * (d - 1) + ν₁ = ν := Nat.add_sub_of_le hdd_le
  have hlead : (G₁.resultant G₁.derivative d (d - 1)).coeff ν₁ =
      (G.resultant G.derivative d (d - 1)).coeff ν := by
    rw [← hshift_coeff ν₁, hν_eq]
  refine ⟨hdd_le, h1, h2, h3, hlead, ?_, ?_, ?_, h5⟩
  · rw [hlead]; exact hδ_ne
  · intro k hk
    rw [← hshift_coeff k]
    exact hδ_lt (d * (d - 1) + k) (by omega)
  · intro k
    rw [← hshift_coeff k, hlead]
    exact hunit (d * (d - 1) + k)

end UnitFactorStability

end Smale5
