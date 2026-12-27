/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Smale5.Series.DiscriminantTail
import Smale5.Series.HenselAndIntegrality
import Smale5.Series.PowerSeriesValuation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable

namespace Smale5

local instance {L : Type*} [Field L] (V : ValuationSubring L) :
    IsLocalRing V.toSubring := V.isLocalRing

/-! ### 1. A zero resultant gives a nonconstant common divisor -/

/-- If a polynomial and its derivative have zero resultant over a field, then
their Euclidean gcd is a nonconstant common divisor.

This is the algebraic form of the repeated-residue obstruction: the reduction is
not squarefree over the relevant fraction field. -/
theorem exists_nonconstant_common_divisor_of_resultant_eq_zero
    {F : Type*} [Field F] (P : Polynomial F)
    (hP : P ≠ 0)
    (hres : P.resultant P.derivative = 0) :
    ∃ D : Polynomial F,
      D ∣ P ∧ D ∣ P.derivative ∧ 0 < D.natDegree := by
  classical
  have hnot_cop : ¬ IsCoprime P P.derivative :=
    ((Polynomial.resultant_eq_zero_iff).mp hres).2
  let D : Polynomial F := EuclideanDomain.gcd P P.derivative
  have hD_P : D ∣ P := EuclideanDomain.gcd_dvd_left P P.derivative
  have hD_P' : D ∣ P.derivative := EuclideanDomain.gcd_dvd_right P P.derivative
  have hD_ne : D ≠ 0 := by
    intro h0
    exact hP (zero_dvd_iff.mp (h0 ▸ hD_P))
  have hD_not_unit : ¬ IsUnit D :=
    fun h => hnot_cop (EuclideanDomain.gcd_isUnit_iff.mp h)
  have hD_pos : 0 < D.natDegree := by
    by_contra h0
    have hD_deg0 : D.natDegree = 0 := by omega
    have hD_unit : IsUnit D :=
      Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hD_ne, hD_deg0]
        rfl)
    exact hD_not_unit hD_unit
  exact ⟨D, hD_P, hD_P', hD_pos⟩

/-- If the derivative has degree `d - 1` and `d ≥ 2`, the common divisor obtained
from a zero resultant is a proper positive-degree divisor of `P`. -/
theorem exists_proper_common_divisor_of_resultant_eq_zero
    {F : Type*} [Field F] {P : Polynomial F} {d : ℕ}
    (hd : 2 ≤ d)
    (hP : P ≠ 0)
    (hderiv_deg : P.derivative.natDegree = d - 1)
    (hres : P.resultant P.derivative = 0) :
    ∃ D : Polynomial F,
      D ∣ P ∧ D ∣ P.derivative ∧
      0 < D.natDegree ∧ D.natDegree < d := by
  obtain ⟨D, hDP, hDP', hD_pos⟩ :=
    exists_nonconstant_common_divisor_of_resultant_eq_zero P hP hres
  have hderiv_ne : P.derivative ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hderiv_deg
    omega
  have hD_le : D.natDegree ≤ P.derivative.natDegree :=
    Polynomial.natDegree_le_of_dvd hDP' hderiv_ne
  refine ⟨D, hDP, hDP', hD_pos, ?_⟩
  rw [hderiv_deg] at hD_le
  omega


/-- If `P` is monic of degree `d` and the residue characteristic does not divide
`d`, then the derivative has exact degree `d - 1`. -/
theorem natDegree_derivative_eq_pred_of_monic_of_natCast_ne_zero
    {F : Type*} [Field F] {P : Polynomial F} {d : ℕ}
    (hd : 1 ≤ d) (hmon : P.Monic) (hdeg : P.natDegree = d)
    (hd_ne : (d : F) ≠ 0) :
    P.derivative.natDegree = d - 1 := by
  have htop : P.coeff d = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  have hcoeff : P.derivative.coeff (d - 1) = (d : F) := by
    rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega, htop, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hd]
  have hcoeff_ne : P.derivative.coeff (d - 1) ≠ 0 := by
    rw [hcoeff]
    exact hd_ne
  have hle : P.derivative.natDegree ≤ d - 1 := by
    simpa [hdeg] using (Polynomial.natDegree_derivative_le P)
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff_ne

/-! ### 2. Factorial-unit places have residue characteristic greater than the degree -/

/-- If `v(d!) = 1`, then every integer `n` with `1 ≤ n ≤ d` has nonzero image
in the residue field of the valuation subring.

Consequently the residue characteristic is either zero or strictly greater than `d`.
This is the exact residue-characteristic input needed to ensure that the derivative
of a monic degree-`d` polynomial has degree `d - 1`. -/
theorem residue_natCast_ne_zero_of_factorial_unit
    {K : Type*} [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {d n : ℕ}
    (hn : 1 ≤ n) (hnd : n ≤ d)
    (hfac : v (d.factorial : K) = 1) :
    ∃ x : v.valuationSubring,
      (x : K) = (n : K) ∧
      IsLocalRing.residue (v.valuationSubring) x ≠ 0 := by
  have hndvd : n ∣ d.factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hnval : v (n : K) = 1 :=
    val_natCast_eq_one_of_dvd v hndvd hfac
  let x : v.valuationSubring :=
    ⟨(n : K),
      (Valuation.mem_valuationSubring_iff v (n : K)).2 (le_of_eq hnval)⟩
  refine ⟨x, rfl, ?_⟩
  intro hxzero
  have hxmem : x ∈ IsLocalRing.maximalIdeal (v.valuationSubring) :=
    (IsLocalRing.residue_eq_zero_iff x).1 hxzero
  have hxlt : v (x : K) < 1 :=
    (Valuation.mem_maximalIdeal_iff _ v).1 hxmem
  have hxlt' : v (n : K) < 1 := by
    simpa [x] using hxlt
  rw [hnval] at hxlt'
  exact (lt_irrefl 1) hxlt'



/-!
## Descend the repeated residue factor

The first lemma below is the precise Gauss-lemma interface needed by the repeated-residue
branch.  A monic factor over the fraction field is first normalized by integral closure;
its divisibility of the derivative is then descended by the primitive-polynomial lemma.
-/

section FractionFieldDescent

variable {R K : Type*}
variable [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGCDMonoid R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- A monic common divisor over the fraction field of an integrally closed GCD domain
descends to a monic common divisor over the original ring. -/
theorem exists_monic_common_divisor_descends
    {P : Polynomial R} {D : Polynomial K}
    (hPmon : P.Monic) (hDmon : D.Monic)
    (hDP : D ∣ P.map (algebraMap R K))
    (hDP' : D ∣ (P.derivative).map (algebraMap R K)) :
    ∃ D₀ : Polynomial R,
      D₀.Monic ∧ D₀ ∣ P ∧ D₀ ∣ P.derivative ∧
        D₀.map (algebraMap R K) = D := by
  obtain ⟨D₀, hD₀map_mul⟩ :=
    IsIntegrallyClosed.eq_map_mul_C_of_dvd K hPmon hDP
  have hD₀map : D₀.map (algebraMap R K) = D := by
    rw [hDmon.leadingCoeff, Polynomial.C_1, mul_one] at hD₀map_mul
    exact hD₀map_mul
  have hD₀mon : D₀.Monic := by
    apply (IsFractionRing.injective R K).monic_map_iff.mpr
    rw [hD₀map]
    exact hDmon
  have hD₀P : D₀ ∣ P :=
    hPmon.dvd_of_fraction_map_dvd_fraction_map (K := K) hD₀mon (by
      simpa [hD₀map] using hDP)
  have hD₀P' : D₀ ∣ P.derivative :=
    hD₀mon.isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := K) (by
      simpa [hD₀map] using hDP')
  exact ⟨D₀, hD₀mon, hD₀P, hD₀P', hD₀map⟩

end FractionFieldDescent

section ResidueFieldResultant

variable {κ : Type*} [Field κ]

/-- Over a field, a vanishing resultant gives a monic irreducible common factor of
positive degree strictly below the degree of the original monic polynomial. -/
theorem exists_monic_proper_common_divisor_of_resultant_eq_zero
    {P : Polynomial κ} {d : ℕ}
    (hd : 2 ≤ d) (hPmon : P.Monic) (hPdeg : P.natDegree = d)
    (hd_ne : (d : κ) ≠ 0)
    (hres : P.resultant P.derivative d (d - 1) = 0) :
    ∃ D : Polynomial κ,
      D.Monic ∧ D ∣ P ∧ D ∣ P.derivative ∧
        0 < D.natDegree ∧ D.natDegree < d := by
  have hPne : P ≠ 0 := hPmon.ne_zero
  have hderivdeg : P.derivative.natDegree = d - 1 :=
    natDegree_derivative_eq_pred_of_monic_of_natCast_ne_zero
      (by omega) hPmon hPdeg hd_ne
  have hres_default : P.resultant P.derivative = 0 := by
    simpa [hPdeg, hderivdeg] using hres
  obtain ⟨g, hgP, hgP', hgpos, hglt⟩ :=
    exists_proper_common_divisor_of_resultant_eq_zero hd hPne hderivdeg hres_default
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_ne_zero hPne hgP
  have hg_not_unit : ¬ IsUnit g := by
    intro hu
    have hdeg0 : g.natDegree = 0 := by
      have hdegree : g.degree = 0 :=
        Polynomial.isUnit_iff_degree_eq_zero.mp hu
      simpa [Polynomial.degree_eq_natDegree hg_ne] using hdegree
    omega
  obtain ⟨D, hDmon, hDirr, hDg⟩ :=
    Polynomial.exists_monic_irreducible_factor g hg_not_unit
  have hDne : D ≠ 0 := hDirr.ne_zero
  have hDnotunit : ¬ IsUnit D := hDirr.not_isUnit
  have hDpos : 0 < D.natDegree := by
    by_contra h
    have hdeg0 : D.natDegree = 0 := by omega
    have hunit : IsUnit D := by
      apply Polynomial.isUnit_iff_degree_eq_zero.mpr
      rw [Polynomial.degree_eq_natDegree hDne, hdeg0]
      rfl
    exact hDnotunit hunit
  have hDP : D ∣ P := hDg.trans hgP
  have hDP' : D ∣ P.derivative := hDg.trans hgP'
  have hDle : D.natDegree ≤ P.derivative.natDegree :=
    hDmon.natDegree_le_of_dvd (by
      intro hzero
      rw [hzero] at hderivdeg
      simp at hderivdeg
      omega) hDP'
  refine ⟨D, hDmon, hDP, hDP', hDpos, ?_⟩
  rw [hderivdeg] at hDle
  omega

/-- A proper monic factorization over `κ[T]` always has a lower-degree factor whose
constant specialization has the prescribed root. -/
theorem exists_lowerDegree_factor_with_specialization_root
    {P D : Polynomial (Polynomial κ)} {d : ℕ} {α : κ}
    (hPmon : P.Monic) (hPdeg : P.natDegree = d)
    (hDmon : D.Monic) (hDP : D ∣ P)
    (hDpos : 0 < D.natDegree) (hDlt : D.natDegree < d)
    (hroot : (P.map (Polynomial.evalRingHom (0 : κ))).eval α = 0) :
    ∃ H : Polynomial (Polynomial κ),
      H.Monic ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
        (H.map (Polynomial.evalRingHom (0 : κ))).eval α = 0 := by
  classical
  obtain ⟨Q, hfac⟩ := hDP
  have hQmon : Q.Monic := by
    apply Polynomial.Monic.of_mul_monic_left hDmon
    simpa [hfac] using hPmon
  have hsum : d = D.natDegree + Q.natDegree := by
    rw [← hPdeg, hfac, hDmon.natDegree_mul hQmon]
  have hQpos : 0 < Q.natDegree := by omega
  have hQlt : Q.natDegree < d := by omega
  let ψ := Polynomial.evalRingHom (0 : κ)
  let D₀ : Polynomial κ := D.map ψ
  let Q₀ : Polynomial κ := Q.map ψ
  have hfac₀ : P.map ψ = D₀ * Q₀ := by
    dsimp [D₀, Q₀, ψ]
    rw [hfac, Polynomial.map_mul]
  have hrootprod : (D₀ * Q₀).eval α = 0 := by
    rw [← hfac₀]
    exact hroot
  have hroot₀ : D₀.eval α * Q₀.eval α = 0 := by
    simpa [Polynomial.eval_mul] using hrootprod
  rcases mul_eq_zero.mp hroot₀ with hDroot | hQroot
  · exact ⟨D, hDmon, hDpos, hDlt, by simpa [D₀, ψ] using hDroot⟩
  · exact ⟨Q, hQmon, hQpos, hQlt, by simpa [Q₀, ψ] using hQroot⟩

end ResidueFieldResultant



section CornerModelRootBridge

variable {K : Type*} [Field K]

/-- The constant coefficient of a formal root is a root of the constant specialization
of the truncated bivariate polynomial. This is the exact `M = 1` consequence of
`hroot`; no higher coefficient of the root is assumed integral. -/
theorem formalRoot_constant_eval_zero
    {c : ℕ → ℕ → K} {d : ℕ} {y : ℕ → K}
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc c M d).eval (seqTrunc y M)) :
    ((bivTrunc c 1 d).map (Polynomial.evalRingHom 0)).eval (y 0) = 0 := by
  have hcoeff0 :
      ((bivTrunc c 1 d).eval (seqTrunc y 1)).coeff 0 = 0 :=
    (Polynomial.X_pow_dvd_iff.mp (hroot 1)) 0 (by omega)
  have hseq : seqTrunc y 1 = Polynomial.C (y 0) := by
    ext k
    rw [seqTrunc_coeff, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst k
      simp
    · simp [hk, show ¬ k < 1 by omega]
  rw [hseq, Polynomial.coeff_zero_eq_eval_zero] at hcoeff0
  change (Polynomial.evalRingHom 0)
    (Polynomial.eval₂ (RingHom.id _) (Polynomial.C (y 0)) (bivTrunc c 1 d)) = 0
    at hcoeff0
  rw [Polynomial.hom_eval₂] at hcoeff0
  simpa [Polynomial.eval_map] using hcoeff0

end CornerModelRootBridge

/-- The residue of the constant coefficient of the corner-model formal root.
Only the constant coefficient is used here; its integrality follows from monicity. -/
noncomputable def cornerRootResidue {d : ℕ}
    (M : StrictUnitLeadingCornerModel d) :
    IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring :=
  IsLocalRing.residue (M.w.valuation M.L).valuationSubring
    ⟨M.y₁ 0,
      (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.y₁ 0)).2
        (val_series_root_const_le_one (M.w.valuation M.L)
          (M.hb.trans M.hbd) M.hc₁_mon M.hc₁_val M.hroot₁)⟩

/--
The stabilized residue polynomial associated with a strict unit-leading corner model has a
proper monic common factor with its derivative whenever the strict-leading discriminant
coefficient is a nonunit.  The coefficient and discriminant identities are explicit inputs;
this helper can therefore be shared by the constant-root and extension-residue-root bridges.
-/
theorem cornerModel_residue_polynomial_has_proper_common_factor
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (hd : 2 ≤ d)
    (hlead_lt : M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1)
    (Gbar : Polynomial (Polynomial
      (IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring)))
    (hGcoeff : ∀ j k, (Gbar.coeff j).coeff k =
      if j ≤ d ∧ k < d * M.a + 1 then
        IsLocalRing.residue (M.w.valuation M.L).valuationSubring
          (⟨M.c₁ j k,
            (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.c₁ j k)).2
              (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring)
      else 0)
    (hΔcoeff : ∀ k, IsLocalRing.residue (M.w.valuation M.L).valuationSubring
      (⟨seriesDiscCoeff M.c₁ d k,
        (Valuation.mem_valuationSubring_iff (M.w.valuation M.L)
          (seriesDiscCoeff M.c₁ d k)).2
          (val_seriesDiscCoeff_le_one (M.w.valuation M.L) M.hc₁_val d k)⟩ :
          (M.w.valuation M.L).valuationSubring) =
        (Gbar.resultant Gbar.derivative d (d - 1)).coeff k) :
    Gbar.Monic ∧ Gbar.natDegree = d ∧
      ∃ D : Polynomial (Polynomial
        (IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring)),
        D.Monic ∧ D ∣ Gbar ∧ D ∣ Gbar.derivative ∧
          0 < D.natDegree ∧ D.natDegree < d := by
  classical
  let v := M.w.valuation M.L
  let A := v.valuationSubring
  let κ := IsLocalRing.ResidueField A
  let q : A →+* κ := IsLocalRing.residue A
  have hΔval : ∀ k, v (seriesDiscCoeff M.c₁ d k) ≤ 1 :=
    fun k => val_seriesDiscCoeff_le_one v M.hc₁_val d k
  have hΔlt : ∀ k, v (seriesDiscCoeff M.c₁ d k) < 1 := by
    intro k
    rcases lt_trichotomy k M.ν with hlt | heq | hgt
    · rw [M.hΔ₁_str.2.1 k hlt]
      simp
    · simpa [heq] using hlead_lt
    · exact lt_trans (M.hΔ₁_str.2.2 k hgt) hlead_lt
  have hRzero : Gbar.resultant Gbar.derivative d (d - 1) = 0 := by
    ext k
    have hkmem :
        (⟨seriesDiscCoeff M.c₁ d k,
          (Valuation.mem_valuationSubring_iff v _).2 (hΔval k)⟩ : A) ∈
            IsLocalRing.maximalIdeal A :=
      (Valuation.mem_maximalIdeal_iff _ v).2 (hΔlt k)
    have hkres :
        q (⟨seriesDiscCoeff M.c₁ d k,
          (Valuation.mem_valuationSubring_iff v _).2 (hΔval k)⟩ : A) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hkmem
    have hkcoeff :
        (Gbar.resultant Gbar.derivative d (d - 1)).coeff k = 0 := by
      rw [← hΔcoeff k, hkres]
    exact hkcoeff
  have hGtop : Gbar.coeff d = 1 := by
    ext k
    rw [hGcoeff d k]
    by_cases hk0 : k = 0
    · subst k
      simp [M.hc₁_mon.1]
      exact map_one q
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      by_cases hkN : k < d * M.a + 1
      · simp [hkN, M.hc₁_mon.1 k, hk0, Polynomial.coeff_one]
        exact not_isUnit_zero
      · simp [hkN, hk0, Polynomial.coeff_one]
  have hGdeg_le : Gbar.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext k
    rw [hGcoeff j k]
    simp [Nat.not_le_of_gt hj]
  have hGdeg : Gbar.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hGdeg_le (by
      rw [hGtop]
      simp)
  have hGmon : Gbar.Monic := by
    change Gbar.leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hGdeg, hGtop]
  let R := Polynomial κ
  let F := FractionRing R
  let φ : R →+* F := algebraMap R F
  let PF : Polynomial F := Gbar.map φ
  have hPFmon : PF.Monic := by
    change (Gbar.map φ).Monic
    exact hGmon.map φ
  have hPFdeg : PF.natDegree = d := by
    change (Gbar.map φ).natDegree = d
    rw [Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective R F) Gbar, hGdeg]
  have hdκ : (d : κ) ≠ 0 := by
    obtain ⟨x, hx, hxres⟩ :=
      residue_natCast_ne_zero_of_factorial_unit v (n := d) (by omega) le_rfl M.hwfac
    have hx' : x = (d : A) := by
      apply Subtype.ext
      simpa using hx
    rw [hx'] at hxres
    simpa using hxres
  have hdF : (d : F) ≠ 0 :=
    by simpa using (map_ne_zero (algebraMap κ F)).mpr hdκ
  have hderivMap : (Gbar.map φ).derivative = Gbar.derivative.map φ := by
    rw [Polynomial.derivative_map]
  have hmapRes :
      (Gbar.map φ).resultant (Gbar.derivative.map φ) d (d - 1) =
        φ (Gbar.resultant Gbar.derivative d (d - 1)) := by
    exact Polynomial.resultant_map_map (φ := φ)
      (f := Gbar) (g := Gbar.derivative) (m := d) (n := d - 1)
  have hresF : PF.resultant PF.derivative d (d - 1) = 0 := by
    change (Gbar.map φ).resultant (Gbar.map φ).derivative d (d - 1) = 0
    rw [hderivMap, hmapRes, hRzero, map_zero]
  obtain ⟨D_F, hDFmon, hDFP, hDFP', hDFpos, hDFlt⟩ :=
    exists_monic_proper_common_divisor_of_resultant_eq_zero
      hd hPFmon hPFdeg hdF hresF
  letI : IsIntegrallyClosed R := inferInstance
  letI : IsGCDMonoid R := inferInstance
  have hDFP'R : D_F ∣ Gbar.derivative.map φ := by
    rw [← hderivMap]
    exact hDFP'
  obtain ⟨D, hDmon, hDP, hDP', hDmap⟩ :=
    exists_monic_common_divisor_descends hGmon hDFmon hDFP hDFP'R
  have hDdeg : D.natDegree = D_F.natDegree := by
    have hmapdeg : (D.map φ).natDegree = D.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F) D
    rw [hDmap] at hmapdeg
    exact hmapdeg.symm
  have hDpos : 0 < D.natDegree := by rw [hDdeg]; exact hDFpos
  have hDlt : D.natDegree < d := by rw [hDdeg]; exact hDFlt
  exact ⟨hGmon, hGdeg, D, hDmon, hDP, hDP', hDpos, hDlt⟩

/-! ## A lower-degree factor in the residue field

A nonunit leading discriminant coefficient forces the stabilized resultant
to vanish. Gauss's lemma descends the common divisor to the polynomial ring.
The residue of the constant coefficient of the given root selects the factor
after specialization.
-/
theorem cornerModel_repeatedResidue_factor_with_root
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (hd : 2 ≤ d)
    (hlead_lt : M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1) :
    ∃ Gbar D H : Polynomial (Polynomial (IsLocalRing.ResidueField
        (M.w.valuation M.L).valuationSubring)),
      Gbar.Monic ∧ Gbar.natDegree = d ∧
      D.Monic ∧ D ∣ Gbar ∧ D ∣ Gbar.derivative ∧
        0 < D.natDegree ∧ D.natDegree < d ∧
      H.Monic ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
        (H.map (Polynomial.evalRingHom (0 : IsLocalRing.ResidueField
            (M.w.valuation M.L).valuationSubring))).eval (cornerRootResidue M) = 0 := by
  classical
  let v := M.w.valuation M.L
  let A := v.valuationSubring
  let κ := IsLocalRing.ResidueField A
  let q : A →+* κ := IsLocalRing.residue A
  let N : ℕ := d * M.a
  obtain ⟨Gbar, hGcoeff, hΔcoeff⟩ :=
    exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail (d := d)
      v N M.hc₁_val (cornerModel_all_coeffs_eventuallyValLt_one_explicit M)
  obtain ⟨hGmon, hGdeg, D, hDmon, hDP, hDP', hDpos, hDlt⟩ :=
    cornerModel_residue_polynomial_has_proper_common_factor
      M hd hlead_lt Gbar hGcoeff hΔcoeff
  let cA : ℕ → ℕ → A := fun j k =>
    ⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff v _).2 (M.hc₁_val j k)⟩
  let P0A : Polynomial A :=
    (bivTrunc cA 1 d).map (Polynomial.evalRingHom (0 : A))
  let y0A : A :=
    ⟨M.y₁ 0,
      (Valuation.mem_valuationSubring_iff v (M.y₁ 0)).2
        (val_series_root_const_le_one v (M.hb.trans M.hbd) M.hc₁_mon M.hc₁_val M.hroot₁)⟩
  have hroot0L :
      ((bivTrunc M.c₁ 1 d).map (Polynomial.evalRingHom (0 : M.L))).eval
        (M.y₁ 0) = 0 :=
    formalRoot_constant_eval_zero M.hroot₁
  have hP0map :
      P0A.map A.subtype =
        (bivTrunc M.c₁ 1 d).map (Polynomial.evalRingHom (0 : M.L)) := by
    ext j
    unfold P0A
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    change A.subtype (((bivTrunc cA 1 d).coeff j).eval 0) =
      ((bivTrunc M.c₁ 1 d).coeff j).eval 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    split <;> rfl
  have hroot0A : P0A.eval y0A = 0 := by
    have hval : A.subtype (P0A.eval y0A) = 0 := by
      calc
        A.subtype (P0A.eval y0A) =
            (P0A.map A.subtype).eval (A.subtype y0A) := by
              symm
              exact Polynomial.eval_map_apply ..
        _ = 0 := by
          rw [hP0map]
          exact hroot0L
    exact Subtype.val_injective hval
  have hGbar0 :
      Gbar.map (Polynomial.evalRingHom (0 : κ)) = P0A.map q := by
    ext j
    unfold P0A
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    change (Gbar.coeff j).eval 0 = q (((bivTrunc cA 1 d).coeff j).eval 0)
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
      hGcoeff j 0, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ d
    · rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_left ⟨hj, by omega⟩]
    · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1), map_zero]
  have hroot0bar : (P0A.map q).eval (q y0A) = 0 := by
    simp [Polynomial.eval_map, hroot0A]
  have hrootGbar :
      (Gbar.map (Polynomial.evalRingHom (0 : κ))).eval (cornerRootResidue M) = 0 := by
    rw [hGbar0]
    exact hroot0bar
  obtain ⟨H, hHmon, hHpos, hHlt, hHroot⟩ :=
    exists_lowerDegree_factor_with_specialization_root
      hGmon hGdeg hDmon hDP hDpos hDlt hrootGbar
  exact ⟨Gbar, D, H, hGmon, hGdeg, hDmon, hDP, hDP', hDpos, hDlt,
    hHmon, hHpos, hHlt, hHroot⟩



section ResidueFieldExtensionRoot

variable {κ : Type*} [Field κ]

/-- The factor containing the given root can be selected over any
extension of the coefficient fraction field. -/
theorem exists_lowerDegree_factor_with_root_after_coefficient_map
    {P D : Polynomial (Polynomial κ)} {d : ℕ}
    {E : Type*} [Field E] {α : E}
    (ρ : Polynomial κ →+* E)
    (hPmon : P.Monic) (hPdeg : P.natDegree = d)
    (hDmon : D.Monic) (hDP : D ∣ P)
    (hDpos : 0 < D.natDegree) (hDlt : D.natDegree < d)
    (hroot : (P.map ρ).eval α = 0) :
    ∃ H : Polynomial (Polynomial κ),
      H.Monic ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
        (H.map ρ).eval α = 0 := by
  classical
  obtain ⟨Q, hfac⟩ := hDP
  have hQmon : Q.Monic := by
    apply Polynomial.Monic.of_mul_monic_left hDmon
    simpa [hfac] using hPmon
  have hsum : d = D.natDegree + Q.natDegree := by
    rw [← hPdeg, hfac, hDmon.natDegree_mul hQmon]
  have hQpos : 0 < Q.natDegree := by omega
  have hQlt : Q.natDegree < d := by omega
  let ψ := ρ
  let D₀ : Polynomial E := D.map ψ
  let Q₀ : Polynomial E := Q.map ψ
  have hfac₀ : P.map ψ = D₀ * Q₀ := by
    dsimp [D₀, Q₀, ψ]
    rw [hfac, Polynomial.map_mul]
  have hrootprod : (D₀ * Q₀).eval α = 0 := by
    rw [← hfac₀]
    exact hroot
  have hprod : D₀.eval α * Q₀.eval α = 0 := by
    simpa [Polynomial.eval_mul] using hrootprod
  rcases mul_eq_zero.mp hprod with hDroot | hQroot
  · exact ⟨D, hDmon, hDpos, hDlt, by simpa [D₀, ψ] using hDroot⟩
  · exact ⟨Q, hQmon, hQpos, hQlt, by simpa [Q₀, ψ] using hQroot⟩

/--
Factor selection after evaluating the residue variable `T` in an extension field.  This is the
version needed when the given formal root gives a point `(T̄, ȳ)` rather than a root of the
coefficient-polynomial family over `E[T]`.
-/
theorem exists_lowerDegree_factor_with_root_after_evaluation_map
    {P D : Polynomial (Polynomial κ)} {d : ℕ}
    {E : Type*} [Field E] {α : E}
    (ρ : Polynomial κ →+* E)
    (hPmon : P.Monic) (hPdeg : P.natDegree = d)
    (hDmon : D.Monic) (hDP : D ∣ P)
    (hDpos : 0 < D.natDegree) (hDlt : D.natDegree < d)
    (hroot : (P.map ρ).eval α = 0) :
    ∃ H : Polynomial (Polynomial κ),
      H.Monic ∧ H ∣ P ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
        (H.map ρ).eval α = 0 := by
  classical
  obtain ⟨Q, hfac⟩ := hDP
  have hQmon : Q.Monic := by
    apply Polynomial.Monic.of_mul_monic_left hDmon
    simpa [hfac] using hPmon
  have hsum : d = D.natDegree + Q.natDegree := by
    rw [← hPdeg, hfac, hDmon.natDegree_mul hQmon]
  have hQpos : 0 < Q.natDegree := by omega
  have hQlt : Q.natDegree < d := by omega
  let D₀ : Polynomial E := D.map ρ
  let Q₀ : Polynomial E := Q.map ρ
  have hfac₀ : P.map ρ = D₀ * Q₀ := by
    dsimp [D₀, Q₀]
    rw [hfac, Polynomial.map_mul]
  have hrootprod : (D₀ * Q₀).eval α = 0 := by
    rw [← hfac₀]
    exact hroot
  have hprod : D₀.eval α * Q₀.eval α = 0 := by
    simpa [Polynomial.eval_mul] using hrootprod
  rcases mul_eq_zero.mp hprod with hDroot | hQroot
  · exact ⟨D, hDmon, ⟨Q, hfac⟩, hDpos, hDlt, by simpa [D₀] using hDroot⟩
  · exact ⟨Q, hQmon, ⟨D, by rw [hfac, mul_comm]⟩, hQpos, hQlt, by simpa [Q₀] using hQroot⟩


/-- The common factor of the reduced polynomial and its derivative yields
a proper factor of lower degree containing the reduction of the given root. -/
theorem cornerModel_repeatedResidue_factor_with_actual_root
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (hd : 2 ≤ d)
    (hlead_lt : M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1) :
    ∃ Gbar D H : Polynomial (Polynomial (IsLocalRing.ResidueField
        (M.w.valuation M.L).valuationSubring)),
      Gbar.Monic ∧ Gbar.natDegree = d ∧
      D.Monic ∧ D ∣ Gbar ∧ D ∣ Gbar.derivative ∧
        0 < D.natDegree ∧ D.natDegree < d ∧
      H.Monic ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
      ∃ V : ValuationSubring (LaurentSeries M.L),
        ∃ ρ : Polynomial (IsLocalRing.ResidueField
            ((M.w.valuation M.L).valuationSubring)) →+*
            IsLocalRing.ResidueField V.toSubring,
        ∃ α : IsLocalRing.ResidueField V.toSubring,
          ρ Polynomial.X ≠ 0 ∧ Function.Injective ρ ∧
            (H.map ρ).eval α = 0 := by
  obtain ⟨Gbar, hGcoeff, hΔcoeff, V, ρ, α, hρX, hρinj, hroot, _hfull⟩ :=
    exists_corner_actual_residue_root M
  obtain ⟨hGmon, hGdeg, D, hDmon, hDP, hDP', hDpos, hDlt⟩ :=
    cornerModel_residue_polynomial_has_proper_common_factor
      M hd hlead_lt Gbar hGcoeff hΔcoeff
  obtain ⟨H, hHmon, _hHP, hHpos, hHlt, hHroot⟩ :=
    exists_lowerDegree_factor_with_root_after_evaluation_map
      ρ hGmon hGdeg hDmon hDP hDpos hDlt hroot
  exact ⟨Gbar, D, H, hGmon, hGdeg, hDmon, hDP, hDP', hDpos, hDlt,
    hHmon, hHpos, hHlt, V, ρ, α, hρX, hρinj, hHroot⟩


/--
The actual root in the extension residue field has multiplicity strictly smaller than `d`.
This strengthens the statement that the root lies on some proper factor: it identifies
the *linear root cluster* selected by the actual point and proves that the cluster multiplicity
is proper.

The key extra input is injectivity of `ρ : κ[T] → E`.  The depressed coefficient kills the
`Y^(d-1)` term; if the given root had multiplicity `d`, the residue polynomial would be
`(Y - α)^d`, hence `α = 0` because `d` is nonzero in the residue field.  The strict lower-face
unit then rules out `Y^d`.
-/
theorem cornerModel_actual_residue_root_multiplicity_lt
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (hd : 2 ≤ d)
    {Gbar : Polynomial (Polynomial
      (IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring))}
    (hGcoeff : ∀ j k, (Gbar.coeff j).coeff k =
      if j ≤ d ∧ k < d * M.a + 1 then
        IsLocalRing.residue (M.w.valuation M.L).valuationSubring
          (⟨M.c₁ j k,
            (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.c₁ j k)).2
              (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring)
      else 0)
    (hGmon : Gbar.Monic) (hGdeg : Gbar.natDegree = d)
    {E : Type*} [Field E]
    (ρ : Polynomial (IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring) →+* E)
    (α : E) (hρinj : Function.Injective ρ)
    (hroot : (Gbar.map ρ).eval α = 0) :
    0 < (Gbar.map ρ).rootMultiplicity α ∧
      (Gbar.map ρ).rootMultiplicity α < d := by
  classical
  let v := M.w.valuation M.L
  let A := v.valuationSubring
  let κ := IsLocalRing.ResidueField A
  let q : A →+* κ := IsLocalRing.residue A
  let qV : κ →+* E := ρ.comp Polynomial.C
  let P : Polynomial E := Gbar.map ρ
  have hPmon : P.Monic := by
    simpa [P] using hGmon.map ρ
  have hPdeg : P.natDegree = d := by
    dsimp [P]
    rw [Polynomial.natDegree_map_eq_of_injective hρinj, hGdeg]
  have hPne : P ≠ 0 := hPmon.ne_zero
  have hGdepressed : Gbar.coeff (d - 1) = 0 := by
    apply Polynomial.ext
    intro k
    rw [hGcoeff (d - 1) k]
    have hj : d - 1 ≤ d := by omega
    by_cases hk : k < d * M.a + 1
    · have hxzero :
          (⟨M.c₁ (d - 1) k,
            (Valuation.mem_valuationSubring_iff v (M.c₁ (d - 1) k)).2
              (M.hc₁_val (d - 1) k)⟩ : A) = 0 := by
        apply Subtype.ext
        exact M.hc₁_tr k
      simp [hj, hk, hxzero]
    · simp [hj, hk]
  have hPdepressed : P.coeff (d - 1) = 0 := by
    change (Gbar.map ρ).coeff (d - 1) = 0
    rw [Polynomial.coeff_map, hGdepressed, map_zero]
  obtain ⟨j, hj, k, hjk, hlowVal⟩ := M.hlow_unit
  have hk_le : k ≤ M.b * k := by
    calc
      k = 1 * k := by simp
      _ ≤ M.b * k := Nat.mul_le_mul_right k M.hb
  have hweight_le : (d - j) * M.a ≤ d * M.a :=
    Nat.mul_le_mul_right M.a (Nat.sub_le d j)
  have hkN : k < d * M.a + 1 := by omega
  let x : A :=
    ⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff v (M.c₁ j k)).2 (M.hc₁_val j k)⟩
  have hxres : q x ≠ 0 := by
    intro hxzero
    have hxmem : x ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.residue_eq_zero_iff x).1 hxzero
    have hxlt : v (x : M.L) < 1 := (Valuation.mem_maximalIdeal_iff _ v).1 hxmem
    have hxlt' : v (M.c₁ j k) < 1 := by simpa [x] using hxlt
    rw [hlowVal] at hxlt'
    exact (lt_irrefl 1) hxlt'
  have hGcoeff_ne : (Gbar.coeff j).coeff k ≠ 0 := by
    rw [hGcoeff j k]
    rw [ite_eq_left (show j ≤ d ∧ k < d * M.a + 1 from ⟨by omega, hkN⟩)]
    exact hxres
  have hGpoly_ne : Gbar.coeff j ≠ 0 := by
    intro hz
    exact hGcoeff_ne (by simpa [hz])
  have hPcoeff_ne : P.coeff j ≠ 0 := by
    change (Gbar.map ρ).coeff j ≠ 0
    rw [Polynomial.coeff_map]
    intro hz
    exact hGpoly_ne (hρinj (by simpa using hz))
  have hdκ : (d : κ) ≠ 0 := by
    obtain ⟨z, hzval, hzres⟩ :=
      residue_natCast_ne_zero_of_factorial_unit v (n := d) (by omega) le_rfl M.hwfac
    have hz' : z = (d : A) := by
      apply Subtype.ext
      simpa using hzval
    intro hzero
    apply hzres
    simpa [hz'] using hzero
  have hdE : (d : E) ≠ 0 := by
    have hqV : qV (d : κ) ≠ 0 := (map_ne_zero qV).mpr hdκ
    simpa [qV] using hqV
  have hmul_le : P.rootMultiplicity α ≤ d := by
    have hdiv := Polynomial.pow_rootMultiplicity_dvd P α
    have hdeg := Polynomial.natDegree_le_of_dvd hdiv hPne
    have hpowdeg : ((Polynomial.X - Polynomial.C α) ^ P.rootMultiplicity α).natDegree =
        P.rootMultiplicity α := by
      rw [(Polynomial.monic_X_sub_C α).natDegree_pow]
      simp
    rw [hpowdeg, hPdeg] at hdeg
    exact hdeg
  have hmul_lt : P.rootMultiplicity α < d := by
    by_contra hnotlt
    have hmul_eq : P.rootMultiplicity α = d := by omega
    have hdiv : (Polynomial.X - Polynomial.C α) ^ d ∣ P :=
      (Polynomial.le_rootMultiplicity_iff hPne).mp (by rw [hmul_eq])
    have hdivMon : ((Polynomial.X - Polynomial.C α) ^ d).Monic :=
      (Polynomial.monic_X_sub_C α).pow d
    obtain ⟨Q, hfac⟩ := hdiv
    have hQmon : Q.Monic := by
      apply Polynomial.Monic.of_mul_monic_left hdivMon
      simpa [hfac] using hPmon
    have hsum : d = d + Q.natDegree := by
      calc
        d = P.natDegree := hPdeg.symm
        _ = ((Polynomial.X - Polynomial.C α) ^ d * Q).natDegree := by rw [← hfac]
        _ = ((Polynomial.X - Polynomial.C α) ^ d).natDegree + Q.natDegree :=
          hdivMon.natDegree_mul hQmon
        _ = d + Q.natDegree := by
          rw [(Polynomial.monic_X_sub_C α).natDegree_pow]
          simp
    have hQdeg : Q.natDegree = 0 := by omega
    have hQeq : Q = 1 := hQmon.natDegree_eq_zero.mp hQdeg
    have hPpow : P = (Polynomial.X - Polynomial.C α) ^ d := by
      rw [hfac, hQeq, mul_one]
    have hnextP : P.nextCoeff = 0 := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hPdeg]; omega),
        hPdeg, hPdepressed]
    have hnextPow : ((Polynomial.X - Polynomial.C α) ^ d).nextCoeff =
        -((d : E) * α) := by
      calc
        ((Polynomial.X - Polynomial.C α) ^ d).nextCoeff =
            d • (Polynomial.X - Polynomial.C α).nextCoeff :=
              (Polynomial.monic_X_sub_C α).nextCoeff_pow d
        _ = -((d : E) * α) := by simp [nsmul_eq_mul]
    have hneg : -((d : E) * α) = 0 := by
      have h := hnextPow
      rw [← hPpow, hnextP] at h
      exact h.symm
    have hmulzero : (d : E) * α = 0 := neg_eq_zero.mp hneg
    have hαzero : α = 0 := (mul_eq_zero.mp hmulzero).resolve_left hdE
    have hPcoeff_zero : P.coeff j = 0 := by
      rw [hPpow, hαzero]
      simp [Nat.ne_of_lt hj]
    exact hPcoeff_ne hPcoeff_zero
  have hmul_pos : 0 < P.rootMultiplicity α :=
    (Polynomial.rootMultiplicity_pos hPne).2 (Polynomial.IsRoot.def.mpr hroot)
  exact ⟨hmul_pos, hmul_lt⟩


/-- The cluster containing the reduced root has multiplicity strictly
between zero and d. -/
theorem cornerModel_repeatedResidue_actual_root_cluster
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (hd : 2 ≤ d)
    (hlead_lt : M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1) :
    ∃ (Gbar D : Polynomial (Polynomial (IsLocalRing.ResidueField
        (M.w.valuation M.L).valuationSubring)))
      (V : ValuationSubring (LaurentSeries M.L))
      (Q : Polynomial (IsLocalRing.ResidueField V.toSubring))
      (ρ : Polynomial (IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring) →+*
        IsLocalRing.ResidueField V.toSubring)
      (α : IsLocalRing.ResidueField V.toSubring) (m : ℕ),
      Gbar.Monic ∧ Gbar.natDegree = d ∧
      D.Monic ∧ D ∣ Gbar ∧ D ∣ Gbar.derivative ∧
        0 < D.natDegree ∧ D.natDegree < d ∧
      Function.Injective ρ ∧ ρ Polynomial.X ≠ 0 ∧
      (Gbar.map ρ).eval α = 0 ∧
      0 < m ∧ m < d ∧ Q.Monic ∧
      (Gbar.map ρ) = (Polynomial.X - Polynomial.C α) ^ m * Q ∧
      Q.eval α ≠ 0 ∧ IsCoprime ((Polynomial.X - Polynomial.C α) ^ m) Q := by
  obtain ⟨Gbar, hGcoeff, hΔcoeff, V, ρ, α, hρX, hρinj, hroot, _hfull⟩ :=
    exists_corner_actual_residue_root M
  obtain ⟨hGmon, hGdeg, D, hDmon, hDP, hDP', hDpos, hDlt⟩ :=
    cornerModel_residue_polynomial_has_proper_common_factor
      M hd hlead_lt Gbar hGcoeff hΔcoeff
  obtain ⟨hmpos, hmlt⟩ :=
    cornerModel_actual_residue_root_multiplicity_lt
      M hd hGcoeff hGmon hGdeg ρ α hρinj hroot
  let P : Polynomial (IsLocalRing.ResidueField V.toSubring) := Gbar.map ρ
  have hPmon : P.Monic := by simpa [P] using hGmon.map ρ
  have hPne : P ≠ 0 := hPmon.ne_zero
  let m : ℕ := P.rootMultiplicity α
  obtain ⟨Q, hfac⟩ := Polynomial.pow_rootMultiplicity_dvd P α
  have hdivMon : ((Polynomial.X - Polynomial.C α) ^ m).Monic :=
    (Polynomial.monic_X_sub_C α).pow m
  have hQmon : Q.Monic := by
    apply Polynomial.Monic.of_mul_monic_left hdivMon
    rw [hfac] at hPmon
    exact hPmon
  have hQeval : Q.eval α ≠ 0 := by
    intro hzero
    have hlin : (Polynomial.X - Polynomial.C α) ∣ Q :=
      Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr hzero)
    obtain ⟨R, hQR⟩ := hlin
    have hdivsucc : (Polynomial.X - Polynomial.C α) ^ (m + 1) ∣ P := by
      refine ⟨R, ?_⟩
      calc
        P = (Polynomial.X - Polynomial.C α) ^ m * Q := hfac
        _ = (Polynomial.X - Polynomial.C α) ^ m *
              ((Polynomial.X - Polynomial.C α) * R) := by rw [hQR]
        _ = (Polynomial.X - Polynomial.C α) ^ (m + 1) * R := by
              rw [pow_succ, mul_assoc]
    have hle : m + 1 ≤ P.rootMultiplicity α :=
      (Polynomial.le_rootMultiplicity_iff hPne).mpr hdivsucc
    have hmdef : m = P.rootMultiplicity α := rfl
    omega
  have hlinNotDvd : ¬ (Polynomial.X - Polynomial.C α) ∣ Q := by
    intro hdiv
    have hrootQ : Polynomial.IsRoot Q α := Polynomial.dvd_iff_isRoot.mp hdiv
    exact hQeval (Polynomial.IsRoot.def.mp hrootQ)
  have hcopLin : IsCoprime (Polynomial.X - Polynomial.C α) Q :=
    (Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd.mpr hlinNotDvd
  have hcopPow : IsCoprime ((Polynomial.X - Polynomial.C α) ^ m) Q := hcopLin.pow_left
  exact ⟨Gbar, D, V, Q, ρ, α, m, hGmon, hGdeg, hDmon, hDP, hDP', hDpos, hDlt,
    hρinj, hρX, hroot, hmpos, hmlt, hQmon,
    by simpa [P, m] using hfac, hQeval, hcopPow⟩


end ResidueFieldExtensionRoot

/-! ### The finite extension attached to the residue root -/

/-- The degree and separability bound also applies to a full Newton face. -/
theorem residue_root_finite_separable_le
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {H : Polynomial F} {α : E} {d : ℕ}
    (hHmon : H.Monic) (hHle : H.natDegree ≤ d)
    (hroot : Polynomial.aeval α H = 0)
    (hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : F) ≠ 0) :
    IsIntegral F α ∧
      (minpoly F α).Monic ∧ minpoly F α ∣ H ∧
      (minpoly F α).Separable ∧
      FiniteDimensional F (IntermediateField.adjoin F ({α} : Set E)) ∧
      0 < Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) ∧
      Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) ≤ d ∧
      (Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) : F) ≠ 0 := by
  have hint : IsIntegral F α := ⟨H, hHmon, hroot⟩
  have hmon := minpoly.monic hint
  have hdiv : minpoly F α ∣ H := minpoly.dvd F α hroot
  have hpos := minpoly.natDegree_pos hint
  have hle := Polynomial.natDegree_le_of_dvd hdiv hHmon.ne_zero
  have hbound := hle.trans hHle
  have hnonzero : ((minpoly F α).natDegree : F) ≠ 0 := hcast _ hpos hbound
  have hderiv : (minpoly F α).derivative ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : Polynomial F => p.coeff ((minpoly F α).natDegree - 1)) hz
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      Nat.sub_add_cancel (by omega : 1 ≤ (minpoly F α).natDegree), hmon.coeff_natDegree,
      one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hpos] at hh
    exact hnonzero hh
  have hsep : (minpoly F α).Separable :=
    (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr hderiv
  have hfin := IntermediateField.adjoin.finiteDimensional hint
  have hdim := IntermediateField.adjoin.finrank hint
  exact ⟨hint, hmon, hdiv, hsep, hfin, by rw [hdim]; exact hpos,
    by rw [hdim]; exact hbound, by rw [hdim]; exact hnonzero⟩

/-- A root of a proper monic factor over a field generates a
finite extension of smaller degree. Nonvanishing of the small natural-number
casts implies separability of its minimal polynomial, without any assumption
of perfectness of the base field. -/
theorem proper_residue_root_finite_separable
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {H : Polynomial F} {α : E} {d : ℕ}
    (hHmon : H.Monic) (hHlt : H.natDegree < d)
    (hroot : Polynomial.aeval α H = 0)
    (hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : F) ≠ 0) :
    IsIntegral F α ∧
      (minpoly F α).Monic ∧ minpoly F α ∣ H ∧
      (minpoly F α).Separable ∧
      FiniteDimensional F (IntermediateField.adjoin F ({α} : Set E)) ∧
      0 < Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) ∧
      Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) < d ∧
      (Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) : F) ≠ 0 := by
  have hi : IsIntegral F α := ⟨H, hHmon, hroot⟩
  obtain ⟨hint, hmon, hdiv, hsep, hfin, hpos, _, hnz⟩ :=
    residue_root_finite_separable_le hHmon hHlt.le hroot hcast
  refine ⟨hint, hmon, hdiv, hsep, hfin, hpos, ?_, hnz⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_of_dvd hdiv hHmon.ne_zero).trans_lt hHlt

/-- The second valuation lives on the simple field generated by the chosen residue.
Its integral lift still represents the original element in the ambient field. -/
def HasAdjoinSpecialization {κ E : Type*} [Field κ] [Field E]
    (σ : LaurentSeries κ →+* E) (α : E) (H : Polynomial (Polynomial κ)) : Prop :=
  letI : Algebra (LaurentSeries κ) E := σ.toAlgebra
  let F₀ := IntermediateField.adjoin (LaurentSeries κ) ({α} : Set E)
  ∃ (W : ValuationSubring F₀) (g : PowerSeries κ →+* W.toSubring)
    (aW : W.toSubring),
    (algebraMap W.toSubring F₀).comp g =
      (algebraMap (LaurentSeries κ) F₀).comp (algebraMap (PowerSeries κ) (LaurentSeries κ)) ∧
    IsLocalHom g ∧ algebraMap F₀ E (aW : F₀) = α ∧
    IsLocalRing.residue W.toSubring (g PowerSeries.X) = 0 ∧
    let r := (IsLocalRing.residue W.toSubring).comp (g.comp PowerSeries.C)
    ((H.map (Polynomial.evalRingHom (0 : κ))).map r).eval
      (IsLocalRing.residue W.toSubring aW) = 0

/-- Descend the monic equation to the simple field before specializing T.
No identification of the first and second residue fields is used. -/
theorem hasAdjoinSpecialization_of_monic_root
    {κ E : Type*} [Field κ] [Field E] (σ : LaurentSeries κ →+* E)
    (α : E) (H : Polynomial (Polynomial κ)) (hmon : H.Monic)
    (hroot : (H.map (σ.comp ((algebraMap (PowerSeries κ) (LaurentSeries κ)).comp
      Polynomial.coeToPowerSeries.ringHom))).eval α = 0) :
    HasAdjoinSpecialization σ α H := by
  let F := LaurentSeries κ
  letI : Algebra F E := σ.toAlgebra
  let F₀ := IntermediateField.adjoin F ({α} : Set E)
  let a : F₀ := ⟨α, IntermediateField.subset_adjoin F _ (Set.mem_singleton α)⟩
  let f : PowerSeries κ →+* F₀ := (algebraMap F F₀).comp (algebraMap (PowerSeries κ) F)
  let P := H.map Polynomial.coeToPowerSeries.ringHom
  have hP : (P.map f).eval a = 0 := by
    apply (algebraMap F₀ E).injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
    unfold P
    rw [Polynomial.map_map]
    exact hroot
  obtain ⟨W, g, aW, hcomp, hloc, haW, hX, hres⟩ :=
    exists_tAdic_valuation_specialization_of_monic_root f (hmon.map _) hP
  have hconst : P.map PowerSeries.constantCoeff = H.map (Polynomial.evalRingHom (0 : κ)) := by
    unfold P
    rw [Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro p
    change PowerSeries.constantCoeff (p : PowerSeries κ) = p.eval 0
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨W, g, aW, hcomp, hloc, ?_, hX, ?_⟩
  · change algebraMap F₀ E (aW : F₀) = α
    rw [haW]
    rfl
  · rw [hconst] at hres
    exact hres

/-- The reduced root generates a finite separable extension of degree less
than d over the Laurent series field of the original residue field. A proper
monic annihilator is obtained from the reduced polynomial. -/
theorem cornerModel_repeatedResidue_finite_actual_residue_extension
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) (hd : 2 ≤ d)
    (hlead_lt : M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1) :
    let κ := IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring
    let F := LaurentSeries κ
    ∃ (Gbar H : Polynomial (Polynomial κ))
      (V : ValuationSubring (LaurentSeries M.L))
      (σ : F →+* IsLocalRing.ResidueField V.toSubring)
      (yV : V.toSubring),
      Gbar.Monic ∧ Gbar.natDegree = d ∧
      (∀ j k, (Gbar.coeff j).coeff k =
        if j ≤ d ∧ k < d * M.a + 1 then
          IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)
            (⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff (M.w.valuation M.L)
              (M.c₁ j k)).2 (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring)
        else 0) ∧
      H.Monic ∧ H ∣ Gbar ∧ 0 < H.natDegree ∧ H.natDegree < d ∧
      (yV : LaurentSeries M.L) = algebraMap (PowerSeries M.L) (LaurentSeries M.L)
        (PowerSeries.mk M.y₁) ∧
      (∃ fV : PowerSeries ((M.w.valuation M.L).valuationSubring) →+* V.toSubring,
        (algebraMap V.toSubring (LaurentSeries M.L)).comp fV =
          powerSeriesToLaurentSeries ((M.w.valuation M.L).valuationSubring).subtype ∧
        ∀ z, σ (algebraMap (PowerSeries κ) F
          (PowerSeries.map (IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)) z)) =
          IsLocalRing.residue V.toSubring (fV z)) ∧
      (let E := IsLocalRing.ResidueField V.toSubring
       let α : E := IsLocalRing.residue V.toSubring yV
       let i : Polynomial κ →+* F :=
         (algebraMap (PowerSeries κ) F).comp Polynomial.coeToPowerSeries.ringHom
       HasAdjoinSpecialization σ α H ∧
       (letI : Algebra (PowerSeries κ) E := (σ.comp (algebraMap (PowerSeries κ) F)).toAlgebra
        IsIntegral (PowerSeries κ) α) ∧
       (letI : Algebra F E := σ.toAlgebra
        IsIntegral F α ∧
       (minpoly F α).Monic ∧ minpoly F α ∣ H.map i ∧
       (minpoly F α).Separable ∧
       FiniteDimensional F (IntermediateField.adjoin F ({α} : Set E)) ∧
       0 < Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) ∧
       Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) < d ∧
       (Module.finrank F (IntermediateField.adjoin F ({α} : Set E)) : F) ≠ 0)) := by
  classical
  dsimp only
  obtain ⟨Gbar, hGcoeff, hΔcoeff, V, ρ, α, _hρX, _hρinj, hroot,
    σ, hρσ, yV, hyV, hα, fV, hcomp, hσ⟩ := exists_corner_actual_residue_root M
  obtain ⟨hGmon, hGdeg, D, hDmon, hDP, _hDP', hDpos, hDlt⟩ :=
    cornerModel_residue_polynomial_has_proper_common_factor
      M hd hlead_lt Gbar hGcoeff hΔcoeff
  obtain ⟨H, hHmon, hHP, hHpos, hHlt, hHroot⟩ :=
    exists_lowerDegree_factor_with_root_after_evaluation_map
      ρ hGmon hGdeg hDmon hDP hDpos hDlt hroot
  refine ⟨Gbar, H, V, σ, yV, hGmon, hGdeg, hGcoeff, hHmon, hHP, hHpos, hHlt,
    hyV, ⟨fV, hcomp, hσ⟩, ?_⟩
  let κ := IsLocalRing.ResidueField (M.w.valuation M.L).valuationSubring
  let F := LaurentSeries κ
  let E := IsLocalRing.ResidueField V.toSubring
  let i : Polynomial κ →+* F :=
    (algebraMap (PowerSeries κ) F).comp Polynomial.coeToPowerSeries.ringHom
  letI : Algebra F E := σ.toAlgebra
  have hcast : ∀ n : ℕ, 0 < n → n ≤ d → (n : F) ≠ 0 := by
    intro n hn hnd hz
    obtain ⟨z, hzval, hzres⟩ := residue_natCast_ne_zero_of_factorial_unit
      (M.w.valuation M.L) (by omega : 1 ≤ n) hnd M.hwfac
    have hz' : z = (n : (M.w.valuation M.L).valuationSubring) := by
      apply Subtype.ext
      simpa using hzval
    have hnκ : (n : κ) ≠ 0 := by
      intro hzero
      apply hzres
      simpa [hz'] using hzero
    have hnE : (n : E) ≠ 0 := by
      have h := (map_ne_zero (ρ.comp Polynomial.C)).mpr hnκ
      simpa using h
    exact hnE (by simpa using congrArg σ hz)
  have hdeg : (H.map i).natDegree < d := Polynomial.natDegree_map_le.trans_lt hHlt
  have hrootF : Polynomial.aeval (IsLocalRing.residue V.toSubring yV) (H.map i) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map]
    change (H.map (σ.comp i)).eval (IsLocalRing.residue V.toSubring yV) = 0
    rw [← hρσ, ← hα]
    exact hHroot
  have hspec : HasAdjoinSpecialization σ (IsLocalRing.residue V.toSubring yV) H := by
    apply hasAdjoinSpecialization_of_monic_root σ _ H hHmon
    change (H.map (σ.comp i)).eval (IsLocalRing.residue V.toSubring yV) = 0
    rw [← hρσ, ← hα]
    exact hHroot
  refine ⟨hspec, ?_, proper_residue_root_finite_separable (hHmon.map i) hdeg hrootF hcast⟩
  let j : PowerSeries κ →+* E := σ.comp (algebraMap (PowerSeries κ) F)
  letI : Algebra (PowerSeries κ) E := j.toAlgebra
  let Hps : Polynomial (PowerSeries κ) := H.map Polynomial.coeToPowerSeries.ringHom
  refine ⟨Hps, hHmon.map _, ?_⟩
  unfold Hps
  rw [← Polynomial.eval_map, Polynomial.map_map]
  change (H.map (σ.comp i)).eval (IsLocalRing.residue V.toSubring yV) = 0
  rw [← hρσ, ← hα]
  exact hHroot


end Smale5
