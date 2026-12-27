/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Smale5.SiegelBridge
import Smale5.Geometry.RiemannRochGenus
import Smale5.Parametrization.Clause3Assembly
import Smale5.Local.EffectiveEisenstein
import Smale5.Statements

/-! # Specialization of the quantitative Siegel theorem

Specialize the second component of EffectiveMordellSharp.AllDegrees to the rationals
with no finite places inverted. The coordinate bounds give QuantitativeSiegelHyp and
imply that a curve with infinitely many integer points is nonhyperbolic. The proof and
its source revision are recorded in Vendor/Alpoge and Verification/external.lock.json.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped WithZero
open NumberField Height IsDedekindDomain Real Module MvPolynomial IntermediateField

namespace Smale5

/-! ### 1. Verbatim Statement Mirror of `EffectiveMordellSharp.Siegel` -/

/-- Exact mirror of `EffectiveMordellSharp.AbcStatement.absoluteLogHeight`. -/
def emsAbsoluteLogHeight {F : Type} [Field F] [NumberField F] (x : F) : ℝ :=
  Height.logHeight₁ x / Module.finrank ℚ F

/-- Exact mirror of `EffectiveMordellSharp.Arithmetic.PlaneModel.Place`
(definitionally equal to `Smale5.CurvePlace Ω`). -/
def emsPlace (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] : Type :=
  { v : Valuation Ω ℤᵐ⁰ //
      Function.Surjective v ∧
      ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers Ω a) = 1 }

/-- Exact mirror of `EffectiveMordellSharp.Arithmetic.PlaneModel.Genus`
(definitionally equal to `Smale5.FunctionFieldGenus Ω g`). -/
def emsGenus (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (g : ℕ) : Prop :=
  ∃ N : ℤ, ∀ D : emsPlace Ω →₀ ℤ, N ≤ D.degree →
    (Module.finrank AlgebraicNumbers
      (Submodule.span AlgebraicNumbers
        { f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v) }) : ℤ) + g = D.degree + 1

/-- Exact mirror of `EffectiveMordellSharp.Arithmetic.IntegralPoints.Type'`. -/
def emsType' (G : MvPolynomial (Fin 2) AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers Ω) (x y : Ω),
    Transcendental AlgebraicNumbers x ∧
    IntermediateField.adjoin AlgebraicNumbers ({x, y} : Set Ω) = ⊤ ∧
    MvPolynomial.aeval ![x, y] G = 0 ∧
    emsGenus Ω g ∧
    { v : emsPlace Ω | 1 < v.1 x ∨ 1 < v.1 y }.encard = n

/-- Exact mirror of `EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm`. -/
def emsFieldTerm (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(NumberField.discr K : ℝ)| / Module.finrank ℚ K +
    (1 + Real.log (Module.finrank ℚ K)) ^ (2 ^ 55)

/-- Exact mirror of `EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel`
(the second conjunct of `EffectiveMordellSharpProofB.theoremProved`). -/
def EffectiveMordellSharpSiegel : Prop :=
  ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    G.totalDegree ≤ δ →
    emsType' (MvPolynomial.map i G) g n →
    2 < 2 * g + n →
    (∀ m, emsAbsoluteLogHeight (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) →
    ∀ j, emsAbsoluteLogHeight (P j) ≤ (δ : ℝ) ^ (2 ^ 420) *
      (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ K + emsFieldTerm K)

/-- `emsPlace Ω` is definitionally equal to `CurvePlace Ω`. -/
theorem emsPlace_eq_curvePlace (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] :
    emsPlace Ω = CurvePlace Ω := rfl

/-- `emsGenus Ω g` is definitionally equal to `FunctionFieldGenus Ω g`. -/
theorem emsGenus_eq_functionFieldGenus (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (g : ℕ) :
    emsGenus Ω g = FunctionFieldGenus Ω g := rfl

/-! ### 2. Specialization Lemmas for `K = ℚ` and `S = ∅` -/

/-- For an integer `a : ℤ`, `emsAbsoluteLogHeight (a : ℚ) = intAbsLogHeight a`. -/
theorem emsAbsoluteLogHeight_intCast (a : ℤ) :
    emsAbsoluteLogHeight (a : ℚ) = intAbsLogHeight a := by
  unfold emsAbsoluteLogHeight intAbsLogHeight
  rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  have hnum : ((a : ℚ)).num = a := Rat.num_intCast a
  have hden : ((a : ℚ)).den = 1 := Rat.den_intCast a
  rw [hnum, hden]
  congr 1
  rw [Nat.cast_max, Nat.cast_one, max_comm]

/-- For `K = ℚ`, `emsFieldTerm ℚ = 1`. -/
theorem emsFieldTerm_rat : emsFieldTerm ℚ = 1 := by
  unfold emsFieldTerm
  rw [NumberField.discr_rat, Module.finrank_self]
  norm_num

/-- Every integer `a : ℤ` viewed in `ℚ` has `v.valuation ℚ (a : ℚ) ≤ 1` at every finite place `v` of `ℚ`. -/
theorem heightOneSpectrum_valuation_intCast_le_one
    (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) ≤ 1 := by
  have hint : IsIntegral ℤ (a : ℚ) := isIntegral_intCast a
  change v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ ⟨(a : ℚ), hint⟩) ≤ 1
  exact v.valuation_le_one ⟨(a : ℚ), hint⟩

/-- `MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) (toQ f) = toAlgClosure f`. -/
theorem map_algebraMap_toQ_eq_toAlgClosure (f : IntBivPoly) :
    MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) (toQ f) = toAlgClosure f := by
  unfold toQ toAlgClosure
  rw [MvPolynomial.map_map]
  congr 1

/-- `evalInt f x y = 0` implies `MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (toQ f) = 0`. -/
theorem eval_toQ_eq_zero_of_evalInt {f : IntBivPoly} {x y : ℤ} (h : evalInt f x y = 0) :
    MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (toQ f) = 0 := by
  unfold evalInt toQ at *
  rw [MvPolynomial.eval_map]
  have hev : MvPolynomial.eval₂ (Int.castRingHom ℚ) ![(x : ℚ), (y : ℚ)] f =
      (Int.castRingHom ℚ) (MvPolynomial.eval ![x, y] f) := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    fin_cases i <;> simp
  rw [hev, h, map_zero]

/-- `(toQ f).totalDegree ≤ f.totalDegree`. -/
theorem toQ_totalDegree_le (f : IntBivPoly) : (toQ f).totalDegree ≤ f.totalDegree := by
  unfold toQ MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  have hne : f.coeff e ≠ 0 := by
    intro h0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, h0, map_zero] at he
    exact he rfl
  exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k)
    (MvPolynomial.mem_support_iff.mpr hne)

/-! ### 3. Variable Swap `(X, Y) ↦ (Y, X)` for `Transcendental AlgebraicNumbers y` -/

/-- The involution `swapFin2 : Fin 2 ≃ Fin 2` swapping `0` and `1`. -/
def swapFin2 : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) (1 : Fin 2)

/-- Swap the two variables of a bivariate integer polynomial: `(swapVars f)(X, Y) = f(Y, X)`. -/
def swapVars (f : IntBivPoly) : IntBivPoly :=
  MvPolynomial.rename swapFin2 f

lemma swapFin2_zero : swapFin2 0 = 1 := by decide
lemma swapFin2_one : swapFin2 1 = 0 := by decide

/-- `swapVars` preserves evaluation with swapped coordinates. -/
theorem evalInt_swapVars (f : IntBivPoly) (x y : ℤ) :
    evalInt (swapVars f) y x = evalInt f x y := by
  unfold evalInt swapVars
  rw [MvPolynomial.eval_rename]
  have hcomp : (![y, x] ∘ swapFin2) = ![x, y] := by
    funext i
    fin_cases i
    · simp [swapFin2_zero]
    · simp [swapFin2_one]
  rw [hcomp]

/-- `swapVars` preserves total degree. -/
theorem totalDegree_swapVars (f : IntBivPoly) :
    (swapVars f).totalDegree = f.totalDegree := by
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le swapFin2 f
  · have hinv : MvPolynomial.rename swapFin2 (swapVars f) = f := by
      unfold swapVars
      rw [MvPolynomial.rename_rename]
      have hid : (swapFin2 ∘ swapFin2) = id := by
        funext i
        fin_cases i <;> decide
      rw [hid, MvPolynomial.rename_id]
      rfl
    calc f.totalDegree = (MvPolynomial.rename swapFin2 (swapVars f)).totalDegree := by rw [hinv]
      _ ≤ (swapVars f).totalDegree := MvPolynomial.totalDegree_rename_le swapFin2 (swapVars f)

/-- Every coefficient of `swapVars f` is a coefficient of `f`. -/
theorem coeff_swapVars_mem (f : IntBivPoly) (m : Fin 2 →₀ ℕ) :
    ∃ m' : Fin 2 →₀ ℕ, (swapVars f).coeff m = f.coeff m' := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => m (swapFin2 i)), ?_⟩
  unfold swapVars
  have heq : m = Finsupp.mapDomain swapFin2 (Finsupp.equivFunOnFinite.symm (fun i => m (swapFin2 i))) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    have hsymm : swapFin2.symm i = swapFin2 i := by fin_cases i <;> decide
    have hinv : swapFin2 (swapFin2 i) = i := by fin_cases i <;> decide
    simp [hsymm, hinv]
  conv_lhs => rw [heq]
  exact MvPolynomial.coeff_rename_mapDomain swapFin2 swapFin2.injective f _

/-- `swapVars` preserves `toAlgClosure` via `MvPolynomial.rename swapFin2`. -/
theorem toAlgClosure_swapVars (f : IntBivPoly) :
    toAlgClosure (swapVars f) = MvPolynomial.rename swapFin2 (toAlgClosure f) := by
  unfold toAlgClosure swapVars
  rw [MvPolynomial.map_rename]

/-- `swapVars` preserves `IsAbsIrreducible`. -/
theorem isAbsIrreducible_swapVars {f : IntBivPoly} (hf : IsAbsIrreducible f) :
    IsAbsIrreducible (swapVars f) := by
  unfold IsAbsIrreducible at *
  rw [toAlgClosure_swapVars]
  exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv AlgebraicNumbers swapFin2).toMulEquiv).mpr hf

/-- `HasCurveType f g r` implies `emsType'` for either `toAlgClosure f` or `toAlgClosure (swapVars f)`. -/
theorem emsType'_or_swap_of_hasCurveType {f : IntBivPoly} {g r : ℕ} (ht : HasCurveType f g r) :
    emsType' (toAlgClosure f) g r ∨ emsType' (toAlgClosure (swapVars f)) g r := by
  rcases ht with ⟨hirr, Ω, hF, hAlg, x, y, htr, hadj, hzero, hgen, hcard⟩
  rcases htr with htx | hty
  · left
    exact ⟨hirr, Ω, hF, hAlg, x, y, htx, hadj, hzero, hgen, hcard⟩
  · right
    refine ⟨isAbsIrreducible_swapVars hirr, Ω, hF, hAlg, y, x, hty, ?_, ?_, hgen, ?_⟩
    · rw [Set.pair_comm]
      exact hadj
    · rw [toAlgClosure_swapVars, MvPolynomial.aeval_rename]
      have hcomp : (![y, x] ∘ swapFin2) = ![x, y] := by
        funext i
        fin_cases i
        · simp [swapFin2_zero]
        · simp [swapFin2_one]
      rw [hcomp]
      exact hzero
    · have hset : { v : emsPlace Ω | 1 < v.1 y ∨ 1 < v.1 x } =
          { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y } := by
        ext v
        exact or_comm
      rw [hset]
      exact hcard

/-! ### 4. Specialization to the rationals. `EffectiveMordellSharpSiegel → QuantitativeSiegelHyp` -/

/-- Helper: apply `EffectiveMordellSharpSiegel` directly when `emsType' (toAlgClosure f) g r` holds. -/
private lemma siegel_bound_of_emsType' (hEMS : EffectiveMordellSharpSiegel)
    {f : IntBivPoly} {H : ℝ} {g r : ℕ}
    (ht : emsType' (toAlgClosure f) g r) (hhyp : 2 < 2 * g + r)
    (hcoeff : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (f.coeff e) ≤ H)
    {x y : ℤ} (hzero : evalInt f x y = 0) :
    intAbsLogHeight x ≤ (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) ∧
    intAbsLogHeight y ≤ (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) := by
  have htype : emsType' (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) (toQ f)) g r := by
    rwa [map_algebraMap_toQ_eq_toAlgClosure]
  have hcoeffQ : ∀ m : Fin 2 →₀ ℕ, emsAbsoluteLogHeight ((toQ f).coeff m) ≤ H := by
    intro m
    rw [show (toQ f).coeff m = ((f.coeff m : ℤ) : ℚ) by
      unfold toQ; rw [MvPolynomial.coeff_map]; rfl]
    rw [emsAbsoluteLogHeight_intCast]
    exact hcoeff m
  have hevQ : MvPolynomial.eval ![(x : ℚ), (y : ℚ)] (toQ f) = 0 :=
    eval_toQ_eq_zero_of_evalInt hzero
  have hint : ∀ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
      ∀ j : Fin 2, v.valuation ℚ (![(x : ℚ), (y : ℚ)] j) ≤ 1 := by
    intro v _ j
    fin_cases j
    · exact heightOneSpectrum_valuation_intCast_le_one v x
    · exact heightOneSpectrum_valuation_intCast_le_one v y
  have hres := hEMS f.totalDegree g r ℚ (algebraMap ℚ AlgebraicNumbers) (toQ f) H ∅
    (toQ_totalDegree_le f) htype hhyp hcoeffQ ![(x : ℚ), (y : ℚ)] hevQ hint
  have h0 := hres 0
  have h1 := hres 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_empty, zero_div, add_zero, emsFieldTerm_rat, emsAbsoluteLogHeight_intCast] at h0 h1
  exact ⟨h0, h1⟩

/-- **Specialization to the rationals.**
The quantitative Siegel theorem `EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel`
(specialized to `K = ℚ`, `S = ∅`, `δ = f.totalDegree`) implies `Smale5.QuantitativeSiegelHyp`. -/
theorem quantitativeSiegelHyp_of_effectiveMordellSharp (hEMS : EffectiveMordellSharpSiegel) :
    QuantitativeSiegelHyp := by
  intro f H hhyp hcoeff x y hzero
  rcases hhyp with ⟨g, r, htype, h2gr⟩
  rcases emsType'_or_swap_of_hasCurveType htype with ht | htswap
  · exact siegel_bound_of_emsType' hEMS ht h2gr hcoeff hzero
  · have hcoeff_swap : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight ((swapVars f).coeff e) ≤ H := by
      intro e
      rcases coeff_swapVars_mem f e with ⟨e', he'⟩
      rw [he']
      exact hcoeff e'
    have hzero_swap : evalInt (swapVars f) y x = 0 := by
      rw [evalInt_swapVars]
      exact hzero
    have hbd := siegel_bound_of_emsType' hEMS htswap h2gr hcoeff_swap hzero_swap
    rw [totalDegree_swapVars] at hbd
    exact ⟨hbd.2, hbd.1⟩

/-! ### 5. Clause 2 of `NonhyperbolicParamHyp` from `QuantitativeSiegelHyp` -/

/-- Every integer `a : ℤ` with `intAbsLogHeight a ≤ B` satisfies `a.natAbs ≤ 2 ^ (⌈B / log 2⌉₊ + 1)`. -/
private lemma natAbs_le_of_intAbsLogHeight_le {a : ℤ} {B : ℝ} (hB : intAbsLogHeight a ≤ B) :
    a.natAbs ≤ 2 ^ (Nat.ceil (B / Real.log 2) + 1) := by
  have hsz := natAbs_size_le_of_intAbsLogHeight_le hB
  exact le_of_lt ((Nat.size_le).mp hsz)

/-- **Clause 2 of `NonhyperbolicParamHyp` (Qualitative Siegel from Quantitative Siegel)**:
Any absolutely irreducible `g ∈ ℤ[X, Y]` with infinitely many integer zeros is nonhyperbolic. -/
theorem clause2_of_quantitativeSiegelHyp (hSiegel : QuantitativeSiegelHyp)
    (g : IntBivPoly) (hirr : IsAbsIrreducible g) (hinf : HasInfinitelyManyIntZeros g) :
    IsNonhyperbolic g := by
  rcases clause1_dichotomy g hirr with hnon | hhyp
  · exact hnon
  · exfalso
    set H : ℝ := Real.log (max 1 ((maxCoeff2 g : ℕ) : ℝ))
    have hcoeff : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (g.coeff e) ≤ H := by
      intro e
      unfold intAbsLogHeight
      have hle : (g.coeff e).natAbs ≤ maxCoeff2 g := natAbs_coeff_le_maxCoeff2 g e
      have hleR : max (1 : ℝ) ((g.coeff e).natAbs : ℝ) ≤ max 1 ((maxCoeff2 g : ℕ) : ℝ) :=
        max_le_max_left 1 (by exact_mod_cast hle)
      exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hleR
    set B : ℝ := (g.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)
    set M : ℕ := 2 ^ (Nat.ceil (B / Real.log 2) + 1)
    have hsub : { p : ℤ × ℤ | evalInt g p.1 p.2 = 0 } ⊆
        ((Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      intro p hp
      rcases hSiegel g H hhyp hcoeff p.1 p.2 hp with ⟨hx, hy⟩
      have hxM : (p.1.natAbs : ℤ) ≤ (M : ℤ) :=
        Int.ofNat_le.mpr (natAbs_le_of_intAbsLogHeight_le hx)
      have hyM : (p.2.natAbs : ℤ) ≤ (M : ℤ) :=
        Int.ofNat_le.mpr (natAbs_le_of_intAbsLogHeight_le hy)
      rw [← Int.abs_eq_natAbs] at hxM hyM
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp hxM, abs_le.mp hyM⟩
    exact hinf ((Finset.finite_toSet _).subset hsub)

end Smale5
