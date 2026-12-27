/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.HolzerConic
import Smale5.Parametrization.ConicParam
import Smale5.Geometry.RatFuncCurve
import Smale5.Parametrization.Basic

/-! # Lines and conics

The cases of degree at most two give canonical parametrizations without using the
higher-degree adjoint construction.
-/

namespace Smale5

open scoped Classical

private abbrev Qbar2 := AlgebraicNumbers
private abbrev QbarFun2 := RatFunc AlgebraicNumbers

private noncomputable abbrev toRat2 (p : Polynomial Qbar2) : QbarFun2 :=
  algebraMap (Polynomial Qbar2) QbarFun2 p

private noncomputable abbrev ratX : QbarFun2 := toRat2 Polynomial.X

private lemma toRat2_injective : Function.Injective (algebraMap (Polynomial Qbar2) QbarFun2) :=
  IsFractionRing.injective (Polynomial Qbar2) QbarFun2

private lemma toRat2_ne_zero {p : Polynomial Qbar2} (hp : p ≠ 0) : toRat2 p ≠ 0 := by
  intro h
  exact hp (toRat2_injective (h.trans (map_zero (algebraMap (Polynomial Qbar2) QbarFun2)).symm))

private lemma algebraMap_eq_toRat2_C (c : Qbar2) :
    algebraMap Qbar2 QbarFun2 c = toRat2 (Polynomial.C c) := rfl

private lemma transcendental_ratX : Transcendental Qbar2 ratX := by
  intro halg
  rcases halg with ⟨p, hp0, hpeval⟩
  have hmap : ∀ q : Polynomial Qbar2, Polynomial.aeval ratX q = toRat2 q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, hf, hg]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      dsimp only [toRat2]
      rw [map_mul, map_pow, algebraMap_eq_toRat2_C]
  rw [hmap p] at hpeval
  exact hp0 (toRat2_injective (hpeval.trans (map_zero (algebraMap (Polynomial Qbar2) QbarFun2)).symm))

private lemma adjoin_eq_top_of_ratX_mem {S : Set QbarFun2}
    (hX : ratX ∈ IntermediateField.adjoin Qbar2 S) :
    IntermediateField.adjoin Qbar2 S = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hpoly : ∀ p : Polynomial Qbar2, toRat2 p ∈ IntermediateField.adjoin Qbar2 S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      simpa only [map_add] using add_mem hf hg
    | monomial n a =>
      have hC : toRat2 (Polynomial.C a) ∈ IntermediateField.adjoin Qbar2 S :=
        IntermediateField.algebraMap_mem _ a
      have hXn : toRat2 (Polynomial.X ^ n) ∈ IntermediateField.adjoin Qbar2 S := by
        simpa only [map_pow] using pow_mem hX n
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      dsimp only [toRat2]
      rw [map_mul]
      exact mul_mem hC hXn
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hpoly z.num) (hpoly z.denom)

private lemma transcendental_or_of_adjoin_top {x y : QbarFun2}
    (hadj : IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) = ⊤) :
    Transcendental Qbar2 x ∨ Transcendental Qbar2 y := by
  by_contra h
  push Not at h
  rcases h with ⟨hx_nt, hy_nt⟩
  have hx_alg : IsAlgebraic Qbar2 x := not_not.mp hx_nt
  have hy_alg : IsAlgebraic Qbar2 y := not_not.mp hy_nt
  have hx_int : IsIntegral Qbar2 x := hx_alg.isIntegral
  have hy_int : IsIntegral Qbar2 y := hy_alg.isIntegral
  have halg_top : Algebra.IsAlgebraic Qbar2 (IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2)) := by
    apply IntermediateField.isAlgebraic_adjoin
    intro z hz
    rcases hz with rfl | rfl
    · exact hx_int
    · exact hy_int
  have hmem : ratX ∈ IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) := by
    rw [hadj]; trivial
  have hX_alg : IsAlgebraic Qbar2 (⟨ratX, hmem⟩ : IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2)) :=
    halg_top.isAlgebraic _
  exact transcendental_ratX ((IntermediateField.isAlgebraic_iff).mp hX_alg)

private lemma ratFuncPlaceFin_toRat2_le_one (α : Qbar2) (p : Polynomial Qbar2) :
    (ratFuncPlaceFin α).1 (toRat2 p) ≤ 1 := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hval := ratFuncPlaceFin_toRat α p hp
    change (ratFuncPlaceFin α).1 (toRat2 p) = WithZero.exp (-(p.rootMultiplicity α : ℤ)) at hval
    rw [hval]
    change WithZero.exp (-(p.rootMultiplicity α : ℤ)) ≤ WithZero.exp 0
    rw [WithZero.exp_le_exp]
    omega

private lemma ratFuncPlaceFin_div_le_one_of_not_root (α : Qbar2) (p q : Polynomial Qbar2)
    (hq : q ≠ 0) (hnotroot : ¬ q.IsRoot α) :
    (ratFuncPlaceFin α).1 (toRat2 p / toRat2 q) ≤ 1 := by
  rw [map_div₀]
  have hqval : (ratFuncPlaceFin α).1 (toRat2 q) = 1 := by
    have hval := ratFuncPlaceFin_toRat α q hq
    change (ratFuncPlaceFin α).1 (toRat2 q) = WithZero.exp (-(q.rootMultiplicity α : ℤ)) at hval
    rw [hval]
    have hrm : q.rootMultiplicity α = 0 :=
      Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hr => absurd hr hnotroot)
    simp [hrm, WithZero.exp_zero]
  rw [hqval, div_one]
  exact ratFuncPlaceFin_toRat2_le_one α p

private lemma ratFuncPlaceInf_div_le_one_of_deg_le (p q : Polynomial Qbar2)
    (hq : q ≠ 0) (hdeg : p.natDegree ≤ q.natDegree) :
    ratFuncPlaceInf.1 (toRat2 p / toRat2 q) ≤ 1 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [map_div₀]
    have hpv := ratFuncPlaceInf_toRat p hp
    have hqv := ratFuncPlaceInf_toRat q hq
    change ratFuncPlaceInf.1 (toRat2 p) = WithZero.exp (p.natDegree : ℤ) at hpv
    change ratFuncPlaceInf.1 (toRat2 q) = WithZero.exp (q.natDegree : ℤ) at hqv
    rw [hpv, hqv]
    have hne : WithZero.exp (q.natDegree : ℤ) ≠ 0 := WithZero.coe_ne_zero
    rw [div_le_iff₀ (zero_lt_iff.mpr hne), one_mul, WithZero.exp_le_exp]
    exact Int.ofNat_le.mpr hdeg

/-! ### 1. Curve Type for Degree-1 Lines -/

private lemma toAlgClosure_of_totalDegree_le_one {g : IntBivPoly} (hdeg : g.totalDegree ≤ 1) :
    toAlgClosure g =
      MvPolynomial.C ((coeffIJ g 1 0 : ℤ) : Qbar2) * MvPolynomial.X 0 +
      MvPolynomial.C ((coeffIJ g 0 1 : ℤ) : Qbar2) * MvPolynomial.X 1 +
      MvPolynomial.C ((coeffIJ g 0 0 : ℤ) : Qbar2) := by
  have hg2 := eq_quad_of_totalDegree_le_two (le_trans hdeg (by decide))
  have hzero : ∀ i j : ℕ, 1 < i + j → g.coeff (monomialExp i j) = 0 := by
    intro i j hij
    by_contra hne
    have htd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
    simp [monomialExp] at htd
    omega
  rw [hzero 2 0 (by decide), hzero 1 1 (by decide), hzero 0 2 (by decide)] at hg2
  simp only [map_zero, zero_mul, zero_add] at hg2
  conv_lhs => rw [hg2]
  simp [toAlgClosure, map_add, map_mul, MvPolynomial.map_X, coeffIJ]

/-- Every absolutely irreducible degree-1 curve `g ∈ ℤ[X, Y]` with `1 ≤ deg_X g` and `1 ≤ deg_Y g`
has smooth projective model of genus `0` with `r = 1` place at infinity. -/
theorem hasCurveType_line (g : IntBivPoly)
    (hirr : IsAbsIrreducible g)
    (hx_deg : 1 ≤ g.degreeOf 0) (hy_deg : 1 ≤ g.degreeOf 1)
    (hdeg : g.totalDegree ≤ 1) :
    HasCurveType g 0 1 := by
  refine ⟨hirr, QbarFun2, inferInstance, inferInstance, ?_⟩
  set α : Qbar2 := ((coeffIJ g 1 0 : ℤ) : Qbar2)
  set β : Qbar2 := ((coeffIJ g 0 1 : ℤ) : Qbar2)
  set γ : Qbar2 := ((coeffIJ g 0 0 : ℤ) : Qbar2)
  have hα_int : coeffIJ g 1 0 ≠ 0 := by
    intro h0
    have hdeg0 : g.degreeOf 0 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.le_zero]
      apply Finset.sup_le; intro e he
      have htd := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hpos
      have he1 : e 0 = 1 ∧ e 1 = 0 := by omega
      have heeq : e = monomialExp 1 0 := by ext i; fin_cases i <;> simp [monomialExp, he1.1, he1.2]
      rw [heeq] at he
      exact (MvPolynomial.mem_support_iff.mp he) h0
    omega
  have hβ_int : coeffIJ g 0 1 ≠ 0 := by
    intro h0
    have hdeg1 : g.degreeOf 1 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.le_zero]
      apply Finset.sup_le; intro e he
      have htd := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
      by_contra hpos
      have he1 : e 0 = 0 ∧ e 1 = 1 := by omega
      have heeq : e = monomialExp 0 1 := by ext i; fin_cases i <;> simp [monomialExp, he1.1, he1.2]
      rw [heeq] at he
      exact (MvPolynomial.mem_support_iff.mp he) h0
    omega
  have hβ : β ≠ 0 := Int.cast_ne_zero.mpr hβ_int
  let x : QbarFun2 := ratX
  let py : Polynomial Qbar2 := Polynomial.C (-α / β) * Polynomial.X + Polynomial.C (-γ / β)
  let y : QbarFun2 := toRat2 py
  refine ⟨x, y, Or.inl transcendental_ratX, ?_, ?_, functionFieldGenus_ratFunc_zero, ?_⟩
  · apply adjoin_eq_top_of_ratX_mem
    exact IntermediateField.subset_adjoin Qbar2 {x, y} (by simp [x])
  · rw [toAlgClosure_of_totalDegree_le_one hdeg]
    simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, x, y, py, algebraMap_eq_toRat2_C]
    have hpoly : Polynomial.C α * Polynomial.X +
        Polynomial.C β * (Polynomial.C (-α / β) * Polynomial.X + Polynomial.C (-γ / β)) +
        Polynomial.C γ = 0 := by
      ext n
      rcases n with _ | (_ | n)
      · simp [Polynomial.coeff_C]
        field_simp [hβ]; ring
      · simp [Polynomial.coeff_C]
        field_simp [hβ]; ring
      · simp
    have h1 := congrArg (algebraMap (Polynomial Qbar2) QbarFun2) hpoly
    simpa only [map_add, map_mul, map_zero] using h1
  · have hset : { v : CurvePlace QbarFun2 | 1 < v.1 x ∨ 1 < v.1 y } = {ratFuncPlaceInf} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hv
        rcases ratFunc_place_eq_inf_or_fin v with rfl | ⟨a, rfl⟩
        · rfl
        · exfalso
          rcases hv with hx1 | hy1
          · exact not_lt_of_ge (ratFuncPlaceFin_toRat2_le_one a Polynomial.X) hx1
          · exact not_lt_of_ge (ratFuncPlaceFin_toRat2_le_one a py) hy1
      · rintro rfl
        left
        have hinf := ratFuncPlaceInf_ratT
        change ratFuncPlaceInf.1 x = WithZero.exp 1 at hinf
        rw [hinf]
        change WithZero.exp 0 < WithZero.exp 1
        rw [WithZero.exp_lt_exp]
        omega
    rw [hset, Set.encard_singleton]
    rfl

/-! ### 2. Curve Type for Degree-2 Conics -/

/-- Over `ℚ̄`, every nondegenerate affine conic (`hessDet ≠ 0`, `totalDegree = 2`) has a
`ℚ̄`-rational point `(x₀, y₀)` with nonzero gradient `(2 a x₀ + b y₀ + d, b x₀ + 2 c y₀ + e)`. -/
private lemma exists_nonsingular_qbar_point_conic
    {a b c d e f : Qbar2}
    (hquad : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hdet : hessDet a b c d e f ≠ 0) :
    ∃ x₀ y₀ : Qbar2,
      a * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2 + d * x₀ + e * y₀ + f = 0 ∧
      (2 * a * x₀ + b * y₀ + d ≠ 0 ∨ b * x₀ + 2 * c * y₀ + e ≠ 0) := by
  have hex : ∃ x₀ y₀ : Qbar2,
      a * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2 + d * x₀ + e * y₀ + f = 0 := by
    by_cases ha : a ≠ 0
    · let p : Polynomial Qbar2 := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X + Polynomial.C f
      have hp_deg : p.degree ≠ 0 := by
        intro h0
        have hcoeff2 : p.coeff 2 = a := by simp [p]
        have hle : p.natDegree ≤ 0 := Polynomial.natDegree_le_iff_degree_le.mpr (le_of_eq h0)
        have h20 : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        exact ha (hcoeff2.symm.trans h20)
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hp_deg
      refine ⟨x₀, 0, ?_⟩
      simpa [p, Polynomial.IsRoot] using hx₀
    · push Not at ha
      by_cases hc : c ≠ 0
      · let p : Polynomial Qbar2 := Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X + Polynomial.C f
        have hp_deg : p.degree ≠ 0 := by
          intro h0
          have hcoeff2 : p.coeff 2 = c := by simp [p]
          have hle : p.natDegree ≤ 0 := Polynomial.natDegree_le_iff_degree_le.mpr (le_of_eq h0)
          have h20 : p.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact hc (hcoeff2.symm.trans h20)
        obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root p hp_deg
        refine ⟨0, y₀, ?_⟩
        rw [ha]
        simpa [p, Polynomial.IsRoot] using hy₀
      · push Not at hc
        have hb : b ≠ 0 := by rcases hquad with h | h | h <;> tauto
        by_cases hd : d ≠ 0
        · refine ⟨-f / d, 0, ?_⟩
          rw [ha, hc]; field_simp [hd]; ring
        · push Not at hd
          refine ⟨-(e + f) / b, 1, ?_⟩
          rw [ha, hc, hd]; field_simp [hb]; ring
  obtain ⟨x₀, y₀, hxy⟩ := hex
  refine ⟨x₀, y₀, hxy, ?_⟩
  by_contra hgrad
  push Not at hgrad
  rcases hgrad with ⟨hL1, hL2⟩
  apply hdet
  have hd_eq : d = -(2 * a * x₀ + b * y₀) := by linear_combination hL1
  have he_eq : e = -(b * x₀ + 2 * c * y₀) := by linear_combination hL2
  have hf_eq : f = a * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2 := by
    linear_combination hxy - x₀ * hL1 - y₀ * hL2
  unfold hessDet
  rw [hd_eq, he_eq, hf_eq]
  ring

/-- Every absolutely irreducible degree-2 conic `g ∈ ℤ[X, Y]` has smooth projective model of
genus `0` with `r ≤ 2` places at infinity. -/
theorem hasCurveType_conic (g : IntBivPoly)
    (hirr : IsAbsIrreducible g)
    (hdeg : g.totalDegree = 2) :
    ∃ r : ℕ, r ≤ 2 ∧ HasCurveType g 0 r := by
  set aZ := coeffIJ g 2 0
  set bZ := coeffIJ g 1 1
  set cZ := coeffIJ g 0 2
  set dZ := coeffIJ g 1 0
  set eZ := coeffIJ g 0 1
  set fZ := coeffIJ g 0 0
  set a : Qbar2 := (aZ : Qbar2)
  set b : Qbar2 := (bZ : Qbar2)
  set c : Qbar2 := (cZ : Qbar2)
  set d : Qbar2 := (dZ : Qbar2)
  set e : Qbar2 := (eZ : Qbar2)
  set f : Qbar2 := (fZ : Qbar2)
  have hdetZ : hessDet aZ bZ cZ dZ eZ fZ ≠ 0 := hessDet_ne_zero_of_absIrred hdeg hirr
  have hdet : hessDet a b c d e f ≠ 0 := by
    have hcast : hessDet a b c d e f = ((hessDet aZ bZ cZ dZ eZ fZ : ℤ) : Qbar2) := by
      simp [hessDet, a, b, c, d, e, f]
    rw [hcast]
    exact Int.cast_ne_zero.mpr hdetZ
  have hquadZ : aZ ≠ 0 ∨ bZ ≠ 0 ∨ cZ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨ha0, hb0, hc0⟩
    have hle1 : g.totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le; intro m hm
      have htd := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd ⊢
      by_contra hgt
      have hsum2 : m 0 + m 1 = 2 := by omega
      have hcases : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hm' : m = monomialExp 2 0 := by ext i; fin_cases i <;> simp [monomialExp, h0, h1]
        rw [hm'] at hm; exact (MvPolynomial.mem_support_iff.mp hm) ha0
      · have hm' : m = monomialExp 1 1 := by ext i; fin_cases i <;> simp [monomialExp, h0, h1]
        rw [hm'] at hm; exact (MvPolynomial.mem_support_iff.mp hm) hb0
      · have hm' : m = monomialExp 0 2 := by ext i; fin_cases i <;> simp [monomialExp, h0, h1]
        rw [hm'] at hm; exact (MvPolynomial.mem_support_iff.mp hm) hc0
    omega
  have hquad : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
    rcases hquadZ with h | h | h
    · exact Or.inl (Int.cast_ne_zero.mpr h)
    · exact Or.inr (Or.inl (Int.cast_ne_zero.mpr h))
    · exact Or.inr (Or.inr (Int.cast_ne_zero.mpr h))
  obtain ⟨x₀, y₀, hxy0, hgrad⟩ := exists_nonsingular_qbar_point_conic hquad hdet
  set L₁ : Qbar2 := 2 * a * x₀ + b * y₀ + d
  set L₂ : Qbar2 := b * x₀ + 2 * c * y₀ + e
  let Q : Polynomial Qbar2 :=
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a
  let Pu : Polynomial Qbar2 := -(Polynomial.C L₂ * Polynomial.X + Polynomial.C L₁)
  let Px : Polynomial Qbar2 := Polynomial.C x₀ * Q + Pu
  let Py : Polynomial Qbar2 := Polynomial.C y₀ * Q + Polynomial.X * Pu
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc0 : Q.coeff 2 = c := by simp [Q]
    have hb0 : Q.coeff 1 = b := by simp [Q, Polynomial.coeff_C]
    have ha0 : Q.coeff 0 = a := by simp [Q, Polynomial.coeff_C, Polynomial.coeff_X]
    rw [h0, Polynomial.coeff_zero] at hc0 hb0 ha0
    rcases hquad with h | h | h
    · exact h ha0.symm
    · exact h hb0.symm
    · exact h hc0.symm
  have hPu_ne : Pu ≠ 0 := by
    intro h0
    have h1 : Pu.coeff 1 = -L₂ := by simp [Pu, Polynomial.coeff_C]
    have h0' : Pu.coeff 0 = -L₁ := by simp [Pu, Polynomial.coeff_C, Polynomial.coeff_X]
    rw [h0, Polynomial.coeff_zero] at h1 h0'
    rcases hgrad with h | h
    · exact h (neg_eq_zero.mp h0'.symm)
    · exact h (neg_eq_zero.mp h1.symm)
  have hQ_deg : Q.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le c _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le b _) (by simp)
  have hPu_deg : Pu.natDegree ≤ 1 := by
    rw [show Pu = -(Polynomial.C L₂ * Polynomial.X + Polynomial.C L₁) from rfl,
      Polynomial.natDegree_neg]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_C_mul_le L₂ _) (by simp)
  have hPx_deg : Px.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
    exact le_trans (Polynomial.natDegree_C_mul_le x₀ Q) hQ_deg
  have hPy_deg : Py.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le y₀ Q) hQ_deg
    · exact le_trans (Polynomial.natDegree_mul_le) (by simp; omega)
  let x : QbarFun2 := toRat2 Px / toRat2 Q
  let y : QbarFun2 := toRat2 Py / toRat2 Q
  have hx_sub : x - algebraMap Qbar2 QbarFun2 x₀ = toRat2 Pu / toRat2 Q := by
    have hQ0 : toRat2 Q ≠ 0 := toRat2_ne_zero hQ_ne
    have hPx' : toRat2 Px = algebraMap Qbar2 QbarFun2 x₀ * toRat2 Q + toRat2 Pu := by
      simp only [Px, map_add, map_mul, algebraMap_eq_toRat2_C]
    dsimp only [x]
    rw [hPx']
    field_simp [hQ0]
    ring
  have hy_sub : y - algebraMap Qbar2 QbarFun2 y₀ = ratX * (toRat2 Pu / toRat2 Q) := by
    have hQ0 : toRat2 Q ≠ 0 := toRat2_ne_zero hQ_ne
    have hPy' : toRat2 Py = algebraMap Qbar2 QbarFun2 y₀ * toRat2 Q + ratX * toRat2 Pu := by
      simp only [Py, map_add, map_mul, algebraMap_eq_toRat2_C, ratX]
    dsimp only [y]
    rw [hPy']
    field_simp [hQ0]
    ring
  have hadj : IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) = ⊤ := by
    apply adjoin_eq_top_of_ratX_mem
    have hxm : x ∈ IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) :=
      IntermediateField.subset_adjoin Qbar2 {x, y} (by simp)
    have hym : y ∈ IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) :=
      IntermediateField.subset_adjoin Qbar2 {x, y} (by simp)
    have hu_mem : x - algebraMap Qbar2 QbarFun2 x₀ ∈ IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) :=
      sub_mem hxm (IntermediateField.algebraMap_mem _ x₀)
    have hv_mem : y - algebraMap Qbar2 QbarFun2 y₀ ∈ IntermediateField.adjoin Qbar2 ({x, y} : Set QbarFun2) :=
      sub_mem hym (IntermediateField.algebraMap_mem _ y₀)
    have hu_ne : toRat2 Pu / toRat2 Q ≠ 0 :=
      div_ne_zero (toRat2_ne_zero hPu_ne) (toRat2_ne_zero hQ_ne)
    have hdiv : (y - algebraMap Qbar2 QbarFun2 y₀) / (x - algebraMap Qbar2 QbarFun2 x₀) = ratX := by
      rw [hx_sub, hy_sub, mul_div_cancel_right₀ _ hu_ne]
    rw [← hdiv]
    exact div_mem hv_mem hu_mem
  have htrans : Transcendental Qbar2 x ∨ Transcendental Qbar2 y :=
    transcendental_or_of_adjoin_top hadj
  have hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0 := by
    have hg_eq := eq_quad_of_totalDegree_le_two (le_of_eq hdeg)
    have hcast_g : toAlgClosure g =
        MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C c * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C d * MvPolynomial.X 0 +
        MvPolynomial.C e * MvPolynomial.X 1 +
        MvPolynomial.C f := by
      conv_lhs => rw [hg_eq]
      simp [toAlgClosure, map_add, map_mul, map_pow, MvPolynomial.map_X,
        a, b, c, d, e, f, aZ, bZ, cZ, dZ, eZ, fZ, coeffIJ]
    rw [hcast_g]
    set u : QbarFun2 := toRat2 Pu / toRat2 Q
    have hx_eq : x = algebraMap Qbar2 QbarFun2 x₀ + u := by linear_combination hx_sub
    have hy_eq : y = algebraMap Qbar2 QbarFun2 y₀ + ratX * u := by linear_combination hy_sub
    have hQ0 : toRat2 Q ≠ 0 := toRat2_ne_zero hQ_ne
    have hQ_val : toRat2 Q = algebraMap Qbar2 QbarFun2 c * ratX ^ 2 +
        algebraMap Qbar2 QbarFun2 b * ratX + algebraMap Qbar2 QbarFun2 a := by
      simp only [Q, map_add, map_mul, map_pow, algebraMap_eq_toRat2_C, ratX]
    have hPu_val : toRat2 Pu = -(algebraMap Qbar2 QbarFun2 L₂ * ratX +
        algebraMap Qbar2 QbarFun2 L₁) := by
      simp only [Pu, map_neg, map_add, map_mul, algebraMap_eq_toRat2_C, ratX]
    have hxy0' : algebraMap Qbar2 QbarFun2 a * (algebraMap Qbar2 QbarFun2 x₀) ^ 2 +
        algebraMap Qbar2 QbarFun2 b * algebraMap Qbar2 QbarFun2 x₀ * algebraMap Qbar2 QbarFun2 y₀ +
        algebraMap Qbar2 QbarFun2 c * (algebraMap Qbar2 QbarFun2 y₀) ^ 2 +
        algebraMap Qbar2 QbarFun2 d * algebraMap Qbar2 QbarFun2 x₀ +
        algebraMap Qbar2 QbarFun2 e * algebraMap Qbar2 QbarFun2 y₀ +
        algebraMap Qbar2 QbarFun2 f = 0 := by
      simpa [map_add, map_mul, map_pow] using congrArg (algebraMap Qbar2 QbarFun2) hxy0
    have hL1' : algebraMap Qbar2 QbarFun2 L₁ =
        2 * algebraMap Qbar2 QbarFun2 a * algebraMap Qbar2 QbarFun2 x₀ +
        algebraMap Qbar2 QbarFun2 b * algebraMap Qbar2 QbarFun2 y₀ +
        algebraMap Qbar2 QbarFun2 d := by
      simp [L₁, map_add, map_mul, map_ofNat]
    have hL2' : algebraMap Qbar2 QbarFun2 L₂ =
        algebraMap Qbar2 QbarFun2 b * algebraMap Qbar2 QbarFun2 x₀ +
        2 * algebraMap Qbar2 QbarFun2 c * algebraMap Qbar2 QbarFun2 y₀ +
        algebraMap Qbar2 QbarFun2 e := by
      simp [L₂, map_add, map_mul, map_ofNat]
    have hQu : (algebraMap Qbar2 QbarFun2 c * ratX ^ 2 +
        algebraMap Qbar2 QbarFun2 b * ratX + algebraMap Qbar2 QbarFun2 a) * u +
        (algebraMap Qbar2 QbarFun2 L₂ * ratX + algebraMap Qbar2 QbarFun2 L₁) = 0 := by
      dsimp only [u]
      rw [← hQ_val, hPu_val]
      field_simp [hQ0]
      ring
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, hx_eq, hy_eq]
    linear_combination hxy0' + u * hQu - u * hL1' - (ratX * u) * hL2'
  let P : Set (CurvePlace QbarFun2) := { v : CurvePlace QbarFun2 | 1 < v.1 x ∨ 1 < v.1 y }
  have hP_sub : ∃ S : Finset (CurvePlace QbarFun2), S.card ≤ 2 ∧ P ⊆ (S : Set (CurvePlace QbarFun2)) := by
    by_cases hQ2 : Q.natDegree = 2
    · refine ⟨Q.roots.toFinset.image ratFuncPlaceFin, ?_, ?_⟩
      · calc (Q.roots.toFinset.image ratFuncPlaceFin).card
            ≤ Q.roots.toFinset.card := Finset.card_image_le
          _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
          _ ≤ Q.natDegree := Polynomial.card_roots' Q
          _ = 2 := hQ2
      · intro v hv
        rcases ratFunc_place_eq_inf_or_fin v with rfl | ⟨α, rfl⟩
        · exfalso
          rcases hv with hx1 | hy1
          · exact not_lt_of_ge (ratFuncPlaceInf_div_le_one_of_deg_le Px Q hQ_ne (by omega)) hx1
          · exact not_lt_of_ge (ratFuncPlaceInf_div_le_one_of_deg_le Py Q hQ_ne (by omega)) hy1
        · rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨α, ?_, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
          by_contra hnr
          rcases hv with hx1 | hy1
          · exact not_lt_of_ge (ratFuncPlaceFin_div_le_one_of_not_root α Px Q hQ_ne hnr) hx1
          · exact not_lt_of_ge (ratFuncPlaceFin_div_le_one_of_not_root α Py Q hQ_ne hnr) hy1
    · have hQ1 : Q.natDegree ≤ 1 := by omega
      refine ⟨insert ratFuncPlaceInf (Q.roots.toFinset.image ratFuncPlaceFin), ?_, ?_⟩
      · calc (insert ratFuncPlaceInf (Q.roots.toFinset.image ratFuncPlaceFin)).card
            ≤ (Q.roots.toFinset.image ratFuncPlaceFin).card + 1 := Finset.card_insert_le _ _
          _ ≤ Q.roots.toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ Q.roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le Q.roots) 1
          _ ≤ Q.natDegree + 1 := Nat.add_le_add_right (Polynomial.card_roots' Q) 1
          _ ≤ 2 := by omega
      · intro v hv
        rcases ratFunc_place_eq_inf_or_fin v with rfl | ⟨α, rfl⟩
        · rw [Finset.mem_coe]; exact Finset.mem_insert_self _ _
        · rw [Finset.mem_coe, Finset.mem_insert]
          right
          rw [Finset.mem_image]
          refine ⟨α, ?_, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
          by_contra hnr
          rcases hv with hx1 | hy1
          · exact not_lt_of_ge (ratFuncPlaceFin_div_le_one_of_not_root α Px Q hQ_ne hnr) hx1
          · exact not_lt_of_ge (ratFuncPlaceFin_div_le_one_of_not_root α Py Q hQ_ne hnr) hy1
  obtain ⟨S, hScard, hPsub⟩ := hP_sub
  have hPfin : P.Finite := S.finite_toSet.subset hPsub
  refine ⟨hPfin.toFinset.card, ?_, hirr, QbarFun2, inferInstance, inferInstance,
    x, y, htrans, hadj, hon, functionFieldGenus_ratFunc_zero, ?_⟩
  · calc hPfin.toFinset.card
        ≤ S.card := Finset.card_le_card (fun v hv => hPsub (hPfin.mem_toFinset.mp hv))
      _ ≤ 2 := hScard
  · exact hPfin.encard_eq_coe_toFinset_card

/-! ### 3. `IsNonhyperbolic` and `NonhyperbolicParamHyp` for Degree `≤ 2` -/

/-- Every absolutely irreducible `g ∈ ℤ[X, Y]` of total degree `≤ 2` genuinely depending on both
variables is unconditionally nonhyperbolic (`2g + r ≤ 2`). -/
theorem isNonhyperbolic_of_deg_le_two (g : IntBivPoly)
    (hirr : IsAbsIrreducible g)
    (hx_deg : 1 ≤ g.degreeOf 0) (hy_deg : 1 ≤ g.degreeOf 1)
    (hdeg : g.totalDegree ≤ 2) :
    IsNonhyperbolic g := by
  by_cases h1 : g.totalDegree ≤ 1
  · exact ⟨0, 1, hasCurveType_line g hirr hx_deg hy_deg h1, by omega⟩
  · have h2 : g.totalDegree = 2 := by omega
    obtain ⟨r, hr, hct⟩ := hasCurveType_conic g hirr h2
    exact ⟨0, r, hct, by omega⟩

/-- **Lemma 4 for All Degree `≤ 2` Curves**:
Every absolutely irreducible `g ∈ ℤ[X, Y]` with `totalDegree g ≤ 2`, `1 ≤ deg_X g`, `1 ≤ deg_Y g`,
and an integer zero admits a `CanonicalParam g` of linear bit-size
`≤ 600 * ((encodeDense g).length + 1)` covering every integer zero of `g`. -/
theorem canonicalParam_of_deg_le_two (g : IntBivPoly)
    (hirr : IsAbsIrreducible g)
    (hx_deg : 1 ≤ g.degreeOf 0) (hy_deg : 1 ≤ g.degreeOf 1)
    (hdeg : g.totalDegree ≤ 2)
    (hzero : ∃ x₀ y₀ : ℤ, evalInt g x₀ y₀ = 0) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ 600 * ((encodeDense g).length + 1) ∧
      ∀ x y : ℤ, evalInt g x y = 0 →
        ∃ u v : ℤ, IsCoprime u v ∧
          evalInt cp.C u v ≠ 0 ∧
          evalInt cp.C u v ∣ evalInt cp.A u v ∧
          evalInt cp.C u v ∣ evalInt cp.B u v ∧
          x = evalInt cp.A u v / evalInt cp.C u v ∧
          y = evalInt cp.B u v / evalInt cp.C u v := by
  have hms := maxCoeff2_size_le_encodeDense_length g
  by_cases h1 : g.totalDegree ≤ 1
  · obtain ⟨cp, hbits, hcov⟩ := canonicalParam_of_line g h1 hx_deg hy_deg hzero
    exact ⟨cp, by omega, hcov⟩
  · have h2 : g.totalDegree = 2 := by omega
    obtain ⟨cp, hbits, hcov⟩ := canonicalParam_of_conic g h2 hirr hzero
    exact ⟨cp, by omega, hcov⟩

/-- **`NonhyperbolicParamHyp` for Degree `≤ 2`**:
Discharges all three clauses of `NonhyperbolicParamHyp` unconditionally (with constants
`Cp = 600`, `Dp = 1`) for every absolutely irreducible `g ∈ ℤ[X, Y]` of total degree `≤ 2`
genuinely depending on both variables. -/
theorem unconditional_nonhyperbolicParam_deg_le_two :
    ∀ g : IntBivPoly,
      IsAbsIrreducible g →
      1 ≤ g.degreeOf 0 →
      1 ≤ g.degreeOf 1 →
      g.totalDegree ≤ 2 →
      (IsNonhyperbolic g ∨ IsHyperbolic g) ∧
      (HasInfinitelyManyIntZeros g → IsNonhyperbolic g) ∧
      (IsNonhyperbolic g →
        (∃ x₀ y₀ : ℤ, IsNonsingularIntZero g x₀ y₀) →
        ∃ cp : CanonicalParam g,
          cp.bitSize ≤ 600 * ((encodeDense g).length + 1) ^ 1 ∧
          ∀ x y : ℤ, IsNonsingularIntZero g x y →
            ∃ u v : ℤ, IsCoprime u v ∧
              evalInt cp.C u v ≠ 0 ∧
              evalInt cp.C u v ∣ evalInt cp.A u v ∧
              evalInt cp.C u v ∣ evalInt cp.B u v ∧
              x = evalInt cp.A u v / evalInt cp.C u v ∧
              y = evalInt cp.B u v / evalInt cp.C u v) := by
  intro g hirr hx_deg hy_deg hdeg
  have hnh : IsNonhyperbolic g := isNonhyperbolic_of_deg_le_two g hirr hx_deg hy_deg hdeg
  refine ⟨Or.inl hnh, fun _ => hnh, fun _ ⟨x₀, y₀, hns⟩ => ?_⟩
  obtain ⟨cp, hbits, hcov⟩ :=
    canonicalParam_of_deg_le_two g hirr hx_deg hy_deg hdeg ⟨x₀, y₀, hns.1⟩
  exact ⟨cp, by simpa using hbits, fun x y hxy => hcov x y hxy.1⟩

end Smale5
