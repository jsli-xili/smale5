/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.GenusZeroRatFunc
import Smale5.Parametrization.ParamBasepointAndSurj

/-! # Poles under birational maps

The induced isomorphism of function fields preserves the places at which either
coordinate has a pole.
-/

namespace Smale5

open Polynomial MvPolynomial

private abbrev QbarB := AlgebraicNumbers
private abbrev QbarFunB := RatFunc AlgebraicNumbers

/-! ### 1. Bivariate Equivalence `ℚ̄[X, Y] ≃ₐ[ℚ̄] (ℚ̄[X])[Y]` and Gauss's Lemma over `ℚ̄[X]` -/

/-- `ℚ̄[X₀, X₁] ≃ₐ[ℚ̄] (ℚ̄[X₁])[X₀]`, viewing `X₀` as the outer variable and `X₁` as the inner. -/
noncomputable def bivEquivQbar :
    MvPolynomial (Fin 2) QbarB ≃ₐ[QbarB] Polynomial (Polynomial QbarB) :=
  (MvPolynomial.finSuccEquiv QbarB 1).trans
    (Polynomial.mapAlgEquiv
      ((MvPolynomial.finSuccEquiv QbarB 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv QbarB (Fin 0)))))

lemma bivEquivQbar_X0 : bivEquivQbar (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivEquivQbar, MvPolynomial.finSuccEquiv_X_zero]

lemma bivEquivQbar_X1 : bivEquivQbar (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  rw [h1, bivEquivQbar, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ]
  simp [MvPolynomial.finSuccEquiv_X_zero]

lemma bivEquivQbar_C (r : QbarB) :
    bivEquivQbar (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  simpa using bivEquivQbar.commutes r

lemma natDegree_bivEquivQbar (f : MvPolynomial (Fin 2) QbarB) :
    (bivEquivQbar f).natDegree = f.degreeOf 0 := by
  simp only [bivEquivQbar, AlgEquiv.trans_apply, Polynomial.coe_mapAlgEquiv]
  rw [Polynomial.natDegree_map_eq_of_injective, MvPolynomial.natDegree_finSuccEquiv]
  exact ((MvPolynomial.finSuccEquiv QbarB 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv QbarB (Fin 0)))).injective

lemma eval₂_bivEquivQbar {Ω : Type*} [Field Ω] [Algebra QbarB Ω]
    (f : MvPolynomial (Fin 2) QbarB) (x y : Ω) :
    Polynomial.eval₂ (Polynomial.aeval y).toRingHom x (bivEquivQbar f) =
      MvPolynomial.aeval ![x, y] f := by
  have hhom :
      (Polynomial.eval₂RingHom (Polynomial.aeval y).toRingHom x).comp bivEquivQbar.toRingHom =
        (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [bivEquivQbar_C]
    · intro i
      fin_cases i
      · simp [bivEquivQbar_X0]
      · simp [bivEquivQbar_X1]
  exact RingHom.congr_fun hhom f

lemma degreeOf_toAlgClosure (g : IntBivPoly) (i : Fin 2) :
    (toAlgClosure g).degreeOf i = g.degreeOf i := by
  unfold toAlgClosure
  have hinj : Function.Injective (Int.castRingHom QbarB) := Int.cast_injective
  simp only [MvPolynomial.degreeOf_eq_sup]
  congr 1
  ext e
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
  constructor
  · intro h0 h1; apply h0; rw [h1, map_zero]
  · intro h0 h1; apply h0; exact hinj (by simpa using h1)

/-- Clear denominators of a polynomial `P ∈ (RatFunc ℚ̄)[Y]`: there exist `d ∈ ℚ̄[X]` (`d ≠ 0`)
and `Q ∈ (ℚ̄[X])[Y]` such that `Q.map ι = C (ι d) * P`. -/
private lemma clear_denom_ratFunc_poly (P : Polynomial QbarFunB) :
    ∃ (d : Polynomial QbarB) (Q : Polynomial (Polynomial QbarB)),
      d ≠ 0 ∧
      Q.map (algebraMap (Polynomial QbarB) QbarFunB) =
        Polynomial.C (algebraMap (Polynomial QbarB) QbarFunB d) * P := by
  let ι := algebraMap (Polynomial QbarB) QbarFunB
  let d : Polynomial QbarB := ∏ i ∈ P.support, (P.coeff i).denom
  have hd_ne : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact RatFunc.denom_ne_zero (P.coeff i)
  let Q : Polynomial (Polynomial QbarB) :=
    ∑ i ∈ P.support, Polynomial.monomial i
      ((P.coeff i).num * ∏ j ∈ P.support.erase i, (P.coeff j).denom)
  refine ⟨d, Q, hd_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ι (Q.coeff k) = ι d * P.coeff k
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
      have hd_split : d = (P.coeff k).denom * ∏ j ∈ P.support.erase k, (P.coeff j).denom :=
        (Finset.mul_prod_erase P.support (fun j => (P.coeff j).denom) hk).symm
      have hdenom_ne : ι (P.coeff k).denom ≠ 0 :=
        (map_ne_zero_iff ι (RatFunc.algebraMap_injective QbarB)).mpr (RatFunc.denom_ne_zero (P.coeff k))
      rw [hd_split, map_mul, map_mul]
      have hmul : ι (P.coeff k).denom * P.coeff k = ι (P.coeff k).num := by
        calc ι (P.coeff k).denom * P.coeff k
            = ι (P.coeff k).denom * (ι (P.coeff k).num / ι (P.coeff k).denom) := by
              rw [RatFunc.num_div_denom]
          _ = ι (P.coeff k).num := mul_div_cancel₀ _ hdenom_ne
      calc ι (P.coeff k).num * ι (∏ j ∈ P.support.erase k, (P.coeff j).denom)
          = (ι (P.coeff k).denom * P.coeff k) * ι (∏ j ∈ P.support.erase k, (P.coeff j).denom) := by rw [hmul]
        _ = ι (P.coeff k).denom * ι (∏ j ∈ P.support.erase k, (P.coeff j).denom) * P.coeff k := by ring
    · intro i _ hne; exact ite_eq_right hne
    · intro hnot; exact False.elim (hnot hk)
  · have hPk : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hPk, mul_zero]
    have hsum0 : ∑ i ∈ P.support, (if i = k then (P.coeff i).num * ∏ j ∈ P.support.erase i, (P.coeff j).denom else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (fun (heq : i = k) => hk (heq ▸ hi))
    rw [hsum0, map_zero]

/-- Gauss's Lemma over `ℚ̄[X]`: if `G ∈ (ℚ̄[X])[Y]` is primitive and divides `H` in `(RatFunc ℚ̄)[Y]`,
then `G` divides `H` in `(ℚ̄[X])[Y]`. -/
private lemma poly_dvd_of_prim_map_dvd {G H : Polynomial (Polynomial QbarB)}
    (hG : G.IsPrimitive)
    (hdvd : G.map (algebraMap (Polynomial QbarB) QbarFunB) ∣
      H.map (algebraMap (Polynomial QbarB) QbarFunB)) :
    G ∣ H := by
  classical
  let ι := algebraMap (Polynomial QbarB) QbarFunB
  have hinj : Function.Injective ι := RatFunc.algebraMap_injective QbarB
  rcases hdvd with ⟨QK, hQK⟩
  obtain ⟨d, Q0, hd_ne, hQ0⟩ := clear_denom_ratFunc_poly QK
  by_cases hQ0_zero : Q0 = 0
  · have hQK0 : QK = 0 := by
      rw [hQ0_zero, Polynomial.map_zero] at hQ0
      have hd_rat : Polynomial.C (ι d) ≠ 0 :=
        Polynomial.C_ne_zero.mpr ((map_ne_zero_iff ι hinj).mpr hd_ne)
      exact (mul_eq_zero.mp hQ0.symm).resolve_left hd_rat
    rw [hQK0, mul_zero] at hQK
    have hH0 : H = 0 := (Polynomial.map_eq_zero_iff hinj).mp hQK
    rw [hH0]; exact dvd_zero G
  · have heq_map : (Polynomial.C d * H).map ι = (G * Q0).map ι := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hQ0, hQK]
      ring
    have heq : Polynomial.C d * H = G * Q0 := Polynomial.map_injective ι hinj heq_map
    have hQ0_fac : Q0 = Polynomial.C Q0.content * Q0.primPart :=
      Q0.eq_C_content_mul_primPart
    have hprim_prod : (G * Q0.primPart).IsPrimitive :=
      hG.mul (Polynomial.isPrimitive_primPart Q0)
    have heq2 : Polynomial.C d * H = Polynomial.C Q0.content * (G * Q0.primPart) := by
      calc Polynomial.C d * H = G * Q0 := heq
        _ = G * (Polynomial.C Q0.content * Q0.primPart) := by conv_lhs => rw [hQ0_fac]
        _ = Polynomial.C Q0.content * (G * Q0.primPart) := by ring
    have hc1 : (Polynomial.C d * H).content = normalize d * H.content :=
      Polynomial.content_C_mul d H
    have hc2 : (Polynomial.C Q0.content * (G * Q0.primPart)).content = normalize Q0.content := by
      rw [Polynomial.content_C_mul, hprim_prod.content_eq_one, mul_one]
    have hcont_eq : normalize d * H.content = normalize Q0.content := by
      rw [← hc1, heq2, hc2]
    have hd_dvd : d ∣ Q0.content := by
      have h1 : normalize d ∣ normalize Q0.content := ⟨H.content, hcont_eq.symm⟩
      exact (associated_normalize Q0.content).dvd_iff_dvd_right.mpr
        ((associated_normalize d).dvd_iff_dvd_left.mpr h1)
    rcases hd_dvd with ⟨k, hk⟩
    have heq3 : Polynomial.C d * H = Polynomial.C d * (Polynomial.C k * (G * Q0.primPart)) := by
      rw [heq2, hk, Polynomial.C_mul]; ring
    have hH_eq : H = Polynomial.C k * (G * Q0.primPart) :=
      mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_ne) heq3
    exact ⟨Polynomial.C k * Q0.primPart, by rw [hH_eq]; ring⟩

/-- Core kernel lemma when the second coordinate `y` is transcendental over `ℚ̄`. -/
private lemma dvd_of_aeval_eq_zero_of_transcendental_snd
    {G_mv H_mv : MvPolynomial (Fin 2) QbarB}
    (hGirr_mv : Irreducible G_mv) (hdeg0 : 1 ≤ G_mv.degreeOf 0)
    {Ω : Type*} [Field Ω] [Algebra QbarB Ω] {x y : Ω}
    (hy : Transcendental QbarB y)
    (hG0 : MvPolynomial.aeval ![x, y] G_mv = 0)
    (hH0 : MvPolynomial.aeval ![x, y] H_mv = 0) :
    G_mv ∣ H_mv := by
  let ι := algebraMap (Polynomial QbarB) QbarFunB
  have hinj : Function.Injective ι := RatFunc.algebraMap_injective QbarB
  set G := bivEquivQbar G_mv
  set H := bivEquivQbar H_mv
  have hGirr : Irreducible G := (MulEquiv.irreducible_iff bivEquivQbar.toMulEquiv).mpr hGirr_mv
  have hGdeg : G.natDegree ≠ 0 := by
    rw [natDegree_bivEquivQbar]; omega
  have hGprim : G.IsPrimitive := hGirr.isPrimitive hGdeg
  have hGK_irr : Irreducible (G.map ι) :=
    hGprim.irreducible_iff_irreducible_map_fraction_map.mp hGirr
  by_cases hdvdK : G.map ι ∣ H.map ι
  · have hGH : G ∣ H := poly_dvd_of_prim_map_dvd hGprim hdvdK
    rcases hGH with ⟨Q, hQ⟩
    refine ⟨bivEquivQbar.symm Q, ?_⟩
    apply bivEquivQbar.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    exact hQ
  · exfalso
    have hcop : IsCoprime (G.map ι) (H.map ι) := hGK_irr.coprime_iff_not_dvd.mpr hdvdK
    rcases hcop with ⟨uK, vK, huv⟩
    obtain ⟨d₁, U₁, hd₁, hU₁⟩ := clear_denom_ratFunc_poly uK
    obtain ⟨d₂, V₂, hd₂, hV₂⟩ := clear_denom_ratFunc_poly vK
    let d := d₁ * d₂
    have hd_ne : d ≠ 0 := mul_ne_zero hd₁ hd₂
    let U := Polynomial.C d₂ * U₁
    let V := Polynomial.C d₁ * V₂
    have hU₁' : U₁.map ι = Polynomial.C (ι d₁) * uK := hU₁
    have hV₂' : V₂.map ι = Polynomial.C (ι d₂) * vK := hV₂
    have hcomb_map : (U * G + V * H).map ι = (Polynomial.C d).map ι := by
      simp only [U, V, d, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU₁', hV₂', map_mul]
      calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * uK) * G.map ι +
              Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * vK) * H.map ι
          = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (uK * G.map ι + vK * H.map ι) := by ring
        _ = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * 1 := by rw [huv]
        _ = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) := by rw [mul_one]
    have hcomb : U * G + V * H = Polynomial.C d :=
      Polynomial.map_injective ι hinj hcomb_map
    have hGev : Polynomial.eval₂ (Polynomial.aeval y).toRingHom x G = 0 := by
      rw [eval₂_bivEquivQbar]; exact hG0
    have hHev : Polynomial.eval₂ (Polynomial.aeval y).toRingHom x H = 0 := by
      rw [eval₂_bivEquivQbar]; exact hH0
    have hev := congrArg (Polynomial.eval₂ (Polynomial.aeval y).toRingHom x) hcomb
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hGev, hHev, mul_zero, add_zero] at hev
    exact hy ⟨d, hd_ne, hev.symm⟩

/-- Coordinate swap `ℚ̄[X₀, X₁] ≃ₐ[ℚ̄] ℚ̄[X₀, X₁]`. -/
noncomputable def swapEquivQbar :
    MvPolynomial (Fin 2) QbarB ≃ₐ[QbarB] MvPolynomial (Fin 2) QbarB :=
  MvPolynomial.renameEquiv QbarB (Equiv.swap (0 : Fin 2) 1)

private lemma aeval_swapEquivQbar {Ω : Type*} [Field Ω] [Algebra QbarB Ω]
    (f : MvPolynomial (Fin 2) QbarB) (x y : Ω) :
    MvPolynomial.aeval ![y, x] (swapEquivQbar f) = MvPolynomial.aeval ![x, y] f := by
  have hhom :
      (MvPolynomial.aeval ![y, x] : MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω).toRingHom.comp
        swapEquivQbar.toRingHom =
      (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [swapEquivQbar]
    · intro i; fin_cases i <;> simp [swapEquivQbar]
  exact RingHom.congr_fun hhom f

private lemma degreeOf_zero_swapEquivQbar (f : MvPolynomial (Fin 2) QbarB) :
    (swapEquivQbar f).degreeOf 0 = f.degreeOf 1 := by
  change (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 = f.degreeOf 1
  have h01 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := Equiv.swap_apply_right 0 1
  rw [← h01]
  exact MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1

/-- **Kernel of Generic Evaluation on an Absolutely Irreducible Curve**:
If `g ∈ ℤ[X, Y]` is absolutely irreducible with `deg_X g ≥ 1` and `deg_Y g ≥ 1`, and `(x, y)` in
a field extension `Ω / ℚ̄` satisfies `g(x, y) = 0` with at least one of `x, y` transcendental over
`ℚ̄`, then `ker(MvPolynomial.aeval ![x, y]) = Ideal.span {toAlgClosure g}`. -/
theorem ker_aeval_eq_span_of_isAbsIrreducible {g : IntBivPoly}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    {Ω : Type*} [Field Ω] [Algebra QbarB Ω] {x y : Ω}
    (htrans : Transcendental QbarB x ∨ Transcendental QbarB y)
    (hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    RingHom.ker (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω).toRingHom =
      Ideal.span {toAlgClosure g} := by
  apply le_antisymm
  · intro h hh
    rw [RingHom.mem_ker] at hh
    rw [Ideal.mem_span_singleton]
    rcases htrans with hx | hy
    · have hswap_irr : Irreducible (swapEquivQbar (toAlgClosure g)) :=
        (MulEquiv.irreducible_iff swapEquivQbar.toMulEquiv).mpr hg
      have hswap_deg0 : 1 ≤ (swapEquivQbar (toAlgClosure g)).degreeOf 0 := by
        rw [degreeOf_zero_swapEquivQbar, degreeOf_toAlgClosure]; exact hdegY
      have hG0' : MvPolynomial.aeval ![y, x] (swapEquivQbar (toAlgClosure g)) = 0 := by
        rw [aeval_swapEquivQbar]; exact hon
      have hH0' : MvPolynomial.aeval ![y, x] (swapEquivQbar h) = 0 := by
        rw [aeval_swapEquivQbar]; exact hh
      have hdvd' : swapEquivQbar (toAlgClosure g) ∣ swapEquivQbar h :=
        dvd_of_aeval_eq_zero_of_transcendental_snd hswap_irr hswap_deg0 hx hG0' hH0'
      rcases hdvd' with ⟨q, hq⟩
      refine ⟨swapEquivQbar.symm q, ?_⟩
      apply swapEquivQbar.injective
      rw [map_mul, AlgEquiv.apply_symm_apply]
      exact hq
    · have hdeg0 : 1 ≤ (toAlgClosure g).degreeOf 0 := by
        rw [degreeOf_toAlgClosure]; exact hdegX
      exact dvd_of_aeval_eq_zero_of_transcendental_snd hg hdeg0 hy hon hh
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hon

/-! ### 2. Birational Function-Field Isomorphism and Pole-Count Invariance -/

/-- The quotient ring `ℚ̄[X, Y] / (g)` embedded into `Ω` via `aeval ![x, y]` generates `Ω` as its
fraction field whenever `IntermediateField.adjoin ℚ̄ {x, y} = ⊤`. -/
private lemma exists_div_of_adjoin_pair_eq_top {g : IntBivPoly}
    {Ω : Type*} [Field Ω] [Algebra QbarB Ω] {x y : Ω}
    (hadj : IntermediateField.adjoin QbarB ({x, y} : Set Ω) = ⊤)
    (ι : (MvPolynomial (Fin 2) QbarB ⧸ Ideal.span {toAlgClosure g}) →ₐ[QbarB] Ω)
    (hιX : ι (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = x)
    (hιY : ι (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = y) :
    ∀ z : Ω, ∃ a b : MvPolynomial (Fin 2) QbarB ⧸ Ideal.span {toAlgClosure g},
      b ≠ 0 ∧ ι b ≠ 0 ∧ z = ι a / ι b := by
  let R := MvPolynomial (Fin 2) QbarB ⧸ Ideal.span {toAlgClosure g}
  have h10 : (1 : R) ≠ 0 := fun h => (one_ne_zero : (1 : Ω) ≠ 0) (by simpa [map_one, map_zero] using congrArg ι h)
  have : Nontrivial R := ⟨⟨1, 0, h10⟩⟩
  let F : IntermediateField QbarB Ω :=
    { carrier := { z : Ω | ∃ a b : R, b ≠ 0 ∧ ι b ≠ 0 ∧ z = ι a / ι b }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, hιb₁, rfl⟩ ⟨a₂, b₂, hb₂, hιb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_, ?_⟩
        · intro h0; have := congrArg ι h0; rw [map_mul, map_zero] at this
          exact mul_ne_zero hιb₁ hιb₂ this
        · rw [map_mul]; exact mul_ne_zero hιb₁ hιb₂
        · rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, hιb₁, rfl⟩ ⟨a₂, b₂, hb₂, hιb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_, ?_⟩
        · intro h0; have := congrArg ι h0; rw [map_mul, map_zero] at this
          exact mul_ne_zero hιb₁ hιb₂ this
        · rw [map_mul]; exact mul_ne_zero hιb₁ hιb₂
        · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hιb₁ hιb₂]; ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
      inv_mem' := by
        rintro z ⟨a, b, hb, hιb, rfl⟩
        by_cases ha : ι a = 0
        · refine ⟨0, 1, one_ne_zero, by simp, ?_⟩
          rw [ha, zero_div, inv_zero, map_zero, map_one, zero_div]
        · refine ⟨b, a, fun h0 => ha (by rw [h0, map_zero]), ha, ?_⟩
          rw [inv_div]
      algebraMap_mem' := fun r => ⟨algebraMap QbarB R r, 1, one_ne_zero, by simp, by
        rw [AlgHom.commutes, map_one, div_one]⟩ }
  have hle : IntermediateField.adjoin QbarB ({x, y} : Set Ω) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 0), 1, one_ne_zero, by simp, by
        rw [hιX, map_one, div_one]⟩
    · exact ⟨Ideal.Quotient.mk _ (MvPolynomial.X 1), 1, one_ne_zero, by simp, by
        rw [hιY, map_one, div_one]⟩
  intro z
  have hz : z ∈ IntermediateField.adjoin QbarB ({x, y} : Set Ω) := hadj.symm ▸ trivial
  exact hle hz

/-- **Birational Function-Field Isomorphism**:
Any two birational parametrizations `(x₁, y₁)` in `Ω₁` and `(x₂, y₂)` in `Ω₂` of an absolutely
irreducible curve `g` (`deg_X g ≥ 1`, `deg_Y g ≥ 1`) are intertwined by a `ℚ̄`-algebra isomorphism
`e : Ω₁ ≃ₐ[ℚ̄] Ω₂` sending `x₁ ↦ x₂` and `y₁ ↦ y₂`. -/
theorem algEquiv_of_birational_param {g : IntBivPoly}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    {Ω₁ Ω₂ : Type*} [Field Ω₁] [Algebra QbarB Ω₁] [Field Ω₂] [Algebra QbarB Ω₂]
    {x₁ y₁ : Ω₁} {x₂ y₂ : Ω₂}
    (htrans₁ : Transcendental QbarB x₁ ∨ Transcendental QbarB y₁)
    (hadj₁ : IntermediateField.adjoin QbarB ({x₁, y₁} : Set Ω₁) = ⊤)
    (hon₁ : MvPolynomial.aeval ![x₁, y₁] (toAlgClosure g) = 0)
    (htrans₂ : Transcendental QbarB x₂ ∨ Transcendental QbarB y₂)
    (hadj₂ : IntermediateField.adjoin QbarB ({x₂, y₂} : Set Ω₂) = ⊤)
    (hon₂ : MvPolynomial.aeval ![x₂, y₂] (toAlgClosure g) = 0) :
    ∃ e : Ω₁ ≃ₐ[QbarB] Ω₂, e x₁ = x₂ ∧ e y₁ = y₂ := by
  let I : Ideal (MvPolynomial (Fin 2) QbarB) := Ideal.span {toAlgClosure g}
  let R := MvPolynomial (Fin 2) QbarB ⧸ I
  have hker₁ : RingHom.ker (MvPolynomial.aeval ![x₁, y₁] :
      MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω₁).toRingHom = I :=
    ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans₁ hon₁
  have hker₂ : RingHom.ker (MvPolynomial.aeval ![x₂, y₂] :
      MvPolynomial (Fin 2) QbarB →ₐ[QbarB] Ω₂).toRingHom = I :=
    ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans₂ hon₂
  let ι₁ : R →ₐ[QbarB] Ω₁ :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval ![x₁, y₁]) (fun a ha => by
      rw [← hker₁, RingHom.mem_ker] at ha; exact ha)
  let ι₂ : R →ₐ[QbarB] Ω₂ :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval ![x₂, y₂]) (fun a ha => by
      rw [← hker₂, RingHom.mem_ker] at ha; exact ha)
  have hι₁_inj : Function.Injective ι₁ := by
    intro a b hab
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    rw [← hker₁, RingHom.mem_ker, map_sub]
    change ι₁ (Ideal.Quotient.mk I a') - ι₁ (Ideal.Quotient.mk I b') = 0
    exact sub_eq_zero.mpr hab
  have hι₂_inj : Function.Injective ι₂ := by
    intro a b hab
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    rw [← hker₂, RingHom.mem_ker, map_sub]
    change ι₂ (Ideal.Quotient.mk I a') - ι₂ (Ideal.Quotient.mk I b') = 0
    exact sub_eq_zero.mpr hab
  have hι₁X : ι₁ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = x₁ := by
    change MvPolynomial.aeval ![x₁, y₁] (MvPolynomial.X 0) = x₁; simp
  have hι₁Y : ι₁ (Ideal.Quotient.mk I (MvPolynomial.X 1)) = y₁ := by
    change MvPolynomial.aeval ![x₁, y₁] (MvPolynomial.X 1) = y₁; simp
  have hι₂X : ι₂ (Ideal.Quotient.mk I (MvPolynomial.X 0)) = x₂ := by
    change MvPolynomial.aeval ![x₂, y₂] (MvPolynomial.X 0) = x₂; simp
  have hι₂Y : ι₂ (Ideal.Quotient.mk I (MvPolynomial.X 1)) = y₂ := by
    change MvPolynomial.aeval ![x₂, y₂] (MvPolynomial.X 1) = y₂; simp
  have : Nontrivial R := ⟨⟨1, 0, fun h => (one_ne_zero : (1 : Ω₁) ≠ 0) (by simpa [map_one, map_zero] using congrArg ι₁ h)⟩⟩
  have hdiv₁ := exists_div_of_adjoin_pair_eq_top hadj₁ ι₁ hι₁X hι₁Y
  have hdiv₂ := exists_div_of_adjoin_pair_eq_top hadj₂ ι₂ hι₂X hι₂Y
  -- Define `f₁₂ : Ω₁ → Ω₂` by `ι₁ a / ι₁ b ↦ ι₂ a / ι₂ b` using `Classical.choose`.
  have hwd₁₂ : ∀ a₁ b₁ a₂ b₂ : R, b₁ ≠ 0 → b₂ ≠ 0 →
      ι₁ a₁ / ι₁ b₁ = ι₁ a₂ / ι₁ b₂ → ι₂ a₁ / ι₂ b₁ = ι₂ a₂ / ι₂ b₂ := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ h
    have hι₁b₁ : ι₁ b₁ ≠ 0 := fun h0 => hb₁ (hι₁_inj (h0.trans (map_zero ι₁).symm))
    have hι₁b₂ : ι₁ b₂ ≠ 0 := fun h0 => hb₂ (hι₁_inj (h0.trans (map_zero ι₁).symm))
    have hι₂b₁ : ι₂ b₁ ≠ 0 := fun h0 => hb₁ (hι₂_inj (h0.trans (map_zero ι₂).symm))
    have hι₂b₂ : ι₂ b₂ ≠ 0 := fun h0 => hb₂ (hι₂_inj (h0.trans (map_zero ι₂).symm))
    have hcross₁ : ι₁ (a₁ * b₂) = ι₁ (a₂ * b₁) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hι₁b₁ hι₁b₂).mp h
    have hcross : a₁ * b₂ = a₂ * b₁ := hι₁_inj hcross₁
    rw [div_eq_div_iff hι₂b₁ hι₂b₂, ← map_mul, ← map_mul, hcross]
  let fFun : Ω₁ → Ω₂ := fun z =>
    ι₂ (Classical.choose (hdiv₁ z)) / ι₂ (Classical.choose (Classical.choose_spec (hdiv₁ z)))
  have hfFun_div : ∀ a b : R, b ≠ 0 → fFun (ι₁ a / ι₁ b) = ι₂ a / ι₂ b := by
    intro a b hb
    dsimp only [fFun]
    have hspec := Classical.choose_spec (Classical.choose_spec (hdiv₁ (ι₁ a / ι₁ b)))
    exact hwd₁₂ _ _ a b hspec.1 hb hspec.2.2.symm
  have hfFun_ι : ∀ r : R, fFun (ι₁ r) = ι₂ r := by
    intro r
    have h := hfFun_div r 1 one_ne_zero
    simpa [map_one, div_one] using h
  let f₁₂ : Ω₁ →ₐ[QbarB] Ω₂ :=
    { toFun := fFun
      map_one' := by
        have h := hfFun_ι 1; simpa [map_one] using h
      map_mul' := by
        intro u v
        obtain ⟨a₁, b₁, hb₁, hιb₁, rfl⟩ := hdiv₁ u
        obtain ⟨a₂, b₂, hb₂, hιb₂, rfl⟩ := hdiv₁ v
        have hb12 : b₁ * b₂ ≠ 0 := fun h0 => by
          have := congrArg ι₁ h0; rw [map_mul, map_zero] at this
          exact mul_ne_zero hιb₁ hιb₂ this
        rw [div_mul_div_comm, ← map_mul, ← map_mul, hfFun_div _ _ hb12,
          hfFun_div _ _ hb₁, hfFun_div _ _ hb₂, map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        have h := hfFun_ι 0; simpa [map_zero] using h
      map_add' := by
        intro u v
        obtain ⟨a₁, b₁, hb₁, hιb₁, rfl⟩ := hdiv₁ u
        obtain ⟨a₂, b₂, hb₂, hιb₂, rfl⟩ := hdiv₁ v
        have hb12 : b₁ * b₂ ≠ 0 := fun h0 => by
          have := congrArg ι₁ h0; rw [map_mul, map_zero] at this
          exact mul_ne_zero hιb₁ hιb₂ this
        have hι₂b₁ : ι₂ b₁ ≠ 0 := fun h0 => hb₁ (hι₂_inj (h0.trans (map_zero ι₂).symm))
        have hι₂b₂ : ι₂ b₂ ≠ 0 := fun h0 => hb₂ (hι₂_inj (h0.trans (map_zero ι₂).symm))
        rw [div_add_div _ _ hιb₁ hιb₂, ← map_mul, ← map_mul, ← map_add, ← map_mul,
          hfFun_div _ _ hb12, hfFun_div _ _ hb₁, hfFun_div _ _ hb₂,
          map_add, map_mul, map_mul, map_mul, div_add_div _ _ hι₂b₁ hι₂b₂]
      commutes' := fun r => by
        have h := hfFun_ι (algebraMap QbarB R r)
        simpa [AlgHom.commutes] using h }
  have hf₁₂_surj : Function.Surjective f₁₂ := by
    intro w
    obtain ⟨a, b, hb, _, rfl⟩ := hdiv₂ w
    exact ⟨ι₁ a / ι₁ b, hfFun_div a b hb⟩
  refine ⟨AlgEquiv.ofBijective f₁₂ ⟨f₁₂.injective, hf₁₂_surj⟩, ?_, ?_⟩
  · change fFun x₁ = x₂
    rw [← hι₁X, hfFun_ι, hι₂X]
  · change fFun y₁ = y₂
    rw [← hι₁Y, hfFun_ι, hι₂Y]

/-- Transporting `CurvePlace` along a `ℚ̄`-algebra isomorphism preserves the number of places at
infinity of `(x, y)`. -/
theorem placesAtInf_encard_eq_of_algEquiv {Ω₁ Ω₂ : Type}
    [Field Ω₁] [Algebra QbarB Ω₁] [Field Ω₂] [Algebra QbarB Ω₂]
    (e : Ω₁ ≃ₐ[QbarB] Ω₂) (x y : Ω₁) :
    { v : CurvePlace Ω₂ | 1 < v.1 (e x) ∨ 1 < v.1 (e y) }.encard =
      { v : CurvePlace Ω₁ | 1 < v.1 x ∨ 1 < v.1 y }.encard := by
  let S₁ : Set (CurvePlace Ω₁) := { v | 1 < v.1 x ∨ 1 < v.1 y }
  let S₂ : Set (CurvePlace Ω₂) := { v | 1 < v.1 (e x) ∨ 1 < v.1 (e y) }
  let fwd : CurvePlace Ω₂ → CurvePlace Ω₁ := fun v =>
    ⟨v.1.comap e.toRingHom,
     ⟨fun g => by
        obtain ⟨w, hw⟩ := v.2.1 g
        exact ⟨e.symm w, by change v.1 (e (e.symm w)) = g; rw [e.apply_symm_apply]; exact hw⟩,
      fun c hc => by
        change v.1 (e (algebraMap QbarB Ω₁ c)) = 1
        rw [AlgEquiv.commutes]
        exact v.2.2 c hc⟩⟩
  let bwd : CurvePlace Ω₁ → CurvePlace Ω₂ := fun v =>
    ⟨v.1.comap e.symm.toRingHom,
     ⟨fun g => by
        obtain ⟨w, hw⟩ := v.2.1 g
        exact ⟨e w, by change v.1 (e.symm (e w)) = g; rw [e.symm_apply_apply]; exact hw⟩,
      fun c hc => by
        change v.1 (e.symm (algebraMap QbarB Ω₂ c)) = 1
        rw [AlgEquiv.commutes]
        exact v.2.2 c hc⟩⟩
  have hbij : Set.BijOn fwd S₂ S₁ := by
    refine ⟨fun v hv => hv, ?_, ?_⟩
    · intro v₁ _ v₂ _ hEq
      apply Subtype.ext
      apply Valuation.ext
      intro w
      have h := congrArg (fun u : CurvePlace Ω₁ => u.1 (e.symm w)) hEq
      simpa [fwd] using h
    · intro v hv
      refine ⟨bwd v, ?_, ?_⟩
      · show 1 < v.1 (e.symm (e x)) ∨ 1 < v.1 (e.symm (e y))
        rw [e.symm_apply_apply, e.symm_apply_apply]; exact hv
      · apply Subtype.ext
        apply Valuation.ext
        intro w
        change v.1 (e.symm (e w)) = v.1 w
        rw [e.symm_apply_apply]
  change S₂.encard = S₁.encard
  rw [← hbij.image_eq, hbij.injOn.encard_image]

/-- **Birational Invariance of Places at Infinity for Nonhyperbolic Curves**:
If `g ∈ ℤ[X, Y]` is absolutely irreducible (`deg_X g ≥ 1`, `deg_Y g ≥ 1`) and nonhyperbolic,
then **every** birational parametrization `(x, y)` of `g` in `RatFunc AlgebraicNumbers` has
at most 2 places at infinity. -/
theorem placesAtInf_le_two_of_birational_param {g : IntBivPoly}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g)
    {x y : QbarFunB}
    (htrans : Transcendental QbarB x ∨ Transcendental QbarB y)
    (hadj : IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB) = ⊤)
    (hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    { v : CurvePlace QbarFunB | 1 < v.1 x ∨ 1 < v.1 y }.encard ≤ 2 := by
  obtain ⟨r, x₀, y₀, hr, htrans₀, hadj₀, hon₀, hcard₀⟩ :=
    nonhyperbolic_exists_ratFunc_param hdegX hdegY hnh
  obtain ⟨e, hex, hey⟩ :=
    algEquiv_of_birational_param hg hdegX hdegY htrans₀ hadj₀ hon₀ htrans hadj hon
  have heq : { v : CurvePlace QbarFunB | 1 < v.1 x ∨ 1 < v.1 y }.encard =
      { v : CurvePlace QbarFunB | 1 < v.1 x₀ ∨ 1 < v.1 y₀ }.encard := by
    rw [← hex, ← hey]
    exact placesAtInf_encard_eq_of_algEquiv e x₀ y₀
  rw [heq, hcard₀]
  rcases hr with rfl | rfl
  · exact le_of_lt (by norm_num : (1 : ℕ∞) < 2)
  · exact le_rfl

/-! ### 3. Birationality Criterion and Homogeneous Pullback Curve Equation in `RatFunc ℚ̄` -/

/-- The generator `X` in `RatFunc AlgebraicNumbers`. -/
noncomputable abbrev ratFuncX : QbarFunB :=
  algebraMap (Polynomial QbarB) QbarFunB Polynomial.X

/-- If `ratFuncX ∈ IntermediateField.adjoin ℚ̄ {x, y}`, then `IntermediateField.adjoin ℚ̄ {x, y} = ⊤`. -/
theorem adjoin_eq_top_of_ratFunc_X_mem {x y : QbarFunB}
    (hX : ratFuncX ∈ IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB)) :
    IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hpoly : ∀ p : Polynomial QbarB,
      algebraMap (Polynomial QbarB) QbarFunB p ∈ IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : algebraMap (Polynomial QbarB) QbarFunB (Polynomial.C a) = algebraMap QbarB QbarFunB a := rfl
      rw [hC]
      exact mul_mem (IntermediateField.algebraMap_mem _ a) (pow_mem hX n)
  rw [← RatFunc.num_div_denom z]
  exact div_mem (hpoly z.num) (hpoly z.denom)

/-- If `IntermediateField.adjoin ℚ̄ {x, y} = ⊤` in `RatFunc ℚ̄`, then at least one of `x, y` is
transcendental over `ℚ̄`. -/
theorem transcendental_or_of_adjoin_eq_top {x y : QbarFunB}
    (hadj : IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB) = ⊤) :
    Transcendental QbarB x ∨ Transcendental QbarB y := by
  by_contra h
  push Not at h
  rcases h with ⟨hx_not, hy_not⟩
  have hx : IsAlgebraic QbarB x := not_not.mp hx_not
  have hy : IsAlgebraic QbarB y := not_not.mp hy_not
  have : Module.Finite QbarB (IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB)) :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rcases hz with rfl | rfl
      · exact hx.isIntegral
      · exact hy.isIntegral)
  have halg_all : Algebra.IsAlgebraic QbarB (IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB)) :=
    Algebra.IsAlgebraic.of_finite QbarB _
  have hX_mem : ratFuncX ∈ IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB) :=
    hadj.symm ▸ trivial
  have hX_alg : IsAlgebraic QbarB ratFuncX := by
    obtain ⟨p, hp0, hp⟩ := halg_all.isAlgebraic ⟨ratFuncX, hX_mem⟩
    refine ⟨p, hp0, ?_⟩
    have hval := Polynomial.aeval_algHom_apply
      (IntermediateField.adjoin QbarB ({x, y} : Set QbarFunB)).val ⟨ratFuncX, hX_mem⟩ p
    rw [hp, map_zero] at hval
    exact hval
  rcases hX_alg with ⟨p, hp0, hp⟩
  have hev : ∀ q : Polynomial QbarB,
      Polynomial.aeval ratFuncX q = algebraMap (Polynomial QbarB) QbarFunB q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, hq₁, hq₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
  rw [hev p] at hp
  exact hp0 (RatFunc.algebraMap_injective QbarB (hp.trans (map_zero _).symm))

/-- **Homogeneous Pullback Implies `RatFunc ℚ̄` Curve Equation**:
If `pullback3 (homogBiv g d) A B C = 0` in `ℤ[u, v]` with `g.totalDegree ≤ d` and `C ≠ 0`,
then `x = dehomog A / dehomog C` and `y = dehomog B / dehomog C` satisfy
`MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0` in `RatFunc AlgebraicNumbers`. -/
theorem aeval_toAlgClosure_eq_zero_of_pullback3 {g A B C : IntBivPoly} {d : ℕ}
    (hd : g.totalDegree ≤ d) (hC_dehomog : dehomog C ≠ 0)
    (hpoly : pullback3 (homogBiv g d) A B C = 0) :
    MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0 := by
  let a := toRatFuncQbar (dehomog A)
  let b := toRatFuncQbar (dehomog B)
  let c := toRatFuncQbar (dehomog C)
  have hc_ne : c ≠ 0 := by
    unfold c toRatFuncQbar
    have hm : (dehomog C).map (Int.castRingHom QbarB) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hC_dehomog
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarB)).mpr hm
  have hdehomog_toRat : ∀ P : IntBivPoly,
      toRatFuncQbar (dehomog P) =
        MvPolynomial.eval₂ (Int.castRingHom QbarFunB) ![ratFuncX, (1 : QbarFunB)] P := by
    intro P
    have hhom :
        (algebraMap (Polynomial QbarB) QbarFunB).comp
          ((Polynomial.mapRingHom (Int.castRingHom QbarB)).comp
            (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : ℤ[X])])) =
        MvPolynomial.eval₂Hom (Int.castRingHom QbarFunB) ![ratFuncX, (1 : QbarFunB)] := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [Int.castRingHom]
      · intro i
        fin_cases i
        · simp [ratFuncX]
        · simp
    exact RingHom.congr_fun hhom P
  have hpull_eval : MvPolynomial.eval₂ (Int.castRingHom QbarFunB) ![a, b, c] (homogBiv g d) = 0 := by
    have hcomp :
        (MvPolynomial.eval₂Hom (Int.castRingHom QbarFunB) ![ratFuncX, (1 : QbarFunB)]).comp
          (MvPolynomial.aeval ![A, B, C]).toRingHom =
        MvPolynomial.eval₂Hom (Int.castRingHom QbarFunB) ![a, b, c] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i
        fin_cases i
        · simp [a, hdehomog_toRat]
        · simp [b, hdehomog_toRat]
        · simp [c, hdehomog_toRat]
    have h1 := RingHom.congr_fun hcomp (homogBiv g d)
    change MvPolynomial.eval₂ (Int.castRingHom QbarFunB) ![ratFuncX, (1 : QbarFunB)]
        (pullback3 (homogBiv g d) A B C) = _ at h1
    rw [hpoly, MvPolynomial.eval₂_zero] at h1
    exact h1.symm
  -- Factor `c ^ d` out of `MvPolynomial.eval₂ (Int.castRingHom QbarFunB) ![a, b, c] (homogBiv g d)`
  have hscale :
      c ^ d * MvPolynomial.aeval ![a / c, b / c] (toAlgClosure g) =
        MvPolynomial.eval₂ (Int.castRingHom QbarFunB) ![a, b, c] (homogBiv g d) := by
    unfold toAlgClosure homogBiv
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hle : e 0 + e 1 ≤ d := by
      have h1 : e.sum (fun _ n => n) ≤ g.totalDegree := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
      omega
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      monomialExp3_zero, monomialExp3_one, monomialExp3_two, Int.coe_castRingHom]
    have hcast : ((algebraMap QbarB QbarFunB).comp (Int.castRingHom QbarB)) (g.coeff e) =
        ((g.coeff e : ℤ) : QbarFunB) := by
      simp
    rw [hcast]
    have hcd : c ^ d = c ^ (e 0) * c ^ (e 1) * c ^ (d - (e 0 + e 1)) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
    rw [div_pow, div_pow]
    have hc1 : c ^ (e 0) ≠ 0 := pow_ne_zero _ hc_ne
    have hc2 : c ^ (e 1) ≠ 0 := pow_ne_zero _ hc_ne
    calc c ^ d * (((g.coeff e : ℤ) : QbarFunB) * (a ^ (e 0) / c ^ (e 0) * (b ^ (e 1) / c ^ (e 1))))
        = ((g.coeff e : ℤ) : QbarFunB) * (c ^ (e 0) * (a ^ (e 0) / c ^ (e 0))) *
            (c ^ (e 1) * (b ^ (e 1) / c ^ (e 1))) * c ^ (d - (e 0 + e 1)) := by
          rw [hcd]; ring
      _ = ((g.coeff e : ℤ) : QbarFunB) * (a ^ (e 0) * b ^ (e 1) * c ^ (d - (e 0 + e 1))) := by
          rw [mul_div_cancel₀ _ hc1, mul_div_cancel₀ _ hc2]; ring
  rw [hpull_eval] at hscale
  exact (mul_eq_zero.mp hscale).resolve_left (pow_ne_zero d hc_ne)

/-! ### 4. Birational Parametrization → `CanonicalParam g` Bridge -/

/-- **Birational Parametrization → `CanonicalParam g` Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g ∈ ℤ[X, Y]` (`deg_X g ≥ 1`, `deg_Y g ≥ 1`,
`totalDegree ≤ d`) and any degree-`N` homogeneous integer parametrization `(A, B, C)` with
`maxCoeff2 ≤ H`, `pullback3 (homogBiv g d) A B C = 0`, `dehomog C ≠ 0`, and birationality
`IntermediateField.adjoin ℚ̄ {A/C, B/C} = ⊤`, if the base-point-free degree `N'` produced by
`remove_basepoints_homog` is even (`N' = 2 * m`), then there exists `p : CanonicalParam g` with:
1. explicit polynomial bit-size bound `p.bitSize ≤ canonicalParamBitSizeBound m H'`, where
   `H' = (N + 1)^2 * (2 * N + 2)^(2 * N) * H`, and
2. coprime preimage lifting for every non-base-point integer evaluation of `(A, B, C)`. -/
theorem canonicalParam_of_birational_even_param
    {g A B C : IntBivPoly} {d N H : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree ≤ d)
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC_dehomog : dehomog C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hpoly : pullback3 (homogBiv g d) A B C = 0)
    (hbirat : IntermediateField.adjoin QbarB
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunB) = ⊤)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁)) :
    ∃ (N' : ℕ) (G A' B' C' : IntBivPoly),
      1 ≤ N' ∧ N' ≤ N ∧ G ≠ 0 ∧
      A = G * A' ∧ B = G * B' ∧ C = G * C' ∧
      (∀ m : ℕ, N' = 2 * m →
        let H' := (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H
        ∃ p : CanonicalParam g,
          p.bitSize ≤ 4 * H'.size + H'.size +
            (13 * m + 4) * (denomFactorHeightBound m H').size + 88 * m + 34 ∧
          (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
            evalInt C u v ∣ evalInt B u v →
            ∃ u' v' : ℤ, IsCoprime u' v' ∧ evalInt p.C u' v' ≠ 0 ∧
              evalInt p.C u' v' ∣ evalInt p.A u' v' ∧
              evalInt p.C u' v' ∣ evalInt p.B u' v' ∧
              evalInt p.A u' v' / evalInt p.C u' v' = evalInt A u v / evalInt C u v ∧
              evalInt p.B u' v' / evalInt p.C u' v' = evalInt B u v / evalInt C u v)) := by
  have hC0 : C ≠ 0 := fun h0 => hC_dehomog (by rw [h0]; simp [dehomog])
  obtain ⟨N', G, A', B', C', hN'_pos, hN'_le, _, hG_ne, hA'_hom, hB'_hom, hC'_hom, hC'_ne,
    hA_eq, hB_eq, hC_eq, hA'_H, hB'_H, hC'_H, hcop', hrat_A, hrat_B, heval_compat, hnonconst'⟩ :=
    remove_basepoints_homog hA hB hC hC0 hAH hBH hCH hnonconst
  refine ⟨N', G, A', B', C', hN'_pos, hN'_le, hG_ne, hA_eq, hB_eq, hC_eq, ?_⟩
  intro m hN'_eq
  have hm : 1 ≤ m := by omega
  subst hN'_eq
  obtain ⟨_, hon'⟩ := onCurve_of_remove_basepoints hd hG_ne hA_eq hB_eq hC_eq hpoly
  have hon_rat : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0 :=
    aeval_toAlgClosure_eq_zero_of_pullback3 hd hC_dehomog hpoly
  have htrans := transcendental_or_of_adjoin_eq_top hbirat
  have hinf_orig : { v : CurvePlace QbarFunB |
      1 < v.1 (toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)) ∨
      1 < v.1 (toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)) }.encard ≤ 2 :=
    placesAtInf_le_two_of_birational_param hg hdegX hdegY hnh htrans hbirat hon_rat
  have hinf' : { v : CurvePlace QbarFunB |
      1 < v.1 (toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C')) ∨
      1 < v.1 (toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C')) }.encard ≤ 2 := by
    rw [hrat_A, hrat_B]; exact hinf_orig
  obtain ⟨p, hp_bit, hp_surj⟩ :=
    canonicalParam_of_step4_placesAtInf_le_two_surj hm hA'_hom hB'_hom hC'_hom hC'_ne
      hA'_H hB'_H hC'_H hon' hcop' hnonconst' hinf'
  refine ⟨p, hp_bit, fun u v hCuv hdivA hdivB => ?_⟩
  obtain ⟨hC'uv, hiffA, hiffB, hqA, hqB⟩ := heval_compat u v hCuv
  obtain ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, hAp, hBp⟩ :=
    hp_surj u v hC'uv (hiffA.mp hdivA) (hiffB.mp hdivB)
  exact ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, hAp.trans (hqA hdivA), hBp.trans (hqB hdivB)⟩

end Smale5
