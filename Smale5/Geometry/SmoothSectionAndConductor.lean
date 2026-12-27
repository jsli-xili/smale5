/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.SingularChartHeight
import Smale5.Parametrization.ExactParamDegree

/-! # Smooth vertical sections

The discriminant selects vertical lines that meet the curve in smooth points and avoid
the conductor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial

private abbrev QbarS := AlgebraicNumbers
private abbrev QbarFunS := RatFunc AlgebraicNumbers

/-! ### 1. Exact `Y`-Degree of `bivToPolyYHom g` and Exact `Y`-Discriminant -/

private lemma bivToPolyYHom_coeff_coeff' (g : IntBivPoly) (i j : ℕ) :
    ((bivToPolyYHom g).coeff j).coeff i =
      g.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [bivToPolyYHom_monomial, Polynomial.coeff_monomial]
  let e₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j]
  have he₀0 : e₀ 0 = i := rfl
  have he₀1 : e₀ 1 = j := rfl
  by_cases hmem : e₀ ∈ g.support
  · rw [Finset.sum_eq_single e₀]
    · simp only [he₀0, he₀1, ↓reduceIte, Polynomial.coeff_monomial]; rfl
    · intro m _ hne
      by_cases hm1 : m 1 = j
      · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
        have hm0 : m 0 ≠ i := by
          intro h0; apply hne; ext k; fin_cases k
          · exact h0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        rw [ite_eq_right hm0]
      · rw [ite_eq_right hm1, Polynomial.coeff_zero]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : g.coeff e₀ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hm1 : m 1 = j
    · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
      by_cases hm0 : m 0 = i
      · exfalso
        have hmeq : m = e₀ := by
          ext k; fin_cases k
          · exact hm0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        exact hmem (hmeq ▸ hm)
      · rw [ite_eq_right hm0]
    · rw [ite_eq_right hm1, Polynomial.coeff_zero]

/-- The outer `Y`-degree of `bivToPolyYHom g` equals `g.degreeOf 1`. -/
theorem natDegree_bivToPolyYHom_eq_degreeOf_one (g : IntBivPoly) :
    (bivToPolyYHom g).natDegree = g.degreeOf 1 := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      ext i
      rw [bivToPolyYHom_coeff_coeff', Polynomial.coeff_zero]
      by_contra hne
      have hle : j ≤ g.degreeOf 1 := by
        have hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ g.support :=
          MvPolynomial.mem_support_iff.mpr hne
        have := MvPolynomial.degreeOf_eq_sup 1 g
        rw [this]
        exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) hmem
      omega
    · rw [MvPolynomial.degreeOf_eq_sup]
      apply Finset.sup_le
      intro e he
      have hne : g.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      have hcoeff_ne : (bivToPolyYHom g).coeff (e 1) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℤ[X] => p.coeff (e 0)) h0
        rw [bivToPolyYHom_coeff_coeff', Polynomial.coeff_zero] at hc
        have heq : Finsupp.equivFunOnFinite.symm ![e 0, e 1] = e := by
          ext k; fin_cases k <;> rfl
        rw [heq] at hc
        exact hne hc
      exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

/-- Exact-degree `Y`-discriminant `Res_Y(g, ∂_Y g) ∈ ℤ[X]` at degrees
`(g.degreeOf 1, g.degreeOf 1 - 1)`. -/
noncomputable def exactYDiscriminant (g : IntBivPoly) : ℤ[X] :=
  Polynomial.resultant (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g))
    (g.degreeOf 1) (g.degreeOf 1 - 1)

theorem degreeOf_one_le_totalDegree (g : IntBivPoly) :
    g.degreeOf 1 ≤ g.totalDegree := by
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Finset.sup_le
  intro e he
  have htd := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
  omega

theorem natDegree_exactYDiscriminant_le (g : IntBivPoly) (d : ℕ) (hdeg : g.totalDegree ≤ d) :
    (exactYDiscriminant g).natDegree ≤ (2 * d - 1) * d := by
  unfold exactYDiscriminant
  have h1 := natDegree_bivResultant_le (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g))
    (g.degreeOf 1) (g.degreeOf 1 - 1) d
    (fun k => natDegree_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => natDegree_deriv_bivToPolyYHom_coeff_le g d k hdeg)
  have hdy : g.degreeOf 1 ≤ d := le_trans (degreeOf_one_le_totalDegree g) hdeg
  refine le_trans h1 ?_
  exact Nat.mul_le_mul_right d (by omega)

theorem maxCoeff1_exactYDiscriminant_le (g : IntBivPoly) (d HF : ℕ)
    (hdeg : g.totalDegree ≤ d) (hHF : maxCoeff2 g ≤ HF) :
    maxCoeff1 (exactYDiscriminant g) ≤
      (g.degreeOf 1 + (g.degreeOf 1 - 1)).factorial *
        (d + 1) ^ (g.degreeOf 1 + (g.degreeOf 1 - 1)) *
        ((d * HF) ^ g.degreeOf 1 * HF ^ (g.degreeOf 1 - 1)) := by
  unfold exactYDiscriminant
  exact maxCoeff1_bivResultant_le (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g))
    (g.degreeOf 1) (g.degreeOf 1 - 1) d HF (d * HF)
    (fun k => natDegree_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => natDegree_deriv_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => maxCoeff1_bivToPolyYHom_coeff_le g HF k hHF)
    (fun k => maxCoeff1_deriv_bivToPolyYHom_coeff_le g d HF k hdeg hHF)

private lemma map_resultant_gen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n : ℕ) :
    f (Polynomial.resultant p q m n) = Polynomial.resultant (p.map f) (q.map f) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, apply_ite f, map_zero, Polynomial.coeff_map]
  · simp only [Fin.addCases_right, apply_ite f, map_zero, Polynomial.coeff_map]

/-- **Exact Elimination Soundness for `exactYDiscriminant`**:
Over any commutative ring `K`, if `g(α, β) = 0` and `(∂_Y g)(α, β) = 0`, then
`exactYDiscriminant g` vanishes at `α`. -/
theorem exactYDiscriminant_aeval_eq_zero {K : Type*} [CommRing K]
    (g : IntBivPoly) (hdegY : 1 ≤ g.degreeOf 1)
    (α β : K)
    (hg : MvPolynomial.aeval ![α, β] g = 0)
    (hgy : (Polynomial.derivative ((bivToPolyYHom g).map
      (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom)).eval β = 0) :
    Polynomial.aeval α (exactYDiscriminant g) = 0 := by
  let dy := g.degreeOf 1
  let φ : ℤ[X] →+* K[X] := Polynomial.mapRingHom (Int.castRingHom K)
  let F_K : K[X][X] := (bivToPolyYHom g).map φ
  let G_K : K[X][X] := (Polynomial.derivative (bivToPolyYHom g)).map φ
  have hmap_res : (exactYDiscriminant g).map (Int.castRingHom K) =
      Polynomial.resultant F_K G_K dy (dy - 1) := by
    change φ (exactYDiscriminant g) = Polynomial.resultant F_K G_K dy (dy - 1)
    unfold exactYDiscriminant
    exact map_resultant_gen φ (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g)) dy (dy - 1)
  have hF_deg : F_K.natDegree ≤ dy :=
    le_trans Polynomial.natDegree_map_le (natDegree_bivToPolyYHom_eq_degreeOf_one g).le
  have hG_deg : G_K.natDegree ≤ dy - 1 := by
    refine le_trans Polynomial.natDegree_map_le ?_
    exact le_trans (Polynomial.natDegree_derivative_le _)
      (Nat.sub_le_sub_right (natDegree_bivToPolyYHom_eq_degreeOf_one g).le 1)
  have hcomp : (Polynomial.evalRingHom α).comp φ = (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom := by
    apply Polynomial.ringHom_ext'
    · ext; simp [φ]
    · simp [φ]
  have hF_eval : (F_K.map (Polynomial.evalRingHom α)).eval β = 0 := by
    dsimp only [F_K]
    rw [Polynomial.map_map, hcomp, eval_map_bivToPolyYHom]
    exact hg
  have hG_eval : (G_K.map (Polynomial.evalRingHom α)).eval β = 0 := by
    dsimp only [G_K]
    rw [Polynomial.map_map, hcomp, ← Polynomial.derivative_map]
    exact hgy
  have hres_eval : (Polynomial.resultant F_K G_K dy (dy - 1)).eval α = 0 :=
    bivResultant_eval_eq_zero_of_common_root F_K G_K dy (dy - 1) hF_deg hG_deg
      (Or.inl (by omega)) α β hF_eval hG_eval
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact hmap_res.symm ▸ hres_eval

/-! ### 2. Nonvanishing of `exactYDiscriminant` for Absolutely Irreducible Curves -/

/-- **Exact `Y`-Discriminant Nonvanishing**:
For every absolutely irreducible `g : IntBivPoly` with `1 ≤ g.degreeOf 1`,
`exactYDiscriminant g ≠ 0`. -/
theorem exactYDiscriminant_ne_zero_of_isAbsIrreducible
    {g : IntBivPoly} (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1) :
    exactYDiscriminant g ≠ 0 := by
  classical
  -- Embed `ℤ[X]` injectively into `K := QbarFunS = ℚ̄(X)`.
  let φ_base : ℤ[X] →+* Polynomial QbarS := Polynomial.mapRingHom (Int.castRingHom QbarS)
  have hφ_base_inj : Function.Injective φ_base :=
    Polynomial.map_injective (Int.castRingHom QbarS) (Int.cast_injective)
  let ι : Polynomial QbarS →+* QbarFunS := algebraMap (Polynomial QbarS) QbarFunS
  have hι_inj : Function.Injective ι := RatFunc.algebraMap_injective QbarS
  let φ : ℤ[X] →+* QbarFunS := ι.comp φ_base
  have hφ_inj : Function.Injective φ := hι_inj.comp hφ_base_inj
  -- Map `bivToPolyYHom g` to `K[Y]`.
  let F_K : Polynomial QbarFunS := (bivToPolyYHom g).map φ
  have hF_deg : F_K.natDegree = g.degreeOf 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, natDegree_bivToPolyYHom_eq_degreeOf_one]
  have hF_ne : F_K ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hF_deg
    omega
  have hcast_deg : ((F_K.natDegree - 1 : ℕ) : QbarFunS) + 1 = (F_K.natDegree : QbarFunS) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ F_K.natDegree)
  have hF'_coeff_ne : F_K.derivative.coeff (F_K.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ F_K.natDegree), hcast_deg]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hF_ne) (Nat.cast_ne_zero.mpr (by omega))
  have hF'_deg : F_K.derivative.natDegree = g.degreeOf 1 - 1 := by
    rw [Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_derivative_le F_K)
      hF'_coeff_ne, hF_deg]
  have hF'_ne : F_K.derivative ≠ 0 := fun h0 => hF'_coeff_ne (by rw [h0, Polynomial.coeff_zero])
  -- `φ (exactYDiscriminant g) = Polynomial.resultant F_K F_K.derivative`.
  have hmap_res : φ (exactYDiscriminant g) = Polynomial.resultant F_K F_K.derivative := by
    unfold exactYDiscriminant
    rw [map_resultant_gen φ (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g))
      (g.degreeOf 1) (g.degreeOf 1 - 1), ← Polynomial.derivative_map]
    exact (congrArg₂ (fun m n => Polynomial.resultant F_K F_K.derivative m n) hF_deg hF'_deg).symm
  -- Suppose for contradiction that `exactYDiscriminant g = 0`.
  intro hdisc0
  have hres0 : Polynomial.resultant F_K F_K.derivative = 0 := by
    rw [← hmap_res, hdisc0, map_zero]
  have hnot_cop : ¬ IsCoprime F_K F_K.derivative :=
    ((Polynomial.resultant_eq_zero_iff).mp hres0).2
  -- Equivalently, `d_gcd := EuclideanDomain.gcd F_K F_K.derivative` is a non-unit dividing `F_K` and `F_K.derivative`.
  set d_gcd := EuclideanDomain.gcd F_K F_K.derivative
  have hd_dvd_F : d_gcd ∣ F_K := EuclideanDomain.gcd_dvd_left F_K F_K.derivative
  have hd_dvd_F' : d_gcd ∣ F_K.derivative := EuclideanDomain.gcd_dvd_right F_K F_K.derivative
  have hd_ne : d_gcd ≠ 0 := fun h0 => hF_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_F))
  have hd_not_unit : ¬ IsUnit d_gcd := by
    intro hu
    apply hnot_cop
    obtain ⟨u, hu_eq⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨u * EuclideanDomain.gcdA F_K F_K.derivative,
      u * EuclideanDomain.gcdB F_K F_K.derivative, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab F_K F_K.derivative
    calc
      u * EuclideanDomain.gcdA F_K F_K.derivative * F_K +
          u * EuclideanDomain.gcdB F_K F_K.derivative * F_K.derivative
        = u * (F_K * EuclideanDomain.gcdA F_K F_K.derivative +
            F_K.derivative * EuclideanDomain.gcdB F_K F_K.derivative) := by ring
      _ = u * d_gcd := by rw [← hbez]
      _ = 1 := by rw [mul_comm, hu_eq]
  have hd_deg_pos : 1 ≤ d_gcd.natDegree := by
    by_contra hlt
    push Not at hlt
    have hdeg0 : d_gcd.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at hdeg0
    rcases hdeg0 with ⟨c, hc_eq⟩
    rw [← hc_eq] at hd_ne hd_not_unit
    have hc : c ≠ 0 := fun h0 => hd_ne (by simp [h0])
    exact hd_not_unit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hd_deg_lt : d_gcd.natDegree < F_K.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hd_dvd_F' hF'_ne
    omega
  obtain ⟨q_gcd, hFq⟩ := hd_dvd_F
  have hq_ne : q_gcd ≠ 0 := fun h0 => hF_ne (by rw [hFq, h0, mul_zero])
  have hq_deg_pos : 1 ≤ q_gcd.natDegree := by
    have hdeg := Polynomial.natDegree_mul hd_ne hq_ne
    rw [← hFq] at hdeg
    omega
  -- Pull the nontrivial factorization `F_K = d_gcd * q_gcd` back to `MvPolynomial (Fin 2) QbarS`
  -- where `toAlgClosure g` is prime.
  let ψ : MvPolynomial (Fin 2) QbarS →+* Polynomial (Polynomial QbarS) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
  let ψ_inv : Polynomial (Polynomial QbarS) →+* MvPolynomial (Fin 2) QbarS :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.X 1)
  have hψ_inv_left : ∀ P : MvPolynomial (Fin 2) QbarS, ψ_inv (ψ P) = P := by
    intro P
    have hcomp : ψ_inv.comp ψ = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ, ψ_inv]
      · intro i; fin_cases i <;> simp [ψ, ψ_inv]
    exact RingHom.congr_fun hcomp P
  have hψ_inv_right : ∀ Q : Polynomial (Polynomial QbarS), ψ (ψ_inv Q) = Q := by
    intro Q
    have hcomp : ψ.comp ψ_inv = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c; simp [ψ, ψ_inv]
        · simp [ψ, ψ_inv]
      · simp [ψ, ψ_inv]
    exact RingHom.congr_fun hcomp Q
  have hF_eq : F_K = (ψ (toAlgClosure g)).map ι := by
    dsimp only [F_K, toAlgClosure, φ]
    rw [← Polynomial.map_map]
    congr 1
    have hcomp : (Polynomial.mapRingHom φ_base).comp bivToPolyYHom =
        ψ.comp (MvPolynomial.map (Int.castRingHom QbarS)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [bivToPolyYHom, φ_base, ψ]
      · intro i; fin_cases i <;> simp [bivToPolyYHom, φ_base, ψ]
    exact RingHom.congr_fun hcomp g
  -- Clear denominators in `QbarFunS` for `d_gcd` and `q_gcd`.
  have hclear : ∀ P : Polynomial QbarFunS,
      ∃ (D : Polynomial QbarS) (Q : Polynomial (Polynomial QbarS)),
        D ≠ 0 ∧ Polynomial.C (ι D) * P = Q.map ι := by
    intro P
    have hcoeff : ∀ k : ℕ, ∃ (n d : Polynomial QbarS), d ≠ 0 ∧ P.coeff k = ι n / ι d := by
      intro k
      refine ⟨(P.coeff k).num, (P.coeff k).denom, RatFunc.denom_ne_zero _, ?_⟩
      exact (RatFunc.num_div_denom (P.coeff k)).symm
    choose n_f d_f hd_f hnd using hcoeff
    let S := Finset.range (P.natDegree + 1)
    let D : Polynomial QbarS := ∏ k ∈ S, d_f k
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hd_f k
    let Q : Polynomial (Polynomial QbarS) :=
      ∑ k ∈ S, Polynomial.monomial k (n_f k * ∏ j ∈ S.erase k, d_f j)
    refine ⟨D, Q, hD_ne, ?_⟩
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hk : k ∈ S
    · have hQk : Q.coeff k = n_f k * ∏ j ∈ S.erase k, d_f j := by
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; rw [Polynomial.coeff_monomial, ite_eq_right hjk]
        · intro hnot; exact absurd hk hnot
      rw [hQk, hnd k, map_mul]
      have hD_split : D = d_f k * ∏ j ∈ S.erase k, d_f j := (Finset.mul_prod_erase S d_f hk).symm
      rw [hD_split, map_mul]
      have hd_ι : ι (d_f k) ≠ 0 := fun h0 => hd_f k (hι_inj (h0.trans (map_zero ι).symm))
      field_simp [hd_ι]
    · have hk_gt : P.natDegree < k := by
        simp only [S, Finset.mem_range, not_lt] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]
      have hQk : Q.coeff k = 0 := by
        dsimp only [Q]
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Polynomial.coeff_monomial, ite_eq_right]
        intro hjk; exact hk (hjk ▸ hj)
      rw [hQk, map_zero]
  obtain ⟨D₁, A_p, hD₁_ne, hA_p⟩ := hclear d_gcd
  obtain ⟨D₂, B_p, hD₂_ne, hB_p⟩ := hclear q_gcd
  have hprod_map : (Polynomial.C (D₁ * D₂) * ψ (toAlgClosure g)).map ι = (A_p * B_p).map ι := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, ← hF_eq, hFq,
      ← hA_p, ← hB_p, Polynomial.C_mul]
    change Polynomial.C (ι D₁) * Polynomial.C (ι D₂) * (d_gcd * q_gcd) =
      Polynomial.C (ι D₁) * d_gcd * (Polynomial.C (ι D₂) * q_gcd)
    ring
  have hprod : Polynomial.C (D₁ * D₂) * ψ (toAlgClosure g) = A_p * B_p :=
    Polynomial.map_injective ι hι_inj hprod_map
  have hprod_mv : ψ_inv (Polynomial.C (D₁ * D₂)) * toAlgClosure g = ψ_inv A_p * ψ_inv B_p := by
    have h := congrArg ψ_inv hprod
    rw [map_mul ψ_inv (Polynomial.C (D₁ * D₂)), map_mul ψ_inv A_p B_p, hψ_inv_left] at h
    exact h
  have hprime_mv : Prime (toAlgClosure g) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hdvd_mv : toAlgClosure g ∣ ψ_inv A_p ∨ toAlgClosure g ∣ ψ_inv B_p :=
    hprime_mv.dvd_or_dvd ⟨ψ_inv (Polynomial.C (D₁ * D₂)), by
      rw [mul_comm (toAlgClosure g)]; exact hprod_mv.symm⟩
  have hdvd_AB : ψ (toAlgClosure g) ∣ A_p ∨ ψ (toAlgClosure g) ∣ B_p := by
    rcases hdvd_mv with ⟨w, hw⟩ | ⟨w, hw⟩
    · left; refine ⟨ψ w, ?_⟩
      have := congrArg ψ hw; rw [hψ_inv_right, map_mul] at this; exact this
    · right; refine ⟨ψ w, ?_⟩
      have := congrArg ψ hw; rw [hψ_inv_right, map_mul] at this; exact this
  have hF_deg_eq : (ψ (toAlgClosure g)).natDegree = F_K.natDegree := by
    rw [hF_eq, Polynomial.natDegree_map_eq_of_injective hι_inj]
  have hAp_deg : A_p.natDegree = d_gcd.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hι_inj A_p, ← hA_p]
    have hD₁_ι : ι D₁ ≠ 0 := fun h => hD₁_ne (hι_inj (h.trans (map_zero ι).symm))
    exact Polynomial.natDegree_C_mul hD₁_ι
  have hBp_deg : B_p.natDegree = q_gcd.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hι_inj B_p, ← hB_p]
    have hD₂_ι : ι D₂ ≠ 0 := fun h => hD₂_ne (hι_inj (h.trans (map_zero ι).symm))
    exact Polynomial.natDegree_C_mul hD₂_ι
  have hAp_ne : A_p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hAp_deg; omega
  have hBp_ne : B_p ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hBp_deg; omega
  rcases hdvd_AB with hA_dvd | hB_dvd
  · have hle := Polynomial.natDegree_le_of_dvd hA_dvd hAp_ne
    omega
  · have hle := Polynomial.natDegree_le_of_dvd hB_dvd hBp_ne
    have hdeg := Polynomial.natDegree_mul hd_ne hq_ne
    rw [← hFq] at hdeg
    omega

/-! ### 3. Bounded-Height Smooth Vertical-Line Section -/

private lemma natAbs_eval_poly_le (p : ℤ[X]) (d H : ℕ) (c : ℕ)
    (hdeg : p.natDegree ≤ d) (hH : maxCoeff1 p ≤ H) :
    (p.eval (c : ℤ)).natAbs ≤ (d + 1) * H * (max 1 c) ^ d := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, p.coeff i * (c : ℤ) ^ i).natAbs ≤
      ∑ i ∈ s, (p.coeff i * (c : ℤ) ^ i).natAbs := by
    intro s
    classical
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans (hsum _) ?_
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (p.coeff i * (c : ℤ) ^ i).natAbs ≤ H * (max 1 c) ^ d := by
    intro i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hc_le : (p.coeff i).natAbs ≤ H := le_trans (natAbs_coeff_le_maxCoeff1 p i) hH
    have hpow : c ^ i ≤ (max 1 c) ^ d :=
      le_trans (Nat.pow_le_pow_left (le_max_right 1 c) i)
        (Nat.pow_le_pow_right (le_max_left 1 c) hi_le)
    exact Nat.mul_le_mul hc_le hpow
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

/-- **Bounded-Height Smooth Vertical-Line Section**:
For any absolutely irreducible `g : IntBivPoly` with `1 ≤ g.degreeOf 1`, `g.totalDegree = d`,
`maxCoeff2 g ≤ HF`, and any finite set `badX : Finset ℤ`, there exists a small integer
`c : ℕ` with `c ≤ (2 * d - 1) * d + d + badX.card + 1` such that:
1. `(c : ℤ) ∉ badX`;
2. the vertical-line slice `h_c := (bivToPolyYHom g).map (Polynomial.evalRingHom (c : ℤ)) ∈ ℤ[Y]`
   has exact `natDegree = g.degreeOf 1` and coefficient height `≤ (d + 1) * HF * (max 1 c) ^ d`;
3. every root `β ∈ ℚ̄` of `h_c` is simple and nonsingular: `g(c, β) = 0` and `(∂_Y g)(c, β) ≠ 0`;
4. `h_c` has a finite set `roots : Finset ℚ̄` of `g.degreeOf 1` distinct roots over `ℚ̄`. -/
theorem exists_smooth_vertical_line_section
    {g : IntBivPoly} {d HF : ℕ}
    (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (badX : Finset ℤ) :
    ∃ c : ℕ, c ≤ (2 * d - 1) * d + d + badX.card + 1 ∧
      (c : ℤ) ∉ badX ∧
      let h_c : ℤ[X] := (bivToPolyYHom g).map (Polynomial.evalRingHom (c : ℤ))
      h_c.natDegree = g.degreeOf 1 ∧
      (∀ j, (h_c.coeff j).natAbs ≤ (d + 1) * HF * (max 1 c) ^ d) ∧
      (∀ β : QbarS, Polynomial.aeval β h_c = 0 →
        MvPolynomial.aeval ![(c : QbarS), β] g = 0 ∧
        (Polynomial.derivative (h_c.map (Int.castRingHom QbarS))).eval β ≠ 0) ∧
      (∃ roots : Finset QbarS, roots.card = g.degreeOf 1 ∧
        ∀ β ∈ roots, Polynomial.aeval β h_c = 0) := by
  classical
  let lc_poly : ℤ[X] := (bivToPolyYHom g).coeff (g.degreeOf 1)
  have hlc_ne : lc_poly ≠ 0 := by
    dsimp only [lc_poly]
    rw [← natDegree_bivToPolyYHom_eq_degreeOf_one g]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h0
    have := natDegree_bivToPolyYHom_eq_degreeOf_one g
    rw [h0, Polynomial.natDegree_zero] at this
    omega
  have hlc_deg : lc_poly.natDegree ≤ d :=
    natDegree_bivToPolyYHom_coeff_le g d (g.degreeOf 1) hd.le
  let disc_poly : ℤ[X] := exactYDiscriminant g
  have hdisc_ne : disc_poly ≠ 0 := exactYDiscriminant_ne_zero_of_isAbsIrreducible hg hdegY
  have hdisc_deg : disc_poly.natDegree ≤ (2 * d - 1) * d :=
    natDegree_exactYDiscriminant_le g d hd.le
  let P_avoid : ℤ[X] := lc_poly * disc_poly
  have hP_ne : P_avoid ≠ 0 := mul_ne_zero hlc_ne hdisc_ne
  have hP_deg : P_avoid.natDegree ≤ (2 * d - 1) * d + d := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  -- Pigeonhole on `S_cand := Finset.range ((2 * d - 1) * d + d + badX.card + 2)`.
  let N_cand := (2 * d - 1) * d + d + badX.card + 2
  let S_cand : Finset ℤ := (Finset.range N_cand).image (fun n : ℕ => (n : ℤ))
  have hS_card : S_cand.card = N_cand := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  let S_bad : Finset ℤ := P_avoid.roots.toFinset ∪ badX
  have hbad_card : S_bad.card ≤ (2 * d - 1) * d + d + badX.card := by
    calc
      S_bad.card ≤ P_avoid.roots.toFinset.card + badX.card := Finset.card_union_le _ _
      _ ≤ P_avoid.roots.card + badX.card := Nat.add_le_add_right (Multiset.toFinset_card_le _) _
      _ ≤ P_avoid.natDegree + badX.card := Nat.add_le_add_right (Polynomial.card_roots' P_avoid) _
      _ ≤ (2 * d - 1) * d + d + badX.card := Nat.add_le_add_right hP_deg _
  have hdiff_nonempty : (S_cand \ S_bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S_cand ⊆ S_bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨z_c, hz_mem⟩ := hdiff_nonempty
  rw [Finset.mem_sdiff] at hz_mem
  obtain ⟨hz_cand, hz_not_bad⟩ := hz_mem
  rcases Finset.mem_image.mp hz_cand with ⟨c, hc_range, rfl⟩
  have hc_le : c ≤ (2 * d - 1) * d + d + badX.card + 1 := by
    have := Finset.mem_range.mp hc_range; omega
  have hc_not_badX : (c : ℤ) ∉ badX := fun h => hz_not_bad (Finset.mem_union_right _ h)
  have hc_not_root : P_avoid.eval (c : ℤ) ≠ 0 := by
    intro h0
    apply hz_not_bad
    apply Finset.mem_union_left
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact h0
  have hlc_ev : lc_poly.eval (c : ℤ) ≠ 0 := fun h0 =>
    hc_not_root (by dsimp only [P_avoid]; rw [Polynomial.eval_mul, h0, zero_mul])
  have hdisc_ev : disc_poly.eval (c : ℤ) ≠ 0 := fun h0 =>
    hc_not_root (by dsimp only [P_avoid]; rw [Polynomial.eval_mul, h0, mul_zero])
  let h_c : ℤ[X] := (bivToPolyYHom g).map (Polynomial.evalRingHom (c : ℤ))
  have h_c_deg : h_c.natDegree = g.degreeOf 1 := by
    apply le_antisymm
    · exact le_trans Polynomial.natDegree_map_le (natDegree_bivToPolyYHom_eq_degreeOf_one g).le
    · apply Polynomial.le_natDegree_of_ne_zero
      dsimp only [h_c]
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
      exact hlc_ev
  have h_c_bound : ∀ j, (h_c.coeff j).natAbs ≤ (d + 1) * HF * (max 1 c) ^ d := by
    intro j
    dsimp only [h_c]
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact natAbs_eval_poly_le _ d HF c
      (natDegree_bivToPolyYHom_coeff_le g d j hd.le)
      (maxCoeff1_bivToPolyYHom_coeff_le g HF j hHF)
  have hmap_hc : h_c.map (Int.castRingHom QbarS) =
      (bivToPolyYHom g).map (Polynomial.aeval (c : QbarS) : ℤ[X] →ₐ[ℤ] QbarS).toRingHom := by
    dsimp only [h_c]
    rw [Polynomial.map_map]
    congr 1
    apply Polynomial.ringHom_ext'
    · ext a; simp
    · simp
  have h_c_smooth : ∀ β : QbarS, Polynomial.aeval β h_c = 0 →
      MvPolynomial.aeval ![(c : QbarS), β] g = 0 ∧
      (Polynomial.derivative (h_c.map (Int.castRingHom QbarS))).eval β ≠ 0 := by
    intro β hβ
    have halg : algebraMap ℤ QbarS = Int.castRingHom QbarS := by ext; simp
    have hg_ev : MvPolynomial.aeval ![(c : QbarS), β] g = 0 := by
      rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map, hmap_hc] at hβ
      exact (eval_map_bivToPolyYHom g (c : QbarS) β).symm.trans hβ
    refine ⟨hg_ev, ?_⟩
    intro hgy
    rw [hmap_hc] at hgy
    have hdisc_q : Polynomial.aeval (c : QbarS) (exactYDiscriminant g) = 0 :=
      exactYDiscriminant_aeval_eq_zero g hdegY (c : QbarS) β hg_ev hgy
    have hdisc_int : ((disc_poly.eval (c : ℤ) : ℤ) : QbarS) = 0 := by
      have heq : Polynomial.aeval (c : QbarS) disc_poly = ((disc_poly.eval (c : ℤ) : ℤ) : QbarS) := by
        have h := Polynomial.hom_eval₂ disc_poly (RingHom.id ℤ) (Int.castRingHom QbarS) (c : ℤ)
        rw [Polynomial.aeval_def, halg]
        simpa only [Polynomial.eval, RingHom.comp_id, eq_intCast, Int.cast_natCast] using h.symm
      rw [← heq]; exact hdisc_q
    exact hdisc_ev (Int.cast_eq_zero.mp hdisc_int)
  -- `h_c.map (Int.castRingHom QbarS)` is separable of degree `g.degreeOf 1` over `ℚ̄`, hence has
  -- `g.degreeOf 1` distinct roots in `ℚ̄`.
  let h_q : Polynomial QbarS := h_c.map (Int.castRingHom QbarS)
  have hq_deg : h_q.natDegree = g.degreeOf 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, h_c_deg]
  have hq_ne : h_q ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  have hq_splits : h_q.Splits := IsAlgClosed.splits h_q
  have hq_nodup : h_q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro β
    by_cases hmem : β ∈ h_q.roots
    · have hroot : h_q.eval β = 0 := (Polynomial.mem_roots hq_ne).mp hmem
      have haev : Polynomial.aeval β h_c = 0 := by
        have halg : algebraMap ℤ QbarS = Int.castRingHom QbarS := by ext; simp
        rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map]
        exact hroot
      have hderiv_ne : h_q.derivative.eval β ≠ 0 := (h_c_smooth β haev).2
      have hnot_sq : ¬ ((Polynomial.X - Polynomial.C β) ^ 2 ∣ h_q) := by
        rintro ⟨q, hq⟩
        have hd := congrArg Polynomial.derivative hq
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C] at hd
        have hev := congrArg (Polynomial.eval β) hd
        simp at hev
        exact hderiv_ne hev
      have hle : h_q.roots.count β ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2 : 2 ≤ h_q.roots.count β := hgt
        have hrm : 2 ≤ h_q.rootMultiplicity β := by rwa [← Polynomial.count_roots]
        have hdvd : (Polynomial.X - Polynomial.C β) ^ 2 ∣ h_q :=
          (Polynomial.le_rootMultiplicity_iff hq_ne).mp hrm
        exact hnot_sq hdvd
      exact hle
    · rw [Multiset.count_eq_zero.mpr hmem]; omega
  have hroots_card : h_q.roots.toFinset.card = g.degreeOf 1 := by
    rw [Multiset.toFinset_card_of_nodup hq_nodup, hq_splits.natDegree_eq_card_roots.symm, hq_deg]
  refine ⟨c, hc_le, hc_not_badX, h_c_deg, h_c_bound, h_c_smooth,
    ⟨h_q.roots.toFinset, hroots_card, fun β hβ => ?_⟩⟩
  have hmem := Multiset.mem_toFinset.mp hβ
  have hroot := (Polynomial.mem_roots hq_ne).mp hmem
  have halg : algebraMap ℤ QbarS = Int.castRingHom QbarS := by ext; simp
  rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map]
  exact hroot

/-! ### 4. Conductor Avoidance at Finite Nonsingular Points -/

/-- **Conductor Avoidance at Finite Nonsingular Points**:
If `D_adj ∈ ℚ̄[t]` divides both `F_X(A, B, C)` and `F_Y(A, B, C)` (where
`F = (homogBiv g d).map (Int.castRingHom QbarS)`), and `r ∈ ℚ̄` maps via `(A, B, C)` to a finite
nonsingular point `(α, β)` of `g = 0` (`C(r) ≠ 0`, `A(r)/C(r) = α`, `B(r)/C(r) = β`, and
`(∂_X g)(α, β) ≠ 0 ∨ (∂_Y g)(α, β) ≠ 0`), then `D_adj.eval r ≠ 0`. -/
theorem conductor_eval_ne_zero_of_nonsingular
    {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree = d)
    {A B C D_adj : Polynomial QbarS}
    (hD_dvd0 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 0 ((homogBiv g d).map (Int.castRingHom QbarS))))
    (hD_dvd1 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarS))))
    {r α β : QbarS} (hCr : C.eval r ≠ 0)
    (hα : A.eval r / C.eval r = α) (hβ : B.eval r / C.eval r = β)
    (hns : MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 (toAlgClosure g)) ≠ 0 ∨
      MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0) :
    D_adj.eval r ≠ 0 := by
  set F : MvPolynomial (Fin 3) QbarS := (homogBiv g d).map (Int.castRingHom QbarS)
  have hF_hom : F.IsHomogeneous d := (isHomogeneous_homogBiv hd.le).map (Int.castRingHom QbarS)
  intro hDr
  have hscale_ev : ∀ i : Fin 2,
      (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv (Fin.castSucc i) F)).eval r =
        (C.eval r) ^ (d - 1) * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv i (toAlgClosure g)) := by
    intro i
    have h_ev_aeval : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv (Fin.castSucc i) F)).eval r =
        MvPolynomial.eval ![A.eval r, B.eval r, C.eval r] (MvPolynomial.pderiv (Fin.castSucc i) F) := by
      let lhs : MvPolynomial (Fin 3) QbarS →+* QbarS :=
        (Polynomial.evalRingHom r).comp (MvPolynomial.aeval ![A, B, C]).toRingHom
      let rhs : MvPolynomial (Fin 3) QbarS →+* QbarS :=
        MvPolynomial.eval ![A.eval r, B.eval r, C.eval r]
      change lhs _ = rhs _
      have hEq : lhs = rhs := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [lhs, rhs]
        · intro j; fin_cases j <;> simp [lhs, rhs]
      exact RingHom.congr_fun hEq _
    rw [h_ev_aeval]
    have hvec : ![A.eval r, B.eval r, C.eval r] = ![C.eval r * α, C.eval r * β, C.eval r * 1] := by
      ext j; fin_cases j <;> simp [← hα, ← hβ, mul_div_cancel₀ _ hCr]
    rw [hvec]
    have htd_pderiv : ∀ j : Fin 2, (MvPolynomial.pderiv j g).totalDegree ≤ d - 1 := by
      intro j
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro e he
      have hne : (MvPolynomial.pderiv j g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_pderiv] at hne
      have hg_ne : g.coeff (e + Finsupp.single j 1) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hg_ne)
      rw [hd, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      fin_cases j <;> simp at hle ⊢ <;> omega
    have hp_hom : (MvPolynomial.pderiv (Fin.castSucc i) F).IsHomogeneous (d - 1) := by
      intro e he
      rw [MvPolynomial.coeff_pderiv] at he
      have hne : F.coeff (e + Finsupp.single (Fin.castSucc i) 1) ≠ 0 :=
        fun h0 => he (by rw [h0, zero_mul])
      have h1 := hF_hom hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h1
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      fin_cases i <;> simp at h1 ⊢ <;> omega
    -- Scale out `(C.eval r) ^ (d - 1)` from homogeneous `pderiv (castSucc i) F`.
    have hsc : MvPolynomial.eval ![C.eval r * α, C.eval r * β, C.eval r * 1]
        (MvPolynomial.pderiv (Fin.castSucc i) F) =
        (C.eval r) ^ (d - 1) * MvPolynomial.eval ![α, β, 1] (MvPolynomial.pderiv (Fin.castSucc i) F) := by
      conv_lhs => rw [(MvPolynomial.pderiv (Fin.castSucc i) F).as_sum]
      conv_rhs => rw [(MvPolynomial.pderiv (Fin.castSucc i) F).as_sum]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hdeg_e : e 0 + e 1 + e 2 = d - 1 := by
        have h := hp_hom (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
        simpa using h
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
      rw [← hdeg_e, pow_add, pow_add]
      ring
    rw [hsc]
    congr 1
    -- Relate `(∂_i (homogBiv g d))(α, β, 1)` to `(∂_i g)(α, β)`.
    fin_cases i
    · change MvPolynomial.eval ![α, β, 1] (MvPolynomial.pderiv 0 F) =
        MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 (toAlgClosure g))
      have hp0 := pderiv_zero_homogBiv hd.le
      have hF0 : MvPolynomial.pderiv 0 F =
          (homogBiv (MvPolynomial.pderiv 0 g) (d - 1)).map (Int.castRingHom QbarS) := by
        dsimp only [F]
        rw [← hp0]
        ext e
        simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, map_mul, map_add, map_natCast,
          map_one]
      rw [hF0, eval_homogBiv_map_eq _ (htd_pderiv 0) α β 1 one_ne_zero, one_pow, one_mul, div_one, div_one]
      congr 1
      ext e
      simp only [toAlgClosure, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, map_mul, map_add,
        map_natCast, map_one]
    · change MvPolynomial.eval ![α, β, 1] (MvPolynomial.pderiv 1 F) =
        MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 (toAlgClosure g))
      have hp1 := pderiv_one_homogBiv hd.le
      have hF1 : MvPolynomial.pderiv 1 F =
          (homogBiv (MvPolynomial.pderiv 1 g) (d - 1)).map (Int.castRingHom QbarS) := by
        dsimp only [F]
        rw [← hp1]
        ext e
        simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, map_mul, map_add, map_natCast,
          map_one]
      rw [hF1, eval_homogBiv_map_eq _ (htd_pderiv 1) α β 1 one_ne_zero, one_pow, one_mul, div_one, div_one]
      congr 1
      ext e
      simp only [toAlgClosure, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map, map_mul, map_add,
        map_natCast, map_one]
  rcases hns with hns0 | hns1
  · rcases hD_dvd0 with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval r) hq
    rw [Polynomial.eval_mul, hDr, zero_mul] at hev
    have h0 : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F)).eval r =
        (C.eval r) ^ (d - 1) * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 0 (toAlgClosure g)) :=
      hscale_ev 0
    rw [hev] at h0
    exact mul_ne_zero (pow_ne_zero (d - 1) hCr) hns0 h0.symm
  · rcases hD_dvd1 with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval r) hq
    rw [Polynomial.eval_mul, hDr, zero_mul] at hev
    have h1 : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)).eval r =
        (C.eval r) ^ (d - 1) * MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 (toAlgClosure g)) :=
      hscale_ev 1
    rw [hev] at h1
    exact mul_ne_zero (pow_ne_zero (d - 1) hCr) hns1 h1.symm

end Smale5
