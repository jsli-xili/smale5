/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.Over

/-! # Rationality in genus zero

Over the algebraic closure, a function field of genus zero admits a rational parameter.
This gives an isomorphism with the field of rational functions in one variable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial
open scoped Classical

private abbrev Qbar := AlgebraicNumbers

/-! ### 0. Basic Algebraic, Rational-Function and Valuation Helpers -/

private lemma adjoin_singleton_eq_div {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {u : Ω} (hu : Transcendental Qbar u) (w : IntermediateField.adjoin Qbar ({u} : Set Ω)) :
    ∃ a b : Polynomial Qbar, b ≠ 0 ∧ (w : Ω) = Polynomial.aeval u a / Polynomial.aeval u b := by
  let Ku := IntermediateField.adjoin Qbar ({u} : Set Ω)
  have hne : ∀ b : Polynomial Qbar, b ≠ 0 → Polynomial.aeval u b ≠ 0 :=
    fun b hb h0 => hu ⟨b, hb, h0⟩
  let S : IntermediateField Qbar Ku :=
    { carrier := { z : Ku | ∃ a b : Polynomial Qbar, b ≠ 0 ∧ (z : Ω) = Polynomial.aeval u a / Polynomial.aeval u b }
      mul_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (z₁ : Ω) * (z₂ : Ω) = Polynomial.aeval u (a₁ * a₂) / Polynomial.aeval u (b₁ * b₂)
        rw [h₁, h₂, map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro z₁ z₂ ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        change (z₁ : Ω) + (z₂ : Ω) = Polynomial.aeval u (a₁ * b₂ + a₂ * b₁) / Polynomial.aeval u (b₁ * b₂)
        rw [h₁, h₂, map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hne b₁ hb₁) (hne b₂ hb₂)]
        ring
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro z ⟨a, b, hb, h⟩
        by_cases ha : a = 0
        · exact ⟨0, 1, one_ne_zero, by simp [h, ha]⟩
        · exact ⟨b, a, ha, by simp [h, inv_div]⟩
      algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, one_ne_zero, by simp⟩ }
  have hS_top : S.map Ku.val = Ku := by
    apply le_antisymm
    · rintro _ ⟨z, _, rfl⟩; exact z.2
    · change IntermediateField.adjoin Qbar ({u} : Set Ω) ≤ S.map Ku.val
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact ⟨⟨u, IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton u)⟩,
        ⟨Polynomial.X, 1, one_ne_zero, by simp⟩, rfl⟩
  have hw : w.1 ∈ S.map Ku.val := hS_top.symm ▸ w.2
  rcases hw with ⟨z, hz, hzw⟩
  have : w = z := Subtype.ext hzw.symm
  rw [this]
  exact hz

private lemma transcendental_inv {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {x : Ω} (hx : Transcendental Qbar x) :
    x ≠ 0 ∧ Transcendental Qbar x⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    exact hx (isAlgebraic_zero (R := Qbar))
  refine ⟨hx0, ?_⟩
  intro halg
  rcases halg with ⟨p, hp0, hpeval⟩
  let q : Polynomial Qbar :=
    ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.monomial (p.natDegree - i) (p.coeff i)
  have hq0 : q ≠ 0 := by
    intro h
    have hc := congrArg (fun r => r.coeff 0) h
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    simp_rw [Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single p.natDegree] at hc
    · simp only [Nat.sub_self, ↓reduceIte] at hc
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc
    · intro i hi hne
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : p.natDegree - i ≠ 0 := by omega
      simp [hsub]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hqeval : Polynomial.aeval x q = 0 := by
    have h1 : Polynomial.aeval x q = x ^ p.natDegree * Polynomial.aeval x⁻¹ p := by
      dsimp only [q]
      rw [map_sum, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.aeval_monomial, inv_pow]
      have hpow : x ^ p.natDegree * (x ^ i)⁻¹ = x ^ (p.natDegree - i) := by
        rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hx0), ← pow_add, Nat.sub_add_cancel hi']
      calc
        algebraMap Qbar Ω (p.coeff i) * x ^ (p.natDegree - i)
          = algebraMap Qbar Ω (p.coeff i) * (x ^ p.natDegree * (x ^ i)⁻¹) := by rw [hpow]
        _ = x ^ p.natDegree * (algebraMap Qbar Ω (p.coeff i) * (x ^ i)⁻¹) := by ring
    rw [h1, hpeval, mul_zero]
  exact hx ⟨q, hq0, hqeval⟩

private lemma valuation_le_one_of_monic_root {Ω : Type} [Field Ω]
    (v : Valuation Ω (WithZero (Multiplicative ℤ)))
    {z : Ω} {n : ℕ} (c : Fin n → Ω)
    (hc : ∀ i, v (c i) ≤ 1)
    (hroot : z ^ n + ∑ i : Fin n, c i * z ^ i.1 = 0) :
    v z ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hlt_term : ∀ i : Fin n, v (c i * z ^ i.1) < v (z ^ n) := by
    intro i
    rw [map_mul, map_pow, map_pow]
    have hpow_lt : v z ^ i.1 < v z ^ n := pow_lt_pow_right₀ hgt i.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc i)) hpow_lt
  have hsum_lt : v (∑ i : Fin n, c i * z ^ i.1) < v (z ^ n) := by
    have haux : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i * z ^ i.1) < v (z ^ n) := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty, map_zero, map_pow]
        exact pow_pos (lt_trans zero_lt_one hgt) n
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (hlt_term a) ih)
    exact haux Finset.univ
  have hzn_eq : z ^ n = -(∑ i : Fin n, c i * z ^ i.1) := eq_neg_of_add_eq_zero_left hroot
  have hv_eq : v (z ^ n) = v (∑ i : Fin n, c i * z ^ i.1) := by
    rw [hzn_eq, Valuation.map_neg]
  exact lt_irrefl _ (hv_eq ▸ hsum_lt)

private lemma isAlgebraic_second_of_biv_eq_zero {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {g : IntBivPoly} (hdegY : 1 ≤ g.degreeOf 1)
    {x y : Ω} (hx : Transcendental Qbar x)
    (hxy : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    IsAlgebraic (IntermediateField.adjoin Qbar ({x} : Set Ω)) y := by
  let K := IntermediateField.adjoin Qbar ({x} : Set Ω)
  have hxK : x ∈ K := IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton x)
  let xK : K := ⟨x, hxK⟩
  let φ : MvPolynomial (Fin 2) Qbar →ₐ[Qbar] Polynomial K :=
    MvPolynomial.aeval ![Polynomial.C xK, Polynomial.X]
  let P : Polynomial K := φ (toAlgClosure g)
  have hP_eval : Polynomial.aeval y P = 0 := by
    have hcomp :
        (Polynomial.aeval y).toRingHom.comp φ.toRingHom =
          (MvPolynomial.aeval ![x, y]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ]
      · intro i; fin_cases i <;> simp [φ, xK]
    have h := RingHom.congr_fun hcomp (toAlgClosure g)
    simpa [P] using h.trans hxy
  have hP_ne : P ≠ 0 := by
    have hmem_deg : ∃ e₀ ∈ g.support, e₀ 1 = g.degreeOf 1 := by
      have hsup : g.degreeOf 1 = g.support.sup (fun e => e 1) := MvPolynomial.degreeOf_eq_sup 1 g
      have hne : g.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sup_empty] at hsup
        change g.degreeOf 1 = 0 at hsup
        omega
      obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_mem_eq_sup g.support hne (fun e => e 1)
      exact ⟨e₀, he₀, (hsup.trans hmax).symm⟩
    rcases hmem_deg with ⟨e₀, he₀, he₀1⟩
    set j₀ := g.degreeOf 1
    let cX : Polynomial Qbar :=
      ∑ e ∈ g.support.filter (fun e => e 1 = j₀),
        Polynomial.monomial (e 0) ((g.coeff e : ℤ) : Qbar)
    have hcX_ne : cX ≠ 0 := by
      intro h0
      have hc := congrArg (fun p => p.coeff (e₀ 0)) h0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      simp_rw [Polynomial.coeff_monomial] at hc
      have he₀_filt : e₀ ∈ g.support.filter (fun e => e 1 = j₀) :=
        Finset.mem_filter.mpr ⟨he₀, he₀1⟩
      rw [Finset.sum_eq_single e₀] at hc
      · simp only [↓reduceIte] at hc
        exact (MvPolynomial.mem_support_iff.mp he₀) (Int.cast_eq_zero.mp hc)
      · intro e he hne
        rw [ite_eq_right]
        intro h0eq
        apply hne
        ext k
        fin_cases k
        · exact h0eq
        · exact (Finset.mem_filter.mp he).2.trans he₀1.symm
      · intro hnot; exact False.elim (hnot he₀_filt)
    have hcoeff_P : (P.coeff j₀ : Ω) = Polynomial.aeval x cX := by
      have hP_sum : P = ∑ e ∈ g.support,
          Polynomial.C (algebraMap Qbar K ((g.coeff e : ℤ) : Qbar) * xK ^ (e 0)) *
            Polynomial.X ^ (e 1) := by
        dsimp only [P, φ, toAlgClosure]
        conv_lhs => rw [g.as_sum]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow]
        change Polynomial.C (algebraMap Qbar K ((g.coeff e : ℤ) : Qbar)) *
            (Polynomial.C (xK ^ e 0) * Polynomial.X ^ e 1) =
          Polynomial.C (algebraMap Qbar K ((g.coeff e : ℤ) : Qbar) * xK ^ e 0) *
            Polynomial.X ^ e 1
        rw [← mul_assoc, ← Polynomial.C_mul]
      rw [hP_sum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [AddSubmonoidClass.coe_finsetSum]
      dsimp only [cX]
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he1 : e 1 = j₀
      · simp [he1, xK, Polynomial.aeval_monomial]
      · have hne' : j₀ ≠ e 1 := fun h => he1 h.symm
        simp [he1, hne']
    intro hP0
    have hc0 : Polynomial.aeval x cX = 0 := by
      rw [← hcoeff_P, hP0, Polynomial.coeff_zero, ZeroMemClass.coe_zero]
    exact hx ⟨cX, hcX_ne, hc0⟩
  exact ⟨P, hP_ne, hP_eval⟩

private lemma isAlgebraic_first_of_biv_eq_zero {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {g : IntBivPoly} (hdegX : 1 ≤ g.degreeOf 0)
    {x y : Ω} (hy : Transcendental Qbar y)
    (hxy : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0) :
    IsAlgebraic (IntermediateField.adjoin Qbar ({y} : Set Ω)) x := by
  let swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let g' : IntBivPoly := MvPolynomial.rename swap g
  have hdegY' : 1 ≤ g'.degreeOf 1 := by
    have h1 : g'.degreeOf 1 = g.degreeOf 0 := by
      have hsup1 : g'.degreeOf 1 = g'.support.sup (fun e => e 1) := MvPolynomial.degreeOf_eq_sup 1 g'
      have hsup0 : g.degreeOf 0 = g.support.sup (fun e => e 0) := MvPolynomial.degreeOf_eq_sup 0 g
      rw [hsup1, hsup0]
      have hsupp : g'.support = g.support.map ⟨Finsupp.mapDomain swap,
          Finsupp.mapDomain_injective swap.injective⟩ := by
        ext m
        simp only [MvPolynomial.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro hm
          refine ⟨Finsupp.mapDomain swap.symm m, ?_, ?_⟩
          · intro h0
            apply hm
            have hcoeff : g'.coeff m = g.coeff (Finsupp.mapDomain swap.symm m) := by
              dsimp only [g']
              have h := MvPolynomial.coeff_rename_mapDomain swap swap.injective g
                (Finsupp.mapDomain swap.symm m)
              rw [← Finsupp.mapDomain_comp] at h
              have hcomp : (⇑swap ∘ ⇑swap.symm) = id := Equiv.self_comp_symm swap
              rw [hcomp, Finsupp.mapDomain_id] at h
              exact h
            rw [hcoeff, h0]
          · rw [← Finsupp.mapDomain_comp]
            have hcomp : (⇑swap ∘ ⇑swap.symm) = id := Equiv.self_comp_symm swap
            rw [hcomp, Finsupp.mapDomain_id]
        · rintro ⟨e, he, rfl⟩
          dsimp only [g']
          rw [MvPolynomial.coeff_rename_mapDomain swap swap.injective]
          exact he
      rw [hsupp, Finset.sup_map]
      refine Finset.sup_congr rfl fun e _ => ?_
      change (Finsupp.mapDomain swap e) 1 = e 0
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    omega
  have hxy' : MvPolynomial.aeval ![y, x] (toAlgClosure g') = 0 := by
    dsimp only [g', toAlgClosure]
    rw [MvPolynomial.map_rename, MvPolynomial.aeval_rename]
    have hcomp : ![y, x] ∘ swap = ![x, y] := by
      ext i; fin_cases i <;> simp [swap]
    rw [hcomp]
    exact hxy
  exact isAlgebraic_second_of_biv_eq_zero hdegY' hy hxy'

/-! ### 1. Existence of an Infinite Place and `IsNonhyperbolic → g = 0, r ∈ {1, 2}` -/

/-- For any function field `Ω / ℚ̄` generated by `{x, y}` with `x` transcendental over `ℚ̄` and
`y` algebraic over `ℚ̄(x)`, there exists a `CurvePlace Ω` at which `x` has a pole (`1 < v x`). -/
theorem exists_curvePlace_pole_of_transcendental {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {x y : Ω} (hx : Transcendental Qbar x)
    (hadj : IntermediateField.adjoin Qbar ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin Qbar ({x} : Set Ω)) y) :
    ∃ v : CurvePlace Ω, 1 < v.1 x := by
  obtain ⟨hx0, hs_trans⟩ := transcendental_inv hx
  let s : Ω := x⁻¹
  let K : IntermediateField Qbar Ω := IntermediateField.adjoin Qbar ({s} : Set Ω)
  have hsK : s ∈ K := IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton s)
  let sK : K := ⟨s, hsK⟩
  let φK : Polynomial Qbar →ₐ[Qbar] K := Polynomial.aeval sK
  have hφK_val : ∀ p : Polynomial Qbar, (φK p : Ω) = Polynomial.aeval s p := by
    intro p
    have hcomp : (K.val.toRingHom).comp φK.toRingHom = (Polynomial.aeval s).toRingHom := by
      apply Polynomial.ringHom_ext'
      · ext c; simp [φK]
      · simp [φK, sK]
    exact RingHom.congr_fun hcomp p
  have hφK_inj : Function.Injective φK := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hval : Polynomial.aeval s p = 0 := by
      rw [← hφK_val p, hp, ZeroMemClass.coe_zero]
    exact hs_trans ⟨p, hp0, hval⟩
  let _ : Algebra (Polynomial Qbar) K := φK.toRingHom.toAlgebra
  let _ : Algebra (Polynomial Qbar) Ω := (K.val.toRingHom.comp φK.toRingHom).toAlgebra
  have _ : IsScalarTower (Polynomial Qbar) K Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : FaithfulSMul (Polynomial Qbar) K :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial Qbar) K).mpr hφK_inj
  have _ : IsFractionRing (Polynomial Qbar) K := by
    refine IsFractionRing.of_field (R := Polynomial Qbar) (K := K) ?_
    intro z
    obtain ⟨p, q, hq, hzq⟩ := adjoin_singleton_eq_div hs_trans z
    refine ⟨p, q, ?_⟩
    apply Subtype.ext
    change (z : Ω) = (φK p : Ω) / (φK q : Ω)
    rw [hφK_val p, hφK_val q, hzq]
  have hxK : x ∈ K := by
    have : s⁻¹ = x := inv_inv x
    rw [← this]
    exact K.inv_mem hsK
  have hKx_le : IntermediateField.adjoin Qbar ({x} : Set Ω) ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact hxK
  have hy_intK : IsIntegral K y := by
    rcases hy_alg with ⟨p, hp0, hpeval⟩
    let inc : IntermediateField.adjoin Qbar ({x} : Set Ω) →+* K :=
      (IntermediateField.inclusion hKx_le).toRingHom
    have hpK0 : p.map inc ≠ 0 := fun h0 =>
      hp0 (Polynomial.map_injective inc (IntermediateField.inclusion_injective hKx_le)
        (h0.trans (Polynomial.map_zero inc).symm))
    have hpK_eval : Polynomial.aeval y (p.map inc) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hpeval
    exact isAlgebraic_iff_isIntegral.mp ⟨p.map inc, hpK0, hpK_eval⟩
  have hKy_top : IntermediateField.adjoin K ({y} : Set Ω) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin Qbar ({x, y} : Set Ω) := hadj.symm ▸ trivial
    have hle : IntermediateField.adjoin Qbar ({x, y} : Set Ω) ≤
        (IntermediateField.adjoin K ({y} : Set Ω)).restrictScalars Qbar := by
      rw [IntermediateField.adjoin_le_iff]
      intro a ha
      rcases Set.mem_insert_iff.mp ha with ha' | ha'
      · rw [ha']
        exact IntermediateField.algebraMap_mem _ (⟨x, hxK⟩ : K)
      · rw [Set.mem_singleton_iff.mp ha']
        exact IntermediateField.subset_adjoin K _ (Set.mem_singleton y)
    exact hle hz
  have _ : FiniteDimensional K Ω := by
    have _ : FiniteDimensional K (IntermediateField.adjoin K ({y} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hy_intK
    exact Module.Finite.equiv
      (((IntermediateField.equivOfEq hKy_top).trans IntermediateField.topEquiv).toLinearEquiv)
  let R := integralClosure (Polynomial Qbar) Ω
  have _ : IsFractionRing R Ω := integralClosure.isFractionRing_of_finite_extension K Ω
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  have _ : Algebra.IsSeparable K Ω := inferInstance
  have _ : IsDedekindDomain R :=
    IsIntegralClosure.isDedekindDomain (Polynomial Qbar) K Ω R
  let P : Ideal (Polynomial Qbar) := Ideal.span {Polynomial.X}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
    exact Polynomial.prime_X
  have hP_ne_bot : P ≠ ⊥ := by
    intro h
    have hX : Polynomial.X ∈ (⊥ : Ideal (Polynomial Qbar)) :=
      h ▸ Ideal.subset_span (Set.mem_singleton _)
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
  have hbot_le : (⊥ : Ideal R).comap (algebraMap (Polynomial Qbar) R) ≤ P := by
    intro p hp
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hp
    have hp0 : p = 0 := by
      have h1 : (algebraMap (Polynomial Qbar) Ω) p = 0 := by
        simpa using congrArg (fun z : R => (z : Ω)) hp
      apply hφK_inj
      apply Subtype.ext
      rw [map_zero]
      exact h1
    rw [hp0]
    exact P.zero_mem
  obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := Polynomial Qbar) (S := R) P ⊥ hbot_le
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hQ0
    apply hP_ne_bot
    rw [← hQ_under, hQ0]
    ext p
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro hp
      have h1 : (algebraMap (Polynomial Qbar) Ω) p = 0 := by
        simpa using congrArg (fun z : R => (z : Ω)) hp
      apply hφK_inj
      apply Subtype.ext
      rw [map_zero]
      exact h1
    · rintro rfl; simp
  let v₀ : IsDedekindDomain.HeightOneSpectrum R := ⟨Q, hQ_prime, hQ_ne_bot⟩
  let val : Valuation Ω (WithZero (Multiplicative ℤ)) := v₀.valuation Ω
  have hsurj : Function.Surjective val := by
    obtain ⟨π, hπ⟩ := v₀.valuation_exists_uniformizer Ω
    intro g
    cases g using WithZero.recZeroCoe with
    | zero => exact ⟨0, val.map_zero⟩
    | coe m =>
      refine ⟨π ^ (-Multiplicative.toAdd m), ?_⟩
      rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
      simp [WithZero.exp]
  have htriv : ∀ a : Qbar, a ≠ 0 → val (algebraMap Qbar Ω a) = 1 := by
    intro a ha
    have haR : algebraMap Qbar Ω a = algebraMap R Ω (algebraMap (Polynomial Qbar) R (Polynomial.C a)) := by
      change algebraMap Qbar Ω a = (φK (Polynomial.C a) : Ω)
      rw [hφK_val, Polynomial.aeval_C]
    have hainvR : algebraMap Qbar Ω a⁻¹ = algebraMap R Ω (algebraMap (Polynomial Qbar) R (Polynomial.C a⁻¹)) := by
      change algebraMap Qbar Ω a⁻¹ = (φK (Polynomial.C a⁻¹) : Ω)
      rw [hφK_val, Polynomial.aeval_C]
    have hle1 : val (algebraMap Qbar Ω a) ≤ 1 := by
      rw [haR]; exact v₀.valuation_le_one _
    have hle2 : val (algebraMap Qbar Ω a⁻¹) ≤ 1 := by
      rw [hainvR]; exact v₀.valuation_le_one _
    have hmul : val (algebraMap Qbar Ω a) * val (algebraMap Qbar Ω a⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
    have hge1 : 1 ≤ val (algebraMap Qbar Ω a) := by
      calc (1 : WithZero (Multiplicative ℤ))
          = val (algebraMap Qbar Ω a) * val (algebraMap Qbar Ω a⁻¹) := hmul.symm
        _ ≤ val (algebraMap Qbar Ω a) * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
        _ = val (algebraMap Qbar Ω a) := mul_one _
    exact le_antisymm hle1 hge1
  have hs_lt : val s < 1 := by
    let sR : R := algebraMap (Polynomial Qbar) R Polynomial.X
    have hs_eq : s = algebraMap R Ω sR := by
      change s = (φK Polynomial.X : Ω)
      rw [hφK_val, Polynomial.aeval_X]
    have hsR_mem : sR ∈ v₀.asIdeal := by
      have hX_mem : Polynomial.X ∈ P := Ideal.subset_span (Set.mem_singleton _)
      rw [← hQ_under] at hX_mem
      exact hX_mem
    rw [hs_eq]
    exact (v₀.valuation_lt_one_iff_mem sR).mpr hsR_mem
  have hx_gt : 1 < val x := by
    have hmul : val x * val s = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    by_contra hle
    push Not at hle
    have hlt : val x * val s < 1 * 1 :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hle hs_lt zero_le zero_lt_one
    rw [hmul, mul_one] at hlt
    exact lt_irrefl _ hlt
  exact ⟨⟨val, hsurj, htriv⟩, hx_gt⟩

/-- Every curve `g ∈ ℤ[X, Y]` genuinely depending on both variables with `HasCurveType g genus r`
has at least one place at infinity (`1 ≤ r`). -/
theorem one_le_placesAtInf_of_hasCurveType {g : IntBivPoly} {genus r : ℕ}
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hct : HasCurveType g genus r) :
    1 ≤ r := by
  rcases hct with ⟨_, Ω, _, _, x, y, htrans, hadj, hon, _, hcard⟩
  have hnonempty : ({ v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y }).Nonempty := by
    rcases htrans with hx | hy
    · have hy_alg := isAlgebraic_second_of_biv_eq_zero hdegY hx hon
      obtain ⟨v, hv⟩ := exists_curvePlace_pole_of_transcendental hx hadj hy_alg
      exact ⟨v, Or.inl hv⟩
    · have hx_alg := isAlgebraic_first_of_biv_eq_zero hdegX hy hon
      have hadj' : IntermediateField.adjoin Qbar ({y, x} : Set Ω) = ⊤ := by
        rw [Set.pair_comm]; exact hadj
      obtain ⟨v, hv⟩ := exists_curvePlace_pole_of_transcendental hy hadj' hx_alg
      exact ⟨v, Or.inr hv⟩
  have hpos : (0 : ENat) < { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y }.encard :=
    Set.encard_pos.mpr hnonempty
  rw [hcard] at hpos
  exact_mod_cast hpos

/-- Every nonhyperbolic curve `g ∈ ℤ[X, Y]` genuinely depending on both variables has
genus `0` and `r ∈ {1, 2}` places at infinity. -/
theorem genus_eq_zero_of_isNonhyperbolic {g : IntBivPoly}
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ HasCurveType g 0 r := by
  rcases hnh with ⟨genus, r, hct, hle⟩
  have hr : 1 ≤ r := one_le_placesAtInf_of_hasCurveType hdegX hdegY hct
  have hg0 : genus = 0 := by omega
  subst hg0
  exact ⟨r, by omega, hct⟩

/-! ### 2. Transcendence Degree 1 and Residue Field `O_w / m_w = ℚ̄` -/

/-- If `Ω = ℚ̄(x, y)` has `x` transcendental and `y` algebraic over `ℚ̄(x)`, then `Ω` is algebraic
over `ℚ̄(u)` for every transcendental `u ∈ Ω`. -/
theorem isAlgebraic_of_transcendental {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    {x y : Ω} (hx : Transcendental Qbar x)
    (hadj : IntermediateField.adjoin Qbar ({x, y} : Set Ω) = ⊤)
    (hy_alg : IsAlgebraic (IntermediateField.adjoin Qbar ({x} : Set Ω)) y)
    {u : Ω} (hu : Transcendental Qbar u) :
    Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ({u} : Set Ω)) Ω := by
  let Kx := IntermediateField.adjoin Qbar ({x} : Set Ω)
  let Ku := IntermediateField.adjoin Qbar ({u} : Set Ω)
  have _ : FiniteDimensional Kx Ω := by
    have hy_int : IsIntegral Kx y := isAlgebraic_iff_isIntegral.mp hy_alg
    have hKxy : IntermediateField.adjoin Kx ({y} : Set Ω) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ IntermediateField.adjoin Qbar ({x, y} : Set Ω) := hadj.symm ▸ trivial
      have hle : IntermediateField.adjoin Qbar ({x, y} : Set Ω) ≤
          (IntermediateField.adjoin Kx ({y} : Set Ω)).restrictScalars Qbar := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        rcases Set.mem_insert_iff.mp ha with ha' | ha'
        · rw [ha']
          exact IntermediateField.algebraMap_mem _
            (⟨x, IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton x)⟩ : Kx)
        · rw [Set.mem_singleton_iff.mp ha']
          exact IntermediateField.subset_adjoin Kx _ (Set.mem_singleton y)
      exact hle hz
    have _ : FiniteDimensional Kx (IntermediateField.adjoin Kx ({y} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional hy_int
    exact Module.Finite.equiv
      (((IntermediateField.equivOfEq hKxy).trans IntermediateField.topEquiv).toLinearEquiv)
  have hu_alg_Kx : IsAlgebraic Kx u := Algebra.IsAlgebraic.isAlgebraic u
  rcases hu_alg_Kx with ⟨P, hP0, hPu⟩
  choose a b hb hab using fun j : Fin (P.natDegree + 1) =>
    adjoin_singleton_eq_div hx (P.coeff j.1)
  have hmul_ab : ∀ j : Fin (P.natDegree + 1),
      (P.coeff j.1 : Ω) * Polynomial.aeval x (b j) = Polynomial.aeval x (a j) := by
    intro j
    rw [hab j, div_mul_cancel₀ _ (fun h0 => hx ⟨b j, hb j, h0⟩)]
  let D : Polynomial Qbar := ∏ j : Fin (P.natDegree + 1), b j
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  let c : Fin (P.natDegree + 1) → Polynomial Qbar :=
    fun j => a j * ∏ i ∈ Finset.univ.erase j, b i
  have hc_eval : ∀ j : Fin (P.natDegree + 1),
      Polynomial.aeval x (c j) = (P.coeff j.1 : Ω) * Polynomial.aeval x D := by
    intro j
    have hD_split : D = b j * ∏ i ∈ Finset.univ.erase j, b i :=
      (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
    dsimp only [c]
    rw [map_mul, ← hmul_ab j, hD_split, map_mul, mul_assoc]
  have hc_ne : ∃ j₀ : Fin (P.natDegree + 1), c j₀ ≠ 0 := by
    refine ⟨⟨P.natDegree, Nat.lt_succ_self _⟩, ?_⟩
    intro h0
    have hev := hc_eval ⟨P.natDegree, Nat.lt_succ_self _⟩
    rw [h0, map_zero] at hev
    have hDx : Polynomial.aeval x D ≠ 0 := fun h => hx ⟨D, hD0, h⟩
    have hlc : (P.coeff P.natDegree : Ω) ≠ 0 := by
      have : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      exact fun h => this (Subtype.ext h)
    exact mul_ne_zero hlc hDx hev.symm
  let M : ℕ := Finset.univ.sup (fun j : Fin (P.natDegree + 1) => (c j).natDegree)
  let uK : Ku := ⟨u, IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton u)⟩
  let Q : Polynomial Ku :=
    ∑ k ∈ Finset.range (M + 1),
      Polynomial.monomial k (∑ j : Fin (P.natDegree + 1), algebraMap Qbar Ku ((c j).coeff k) * uK ^ j.1)
  have hQx : Polynomial.aeval x Q = 0 := by
    have h1 : Polynomial.aeval x Q = ∑ j : Fin (P.natDegree + 1), Polynomial.aeval x (c j) * u ^ j.1 := by
      dsimp only [Q]
      rw [map_sum]
      simp_rw [Polynomial.aeval_monomial, IntermediateField.algebraMap_apply,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdeg_j : (c j).natDegree ≤ M :=
        Finset.le_sup (f := fun j => (c j).natDegree) (Finset.mem_univ j)
      rw [Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' (f := algebraMap Qbar Ω) (x := x) (n := M + 1)
          (Nat.lt_succ_of_le hdeg_j),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (algebraMap Qbar Ω ((c j).coeff k) * u ^ j.1) * x ^ k =
        (algebraMap Qbar Ω ((c j).coeff k) * x ^ k) * u ^ j.1
      ring
    rw [h1]
    have h2 : ∑ j : Fin (P.natDegree + 1), Polynomial.aeval x (c j) * u ^ j.1 =
        Polynomial.aeval x D * Polynomial.aeval u P := by
      conv_rhs => arg 2; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_eval j]
      change (P.coeff j.1 : Ω) * Polynomial.aeval x D * u ^ j.1 =
        Polynomial.aeval x D * ((P.coeff j.1 : Ω) * u ^ j.1)
      ring
    rw [h2, hPu, mul_zero]
  have hQ0 : Q ≠ 0 := by
    rcases hc_ne with ⟨j₀, hj₀⟩
    have hk₀_ex : ∃ k₀ ≤ M, (c j₀).coeff k₀ ≠ 0 :=
      ⟨(c j₀).natDegree, Finset.le_sup (f := fun j => (c j).natDegree) (Finset.mem_univ j₀),
        Polynomial.leadingCoeff_ne_zero.mpr hj₀⟩
    rcases hk₀_ex with ⟨k₀, hk₀_le, hk₀_ne⟩
    intro hQ_zero
    have hcoeff0 := congrArg (fun p => (p.coeff k₀ : Ω)) hQ_zero
    rw [Polynomial.coeff_zero, ZeroMemClass.coe_zero] at hcoeff0
    dsimp only [Q] at hcoeff0
    rw [Polynomial.finsetSum_coeff] at hcoeff0
    simp_rw [Polynomial.coeff_monomial] at hcoeff0
    rw [Finset.sum_eq_single k₀] at hcoeff0
    · simp only [↓reduceIte] at hcoeff0
      let R : Polynomial Qbar := ∑ j : Fin (P.natDegree + 1), Polynomial.monomial j.1 ((c j).coeff k₀)
      have hR0 : R ≠ 0 := by
        intro h0
        have h := congrArg (fun p => p.coeff j₀.1) h0
        rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at h
        simp_rw [Polynomial.coeff_monomial] at h
        rw [Finset.sum_eq_single j₀] at h
        · simp only [↓reduceIte] at h; exact hk₀_ne h
        · intro j _ hne; rw [ite_eq_right]; intro heq; exact hne (Fin.ext heq)
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have hRu : Polynomial.aeval u R = 0 := by
        dsimp only [R]
        rw [map_sum]
        rw [AddSubmonoidClass.coe_finsetSum] at hcoeff0
        convert hcoeff0 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.aeval_monomial]
        rfl
      exact hu ⟨R, hR0, hRu⟩
    · intro k _ hne; rw [ite_eq_right hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le)))
  have hx_alg_Ku : IsAlgebraic Ku x := ⟨Q, hQ0, hQx⟩
  have hKux_le : Kx ≤ (IntermediateField.adjoin Ku ({x} : Set Ω)).restrictScalars Qbar := by
    rw [IntermediateField.adjoin_le_iff]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact IntermediateField.subset_adjoin Ku _ (Set.mem_singleton x)
  have hy_alg_Kux : IsAlgebraic (IntermediateField.adjoin Ku ({x} : Set Ω)) y := by
    rcases hy_alg with ⟨p, hp0, hpeval⟩
    let inc : Kx →+* IntermediateField.adjoin Ku ({x} : Set Ω) :=
      (IntermediateField.inclusion hKux_le).toRingHom
    refine ⟨p.map inc,
      fun h0 => hp0 (Polynomial.map_injective inc (IntermediateField.inclusion_injective hKux_le)
        (h0.trans (Polynomial.map_zero inc).symm)), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hpeval
  have _ : Algebra.IsAlgebraic Ku (IntermediateField.adjoin Ku ({x} : Set Ω)) := by
    have _ : FiniteDimensional Ku (IntermediateField.adjoin Ku ({x} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hx_alg_Ku)
    exact Algebra.IsAlgebraic.of_finite Ku _
  have _ : Algebra.IsAlgebraic (IntermediateField.adjoin Ku ({x} : Set Ω)) Ω := by
    let Kux := IntermediateField.adjoin Ku ({x} : Set Ω)
    have htop : IntermediateField.adjoin Kux ({y} : Set Ω) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z ∈ IntermediateField.adjoin Qbar ({x, y} : Set Ω) := hadj.symm ▸ trivial
      have hle : IntermediateField.adjoin Qbar ({x, y} : Set Ω) ≤
          ((IntermediateField.adjoin Kux ({y} : Set Ω)).restrictScalars Ku).restrictScalars Qbar := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        rcases Set.mem_insert_iff.mp ha with ha' | ha'
        · rw [ha']
          exact IntermediateField.algebraMap_mem _
            (⟨x, IntermediateField.subset_adjoin Ku _ (Set.mem_singleton x)⟩ : Kux)
        · rw [Set.mem_singleton_iff.mp ha']
          exact IntermediateField.subset_adjoin Kux _ (Set.mem_singleton y)
      exact hle hz
    have _ : FiniteDimensional Kux (IntermediateField.adjoin Kux ({y} : Set Ω)) :=
      IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hy_alg_Kux)
    have _ : FiniteDimensional Kux Ω :=
      Module.Finite.equiv (((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv)
    exact Algebra.IsAlgebraic.of_finite Kux Ω
  exact Algebra.IsAlgebraic.trans Ku (IntermediateField.adjoin Ku ({x} : Set Ω)) Ω

/-- **Residue Field Theorem**: If every transcendental `u ∈ Ω` makes `Ω` algebraic over `ℚ̄(u)`,
then every `w : CurvePlace Ω` has residue field `ℚ̄`: for any `u ∈ Ω` with `w.1 u ≤ 1`, there
exists `c : ℚ̄` such that `w.1 (u - algebraMap ℚ̄ Ω c) < 1`. -/
theorem exists_sub_val_lt_one {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    (halg_all : ∀ u : Ω, Transcendental Qbar u →
      Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ({u} : Set Ω)) Ω)
    (w : CurvePlace Ω) {u : Ω} (hu : w.1 u ≤ 1) :
    ∃ c : Qbar, w.1 (u - algebraMap Qbar Ω c) < 1 := by
  by_contra hno
  push Not at hno
  have hsub_eq_one : ∀ c : Qbar, w.1 (u - algebraMap Qbar Ω c) = 1 := by
    intro c
    refine le_antisymm ?_ (hno c)
    have hc : w.1 (algebraMap Qbar Ω c) ≤ 1 := by
      by_cases hc0 : c = 0
      · simp [hc0]
      · rw [w.2.2 c hc0]
    exact le_trans (w.1.map_sub u _) (max_le hu hc)
  have hu_trans : Transcendental Qbar u := by
    intro halg
    rcases halg with ⟨p, hp0, hpu⟩
    have hsplit : p.Splits := IsAlgClosed.splits p
    rw [Polynomial.splits_iff_exists_multiset] at hsplit
    rcases hsplit with ⟨s, hs⟩
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hprod : algebraMap Qbar Ω p.leadingCoeff *
        (s.map (fun c => u - algebraMap Qbar Ω c)).prod = 0 := by
      have h1 := congrArg (Polynomial.aeval u) hs
      rw [hpu, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map] at h1
      simpa only [Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h1.symm
    have hval := congrArg w.1 hprod
    rw [map_zero, map_mul, w.2.2 p.leadingCoeff hlc0, one_mul, map_multiset_prod,
      Multiset.map_map] at hval
    have hprod1 : (s.map (fun c => w.1 (u - algebraMap Qbar Ω c))).prod = 1 := by
      rw [Multiset.prod_eq_one]
      intro y hy
      rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
      exact hsub_eq_one c
    rw [show (Multiset.map (⇑w.1 ∘ fun c => u - (algebraMap Qbar Ω) c) s) =
        s.map (fun c => w.1 (u - algebraMap Qbar Ω c)) from rfl, hprod1] at hval
    exact one_ne_zero hval
  have hpoly_one : ∀ p : Polynomial Qbar, p ≠ 0 → w.1 (Polynomial.aeval u p) = 1 := by
    intro p hp0
    have hsplit : p.Splits := IsAlgClosed.splits p
    rw [Polynomial.splits_iff_exists_multiset] at hsplit
    rcases hsplit with ⟨s, hs⟩
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    rw [hs, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      map_mul, w.2.2 p.leadingCoeff hlc0, one_mul, map_multiset_prod, Multiset.map_map]
    rw [Multiset.prod_eq_one]
    intro y hy
    rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
    simpa only [Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using hsub_eq_one c
  let Ku := IntermediateField.adjoin Qbar ({u} : Set Ω)
  have hKu_le_one : ∀ a : Ku, w.1 (a : Ω) ≤ 1 := by
    intro a
    obtain ⟨p, q, hq, ha⟩ := adjoin_singleton_eq_div hu_trans a
    rw [ha, map_div₀, hpoly_one q hq, div_one]
    by_cases hp : p = 0
    · simp [hp]
    · rw [hpoly_one p hp]
  have _ : Algebra.IsAlgebraic Ku Ω := halg_all u hu_trans
  -- Every `z : Ω` is algebraic over `Ku`, hence `w.1 z ≤ 1`.
  have hle_all : ∀ z : Ω, w.1 z ≤ 1 := by
    intro z
    have hz_int : IsIntegral Ku z := isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic z)
    rcases hz_int with ⟨p, hpmonic, hpz⟩
    have hroot : z ^ p.natDegree + ∑ i : Fin p.natDegree, (p.coeff i.1 : Ω) * z ^ i.1 = 0 := by
      have h1 : Polynomial.aeval z p = z ^ p.natDegree + ∑ i : Fin p.natDegree, (p.coeff i.1 : Ω) * z ^ i.1 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
          ← Polynomial.leadingCoeff, hpmonic.leadingCoeff, map_one, one_mul, add_comm,
          ← Fin.sum_univ_eq_sum_range]
        rfl
      rw [← h1, Polynomial.aeval_def, hpz]
    exact valuation_le_one_of_monic_root w.1 (fun i : Fin p.natDegree => (p.coeff i.1 : Ω))
      (fun i => hKu_le_one (p.coeff i.1)) hroot
  -- This contradicts `Function.Surjective w.1` at `WithZero.exp 1 > 1`.
  obtain ⟨z, hz⟩ := w.2.1 (WithZero.exp (1 : ℤ))
  have hgt : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp (1 : ℤ) := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  exact not_lt_of_ge (hle_all z) (hz ▸ hgt)

/-! ### 3. Riemann–Roch Spaces and Step Bound `dim L(D + w) ≤ dim L(D) + 1` -/

/-- The Riemann–Roch space `L(D) = { z ∈ Ω | ∀ v, v z ≤ exp (D v) }` as a `ℚ̄`-submodule of `Ω`. -/
def rrSpace (Ω : Type) [Field Ω] [Algebra Qbar Ω] (D : CurvePlace Ω →₀ ℤ) : Submodule Qbar Ω where
  carrier := { z : Ω | ∀ v : CurvePlace Ω, v.1 z ≤ WithZero.exp (D v) }
  add_mem' := fun ha hb v => le_trans (v.1.map_add _ _) (max_le (ha v) (hb v))
  zero_mem' := fun v => by simp
  smul_mem' := fun c x hx v => by
    rw [Algebra.smul_def, map_mul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [v.2.2 c hc, one_mul]
      exact hx v

lemma rrSpace_eq_span (Ω : Type) [Field Ω] [Algebra Qbar Ω] (D : CurvePlace Ω →₀ ℤ) :
    rrSpace Ω D = Submodule.span Qbar { z : Ω | ∀ v : CurvePlace Ω, v.1 z ≤ WithZero.exp (D v) } :=
  (Submodule.span_eq (rrSpace Ω D)).symm

/-- Adding a single place `w` to `D` increases `finrank ℚ̄ (rrSpace Ω D)` by at most `1`. -/
theorem finrank_rrSpace_add_single_le {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : Qbar, w.1 (u - algebraMap Qbar Ω c) < 1)
    (D : CurvePlace Ω →₀ ℤ) (w : CurvePlace Ω)
    (hfin : Module.Finite Qbar (rrSpace Ω (D + Finsupp.single w 1))) :
    Module.finrank Qbar (rrSpace Ω (D + Finsupp.single w 1)) ≤
      Module.finrank Qbar (rrSpace Ω D) + 1 := by
  have hle : rrSpace Ω D ≤ rrSpace Ω (D + Finsupp.single w 1) := by
    intro z hz v
    refine le_trans (hz v) ?_
    rw [Finsupp.add_apply, WithZero.exp_le_exp]
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Finsupp.single_eq_of_ne hvw]; simp
  by_cases heq : rrSpace Ω D = rrSpace Ω (D + Finsupp.single w 1)
  · rw [heq]; omega
  · -- Pick `z₀ ∈ L(D + w) \ L(D)`.
    have hex : ∃ z₀ ∈ rrSpace Ω (D + Finsupp.single w 1), z₀ ∉ rrSpace Ω D := by
      by_contra h
      push Not at h
      exact heq (le_antisymm hle h)
    rcases hex with ⟨z₀, hz₀_in, hz₀_not⟩
    have hz₀_val : w.1 z₀ = WithZero.exp (D w + 1) := by
      have hle_w : w.1 z₀ ≤ WithZero.exp (D w + 1) := by
        simpa [Finsupp.add_apply, Finsupp.single_eq_same] using hz₀_in w
      have hgt_w : WithZero.exp (D w) < w.1 z₀ := by
        by_contra hle'
        push Not at hle'
        apply hz₀_not
        intro v
        by_cases hvw : v = w
        · subst hvw; exact hle'
        · have hv := hz₀_in v
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw, add_zero] at hv
          exact hv
      have hz₀_ne : w.1 z₀ ≠ 0 := by
        intro h0; rw [h0] at hgt_w; exact not_lt_of_ge zero_le hgt_w
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hz₀_ne
      rw [← hk] at hle_w hgt_w ⊢
      have h1 : Multiplicative.toAdd k ≤ D w + 1 :=
        WithZero.coe_le_coe.mp hle_w
      have h2 : D w < Multiplicative.toAdd k :=
        WithZero.coe_lt_coe.mp hgt_w
      have hk_eq : Multiplicative.toAdd k = D w + 1 := by omega
      change (k : WithZero (Multiplicative ℤ)) = WithZero.exp (D w + 1)
      rw [← hk_eq]; rfl
    have hz₀_ne0 : z₀ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hz₀_val
      exact WithZero.zero_ne_coe hz₀_val
    -- Show `L(D + w) ≤ L(D) ⊔ span {z₀}`.
    have hsup : rrSpace Ω (D + Finsupp.single w 1) ≤ rrSpace Ω D ⊔ Submodule.span Qbar {z₀} := by
      intro z hz
      have hdiv_le : w.1 (z / z₀) ≤ 1 := by
        rw [map_div₀, hz₀_val]
        have hzw : w.1 z ≤ WithZero.exp (D w + 1) := by
          simpa [Finsupp.add_apply, Finsupp.single_eq_same] using hz w
        exact div_le_one_of_le₀ hzw zero_le
      obtain ⟨c, hc⟩ := hres w (z / z₀) hdiv_le
      have hsub_mem : z - c • z₀ ∈ rrSpace Ω D := by
        intro v
        by_cases hvw : v = w
        · rcases hvw with rfl
          have hsub_eq : z - c • z₀ = (z / z₀ - algebraMap Qbar Ω c) * z₀ := by
            rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ hz₀_ne0]
          rw [hsub_eq, map_mul, hz₀_val]
          by_cases h0 : v.1 (z / z₀ - algebraMap Qbar Ω c) = 0
          · rw [h0, zero_mul]; exact zero_le
          · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
            rw [← hk] at hc ⊢
            have hk_lt : Multiplicative.toAdd k < 0 := by
              have : (k : WithZero (Multiplicative ℤ)) < WithZero.exp (0 : ℤ) := by
                simpa [WithZero.exp_zero] using hc
              exact WithZero.coe_lt_coe.mp this
            have hk_le : Multiplicative.toAdd k + (D v + 1) ≤ D v := by omega
            change (k : WithZero (Multiplicative ℤ)) * WithZero.exp (D v + 1) ≤ WithZero.exp (D v)
            rw [show (k : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd k) from rfl,
              ← WithZero.exp_add, WithZero.exp_le_exp]
            exact hk_le
        · have hzv : v.1 z ≤ WithZero.exp (D v) := by
            have hv := hz v
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw, add_zero] at hv
            exact hv
          have hz₀v : v.1 (c • z₀) ≤ WithZero.exp (D v) := by
            rw [Algebra.smul_def, map_mul]
            by_cases hc0 : c = 0
            · simp [hc0]
            · rw [v.2.2 c hc0, one_mul]
              have hv := hz₀_in v
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw, add_zero] at hv
              exact hv
          exact le_trans (v.1.map_sub _ _) (max_le hzv hz₀v)
      have hz_eq : z = (z - c • z₀) + c • z₀ := by abel
      rw [hz_eq]
      exact Submodule.add_mem_sup hsub_mem (Submodule.smul_mem _ c (Submodule.subset_span rfl))
    have _ : Module.Finite Qbar (rrSpace Ω D) :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    have hspan_fin : Module.Finite Qbar (Submodule.span Qbar ({z₀} : Set Ω)) :=
      Module.Finite.span_of_finite Qbar (Set.finite_singleton z₀)
    have hsup_eq : rrSpace Ω D ⊔ Submodule.span Qbar {z₀} = rrSpace Ω (D + Finsupp.single w 1) :=
      le_antisymm (sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz₀_in))) hsup
    have hdim_sup : Module.finrank Qbar (rrSpace Ω D ⊔ Submodule.span Qbar ({z₀} : Set Ω) : Submodule Qbar Ω) ≤
        Module.finrank Qbar (rrSpace Ω D) + Module.finrank Qbar (Submodule.span Qbar ({z₀} : Set Ω)) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (rrSpace Ω D) (Submodule.span Qbar ({z₀} : Set Ω))
      omega
    have hdim_z₀ : Module.finrank Qbar (Submodule.span Qbar ({z₀} : Set Ω)) ≤ 1 :=
      finrank_span_le_card ({z₀} : Set Ω) |> fun h => by simpa using h
    rw [← hsup_eq]
    omega

private lemma finrank_rrSpace_add_nsmul_le {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    (hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 → ∃ c : Qbar, w.1 (u - algebraMap Qbar Ω c) < 1)
    (D : CurvePlace Ω →₀ ℤ) (w : CurvePlace Ω) (m : ℕ)
    (hfin : Module.Finite Qbar (rrSpace Ω (D + (m : ℤ) • Finsupp.single w 1))) :
    Module.finrank Qbar (rrSpace Ω (D + (m : ℤ) • Finsupp.single w 1)) ≤
      Module.finrank Qbar (rrSpace Ω D) + m := by
  induction m with
  | zero =>
    have h0 : D + ((0 : ℕ) : ℤ) • Finsupp.single w 1 = D := by simp
    rw [h0]
    exact le_rfl
  | succ k ih =>
    have hsplit : D + ((k + 1 : ℕ) : ℤ) • Finsupp.single w 1 =
        (D + (k : ℤ) • Finsupp.single w 1) + Finsupp.single w 1 := by
      ext v
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hsplit] at hfin ⊢
    have hle_k : rrSpace Ω (D + (k : ℤ) • Finsupp.single w 1) ≤
        rrSpace Ω ((D + (k : ℤ) • Finsupp.single w 1) + Finsupp.single w 1) := by
      intro z hz v
      refine le_trans (hz v) ?_
      rw [Finsupp.add_apply, WithZero.exp_le_exp]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hvw, add_zero, le_refl]
    have hfin_k : Module.Finite Qbar (rrSpace Ω (D + (k : ℤ) • Finsupp.single w 1)) :=
      Module.Finite.of_injective (Submodule.inclusion hle_k) (Submodule.inclusion_injective hle_k)
    have hstep := finrank_rrSpace_add_single_le hres (D + (k : ℤ) • Finsupp.single w 1) w hfin
    have hih := ih hfin_k
    omega

/-! ### 4. Genus-0 Lüroth Rationality (`Ω ≃ₐ[ℚ̄] RatFunc ℚ̄`) -/

/-- **Genus-0 Rationality**:
If `Ω / ℚ̄` has `FunctionFieldGenus Ω 0`, admits at least one `CurvePlace Ω`, and satisfies
transcendence degree 1 (`∀ u, Transcendental ℚ̄ u → Algebra.IsAlgebraic ℚ̄(u) Ω`), then
`Ω` is `ℚ̄`-algebra isomorphic to `RatFunc AlgebraicNumbers`. -/
theorem genus_zero_algEquiv_ratFunc {Ω : Type} [Field Ω] [Algebra Qbar Ω]
    (hgen : FunctionFieldGenus Ω 0)
    (v₀ : CurvePlace Ω)
    (halg_all : ∀ u : Ω, Transcendental Qbar u →
      Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ({u} : Set Ω)) Ω) :
    Nonempty (Ω ≃ₐ[Qbar] RatFunc Qbar) := by
  have hres : ∀ (w : CurvePlace Ω) (u : Ω), w.1 u ≤ 1 →
      ∃ c : Qbar, w.1 (u - algebraMap Qbar Ω c) < 1 :=
    fun w _ hu => exists_sub_val_lt_one halg_all w hu
  rcases hgen with ⟨N, hN⟩
  have hrr_dim : ∀ D : CurvePlace Ω →₀ ℤ, N ≤ D.degree →
      (Module.finrank Qbar (rrSpace Ω D) : ℤ) = D.degree + 1 := by
    intro D hD
    have h := hN D hD
    rw [← rrSpace_eq_span] at h
    change (Module.finrank Qbar (rrSpace Ω D) : ℤ) + (0 : ℕ) = D.degree + 1 at h
    omega
  -- Choose `m : ℕ` so that `N ≤ m + 1`, and apply the step bound to `D = single v₀ 1 + m • single v₀ 1`.
  let m : ℕ := (max N 1).toNat
  have hm_ge : N ≤ (m : ℤ) + 1 := by
    have : max N 1 ≤ (m : ℤ) := Int.self_le_toNat (max N 1)
    omega
  let E : CurvePlace Ω →₀ ℤ := Finsupp.single v₀ 1
  let D : CurvePlace Ω →₀ ℤ := E + (m : ℤ) • Finsupp.single v₀ 1
  have hD_deg : D.degree = (m : ℤ) + 1 := by
    have hE_eq : D = Finsupp.single v₀ ((m : ℤ) + 1) := by
      ext v
      simp only [D, E, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hv : v = v₀
      · subst hv; simp; ring
      · rw [Finsupp.single_eq_of_ne hv, Finsupp.single_eq_of_ne hv]; simp
    rw [hE_eq]
    change (Finsupp.single v₀ ((m : ℤ) + 1)).sum (fun _ a => a) = (m : ℤ) + 1
    exact Finsupp.sum_single_index rfl
  have hD_finrank : Module.finrank Qbar (rrSpace Ω D) = m + 2 := by
    have h := hrr_dim D (hD_deg ▸ hm_ge)
    rw [hD_deg] at h
    omega
  have hD_fin : Module.Finite Qbar (rrSpace Ω D) :=
    Module.finite_of_finrank_pos (by omega)
  have hE_ge2 : 2 ≤ Module.finrank Qbar (rrSpace Ω E) := by
    have h := finrank_rrSpace_add_nsmul_le hres E v₀ m hD_fin
    change Module.finrank Qbar (rrSpace Ω D) ≤ Module.finrank Qbar (rrSpace Ω E) + m at h
    rw [hD_finrank] at h
    omega
  -- Since `ℚ̄ · 1 ⊆ L(v₀)` has dimension 1 and `dim L(v₀) ≥ 2`, pick `t ∈ L(v₀) \ ℚ̄`.
  let constSub : Submodule Qbar Ω := Submodule.span Qbar ({(1 : Ω)} : Set Ω)
  have hconst_le : constSub ≤ rrSpace Ω E := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    intro v
    rw [map_one]
    by_cases hv : v = v₀
    · rcases hv with rfl
      rw [show E v = 1 from Finsupp.single_eq_same, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    · rw [show E v = 0 from Finsupp.single_eq_of_ne hv, WithZero.exp_zero]
  have hconst_dim : Module.finrank Qbar constSub ≤ 1 :=
    finrank_span_le_card ({(1 : Ω)} : Set Ω) |> fun h => by simpa using h
  have ht_ex : ∃ t ∈ rrSpace Ω E, t ∉ constSub := by
    by_contra h
    push Not at h
    have heq : rrSpace Ω E = constSub := le_antisymm h hconst_le
    rw [heq] at hE_ge2
    omega
  rcases ht_ex with ⟨t, ht_in, ht_not_const⟩
  -- `t` is transcendental over `Qbar` (since `Qbar` is algebraically closed).
  have ht_trans : Transcendental Qbar t := by
    intro halg
    rcases halg with ⟨p, hp0, hpt⟩
    have hsplit : p.Splits := IsAlgClosed.splits p
    rw [Polynomial.splits_iff_exists_multiset] at hsplit
    rcases hsplit with ⟨s, hs⟩
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hprod : algebraMap Qbar Ω p.leadingCoeff *
        (s.map (fun c => t - algebraMap Qbar Ω c)).prod = 0 := by
      have h1 := congrArg (Polynomial.aeval t) hs
      rw [hpt, map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map] at h1
      simpa only [Function.comp_def, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using h1.symm
    have hlc_ne : algebraMap Qbar Ω p.leadingCoeff ≠ 0 :=
      fun h => hlc0 ((algebraMap Qbar Ω).injective (h.trans (map_zero _).symm))
    have hs_zero := (mul_eq_zero.mp hprod).resolve_left hlc_ne
    rw [Multiset.prod_eq_zero_iff] at hs_zero
    rcases Multiset.mem_map.mp hs_zero with ⟨c, _, hc⟩
    have htc : t = c • (1 : Ω) := by
      rw [Algebra.smul_def, mul_one]
      exact sub_eq_zero.mp hc
    exact ht_not_const (htc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
  -- For every `k : ℕ` with `N ≤ k`, `L(k • v₀)` equals the `Qbar`-span of `{1, t, ..., t^k}`.
  have hpow_mem : ∀ (k : ℕ) (i : Fin (k + 1)), t ^ i.1 ∈ rrSpace Ω (Finsupp.single v₀ (k : ℤ)) := by
    intro k i v
    rw [map_pow]
    by_cases hv : v = v₀
    · rcases hv with rfl
      have htv : v.1 t ≤ WithZero.exp (1 : ℤ) := by
        simpa [E, Finsupp.single_eq_same] using ht_in v
      calc v.1 t ^ i.1
          ≤ (WithZero.exp (1 : ℤ)) ^ i.1 := pow_le_pow_left' htv i.1
        _ = WithZero.exp (i.1 : ℤ) := by rw [← WithZero.exp_nsmul]; simp
        _ ≤ WithZero.exp (k : ℤ) := WithZero.exp_le_exp.mpr (by omega)
        _ = WithZero.exp (Finsupp.single v (k : ℤ) v) := by simp
    · have htv : v.1 t ≤ 1 := by
        have h := ht_in v
        dsimp only [E] at h
        rw [Finsupp.single_eq_of_ne hv, WithZero.exp_zero] at h
        exact h
      rw [Finsupp.single_eq_of_ne hv, WithZero.exp_zero]
      exact pow_le_one' htv i.1
  have hrr_eq_poly : ∀ k : ℕ, N ≤ (k : ℤ) →
      rrSpace Ω (Finsupp.single v₀ (k : ℤ)) =
        Submodule.span Qbar (Set.range (fun i : Fin (k + 1) => t ^ i.1)) := by
    intro k hk
    let W := Submodule.span Qbar (Set.range (fun i : Fin (k + 1) => t ^ i.1))
    have hW_le : W ≤ rrSpace Ω (Finsupp.single v₀ (k : ℤ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hpow_mem k i
    have hli : LinearIndependent Qbar (fun i : Fin (k + 1) => t ^ i.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      let P : Polynomial Qbar := ∑ j : Fin (k + 1), Polynomial.monomial j.1 (g j)
      have hPt : Polynomial.aeval t P = 0 := by
        dsimp only [P]
        rw [map_sum]
        simpa only [Polynomial.aeval_monomial, Algebra.smul_def] using hg
      have hP0 : P = 0 := by
        by_contra hne
        exact ht_trans ⟨P, hne, hPt⟩
      have hc := congrArg (fun p => p.coeff i.1) hP0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      simp_rw [Polynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa only [↓reduceIte] using hc
      · intro j _ hne; rw [ite_eq_right]; intro heq; exact hne (Fin.ext heq)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hW_dim : Module.finrank Qbar W = k + 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hL_deg : (Finsupp.single v₀ (k : ℤ)).degree = (k : ℤ) := by
      change (Finsupp.single v₀ (k : ℤ)).sum (fun _ a => a) = (k : ℤ)
      exact Finsupp.sum_single_index rfl
    have hL_dim : Module.finrank Qbar (rrSpace Ω (Finsupp.single v₀ (k : ℤ))) = k + 1 := by
      have h := hrr_dim (Finsupp.single v₀ (k : ℤ)) (by rw [hL_deg]; exact hk)
      rw [hL_deg] at h
      omega
    have _ : Module.Finite Qbar (rrSpace Ω (Finsupp.single v₀ (k : ℤ))) :=
      Module.finite_of_finrank_pos (by omega)
    exact (Submodule.eq_of_le_of_finrank_eq hW_le (by omega)).symm
  -- Every `z ∈ Ω` lies in `Qbar(t)`.
  let Kt := IntermediateField.adjoin Qbar ({t} : Set Ω)
  have _ : Algebra.IsAlgebraic Kt Ω := halg_all t ht_trans
  have hKt_top : Kt = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz_alg : IsAlgebraic Kt z := Algebra.IsAlgebraic.isAlgebraic z
    rcases hz_alg with ⟨P, hP0, hPz⟩
    choose a b hb hab using fun j : Fin (P.natDegree + 1) =>
      adjoin_singleton_eq_div ht_trans (P.coeff j.1)
    have hmul_ab : ∀ j : Fin (P.natDegree + 1),
        (P.coeff j.1 : Ω) * Polynomial.aeval t (b j) = Polynomial.aeval t (a j) := by
      intro j
      rw [hab j, div_mul_cancel₀ _ (fun h0 => ht_trans ⟨b j, hb j, h0⟩)]
    let B : Polynomial Qbar := ∏ j : Fin (P.natDegree + 1), b j
    have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hb j
    let dPoly : Fin (P.natDegree + 1) → Polynomial Qbar :=
      fun j => a j * ∏ i ∈ Finset.univ.erase j, b i
    have hd_eval : ∀ j : Fin (P.natDegree + 1),
        Polynomial.aeval t (dPoly j) = (P.coeff j.1 : Ω) * Polynomial.aeval t B := by
      intro j
      have hB_split : B = b j * ∏ i ∈ Finset.univ.erase j, b i :=
        (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)).symm
      dsimp only [dPoly]
      rw [map_mul, ← hmul_ab j, hB_split, map_mul, mul_assoc]
    let n : ℕ := P.natDegree
    let lead : Polynomial Qbar := dPoly ⟨n, Nat.lt_succ_self n⟩
    have hlead0 : lead ≠ 0 := by
      intro h0
      have hev := hd_eval ⟨n, Nat.lt_succ_self n⟩
      change Polynomial.aeval t lead = (P.coeff n : Ω) * Polynomial.aeval t B at hev
      rw [h0, map_zero] at hev
      have hBt : Polynomial.aeval t B ≠ 0 := fun h => ht_trans ⟨B, hB0, h⟩
      have hlc : (P.coeff n : Ω) ≠ 0 := by
        have : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
        exact fun h => this (Subtype.ext h)
      exact mul_ne_zero hlc hBt hev.symm
    have hlead_t0 : Polynomial.aeval t lead ≠ 0 := fun h => ht_trans ⟨lead, hlead0, h⟩
    -- Set `u = lead(t) * z`; then `u` is integral over `Qbar[t]`.
    let u : Ω := Polynomial.aeval t lead * z
    have hsum_zero : ∑ j : Fin (n + 1), Polynomial.aeval t (dPoly j) * z ^ j.1 = 0 := by
      have h1 : ∑ j : Fin (n + 1), Polynomial.aeval t (dPoly j) * z ^ j.1 =
          Polynomial.aeval t B * Polynomial.aeval z P := by
        conv_rhs => arg 2; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hd_eval j]
        change (P.coeff j.1 : Ω) * Polynomial.aeval t B * z ^ j.1 =
          Polynomial.aeval t B * ((P.coeff j.1 : Ω) * z ^ j.1)
        ring
      rw [h1, hPz, mul_zero]
    -- Multiply `∑ j, d_j(t) z^j = 0` by `lead(t)^(n - 1)` to make `u = lead(t) * z` monic.
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      have h1 := hsum_zero
      have h2 : ∑ j : Fin (n + 1), Polynomial.aeval t (dPoly j) * z ^ j.1 =
          Polynomial.aeval t lead := by
        rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
        · simp [lead, hn0]
        · intro j _ hne; exfalso; apply hne; ext; omega
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [h2] at h1
      exact hlead_t0 h1
    have hu_monic : u ^ n + ∑ i : Fin n,
        (Polynomial.aeval t (dPoly i.castSucc * lead ^ (n - 1 - i.1))) * u ^ i.1 = 0 := by
      have hmul := congrArg (fun w => Polynomial.aeval t lead ^ (n - 1) * w) hsum_zero
      rw [mul_zero, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, add_comm] at hmul
      rw [← hmul]
      congr 1
      · dsimp only [u, lead]
        rw [show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from rfl, mul_pow, ← mul_assoc, ← pow_succ,
          Nat.sub_add_cancel hn_pos]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [u]
        rw [map_mul, map_pow, mul_pow]
        have hpow_eq : Polynomial.aeval t lead ^ (n - 1 - i.1) * Polynomial.aeval t lead ^ i.1 =
            Polynomial.aeval t lead ^ (n - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc Polynomial.aeval t (dPoly i.castSucc) * Polynomial.aeval t lead ^ (n - 1 - i.1) *
              (Polynomial.aeval t lead ^ i.1 * z ^ i.1)
            = Polynomial.aeval t (dPoly i.castSucc) *
                (Polynomial.aeval t lead ^ (n - 1 - i.1) * Polynomial.aeval t lead ^ i.1) * z ^ i.1 := by ring
          _ = Polynomial.aeval t (dPoly i.castSucc) * Polynomial.aeval t lead ^ (n - 1) * z ^ i.1 := by
                rw [hpow_eq]
          _ = Polynomial.aeval t lead ^ (n - 1) * (Polynomial.aeval t (dPoly i.castSucc) * z ^ i.1) := by ring
    -- At every place `w ≠ v₀`, `w.1 t ≤ 1`, hence `w.1 (poly(t)) ≤ 1`, hence `w.1 u ≤ 1`.
    have hu_le_one : ∀ w : CurvePlace Ω, w ≠ v₀ → w.1 u ≤ 1 := by
      intro w hw
      have hwt : w.1 t ≤ 1 := by
        have h := ht_in w
        dsimp only [E] at h
        rw [Finsupp.single_eq_of_ne hw, WithZero.exp_zero] at h
        exact h
      have hpoly_le : ∀ q : Polynomial Qbar, w.1 (Polynomial.aeval t q) ≤ 1 := by
        intro q
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        have hterm : ∀ j : ℕ, w.1 (algebraMap Qbar Ω (q.coeff j) * t ^ j) ≤ 1 := by
          intro j
          rw [map_mul, map_pow]
          by_cases hcj : q.coeff j = 0
          · simp [hcj]
          · rw [w.2.2 (q.coeff j) hcj, one_mul]
            exact pow_le_one' hwt j
        have hsum : ∀ s : Finset ℕ, w.1 (∑ j ∈ s, algebraMap Qbar Ω (q.coeff j) * t ^ j) ≤ 1 := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons]
            exact le_trans (w.1.map_add _ _) (max_le (hterm a) ih)
        exact hsum _
      exact valuation_le_one_of_monic_root w.1
        (fun i : Fin n => Polynomial.aeval t (dPoly i.castSucc * lead ^ (n - 1 - i.1)))
        (fun i => hpoly_le _) hu_monic
    -- Choose `k : ℕ` with `N ≤ k` and `v₀.1 u ≤ WithZero.exp k`.
    have hk_ex : ∃ k : ℕ, N ≤ (k : ℤ) ∧ v₀.1 u ≤ WithZero.exp (k : ℤ) := by
      by_cases hu0 : v₀.1 u = 0
      · refine ⟨(max N 0).toNat, ?_, by rw [hu0]; exact zero_le⟩
        exact le_trans (le_max_left N 0) (Int.self_le_toNat _)
      · obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hu0
        let k : ℕ := (max N (Multiplicative.toAdd g)).toNat
        have hkN : N ≤ (k : ℤ) := le_trans (le_max_left _ _) (Int.self_le_toNat _)
        have hkg : Multiplicative.toAdd g ≤ (k : ℤ) := le_trans (le_max_right _ _) (Int.self_le_toNat _)
        refine ⟨k, hkN, ?_⟩
        rw [← hg]
        exact WithZero.exp_le_exp.mpr hkg
    rcases hk_ex with ⟨k, hkN, hku⟩
    have hu_in_L : u ∈ rrSpace Ω (Finsupp.single v₀ (k : ℤ)) := by
      intro w
      by_cases hw : w = v₀
      · subst hw; simpa [Finsupp.single_eq_same] using hku
      · rw [Finsupp.single_eq_of_ne hw, WithZero.exp_zero]
        exact hu_le_one w hw
    rw [hrr_eq_poly k hkN] at hu_in_L
    have hu_in_Kt : u ∈ Kt := by
      have hspan_le : Submodule.span Qbar (Set.range (fun i : Fin (k + 1) => t ^ i.1)) ≤
          Kt.toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact pow_mem (IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton t)) i.1
      exact hspan_le hu_in_L
    have hlead_in_Kt : Polynomial.aeval t lead ∈ Kt := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Kt.sum_mem fun j _ => Kt.mul_mem (IntermediateField.algebraMap_mem Kt _) ?_
      exact pow_mem (IntermediateField.subset_adjoin Qbar _ (Set.mem_singleton t)) j
    have hz_eq : z = u / Polynomial.aeval t lead := by
      dsimp only [u]
      rw [mul_div_cancel_left₀ _ hlead_t0]
    rw [hz_eq]
    exact Kt.div_mem hu_in_Kt hlead_in_Kt
  -- Construct the explicit `Qbar`-algebra isomorphism `RatFunc Qbar ≃ₐ[Qbar] Ω` and invert it.
  let φ : Polynomial Qbar →ₐ[Qbar] Ω := Polynomial.aeval t
  have hφ_nzd : nonZeroDivisors (Polynomial Qbar) ≤ Submonoid.comap φ (nonZeroDivisors Ω) := by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h0 => ht_trans ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩
  let ψ : RatFunc Qbar →ₐ[Qbar] Ω := RatFunc.liftAlgHom φ hφ_nzd
  have hψ_surj : Function.Surjective ψ := by
    intro z
    have hz : z ∈ Kt := hKt_top.symm ▸ trivial
    obtain ⟨a, b, hb, hzab⟩ := adjoin_singleton_eq_div ht_trans ⟨z, hz⟩
    refine ⟨algebraMap (Polynomial Qbar) (RatFunc Qbar) a /
      algebraMap (Polynomial Qbar) (RatFunc Qbar) b, ?_⟩
    rw [map_div₀]
    have hψ_alg : ∀ p : Polynomial Qbar, ψ (algebraMap (Polynomial Qbar) (RatFunc Qbar) p) = φ p :=
      fun p => by simp [ψ, RatFunc.liftAlgHom]
    rw [hψ_alg a, hψ_alg b]
    exact hzab.symm
  exact ⟨(AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩).symm⟩

/-- **`RatFunc ℚ̄` Parametrization of Every Nonhyperbolic Curve**:
Every nonhyperbolic absolutely irreducible `g ∈ ℤ[X, Y]` genuinely depending on both variables
admits rational functions `x, y ∈ RatFunc AlgebraicNumbers` generating `RatFunc AlgebraicNumbers`
over `ℚ̄` with `g(x, y) = 0` and at most `r ∈ {1, 2}` places at infinity. -/
theorem nonhyperbolic_exists_ratFunc_param {g : IntBivPoly}
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) :
    ∃ (r : ℕ) (x y : RatFunc Qbar),
      (r = 1 ∨ r = 2) ∧
      (Transcendental Qbar x ∨ Transcendental Qbar y) ∧
      IntermediateField.adjoin Qbar ({x, y} : Set (RatFunc Qbar)) = ⊤ ∧
      MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0 ∧
      { v : CurvePlace (RatFunc Qbar) | 1 < v.1 x ∨ 1 < v.1 y }.encard = r := by
  obtain ⟨r, hr, hct⟩ := genus_eq_zero_of_isNonhyperbolic hdegX hdegY hnh
  rcases hct with ⟨_, Ω, _, _, x, y, htrans, hadj, hon, hgen, hcard⟩
  -- Extract a place `v₀ : CurvePlace Ω` and `halg_all` from `htrans`, `hadj`, `hon`.
  have hplace_and_alg : (∃ v₀ : CurvePlace Ω, True) ∧
      (∀ u : Ω, Transcendental Qbar u →
        Algebra.IsAlgebraic (IntermediateField.adjoin Qbar ({u} : Set Ω)) Ω) := by
    rcases htrans with hx | hy
    · have hy_alg := isAlgebraic_second_of_biv_eq_zero hdegY hx hon
      obtain ⟨v₀, _⟩ := exists_curvePlace_pole_of_transcendental hx hadj hy_alg
      exact ⟨⟨v₀, trivial⟩, fun u hu => isAlgebraic_of_transcendental hx hadj hy_alg hu⟩
    · have hx_alg := isAlgebraic_first_of_biv_eq_zero hdegX hy hon
      have hadj' : IntermediateField.adjoin Qbar ({y, x} : Set Ω) = ⊤ := by
        rw [Set.pair_comm]; exact hadj
      obtain ⟨v₀, _⟩ := exists_curvePlace_pole_of_transcendental hy hadj' hx_alg
      exact ⟨⟨v₀, trivial⟩, fun u hu => isAlgebraic_of_transcendental hy hadj' hx_alg hu⟩
  rcases hplace_and_alg with ⟨⟨v₀, _⟩, halg_all⟩
  obtain ⟨e⟩ := genus_zero_algEquiv_ratFunc hgen v₀ halg_all
  refine ⟨r, e x, e y, hr, ?_, ?_, ?_, ?_⟩
  · rcases htrans with hx | hy
    · left
      intro ⟨p, hp0, hpeval⟩
      apply hx
      refine ⟨p, hp0, ?_⟩
      have h1 : e (Polynomial.aeval x p) = Polynomial.aeval (e x) p := (Polynomial.aeval_algHom_apply e x p).symm
      exact e.injective (h1.trans (hpeval.trans (map_zero e).symm))
    · right
      intro ⟨p, hp0, hpeval⟩
      apply hy
      refine ⟨p, hp0, ?_⟩
      have h1 : e (Polynomial.aeval y p) = Polynomial.aeval (e y) p := (Polynomial.aeval_algHom_apply e y p).symm
      exact e.injective (h1.trans (hpeval.trans (map_zero e).symm))
  · rw [eq_top_iff]
    intro z _
    have hz : e.symm z ∈ IntermediateField.adjoin Qbar ({x, y} : Set Ω) := hadj.symm ▸ trivial
    have hmap : (IntermediateField.adjoin Qbar ({x, y} : Set Ω)).map e.toAlgHom =
        IntermediateField.adjoin Qbar ({e x, e y} : Set (RatFunc Qbar)) := by
      rw [IntermediateField.adjoin_map, Set.image_pair]
      rfl
    rw [← hmap]
    exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
  · have h1 : e (MvPolynomial.aeval ![x, y] (toAlgClosure g)) =
        MvPolynomial.aeval ![e x, e y] (toAlgClosure g) := by
      have hcomp : e.toAlgHom.comp (MvPolynomial.aeval ![x, y]) = MvPolynomial.aeval ![e x, e y] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp
      exact AlgHom.congr_fun hcomp (toAlgClosure g)
    rw [← h1, hon, map_zero]
  · -- Pullback of places along `e : Ω ≃ₐ[Qbar] RatFunc Qbar` gives a bijection between infinite places.
    let pullbackPlace : CurvePlace (RatFunc Qbar) ≃ CurvePlace Ω :=
      { toFun := fun v =>
          ⟨v.1.comap e.toRingHom,
            fun g => let ⟨w, hw⟩ := v.2.1 g; ⟨e.symm w, by simpa [Valuation.comap_apply] using hw⟩,
            fun a ha => by
              change v.1 (e (algebraMap Qbar Ω a)) = 1
              rw [e.commutes]
              exact v.2.2 a ha⟩
        invFun := fun v =>
          ⟨v.1.comap e.symm.toRingHom,
            fun g => let ⟨w, hw⟩ := v.2.1 g; ⟨e w, by simpa [Valuation.comap_apply] using hw⟩,
            fun a ha => by
              change v.1 (e.symm (algebraMap Qbar (RatFunc Qbar) a)) = 1
              rw [e.symm.commutes]
              exact v.2.2 a ha⟩
        left_inv := fun v => by
          apply Subtype.ext; ext w
          simp [Valuation.comap_apply]
        right_inv := fun v => by
          apply Subtype.ext; ext w
          simp [Valuation.comap_apply] }
    have hbij : Set.BijOn pullbackPlace
        { v : CurvePlace (RatFunc Qbar) | 1 < v.1 (e x) ∨ 1 < v.1 (e y) }
        { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y } := by
      refine ⟨?_, pullbackPlace.injective.injOn, ?_⟩
      · intro v hv
        exact hv
      · intro v hv
        refine ⟨pullbackPlace.symm v, ?_, pullbackPlace.apply_symm_apply v⟩
        change 1 < v.1 (e.symm (e x)) ∨ 1 < v.1 (e.symm (e y))
        simpa using hv
    have himg : pullbackPlace '' { v : CurvePlace (RatFunc Qbar) | 1 < v.1 (e x) ∨ 1 < v.1 (e y) } =
        { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y } := hbij.image_eq
    rw [← hcard, ← himg, pullbackPlace.injective.injOn.encard_image]

end Smale5
