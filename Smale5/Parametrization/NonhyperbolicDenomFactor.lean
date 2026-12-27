/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ConicParamPipeline
import Smale5.Arithmetic.FactorHeightBound
import Smale5.Geometry.RatFuncCurve
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Factoring the denominator

One or two geometric points at infinity restrict the denominator to powers of linear
factors or a quadratic factor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial
open scoped Classical

private abbrev Qbar := AlgebraicNumbers
private abbrev QbarFun := RatFunc AlgebraicNumbers

/-! ### 1. Dehomogenization of Homogeneous Binary Forms -/

/-- Dehomogenization `C(X, 1) ∈ ℤ[X]` of a bivariate integer polynomial `C ∈ ℤ[u, v]`. -/
def dehomog (C : IntBivPoly) : ℤ[X] :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (1 : ℤ[X])] C

/-- Evaluation of a bivariate integer polynomial at `(x, y) ∈ ℚ̄ × ℚ̄`. -/
def evalQbar (P : IntBivPoly) (x y : Qbar) : Qbar :=
  MvPolynomial.aeval ![x, y] (toAlgClosure P)

/-- Projective roots of a binary form `C ∈ ℤ[u, v]` over `ℚ̄`, represented in `Option ℚ̄`
where `none` denotes `[1 : 0]` and `some t` denotes `[t : 1]`. -/
def projRoots (C : IntBivPoly) : Set (Option Qbar) :=
  { pt | match pt with
    | none => evalQbar C 1 0 = 0
    | some t => evalQbar C t 1 = 0 }

lemma dehomog_monomial (e : Fin 2 →₀ ℕ) (a : ℤ) :
    dehomog (MvPolynomial.monomial e a) = Polynomial.monomial (e 0) a := by
  unfold dehomog
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.C_mul_X_pow_eq_monomial]

lemma dehomog_eq_sum_range {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) :
    dehomog C = ∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (coeffIJ C i (N - i)) := by
  have hsum : C = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.monomial (monomialExp i (N - i)) (coeffIJ C i (N - i)) := by
    ext e
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hdeg : e 0 + e 1 = N
    · have hi_mem : e 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (e 0)]
      · have heq : monomialExp (e 0) (N - e 0) = e := by
          ext k; fin_cases k
          · simp [monomialExp]
          · simp [monomialExp]; omega
        rw [ite_eq_left heq]
        simp [coeffIJ, heq]
      · intro i _ hne
        rw [ite_eq_right]
        intro heq
        apply hne
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simpa [monomialExp] using h0
      · intro hnot; exact False.elim (hnot hi_mem)
    · have hc0 : C.coeff e = 0 := by
        by_contra hne
        have hd := hC hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
        simp at hd
        omega
      rw [hc0, eq_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_right]
      intro heq
      apply hdeg
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [monomialExp] at h0 h1
      omega
  conv_lhs => rw [hsum]
  unfold dehomog
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dehomog (MvPolynomial.monomial (monomialExp i (N - i)) (coeffIJ C i (N - i))) = _
  rw [dehomog_monomial]
  simp [monomialExp]

lemma coeff_dehomog_of_isHomogeneous {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) (i : ℕ) :
    (dehomog C).coeff i = if i ≤ N then coeffIJ C i (N - i) else 0 := by
  rw [dehomog_eq_sum_range hC, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hi : i ≤ N
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : j ≠ i := by omega
    simp [hne]

lemma dehomog_natDegree_le {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) :
    (dehomog C).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_dehomog_of_isHomogeneous hC i, ite_eq_right (by omega)]

lemma maxCoeff1_dehomog_le {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) :
    maxCoeff1 (dehomog C) ≤ maxCoeff2 C := by
  unfold maxCoeff1
  refine Finset.sup_le fun i _ => ?_
  rw [coeff_dehomog_of_isHomogeneous hC i]
  split_ifs with hi
  · by_cases hmem : monomialExp i (N - i) ∈ C.support
    · exact Finset.le_sup (f := fun e => (C.coeff e).natAbs) hmem
    · rw [MvPolynomial.mem_support_iff, not_not] at hmem
      simp [coeffIJ, hmem]
  · simp

lemma evalInt_eq_sum_dehomog {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) (u v : ℤ) :
    evalInt C u v = ∑ i ∈ Finset.range (N + 1), (dehomog C).coeff i * u ^ i * v ^ (N - i) := by
  have hsum : C = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.monomial (monomialExp i (N - i)) (coeffIJ C i (N - i)) := by
    ext e
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hdeg : e 0 + e 1 = N
    · have hi_mem : e 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (e 0)]
      · have heq : monomialExp (e 0) (N - e 0) = e := by
          ext k; fin_cases k
          · simp [monomialExp]
          · simp [monomialExp]; omega
        rw [ite_eq_left heq]; simp [coeffIJ, heq]
      · intro i _ hne; rw [ite_eq_right]; intro heq; apply hne
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa [monomialExp] using h0
      · intro hnot; exact False.elim (hnot hi_mem)
    · have hc0 : C.coeff e = 0 := by
        by_contra hne
        have hd := hC hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
        simp at hd; omega
      rw [hc0, eq_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_right]; intro heq; apply hdeg
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [monomialExp] at h0 h1; omega
  conv_lhs => rw [hsum]
  unfold evalInt
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_dehomog_of_isHomogeneous hC i, ite_eq_left hi']
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [monomialExp, mul_assoc]

lemma evalQbar_eq_sum_dehomog {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) (u v : Qbar) :
    evalQbar C u v =
      ∑ i ∈ Finset.range (N + 1), (((dehomog C).coeff i : ℤ) : Qbar) * u ^ i * v ^ (N - i) := by
  have hsum : C = ∑ i ∈ Finset.range (N + 1),
      MvPolynomial.monomial (monomialExp i (N - i)) (coeffIJ C i (N - i)) := by
    ext e
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hdeg : e 0 + e 1 = N
    · have hi_mem : e 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (e 0)]
      · have heq : monomialExp (e 0) (N - e 0) = e := by
          ext k; fin_cases k
          · simp [monomialExp]
          · simp [monomialExp]; omega
        rw [ite_eq_left heq]; simp [coeffIJ, heq]
      · intro i _ hne; rw [ite_eq_right]; intro heq; apply hne
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa [monomialExp] using h0
      · intro hnot; exact False.elim (hnot hi_mem)
    · have hc0 : C.coeff e = 0 := by
        by_contra hne
        have hd := hC hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
        simp at hd; omega
      rw [hc0, eq_comm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_right]; intro heq; apply hdeg
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [monomialExp] at h0 h1; omega
  conv_lhs => rw [hsum]
  unfold evalQbar toAlgClosure
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_dehomog_of_isHomogeneous hC i, ite_eq_left hi']
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [monomialExp, mul_assoc]

lemma dehomog_ne_zero {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) (hC0 : C ≠ 0) :
    dehomog C ≠ 0 := by
  intro h0
  apply hC0
  ext e
  by_cases hdeg : e 0 + e 1 = N
  · have hc := congrArg (fun p : ℤ[X] => p.coeff (e 0)) h0
    rw [Polynomial.coeff_zero, coeff_dehomog_of_isHomogeneous hC (e 0), ite_eq_left (by omega)] at hc
    have heq : monomialExp (e 0) (N - e 0) = e := by
      ext k; fin_cases k
      · simp [monomialExp]
      · simp [monomialExp]; omega
    simpa [coeffIJ, heq] using hc
  · by_contra hne
    have hd := hC hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp at hd; omega

lemma evalQbar_t_one_eq_aeval_dehomog (C : IntBivPoly) (t : Qbar) :
    evalQbar C t 1 = Polynomial.aeval t ((dehomog C).map (Int.castRingHom Qbar)) := by
  unfold evalQbar toAlgClosure dehomog
  have hcomp :
      ((Polynomial.aeval t).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom Qbar))).comp
        (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : ℤ[X])]) =
      (MvPolynomial.aeval ![t, (1 : Qbar)]).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom Qbar)) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i; fin_cases i <;> simp
  exact (RingHom.congr_fun hcomp C).symm

lemma evalQbar_one_zero_eq_coeff {C : IntBivPoly} {N : ℕ} (hC : C.IsHomogeneous N) :
    evalQbar C 1 0 = (((dehomog C).coeff N : ℤ) : Qbar) := by
  rw [evalQbar_eq_sum_dehomog hC 1 0, Finset.sum_eq_single N]
  · simp
  · intro i hi hne
    have hi' : i < N := by
      have := Finset.mem_range.mp hi; omega
    have hpos : 0 < N - i := by omega
    rw [zero_pow (by omega), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))

lemma evalQbar_one_zero_eq_zero_iff {C : IntBivPoly} {N : ℕ}
    (hC : C.IsHomogeneous N) (hC0 : C ≠ 0) :
    evalQbar C 1 0 = 0 ↔ (dehomog C).natDegree < N := by
  rw [evalQbar_one_zero_eq_coeff hC, Int.cast_eq_zero]
  have hle : (dehomog C).natDegree ≤ N := dehomog_natDegree_le hC
  have hne : dehomog C ≠ 0 := dehomog_ne_zero hC hC0
  constructor
  · intro hc0
    by_contra hge
    have heq : (dehomog C).natDegree = N := by omega
    rw [← heq] at hc0
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hc0
  · intro hlt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

lemma evalQbar_int_eq (P : IntBivPoly) (u v : ℤ) :
    evalQbar P (u : Qbar) (v : Qbar) = ((evalInt P u v : ℤ) : Qbar) := by
  unfold evalQbar toAlgClosure evalInt
  have hcomp :
      (MvPolynomial.aeval ![(u : Qbar), (v : Qbar)]).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom Qbar)) =
      (Int.castRingHom Qbar).comp (MvPolynomial.eval ![u, v]) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp P

lemma evalQbar_smul_of_isHomogeneous {P : IntBivPoly} {N : ℕ} (hP : P.IsHomogeneous N)
    (c u v : Qbar) :
    evalQbar P (c * u) (c * v) = c ^ N * evalQbar P u v := by
  rw [evalQbar_eq_sum_dehomog hP (c * u) (c * v), evalQbar_eq_sum_dehomog hP u v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  have hpow : c ^ i * c ^ (N - i) = c ^ N := by rw [← pow_add, Nat.add_sub_cancel' hi']
  calc (((dehomog P).coeff i : ℤ) : Qbar) * (c ^ i * u ^ i) * (c ^ (N - i) * v ^ (N - i))
      = (c ^ i * c ^ (N - i)) * ((((dehomog P).coeff i : ℤ) : Qbar) * u ^ i * v ^ (N - i)) := by ring
    _ = c ^ N * ((((dehomog P).coeff i : ℤ) : Qbar) * u ^ i * v ^ (N - i)) := by rw [hpow]

/-! ### 2. Pole-to-Projective-Root Injection in `RatFunc ℚ̄` -/

private def toRatQbar (p : ℤ[X]) : QbarFun :=
  algebraMap (Polynomial Qbar) QbarFun (p.map (Int.castRingHom Qbar))

/-- **Pole-to-Projective-Root Injection**:
If homogeneous degree-`N` binary forms `(A, B, C)` (`C ≠ 0`) have no common projective root
over `ℚ̄`, then every projective root of `C` induces a distinct pole of
`x = A(t, 1) / C(t, 1)` or `y = B(t, 1) / C(t, 1)` in `RatFunc ℚ̄`.
Consequently, `(projRoots C).encard ≤ { v | 1 < v.1 x ∨ 1 < v.1 y }.encard`. -/
theorem projRoots_encard_le_placesAtInf {A B C : IntBivPoly} {N : ℕ}
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC0 : C ≠ 0)
    (hcop : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B) :
    let x : QbarFun := toRatQbar (dehomog A) / toRatQbar (dehomog C)
    let y : QbarFun := toRatQbar (dehomog B) / toRatQbar (dehomog C)
    (projRoots C).encard ≤ { v : CurvePlace QbarFun | 1 < v.1 x ∨ 1 < v.1 y }.encard := by
  intro x y
  let f : Option Qbar → CurvePlace QbarFun := fun pt =>
    match pt with
    | none => ratFuncPlaceInf
    | some t => ratFuncPlaceFin t
  have hf_inj : Function.Injective f := by
    intro pt₁ pt₂ h
    cases pt₁ with
    | none =>
      cases pt₂ with
      | none => rfl
      | some t₂ => exact False.elim (ratFuncPlaceFin_ne_inf t₂ h.symm)
    | some t₁ =>
      cases pt₂ with
      | none => exact False.elim (ratFuncPlaceFin_ne_inf t₁ h)
      | some t₂ => exact congrArg some (ratFuncPlaceFin_injective h)
  have hC_dehomog_ne : dehomog C ≠ 0 := dehomog_ne_zero hC hC0
  have hC_map_ne : (dehomog C).map (Int.castRingHom Qbar) ≠ 0 := by
    intro h0
    apply hC_dehomog_ne
    exact Polynomial.map_injective (Int.castRingHom Qbar) Int.cast_injective
      (h0.trans (Polynomial.map_zero _).symm)
  have hf_maps : Set.MapsTo f (projRoots C) { v : CurvePlace QbarFun | 1 < v.1 x ∨ 1 < v.1 y } := by
    intro pt hpt
    cases pt with
    | none =>
      have hdegC : ((dehomog C).map (Int.castRingHom Qbar)).natDegree < N := by
        rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
        exact (evalQbar_one_zero_eq_zero_iff hC hC0).mp hpt
      have hnot := hcop none hpt
      rcases hnot with hA_ne | hB_ne
      · left
        have hA0 : A ≠ 0 := by
          intro h0; apply hA_ne; change evalQbar A 1 0 = 0; simp [evalQbar, toAlgClosure, h0]
        have hA_dehomog_ne : dehomog A ≠ 0 := dehomog_ne_zero hA hA0
        have hA_map_ne : (dehomog A).map (Int.castRingHom Qbar) ≠ 0 := fun h0 =>
          hA_dehomog_ne (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
        have hdegA : ((dehomog A).map (Int.castRingHom Qbar)).natDegree = N := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
          have hle := dehomog_natDegree_le hA
          have hnotlt : ¬ (dehomog A).natDegree < N := by
            intro hlt; exact hA_ne ((evalQbar_one_zero_eq_zero_iff hA hA0).mpr hlt)
          omega
        change 1 < ratFuncPlaceInf.1 (toRatQbar (dehomog A) / toRatQbar (dehomog C))
        rw [map_div₀]
        unfold toRatQbar
        rw [ratFuncPlaceInf_toRat _ hA_map_ne, ratFuncPlaceInf_toRat _ hC_map_ne,
          ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      · right
        have hB0 : B ≠ 0 := by
          intro h0; apply hB_ne; change evalQbar B 1 0 = 0; simp [evalQbar, toAlgClosure, h0]
        have hB_dehomog_ne : dehomog B ≠ 0 := dehomog_ne_zero hB hB0
        have hB_map_ne : (dehomog B).map (Int.castRingHom Qbar) ≠ 0 := fun h0 =>
          hB_dehomog_ne (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
        have hdegB : ((dehomog B).map (Int.castRingHom Qbar)).natDegree = N := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
          have hle := dehomog_natDegree_le hB
          have hnotlt : ¬ (dehomog B).natDegree < N := by
            intro hlt; exact hB_ne ((evalQbar_one_zero_eq_zero_iff hB hB0).mpr hlt)
          omega
        change 1 < ratFuncPlaceInf.1 (toRatQbar (dehomog B) / toRatQbar (dehomog C))
        rw [map_div₀]
        unfold toRatQbar
        rw [ratFuncPlaceInf_toRat _ hB_map_ne, ratFuncPlaceInf_toRat _ hC_map_ne,
          ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
    | some t =>
      have hCt : Polynomial.aeval t ((dehomog C).map (Int.castRingHom Qbar)) = 0 := by
        rw [← evalQbar_t_one_eq_aeval_dehomog]; exact hpt
      have hC_mult_pos : 1 ≤ Polynomial.rootMultiplicity t ((dehomog C).map (Int.castRingHom Qbar)) := by
        have hroot : Polynomial.IsRoot ((dehomog C).map (Int.castRingHom Qbar)) t := by
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hCt
        have hpos := (Polynomial.rootMultiplicity_pos hC_map_ne).mpr hroot
        omega
      have hnot := hcop (some t) hpt
      rcases hnot with hA_ne | hB_ne
      · left
        have hAt : Polynomial.aeval t ((dehomog A).map (Int.castRingHom Qbar)) ≠ 0 := by
          rw [← evalQbar_t_one_eq_aeval_dehomog]; exact hA_ne
        have hA_map_ne : (dehomog A).map (Int.castRingHom Qbar) ≠ 0 := by
          intro h0; apply hAt; simp [h0]
        have hA_mult_zero : Polynomial.rootMultiplicity t ((dehomog A).map (Int.castRingHom Qbar)) = 0 := by
          apply Polynomial.rootMultiplicity_eq_zero
          intro hroot
          apply hAt
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hroot
        change 1 < (ratFuncPlaceFin t).1 (toRatQbar (dehomog A) / toRatQbar (dehomog C))
        rw [map_div₀]
        unfold toRatQbar
        rw [ratFuncPlaceFin_toRat t _ hA_map_ne, ratFuncPlaceFin_toRat t _ hC_map_ne,
          hA_mult_zero, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      · right
        have hBt : Polynomial.aeval t ((dehomog B).map (Int.castRingHom Qbar)) ≠ 0 := by
          rw [← evalQbar_t_one_eq_aeval_dehomog]; exact hB_ne
        have hB_map_ne : (dehomog B).map (Int.castRingHom Qbar) ≠ 0 := by
          intro h0; apply hBt; simp [h0]
        have hB_mult_zero : Polynomial.rootMultiplicity t ((dehomog B).map (Int.castRingHom Qbar)) = 0 := by
          apply Polynomial.rootMultiplicity_eq_zero
          intro hroot
          apply hBt
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hroot
        change 1 < (ratFuncPlaceFin t).1 (toRatQbar (dehomog B) / toRatQbar (dehomog C))
        rw [map_div₀]
        unfold toRatQbar
        rw [ratFuncPlaceFin_toRat t _ hB_map_ne, ratFuncPlaceFin_toRat t _ hC_map_ne,
          hB_mult_zero, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
  calc (projRoots C).encard
      = (f '' projRoots C).encard := (hf_inj.injOn.encard_image).symm
    _ ≤ { v : CurvePlace QbarFun | 1 < v.1 x ∨ 1 < v.1 y }.encard :=
        Set.encard_le_encard hf_maps.image_subset

/-- Any set `S` with `S.encard ≤ 2` is contained in a pair `{a, b}` (when the ambient type is nonempty). -/
lemma exists_subset_pair_of_encard_le_two {α : Type*} [Nonempty α] {S : Set α}
    (hcard : S.encard ≤ 2) :
    ∃ a b : α, S ⊆ {a, b} := by
  by_cases h0 : S = ∅
  · rcases ‹Nonempty α› with ⟨a⟩
    exact ⟨a, a, by simp [h0]⟩
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : (S \ {a}) = ∅
    · refine ⟨a, a, fun x hx => ?_⟩
      by_contra hne
      have : x ∈ S \ {a} := ⟨hx, fun hxa => hne (Or.inl hxa)⟩
      rw [h1] at this; exact this
    · obtain ⟨b, hb, hba⟩ := Set.nonempty_iff_ne_empty.mpr h1
      refine ⟨a, b, fun x hx => ?_⟩
      by_contra hnot
      have hxa : x ≠ a := fun h => hnot (Or.inl h)
      have hxb : x ≠ b := fun h => hnot (Or.inr h)
      have hsub : ({a, b, x} : Set α) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, x} : Set α).encard = 3 := by
        rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
        · norm_num
        · exact hxb.symm
        · intro hmem
          rcases hmem with rfl | rfl
          · exact hba rfl
          · exact hxa rfl
      have hle := Set.encard_le_encard hsub
      rw [h3] at hle
      have : (3 : ENat) ≤ 2 := le_trans hle hcard
      norm_num at this

/-! ### 3. Univariate Integer Polynomial Factorization for `≤ 2` Roots in `ℚ̄` -/

private lemma int_map_Qbar_eq (p : ℤ[X]) :
    p.map (Int.castRingHom Qbar) = (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ Qbar) := by
  rw [Polynomial.map_map]
  congr 1

private lemma isPrimitive_pow {p : ℤ[X]} (hp : p.IsPrimitive) (n : ℕ) : (p ^ n).IsPrimitive := by
  induction n with
  | zero => simp [Polynomial.isPrimitive_one]
  | succ k ih => rw [pow_succ]; exact ih.mul hp

private lemma coeff_mul_add_of_natDegree_le {R : Type*} [Semiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by
        by_contra hle
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma rat_linear_to_int_prim (r : ℚ) :
    ∃ (α β : ℤ), α ≠ 0 ∧ (Polynomial.C α * X + Polynomial.C β).IsPrimitive ∧
      ((Polynomial.C α * X + Polynomial.C β).map (Int.castRingHom ℚ)) =
        Polynomial.C (α : ℚ) * (X - Polynomial.C r) := by
  let α : ℤ := (r.den : ℤ)
  let β : ℤ := -r.num
  have hα_ne : α ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  have hcop : IsCoprime α β := by
    have hg : Nat.gcd r.num.natAbs r.den = 1 := r.reduced
    have hcop' : IsCoprime (r.den : ℤ) r.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hg
    exact hcop'.neg_right
  have hprim : (Polynomial.C α * X + Polynomial.C β).IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro d hd
    rcases hd with ⟨q, hq⟩
    have h0 : d ∣ β := ⟨q.coeff 0, by
      have hc := congrArg (fun f : ℤ[X] => f.coeff 0) hq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        zero_add, Polynomial.coeff_C_zero] at hc
      exact hc⟩
    have h1 : d ∣ α := ⟨q.coeff 1, by
      have hc := congrArg (fun f : ℤ[X] => f.coeff 1) hq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, add_zero] at hc
      exact hc⟩
    rcases hcop with ⟨u, v, huv⟩
    exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h0 v))
  refine ⟨α, β, hα_ne, hprim, ?_⟩
  ext k
  cases k with
  | zero =>
    simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, zero_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_sub, zero_sub, mul_neg]
    simp only [eq_intCast]
    dsimp only [α, β]
    have hr : (r.den : ℚ) * r = (r.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num r
    push_cast
    linarith
  | succ k =>
    cases k with
    | zero =>
      rw [Polynomial.coeff_map]
      change (Int.castRingHom ℚ) ((Polynomial.C α * X + Polynomial.C β).coeff 1) =
        (Polynomial.C (α : ℚ) * (X - Polynomial.C r)).coeff 1
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, add_zero,
        Polynomial.coeff_sub, sub_zero]
      simp only [eq_intCast]
    | succ k =>
      have hX : (X : ℤ[X]).coeff (k + 2) = 0 := Polynomial.coeff_X_of_ne_one (by omega)
      have hXQ : (X : ℚ[X]).coeff (k + 2) = 0 := Polynomial.coeff_X_of_ne_one (by omega)
      simp only [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_sub, Polynomial.coeff_C_succ, hX, hXQ, mul_zero, add_zero, sub_zero,
        map_zero]

private lemma rat_quad_to_int_prim (b c : ℚ) :
    ∃ (α β γ : ℤ), α ≠ 0 ∧ (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ).IsPrimitive ∧
      ((Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ).map (Int.castRingHom ℚ)) =
        Polynomial.C (α : ℚ) * (X ^ 2 + Polynomial.C b * X + Polynomial.C c) := by
  let D : ℤ := (b.den : ℤ) * (c.den : ℤ)
  have hD_pos : 0 < D := by
    have hb : 0 < (b.den : ℤ) := by exact_mod_cast b.den_pos
    have hc : 0 < (c.den : ℤ) := by exact_mod_cast c.den_pos
    exact mul_pos hb hc
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  let a0 : ℤ := D
  let b0 : ℤ := b.num * (c.den : ℤ)
  let c0 : ℤ := c.num * (b.den : ℤ)
  let Q0 : ℤ[X] := Polynomial.C a0 * X ^ 2 + Polynomial.C b0 * X + Polynomial.C c0
  have hQ0_map : Q0.map (Int.castRingHom ℚ) =
      Polynomial.C (D : ℚ) * (X ^ 2 + Polynomial.C b * X + Polynomial.C c) := by
    have hb : (b.den : ℚ) * b = (b.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num b
    have hc : (c.den : ℚ) * c = (c.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num c
    ext k
    rcases k with _ | _ | _ | k
    · simp only [Q0, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
        OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, zero_add]
      simp only [eq_intCast]
      dsimp only [D, c0]
      push_cast
      linear_combination -(b.den : ℚ) * hc
    · rw [Polynomial.coeff_map]
      change (Int.castRingHom ℚ) (Q0.coeff 1) =
        (Polynomial.C (D : ℚ) * (X ^ 2 + Polynomial.C b * X + Polynomial.C c)).coeff 1
      simp only [Q0, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
        OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
      simp only [eq_intCast]
      dsimp only [D, b0]
      push_cast
      linear_combination -(c.den : ℚ) * hb
    · rw [Polynomial.coeff_map]
      change (Int.castRingHom ℚ) (Q0.coeff 2) =
        (Polynomial.C (D : ℚ) * (X ^ 2 + Polynomial.C b * X + Polynomial.C c)).coeff 2
      simp only [Q0, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1),
        Polynomial.coeff_C_succ, ↓reduceIte, mul_one, mul_zero, add_zero]
      simp only [eq_intCast, a0]
    · have hX : (X : ℤ[X]).coeff (k + 3) = 0 := Polynomial.coeff_X_of_ne_one (by omega)
      have hXQ : (X : ℚ[X]).coeff (k + 3) = 0 := Polynomial.coeff_X_of_ne_one (by omega)
      simp only [Q0, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_succ, hX, hXQ,
        ite_eq_right (by omega : k + 3 ≠ 2), mul_zero, add_zero, map_zero]
  have hQ0_ne : Q0 ≠ 0 := by
    intro h0
    have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) h0
    rw [Polynomial.map_zero, hQ0_map] at hm
    have hcoeff := congrArg (fun p : ℚ[X] => p.coeff 2) hm
    simp at hcoeff
    exact hD_ne (Int.cast_eq_zero.mp hcoeff)
  let Q := Q0.primPart
  have hQ_prim : Q.IsPrimitive := Q0.isPrimitive_primPart
  have hcont_ne : Q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp hQ0_ne
  have hQ_eq : Polynomial.C Q0.content * Q = Q0 := (Polynomial.eq_C_content_mul_primPart Q0).symm
  have hQ_deg : Q.natDegree = 2 := by
    have hQ0_deg : Q0.natDegree = 2 := by
      have hm := congrArg Polynomial.natDegree hQ0_map
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hD_ne)] at hm
      have hdeg2 : (X ^ 2 + Polynomial.C b * X + Polynomial.C c : ℚ[X]).natDegree = 2 := by
        compute_degree!
      omega
    have h1 := congrArg Polynomial.natDegree hQ_eq
    rw [Polynomial.natDegree_C_mul hcont_ne] at h1
    omega
  let α := Q.coeff 2
  let β := Q.coeff 1
  let γ := Q.coeff 0
  have hQ_form : Q = Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ := by
    ext k
    rcases k with _ | _ | _ | k
    · simp only [γ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, OfNat.zero_ne_ofNat, ↓reduceIte,
        mul_zero, zero_add]
    · simp only [β, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_one, Polynomial.coeff_C_succ, OfNat.one_ne_ofNat, ↓reduceIte,
        mul_zero, zero_add, add_zero, mul_one]
    · simp only [α, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
        ↓reduceIte, mul_one, mul_zero, add_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k + 3)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_of_ne_one (by omega : k + 3 ≠ 1), Polynomial.coeff_C_succ,
        ite_eq_right (by omega : k + 3 ≠ 2), mul_zero, add_zero]
  have hα_ne : α ≠ 0 := by
    have : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, mul_zero] at hQ_eq; exact hQ0_ne hQ_eq.symm)
    rwa [hQ_deg] at this
  have hcont_mul : Q0.content * α = D := by
    have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hQ_eq
    simp only [Q0, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
      ↓reduceIte, mul_one, mul_zero, add_zero] at hc
    exact hc
  refine ⟨α, β, γ, hα_ne, hQ_form ▸ hQ_prim, ?_⟩
  rw [← hQ_form]
  have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hQ_eq
  rw [Polynomial.map_mul, Polynomial.map_C, hQ0_map] at h1
  have hcontQ : (Q0.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
  have hDQ : (D : ℚ) = (Q0.content : ℚ) * (α : ℚ) := by exact_mod_cast hcont_mul.symm
  rw [hDQ, Polynomial.C_mul, mul_assoc] at h1
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcontQ) h1

/-- If `p : ℤ[X]` (`p ≠ 0`, `1 ≤ p.natDegree`) has every root in `ℚ̄` equal to `t`, then
`p = C c₀ * (C α * X + C β) ^ p.natDegree` with `α ≠ 0`, `c₀ ≠ 0`, `|c₀| ≤ maxCoeff1 p`, and
`(C α * X + C β) ∣ p`. -/
private lemma int_poly_eq_const_mul_linear_pow_of_one_root {p : ℤ[X]} (hp0 : p ≠ 0)
    (hdeg : 1 ≤ p.natDegree) {t : Qbar}
    (hroots : ∀ z : Qbar, Polynomial.aeval z (p.map (Int.castRingHom Qbar)) = 0 → z = t) :
    ∃ c₀ α β : ℤ, c₀ ≠ 0 ∧ α ≠ 0 ∧
      p = Polynomial.C c₀ * (Polynomial.C α * X + Polynomial.C β) ^ p.natDegree ∧
      c₀.natAbs ≤ maxCoeff1 p ∧
      (Polynomial.C α * X + Polynomial.C β) ∣ p := by
  set d := p.natDegree
  let pQbar : Polynomial Qbar := p.map (Int.castRingHom Qbar)
  have hpQbar_ne : pQbar ≠ 0 := fun h0 =>
    hp0 (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  have hpQbar_deg : pQbar.natDegree = d := Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hsplit : pQbar.Splits := IsAlgClosed.splits pQbar
  have hroots_eq : pQbar.roots = Multiset.replicate d t := by
    have hcard : pQbar.roots.card = d := by
      rw [← hpQbar_deg, Polynomial.Splits.natDegree_eq_card_roots hsplit]
    rw [Multiset.eq_replicate]
    refine ⟨hcard, fun z hz => ?_⟩
    have hroot : pQbar.IsRoot z := (Polynomial.mem_roots hpQbar_ne).mp hz
    exact hroots z (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hroot)
  have hpQbar_eq : pQbar = Polynomial.C pQbar.leadingCoeff * (X - Polynomial.C t) ^ d := by
    have hcard : pQbar.roots.card = pQbar.natDegree :=
      (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
    have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
    rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at h
    exact h
  -- Extract `t ∈ ℚ` from the coefficient of `X^(d-1)`.
  have ht_rat : ∃ r : ℚ, (r : Qbar) = t := by
    have hc := congrArg (fun q : Polynomial Qbar => q.coeff (d - 1)) hpQbar_eq
    have hcoeff_pow : ((X - Polynomial.C t) ^ d).coeff (d - 1) = -((d : Qbar) * t) := by
      have hsub : X - Polynomial.C t = X + Polynomial.C (-t) := by rw [map_neg, sub_eq_add_neg]
      rw [hsub, add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - 1)]
      · have hd1 : d - (d - 1) = 1 := by omega
        rw [hd1, pow_one, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
          mul_comm (X ^ (d - 1)), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hd1, Nat.choose_one_right]
        ring
      · intro i hi hne
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
          mul_comm (X ^ i), Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hne h.symm)]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [Polynomial.coeff_C_mul, hcoeff_pow] at hc
    have hlc : pQbar.leadingCoeff = ((p.leadingCoeff : ℤ) : Qbar) := by
      rw [Polynomial.leadingCoeff, hpQbar_deg, Polynomial.coeff_map, Polynomial.leadingCoeff]
      rfl
    have hcm1 : pQbar.coeff (d - 1) = ((p.coeff (d - 1) : ℤ) : Qbar) := by
      rw [Polynomial.coeff_map]; rfl
    rw [hlc, hcm1] at hc
    have hlc_ne : (p.leadingCoeff : ℤ) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    let r : ℚ := -((p.coeff (d - 1) : ℚ) / ((d : ℚ) * (p.leadingCoeff : ℚ)))
    refine ⟨r, ?_⟩
    have hdenom : ((d : ℚ) * (p.leadingCoeff : ℚ) : Qbar) ≠ 0 := by
      have hneQ : (d : ℚ) * (p.leadingCoeff : ℚ) ≠ 0 :=
        mul_ne_zero hd_ne (Int.cast_ne_zero.mpr hlc_ne)
      exact_mod_cast hneQ
    apply mul_left_cancel₀ hdenom
    have hr_mul : ((d : ℚ) * (p.leadingCoeff : ℚ)) * r = -(p.coeff (d - 1) : ℚ) := by
      dsimp only [r]
      field_simp [hd_ne, Int.cast_ne_zero.mpr hlc_ne]
    have hr_mul' : ((d : Qbar) * ((p.leadingCoeff : ℤ) : Qbar)) * (r : Qbar) =
        -((p.coeff (d - 1) : ℤ) : Qbar) := by
      have hcast := congrArg (algebraMap ℚ Qbar) hr_mul
      simpa using hcast
    calc ((d : ℚ) * (p.leadingCoeff : ℚ) : Qbar) * (r : Qbar)
        = ((d : Qbar) * ((p.leadingCoeff : ℤ) : Qbar)) * (r : Qbar) := by push_cast; rfl
      _ = -((p.coeff (d - 1) : ℤ) : Qbar) := hr_mul'
      _ = -(((p.leadingCoeff : ℤ) : Qbar) * -((d : Qbar) * t)) := by rw [hc]
      _ = ((d : ℚ) * (p.leadingCoeff : ℚ) : Qbar) * t := by push_cast; ring
  rcases ht_rat with ⟨r, rfl⟩
  obtain ⟨α, β, hα_ne, hL_prim, hL_map⟩ := rat_linear_to_int_prim r
  let L : ℤ[X] := Polynomial.C α * X + Polynomial.C β
  -- Over `ℚ[X]`, `p = C (lc / α^d) * L^d`, so `L^d ∣ p` in `ℚ[X]`, hence by Gauss's Lemma in `ℤ[X]`.
  have hLd_prim : (L ^ d).IsPrimitive := isPrimitive_pow hL_prim d
  have hLd_dvd_Q : (L ^ d).map (Int.castRingHom ℚ) ∣ p.map (Int.castRingHom ℚ) := by
    have hmap_eq : p.map (Int.castRingHom ℚ) =
        Polynomial.C ((p.leadingCoeff : ℚ) / (α : ℚ) ^ d) * (L ^ d).map (Int.castRingHom ℚ) := by
      apply Polynomial.map_injective (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective
      rw [← int_map_Qbar_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_pow, hL_map, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mul_pow, ← mul_assoc,
        ← Polynomial.C_pow, ← Polynomial.C_mul, ← map_pow, ← map_mul]
      have hαQ : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα_ne
      rw [div_mul_cancel₀ _ (pow_ne_zero d hαQ)]
      have hlc : pQbar.leadingCoeff = (algebraMap ℚ Qbar) (p.leadingCoeff : ℚ) := by
        rw [Polynomial.leadingCoeff, hpQbar_deg, Polynomial.coeff_map, Polynomial.leadingCoeff]
        simp [d]
      rw [← hlc]
      exact hpQbar_eq
    exact ⟨Polynomial.C ((p.leadingCoeff : ℚ) / (α : ℚ) ^ d), by rw [hmap_eq, mul_comm]⟩
  have hLd_dvd_Z : L ^ d ∣ p :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hLd_prim).mpr hLd_dvd_Q
  rcases hLd_dvd_Z with ⟨q, hpq⟩
  have hL_deg : L.natDegree = 1 := by
    have h1 := congrArg Polynomial.natDegree hL_map
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hα_ne), Polynomial.natDegree_X_sub_C] at h1
    exact h1
  have hLd_deg : (L ^ d).natDegree = d := by
    rw [Polynomial.natDegree_pow, hL_deg, mul_one]
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpq; exact hp0 hpq
  have hLd_ne : L ^ d ≠ 0 := by intro h0; rw [h0, zero_mul] at hpq; exact hp0 hpq
  have hq_deg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hpq
    rw [Polynomial.natDegree_mul hLd_ne hq_ne, hLd_deg] at h1
    omega
  let c₀ : ℤ := q.coeff 0
  have hq_eq : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hc₀_ne : c₀ ≠ 0 := by intro h0; apply hq_ne; rw [hq_eq, h0, map_zero]
  have hp_eq : p = Polynomial.C c₀ * L ^ d := by rw [hpq, hq_eq, mul_comm]
  have hc₀_le : c₀.natAbs ≤ maxCoeff1 p := by
    have hlc : p.coeff d = c₀ * α ^ d := by
      have h1 := congrArg (fun f : ℤ[X] => f.leadingCoeff) hp_eq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at h1
      have hL_lc : L.leadingCoeff = α := by
        rw [Polynomial.leadingCoeff, hL_deg]
        simp only [L, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C_succ, add_zero]
      rw [hL_lc] at h1
      exact h1
    have hle1 : c₀.natAbs ≤ (p.coeff d).natAbs := by
      rw [hlc, Int.natAbs_mul, Int.natAbs_pow]
      have hpos : 1 ≤ α.natAbs ^ d := Nat.one_le_pow d _ (Int.natAbs_pos.mpr hα_ne)
      exact Nat.le_mul_of_pos_right _ hpos
    exact le_trans hle1 (natAbs_coeff_le_maxCoeff1 p d)
  have hL_dvd : L ∣ p := by
    rw [hp_eq]
    have hd1 : d = (d - 1) + 1 := by omega
    rw [hd1, pow_succ]
    exact ⟨Polynomial.C c₀ * L ^ (d - 1), by ring⟩
  exact ⟨c₀, α, β, hc₀_ne, hα_ne, hp_eq, hc₀_le, hL_dvd⟩

/-- **Univariate 3-Branch Factorization for `≤ 2` Roots in `ℚ̄`**:
If `p : ℤ[X]` has `p ≠ 0`, `p.natDegree = 2 * m` (`1 ≤ m`), and all roots of `p` in `ℚ̄` lie in
`{t₁, t₂}`, then `p` factors over `ℤ` into one of:
1. Single linear power `C c₀ * (C α * X + C β) ^ (2 * m)`,
2. Split linear product `C c₀ * (C α₁ * X + C β₁) ^ a * (C α₂ * X + C β₂) ^ b` (`a + b = 2 * m`),
3. Irreducible quadratic power `C c₀ * (C α * X ^ 2 + C β * X + C γ) ^ m` with `¬ IsSquare (β² - 4 α γ)`,
with `c₀.natAbs ≤ maxCoeff1 p` and every linear/quadratic factor dividing `p` in `ℤ[X]`. -/
theorem int_poly_two_roots_classification {p : ℤ[X]} {m : ℕ} (hm : 1 ≤ m)
    (hp0 : p ≠ 0) (hdeg : p.natDegree = 2 * m)
    {t₁ t₂ : Qbar}
    (hroots : ∀ z : Qbar, Polynomial.aeval z (p.map (Int.castRingHom Qbar)) = 0 → z = t₁ ∨ z = t₂) :
    (∃ c₀ α β : ℤ, c₀ ≠ 0 ∧ α ≠ 0 ∧
      p = Polynomial.C c₀ * (Polynomial.C α * X + Polynomial.C β) ^ (2 * m) ∧
      c₀.natAbs ≤ maxCoeff1 p ∧
      (Polynomial.C α * X + Polynomial.C β) ∣ p) ∨
    (∃ (a b : ℕ) (c₀ α₁ β₁ α₂ β₂ : ℤ), 1 ≤ a ∧ 1 ≤ b ∧ a + b = 2 * m ∧
      c₀ ≠ 0 ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ * β₂ - α₂ * β₁ ≠ 0 ∧
      p = Polynomial.C c₀ * (Polynomial.C α₁ * X + Polynomial.C β₁) ^ a *
          (Polynomial.C α₂ * X + Polynomial.C β₂) ^ b ∧
      c₀.natAbs ≤ maxCoeff1 p ∧
      (Polynomial.C α₁ * X + Polynomial.C β₁) ∣ p ∧
      (Polynomial.C α₂ * X + Polynomial.C β₂) ∣ p) ∨
    (∃ c₀ α β γ : ℤ, c₀ ≠ 0 ∧ α ≠ 0 ∧
      ¬ IsSquare (β ^ 2 - 4 * α * γ) ∧
      p = Polynomial.C c₀ * (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ^ m ∧
      c₀.natAbs ≤ maxCoeff1 p ∧
      (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ∣ p) := by
  let pQbar : Polynomial Qbar := p.map (Int.castRingHom Qbar)
  have hpQbar_ne : pQbar ≠ 0 := fun h0 =>
    hp0 (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  have hpQbar_deg : pQbar.natDegree = 2 * m := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  -- Separate the cases according to which roots occur.
  by_cases hall1 : ∀ z : Qbar, Polynomial.aeval z pQbar = 0 → z = t₁
  · left
    obtain ⟨c₀, α, β, hc₀, hα, heq, hle, hdvd⟩ :=
      int_poly_eq_const_mul_linear_pow_of_one_root hp0 (by omega) hall1
    rw [hdeg] at heq
    exact ⟨c₀, α, β, hc₀, hα, heq, hle, hdvd⟩
  by_cases hall2 : ∀ z : Qbar, Polynomial.aeval z pQbar = 0 → z = t₂
  · left
    obtain ⟨c₀, α, β, hc₀, hα, heq, hle, hdvd⟩ :=
      int_poly_eq_const_mul_linear_pow_of_one_root hp0 (by omega) hall2
    rw [hdeg] at heq
    exact ⟨c₀, α, β, hc₀, hα, heq, hle, hdvd⟩
  -- Both `t₁` and `t₂` are actual roots of `pQbar`, and `t₁ ≠ t₂`.
  push Not at hall1 hall2
  obtain ⟨z₁, hz₁_root, hz₁_ne⟩ := hall2
  obtain ⟨z₂, hz₂_root, hz₂_ne⟩ := hall1
  have ht₁_root : Polynomial.aeval t₁ pQbar = 0 := by
    rcases hroots z₁ hz₁_root with rfl | h; exact hz₁_root; exact False.elim (hz₁_ne h)
  have ht₂_root : Polynomial.aeval t₂ pQbar = 0 := by
    rcases hroots z₂ hz₂_root with h | rfl; exact False.elim (hz₂_ne h); exact hz₂_root
  have ht_ne : t₁ ≠ t₂ := by
    rcases hroots z₁ hz₁_root with rfl | h
    · exact hz₁_ne
    · exact False.elim (hz₁_ne h)
  -- `t₁` is algebraic over `ℚ`, so its minimal polynomial `μ = minpoly ℚ t₁` divides `pQ` in `ℚ[X]`.
  let pQ : ℚ[X] := p.map (Int.castRingHom ℚ)
  have hpQ_ne : pQ ≠ 0 := fun h0 =>
    hp0 (Polynomial.map_injective _ Int.cast_injective (h0.trans (Polynomial.map_zero _).symm))
  have ht₁_int : IsIntegral ℚ t₁ := by
    rw [← isAlgebraic_iff_isIntegral]
    refine ⟨pQ, hpQ_ne, ?_⟩
    rw [← Polynomial.aeval_map_algebraMap Qbar, ← int_map_Qbar_eq]
    exact ht₁_root
  let μ : ℚ[X] := minpoly ℚ t₁
  have hμ_monic : μ.Monic := minpoly.monic ht₁_int
  have hμ_irred : Irreducible μ := minpoly.irreducible ht₁_int
  have hμ_dvd_pQ : μ ∣ pQ := by
    apply minpoly.dvd
    rw [← Polynomial.aeval_map_algebraMap Qbar, ← int_map_Qbar_eq]
    exact ht₁_root
  have hμ_pos : 1 ≤ μ.natDegree := by
    have h : 0 < μ.natDegree := minpoly.natDegree_pos ht₁_int; omega
  -- Every root of `μ` in `ℚ̄` is a root of `pQbar`, hence lies in `{t₁, t₂}`.
  -- Since `μ` is separable (char 0), `μ` has `μ.natDegree` distinct roots in `ℚ̄`, so `μ.natDegree ≤ 2`.
  have hμ_le2 : μ.natDegree ≤ 2 := by
    let μQbar : Polynomial Qbar := μ.map (algebraMap ℚ Qbar)
    have hμQbar_ne : μQbar ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
        Polynomial.natDegree_zero] at this
      omega
    have hμ_sep : μ.Separable := hμ_irred.separable
    have hμQbar_sep : μQbar.Separable := hμ_sep.map
    have hnodup : μQbar.roots.Nodup := Polynomial.nodup_roots hμQbar_sep
    have hcard : μQbar.roots.card = μ.natDegree := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective μ,
        Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits μQbar)]
    have hsub : μQbar.roots.toFinset ⊆ ({t₁, t₂} : Finset Qbar) := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hμQbar_ne] at hz
      have hμz : Polynomial.aeval z μQbar = 0 := by
        simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hz
      rcases hμ_dvd_pQ with ⟨q, hq⟩
      have hpz : Polynomial.aeval z pQbar = 0 := by
        have hmap : pQbar = μQbar * q.map (algebraMap ℚ Qbar) := by
          dsimp only [pQbar, μQbar]
          rw [int_map_Qbar_eq]
          change pQ.map (algebraMap ℚ Qbar) = _
          rw [hq, Polynomial.map_mul]
        rw [hmap, map_mul, hμz, zero_mul]
      rcases hroots z hpz with rfl | rfl <;> simp
    have hle := Finset.card_le_card hsub
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard] at hle
    have hpair : ({t₁, t₂} : Finset Qbar).card ≤ 2 := Finset.card_le_two
    omega
  -- Split into `μ.natDegree = 1` (Branch 2: both roots rational) vs `μ.natDegree = 2` (Branch 3: conjugate quadratic).
  have hdeg_cases : μ.natDegree = 1 ∨ μ.natDegree = 2 := by omega
  rcases hdeg_cases with hμ1 | hμ2
  · -- Branch 2: `t₁ ∈ ℚ`, hence `(X - t₁)^a ∣ pQ` and quotient has only root `t₂`, so `t₂ ∈ ℚ` too.
    right; left
    have ht₁_rat : ∃ r₁ : ℚ, (r₁ : Qbar) = t₁ := by
      refine ⟨-(μ.coeff 0), ?_⟩
      have hμ_eq : μ = X + Polynomial.C (μ.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · change μ.coeff 1 = (X + Polynomial.C (μ.coeff 0)).coeff 1
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero]
          rw [← hμ1]; exact hμ_monic.leadingCoeff
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : μ.natDegree < k + 2)]
          simp only [Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega : k + 2 ≠ 1),
            Polynomial.coeff_C_succ, add_zero]
      have hev : Polynomial.aeval t₁ μ = 0 := minpoly.aeval ℚ t₁
      rw [hμ_eq] at hev
      simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev
      have hneg : (( -(μ.coeff 0) : ℚ) : Qbar) = -(algebraMap ℚ Qbar (μ.coeff 0)) := map_neg _ _
      rw [hneg]
      exact (eq_neg_of_add_eq_zero_left hev).symm
    rcases ht₁_rat with ⟨r₁, rfl⟩
    let a : ℕ := Polynomial.rootMultiplicity r₁ pQ
    have ha_pos : 1 ≤ a := by
      have hrootQ : Polynomial.IsRoot pQ r₁ := by
        apply (algebraMap ℚ Qbar).injective
        rw [map_zero]
        have h1 : Polynomial.aeval (r₁ : Qbar) pQbar = (algebraMap ℚ Qbar) (pQ.eval r₁) := by
          dsimp only [pQbar]
          rw [int_map_Qbar_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
          exact (Polynomial.hom_eval₂ pQ (RingHom.id ℚ) (algebraMap ℚ Qbar) r₁).symm
        rw [← h1]
        exact ht₁_root
      have := (Polynomial.rootMultiplicity_pos hpQ_ne).mpr hrootQ
      omega
    obtain ⟨qQ, hpQ_split⟩ := Polynomial.pow_rootMultiplicity_dvd pQ r₁
    have hqQ_ne : qQ ≠ 0 := by intro h0; rw [h0, mul_zero] at hpQ_split; exact hpQ_ne hpQ_split
    have hqQ_not_r1 : ¬ Polynomial.IsRoot qQ r₁ := by
      intro hroot
      have hdvd1 : (X - Polynomial.C r₁) ∣ qQ := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hdvd1 with ⟨q', hq'⟩
      have hdvd_succ : (X - Polynomial.C r₁) ^ (a + 1) ∣ pQ := by
        refine ⟨q', ?_⟩
        rw [hpQ_split, hq', pow_succ]; ring
      have hle := (Polynomial.le_rootMultiplicity_iff hpQ_ne).mpr hdvd_succ
      omega
    have hqQ_deg : qQ.natDegree = 2 * m - a := by
      have h1 := congrArg Polynomial.natDegree hpQ_split
      rw [Polynomial.natDegree_mul (pow_ne_zero a (Polynomial.X_sub_C_ne_zero r₁)) hqQ_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg] at h1
      omega
    -- Every root of `qQ` in `ℚ̄` must be `t₂`.
    have hqQ_roots : ∀ z : Qbar, Polynomial.aeval z (qQ.map (algebraMap ℚ Qbar)) = 0 → z = t₂ := by
      intro z hz
      have hpz : Polynomial.aeval z pQbar = 0 := by
        have hmap : pQbar = ((X - Polynomial.C r₁) ^ a).map (algebraMap ℚ Qbar) *
            qQ.map (algebraMap ℚ Qbar) := by
          dsimp only [pQbar]; rw [int_map_Qbar_eq]; change pQ.map (algebraMap ℚ Qbar) = _
          rw [hpQ_split, Polynomial.map_mul]
        rw [hmap, map_mul, hz, mul_zero]
      rcases hroots z hpz with rfl | rfl
      · exfalso
        apply hqQ_not_r1
        apply (algebraMap ℚ Qbar).injective
        rw [map_zero]
        have h1 : Polynomial.aeval (r₁ : Qbar) (qQ.map (algebraMap ℚ Qbar)) =
            (algebraMap ℚ Qbar) (qQ.eval r₁) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          exact (Polynomial.hom_eval₂ qQ (RingHom.id ℚ) (algebraMap ℚ Qbar) r₁).symm
        rw [← h1]
        exact hz
      · rfl
    have hb_pos : 1 ≤ 2 * m - a := by
      have hqQ_t2 : Polynomial.aeval t₂ (qQ.map (algebraMap ℚ Qbar)) = 0 := by
        have hmap : pQbar = (X - Polynomial.C (r₁ : Qbar)) ^ a * qQ.map (algebraMap ℚ Qbar) := by
          dsimp only [pQbar]
          rw [int_map_Qbar_eq]; change pQ.map (algebraMap ℚ Qbar) = _
          rw [hpQ_split, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rfl
        have h0 := ht₂_root
        rw [hmap, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
        have hne : (t₂ - (r₁ : Qbar)) ^ a ≠ 0 := pow_ne_zero a (sub_ne_zero.mpr ht_ne.symm)
        exact (mul_eq_zero.mp h0).resolve_left hne
      by_contra h0
      have hq0 : qQ.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hqQ_t2 hqQ_ne
      simp only [Polynomial.map_C, Polynomial.aeval_C, map_eq_zero] at hqQ_t2
      exact hqQ_ne (by simp [hqQ_t2])
    set b := 2 * m - a
    -- Recover the second root over the rationals.
    have ht₂_rat : ∃ r₂ : ℚ, (r₂ : Qbar) = t₂ := by
      let qQbar := qQ.map (algebraMap ℚ Qbar)
      have hqQbar_ne : qQbar ≠ 0 := fun h0 =>
        hqQ_ne (Polynomial.map_injective _ (algebraMap ℚ Qbar).injective (h0.trans (Polynomial.map_zero _).symm))
      have hqQbar_deg : qQbar.natDegree = b := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective, hqQ_deg]
      have hsplit : qQbar.Splits := IsAlgClosed.splits qQbar
      have hroots_eq : qQbar.roots = Multiset.replicate b t₂ := by
        rw [Multiset.eq_replicate]
        refine ⟨by rw [← hqQbar_deg, Polynomial.Splits.natDegree_eq_card_roots hsplit], fun z hz => ?_⟩
        have hroot := (Polynomial.mem_roots hqQbar_ne).mp hz
        exact hqQ_roots z (by simpa [qQbar, Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hroot)
      have hqQbar_eq : qQbar = Polynomial.C qQbar.leadingCoeff * (X - Polynomial.C t₂) ^ b := by
        have hcard : qQbar.roots.card = qQbar.natDegree :=
          (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
        have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
        rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at h
        exact h
      have hc := congrArg (fun f : Polynomial Qbar => f.coeff (b - 1)) hqQbar_eq
      have hcoeff_pow : ((X - Polynomial.C t₂) ^ b).coeff (b - 1) = -((b : Qbar) * t₂) := by
        have hsub : X - Polynomial.C t₂ = X + Polynomial.C (-t₂) := by rw [map_neg, sub_eq_add_neg]
        rw [hsub, add_pow, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (b - 1)]
        · have hb1 : b - (b - 1) = 1 := by omega
          rw [hb1, pow_one, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
            mul_comm (X ^ (b - 1)), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          rw [← Nat.choose_symm (by omega : b - 1 ≤ b), hb1, Nat.choose_one_right]
          ring
        · intro i hi hne
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
            mul_comm (X ^ i), Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hne h.symm)]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      rw [Polynomial.coeff_C_mul, hcoeff_pow] at hc
      have hlc : qQbar.leadingCoeff = (algebraMap ℚ Qbar) qQ.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hqQbar_deg, Polynomial.coeff_map, Polynomial.leadingCoeff, hqQ_deg]
      have hcm1 : qQbar.coeff (b - 1) = (algebraMap ℚ Qbar) (qQ.coeff (b - 1)) := by
        rw [Polynomial.coeff_map]
      rw [hlc, hcm1] at hc
      have hlc_ne : qQ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqQ_ne
      have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      let r₂ : ℚ := -(qQ.coeff (b - 1) / ((b : ℚ) * qQ.leadingCoeff))
      refine ⟨r₂, ?_⟩
      have hdenom : (algebraMap ℚ Qbar) ((b : ℚ) * qQ.leadingCoeff) ≠ 0 := by
        rw [_root_.map_ne_zero]; exact mul_ne_zero hb_ne hlc_ne
      apply mul_left_cancel₀ hdenom
      have hr_mul : ((b : ℚ) * qQ.leadingCoeff) * r₂ = -(qQ.coeff (b - 1)) := by
        dsimp only [r₂]; field_simp [hb_ne, hlc_ne]
      have hr_mul' := congrArg (algebraMap ℚ Qbar) hr_mul
      simp only [map_mul, map_neg, map_natCast] at hr_mul' ⊢
      calc (b : Qbar) * (algebraMap ℚ Qbar) qQ.leadingCoeff * (algebraMap ℚ Qbar) r₂
          = -((algebraMap ℚ Qbar) (qQ.coeff (b - 1))) := hr_mul'
        _ = -((algebraMap ℚ Qbar) qQ.leadingCoeff * -((b : Qbar) * t₂)) := by rw [hc]
        _ = (b : Qbar) * (algebraMap ℚ Qbar) qQ.leadingCoeff * t₂ := by ring
    rcases ht₂_rat with ⟨r₂, rfl⟩
    have hr_ne : r₁ ≠ r₂ := fun h => ht_ne (congrArg (algebraMap ℚ Qbar) h)
    -- Now `pQ = C pQ.leadingCoeff * (X - r₁)^a * (X - r₂)^b` in `ℚ[X]`.
    have hpQ_fact : pQ = Polynomial.C pQ.leadingCoeff * (X - Polynomial.C r₁) ^ a *
        (X - Polynomial.C r₂) ^ b := by
      apply Polynomial.map_injective (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective
      have hqQbar_eq : qQ.map (algebraMap ℚ Qbar) =
          Polynomial.C (qQ.map (algebraMap ℚ Qbar)).leadingCoeff * (X - Polynomial.C (r₂ : Qbar)) ^ b := by
        have hsplit := IsAlgClosed.splits (qQ.map (algebraMap ℚ Qbar))
        have hqQbar_ne : qQ.map (algebraMap ℚ Qbar) ≠ 0 := fun h0 =>
          hqQ_ne (Polynomial.map_injective _ (algebraMap ℚ Qbar).injective (h0.trans (Polynomial.map_zero _).symm))
        have hqQbar_deg : (qQ.map (algebraMap ℚ Qbar)).natDegree = b := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective, hqQ_deg]
        have hroots_eq : (qQ.map (algebraMap ℚ Qbar)).roots = Multiset.replicate b (r₂ : Qbar) := by
          rw [Multiset.eq_replicate]
          refine ⟨by rw [← hqQbar_deg, Polynomial.Splits.natDegree_eq_card_roots hsplit], fun z hz => ?_⟩
          exact hqQ_roots z (by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using
            (Polynomial.mem_roots hqQbar_ne).mp hz)
        have hcard : (qQ.map (algebraMap ℚ Qbar)).roots.card = (qQ.map (algebraMap ℚ Qbar)).natDegree :=
          (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
        have h := (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
        rw [hroots_eq, Multiset.map_replicate, Multiset.prod_replicate] at h
        exact h
      have hlc_eq : pQ.leadingCoeff = qQ.leadingCoeff := by
        have h1 := congrArg Polynomial.leadingCoeff hpQ_split
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
          Polynomial.leadingCoeff_X_sub_C, one_pow, one_mul] at h1
        exact h1
      have hqlc_map : (qQ.map (algebraMap ℚ Qbar)).leadingCoeff = (algebraMap ℚ Qbar) qQ.leadingCoeff := by
        rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ Qbar).injective]
      conv_lhs => rw [hpQ_split]
      rw [Polynomial.map_mul, hqQbar_eq, hqlc_map, ← hlc_eq]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, eq_ratCast]
      rw [← mul_assoc,
        mul_comm ((X - Polynomial.C (r₁ : Qbar)) ^ Polynomial.rootMultiplicity r₁ pQ)
          (Polynomial.C (pQ.leadingCoeff : Qbar))]
    -- Convert `(X - r₁)` and `(X - r₂)` to primitive integer linear polynomials `L₁, L₂`.
    obtain ⟨α₁, β₁, hα₁_ne, hL₁_prim, hL₁_map⟩ := rat_linear_to_int_prim r₁
    obtain ⟨α₂, β₂, hα₂_ne, hL₂_prim, hL₂_map⟩ := rat_linear_to_int_prim r₂
    let L₁ : ℤ[X] := Polynomial.C α₁ * X + Polynomial.C β₁
    let L₂ : ℤ[X] := Polynomial.C α₂ * X + Polynomial.C β₂
    have hprod_prim : (L₁ ^ a * L₂ ^ b).IsPrimitive := (isPrimitive_pow hL₁_prim a).mul (isPrimitive_pow hL₂_prim b)
    have hprod_dvd_Q : (L₁ ^ a * L₂ ^ b).map (Int.castRingHom ℚ) ∣ pQ := by
      have hα₁Q : (α₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα₁_ne
      have hα₂Q : (α₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα₂_ne
      refine ⟨Polynomial.C (pQ.leadingCoeff / ((α₁ : ℚ) ^ a * (α₂ : ℚ) ^ b)), ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, hL₁_map, hL₂_map,
        mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
      have hcancel : Polynomial.C (pQ.leadingCoeff / ((α₁ : ℚ) ^ a * (α₂ : ℚ) ^ b)) *
          (Polynomial.C ((α₁ : ℚ) ^ a) * Polynomial.C ((α₂ : ℚ) ^ b)) =
          Polynomial.C pQ.leadingCoeff := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul,
          div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero a hα₁Q) (pow_ne_zero b hα₂Q))]
      calc pQ = Polynomial.C pQ.leadingCoeff * (X - Polynomial.C r₁) ^ a * (X - Polynomial.C r₂) ^ b := hpQ_fact
        _ = (Polynomial.C (pQ.leadingCoeff / ((α₁ : ℚ) ^ a * (α₂ : ℚ) ^ b)) *
              (Polynomial.C ((α₁ : ℚ) ^ a) * Polynomial.C ((α₂ : ℚ) ^ b))) *
            (X - Polynomial.C r₁) ^ a * (X - Polynomial.C r₂) ^ b := by rw [hcancel]
        _ = Polynomial.C ((α₁ : ℚ) ^ a) * (X - Polynomial.C r₁) ^ a *
            (Polynomial.C ((α₂ : ℚ) ^ b) * (X - Polynomial.C r₂) ^ b) *
            Polynomial.C (pQ.leadingCoeff / ((α₁ : ℚ) ^ a * (α₂ : ℚ) ^ b)) := by ring
    have hprod_dvd_Z : L₁ ^ a * L₂ ^ b ∣ p :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hprod_prim).mpr hprod_dvd_Q
    rcases hprod_dvd_Z with ⟨qZ, hpqZ⟩
    have hL₁_deg : L₁.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hL₁_map
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hα₁_ne), Polynomial.natDegree_X_sub_C] at h1
      exact h1
    have hL₂_deg : L₂.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hL₂_map
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hα₂_ne), Polynomial.natDegree_X_sub_C] at h1
      exact h1
    have hqZ_ne : qZ ≠ 0 := by intro h0; rw [h0, mul_zero] at hpqZ; exact hp0 hpqZ
    have hprod_ne : L₁ ^ a * L₂ ^ b ≠ 0 := by intro h0; rw [h0, zero_mul] at hpqZ; exact hp0 hpqZ
    have hL₁a_ne : L₁ ^ a ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hL₂b_ne : L₂ ^ b ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hqZ_deg : qZ.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hpqZ
      rw [Polynomial.natDegree_mul hprod_ne hqZ_ne, Polynomial.natDegree_mul hL₁a_ne hL₂b_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_pow, hL₁_deg, hL₂_deg, mul_one, mul_one, hdeg] at h1
      omega
    let c₀ : ℤ := qZ.coeff 0
    have hqZ_eq : qZ = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hqZ_deg
    have hc₀_ne : c₀ ≠ 0 := by intro h0; apply hqZ_ne; rw [hqZ_eq, h0, map_zero]
    have hp_eq : p = Polynomial.C c₀ * L₁ ^ a * L₂ ^ b := by rw [hpqZ, hqZ_eq]; ring
    have hdet : α₁ * β₂ - α₂ * β₁ ≠ 0 := by
      intro h0
      apply hr_ne
      have h1 : (β₁ : ℚ) = -(α₁ : ℚ) * r₁ := by
        have hc := congrArg (fun f : ℚ[X] => f.coeff 0) hL₁_map
        simpa [L₁] using hc
      have h2 : (β₂ : ℚ) = -(α₂ : ℚ) * r₂ := by
        have hc := congrArg (fun f : ℚ[X] => f.coeff 0) hL₂_map
        simpa [L₂] using hc
      have h0Q : (α₁ : ℚ) * (β₂ : ℚ) - (α₂ : ℚ) * (β₁ : ℚ) = 0 := by exact_mod_cast h0
      rw [h1, h2] at h0Q
      have hfac : (α₁ : ℚ) * (α₂ : ℚ) * (r₁ - r₂) = 0 := by linarith
      have hprod_neQ : (α₁ : ℚ) * (α₂ : ℚ) ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hα₁_ne) (Int.cast_ne_zero.mpr hα₂_ne)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hprod_neQ)
    have hc₀_le : c₀.natAbs ≤ maxCoeff1 p := by
      have hlc : p.leadingCoeff = c₀ * α₁ ^ a * α₂ ^ b := by
        have h1 := congrArg Polynomial.leadingCoeff hp_eq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_pow] at h1
        have hL₁_lc : L₁.leadingCoeff = α₁ := by
          rw [Polynomial.leadingCoeff, hL₁_deg]
          simp only [L₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, add_zero]
        have hL₂_lc : L₂.leadingCoeff = α₂ := by
          rw [Polynomial.leadingCoeff, hL₂_deg]
          simp only [L₂, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, add_zero]
        rw [hL₁_lc, hL₂_lc] at h1
        exact h1
      have hle1 : c₀.natAbs ≤ p.leadingCoeff.natAbs := by
        rw [hlc, mul_assoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
        have hpos : 1 ≤ α₁.natAbs ^ a * α₂.natAbs ^ b :=
          Nat.mul_pos (Nat.one_le_pow a _ (Int.natAbs_pos.mpr hα₁_ne))
            (Nat.one_le_pow b _ (Int.natAbs_pos.mpr hα₂_ne))
        exact Nat.le_mul_of_pos_right _ hpos
      exact le_trans hle1 (natAbs_coeff_le_maxCoeff1 p p.natDegree)
    have hL₁_dvd : L₁ ∣ p := by
      rw [hp_eq]
      have ha1 : a = (a - 1) + 1 := by omega
      rw [ha1, pow_succ]
      exact ⟨Polynomial.C c₀ * L₁ ^ (a - 1) * L₂ ^ b, by ring⟩
    have hL₂_dvd : L₂ ∣ p := by
      rw [hp_eq]
      have hb1 : b = (b - 1) + 1 := by omega
      rw [hb1, pow_succ]
      exact ⟨Polynomial.C c₀ * L₁ ^ a * L₂ ^ (b - 1), by ring⟩
    exact ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha_pos, hb_pos, by omega, hc₀_ne, hα₁_ne, hα₂_ne, hdet,
      hp_eq, hc₀_le, hL₁_dvd, hL₂_dvd⟩
  · -- Branch 3: `μ.natDegree = 2` (irreducible quadratic over `ℚ` with roots `{t₁, t₂}`).
    right; right
    have hμ_form : μ = X ^ 2 + Polynomial.C (μ.coeff 1) * X + Polynomial.C (μ.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · change μ.coeff 2 = (X ^ 2 + Polynomial.C (μ.coeff 1) * X + Polynomial.C (μ.coeff 0)).coeff 2
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
          ↓reduceIte, mul_zero, add_zero]
        rw [← hμ2]; exact hμ_monic.leadingCoeff
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : μ.natDegree < k + 3)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X_of_ne_one (by omega : k + 3 ≠ 1), Polynomial.coeff_C_succ,
          ite_eq_right (by omega : k + 3 ≠ 2), mul_zero, add_zero]
    -- Factor off successive powers of the minimal polynomial.
    have hμ_roots : (μ.map (algebraMap ℚ Qbar)).roots = {t₁, t₂} := by
      let μQbar := μ.map (algebraMap ℚ Qbar)
      have hμQbar_ne : μQbar ≠ 0 := fun h0 => by
        have := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
          Polynomial.natDegree_zero] at this; omega
      have hnodup : μQbar.roots.Nodup := Polynomial.nodup_roots hμ_irred.separable.map
      have hcard : μQbar.roots.card = 2 := by
        rw [← hμ2, ← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective μ,
          Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits μQbar)]
      have hsub : μQbar.roots.toFinset ⊆ ({t₁, t₂} : Finset Qbar) := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hμQbar_ne] at hz
        have hμz : Polynomial.aeval z μQbar = 0 := by
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hz
        rcases hμ_dvd_pQ with ⟨q, hq⟩
        have hpz : Polynomial.aeval z pQbar = 0 := by
          have hmap : pQbar = μQbar * q.map (algebraMap ℚ Qbar) := by
            dsimp only [pQbar, μQbar]; rw [int_map_Qbar_eq]; change pQ.map (algebraMap ℚ Qbar) = _
            rw [hq, Polynomial.map_mul]
          rw [hmap, map_mul, hμz, zero_mul]
        rcases hroots z hpz with rfl | rfl <;> simp
      have hcard_pair : ({t₁, t₂} : Finset Qbar).card = 2 := Finset.card_pair ht_ne
      have heq_finset : μQbar.roots.toFinset = ({t₁, t₂} : Finset Qbar) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Multiset.toFinset_card_of_nodup hnodup, hcard, hcard_pair])
      have hnodup_pair : ({t₁, t₂} : Multiset Qbar).Nodup := by simp [ht_ne]
      ext z
      by_cases hz : z ∈ μQbar.roots
      · have hz' : z ∈ ({t₁, t₂} : Multiset Qbar) := by
          have : z ∈ ({t₁, t₂} : Finset Qbar) := heq_finset ▸ Multiset.mem_toFinset.mpr hz
          simpa using this
        rw [Multiset.count_eq_one_of_mem hnodup hz, Multiset.count_eq_one_of_mem hnodup_pair hz']
      · have hz' : z ∉ ({t₁, t₂} : Multiset Qbar) := by
          intro hmem
          apply hz
          have : z ∈ μQbar.roots.toFinset := heq_finset.symm ▸ (by simpa using hmem)
          exact Multiset.mem_toFinset.mp this
        rw [Multiset.count_eq_zero_of_notMem hz, Multiset.count_eq_zero_of_notMem hz']
    -- Every nonzero `q : ℚ[X]` whose `ℚ̄`-roots lie in `{t₁, t₂}` is a scalar multiple of a power of `μ`.
    have hpow_μ : ∀ (n : ℕ) (q : ℚ[X]), q ≠ 0 → q.natDegree = n →
        (∀ z : Qbar, Polynomial.aeval z (q.map (algebraMap ℚ Qbar)) = 0 → z = t₁ ∨ z = t₂) →
        ∃ (k : ℕ) (c : ℚ), c ≠ 0 ∧ q = Polynomial.C c * μ ^ k := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro q hq0 hqdeg hqroots
        by_cases hn0 : n = 0
        · refine ⟨0, q.coeff 0, ?_, ?_⟩
          · intro h0; apply hq0; rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0), h0, map_zero]
          · rw [pow_zero, mul_one]; exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        · -- `q` has a root `z ∈ {t₁, t₂}` in `ℚ̄`, hence `μ ∣ q` in `ℚ[X]`.
          have hqQbar_ne : q.map (algebraMap ℚ Qbar) ≠ 0 := fun h0 =>
            hq0 (Polynomial.map_injective _ (algebraMap ℚ Qbar).injective (h0.trans (Polynomial.map_zero _).symm))
          have hqQbar_deg : (q.map (algebraMap ℚ Qbar)).natDegree = n := by
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective, hqdeg]
          have hex_root : ∃ z : Qbar, Polynomial.aeval z (q.map (algebraMap ℚ Qbar)) = 0 := by
            obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap ℚ Qbar))
              (by rw [Polynomial.degree_eq_natDegree hqQbar_ne, hqQbar_deg]; exact_mod_cast hn0)
            exact ⟨z, by simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hz⟩
          rcases hex_root with ⟨z, hz⟩
          have hμ_dvd_q : μ ∣ q := by
            have hz_in : z ∈ (μ.map (algebraMap ℚ Qbar)).roots := by
              rw [hμ_roots]
              rcases hqroots z hz with rfl | rfl <;> simp
            have hμz : Polynomial.aeval z μ = 0 := by
              have hμQbar_ne : μ.map (algebraMap ℚ Qbar) ≠ 0 := fun h0 => by
                have := congrArg Polynomial.natDegree h0
                rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective,
                  Polynomial.natDegree_zero] at this; omega
              have hroot := (Polynomial.mem_roots hμQbar_ne).mp hz_in
              rw [← Polynomial.aeval_map_algebraMap Qbar]
              simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_id] using hroot
            have hmin_eq : minpoly ℚ z = μ := (minpoly.eq_of_irreducible_of_monic hμ_irred hμz hμ_monic).symm
            rw [← hmin_eq]
            apply minpoly.dvd
            rw [← Polynomial.aeval_map_algebraMap Qbar]
            exact hz
          rcases hμ_dvd_q with ⟨q', hq'⟩
          have hq'_ne : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq'; exact hq0 hq'
          have hq'_deg : q'.natDegree = n - 2 := by
            have h1 := congrArg Polynomial.natDegree hq'
            rw [Polynomial.natDegree_mul hμ_monic.ne_zero hq'_ne, hμ2, hqdeg] at h1
            omega
          have hq'_roots : ∀ w : Qbar, Polynomial.aeval w (q'.map (algebraMap ℚ Qbar)) = 0 → w = t₁ ∨ w = t₂ := by
            intro w hw
            apply hqroots w
            rw [hq', Polynomial.map_mul, map_mul, hw, mul_zero]
          have hlt : n - 2 < n := by omega
          obtain ⟨k, c, hc0, hq'_eq⟩ := ih (n - 2) hlt q' hq'_ne hq'_deg hq'_roots
          refine ⟨k + 1, c, hc0, ?_⟩
          rw [hq', hq'_eq, pow_succ]; ring
    obtain ⟨k, cQ, hcQ0, hpQ_eq⟩ := hpow_μ (2 * m) pQ hpQ_ne
      (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg])
      (fun z hz => hroots z (by rwa [int_map_Qbar_eq]))
    have hk_eq : k = m := by
      have h1 := congrArg Polynomial.natDegree hpQ_eq
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg,
        Polynomial.natDegree_C_mul hcQ0, Polynomial.natDegree_pow, hμ2] at h1
      omega
    subst k
    -- Clear denominators of `μ = X² + b X + c` to a primitive integer quadratic `Q = α X² + β X + γ`.
    obtain ⟨α, β, γ, hα_ne, hQ_prim, hQ_map⟩ := rat_quad_to_int_prim (μ.coeff 1) (μ.coeff 0)
    let Q : ℤ[X] := Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ
    have hQ_map' : Q.map (Int.castRingHom ℚ) = Polynomial.C (α : ℚ) * μ := by
      rw [hμ_form]; exact hQ_map
    have hQm_prim : (Q ^ m).IsPrimitive := isPrimitive_pow hQ_prim m
    have hQm_dvd_Q : (Q ^ m).map (Int.castRingHom ℚ) ∣ pQ := by
      have hαQ : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα_ne
      refine ⟨Polynomial.C (cQ / (α : ℚ) ^ m), ?_⟩
      rw [Polynomial.map_pow, hQ_map', mul_pow, ← Polynomial.C_pow]
      have hcancel : Polynomial.C ((α : ℚ) ^ m) * Polynomial.C (cQ / (α : ℚ) ^ m) = Polynomial.C cQ := by
        rw [← Polynomial.C_mul, mul_div_cancel₀ _ (pow_ne_zero m hαQ)]
      calc pQ = Polynomial.C cQ * μ ^ m := hpQ_eq
        _ = (Polynomial.C ((α : ℚ) ^ m) * Polynomial.C (cQ / (α : ℚ) ^ m)) * μ ^ m := by rw [hcancel]
        _ = Polynomial.C ((α : ℚ) ^ m) * μ ^ m * Polynomial.C (cQ / (α : ℚ) ^ m) := by ring
    have hQm_dvd_Z : Q ^ m ∣ p :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ hQm_prim).mpr hQm_dvd_Q
    rcases hQm_dvd_Z with ⟨qZ, hpqZ⟩
    have hQ_deg : Q.natDegree = 2 := by
      have h1 := congrArg Polynomial.natDegree hQ_map'
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Polynomial.natDegree_C_mul (Int.cast_ne_zero.mpr hα_ne), hμ2] at h1
      exact h1
    have hqZ_ne : qZ ≠ 0 := by intro h0; rw [h0, mul_zero] at hpqZ; exact hp0 hpqZ
    have hQm_ne : Q ^ m ≠ 0 := by intro h0; rw [h0, zero_mul] at hpqZ; exact hp0 hpqZ
    have hqZ_deg : qZ.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hpqZ
      rw [Polynomial.natDegree_mul hQm_ne hqZ_ne, Polynomial.natDegree_pow, hQ_deg, hdeg] at h1
      omega
    let c₀ : ℤ := qZ.coeff 0
    have hqZ_eq : qZ = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hqZ_deg
    have hc₀_ne : c₀ ≠ 0 := by intro h0; apply hqZ_ne; rw [hqZ_eq, h0, map_zero]
    have hp_eq : p = Polynomial.C c₀ * Q ^ m := by rw [hpqZ, hqZ_eq, mul_comm]
    -- `¬ IsSquare (β² - 4 α γ)` since `μ` is irreducible of degree 2 over `ℚ`.
    have hnot_sq : ¬ IsSquare (β ^ 2 - 4 * α * γ) := by
      rintro ⟨s, hs⟩
      let r : ℚ := (-(β : ℚ) + (s : ℚ)) / (2 * (α : ℚ))
      have hαQ : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα_ne
      have hQr : (Q.map (Int.castRingHom ℚ)).eval r = 0 := by
        have hsQ : (β : ℚ) ^ 2 - 4 * (α : ℚ) * (γ : ℚ) = (s : ℚ) * (s : ℚ) := by exact_mod_cast hs
        simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        simp only [eq_intCast]
        dsimp only [r]
        field_simp [hαQ]
        nlinarith [hsQ]
      rw [hQ_map', Polynomial.eval_mul, Polynomial.eval_C] at hQr
      have hμr : μ.eval r = 0 := (mul_eq_zero.mp hQr).resolve_left hαQ
      have hdvd_lin : (X - Polynomial.C r) ∣ μ := Polynomial.dvd_iff_isRoot.mpr hμr
      rcases hdvd_lin with ⟨w, hw⟩
      rcases hμ_irred.isUnit_or_isUnit hw with hu1 | hu2
      · have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at h1; omega
      · have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have hw0 : w ≠ 0 := hu2.ne_zero
        have hd := congrArg Polynomial.natDegree hw
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hw0,
          Polynomial.natDegree_X_sub_C, h2, hμ2] at hd
        omega
    have hc₀_le : c₀.natAbs ≤ maxCoeff1 p := by
      have hlc : p.leadingCoeff = c₀ * α ^ m := by
        have h1 := congrArg Polynomial.leadingCoeff hp_eq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at h1
        have hQ_lc : Q.leadingCoeff = α := by
          rw [Polynomial.leadingCoeff, hQ_deg]
          simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
            ↓reduceIte, mul_one, mul_zero, add_zero]
        rw [hQ_lc] at h1
        exact h1
      have hle1 : c₀.natAbs ≤ p.leadingCoeff.natAbs := by
        rw [hlc, Int.natAbs_mul, Int.natAbs_pow]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow m _ (Int.natAbs_pos.mpr hα_ne))
      exact le_trans hle1 (natAbs_coeff_le_maxCoeff1 p p.natDegree)
    have hQ_dvd : Q ∣ p := by
      rw [hp_eq]
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, pow_succ]
      exact ⟨Polynomial.C c₀ * Q ^ (m - 1), by ring⟩
    exact ⟨c₀, α, β, γ, hc₀_ne, hα_ne, hnot_sq, hp_eq, hc₀_le, hQ_dvd⟩

/-! ### 4. Homogeneous Binary Form 3-Branch Factorization with Factor Height Bounds -/

/-- Explicit factor-coefficient height bound for any linear or quadratic divisor of a degree-`2m`
polynomial with coefficients bounded by `H_C`. -/
def denomFactorHeightBound (m H_C : ℕ) : ℕ :=
  (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * max 1 H_C

lemma denomFactorHeightBound_ge_one (m H_C : ℕ) : 1 ≤ denomFactorHeightBound m H_C := by
  unfold denomFactorHeightBound
  have h1 : 1 ≤ (2 * m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have h2 : 1 ≤ (4 * m + 2) ^ (4 * m) := Nat.one_le_pow (4 * m) _ (by omega)
  have h3 : 1 ≤ max 1 H_C := le_max_left 1 H_C
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

private lemma factor_coeff_le_denomFactorHeightBound {f p : ℤ[X]} {m H_C : ℕ}
    (hdvd : f ∣ p) (hf0 : f ≠ 0) (hp0 : p ≠ 0) (hdeg : p.natDegree ≤ 2 * m) (hH : maxCoeff1 p ≤ H_C)
    (k : ℕ) :
    (f.coeff k).natAbs ≤ denomFactorHeightBound m H_C := by
  have h1 := univariate_factor_coeff_bound hdvd hf0 hp0 k
  unfold denomFactorHeightBound
  refine le_trans h1 ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) (le_trans hH (le_max_right 1 H_C))
  · exact Nat.pow_le_pow_left (by omega) 2
  · calc (2 * p.natDegree + 2) ^ (2 * p.natDegree)
        ≤ (4 * m + 2) ^ (2 * p.natDegree) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4 * m + 2) ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Helper: reconstruct `evalInt C u v` from a univariate identity `dehomog C = f` (when `C` is
homogeneous of degree `N` and `evalInt C u v` agrees with the homogenized evaluation of `f`). -/
private lemma evalInt_eq_of_dehomog_linear_pow {C : IntBivPoly} {N : ℕ} {c₀ α β : ℤ}
    (hC : C.IsHomogeneous N)
    (hdehom : dehomog C = Polynomial.C c₀ * (Polynomial.C α * X + Polynomial.C β) ^ N)
    (u v : ℤ) :
    evalInt C u v = c₀ * (α * u + β * v) ^ N := by
  have hpoly : ∀ w : ℤ, w ≠ 0 →
      (w : ℚ) ^ N * ((dehomog C).map (Int.castRingHom ℚ)).eval ((u : ℚ) / (w : ℚ)) =
        (evalInt C u w : ℚ) := by
    intro w hw
    rw [evalInt_eq_sum_dehomog hC u w]
    have hdeg_le : (dehomog C).natDegree ≤ N := dehomog_natDegree_le hC
    rw [Polynomial.eval_eq_sum_range' (n := N + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; omega),
      Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_map, eq_intCast, div_pow]
    have hwQ : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw
    have hpow : (w : ℚ) ^ N = (w : ℚ) ^ (N - i) * (w : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hpow]
    field_simp [hwQ]
  by_cases hv : v = 0
  · subst hv
    rw [evalInt_eq_sum_dehomog hC u 0, Finset.sum_eq_single N]
    · simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero]
      have hc : (dehomog C).coeff N = c₀ * α ^ N := by
        rw [hdehom, Polynomial.coeff_C_mul]
        have h1 : ((Polynomial.C α * X + Polynomial.C β) ^ N).coeff N = α ^ N := by
          rw [add_pow, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single N]
          · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
              mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          · intro i hi hne
            rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
              mul_assoc (Polynomial.C (α ^ i)), mul_comm (X ^ i), ← mul_assoc, ← Polynomial.C_mul,
              mul_assoc (Polynomial.C _), mul_comm (X ^ i) (Polynomial.C _), ← mul_assoc,
              ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hne h.symm)]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))
        rw [h1]
      rw [hc]; ring
    · intro i hi hne
      have hi' : i < N := by have := Finset.mem_range.mp hi; omega
      rw [zero_pow (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  · apply Int.cast_injective (α := ℚ)
    rw [← hpoly v hv, hdehom]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    simp only [eq_intCast]
    have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
    push_cast
    have h1 : (v : ℚ) ^ N * ((α : ℚ) * ((u : ℚ) / (v : ℚ)) + (β : ℚ)) ^ N =
        ((α : ℚ) * (u : ℚ) + (β : ℚ) * (v : ℚ)) ^ N := by
      rw [← mul_pow]; congr 1; field_simp [hvQ]
    calc (v : ℚ) ^ N * ((c₀ : ℚ) * ((α : ℚ) * ((u : ℚ) / (v : ℚ)) + (β : ℚ)) ^ N)
        = (c₀ : ℚ) * ((v : ℚ) ^ N * ((α : ℚ) * ((u : ℚ) / (v : ℚ)) + (β : ℚ)) ^ N) := by ring
      _ = (c₀ : ℚ) * ((α : ℚ) * (u : ℚ) + (β : ℚ) * (v : ℚ)) ^ N := by rw [h1]

private lemma evalInt_eq_of_dehomog_split_linear {C : IntBivPoly} {a b : ℕ}
    {c₀ α₁ β₁ α₂ β₂ : ℤ}
    (hC : C.IsHomogeneous (a + b))
    (hdehom : dehomog C = Polynomial.C c₀ * (Polynomial.C α₁ * X + Polynomial.C β₁) ^ a *
      (Polynomial.C α₂ * X + Polynomial.C β₂) ^ b)
    (u v : ℤ) :
    evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b := by
  have hpoly : ∀ w : ℤ, w ≠ 0 →
      (w : ℚ) ^ (a + b) * ((dehomog C).map (Int.castRingHom ℚ)).eval ((u : ℚ) / (w : ℚ)) =
        (evalInt C u w : ℚ) := by
    intro w hw
    rw [evalInt_eq_sum_dehomog hC u w]
    have hdeg_le : (dehomog C).natDegree ≤ a + b := dehomog_natDegree_le hC
    rw [Polynomial.eval_eq_sum_range' (n := a + b + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; omega),
      Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_map, eq_intCast, div_pow]
    have hwQ : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw
    have hpow : (w : ℚ) ^ (a + b) = (w : ℚ) ^ (a + b - i) * (w : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hpow]
    field_simp [hwQ]
  by_cases hv : v = 0
  · subst hv
    rw [evalInt_eq_sum_dehomog hC u 0, Finset.sum_eq_single (a + b)]
    · simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero]
      have hcoeff_lin_pow : ∀ (α β : ℤ) (k : ℕ),
          ((Polynomial.C α * X + Polynomial.C β) ^ k).coeff k = α ^ k := by
        intro α β k
        rw [add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
            mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro i hi hne
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
            mul_assoc (Polynomial.C (α ^ i)), mul_comm (X ^ i), ← mul_assoc, ← Polynomial.C_mul,
            mul_assoc (Polynomial.C _), mul_comm (X ^ i) (Polynomial.C _), ← mul_assoc,
            ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hne h.symm)]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      have hdeg_lin_pow : ∀ (α β : ℤ) (k : ℕ),
          ((Polynomial.C α * X + Polynomial.C β) ^ k).natDegree ≤ k := by
        intro α β k
        calc ((Polynomial.C α * X + Polynomial.C β) ^ k).natDegree
            ≤ k * (Polynomial.C α * X + Polynomial.C β).natDegree := Polynomial.natDegree_pow_le
          _ ≤ k * 1 := Nat.mul_le_mul_left k (by compute_degree!)
          _ = k := mul_one k
      have hc : (dehomog C).coeff (a + b) = c₀ * α₁ ^ a * α₂ ^ b := by
        rw [hdehom, mul_assoc, Polynomial.coeff_C_mul]
        have hmul_coeff : ((Polynomial.C α₁ * X + Polynomial.C β₁) ^ a *
            (Polynomial.C α₂ * X + Polynomial.C β₂) ^ b).coeff (a + b) = α₁ ^ a * α₂ ^ b := by
          rw [coeff_mul_add_of_natDegree_le (hdeg_lin_pow α₁ β₁ a) (hdeg_lin_pow α₂ β₂ b),
            hcoeff_lin_pow, hcoeff_lin_pow]
        rw [hmul_coeff]; ring
      rw [hc, pow_add]; ring
    · intro i hi hne
      have hi' : i < a + b := by have := Finset.mem_range.mp hi; omega
      rw [zero_pow (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (a + b))))
  · apply Int.cast_injective (α := ℚ)
    rw [← hpoly v hv, hdehom]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    simp only [eq_intCast]
    have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
    push_cast
    rw [pow_add]
    have h1 : (v : ℚ) ^ a * ((α₁ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₁ : ℚ)) ^ a =
        ((α₁ : ℚ) * (u : ℚ) + (β₁ : ℚ) * (v : ℚ)) ^ a := by
      rw [← mul_pow]; congr 1; field_simp [hvQ]
    have h2 : (v : ℚ) ^ b * ((α₂ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₂ : ℚ)) ^ b =
        ((α₂ : ℚ) * (u : ℚ) + (β₂ : ℚ) * (v : ℚ)) ^ b := by
      rw [← mul_pow]; congr 1; field_simp [hvQ]
    calc (v : ℚ) ^ a * (v : ℚ) ^ b *
          ((c₀ : ℚ) * ((α₁ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₁ : ℚ)) ^ a *
            ((α₂ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₂ : ℚ)) ^ b)
        = (c₀ : ℚ) * ((v : ℚ) ^ a * ((α₁ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₁ : ℚ)) ^ a) *
            ((v : ℚ) ^ b * ((α₂ : ℚ) * ((u : ℚ) / (v : ℚ)) + (β₂ : ℚ)) ^ b) := by ring
      _ = (c₀ : ℚ) * ((α₁ : ℚ) * (u : ℚ) + (β₁ : ℚ) * (v : ℚ)) ^ a *
            ((α₂ : ℚ) * (u : ℚ) + (β₂ : ℚ) * (v : ℚ)) ^ b := by rw [h1, h2]

private lemma evalInt_eq_of_dehomog_quad_pow {C : IntBivPoly} {m : ℕ} {c₀ α β γ : ℤ}
    (hC : C.IsHomogeneous (2 * m))
    (hdehom : dehomog C = Polynomial.C c₀ * (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ^ m)
    (u v : ℤ) :
    evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ m := by
  have hpoly : ∀ w : ℤ, w ≠ 0 →
      (w : ℚ) ^ (2 * m) * ((dehomog C).map (Int.castRingHom ℚ)).eval ((u : ℚ) / (w : ℚ)) =
        (evalInt C u w : ℚ) := by
    intro w hw
    rw [evalInt_eq_sum_dehomog hC u w]
    have hdeg_le : (dehomog C).natDegree ≤ 2 * m := dehomog_natDegree_le hC
    rw [Polynomial.eval_eq_sum_range' (n := 2 * m + 1) (by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]; omega),
      Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.coeff_map, eq_intCast, div_pow]
    have hwQ : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw
    have hpow : (w : ℚ) ^ (2 * m) = (w : ℚ) ^ (2 * m - i) * (w : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hpow]
    field_simp [hwQ]
  by_cases hv : v = 0
  · subst hv
    rw [evalInt_eq_sum_dehomog hC u 0, Finset.sum_eq_single (2 * m)]
    · simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero]
      have hQ_coeff : ∀ k : ℕ, ((Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ^ k).coeff (2 * k) =
          α ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 from by ring]
          have hdeg1 : ((Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ^ k).natDegree ≤ 2 * k := by
            calc _ ≤ k * (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ).natDegree :=
                    Polynomial.natDegree_pow_le
              _ ≤ k * 2 := Nat.mul_le_mul_left k (by compute_degree!)
              _ = 2 * k := by ring
          have hdeg2 : (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ).natDegree ≤ 2 := by
            compute_degree!
          rw [coeff_mul_add_of_natDegree_le hdeg1 hdeg2, ih]
          have hcoeff2 : (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ).coeff 2 = α := by
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C,
              ↓reduceIte, OfNat.ofNat_ne_zero, mul_one, mul_zero, add_zero]
          rw [hcoeff2, pow_succ]
      have hc : (dehomog C).coeff (2 * m) = c₀ * α ^ m := by
        rw [hdehom, Polynomial.coeff_C_mul, hQ_coeff m]
      rw [hc, zero_pow two_ne_zero, mul_zero, add_zero, pow_mul, mul_pow]; ring
    · intro i hi hne
      have hi' : i < 2 * m := by have := Finset.mem_range.mp hi; omega
      rw [zero_pow (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (2 * m))))
  · apply Int.cast_injective (α := ℚ)
    rw [← hpoly v hv, hdehom]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X]
    simp only [eq_intCast]
    have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
    push_cast
    have h1 : ((v : ℚ) ^ 2) ^ m *
          ((α : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 + (β : ℚ) * ((u : ℚ) / (v : ℚ)) + (γ : ℚ)) ^ m =
        ((α : ℚ) * (u : ℚ) ^ 2 + (β : ℚ) * (u : ℚ) * (v : ℚ) + (γ : ℚ) * (v : ℚ) ^ 2) ^ m := by
      rw [← mul_pow]; congr 1; field_simp [hvQ]
    calc (v : ℚ) ^ (2 * m) *
          ((c₀ : ℚ) * ((α : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 + (β : ℚ) * ((u : ℚ) / (v : ℚ)) + (γ : ℚ)) ^ m)
        = (c₀ : ℚ) * (((v : ℚ) ^ 2) ^ m *
            ((α : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 + (β : ℚ) * ((u : ℚ) / (v : ℚ)) + (γ : ℚ)) ^ m) := by
            rw [pow_mul]; ring
      _ = (c₀ : ℚ) * ((α : ℚ) * (u : ℚ) ^ 2 + (β : ℚ) * (u : ℚ) * (v : ℚ) + (γ : ℚ) * (v : ℚ) ^ 2) ^ m := by
            rw [h1]

/-- **Homogeneous Binary Form 3-Branch Factorization with Explicit Height Bounds**:
Every nonzero homogeneous binary form `C ∈ ℤ[u, v]` of degree `2 * m` (`1 ≤ m`) with
`maxCoeff2 C ≤ H_C` and `projRoots C ⊆ {pt₁, pt₂}` factors over `ℤ` into one of the three
canonical forms of `canonicalParam_of_step4_pullback_bound`, with `|c₀| ≤ H_C` and all
linear/quadratic coefficients bounded by `denomFactorHeightBound m H_C`. -/
theorem denom_factor_of_projRoots_subset_pair {C : IntBivPoly} {m H_C : ℕ}
    (hm : 1 ≤ m) (hC : C.IsHomogeneous (2 * m)) (hC0 : C ≠ 0) (hHC : maxCoeff2 C ≤ H_C)
    {pt₁ pt₂ : Option Qbar} (hroots : projRoots C ⊆ {pt₁, pt₂}) :
    let L := denomFactorHeightBound m H_C
    (∃ c₀ α β : ℤ, c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧ α.natAbs ≤ L ∧ β.natAbs ≤ L ∧
      (α ≠ 0 ∨ β ≠ 0) ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α * u + β * v) ^ (2 * m))) ∨
    (∃ (a b : ℕ) (c₀ α₁ β₁ α₂ β₂ : ℤ), 1 ≤ a ∧ 1 ≤ b ∧ a + b = 2 * m ∧
      c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧
      α₁.natAbs ≤ L ∧ β₁.natAbs ≤ L ∧ α₂.natAbs ≤ L ∧ β₂.natAbs ≤ L ∧
      α₁ * β₂ - α₂ * β₁ ≠ 0 ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b)) ∨
    (∃ c₀ α β γ : ℤ, c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧ α ≠ 0 ∧
      α.natAbs ≤ L ∧ β.natAbs ≤ L ∧ γ.natAbs ≤ L ∧
      ¬ IsSquare (β ^ 2 - 4 * α * γ) ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ m)) := by
  intro L
  set p := dehomog C
  have hp0 : p ≠ 0 := dehomog_ne_zero hC hC0
  have hp_deg_le : p.natDegree ≤ 2 * m := dehomog_natDegree_le hC
  have hp_H : maxCoeff1 p ≤ H_C := le_trans (maxCoeff1_dehomog_le hC) hHC
  have hL_ge1 : 1 ≤ L := denomFactorHeightBound_ge_one m H_C
  -- Case split on `p.natDegree = 0`, `1 ≤ p.natDegree < 2 * m`, or `p.natDegree = 2 * m`.
  by_cases hd0 : p.natDegree = 0
  · -- Case 0: `C(u, v) = c₀ * v ^ (2 * m)` (Branch 1 with `α = 0, β = 1`).
    left
    let c₀ : ℤ := p.coeff 0
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0; dsimp only [c₀] at h0; apply hp0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]
    have hc₀_le : c₀.natAbs ≤ H_C := le_trans (natAbs_coeff_le_maxCoeff1 p 0) hp_H
    refine ⟨c₀, 0, 1, hc₀_ne, hc₀_le, by simp, by simpa using hL_ge1, Or.inr one_ne_zero, ?_⟩
    intro u v
    rw [evalInt_eq_sum_dehomog hC u v, Finset.sum_eq_single 0]
    · simp [c₀, p]
    · intro i _ hne
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]; simp
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · by_cases hdlt : p.natDegree < 2 * m
    · -- Case 1: `1 ≤ p.natDegree < 2 * m`, so `none ∈ projRoots C`, hence `p` has at most 1 root in `ℚ̄`.
      right; left
      have hnone : none ∈ projRoots C := (evalQbar_one_zero_eq_zero_iff hC hC0).mpr hdlt
      have huniq : ∃ t : Qbar, ∀ z : Qbar, Polynomial.aeval z (p.map (Int.castRingHom Qbar)) = 0 → z = t := by
        rcases hroots hnone with h1 | h2
        · cases pt₂ with
          | none =>
            refine ⟨0, fun z hz => ?_⟩
            have hmem : some z ∈ projRoots C := by
              change evalQbar C z 1 = 0
              rw [evalQbar_t_one_eq_aeval_dehomog]; exact hz
            rcases hroots hmem with h | h
            · rw [← h1] at h; cases h
            · have h' := Set.mem_singleton_iff.mp h; cases h'
          | some t =>
            refine ⟨t, fun z hz => ?_⟩
            have hmem : some z ∈ projRoots C := by
              change evalQbar C z 1 = 0
              rw [evalQbar_t_one_eq_aeval_dehomog]; exact hz
            rcases hroots hmem with h | h
            · rw [← h1] at h; cases h
            · exact Option.some.inj (Set.mem_singleton_iff.mp h)
        · have h2' : none = pt₂ := Set.mem_singleton_iff.mp h2
          cases pt₁ with
          | none =>
            refine ⟨0, fun z hz => ?_⟩
            have hmem : some z ∈ projRoots C := by
              change evalQbar C z 1 = 0
              rw [evalQbar_t_one_eq_aeval_dehomog]; exact hz
            rcases hroots hmem with h | h
            · cases h
            · have h' := Set.mem_singleton_iff.mp h; rw [← h2'] at h'; cases h'
          | some t =>
            refine ⟨t, fun z hz => ?_⟩
            have hmem : some z ∈ projRoots C := by
              change evalQbar C z 1 = 0
              rw [evalQbar_t_one_eq_aeval_dehomog]; exact hz
            rcases hroots hmem with h | h
            · exact Option.some.inj h
            · have h' := Set.mem_singleton_iff.mp h; rw [← h2'] at h'; cases h'
      rcases huniq with ⟨t, ht⟩
      obtain ⟨c₀, α₁, β₁, hc₀_ne, hα₁_ne, hp_eq, hc₀_le, hL₁_dvd⟩ :=
        int_poly_eq_const_mul_linear_pow_of_one_root hp0 (by omega) ht
      let a := p.natDegree
      let b := 2 * m - a
      have hL₁_ne : Polynomial.C α₁ * X + Polynomial.C β₁ ≠ 0 := by
        intro h0
        have hc := congrArg (fun f : ℤ[X] => f.coeff 1) h0
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at hc
        exact hα₁_ne hc
      have hα₁_le : α₁.natAbs ≤ L := by
        have h := factor_coeff_le_denomFactorHeightBound hL₁_dvd hL₁_ne hp0 hp_deg_le hp_H 1
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, add_zero] at h
        exact h
      have hβ₁_le : β₁.natAbs ≤ L := by
        have h := factor_coeff_le_denomFactorHeightBound hL₁_dvd hL₁_ne hp0 hp_deg_le hp_H 0
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
          zero_add, Polynomial.coeff_C_zero] at h
        exact h
      have hC_ab : C.IsHomogeneous (a + b) := by
        have : a + b = 2 * m := by omega
        rwa [this]
      have hp_eq' : dehomog C = Polynomial.C c₀ * (Polynomial.C α₁ * X + Polynomial.C β₁) ^ a *
          (Polynomial.C (0 : ℤ) * X + Polynomial.C (1 : ℤ)) ^ b := by
        change p = _
        rw [hp_eq]
        simp [a]
      refine ⟨a, b, c₀, α₁, β₁, 0, 1, by omega, by omega, by omega, hc₀_ne,
        le_trans hc₀_le hp_H, hα₁_le, hβ₁_le, by simp, by simpa using hL_ge1,
        by simpa using hα₁_ne, ?_⟩
      intro u v
      exact evalInt_eq_of_dehomog_split_linear hC_ab hp_eq' u v
    · -- Case 2: `p.natDegree = 2 * m`. All roots of `p` in `ℚ̄` lie in `{t₁, t₂}`.
      have hdeg_eq : p.natDegree = 2 * m := by omega
      let t₁ : Qbar := pt₁.getD 0
      let t₂ : Qbar := pt₂.getD 0
      have hp_roots : ∀ z : Qbar, Polynomial.aeval z (p.map (Int.castRingHom Qbar)) = 0 →
          z = t₁ ∨ z = t₂ := by
        intro z hz
        have hmem : some z ∈ projRoots C := by
          change evalQbar C z 1 = 0
          rw [evalQbar_t_one_eq_aeval_dehomog]; exact hz
        rcases hroots hmem with h1 | h2
        · left; simp [t₁, ← h1]
        · right; have h2' : some z = pt₂ := Set.mem_singleton_iff.mp h2; simp [t₂, ← h2']
      rcases int_poly_two_roots_classification hm hp0 hdeg_eq hp_roots with
        ⟨c₀, α, β, hc₀_ne, hα_ne, hp_eq, hc₀_le, hL_dvd⟩ |
        ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀_ne, hα₁_ne, hα₂_ne, hdet, hp_eq, hc₀_le, hL₁_dvd, hL₂_dvd⟩ |
        ⟨c₀, α, β, γ, hc₀_ne, hα_ne, hnot_sq, hp_eq, hc₀_le, hQ_dvd⟩
      · left
        have hL_ne : Polynomial.C α * X + Polynomial.C β ≠ 0 := by
          intro h0; have hc := congrArg (fun f : ℤ[X] => f.coeff 1) h0
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
            Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at hc; exact hα_ne hc
        refine ⟨c₀, α, β, hc₀_ne, le_trans hc₀_le hp_H,
          by have h := factor_coeff_le_denomFactorHeightBound hL_dvd hL_ne hp0 hp_deg_le hp_H 1
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
               Polynomial.coeff_C_succ, add_zero] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hL_dvd hL_ne hp0 hp_deg_le hp_H 0
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
               zero_add, Polynomial.coeff_C_zero] at h; exact h,
          Or.inl hα_ne, fun u v => evalInt_eq_of_dehomog_linear_pow hC hp_eq u v⟩
      · right; left
        have hL₁_ne : Polynomial.C α₁ * X + Polynomial.C β₁ ≠ 0 := by
          intro h0; have hc := congrArg (fun f : ℤ[X] => f.coeff 1) h0
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
            Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at hc; exact hα₁_ne hc
        have hL₂_ne : Polynomial.C α₂ * X + Polynomial.C β₂ ≠ 0 := by
          intro h0; have hc := congrArg (fun f : ℤ[X] => f.coeff 1) h0
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
            Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_zero] at hc; exact hα₂_ne hc
        have hC_ab : C.IsHomogeneous (a + b) := by rwa [hab]
        refine ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀_ne, le_trans hc₀_le hp_H,
          by have h := factor_coeff_le_denomFactorHeightBound hL₁_dvd hL₁_ne hp0 hp_deg_le hp_H 1
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
               Polynomial.coeff_C_succ, add_zero] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hL₁_dvd hL₁_ne hp0 hp_deg_le hp_H 0
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
               zero_add, Polynomial.coeff_C_zero] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hL₂_dvd hL₂_ne hp0 hp_deg_le hp_H 1
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
               Polynomial.coeff_C_succ, add_zero] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hL₂_dvd hL₂_ne hp0 hp_deg_le hp_H 0
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
               zero_add, Polynomial.coeff_C_zero] at h; exact h,
          hdet, fun u v => evalInt_eq_of_dehomog_split_linear hC_ab hp_eq u v⟩
      · right; right
        have hQ_ne : Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ ≠ 0 := by
          intro h0; have hc := congrArg (fun f : ℤ[X] => f.coeff 2) h0
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
            ↓reduceIte, mul_one, mul_zero, add_zero, Polynomial.coeff_zero] at hc; exact hα_ne hc
        refine ⟨c₀, α, β, γ, hc₀_ne, le_trans hc₀_le hp_H, hα_ne,
          by have h := factor_coeff_le_denomFactorHeightBound hQ_dvd hQ_ne hp0 hp_deg_le hp_H 2
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
               Polynomial.coeff_X_of_ne_one (by omega : (2 : ℕ) ≠ 1), Polynomial.coeff_C_succ,
               ↓reduceIte, mul_one, mul_zero, add_zero] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hQ_dvd hQ_ne hp0 hp_deg_le hp_H 1
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
               Polynomial.coeff_X_one, Polynomial.coeff_C_succ, OfNat.one_ne_ofNat, ↓reduceIte,
               mul_zero, zero_add, add_zero, mul_one] at h; exact h,
          by have h := factor_coeff_le_denomFactorHeightBound hQ_dvd hQ_ne hp0 hp_deg_le hp_H 0
             simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
               Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, OfNat.zero_ne_ofNat, ↓reduceIte,
               mul_zero, zero_add] at h; exact h,
          hnot_sq, fun u v => evalInt_eq_of_dehomog_quad_pow hC hp_eq u v⟩

/-! ### 5. Bridging Non-Vanishing Conditions to `canonicalParam_of_step4_pullback_bound` -/

private lemma evalQbar_linSubst (p q r s : ℤ) (P : IntBivPoly) (u v : Qbar) :
    evalQbar (linSubst p q r s P) u v = evalQbar P ((p : Qbar) * u + (q : Qbar) * v)
      ((r : Qbar) * u + (s : Qbar) * v) := by
  unfold evalQbar toAlgClosure linSubst
  have hcomp :
      ((MvPolynomial.aeval ![u, v]).toRingHom.comp (MvPolynomial.map (Int.castRingHom Qbar))).comp
        (MvPolynomial.aeval
          ![MvPolynomial.C p * varX + MvPolynomial.C q * varY,
            MvPolynomial.C r * varX + MvPolynomial.C s * varY]).toRingHom =
      (MvPolynomial.aeval ![(p : Qbar) * u + (q : Qbar) * v,
        (r : Qbar) * u + (s : Qbar) * v]).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom Qbar)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [varX, varY]
  exact RingHom.congr_fun hcomp P

private lemma evalQbar_eq_quadEven_add_quadOdd {P : IntBivPoly} {N : ℕ} {D : ℤ}
    (hP : P.IsHomogeneous N) {δ : Qbar} (hδ : δ ^ 2 = (D : Qbar)) :
    evalQbar P δ 1 = ((quadEvenSum P N D : ℤ) : Qbar) + δ * ((quadOddSum P N D : ℤ) : Qbar) := by
  rw [evalQbar_eq_sum_dehomog hP δ 1]
  unfold quadEvenSum quadOddSum
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_dehomog_of_isHomogeneous hP i, ite_eq_left hi', one_pow, mul_one]
  by_cases heven : i % 2 = 0
  · have hodd : ¬ (i % 2 = 1) := by omega
    rw [ite_eq_left heven, ite_eq_right hodd]
    simp only [mul_zero, add_zero]
    have hpow : δ ^ i = (D : Qbar) ^ (i / 2) := by
      have hi_eq : i = 2 * (i / 2) := by omega
      conv_lhs => rw [hi_eq, pow_mul, hδ]
    rw [hpow]
  · have hodd : i % 2 = 1 := by omega
    rw [ite_eq_right heven, ite_eq_left hodd]
    simp only [zero_add]
    have hpow : δ ^ i = δ * (D : Qbar) ^ (i / 2) := by
      have hi_eq : i = 2 * (i / 2) + 1 := by omega
      conv_lhs => rw [hi_eq, pow_succ, pow_mul, hδ, mul_comm]
    rw [hpow]; ring

private lemma quadEven_or_quadOdd_ne_zero_of_evalQbar_ne_zero {P : IntBivPoly} {m : ℕ}
    {α β γ : ℤ} (hP : P.IsHomogeneous (2 * m)) (hα : α ≠ 0)
    {t : Qbar} (ht_root : (α : Qbar) * t ^ 2 + (β : Qbar) * t + (γ : Qbar) = 0)
    (hPt : evalQbar P t 1 ≠ 0) :
    quadEvenSum (linSubst 1 (-β) 0 (2 * α) P) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
    quadOddSum (linSubst 1 (-β) 0 (2 * α) P) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 := by
  let δ : Qbar := (2 * (α : Qbar)) * t + (β : Qbar)
  have hδ_sq : δ ^ 2 = ((β ^ 2 - 4 * α * γ : ℤ) : Qbar) := by
    push_cast
    dsimp only [δ]
    linear_combination 4 * (α : Qbar) * ht_root
  have hlin_hom : (linSubst 1 (-β) 0 (2 * α) P).IsHomogeneous (2 * m) :=
    isHomogeneous_linSubst hP 1 (-β) 0 (2 * α)
  have hev1 := evalQbar_eq_quadEven_add_quadOdd hlin_hom hδ_sq
  have hev2 : evalQbar (linSubst 1 (-β) 0 (2 * α) P) δ 1 =
      (2 * (α : Qbar)) ^ (2 * m) * evalQbar P t 1 := by
    rw [evalQbar_linSubst]
    have hx : ((1 : ℤ) : Qbar) * δ + ((-β : ℤ) : Qbar) * 1 = (2 * (α : Qbar)) * t := by
      push_cast; dsimp only [δ]; ring
    have hy : ((0 : ℤ) : Qbar) * δ + ((2 * α : ℤ) : Qbar) * 1 = (2 * (α : Qbar)) * 1 := by
      push_cast; ring
    rw [hx, hy]
    exact evalQbar_smul_of_isHomogeneous hP (2 * (α : Qbar)) t 1
  have hne : evalQbar (linSubst 1 (-β) 0 (2 * α) P) δ 1 ≠ 0 := by
    rw [hev2]
    have h2α : (2 * (α : Qbar)) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hα)
    exact mul_ne_zero (pow_ne_zero (2 * m) h2α) hPt
  by_contra hboth
  push Not at hboth
  rw [hboth.1, hboth.2] at hev1
  simp at hev1
  exact hne hev1

private lemma evalInt_ne_zero_of_not_projRoot_linear {P : IntBivPoly} {N : ℕ}
    (hP : P.IsHomogeneous N) {α β : ℤ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hnot : (if α = 0 then (none : Option Qbar) else some (-(β : Qbar) / (α : Qbar))) ∉ projRoots P) :
    evalInt P β (-α) ≠ 0 := by
  intro h0
  apply hnot
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left rfl]
    change evalQbar P 1 0 = 0
    have hβ : β ≠ 0 := hαβ.resolve_left (fun h => h rfl)
    have h1 : evalQbar P (β : Qbar) 0 = 0 := by
      simp only [neg_zero] at h0
      rw [show (0 : Qbar) = ((0 : ℤ) : Qbar) from Int.cast_zero.symm, evalQbar_int_eq, h0, Int.cast_zero]
    have h2 : evalQbar P ((β : Qbar) * 1) ((β : Qbar) * 0) = (β : Qbar) ^ N * evalQbar P 1 0 :=
      evalQbar_smul_of_isHomogeneous hP (β : Qbar) 1 0
    simp only [mul_one, mul_zero] at h2
    rw [h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero N (Int.cast_ne_zero.mpr hβ))
  · rw [ite_eq_right hα]
    change evalQbar P (-(β : Qbar) / (α : Qbar)) 1 = 0
    have h1 : evalQbar P (β : Qbar) (-(α : Qbar)) = 0 := by
      rw [show -(α : Qbar) = ((-α : ℤ) : Qbar) from (Int.cast_neg α).symm, evalQbar_int_eq, h0, Int.cast_zero]
    have h2 : evalQbar P ((-(α : Qbar)) * (-(β : Qbar) / (α : Qbar))) ((-(α : Qbar)) * 1) =
        (-(α : Qbar)) ^ N * evalQbar P (-(β : Qbar) / (α : Qbar)) 1 :=
      evalQbar_smul_of_isHomogeneous hP (-(α : Qbar)) (-(β : Qbar) / (α : Qbar)) 1
    have hαQ : (α : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα
    have hsimp1 : (-(α : Qbar)) * (-(β : Qbar) / (α : Qbar)) = (β : Qbar) := by
      field_simp [hαQ]
    rw [hsimp1, mul_one, h1] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero N (neg_ne_zero.mpr hαQ))

private lemma evalInt_neg_ne_zero_of_not_projRoot_linear {P : IntBivPoly} {N : ℕ}
    (hP : P.IsHomogeneous N) {α β : ℤ} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hnot : (if α = 0 then (none : Option Qbar) else some (-(β : Qbar) / (α : Qbar))) ∉ projRoots P) :
    evalInt P (-β) α ≠ 0 := by
  have h1 := evalInt_ne_zero_of_not_projRoot_linear hP hαβ hnot
  intro h0
  apply h1
  apply Int.cast_injective (α := Qbar)
  rw [← evalQbar_int_eq, show (β : Qbar) = (-1 : Qbar) * (-(β : Qbar)) by ring,
    show ((-α : ℤ) : Qbar) = (-1 : Qbar) * (α : Qbar) by push_cast; ring,
    evalQbar_smul_of_isHomogeneous hP (-1) (-(β : Qbar)) (α : Qbar)]
  have h2 : evalQbar P (-(β : Qbar)) (α : Qbar) = 0 := by
    rw [show -(β : Qbar) = ((-β : ℤ) : Qbar) from (Int.cast_neg β).symm, evalQbar_int_eq, h0, Int.cast_zero]
  rw [h2, mul_zero, Int.cast_zero]

/-! ### 6. Step 4 → Step 5 (`CanonicalParam g`) Theorem -/

/-- **Step 4 → Step 5 (`CanonicalParam g`) Theorem from Function-Field Pole Count**:
Given homogeneous degree-`2 * m` binary forms `(A, B, C)` (`1 ≤ m`) on `g = 0` with
`maxCoeff2 A ≤ H`, `maxCoeff2 B ≤ H`, `maxCoeff2 C ≤ H`, `C ≠ 0`, such that:
1. `(A, B, C)` has no common projective root over `ℚ̄` (base-point-free),
2. `(A/C, B/C)` is nonconstant on integer points where `C ≠ 0`,
3. the rational functions `x = A(t,1)/C(t,1)` and `y = B(t,1)/C(t,1)` in `RatFunc ℚ̄` have
   at most `2` places at infinity (`{ v | 1 < v.1 x ∨ 1 < v.1 y }.encard ≤ 2`),
then there exists a `CanonicalParam g` with explicit polynomial bit-size bound
`p.bitSize ≤ 4 * H.size + H.size + (13 * m + 4) * (denomFactorHeightBound m H).size + 88 * m + 34`. -/
theorem canonicalParam_of_step4_placesAtInf_le_two
    {g A B C : IntBivPoly} {m H : ℕ}
    (hm : 1 ≤ m)
    (hA : A.IsHomogeneous (2 * m)) (hB : B.IsHomogeneous (2 * m)) (hC : C.IsHomogeneous (2 * m))
    (hC0 : C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    (hcop : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ, evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁))
    (hpoles :
      let x : QbarFun := toRatQbar (dehomog A) / toRatQbar (dehomog C)
      let y : QbarFun := toRatQbar (dehomog B) / toRatQbar (dehomog C)
      { v : CurvePlace QbarFun | 1 < v.1 x ∨ 1 < v.1 y }.encard ≤ 2) :
    ∃ p : CanonicalParam g,
      p.bitSize ≤ 4 * H.size + H.size +
        (13 * m + 4) * (denomFactorHeightBound m H).size + 88 * m + 34 := by
  have hproj_le : (projRoots C).encard ≤ 2 :=
    le_trans (projRoots_encard_le_placesAtInf hA hB hC hC0 hcop) hpoles
  obtain ⟨pt₁, pt₂, hsub⟩ := exists_subset_pair_of_encard_le_two hproj_le
  have hfac := denom_factor_of_projRoots_subset_pair hm hC hC0 hCH hsub
  apply canonicalParam_of_step4_pullback_bound hm hA hB hC hAH hBH hon
  rcases hfac with
    ⟨c₀, α, β, hc₀, hc₀_le, hα_le, hβ_le, hαβ, hC_eval⟩ |
    ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, hC_eval⟩ |
    ⟨c₀, α, β, γ, hc₀, hc₀_le, hα_ne, hα_le, hβ_le, hγ_le, hnot_sq, hC_eval⟩
  · -- Branch 1
    left
    let pt : Option Qbar := if α = 0 then none else some (-(β : Qbar) / (α : Qbar))
    have hpt_in : pt ∈ projRoots C := by
      by_cases hα : α = 0
      · subst hα
        simp only [pt, ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : 2 * m ≠ 0)] at h
        rw [show (1 : Qbar) = ((1 : ℤ) : Qbar) from Int.cast_one.symm,
          show (0 : Qbar) = ((0 : ℤ) : Qbar) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt, hα, ↓reduceIte]
        change evalQbar C (-(β : Qbar) / (α : Qbar)) 1 = 0
        have h1 : evalInt C β (-α) = 0 := by
          rw [hC_eval, show α * β + β * -α = 0 by ring, zero_pow (by omega : 2 * m ≠ 0), mul_zero]
        have h2 : evalQbar C (β : Qbar) (-(α : Qbar)) = 0 := by
          rw [show -(α : Qbar) = ((-α : ℤ) : Qbar) from (Int.cast_neg α).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α : Qbar)) (-(β : Qbar) / (α : Qbar)) 1
        have hsimp : (-(α : Qbar)) * (-(β : Qbar) / (α : Qbar)) = (β : Qbar) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero (2 * m) (neg_ne_zero.mpr hαQ))
    have hAB_ne : evalInt A β (-α) ≠ 0 ∨ evalInt B β (-α) ≠ 0 := by
      rcases hcop pt hpt_in with hA_not | hB_not
      · exact Or.inl (evalInt_ne_zero_of_not_projRoot_linear hA hαβ hA_not)
      · exact Or.inr (evalInt_ne_zero_of_not_projRoot_linear hB hαβ hB_not)
    rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
    rw [hC_eval u₁ v₁] at hC1 hneq
    rw [hC_eval u₂ v₂] at hC2 hneq
    have hlin1 : α * u₁ + β * v₁ ≠ 0 := fun h0 => hC1 (by rw [h0, zero_pow (by omega), mul_zero])
    have hlin2 : α * u₂ + β * v₂ ≠ 0 := fun h0 => hC2 (by rw [h0, zero_pow (by omega), mul_zero])
    have hneq' : evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
          evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m) ∨
        evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
          evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m) := by
      rcases hneq with h1 | h2
      · left; intro heq; apply h1
        calc evalInt A u₁ v₁ * (c₀ * (α * u₂ + β * v₂) ^ (2 * m))
            = c₀ * (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m)) := by ring
          _ = c₀ * (evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m)) := by rw [heq]
          _ = evalInt A u₂ v₂ * (c₀ * (α * u₁ + β * v₁) ^ (2 * m)) := by ring
      · right; intro heq; apply h2
        calc evalInt B u₁ v₁ * (c₀ * (α * u₂ + β * v₂) ^ (2 * m))
            = c₀ * (evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m)) := by ring
          _ = c₀ * (evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m)) := by rw [heq]
          _ = evalInt B u₂ v₂ * (c₀ * (α * u₁ + β * v₁) ^ (2 * m)) := by ring
    exact ⟨c₀, α, β, hc₀, hc₀_le, hα_le, hβ_le, hαβ, hC_eval, hAB_ne,
      ⟨u₁, v₁, u₂, v₂, hlin1, hlin2, hneq'⟩⟩
  · -- Branch 2
    right; left
    have hαβ₁ : α₁ ≠ 0 ∨ β₁ ≠ 0 := by
      by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    have hαβ₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 := by
      by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    let pt₁' : Option Qbar := if α₁ = 0 then none else some (-(β₁ : Qbar) / (α₁ : Qbar))
    let pt₂' : Option Qbar := if α₂ = 0 then none else some (-(β₂ : Qbar) / (α₂ : Qbar))
    have hpt₁_in : pt₁' ∈ projRoots C := by
      by_cases hα : α₁ = 0
      · subst hα
        simp only [pt₁', ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : a ≠ 0)] at h
        rw [show (1 : Qbar) = ((1 : ℤ) : Qbar) from Int.cast_one.symm,
          show (0 : Qbar) = ((0 : ℤ) : Qbar) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt₁', hα, ↓reduceIte]
        change evalQbar C (-(β₁ : Qbar) / (α₁ : Qbar)) 1 = 0
        have h1 : evalInt C β₁ (-α₁) = 0 := by
          rw [hC_eval, show α₁ * β₁ + β₁ * -α₁ = 0 by ring, zero_pow (by omega : a ≠ 0)]; ring
        have h2 : evalQbar C (β₁ : Qbar) (-(α₁ : Qbar)) = 0 := by
          rw [show -(α₁ : Qbar) = ((-α₁ : ℤ) : Qbar) from (Int.cast_neg α₁).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α₁ : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α₁ : Qbar)) (-(β₁ : Qbar) / (α₁ : Qbar)) 1
        have hsimp : (-(α₁ : Qbar)) * (-(β₁ : Qbar) / (α₁ : Qbar)) = (β₁ : Qbar) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero (2 * m) (neg_ne_zero.mpr hαQ))
    have hpt₂_in : pt₂' ∈ projRoots C := by
      by_cases hα : α₂ = 0
      · subst hα
        simp only [pt₂', ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : b ≠ 0)] at h
        rw [show (1 : Qbar) = ((1 : ℤ) : Qbar) from Int.cast_one.symm,
          show (0 : Qbar) = ((0 : ℤ) : Qbar) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt₂', hα, ↓reduceIte]
        change evalQbar C (-(β₂ : Qbar) / (α₂ : Qbar)) 1 = 0
        have h1 : evalInt C β₂ (-α₂) = 0 := by
          rw [hC_eval, show α₂ * β₂ + β₂ * -α₂ = 0 by ring, zero_pow (by omega : b ≠ 0)]; ring
        have h2 : evalQbar C (β₂ : Qbar) (-(α₂ : Qbar)) = 0 := by
          rw [show -(α₂ : Qbar) = ((-α₂ : ℤ) : Qbar) from (Int.cast_neg α₂).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α₂ : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α₂ : Qbar)) (-(β₂ : Qbar) / (α₂ : Qbar)) 1
        have hsimp : (-(α₂ : Qbar)) * (-(β₂ : Qbar) / (α₂ : Qbar)) = (β₂ : Qbar) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero (2 * m) (neg_ne_zero.mpr hαQ))
    have hAB₁ : evalInt A (-β₁) α₁ ≠ 0 ∨ evalInt B (-β₁) α₁ ≠ 0 := by
      rcases hcop pt₁' hpt₁_in with hA_not | hB_not
      · exact Or.inl (evalInt_neg_ne_zero_of_not_projRoot_linear hA hαβ₁ hA_not)
      · exact Or.inr (evalInt_neg_ne_zero_of_not_projRoot_linear hB hαβ₁ hB_not)
    have hAB₂ : evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0 := by
      rcases hcop pt₂' hpt₂_in with hA_not | hB_not
      · exact Or.inl (evalInt_ne_zero_of_not_projRoot_linear hA hαβ₂ hA_not)
      · exact Or.inr (evalInt_ne_zero_of_not_projRoot_linear hB hαβ₂ hB_not)
    exact ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le,
      hdet, hC_eval, hAB₁, hAB₂⟩
  · -- Branch 3
    right; right
    -- Pick a root `t ∈ ℚ̄` of `α t² + β t + γ = 0`.
    let qQbar : Polynomial Qbar :=
      Polynomial.C (α : Qbar) * X ^ 2 + Polynomial.C (β : Qbar) * X + Polynomial.C (γ : Qbar)
    have hq_deg : qQbar.degree ≠ 0 := by
      have hdeg2 : qQbar.natDegree = 2 := by
        have hαQ : (α : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα_ne
        dsimp only [qQbar]
        compute_degree!
      have hq_ne : qQbar ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg2; omega
      rw [Polynomial.degree_eq_natDegree hq_ne, hdeg2]; decide
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root qQbar hq_deg
    have ht_root : (α : Qbar) * t ^ 2 + (β : Qbar) * t + (γ : Qbar) = 0 := by
      simpa [qQbar, Polynomial.IsRoot] using ht
    -- Show `some t ∈ projRoots C`.
    have hpt_in : some t ∈ projRoots C := by
      change evalQbar C t 1 = 0
      -- `dehomog C = C c₀ * (C α * X² + C β * X + C γ)^m` because they agree on all `ℤ`.
      have hdehom : (dehomog C).map (Int.castRingHom Qbar) =
          Polynomial.C (c₀ : Qbar) * qQbar ^ m := by
        have hfun : ∀ u : ℤ, ((dehomog C).map (Int.castRingHom Qbar)).eval (u : Qbar) =
            (Polynomial.C (c₀ : Qbar) * qQbar ^ m).eval (u : Qbar) := by
          intro u
          have h1 : evalQbar C (u : Qbar) 1 = ((evalInt C u 1 : ℤ) : Qbar) := evalQbar_int_eq C u 1
          rw [evalQbar_t_one_eq_aeval_dehomog] at h1
          have h2 : Polynomial.aeval (u : Qbar) ((dehomog C).map (Int.castRingHom Qbar)) =
              ((dehomog C).map (Int.castRingHom Qbar)).eval (u : Qbar) := by
            simp [Polynomial.aeval_def]
          rw [h2, hC_eval u 1] at h1
          rw [h1]
          simp [qQbar]
        -- Two polynomials agreeing on all `ℤ` are equal.
        by_contra hne
        have hsub_ne : (dehomog C).map (Int.castRingHom Qbar) - Polynomial.C (c₀ : Qbar) * qQbar ^ m ≠ 0 :=
          sub_ne_zero.mpr hne
        let S : Finset ℤ := Finset.range (((dehomog C).map (Int.castRingHom Qbar) -
          Polynomial.C (c₀ : Qbar) * qQbar ^ m).natDegree + 1) |>.map
          ⟨fun n : ℕ => (n : ℤ), fun _ _ h => Int.ofNat.inj h⟩
        have hsub_roots : S.image (Int.castRingHom Qbar) ⊆
            ((dehomog C).map (Int.castRingHom Qbar) - Polynomial.C (c₀ : Qbar) * qQbar ^ m).roots.toFinset := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, _, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
            Polynomial.eval_sub, sub_eq_zero]
          exact hfun u
        have hcard1 : (S.image (Int.castRingHom Qbar)).card = S.card :=
          Finset.card_image_of_injective S Int.cast_injective
        have hcard2 := Finset.card_le_card hsub_roots
        have hcard3 : ((dehomog C).map (Int.castRingHom Qbar) -
            Polynomial.C (c₀ : Qbar) * qQbar ^ m).roots.toFinset.card ≤
            ((dehomog C).map (Int.castRingHom Qbar) -
            Polynomial.C (c₀ : Qbar) * qQbar ^ m).natDegree :=
          le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)
        have hS_card : S.card = ((dehomog C).map (Int.castRingHom Qbar) -
            Polynomial.C (c₀ : Qbar) * qQbar ^ m).natDegree + 1 := by
          simp [S]
        omega
      rw [evalQbar_t_one_eq_aeval_dehomog, hdehom, map_mul, map_pow]
      have hqt : Polynomial.aeval t qQbar = 0 := by
        rw [Polynomial.aeval_def]; exact ht
      rw [hqt, zero_pow (by omega : m ≠ 0), mul_zero]
    have hquad_ne :
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0) := by
      rcases hcop (some t) hpt_in with hA_not | hB_not
      · exact Or.inl (quadEven_or_quadOdd_ne_zero_of_evalQbar_ne_zero hA hα_ne ht_root hA_not)
      · exact Or.inr (quadEven_or_quadOdd_ne_zero_of_evalQbar_ne_zero hB hα_ne ht_root hB_not)
    rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
    rw [hC_eval u₁ v₁] at hC1 hneq
    rw [hC_eval u₂ v₂] at hC2 hneq
    have hq1 : α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2 ≠ 0 :=
      fun h0 => hC1 (by rw [h0, zero_pow (by omega), mul_zero])
    have hq2 : α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2 ≠ 0 :=
      fun h0 => hC2 (by rw [h0, zero_pow (by omega), mul_zero])
    have hneq' : evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
          evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m ∨
        evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
          evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m := by
      rcases hneq with h1 | h2
      · left; intro heq; apply h1
        calc evalInt A u₁ v₁ * (c₀ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m)
            = c₀ * (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m) := by ring
          _ = c₀ * (evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m) := by rw [heq]
          _ = evalInt A u₂ v₂ * (c₀ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m) := by ring
      · right; intro heq; apply h2
        calc evalInt B u₁ v₁ * (c₀ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m)
            = c₀ * (evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m) := by ring
          _ = c₀ * (evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m) := by rw [heq]
          _ = evalInt B u₂ v₂ * (c₀ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m) := by ring
    exact ⟨c₀, α, β, γ, hc₀, hc₀_le, hα_ne, hα_le, hβ_le, hγ_le, hnot_sq, hC_eval, hquad_ne,
      ⟨u₁, v₁, u₂, v₂, hq1, hq2, hneq'⟩⟩

end Smale5
