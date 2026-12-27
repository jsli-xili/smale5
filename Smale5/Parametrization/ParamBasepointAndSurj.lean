/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.NonhyperbolicDenomFactor

/-! # Removing base points

Homogenization and removal of common factors preserve the image at nonsingular points
and allow the denominator to be reduced.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial
open scoped Classical

private abbrev Qbar := AlgebraicNumbers
private abbrev QbarFun := RatFunc AlgebraicNumbers

/-- Embed a univariate integer polynomial into `RatFunc AlgebraicNumbers`. -/
def toRatFuncQbar (p : ℤ[X]) : QbarFun :=
  algebraMap (Polynomial Qbar) QbarFun (p.map (Int.castRingHom Qbar))

/-! ### 1. Bivariate-to-Ternary Homogenization (`homogBiv`) -/

/-- Exponent vector `(i, j, k) : Fin 3 →₀ ℕ` for ternary monomials `X₀^i X₁^j X₂^k`. -/
def monomialExp3 (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j, k]

@[simp] lemma monomialExp3_zero (i j k : ℕ) : monomialExp3 i j k 0 = i := rfl
@[simp] lemma monomialExp3_one (i j k : ℕ) : monomialExp3 i j k 1 = j := rfl
@[simp] lemma monomialExp3_two (i j k : ℕ) : monomialExp3 i j k 2 = k := rfl

lemma pullback3_homog_mul {P : IntTernPoly} {d : ℕ} (hP : P.IsHomogeneous d)
    (G A B C : IntBivPoly) :
    pullback3 P (G * A) (G * B) (G * C) = G ^ d * pullback3 P A B C := by
  unfold pullback3
  rw [MvPolynomial.as_sum P, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 = d := by
    have hd := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hd
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, mul_pow, mul_pow]
  have hGd : G ^ e 0 * G ^ e 1 * G ^ e 2 = G ^ d := by
    rw [← pow_add, ← pow_add, hdeg]
  calc (algebraMap ℤ IntBivPoly) (P.coeff e) *
        (G ^ e 0 * A ^ e 0 * (G ^ e 1 * B ^ e 1) * (G ^ e 2 * C ^ e 2))
      = (G ^ e 0 * G ^ e 1 * G ^ e 2) *
          ((algebraMap ℤ IntBivPoly) (P.coeff e) * (A ^ e 0 * B ^ e 1 * C ^ e 2)) := by ring
    _ = G ^ d * ((algebraMap ℤ IntBivPoly) (P.coeff e) * (A ^ e 0 * B ^ e 1 * C ^ e 2)) := by
          rw [hGd]

/-- Homogenization of `g ∈ ℤ[X, Y]` to degree `d` in `ℤ[X₀, X₁, X₂]`. -/
def homogBiv (g : IntBivPoly) (d : ℕ) : IntTernPoly :=
  ∑ e ∈ g.support, MvPolynomial.monomial (monomialExp3 (e 0) (e 1) (d - (e 0 + e 1))) (g.coeff e)

lemma isHomogeneous_homogBiv {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree ≤ d) :
    (homogBiv g d).IsHomogeneous d := by
  unfold homogBiv
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hle : e 0 + e 1 ≤ d := by
    have h1 : e.sum (fun _ n => n) ≤ g.totalDegree := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_three]
  simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two]
  omega

lemma evalInt3_homogBiv_one (g : IntBivPoly) (d : ℕ) (x y : ℤ) :
    evalInt3 (homogBiv g d) x y 1 = evalInt g x y := by
  unfold evalInt3 evalInt homogBiv
  rw [map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    monomialExp3_zero, monomialExp3_one, monomialExp3_two, one_pow, mul_one]

lemma coeff_homogBiv_monomialExp3 {g : IntBivPoly} {d : ℕ}
    (e : Fin 2 →₀ ℕ) (he : e ∈ g.support) :
    (homogBiv g d).coeff (monomialExp3 (e 0) (e 1) (d - (e 0 + e 1))) = g.coeff e := by
  unfold homogBiv
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · exact ite_eq_left rfl
  · intro e' _ hne
    rw [ite_eq_right]
    intro heq
    apply hne
    ext k; fin_cases k
    · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    · simpa using congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
  · intro hnot; exact False.elim (hnot he)

lemma homogBiv_ne_zero {g : IntBivPoly} {d : ℕ} (hg : g ≠ 0) :
    homogBiv g d ≠ 0 := by
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (MvPolynomial.support_eq_empty.not.mpr hg)
  intro h0
  have hc := coeff_homogBiv_monomialExp3 (d := d) e he
  rw [h0] at hc
  simp only [AddMonoidAlgebra.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp he hc.symm

lemma maxCoeff3_homogBiv_le (g : IntBivPoly) (d : ℕ) :
    maxCoeff3 (homogBiv g d) ≤ maxCoeff2 g := by
  unfold maxCoeff3
  refine Finset.sup_le fun f _ => ?_
  unfold homogBiv
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases h : ∃ e ∈ g.support, monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) = f
  · rcases h with ⟨e, he, rfl⟩
    rw [Finset.sum_eq_single e]
    · rw [ite_eq_left rfl]
      exact Finset.le_sup (f := fun m => (g.coeff m).natAbs) he
    · intro e' _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      ext k; fin_cases k
      · simpa using congrArg (fun m : Fin 3 →₀ ℕ => m 0) heq
      · simpa using congrArg (fun m : Fin 3 →₀ ℕ => m 1) heq
    · intro hnot; exact False.elim (hnot he)
  · push Not at h
    have hzero : ∑ e ∈ g.support,
        (if monomialExp3 (e 0) (e 1) (d - (e 0 + e 1)) = f then g.coeff e else 0) = 0 :=
      Finset.sum_eq_zero fun e he => ite_eq_right (h e he)
    rw [hzero]; simp

lemma evalInt_g_of_evalInt3_homogBiv_eq_zero {g : IntBivPoly} {d : ℕ}
    (hd : g.totalDegree ≤ d) {a b c : ℤ}
    (h0 : evalInt3 (homogBiv g d) a b c = 0) (hc : c ≠ 0) (hda : c ∣ a) (hdb : c ∣ b) :
    evalInt g (a / c) (b / c) = 0 := by
  have ha : c * (a / c) = a := Int.mul_ediv_cancel' hda
  have hb : c * (b / c) = b := Int.mul_ediv_cancel' hdb
  have hsc := evalInt3_homog_scale (isHomogeneous_homogBiv hd) c (a / c) (b / c) 1
  rw [ha, hb, mul_one, h0, evalInt3_homogBiv_one] at hsc
  exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero d hc)

/-! ### 2. Univariate-to-Bivariate Homogenization (`homogUniv`) -/

/-- Homogenization of `p ∈ ℤ[X]` to degree `N` in `ℤ[u, v]`. -/
def homogUniv (p : ℤ[X]) (N : ℕ) : IntBivPoly :=
  ∑ i ∈ Finset.range (N + 1), MvPolynomial.monomial (monomialExp i (N - i)) (p.coeff i)

lemma isHomogeneous_homogUniv (p : ℤ[X]) (N : ℕ) :
    (homogUniv p N).IsHomogeneous N := by
  unfold homogUniv
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_two]
  simp only [monomialExp, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  omega

lemma dehomog_homogUniv {p : ℤ[X]} {N : ℕ} (hdeg : p.natDegree ≤ N) :
    dehomog (homogUniv p N) = p := by
  unfold homogUniv dehomog
  rw [MvPolynomial.eval₂_sum]
  ext k
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (N + 1),
      (MvPolynomial.eval₂ Polynomial.C ![X, (1 : ℤ[X])]
        (MvPolynomial.monomial (monomialExp i (N - i)) (p.coeff i))).coeff k =
        if i = k then p.coeff i else 0 := by
    intro i _
    have h1 : MvPolynomial.eval₂ Polynomial.C ![X, (1 : ℤ[X])]
        (MvPolynomial.monomial (monomialExp i (N - i)) (p.coeff i)) =
        Polynomial.monomial i (p.coeff i) := by
      simpa [dehomog, monomialExp] using dehomog_monomial (monomialExp i (N - i)) (p.coeff i)
    rw [h1, Polynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; exact ite_eq_right hne
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have h0 : ∑ i ∈ Finset.range (N + 1), (if i = k then p.coeff i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_right (by have := Finset.mem_range.mp hi; omega)
    rw [h0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma homogUniv_dehomog {P : IntBivPoly} {N : ℕ} (hP : P.IsHomogeneous N) :
    homogUniv (dehomog P) N = P := by
  unfold homogUniv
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
      rw [ite_eq_left heq, coeff_dehomog_of_isHomogeneous hP (e 0), ite_eq_left (by omega)]
      simp [coeffIJ, heq]
    · intro i _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      simpa [monomialExp] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    · intro hnot; exact False.elim (hnot hi_mem)
  · have hc0 : P.coeff e = 0 := by
      by_contra hne
      have hd := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at hd
      simp at hd
      omega
    rw [hc0]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_right]
    intro heq
    apply hdeg
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp [monomialExp] at h0 h1
    omega

lemma maxCoeff2_homogUniv_le (p : ℤ[X]) (N : ℕ) :
    maxCoeff2 (homogUniv p N) ≤ maxCoeff1 p := by
  unfold maxCoeff2
  refine Finset.sup_le fun e _ => ?_
  unfold homogUniv
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases h : e 0 ≤ N ∧ e 1 = N - e 0
  · rw [Finset.sum_eq_single (e 0)]
    · have heq : monomialExp (e 0) (N - e 0) = e := by
        ext k; fin_cases k
        · simp [monomialExp]
        · simp [monomialExp, h.2]
      rw [ite_eq_left heq]
      by_cases hmem : e 0 ∈ p.support
      · exact Finset.le_sup (f := fun i => (p.coeff i).natAbs) hmem
      · rw [Polynomial.mem_support_iff, not_not] at hmem; simp [hmem]
    · intro i _ hne
      rw [ite_eq_right]
      intro heq
      apply hne
      simpa [monomialExp] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1)))
  · have hzero : ∑ i ∈ Finset.range (N + 1),
        (if monomialExp i (N - i) = e then p.coeff i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
      intro heq
      apply h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      simp [monomialExp] at h0 h1
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ⟨by omega, by omega⟩
    rw [hzero]; simp

lemma homogUniv_mul {p q : ℤ[X]} {N₁ N₂ : ℕ} (hp : p.natDegree ≤ N₁) (hq : q.natDegree ≤ N₂) :
    homogUniv (p * q) (N₁ + N₂) = homogUniv p N₁ * homogUniv q N₂ := by
  have hmul_hom : (homogUniv p N₁ * homogUniv q N₂).IsHomogeneous (N₁ + N₂) :=
    (isHomogeneous_homogUniv p N₁).mul (isHomogeneous_homogUniv q N₂)
  rw [← homogUniv_dehomog hmul_hom]
  have hdehom_mul : dehomog (homogUniv p N₁ * homogUniv q N₂) = p * q := by
    change MvPolynomial.eval₂ Polynomial.C ![X, (1 : ℤ[X])] (homogUniv p N₁ * homogUniv q N₂) = p * q
    rw [MvPolynomial.eval₂_mul]
    change dehomog (homogUniv p N₁) * dehomog (homogUniv q N₂) = p * q
    rw [dehomog_homogUniv hp, dehomog_homogUniv hq]
  rw [hdehom_mul]

lemma evalQbar_one_zero_homogUniv (p : ℤ[X]) (N : ℕ) :
    evalQbar (homogUniv p N) 1 0 = (p.coeff N : Qbar) := by
  unfold evalQbar toAlgClosure homogUniv
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single N]
  · rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [monomialExp]
  · intro i hi hne
    have hi' : i < N := by have := Finset.mem_range.mp hi; omega
    rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [monomialExp, zero_pow (by omega : N - i ≠ 0)]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self N)))

/-! ### 3. Gauss's Lemma Helpers for Clearing Denominators and Divisibility in `ℤ[X]` -/

private lemma clear_denom_poly (gQ : ℚ[X]) (hgQ : gQ ≠ 0) :
    ∃ (D : ℤ[X]) (q₀ : ℚ), D.IsPrimitive ∧ D ≠ 0 ∧ q₀ ≠ 0 ∧
      D.map (Int.castRingHom ℚ) = Polynomial.C q₀ * gQ := by
  let M : ℕ := ∏ i ∈ gQ.support, (gQ.coeff i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (gQ.coeff i).pos
  have hM_Q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  let gZ : ℤ[X] := ∑ i ∈ gQ.support,
    Polynomial.monomial i ((gQ.coeff i).num * ((M / (gQ.coeff i).den : ℕ) : ℤ))
  have hgZ_map : gZ.map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * gQ := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [gZ, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ gQ.support
    · rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl, eq_intCast]
        have hdvd : (gQ.coeff k).den ∣ M := Finset.dvd_prod_of_mem _ hk
        have hmul : ((M / (gQ.coeff k).den : ℕ) : ℚ) * ((gQ.coeff k).den : ℚ) = (M : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((gQ.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gQ.coeff k).den_nz
        have hrat : ((gQ.coeff k).num : ℚ) / ((gQ.coeff k).den : ℚ) = gQ.coeff k :=
          Rat.num_div_den (gQ.coeff k)
        push_cast
        calc ((gQ.coeff k).num : ℚ) * ((M / (gQ.coeff k).den : ℕ) : ℚ)
            = (((gQ.coeff k).num : ℚ) / ((gQ.coeff k).den : ℚ)) *
                (((M / (gQ.coeff k).den : ℕ) : ℚ) * ((gQ.coeff k).den : ℚ)) := by
                field_simp [hden_ne]
          _ = gQ.coeff k * (M : ℚ) := by rw [hrat, hmul]
          _ = (M : ℚ) * gQ.coeff k := by ring
      · intro i _ hne; exact ite_eq_right hne
      · intro hnot; exact False.elim (hnot hk)
    · have h0 : ∑ i ∈ gQ.support,
          (if i = k then (gQ.coeff i).num * ((M / (gQ.coeff i).den : ℕ) : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => ite_eq_right (fun heq => hk (by rw [← heq]; exact hi))
      rw [h0, map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
  have hgZ_ne : gZ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hgZ_map
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hM_Q) hgQ) hgZ_map.symm
  let D : ℤ[X] := gZ.primPart
  have hD_prim : D.IsPrimitive := Polynomial.isPrimitive_primPart gZ
  have hD_ne : D ≠ 0 := hD_prim.ne_zero
  have hcont_ne : gZ.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hgZ_ne
  have hcont_Q : (gZ.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
  refine ⟨D, (M : ℚ) / (gZ.content : ℚ), hD_prim, hD_ne, div_ne_zero hM_Q hcont_Q, ?_⟩
  have heq : gZ = Polynomial.C gZ.content * D := gZ.eq_C_content_mul_primPart
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) heq
  rw [hgZ_map, Polynomial.map_mul, Polynomial.map_C, eq_intCast] at hmap
  have hC : Polynomial.C ((M : ℚ) / (gZ.content : ℚ)) * gQ =
      Polynomial.C (gZ.content : ℚ)⁻¹ * (Polynomial.C (M : ℚ) * gQ) := by
    rw [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
  rw [hC, hmap, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hcont_Q, map_one, one_mul]

private lemma int_dvd_of_prim_map_dvd {D p : ℤ[X]} (hD : D.IsPrimitive)
    (hdvd : D.map (Int.castRingHom ℚ) ∣ p.map (Int.castRingHom ℚ)) : D ∣ p := by
  by_cases hp : p = 0
  · subst hp; exact dvd_zero D
  · rcases hdvd with ⟨qQ, hqQ⟩
    have hqQ_ne : qQ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hqQ
      exact hp ((Polynomial.map_eq_zero_iff Int.cast_injective).mp hqQ)
    obtain ⟨Q, q₀, hQ_prim, _, hq₀, hQ_map⟩ := clear_denom_poly qQ hqQ_ne
    have hmul : (D * Q).map (Int.castRingHom ℚ) = Polynomial.C q₀ * p.map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul, hQ_map, hqQ]; ring
    let a : ℤ := q₀.num
    let b : ℤ := (q₀.den : ℤ)
    have hb_ne : b ≠ 0 := Int.natCast_ne_zero.mpr q₀.den_nz
    have hq₀_eq : q₀ = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q₀).symm
    have heq_Q : (Polynomial.C b * (D * Q)).map (Int.castRingHom ℚ) =
        (Polynomial.C a * p).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_C, hmul, Polynomial.map_mul, Polynomial.map_C]
      simp only [eq_intCast]
      rw [← mul_assoc, ← Polynomial.C_mul, hq₀_eq]
      have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
      rw [mul_div_cancel₀ _ hbQ]
    have heq_Z : Polynomial.C b * (D * Q) = Polynomial.C a * p :=
      Polynomial.map_injective _ Int.cast_injective heq_Q
    have hDQ_prim : (D * Q).IsPrimitive := hD.mul hQ_prim
    have hc1 : (Polynomial.C b * (D * Q)).content = normalize b := by
      rw [Polynomial.content_C_mul, hDQ_prim.content_eq_one, mul_one]
    have hc2 : (Polynomial.C a * p).content = normalize a * p.content :=
      Polynomial.content_C_mul a p
    have hcont_eq : normalize b = normalize a * p.content := by
      rw [← hc1, heq_Z, hc2]
    have ha_dvd_b : a ∣ b := by
      have h1 : normalize a ∣ normalize b := ⟨p.content, hcont_eq⟩
      exact (associated_normalize b).dvd_iff_dvd_right.mpr
        ((associated_normalize a).dvd_iff_dvd_left.mpr h1)
    rcases ha_dvd_b with ⟨k, hk⟩
    have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hq₀
    have heq2 : Polynomial.C a * (Polynomial.C k * (D * Q)) = Polynomial.C a * p := by
      rw [← mul_assoc, ← Polynomial.C_mul, ← hk, heq_Z]
    have hp_eq : p = D * (Polynomial.C k * Q) := by
      have h3 := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ha_ne) heq2
      calc p = Polynomial.C k * (D * Q) := h3.symm
        _ = D * (Polynomial.C k * Q) := by ring
    exact ⟨Polynomial.C k * Q, hp_eq⟩

private lemma maxCoeff1_factor_le {p q : ℤ[X]} {N H : ℕ}
    (hq : q ≠ 0) (hdvd : p ∣ q) (hqdeg : q.natDegree ≤ N) (hqH : maxCoeff1 q ≤ H) :
    maxCoeff1 p ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H := by
  by_cases hp : p = 0
  · subst hp; simp [maxCoeff1]
  · unfold maxCoeff1
    refine Finset.sup_le fun k _ => ?_
    have hb := univariate_factor_coeff_bound hdvd hp hq k
    have h1 : (q.natDegree + 1) ^ 2 ≤ (N + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * q.natDegree + 2) ^ (2 * q.natDegree) ≤ (2 * N + 2) ^ (2 * N) := by
      calc (2 * q.natDegree + 2) ^ (2 * q.natDegree)
          ≤ (2 * N + 2) ^ (2 * q.natDegree) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (2 * N + 2) ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (p.coeff k).natAbs
        ≤ (q.natDegree + 1) ^ 2 * (2 * q.natDegree + 2) ^ (2 * q.natDegree) * maxCoeff1 q := hb
      _ ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hqH

/-! ### 4. Base-Point Removal for Homogeneous Binary Forms -/

/-- **Base-Point Removal (`remove_basepoints_homog`)**:
Given homogeneous degree-`N` binary forms `(A, B, C)` with `C ≠ 0`, `maxCoeff2 ≤ H`, and
nonconstant rational map `(A/C, B/C)`, divides out the exact projective GCD to produce
base-point-free homogeneous forms `(A', B', C')` of degree `1 ≤ N' ≤ N` with explicit
coefficient height bound `(N + 1)^2 * (2 * N + 2)^(2 * N) * H`, identical `RatFunc ℚ̄`
rational functions, and preserved integer evaluations. -/
theorem remove_basepoints_homog {A B C : IntBivPoly} {N H : ℕ}
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC0 : C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ, evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁)) :
    ∃ (N' : ℕ) (G A' B' C' : IntBivPoly),
      1 ≤ N' ∧ N' ≤ N ∧
      G.IsHomogeneous (N - N') ∧ G ≠ 0 ∧
      A'.IsHomogeneous N' ∧ B'.IsHomogeneous N' ∧ C'.IsHomogeneous N' ∧ C' ≠ 0 ∧
      A = G * A' ∧ B = G * B' ∧ C = G * C' ∧
      maxCoeff2 A' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H ∧
      maxCoeff2 B' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H ∧
      maxCoeff2 C' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H ∧
      (∀ pt ∈ projRoots C', pt ∉ projRoots A' ∨ pt ∉ projRoots B') ∧
      toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C') =
        toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C) ∧
      toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C') =
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C) ∧
      (∀ u v : ℤ, evalInt C u v ≠ 0 →
        evalInt C' u v ≠ 0 ∧
        (evalInt C u v ∣ evalInt A u v ↔ evalInt C' u v ∣ evalInt A' u v) ∧
        (evalInt C u v ∣ evalInt B u v ↔ evalInt C' u v ∣ evalInt B' u v) ∧
        (evalInt C u v ∣ evalInt A u v →
          evalInt A' u v / evalInt C' u v = evalInt A u v / evalInt C u v) ∧
        (evalInt C u v ∣ evalInt B u v →
          evalInt B' u v / evalInt C' u v = evalInt B u v / evalInt C u v)) ∧
      (∃ u₁ v₁ u₂ v₂ : ℤ, evalInt C' u₁ v₁ ≠ 0 ∧ evalInt C' u₂ v₂ ≠ 0 ∧
        (evalInt A' u₁ v₁ * evalInt C' u₂ v₂ ≠ evalInt A' u₂ v₂ * evalInt C' u₁ v₁ ∨
         evalInt B' u₁ v₁ * evalInt C' u₂ v₂ ≠ evalInt B' u₂ v₂ * evalInt C' u₁ v₁)) := by
  let a : ℤ[X] := dehomog A
  let b : ℤ[X] := dehomog B
  let c : ℤ[X] := dehomog C
  have ha_deg : a.natDegree ≤ N := dehomog_natDegree_le hA
  have hb_deg : b.natDegree ≤ N := dehomog_natDegree_le hB
  have hc_deg : c.natDegree ≤ N := dehomog_natDegree_le hC
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hC0
    rw [← homogUniv_dehomog hC]
    change homogUniv c N = 0
    rw [h0]
    simp [homogUniv]
  let aQ : ℚ[X] := a.map (Int.castRingHom ℚ)
  let bQ : ℚ[X] := b.map (Int.castRingHom ℚ)
  let cQ : ℚ[X] := c.map (Int.castRingHom ℚ)
  have hcQ_ne : cQ ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hc_ne
  let g₁Q : ℚ[X] := EuclideanDomain.gcd aQ bQ
  let gQ : ℚ[X] := EuclideanDomain.gcd g₁Q cQ
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    have hdvd : gQ ∣ cQ := EuclideanDomain.gcd_dvd_right _ _
    rw [h0, zero_dvd_iff] at hdvd
    exact hcQ_ne hdvd
  obtain ⟨D, q₀, hD_prim, hD_ne, hq₀, hD_map⟩ := clear_denom_poly gQ hgQ_ne
  have hD_dvd_a : D ∣ a := by
    apply int_dvd_of_prim_map_dvd hD_prim
    rw [hD_map]
    rcases dvd_trans (EuclideanDomain.gcd_dvd_left g₁Q cQ) (EuclideanDomain.gcd_dvd_left aQ bQ) with ⟨r, hr⟩
    refine ⟨Polynomial.C q₀⁻¹ * r, ?_⟩
    change aQ = Polynomial.C q₀ * gQ * (Polynomial.C q₀⁻¹ * r)
    rw [hr]
    calc gQ * r = Polynomial.C (q₀ * q₀⁻¹) * (gQ * r) := by rw [mul_inv_cancel₀ hq₀, map_one, one_mul]
      _ = (Polynomial.C q₀ * gQ) * (Polynomial.C q₀⁻¹ * r) := by rw [map_mul]; ring
  have hD_dvd_b : D ∣ b := by
    apply int_dvd_of_prim_map_dvd hD_prim
    rw [hD_map]
    rcases dvd_trans (EuclideanDomain.gcd_dvd_left g₁Q cQ) (EuclideanDomain.gcd_dvd_right aQ bQ) with ⟨r, hr⟩
    refine ⟨Polynomial.C q₀⁻¹ * r, ?_⟩
    change bQ = Polynomial.C q₀ * gQ * (Polynomial.C q₀⁻¹ * r)
    rw [hr]
    calc gQ * r = Polynomial.C (q₀ * q₀⁻¹) * (gQ * r) := by rw [mul_inv_cancel₀ hq₀, map_one, one_mul]
      _ = (Polynomial.C q₀ * gQ) * (Polynomial.C q₀⁻¹ * r) := by rw [map_mul]; ring
  have hD_dvd_c : D ∣ c := by
    apply int_dvd_of_prim_map_dvd hD_prim
    rw [hD_map]
    rcases EuclideanDomain.gcd_dvd_right g₁Q cQ with ⟨r, hr⟩
    refine ⟨Polynomial.C q₀⁻¹ * r, ?_⟩
    change cQ = Polynomial.C q₀ * gQ * (Polynomial.C q₀⁻¹ * r)
    rw [hr]
    calc gQ * r = Polynomial.C (q₀ * q₀⁻¹) * (gQ * r) := by rw [mul_inv_cancel₀ hq₀, map_one, one_mul]
      _ = (Polynomial.C q₀ * gQ) * (Polynomial.C q₀⁻¹ * r) := by rw [map_mul]; ring
  rcases hD_dvd_a with ⟨a₁, ha_eq⟩
  rcases hD_dvd_b with ⟨b₁, hb_eq⟩
  rcases hD_dvd_c with ⟨c₁, hc_eq⟩
  have hc₁_ne : c₁ ≠ 0 := fun h0 => hc_ne (by rw [hc_eq, h0, mul_zero])
  let N' : ℕ := max (max a₁.natDegree b₁.natDegree) c₁.natDegree
  have ha₁_deg : a₁.natDegree ≤ N' := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb₁_deg : b₁.natDegree ≤ N' := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₁_deg : c₁.natDegree ≤ N' := le_max_right _ _
  have hD_plus_N' : D.natDegree + N' ≤ N := by
    have hle_a : D.natDegree + a₁.natDegree ≤ N := by
      by_cases ha₁ : a₁ = 0
      · rw [ha₁, Polynomial.natDegree_zero, add_zero]
        exact le_trans (Polynomial.natDegree_le_of_dvd ⟨c₁, hc_eq⟩ hc_ne) hc_deg
      · rw [← Polynomial.natDegree_mul hD_ne ha₁, ← ha_eq]; exact ha_deg
    have hle_b : D.natDegree + b₁.natDegree ≤ N := by
      by_cases hb₁ : b₁ = 0
      · rw [hb₁, Polynomial.natDegree_zero, add_zero]
        exact le_trans (Polynomial.natDegree_le_of_dvd ⟨c₁, hc_eq⟩ hc_ne) hc_deg
      · rw [← Polynomial.natDegree_mul hD_ne hb₁, ← hb_eq]; exact hb_deg
    have hle_c : D.natDegree + c₁.natDegree ≤ N := by
      rw [← Polynomial.natDegree_mul hD_ne hc₁_ne, ← hc_eq]; exact hc_deg
    dsimp only [N']
    omega
  have hN'_le : N' ≤ N := by omega
  have hD_deg : D.natDegree ≤ N - N' := by omega
  let G : IntBivPoly := homogUniv D (N - N')
  let A' : IntBivPoly := homogUniv a₁ N'
  let B' : IntBivPoly := homogUniv b₁ N'
  let C' : IntBivPoly := homogUniv c₁ N'
  have hG_hom : G.IsHomogeneous (N - N') := isHomogeneous_homogUniv D (N - N')
  have hA'_hom : A'.IsHomogeneous N' := isHomogeneous_homogUniv a₁ N'
  have hB'_hom : B'.IsHomogeneous N' := isHomogeneous_homogUniv b₁ N'
  have hC'_hom : C'.IsHomogeneous N' := isHomogeneous_homogUniv c₁ N'
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hD_ne
    rw [← dehomog_homogUniv hD_deg]
    change dehomog G = 0
    rw [h0]; simp [dehomog]
  have hC'_ne : C' ≠ 0 := by
    intro h0
    apply hc₁_ne
    rw [← dehomog_homogUniv hc₁_deg]
    change dehomog C' = 0
    rw [h0]; simp [dehomog]
  have hA_eq : A = G * A' := by
    rw [← homogUniv_dehomog hA]
    change homogUniv a N = G * A'
    rw [ha_eq, show N = (N - N') + N' by omega, homogUniv_mul hD_deg ha₁_deg]
  have hB_eq : B = G * B' := by
    rw [← homogUniv_dehomog hB]
    change homogUniv b N = G * B'
    rw [hb_eq, show N = (N - N') + N' by omega, homogUniv_mul hD_deg hb₁_deg]
  have hC_eq : C = G * C' := by
    rw [← homogUniv_dehomog hC]
    change homogUniv c N = G * C'
    rw [hc_eq, show N = (N - N') + N' by omega, homogUniv_mul hD_deg hc₁_deg]
  -- Evaluation compatibility
  have heval_compat : ∀ u v : ℤ, evalInt C u v ≠ 0 →
      evalInt C' u v ≠ 0 ∧
      (evalInt C u v ∣ evalInt A u v ↔ evalInt C' u v ∣ evalInt A' u v) ∧
      (evalInt C u v ∣ evalInt B u v ↔ evalInt C' u v ∣ evalInt B' u v) ∧
      (evalInt C u v ∣ evalInt A u v →
        evalInt A' u v / evalInt C' u v = evalInt A u v / evalInt C u v) ∧
      (evalInt C u v ∣ evalInt B u v →
        evalInt B' u v / evalInt C' u v = evalInt B u v / evalInt C u v) := by
    intro u v hCuv
    have hAuv : evalInt A u v = evalInt G u v * evalInt A' u v := by rw [hA_eq]; simp [evalInt]
    have hBuv : evalInt B u v = evalInt G u v * evalInt B' u v := by rw [hB_eq]; simp [evalInt]
    have hCuv_eq : evalInt C u v = evalInt G u v * evalInt C' u v := by rw [hC_eq]; simp [evalInt]
    have hCuv_mul : evalInt G u v * evalInt C' u v ≠ 0 := hCuv_eq ▸ hCuv
    have hGuv : evalInt G u v ≠ 0 := left_ne_zero_of_mul hCuv_mul
    have hC'uv : evalInt C' u v ≠ 0 := right_ne_zero_of_mul hCuv_mul
    refine ⟨hC'uv, ?_, ?_, ?_, ?_⟩
    · rw [hAuv, hCuv_eq]; exact mul_dvd_mul_iff_left hGuv
    · rw [hBuv, hCuv_eq]; exact mul_dvd_mul_iff_left hGuv
    · intro hdiv
      have hdiv' : evalInt C' u v ∣ evalInt A' u v := by
        rw [hAuv, hCuv_eq] at hdiv; exact (mul_dvd_mul_iff_left hGuv).mp hdiv
      rcases hdiv' with ⟨k, hk⟩
      rw [hAuv, hCuv_eq, hk, Int.mul_ediv_cancel_left k hC'uv]
      have hk2 : evalInt G u v * (evalInt C' u v * k) = (evalInt G u v * evalInt C' u v) * k := by ring
      rw [hk2, Int.mul_ediv_cancel_left k hCuv_mul]
    · intro hdiv
      have hdiv' : evalInt C' u v ∣ evalInt B' u v := by
        rw [hBuv, hCuv_eq] at hdiv; exact (mul_dvd_mul_iff_left hGuv).mp hdiv
      rcases hdiv' with ⟨k, hk⟩
      rw [hBuv, hCuv_eq, hk, Int.mul_ediv_cancel_left k hC'uv]
      have hk2 : evalInt G u v * (evalInt C' u v * k) = (evalInt G u v * evalInt C' u v) * k := by ring
      rw [hk2, Int.mul_ediv_cancel_left k hCuv_mul]
  -- Nonconstancy of `(A', B', C')` and `1 ≤ N'`.
  have hnonconst' : ∃ u₁ v₁ u₂ v₂ : ℤ, evalInt C' u₁ v₁ ≠ 0 ∧ evalInt C' u₂ v₂ ≠ 0 ∧
      (evalInt A' u₁ v₁ * evalInt C' u₂ v₂ ≠ evalInt A' u₂ v₂ * evalInt C' u₁ v₁ ∨
       evalInt B' u₁ v₁ * evalInt C' u₂ v₂ ≠ evalInt B' u₂ v₂ * evalInt C' u₁ v₁) := by
    rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
    have hC1_eq : evalInt C u₁ v₁ = evalInt G u₁ v₁ * evalInt C' u₁ v₁ := by rw [hC_eq]; simp [evalInt]
    have hC2_eq : evalInt C u₂ v₂ = evalInt G u₂ v₂ * evalInt C' u₂ v₂ := by rw [hC_eq]; simp [evalInt]
    have hA1_eq : evalInt A u₁ v₁ = evalInt G u₁ v₁ * evalInt A' u₁ v₁ := by rw [hA_eq]; simp [evalInt]
    have hA2_eq : evalInt A u₂ v₂ = evalInt G u₂ v₂ * evalInt A' u₂ v₂ := by rw [hA_eq]; simp [evalInt]
    have hB1_eq : evalInt B u₁ v₁ = evalInt G u₁ v₁ * evalInt B' u₁ v₁ := by rw [hB_eq]; simp [evalInt]
    have hB2_eq : evalInt B u₂ v₂ = evalInt G u₂ v₂ * evalInt B' u₂ v₂ := by rw [hB_eq]; simp [evalInt]
    rw [hC1_eq] at hC1
    rw [hC2_eq] at hC2
    refine ⟨u₁, v₁, u₂, v₂, right_ne_zero_of_mul hC1, right_ne_zero_of_mul hC2, ?_⟩
    rcases hneq with h1 | h2
    · left; intro heq; apply h1
      rw [hA1_eq, hA2_eq, hC1_eq, hC2_eq]
      calc evalInt G u₁ v₁ * evalInt A' u₁ v₁ * (evalInt G u₂ v₂ * evalInt C' u₂ v₂)
          = evalInt G u₁ v₁ * evalInt G u₂ v₂ * (evalInt A' u₁ v₁ * evalInt C' u₂ v₂) := by ring
        _ = evalInt G u₁ v₁ * evalInt G u₂ v₂ * (evalInt A' u₂ v₂ * evalInt C' u₁ v₁) := by rw [heq]
        _ = evalInt G u₂ v₂ * evalInt A' u₂ v₂ * (evalInt G u₁ v₁ * evalInt C' u₁ v₁) := by ring
    · right; intro heq; apply h2
      rw [hB1_eq, hB2_eq, hC1_eq, hC2_eq]
      calc evalInt G u₁ v₁ * evalInt B' u₁ v₁ * (evalInt G u₂ v₂ * evalInt C' u₂ v₂)
          = evalInt G u₁ v₁ * evalInt G u₂ v₂ * (evalInt B' u₁ v₁ * evalInt C' u₂ v₂) := by ring
        _ = evalInt G u₁ v₁ * evalInt G u₂ v₂ * (evalInt B' u₂ v₂ * evalInt C' u₁ v₁) := by rw [heq]
        _ = evalInt G u₂ v₂ * evalInt B' u₂ v₂ * (evalInt G u₁ v₁ * evalInt C' u₁ v₁) := by ring
  have hN'_pos : 1 ≤ N' := by
    by_contra h0
    have hN0 : N' = 0 := by omega
    rcases hnonconst' with ⟨u₁, v₁, u₂, v₂, _, _, hneq⟩
    have hev0 : ∀ (P : IntBivPoly), P.IsHomogeneous 0 → ∀ u v : ℤ, evalInt P u v = coeffIJ P 0 0 := by
      intro P hP u v
      rw [evalInt_homog_eq_sum hP]
      simp
    have hA0 : A'.IsHomogeneous 0 := hN0 ▸ hA'_hom
    have hB0 : B'.IsHomogeneous 0 := hN0 ▸ hB'_hom
    have hC0' : C'.IsHomogeneous 0 := hN0 ▸ hC'_hom
    rcases hneq with h1 | h2
    · apply h1; rw [hev0 A' hA0 u₁ v₁, hev0 A' hA0 u₂ v₂, hev0 C' hC0' u₁ v₁, hev0 C' hC0' u₂ v₂]
    · apply h2; rw [hev0 B' hB0 u₁ v₁, hev0 B' hB0 u₂ v₂, hev0 C' hC0' u₁ v₁, hev0 C' hC0' u₂ v₂]
  -- Height bounds on `A', B', C'`
  have hA'_H : maxCoeff2 A' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H := by
    refine le_trans (maxCoeff2_homogUniv_le a₁ N') ?_
    by_cases ha0 : a = 0
    · have ha₁0 : a₁ = 0 := (mul_eq_zero.mp (ha_eq.symm.trans ha0)).resolve_left hD_ne
      rw [ha₁0]; simp [maxCoeff1]
    · exact maxCoeff1_factor_le ha0 ⟨D, by rw [mul_comm, ha_eq]⟩ ha_deg
        (le_trans (maxCoeff1_dehomog_le hA) hAH)
  have hB'_H : maxCoeff2 B' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H := by
    refine le_trans (maxCoeff2_homogUniv_le b₁ N') ?_
    by_cases hb0 : b = 0
    · have hb₁0 : b₁ = 0 := (mul_eq_zero.mp (hb_eq.symm.trans hb0)).resolve_left hD_ne
      rw [hb₁0]; simp [maxCoeff1]
    · exact maxCoeff1_factor_le hb0 ⟨D, by rw [mul_comm, hb_eq]⟩ hb_deg
        (le_trans (maxCoeff1_dehomog_le hB) hBH)
  have hC'_H : maxCoeff2 C' ≤ (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H :=
    le_trans (maxCoeff2_homogUniv_le c₁ N')
      (maxCoeff1_factor_le hc_ne ⟨D, by rw [mul_comm, hc_eq]⟩ hc_deg
        (le_trans (maxCoeff1_dehomog_le hC) hCH))
  -- Base-point-free property for `(A', B', C')`
  have hcop' : ∀ pt ∈ projRoots C', pt ∉ projRoots A' ∨ pt ∉ projRoots B' := by
    intro pt hptC
    cases pt with
    | none =>
      have hc₁_coeff0 : c₁.coeff N' = 0 := by
        change evalQbar C' 1 0 = 0 at hptC
        rw [evalQbar_one_zero_homogUniv] at hptC
        exact Int.cast_eq_zero.mp hptC
      have hc₁_lt : c₁.natDegree < N' := by
        by_contra hge
        have heq : c₁.natDegree = N' := by omega
        have hlc : c₁.coeff c₁.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hc₁_ne
        rw [heq] at hlc
        exact hlc hc₁_coeff0
      have hmax_ab : max a₁.natDegree b₁.natDegree = N' := by dsimp only [N'] at *; omega
      rcases max_choice a₁.natDegree b₁.natDegree with hab | hab
      · left
        have ha₁_deg_eq : a₁.natDegree = N' := hab.symm.trans hmax_ab
        have ha₁_ne : a₁ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at ha₁_deg_eq; omega
        change ¬ (evalQbar A' 1 0 = 0)
        rw [evalQbar_one_zero_homogUniv]
        exact Int.cast_ne_zero.mpr (by rw [← ha₁_deg_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr ha₁_ne)
      · right
        have hb₁_deg_eq : b₁.natDegree = N' := hab.symm.trans hmax_ab
        have hb₁_ne : b₁ ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hb₁_deg_eq; omega
        change ¬ (evalQbar B' 1 0 = 0)
        rw [evalQbar_one_zero_homogUniv]
        exact Int.cast_ne_zero.mpr (by rw [← hb₁_deg_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hb₁_ne)
    | some t =>
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hptA, hptB⟩
      have hevA : Polynomial.aeval t (a₁.map (Int.castRingHom Qbar)) = 0 := by
        change evalQbar A' t 1 = 0 at hptA
        rwa [evalQbar_t_one_eq_aeval_dehomog, dehomog_homogUniv ha₁_deg] at hptA
      have hevB : Polynomial.aeval t (b₁.map (Int.castRingHom Qbar)) = 0 := by
        change evalQbar B' t 1 = 0 at hptB
        rwa [evalQbar_t_one_eq_aeval_dehomog, dehomog_homogUniv hb₁_deg] at hptB
      have hevC : Polynomial.aeval t (c₁.map (Int.castRingHom Qbar)) = 0 := by
        change evalQbar C' t 1 = 0 at hptC
        rwa [evalQbar_t_one_eq_aeval_dehomog, dehomog_homogUniv hc₁_deg] at hptC
      have hbez1 : g₁Q = aQ * EuclideanDomain.gcdA aQ bQ + bQ * EuclideanDomain.gcdB aQ bQ :=
        EuclideanDomain.gcd_eq_gcd_ab aQ bQ
      have hbez2 : gQ = g₁Q * EuclideanDomain.gcdA g₁Q cQ + cQ * EuclideanDomain.gcdB g₁Q cQ :=
        EuclideanDomain.gcd_eq_gcd_ab g₁Q cQ
      let uA : ℚ[X] := EuclideanDomain.gcdA aQ bQ * EuclideanDomain.gcdA g₁Q cQ
      let uB : ℚ[X] := EuclideanDomain.gcdB aQ bQ * EuclideanDomain.gcdA g₁Q cQ
      let uC : ℚ[X] := EuclideanDomain.gcdB g₁Q cQ
      have hbez : gQ = aQ * uA + bQ * uB + cQ * uC := by
        dsimp only [uA, uB, uC]; rw [hbez2, hbez1]; ring
      have haQ_fac : aQ = D.map (Int.castRingHom ℚ) * a₁.map (Int.castRingHom ℚ) := by
        dsimp only [aQ]; rw [ha_eq, Polynomial.map_mul]
      have hbQ_fac : bQ = D.map (Int.castRingHom ℚ) * b₁.map (Int.castRingHom ℚ) := by
        dsimp only [bQ]; rw [hb_eq, Polynomial.map_mul]
      have hcQ_fac : cQ = D.map (Int.castRingHom ℚ) * c₁.map (Int.castRingHom ℚ) := by
        dsimp only [cQ]; rw [hc_eq, Polynomial.map_mul]
      have hD_map_ne : D.map (Int.castRingHom ℚ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hD_ne
      have hbez_cancel : Polynomial.C q₀⁻¹ =
          a₁.map (Int.castRingHom ℚ) * uA + b₁.map (Int.castRingHom ℚ) * uB +
          c₁.map (Int.castRingHom ℚ) * uC := by
        apply mul_left_cancel₀ hD_map_ne
        calc D.map (Int.castRingHom ℚ) * Polynomial.C q₀⁻¹
            = Polynomial.C q₀ * gQ * Polynomial.C q₀⁻¹ := by rw [hD_map]
          _ = Polynomial.C (q₀ * q₀⁻¹) * gQ := by rw [map_mul]; ring
          _ = gQ := by rw [mul_inv_cancel₀ hq₀, map_one, one_mul]
          _ = aQ * uA + bQ * uB + cQ * uC := hbez
          _ = D.map (Int.castRingHom ℚ) *
                (a₁.map (Int.castRingHom ℚ) * uA + b₁.map (Int.castRingHom ℚ) * uB +
                 c₁.map (Int.castRingHom ℚ) * uC) := by
              rw [haQ_fac, hbQ_fac, hcQ_fac]; ring
      have hmap_comp : ∀ p : ℤ[X],
          (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ Qbar) = p.map (Int.castRingHom Qbar) := by
        intro p
        rw [Polynomial.map_map]
        congr 1
      have hev_bez := congrArg (fun p : ℚ[X] => Polynomial.aeval t (p.map (algebraMap ℚ Qbar))) hbez_cancel
      simp only [Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul,
        hmap_comp, hevA, hevB, hevC, zero_mul, add_zero, Polynomial.aeval_C] at hev_bez
      have hq₀_inv_ne : (algebraMap ℚ Qbar) q₀⁻¹ ≠ 0 :=
        (map_ne_zero_iff (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective).mpr (inv_ne_zero hq₀)
      exact hq₀_inv_ne (by simpa using hev_bez)
  -- `RatFunc Qbar` preservation
  have hD_rat_ne : toRatFuncQbar D ≠ 0 := by
    unfold toRatFuncQbar
    have hmap_ne : D.map (Int.castRingHom Qbar) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hD_ne
    exact (map_ne_zero_iff (algebraMap (Polynomial Qbar) QbarFun)
      (RatFunc.algebraMap_injective Qbar)).mpr hmap_ne
  have hrat_A : toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C') =
      toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C) := by
    rw [dehomog_homogUniv ha₁_deg, dehomog_homogUniv hc₁_deg]
    change toRatFuncQbar a₁ / toRatFuncQbar c₁ = toRatFuncQbar a / toRatFuncQbar c
    rw [ha_eq, hc_eq]
    have hmul_toRat : ∀ p q : ℤ[X], toRatFuncQbar (p * q) = toRatFuncQbar p * toRatFuncQbar q := by
      intro p q; unfold toRatFuncQbar; rw [Polynomial.map_mul, map_mul]
    rw [hmul_toRat, hmul_toRat, mul_div_mul_left _ _ hD_rat_ne]
  have hrat_B : toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C') =
      toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C) := by
    rw [dehomog_homogUniv hb₁_deg, dehomog_homogUniv hc₁_deg]
    change toRatFuncQbar b₁ / toRatFuncQbar c₁ = toRatFuncQbar b / toRatFuncQbar c
    rw [hb_eq, hc_eq]
    have hmul_toRat : ∀ p q : ℤ[X], toRatFuncQbar (p * q) = toRatFuncQbar p * toRatFuncQbar q := by
      intro p q; unfold toRatFuncQbar; rw [Polynomial.map_mul, map_mul]
    rw [hmul_toRat, hmul_toRat, mul_div_mul_left _ _ hD_rat_ne]
  exact ⟨N', G, A', B', C', hN'_pos, hN'_le, hG_hom, hG_ne, hA'_hom, hB'_hom, hC'_hom, hC'_ne,
    hA_eq, hB_eq, hC_eq, hA'_H, hB'_H, hC'_H, hcop', hrat_A, hrat_B, heval_compat, hnonconst'⟩

/-- **Curve Membership Preservation Under Base-Point Removal**:
If `(A, B, C) = (G * A', G * B', G * C')` with `G ≠ 0` and the homogeneous curve equation
`pullback3 (homogBiv g d) A B C = 0` holds in `ℤ[u, v]`, then `pullback3 (homogBiv g d) A' B' C' = 0`,
so every integer evaluation of `(A'/C', B'/C')` lies on `g = 0`. -/
theorem onCurve_of_remove_basepoints {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree ≤ d)
    {G A B C A' B' C' : IntBivPoly} (hG : G ≠ 0)
    (hA : A = G * A') (hB : B = G * B') (hC : C = G * C')
    (hpoly : pullback3 (homogBiv g d) A B C = 0) :
    pullback3 (homogBiv g d) A' B' C' = 0 ∧
    (∀ u v : ℤ, evalInt C' u v ≠ 0 → evalInt C' u v ∣ evalInt A' u v →
      evalInt C' u v ∣ evalInt B' u v →
      evalInt g (evalInt A' u v / evalInt C' u v) (evalInt B' u v / evalInt C' u v) = 0) := by
  rw [hA, hB, hC, pullback3_homog_mul (isHomogeneous_homogBiv hd)] at hpoly
  have hpoly' : pullback3 (homogBiv g d) A' B' C' = 0 :=
    (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero d hG)
  refine ⟨hpoly', fun u v hC0 hdivA hdivB => ?_⟩
  have hev : evalInt3 (homogBiv g d) (evalInt A' u v) (evalInt B' u v) (evalInt C' u v) = 0 := by
    rw [← evalInt_pullback3, hpoly']; simp [evalInt]
  exact evalInt_g_of_evalInt3_homogBiv_eq_zero hd hev hC0 hdivA hdivB

/-! ### 5. Surjectivity-Preserving Step 4 → Step 5 Canonicalization -/

private lemma canonicalParam_of_quadForm_ABC {g A B C : IntBivPoly} {e : ℕ}
    (he : 1 ≤ e)
    (hA : A.IsHomogeneous (2 * e)) (hB : B.IsHomogeneous (2 * e)) (hC : C.IsHomogeneous (2 * e))
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β γ : ℤ} (hc₀ : c₀ ≠ 0) (hα : α ≠ 0)
    (hnonsq : ¬ IsSquare (β ^ 2 - 4 * α * γ))
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ e)
    (hnoBase :
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0))
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2 ≠ 0 ∧
      α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2 ≠ 0 ∧
      (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e ∨
       evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e)) :
    let p := canonicalParam_of_quadForm he hA hB hC hon hc₀ hα hnonsq hC_eq hnoBase hnonconst
    p.A = linSubst 1 (-β) 0 (2 * α) A ∧
    p.B = linSubst 1 (-β) 0 (2 * α) B ∧
    p.C = linSubst 1 (-β) 0 (2 * α) C := by
  dsimp only [canonicalParam_of_quadForm]
  by_cases hD : β ^ 2 - 4 * α * γ < 0
  · simp only [hD, ↓reduceDIte, and_self]
  · simp only [hD, ↓reduceDIte, and_self]

/-- **Surjectivity-Preserving Unified Step 4 → Step 5 (`CanonicalParam g`) Theorem**:
Upgrades `canonicalParam_of_step4_placesAtInf_le_two` so that the constructed `CanonicalParam g`
not only satisfies the explicit polynomial bit-size bound, but also preserves **every** integer
point attained by `(A, B, C)` via a **coprime** integer pair `(u', v')`. -/
theorem canonicalParam_of_step4_placesAtInf_le_two_surj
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
      let x : QbarFun := toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)
      let y : QbarFun := toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)
      { v : CurvePlace QbarFun | 1 < v.1 x ∨ 1 < v.1 y }.encard ≤ 2) :
    ∃ p : CanonicalParam g,
      p.bitSize ≤ 4 * H.size + H.size +
        (13 * m + 4) * (denomFactorHeightBound m H).size + 88 * m + 34 ∧
      (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt p.C u' v' ≠ 0 ∧
          evalInt p.C u' v' ∣ evalInt p.A u' v' ∧
          evalInt p.C u' v' ∣ evalInt p.B u' v' ∧
          evalInt p.A u' v' / evalInt p.C u' v' = evalInt A u v / evalInt C u v ∧
          evalInt p.B u' v' / evalInt p.C u' v' = evalInt B u v / evalInt C u v) := by
  have h2m : 1 ≤ 2 * m := by omega
  have hproj_le : (projRoots C).encard ≤ 2 :=
    le_trans (projRoots_encard_le_placesAtInf hA hB hC hC0 hcop) hpoles
  obtain ⟨pt₁, pt₂, hsub⟩ := exists_subset_pair_of_encard_le_two hproj_le
  have hfac := denom_factor_of_projRoots_subset_pair hm hC hC0 hCH hsub
  have eval_lin_ne : ∀ (P : IntBivPoly), P.IsHomogeneous (2 * m) →
      ∀ (α β : ℤ), (α ≠ 0 ∨ β ≠ 0) →
      (if α = 0 then (none : Option Qbar) else some (-(β : Qbar) / (α : Qbar))) ∉ projRoots P →
      evalInt P β (-α) ≠ 0 := by
    intro P hP α β hαβ hnot h0
    apply hnot
    by_cases hα : α = 0
    · subst hα
      rw [ite_eq_left rfl]
      change evalQbar P 1 0 = 0
      have hβ : β ≠ 0 := hαβ.resolve_left (fun h => h rfl)
      have h1 : evalQbar P (β : Qbar) 0 = 0 := by
        simp only [neg_zero] at h0
        rw [show (0 : Qbar) = ((0 : ℤ) : Qbar) from Int.cast_zero.symm, evalQbar_int_eq, h0, Int.cast_zero]
      have h2 := evalQbar_smul_of_isHomogeneous hP (β : Qbar) 1 0
      simp only [mul_one, mul_zero] at h2
      rw [h1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero (2 * m) (Int.cast_ne_zero.mpr hβ))
    · rw [ite_eq_right hα]
      change evalQbar P (-(β : Qbar) / (α : Qbar)) 1 = 0
      have h1 : evalQbar P (β : Qbar) (-(α : Qbar)) = 0 := by
        rw [show -(α : Qbar) = ((-α : ℤ) : Qbar) from (Int.cast_neg α).symm, evalQbar_int_eq, h0, Int.cast_zero]
      have h2 := evalQbar_smul_of_isHomogeneous hP (-(α : Qbar)) (-(β : Qbar) / (α : Qbar)) 1
      have hαQ : (α : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα
      have hsimp : (-(α : Qbar)) * (-(β : Qbar) / (α : Qbar)) = (β : Qbar) := by field_simp [hαQ]
      rw [hsimp, mul_one, h1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero (2 * m) (neg_ne_zero.mpr hαQ))
  have eval_lin_neg_ne : ∀ (P : IntBivPoly), P.IsHomogeneous (2 * m) →
      ∀ (α β : ℤ), (α ≠ 0 ∨ β ≠ 0) →
      (if α = 0 then (none : Option Qbar) else some (-(β : Qbar) / (α : Qbar))) ∉ projRoots P →
      evalInt P (-β) α ≠ 0 := by
    intro P hP α β hαβ hnot h0
    apply eval_lin_ne P hP α β hαβ hnot
    apply Int.cast_injective (α := Qbar)
    rw [← evalQbar_int_eq, show (β : Qbar) = (-1 : Qbar) * (-(β : Qbar)) by ring,
      show ((-α : ℤ) : Qbar) = (-1 : Qbar) * (α : Qbar) by push_cast; ring,
      evalQbar_smul_of_isHomogeneous hP (-1) (-(β : Qbar)) (α : Qbar)]
    have h2 : evalQbar P (-(β : Qbar)) (α : Qbar) = 0 := by
      rw [show -(β : Qbar) = ((-β : ℤ) : Qbar) from (Int.cast_neg β).symm, evalQbar_int_eq, h0, Int.cast_zero]
    rw [h2, mul_zero, Int.cast_zero]
  rcases hfac with
    ⟨c₀, α, β, hc₀, hc₀_le, hα_le, hβ_le, hαβ, hC_eval⟩ |
    ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, hC_eval⟩ |
    ⟨c₀, α, β, γ, hc₀, hc₀_le, hα_ne, hα_le, hβ_le, hγ_le, hnot_sq, hC_eval⟩
  · -- Branch 1: `linSubst β α (-α) β`, `det = β² + α² ≠ 0`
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
      · exact Or.inl (eval_lin_ne A hA α β hαβ hA_not)
      · exact Or.inr (eval_lin_ne B hB α β hαβ hB_not)
    have hnonconst' : ∃ u₁ v₁ u₂ v₂ : ℤ, α * u₁ + β * v₁ ≠ 0 ∧ α * u₂ + β * v₂ ≠ 0 ∧
        (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
           evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m) ∨
         evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
           evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m)) := by
      rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
      rw [hC_eval u₁ v₁] at hC1 hneq
      rw [hC_eval u₂ v₂] at hC2 hneq
      refine ⟨u₁, v₁, u₂, v₂,
        fun h0 => hC1 (by rw [h0, zero_pow (by omega), mul_zero]),
        fun h0 => hC2 (by rw [h0, zero_pow (by omega), mul_zero]), ?_⟩
      rcases hneq with h1 | h2
      · left; intro heq; apply h1; linear_combination c₀ * heq
      · right; intro heq; apply h2; linear_combination c₀ * heq
    refine ⟨canonicalParam_of_singleLinearForm h2m hA hB hC hon hc₀ hαβ hC_eval hAB_ne hnonconst', ?_, ?_⟩
    · have hbit := bitSize_canonicalParam_of_singleLinearForm h2m hA hB hC hAH hBH hon
        hc₀ hc₀_le hα_le hβ_le hαβ hC_eval hAB_ne hnonconst'
      have hml : 5 * (2 * m) * (denomFactorHeightBound m H).size ≤
          (13 * m + 4) * (denomFactorHeightBound m H).size := by nlinarith
      omega
    · intro u v hCuv hdivA hdivB
      have hdet1 : β * β - α * -α ≠ 0 := by
        intro h0
        rcases hαβ with hα | hβ
        · have : 0 < α * α := mul_self_pos.mpr hα
          nlinarith [mul_self_nonneg β]
        · have : 0 < β * β := mul_self_pos.mpr hβ
          nlinarith [mul_self_nonneg α]
      exact coprime_preimage_of_linSubst h2m hA hB hC hdet1 hCuv hdivA hdivB
  · -- Branch 2: `linSubst β₂ (-β₁) (-α₂) α₁`, `det = α₁ * β₂ - α₂ * β₁ ≠ 0`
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
      · exact Or.inl (eval_lin_neg_ne A hA α₁ β₁ hαβ₁ hA_not)
      · exact Or.inr (eval_lin_neg_ne B hB α₁ β₁ hαβ₁ hB_not)
    have hAB₂ : evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0 := by
      rcases hcop pt₂' hpt₂_in with hA_not | hB_not
      · exact Or.inl (eval_lin_ne A hA α₂ β₂ hαβ₂ hA_not)
      · exact Or.inr (eval_lin_ne B hB α₂ β₂ hαβ₂ hB_not)
    refine ⟨canonicalParam_of_splitLinearForm h2m ha hb hab hA hB hC hon hc₀ hdet hC_eval hAB₁ hAB₂, ?_, ?_⟩
    · have hbit := bitSize_canonicalParam_of_splitLinearForm h2m ha hb hab hA hB hC hAH hBH hon
        hc₀ hc₀_le hα₁_le hβ₁_le hα₂_le hβ₂_le hdet hC_eval hAB₁ hAB₂
      have hml : 6 * (2 * m) * (denomFactorHeightBound m H).size ≤
          (13 * m + 4) * (denomFactorHeightBound m H).size := by nlinarith
      omega
    · intro u v hCuv hdivA hdivB
      have hdet2 : β₂ * α₁ - (-β₁) * (-α₂) ≠ 0 := by
        intro h0; apply hdet; linarith
      exact coprime_preimage_of_linSubst h2m hA hB hC hdet2 hCuv hdivA hdivB
  · -- Branch 3: `linSubst 1 (-β) 0 (2 * α)`, `det = 2 * α ≠ 0`
    let qQbar : Polynomial Qbar :=
      Polynomial.C (α : Qbar) * X ^ 2 + Polynomial.C (β : Qbar) * X + Polynomial.C (γ : Qbar)
    have hq_deg : qQbar.degree ≠ 0 := by
      have hdeg2 : qQbar.natDegree = 2 := by
        have hαQ : (α : Qbar) ≠ 0 := Int.cast_ne_zero.mpr hα_ne
        dsimp only [qQbar]; compute_degree!
      have hq_ne : qQbar ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg2; omega
      rw [Polynomial.degree_eq_natDegree hq_ne, hdeg2]; decide
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root qQbar hq_deg
    have ht_root : (α : Qbar) * t ^ 2 + (β : Qbar) * t + (γ : Qbar) = 0 := by
      simpa [qQbar, Polynomial.IsRoot] using ht
    have hpt_in : some t ∈ projRoots C := by
      change evalQbar C t 1 = 0
      have hdehom : (dehomog C).map (Int.castRingHom Qbar) =
          Polynomial.C (c₀ : Qbar) * qQbar ^ m := by
        have hfun : ∀ u : ℤ, ((dehomog C).map (Int.castRingHom Qbar)).eval (u : Qbar) =
            (Polynomial.C (c₀ : Qbar) * qQbar ^ m).eval (u : Qbar) := by
          intro u
          have h1 : evalQbar C (u : Qbar) 1 = ((evalInt C u 1 : ℤ) : Qbar) := evalQbar_int_eq C u 1
          rw [evalQbar_t_one_eq_aeval_dehomog] at h1
          have h2 : Polynomial.aeval (u : Qbar) ((dehomog C).map (Int.castRingHom Qbar)) =
              ((dehomog C).map (Int.castRingHom Qbar)).eval (u : Qbar) := by simp [Polynomial.aeval_def]
          rw [h2, hC_eval u 1] at h1
          rw [h1]; simp [qQbar]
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
            Polynomial.C (c₀ : Qbar) * qQbar ^ m).natDegree + 1 := by simp [S]
        omega
      rw [evalQbar_t_one_eq_aeval_dehomog, hdehom, map_mul, map_pow]
      have hqt : Polynomial.aeval t qQbar = 0 := by rw [Polynomial.aeval_def]; exact ht
      rw [hqt, zero_pow (by omega : m ≠ 0), mul_zero]
    have hquad_ne :
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0) := by
      have helper : ∀ (P : IntBivPoly), P.IsHomogeneous (2 * m) → evalQbar P t 1 ≠ 0 →
          quadEvenSum (linSubst 1 (-β) 0 (2 * α) P) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
          quadOddSum (linSubst 1 (-β) 0 (2 * α) P) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 := by
        intro P hP hPt
        let Q := linSubst 1 (-β) 0 (2 * α) P
        let δ : Qbar := (2 * (α : Qbar)) * t + (β : Qbar)
        have hδ_sq : δ ^ 2 = ((β ^ 2 - 4 * α * γ : ℤ) : Qbar) := by
          push_cast; dsimp only [δ]; linear_combination 4 * (α : Qbar) * ht_root
        have hQ_hom : Q.IsHomogeneous (2 * m) := isHomogeneous_linSubst hP 1 (-β) 0 (2 * α)
        have hev1 : evalQbar Q δ 1 =
            ((quadEvenSum Q (2 * m) (β ^ 2 - 4 * α * γ) : ℤ) : Qbar) +
            ((quadOddSum Q (2 * m) (β ^ 2 - 4 * α * γ) : ℤ) : Qbar) * δ := by
          have hsum_eq : Q = ∑ i ∈ Finset.range (2 * m + 1),
              MvPolynomial.monomial (monomialExp i (2 * m - i)) (coeffIJ Q i (2 * m - i)) := by
            conv_lhs => rw [← homogUniv_dehomog hQ_hom]
            unfold homogUniv
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [coeff_dehomog_of_isHomogeneous hQ_hom i,
              ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
          unfold evalQbar toAlgClosure quadEvenSum quadOddSum
          conv_lhs => rw [hsum_eq]
          rw [map_sum, map_sum]
          push_cast
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          have h0 : monomialExp i (2 * m - i) 0 = i := by simp [monomialExp]
          have h1 : monomialExp i (2 * m - i) 1 = 2 * m - i := by simp [monomialExp]
          rw [h0, h1]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply, eq_intCast]
          by_cases heven : i % 2 = 0
          · have hodd_false : ¬ (i % 2 = 1) := by omega
            have hpow : δ ^ i = ((β ^ 2 - 4 * α * γ : ℤ) : Qbar) ^ (i / 2) := by
              conv_lhs => rw [show i = 2 * (i / 2) by omega]
              rw [pow_mul, hδ_sq]
            rw [ite_eq_left heven, ite_eq_right hodd_false, hpow]
            push_cast; ring
          · have hodd : i % 2 = 1 := by omega
            have hpow : δ ^ i = ((β ^ 2 - 4 * α * γ : ℤ) : Qbar) ^ (i / 2) * δ := by
              conv_lhs => rw [show i = 2 * (i / 2) + 1 by omega]
              rw [pow_succ, pow_mul, hδ_sq]
            rw [ite_eq_right heven, ite_eq_left hodd, hpow]
            push_cast; ring
        have hev2 : evalQbar Q δ 1 = (2 * (α : Qbar)) ^ (2 * m) * evalQbar P t 1 := by
          have hlin_eval : evalQbar Q δ 1 =
              evalQbar P (((1 : ℤ) : Qbar) * δ + ((-β : ℤ) : Qbar) * 1)
                (((0 : ℤ) : Qbar) * δ + ((2 * α : ℤ) : Qbar) * 1) := by
            unfold evalQbar toAlgClosure Q linSubst
            have hhom :
                (MvPolynomial.aeval ![δ, (1 : Qbar)]).toRingHom.comp
                  ((MvPolynomial.map (Int.castRingHom Qbar)).comp
                    (MvPolynomial.aeval
                      ![MvPolynomial.C (1 : ℤ) * varX + MvPolynomial.C (-β) * varY,
                        MvPolynomial.C (0 : ℤ) * varX + MvPolynomial.C (2 * α) * varY]).toRingHom) =
                (MvPolynomial.aeval
                  ![((1 : ℤ) : Qbar) * δ + ((-β : ℤ) : Qbar) * 1,
                    ((0 : ℤ) : Qbar) * δ + ((2 * α : ℤ) : Qbar) * 1]).toRingHom.comp
                  (MvPolynomial.map (Int.castRingHom Qbar)) := by
              apply MvPolynomial.ringHom_ext
              · intro c; simp
              · intro i; fin_cases i <;> simp [varX, varY]
            exact RingHom.congr_fun hhom P
          rw [hlin_eval]
          have hx : ((1 : ℤ) : Qbar) * δ + ((-β : ℤ) : Qbar) * 1 = (2 * (α : Qbar)) * t := by
            push_cast; dsimp only [δ]; ring
          have hy : ((0 : ℤ) : Qbar) * δ + ((2 * α : ℤ) : Qbar) * 1 = (2 * (α : Qbar)) * 1 := by
            push_cast; ring
          rw [hx, hy]
          exact evalQbar_smul_of_isHomogeneous hP (2 * (α : Qbar)) t 1
        have hne : evalQbar Q δ 1 ≠ 0 := by
          rw [hev2]
          exact mul_ne_zero (pow_ne_zero (2 * m) (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hα_ne))) hPt
        by_contra hboth
        push Not at hboth
        change quadEvenSum Q (2 * m) (β ^ 2 - 4 * α * γ) = 0 ∧
          quadOddSum Q (2 * m) (β ^ 2 - 4 * α * γ) = 0 at hboth
        rw [hboth.1, hboth.2] at hev1
        simp at hev1
        exact hne hev1
      rcases hcop (some t) hpt_in with hA_not | hB_not
      · exact Or.inl (helper A hA hA_not)
      · exact Or.inr (helper B hB hB_not)
    have hnonconst' : ∃ u₁ v₁ u₂ v₂ : ℤ,
        (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ≠ 0 ∧
        (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ≠ 0 ∧
        (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
           evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m ∨
         evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
           evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m) := by
      rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
      rw [hC_eval u₁ v₁] at hC1 hneq
      rw [hC_eval u₂ v₂] at hC2 hneq
      refine ⟨u₁, v₁, u₂, v₂,
        fun h0 => hC1 (by rw [h0, zero_pow (by omega), mul_zero]),
        fun h0 => hC2 (by rw [h0, zero_pow (by omega), mul_zero]), ?_⟩
      rcases hneq with h1 | h2
      · left; intro heq; apply h1; linear_combination c₀ * heq
      · right; intro heq; apply h2; linear_combination c₀ * heq
    refine ⟨canonicalParam_of_quadForm hm hA hB hC hon hc₀ hα_ne hnot_sq hC_eval hquad_ne hnonconst', ?_, ?_⟩
    · have hbit := bitSize_canonicalParam_of_quadForm hm hA hB hC hAH hBH hon
        hc₀ hα_ne hc₀_le hα_le hβ_le hγ_le hnot_sq hC_eval hquad_ne hnonconst'
      omega
    · intro u v hCuv hdivA hdivB
      have hdet3 : (1 : ℤ) * (2 * α) - (-β) * 0 ≠ 0 := by omega
      obtain ⟨hA_cp, hB_cp, hC_cp⟩ :=
        canonicalParam_of_quadForm_ABC hm hA hB hC hon hc₀ hα_ne hnot_sq hC_eval hquad_ne hnonconst'
      rw [hA_cp, hB_cp, hC_cp]
      exact coprime_preimage_of_linSubst h2m hA hB hC hdet3 hCuv hdivA hdivB

end Smale5
