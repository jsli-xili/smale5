/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ShearBound
import Smale5.Geometry.SingularChartHeight
import Smale5.Geometry.SmoothSectionAndConductor
import Smale5.DenseEncoding
import Smale5.Machine.PointAffineVerifier
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Making the degree in Y equal the total degree

Choose an integral shear for which the coefficient of the highest power of Y is a
nonzero constant.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open Polynomial MvPolynomial
open scoped Classical

private abbrev QbarS := AlgebraicNumbers

/-! ### 1. Curve Type and Nonhyperbolicity Invariance under `shearPoly` -/

theorem hasCurveType_shearPoly (k : ℤ) {g : IntBivPoly} {γ r : ℕ}
    (h : HasCurveType g γ r) :
    HasCurveType (shearPoly k g) γ r := by
  rcases h with ⟨hirr, Ω, hF, hAlg, x, y, htr, hadj, hon, hgen, hinf⟩
  refine ⟨(isAbsIrreducible_shearPoly_iff k g).mpr hirr, Ω, hF, hAlg,
    ((k + 1 : ℤ) : Ω) * x - (k : Ω) * y, y - x, ?_, ?_, ?_, hgen, ?_⟩
  · -- Transcendence: if both `x'` and `y'` were algebraic, so would `x` and `y`.
    set x' : Ω := ((k + 1 : ℤ) : Ω) * x - (k : Ω) * y
    set y' : Ω := y - x
    have hx_eq : x = x' + (k : Ω) * y' := by dsimp only [x', y']; push_cast; ring
    have hy_eq : y = x' + ((k + 1 : ℤ) : Ω) * y' := by dsimp only [x', y']; push_cast; ring
    by_contra hnot
    push Not at hnot
    have hx'_alg : IsAlgebraic QbarS x' := by simpa [Transcendental] using hnot.1
    have hy'_alg : IsAlgebraic QbarS y' := by simpa [Transcendental] using hnot.2
    have hk_alg : IsAlgebraic QbarS (k : Ω) := by
      have : (k : Ω) = algebraMap QbarS Ω (k : QbarS) := by simp
      rw [this]; exact isAlgebraic_algebraMap _
    have hk1_alg : IsAlgebraic QbarS ((k + 1 : ℤ) : Ω) := by
      have : ((k + 1 : ℤ) : Ω) = algebraMap QbarS Ω ((k + 1 : ℤ) : QbarS) := by simp
      rw [this]; exact isAlgebraic_algebraMap _
    rcases htr with htx | hty
    · exact htx (by rw [hx_eq]; exact hx'_alg.add (hk_alg.mul hy'_alg))
    · exact hty (by rw [hy_eq]; exact hx'_alg.add (hk1_alg.mul hy'_alg))
  · -- Field generation: `ℚ̄(x', y') = ℚ̄(x, y) = ⊤`.
    set x' : Ω := ((k + 1 : ℤ) : Ω) * x - (k : Ω) * y
    set y' : Ω := y - x
    have hx_eq : x = x' + (k : Ω) * y' := by dsimp only [x', y']; push_cast; ring
    have hy_eq : y = x' + ((k + 1 : ℤ) : Ω) * y' := by dsimp only [x', y']; push_cast; ring
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    intro z hz
    have hx'_mem : x' ∈ IntermediateField.adjoin QbarS ({x', y'} : Set Ω) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hy'_mem : y' ∈ IntermediateField.adjoin QbarS ({x', y'} : Set Ω) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hk_mem : (k : Ω) ∈ IntermediateField.adjoin QbarS ({x', y'} : Set Ω) := by
      have : (k : Ω) = algebraMap QbarS Ω (k : QbarS) := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    have hk1_mem : ((k + 1 : ℤ) : Ω) ∈ IntermediateField.adjoin QbarS ({x', y'} : Set Ω) := by
      have : ((k + 1 : ℤ) : Ω) = algebraMap QbarS Ω ((k + 1 : ℤ) : QbarS) := by simp
      rw [this]; exact IntermediateField.algebraMap_mem _ _
    rcases hz with rfl | rfl
    · rw [hx_eq]; exact add_mem hx'_mem (mul_mem hk_mem hy'_mem)
    · rw [hy_eq]; exact add_mem hx'_mem (mul_mem hk1_mem hy'_mem)
  · -- Curve equation: `toAlgClosure (shearPoly k g)` vanishes at `(x', y')`.
    set x' : Ω := ((k + 1 : ℤ) : Ω) * x - (k : Ω) * y
    set y' : Ω := y - x
    have hx_eq : x' + (k : Ω) * y' = x := by dsimp only [x', y']; push_cast; ring
    have hy_eq : x' + ((k + 1 : ℤ) : Ω) * y' = y := by dsimp only [x', y']; push_cast; ring
    have hcomp :
        ((MvPolynomial.aeval ![x', y']).toRingHom.comp (MvPolynomial.map (Int.castRingHom QbarS))).comp
            (MvPolynomial.aeval ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY]).toRingHom =
          (MvPolynomial.aeval ![x, y]).toRingHom.comp (MvPolynomial.map (Int.castRingHom QbarS)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        fin_cases i
        · simp [varX, varY, hx_eq]
        · simp [varX, varY, ← hy_eq]
    exact (RingHom.congr_fun hcomp g).trans hon
  · -- Places at infinity are identical for `(x', y')` and `(x, y)`.
    set x' : Ω := ((k + 1 : ℤ) : Ω) * x - (k : Ω) * y
    set y' : Ω := y - x
    have hset :
        { v : CurvePlace Ω | 1 < v.1 x' ∨ 1 < v.1 y' } =
          { v : CurvePlace Ω | 1 < v.1 x ∨ 1 < v.1 y } := by
      ext v
      simp only [Set.mem_ofPred_eq]
      have hconst : ∀ m : ℤ, v.1 (m : Ω) ≤ 1 := fun m => by
        have hm : (m : Ω) = algebraMap QbarS Ω (m : QbarS) := by simp
        rw [hm]
        by_cases h0 : (m : QbarS) = 0
        · rw [h0, map_zero, map_zero]; exact zero_le_one' _
        · rw [v.2.2 _ h0]
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        rcases hle with ⟨hx1, hy1⟩
        have hx'1 : v.1 x' ≤ 1 := by
          dsimp only [x']
          refine le_trans (v.1.map_sub _ _) (max_le ?_ ?_)
          · rw [map_mul]; exact mul_le_one' (hconst (k + 1)) hx1
          · rw [map_mul]; exact mul_le_one' (hconst k) hy1
        have hy'1 : v.1 y' ≤ 1 := by
          dsimp only [y']
          exact le_trans (v.1.map_sub _ _) (max_le hy1 hx1)
        rcases hlt with h1 | h1
        · exact not_lt_of_ge hx'1 h1
        · exact not_lt_of_ge hy'1 h1
      · intro hlt
        by_contra hle
        push Not at hle
        rcases hle with ⟨hx'1, hy'1⟩
        have hx_eq : x = x' + (k : Ω) * y' := by dsimp only [x', y']; push_cast; ring
        have hy_eq : y = x' + ((k + 1 : ℤ) : Ω) * y' := by dsimp only [x', y']; push_cast; ring
        have hx1 : v.1 x ≤ 1 := by
          rw [hx_eq]
          refine le_trans (v.1.map_add _ _) (max_le hx'1 ?_)
          rw [map_mul]; exact mul_le_one' (hconst k) hy'1
        have hy1 : v.1 y ≤ 1 := by
          rw [hy_eq]
          refine le_trans (v.1.map_add _ _) (max_le hx'1 ?_)
          rw [map_mul]; exact mul_le_one' (hconst (k + 1)) hy'1
        rcases hlt with h1 | h1
        · exact not_lt_of_ge hx1 h1
        · exact not_lt_of_ge hy1 h1
    rw [hset]
    exact hinf

theorem isNonhyperbolic_shearPoly (k : ℤ) {g : IntBivPoly} (h : IsNonhyperbolic g) :
    IsNonhyperbolic (shearPoly k g) := by
  rcases h with ⟨γ, r, hct, hle⟩
  exact ⟨γ, r, hasCurveType_shearPoly k hct, hle⟩

/-! ### 2. Small Shear with Nonzero `Y^d` Coefficient -/

private noncomputable def topShearPoly (g : IntBivPoly) : ℤ[X] :=
  ∑ e ∈ g.support.filter (fun e => e 0 + e 1 = g.totalDegree),
    Polynomial.C (g.coeff e) * Polynomial.X ^ (e 0) * (Polynomial.X + 1) ^ (e 1)

private lemma natDegree_topShearPoly_le (g : IntBivPoly) :
    (topShearPoly g).natDegree ≤ g.totalDegree := by
  unfold topShearPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
  have hsum : e 0 + e 1 = g.totalDegree := (Finset.mem_filter.mp he).2
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le Polynomial.natDegree_pow_le) ?_
  have hX1 : (Polynomial.X + 1 : ℤ[X]).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp
  have hX0 : (Polynomial.X ^ e 0 : ℤ[X]).natDegree ≤ e 0 := by simp
  have hC : (Polynomial.C (g.coeff e) : ℤ[X]).natDegree = 0 := Polynomial.natDegree_C _
  have : e 1 * (Polynomial.X + 1 : ℤ[X]).natDegree ≤ e 1 := by
    have := Nat.mul_le_mul_left (e 1) hX1; omega
  omega

private lemma topShearPoly_ne_zero {g : IntBivPoly} (hg : g ≠ 0) :
    topShearPoly g ≠ 0 := by
  set S : Finset (Fin 2 →₀ ℕ) := g.support.filter (fun e => e 0 + e 1 = g.totalDegree)
  have hS_ne : S.Nonempty := by
    have hsup : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
    obtain ⟨e, he_mem, he_max⟩ := Finset.exists_mem_eq_sup g.support hsup (fun s => s.sum fun _ n => n)
    refine ⟨e, Finset.mem_filter.mpr ⟨he_mem, ?_⟩⟩
    have htd : g.totalDegree = e.sum fun _ n => n := by
      rw [MvPolynomial.totalDegree, ← he_max]
    rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  -- Pick `e* ∈ S` minimizing `e 0`.
  obtain ⟨e₀, he₀_mem, he₀_min⟩ := Finset.exists_min_image S (fun e => e 0) hS_ne
  intro hzero
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (e₀ 0)) hzero
  rw [Polynomial.coeff_zero] at hcoeff
  unfold topShearPoly at hcoeff
  rw [Polynomial.finsetSum_coeff] at hcoeff
  have hsingle :
      (∑ e ∈ S, (Polynomial.C (g.coeff e) * Polynomial.X ^ (e 0) * (Polynomial.X + 1) ^ (e 1)).coeff (e₀ 0)) =
        g.coeff e₀ := by
    rw [Finset.sum_eq_single e₀]
    · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
      simp
    · intro e he hne
      have hle : e₀ 0 ≤ e 0 := he₀_min e he
      have hne0 : e 0 ≠ e₀ 0 := by
        intro heq
        apply hne
        have h1 : e 0 + e 1 = g.totalDegree := (Finset.mem_filter.mp he).2
        have h2 : e₀ 0 + e₀ 1 = g.totalDegree := (Finset.mem_filter.mp he₀_mem).2
        ext i
        fin_cases i
        · exact heq
        · change e 1 = e₀ 1; omega
      have hlt : e₀ 0 < e 0 := lt_of_le_of_ne hle (Ne.symm hne0)
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right (not_le.mpr hlt), mul_zero]
    · intro habs; exact absurd he₀_mem habs
  rw [hsingle] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp he₀_mem).1) hcoeff

private lemma coeff_Y_pow_shearPoly_eq_eval_topShearPoly (k : ℤ) (g : IntBivPoly) :
    (shearPoly k g).coeff (Finsupp.single 1 g.totalDegree) = (topShearPoly g).eval k := by
  -- Evaluate `X ↦ 0, Y ↦ T` in `ℤ[T]` on `shearPoly k g`.
  let evY : IntBivPoly →+* ℤ[X] :=
    MvPolynomial.eval₂Hom Polynomial.C ![(0 : ℤ[X]), Polynomial.X]
  have hev_lhs : (evY (shearPoly k g)).coeff g.totalDegree =
      (shearPoly k g).coeff (Finsupp.single 1 g.totalDegree) := by
    have hmon : ∀ (e : Fin 2 →₀ ℕ) (c : ℤ),
        (evY (MvPolynomial.monomial e c)).coeff g.totalDegree =
          if e = Finsupp.single 1 g.totalDegree then c else 0 := by
      intro e c
      simp only [evY, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h0 : e 0 = 0
      · rw [h0, pow_zero, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h1 : e 1 = g.totalDegree
        · have heq : e = Finsupp.single 1 g.totalDegree := by
            ext i; fin_cases i <;> simp [h0, h1]
          simp [heq]
        · have hne : e ≠ Finsupp.single 1 g.totalDegree := by
            intro heq; apply h1; rw [heq]; simp
          simp [hne, Ne.symm h1]
      · rw [zero_pow h0, zero_mul, mul_zero, Polynomial.coeff_zero]
        have hne : e ≠ Finsupp.single 1 g.totalDegree := by
          intro heq; apply h0; rw [heq]; simp
        simp [hne]
    conv_lhs => rw [MvPolynomial.as_sum (p := shearPoly k g)]
    rw [map_sum, Polynomial.finsetSum_coeff]
    simp_rw [hmon]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp h).symm
  have hev_comp : evY (shearPoly k g) =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C k * Polynomial.X, Polynomial.C (k + 1) * Polynomial.X] g := by
    have hhom : evY.comp
        (MvPolynomial.aeval ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY]).toRingHom =
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C k * Polynomial.X, Polynomial.C (k + 1) * Polynomial.X] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evY]
      · intro i
        fin_cases i
        · simp [evY, varX, varY]
          exact MvPolynomial.eval₂_C Polynomial.C ![0, Polynomial.X] k
        · simp [evY, varX, varY]
          exact MvPolynomial.eval₂_C Polynomial.C ![0, Polynomial.X] k
    exact RingHom.congr_fun hhom g
  rw [← hev_lhs, hev_comp]
  conv_lhs => rw [MvPolynomial.as_sum (p := g)]
  rw [map_sum, Polynomial.finsetSum_coeff]
  unfold topShearPoly
  rw [Polynomial.eval_finsetSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmul : Polynomial.C (g.coeff e) * ((Polynomial.C k * Polynomial.X) ^ e 0 *
      (Polynomial.C (k + 1) * Polynomial.X) ^ e 1) =
      Polynomial.C (g.coeff e * k ^ e 0 * (k + 1) ^ e 1) * Polynomial.X ^ (e 0 + e 1) := by
    rw [mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, pow_add]
    simp only [map_mul]
    ring
  rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hsum : e 0 + e 1 = g.totalDegree
  · simp [hsum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X]
  · simp [hsum, Ne.symm hsum]

/-- For any nonzero `g : IntBivPoly` of total degree `d`, there exists `k : ℕ` with `k ≤ d`
such that `(shearPoly (k : ℤ) g).coeff (Finsupp.single 1 d) ≠ 0`. -/
theorem exists_shear_coeff_Y_pow_ne_zero {g : IntBivPoly} (hg : g ≠ 0) :
    ∃ k : ℕ, k ≤ g.totalDegree ∧
      (shearPoly (k : ℤ) g).coeff (Finsupp.single 1 g.totalDegree) ≠ 0 := by
  set d := g.totalDegree
  set P := topShearPoly g
  have hP_ne : P ≠ 0 := topShearPoly_ne_zero hg
  have hP_deg : P.natDegree ≤ d := natDegree_topShearPoly_le g
  set S : Finset ℕ := Finset.range (d + 1)
  set bad : Finset ℕ := S.filter (fun k => P.eval (k : ℤ) = 0)
  have hbad_card : bad.card ≤ d := by
    have hinj : Set.InjOn (fun k : ℕ => (k : ℤ)) (bad : Set ℕ) := fun a _ b _ h => Int.ofNat.inj h
    have hsub : bad.image (fun k : ℕ => (k : ℤ)) ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      have hev : P.eval (k : ℤ) = 0 := (Finset.mem_filter.mp hk).2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (Polynomial.IsRoot.def.mpr hev))
    calc bad.card
        = (bad.image (fun k : ℕ => (k : ℤ))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ d := hP_deg
  have hlt : bad.card < S.card := by
    rw [Finset.card_range]; omega
  obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  have hk_ne : P.eval (k : ℤ) ≠ 0 := fun h0 => hk_not (Finset.mem_filter.mpr ⟨hk_mem, h0⟩)
  refine ⟨k, hk_le, ?_⟩
  rw [coeff_Y_pow_shearPoly_eq_eval_topShearPoly]
  exact hk_ne

/-! ### 3. Constant Leading Coefficient in `Y` and Positive `X`-Degree -/

theorem bivToPolyYHom_leadingCoeff_eq_C_of_full_Y_deg {h : IntBivPoly} {d : ℕ}
    (htd : h.totalDegree = d)
    (hYd : h.coeff (Finsupp.single 1 d) ≠ 0) :
    h.degreeOf 1 = d ∧
    (bivToPolyYHom h).natDegree = d ∧
    (bivToPolyYHom h).leadingCoeff = Polynomial.C (h.coeff (Finsupp.single 1 d)) := by
  have hdegY_le : h.degreeOf 1 ≤ d := htd ▸ MvPolynomial.degreeOf_le_totalDegree h 1
  have hdegY_ge : d ≤ h.degreeOf 1 := by
    have hmem : Finsupp.single 1 d ∈ h.support := MvPolynomial.mem_support_iff.mpr hYd
    have hle := MvPolynomial.le_degreeOf_of_mem_support 1 hmem
    simpa using hle
  have hdegY : h.degreeOf 1 = d := le_antisymm hdegY_le hdegY_ge
  have hnat : (bivToPolyYHom h).natDegree = d := by
    rw [natDegree_bivToPolyYHom_eq_degreeOf_one, hdegY]
  refine ⟨hdegY, hnat, ?_⟩
  rw [Polynomial.leadingCoeff, hnat]
  ext a
  -- Compute `((bivToPolyYHom h).coeff d).coeff a` via `MvPolynomial.as_sum`.
  have hcoeff_biv : ∀ (e : Fin 2 →₀ ℕ) (c : ℤ),
      ((bivToPolyYHom (MvPolynomial.monomial e c)).coeff d).coeff a =
        if e 1 = d ∧ e 0 = a then c else 0 := by
    intro e c
    rw [bivToPolyYHom_monomial, Polynomial.coeff_monomial]
    by_cases h1 : e 1 = d
    · simp only [h1, ↓reduceIte, Polynomial.coeff_monomial]
      by_cases h0 : e 0 = a
      · simp [h0]
      · simp [h0]
    · simp [h1]
  conv_lhs => rw [MvPolynomial.as_sum (p := h)]
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [hcoeff_biv]
  by_cases ha : a = 0
  · subst ha
    rw [Polynomial.coeff_C_zero]
    have hsingle :
        (∑ e ∈ h.support, if e 1 = d ∧ e 0 = 0 then h.coeff e else 0) =
          h.coeff (Finsupp.single 1 d) := by
      rw [Finset.sum_eq_single (Finsupp.single 1 d)]
      · simp
      · intro e _ hne
        split_ifs with hc
        · exfalso; apply hne
          ext i; fin_cases i
          · simp [hc.2]
          · simp [hc.1]
        · rfl
      · intro hnot
        exact absurd (MvPolynomial.mem_support_iff.mpr hYd) hnot
    exact hsingle
  · rw [Polynomial.coeff_C_of_ne_zero ha]
    apply Finset.sum_eq_zero
    intro e he
    split_ifs with hc
    · exfalso
      have hle_td : e 0 + e 1 ≤ d := by
        have := MvPolynomial.le_totalDegree he
        rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        exact this
      omega
    · rfl

/-- Any absolutely irreducible bivariate polynomial of total degree `≥ 2` has positive degree
in both variables (otherwise it is univariate of degree `≥ 2` and splits over `ℚ̄`). -/
theorem degX_pos_of_isAbsIrreducible_of_deg_ge_two {h : IntBivPoly}
    (hirr : IsAbsIrreducible h) (hd : 2 ≤ h.totalDegree) :
    1 ≤ h.degreeOf 0 := by
  by_contra h0
  have hdeg0 : h.degreeOf 0 = 0 := by omega
  have hdeg1 : h.degreeOf 1 = h.totalDegree := by
    refine le_antisymm (MvPolynomial.degreeOf_le_totalDegree h 1) ?_
    have hne : h ≠ 0 := by
      intro hz; rw [hz, MvPolynomial.totalDegree_zero] at hd; omega
    obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup h.support (MvPolynomial.support_nonempty.mpr hne)
      (fun s => s.sum fun _ n => n)
    have htd : h.totalDegree = e 0 + e 1 := by
      rw [MvPolynomial.totalDegree, hmax, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have he0 : e 0 = 0 := by
      have := MvPolynomial.le_degreeOf_of_mem_support 0 he; omega
    have he1 : e 1 ≤ h.degreeOf 1 := MvPolynomial.le_degreeOf_of_mem_support 1 he
    omega
  -- Express `toAlgClosure h` as `p(Y)` for a univariate `p ∈ ℚ̄[Y]` of degree `≥ 2`.
  let p : Polynomial QbarS :=
    (MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial QbarS), Polynomial.X]) (toAlgClosure h)
  have hmap_eq : toAlgClosure h = Polynomial.aeval (MvPolynomial.X 1) p := by
    -- Every monomial in `h` has `e 0 = 0`.
    have hmon : ∀ (e : Fin 2 →₀ ℕ), e ∈ h.support → e 0 = 0 := fun e he => by
      have := MvPolynomial.le_degreeOf_of_mem_support 0 he; omega
    have hsum_h : toAlgClosure h =
        ∑ e ∈ h.support, MvPolynomial.monomial e ((h.coeff e : ℤ) : QbarS) := by
      conv_lhs => rw [MvPolynomial.as_sum (p := h)]
      rw [toAlgClosure, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [MvPolynomial.map_monomial, Int.coe_castRingHom]
    rw [hsum_h]
    dsimp only [p]
    rw [hsum_h, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e he
    have he0 := hmon e he
    simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he0, pow_zero, one_mul,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, he0, pow_zero, one_mul]
    simp [Algebra.smul_def]
  have hp_deg : p.natDegree = h.totalDegree := by
    have hcoeff : ∀ k : ℕ, p.coeff k = ((h.coeff (Finsupp.single 1 k) : ℤ) : QbarS) := by
      intro k
      dsimp only [p]
      conv_lhs => rw [MvPolynomial.as_sum (p := h)]
      rw [toAlgClosure, map_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ e ∈ h.support,
          ((MvPolynomial.eval₂Hom Polynomial.C ![(0 : Polynomial QbarS), Polynomial.X])
            ((MvPolynomial.map (Int.castRingHom QbarS)) (MvPolynomial.monomial e (h.coeff e)))).coeff k =
            if e = Finsupp.single 1 k then ((h.coeff e : ℤ) : QbarS) else 0 := by
        intro e he
        have he0 : e 0 = 0 := by have := MvPolynomial.le_degreeOf_of_mem_support 0 he; omega
        rw [MvPolynomial.map_monomial, Int.coe_castRingHom, MvPolynomial.eval₂Hom_monomial,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he0, pow_zero, one_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases h1 : e 1 = k
        · have heq : e = Finsupp.single 1 k := by ext i; fin_cases i <;> simp [he0, h1]
          simp [heq]
        · have hne : e ≠ Finsupp.single 1 k := by intro heq; apply h1; rw [heq]; simp
          simp [hne, Ne.symm h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · rw [MvPolynomial.notMem_support_iff.mp hm, Int.cast_zero]
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hcoeff k]
      have hnot : Finsupp.single 1 k ∉ h.support := fun hm => by
        have := MvPolynomial.le_degreeOf_of_mem_support 1 hm
        simp only [Finsupp.single_eq_same] at this
        omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, Int.cast_zero]
    · have hne_d : h.coeff (Finsupp.single 1 h.totalDegree) ≠ 0 := by
        have hne : h ≠ 0 := fun hz => by rw [hz, MvPolynomial.totalDegree_zero] at hd; omega
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup h.support (MvPolynomial.support_nonempty.mpr hne)
          (fun s => s.sum fun _ n => n)
        have htd : h.totalDegree = e 0 + e 1 := by
          rw [MvPolynomial.totalDegree, hmax, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have he0 : e 0 = 0 := by have := MvPolynomial.le_degreeOf_of_mem_support 0 he; omega
        have heq : e = Finsupp.single 1 h.totalDegree := by ext i; fin_cases i <;> (simp [he0]; try omega)
        rw [← heq]
        exact MvPolynomial.mem_support_iff.mp he
      exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact_mod_cast hne_d)
  -- Since `p ∈ ℚ̄[Y]` has degree `≥ 2`, it has a root `α` and splits as `(Y - α) * q` with `deg q ≥ 1`.
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hp_pos : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact_mod_cast (by omega : 0 < p.natDegree)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p (ne_of_gt hp_pos)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hα
  have hq_ne : q ≠ 0 := fun h0 => hp_ne (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = h.totalDegree - 1 := by
    have := congrArg Polynomial.natDegree hq
    rw [hp_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq_ne,
      Polynomial.natDegree_X_sub_C] at this
    omega
  have hfac : toAlgClosure h =
      (MvPolynomial.X 1 - MvPolynomial.C α) * Polynomial.aeval (MvPolynomial.X 1) q := by
    rw [hmap_eq, hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · have hzero1 : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C α : MvPolynomial (Fin 2) QbarS).coeff
        (Finsupp.single 1 1) = 0 :=
      isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp hu1).2 _ (Finsupp.single_ne_zero.mpr one_ne_zero))
    have hcoeff1 : (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C α : MvPolynomial (Fin 2) QbarS).coeff
        (Finsupp.single 1 1) = 1 := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
        ite_eq_left rfl, ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), sub_zero]
    exact one_ne_zero (hcoeff1.symm.trans hzero1)
  · have hne_deg : Finsupp.single (1 : Fin 2) q.natDegree ≠ 0 :=
      Finsupp.single_ne_zero.mpr (by omega)
    have hzero2 : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) QbarS) q).coeff
        (Finsupp.single 1 q.natDegree) = 0 :=
      isNilpotent_iff_eq_zero.mp ((MvPolynomial.isUnit_iff.mp hu2).2 _ hne_deg)
    have hq_lc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hcoeff2 : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) QbarS) q).coeff
        (Finsupp.single 1 q.natDegree) = q.coeff q.natDegree := by
      set dq := q.natDegree
      have hdq : q.natDegree < dq + 1 := Nat.lt_succ_self dq
      conv_lhs => rw [Polynomial.as_sum_range' q (dq + 1) hdq]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single dq]
      · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        simp
      · intro j _ hj
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (1 : Fin 2) j ≠ Finsupp.single 1 dq := by
          intro heq; apply hj
          have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simpa using this
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    exact hq_lc (hcoeff2.symm.trans hzero2)

/-! ### 4. Dense Bit-Size Bound for `shearPoly k g` (`k ≤ g.totalDegree`) -/

private lemma denseSize_le_deg_sq_mul_size (h : IntBivPoly) :
    denseSize h ≤ (h.totalDegree + 1) ^ 2 * (1 + (maxCoeff2 h).size) := by
  unfold denseSize
  calc ∑ k ∈ Finset.range (h.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ h i (k - i)).natAbs.size)
      ≤ ∑ k ∈ Finset.range (h.totalDegree + 1),
        ∑ _i ∈ Finset.range (k + 1), (1 + (maxCoeff2 h).size) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
        exact Nat.add_le_add_left (Nat.size_le_size (natAbs_coeff_le_maxCoeff2 h _)) 1
    _ ≤ ∑ _k ∈ Finset.range (h.totalDegree + 1),
        (h.totalDegree + 1) * (1 + (maxCoeff2 h).size) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk) |> Nat.succ_le_succ)
    _ = (h.totalDegree + 1) ^ 2 * (1 + (maxCoeff2 h).size) := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

theorem encodeDense_shearPoly_length_le {g : IntBivPoly} {k : ℕ} (hk : k ≤ g.totalDegree) :
    (encodeDense (shearPoly (k : ℤ) g)).length + 1 ≤
      80 * ((encodeDense g).length + 1) ^ 4 := by
  set L := (encodeDense g).length + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hd_le : g.totalDegree ≤ (encodeDense g).length :=
    Smale5.Machine.totalDegree_le_encodeDense_length g
  have hd1_le : g.totalDegree + 1 ≤ L := Nat.succ_le_succ hd_le
  have hmc_g_sz : (maxCoeff2 g).size ≤ (encodeDense g).length := by
    unfold maxCoeff2
    by_cases hsup : g.support.Nonempty
    · obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup g.support hsup (fun e => (g.coeff e).natAbs)
      rw [hmax]
      have hcij : g.coeff e = coeffIJ g (e 0) (e 1) := by
        unfold coeffIJ
        congr 1
        ext i; fin_cases i <;> simp [monomialExp]
      have htri : (e 0, e 1) ∈ triCoords g.totalDegree := by
        have hle_td : e 0 + e 1 ≤ g.totalDegree := by
          have := MvPolynomial.le_totalDegree he
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
          exact this
        unfold triCoords
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨e 0 + e 1, Nat.lt_succ_of_le hle_td, e 0, Nat.lt_succ_of_le (Nat.le_add_right _ _),
          by ext <;> simp⟩
      rw [hcij]
      exact Smale5.Machine.coeffIJ_size_le_encodeDense_length g (e 0, e 1) htri
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsup, Finset.sup_empty]
      simp
  have hmc_sh := maxCoeff2_shearPoly_le (k : ℤ) g
  have hmc_sh_sz : (maxCoeff2 (shearPoly (k : ℤ) g)).size ≤
      (g.totalDegree + 1) * (2 * L + 1) + 4 * L := by
    refine le_trans (Nat.size_le_size hmc_sh) ?_
    have h1 := nat_size_mul_le ((g.totalDegree + 1) ^ 2 * (2 * (k : ℤ).natAbs + 4) ^ g.totalDegree) (maxCoeff2 g)
    have h2 := nat_size_mul_le ((g.totalDegree + 1) ^ 2) ((2 * (k : ℤ).natAbs + 4) ^ g.totalDegree)
    have h3 := nat_size_pow_le (g.totalDegree + 1) 2
    have h4 := nat_size_pow_le (2 * (k : ℤ).natAbs + 4) g.totalDegree
    have hbase : 2 * (k : ℤ).natAbs + 4 ≤ 2 * L + 2 := by
      have hk_abs : (k : ℤ).natAbs = k := Int.natAbs_natCast k
      omega
    have hbase_sz : (2 * (k : ℤ).natAbs + 4).size ≤ 2 * L + 1 := by
      refine le_trans (Nat.size_le_size hbase) ?_
      have := nat_size_add_le (2 * L) 2
      have h2L := nat_size_mul_le 2 L
      have hL_sz : L.size ≤ L := nat_size_le_self L
      have h2s : (2 : ℕ).size = 2 := by decide
      by_cases hL3 : 3 ≤ L
      · omega
      · interval_cases L <;> decide
    have hdeg_sz : (g.totalDegree + 1).size ≤ L :=
      le_trans (Nat.size_le_size hd1_le) (nat_size_le_self L)
    have hmul_le : g.totalDegree * (2 * (k : ℤ).natAbs + 4).size ≤ g.totalDegree * (2 * L + 1) :=
      Nat.mul_le_mul_left _ hbase_sz
    have : g.totalDegree * (2 * L + 1) ≤ (g.totalDegree + 1) * (2 * L + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have hsz_poly : 1 + (maxCoeff2 (shearPoly (k : ℤ) g)).size ≤ 8 * L ^ 2 := by
    have h1 : (g.totalDegree + 1) * (2 * L + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul_right _ hd1_le
    have h2 : L * (2 * L + 1) = 2 * L ^ 2 + L := by ring
    have h3 : L ≤ L ^ 2 := by nlinarith
    nlinarith
  have hds : denseSize (shearPoly (k : ℤ) g) ≤ 8 * L ^ 4 := by
    have h1 := denseSize_le_deg_sq_mul_size (shearPoly (k : ℤ) g)
    rw [totalDegree_shearPoly_eq] at h1
    have hsq : (g.totalDegree + 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hd1_le 2
    calc denseSize (shearPoly (k : ℤ) g)
        ≤ (g.totalDegree + 1) ^ 2 * (1 + (maxCoeff2 (shearPoly (k : ℤ) g)).size) := h1
      _ ≤ L ^ 2 * (8 * L ^ 2) := Nat.mul_le_mul hsq hsz_poly
      _ = 8 * L ^ 4 := by ring
  have henc := encodeDense_length_le_denseSize (shearPoly (k : ℤ) g)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL_pos
  omega

/-! ### 5. Unimodular Shear to Full `Y`-Degree + `CanonicalParam` Pullback -/

/-- **Unimodular Shear Reduction to Constant Leading `Y`-Coefficient (`d ≥ 2`)**:
Given an absolutely irreducible nonhyperbolic `g ∈ ℤ[X, Y]` of total degree `d ≥ 2`, there exists
`k ≤ d` such that `g₀ = shearPoly (k : ℤ) g` is absolutely irreducible, nonhyperbolic, of the
same total degree `d`, has `1 ≤ g₀.degreeOf 0`, `g₀.degreeOf 1 = d`, constant nonzero leading
coefficient in `Y`, polynomial dense bit-size, and transfers any polynomial-bit-size
`CanonicalParam g₀` back to `CanonicalParam g` with full nonsingular integer-point surjectivity. -/
theorem exists_monicY_shear_reduction {g : IntBivPoly}
    (hg : IsAbsIrreducible g) (hd2 : 2 ≤ g.totalDegree) (hnh : IsNonhyperbolic g) :
    ∃ k : ℕ, k ≤ g.totalDegree ∧
      let g₀ := shearPoly (k : ℤ) g
      IsAbsIrreducible g₀ ∧
      g₀.totalDegree = g.totalDegree ∧
      1 ≤ g₀.degreeOf 0 ∧
      g₀.degreeOf 1 = g.totalDegree ∧
      (bivToPolyYHom g₀).natDegree = g.totalDegree ∧
      (bivToPolyYHom g₀).leadingCoeff =
        Polynomial.C (g₀.coeff (Finsupp.single 1 g.totalDegree)) ∧
      g₀.coeff (Finsupp.single 1 g.totalDegree) ≠ 0 ∧
      IsNonhyperbolic g₀ ∧
      (encodeDense g₀).length + 1 ≤ 80 * ((encodeDense g).length + 1) ^ 4 ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        IsNonsingularIntZero g₀ ((k + 1 : ℤ) * x - (k : ℤ) * y) (y - x)) ∧
      (∀ (C₀ e₀ : ℕ) (cp₀ : CanonicalParam g₀),
        cp₀.bitSize ≤ C₀ * ((encodeDense g₀).length + 1) ^ e₀ →
        (∀ u v : ℤ, IsNonsingularIntZero g₀ u v →
          ∃ s t : ℤ, IsCoprime s t ∧
            evalInt cp₀.C s t ≠ 0 ∧
            evalInt cp₀.C s t ∣ evalInt cp₀.A s t ∧
            evalInt cp₀.C s t ∣ evalInt cp₀.B s t ∧
            u = evalInt cp₀.A s t / evalInt cp₀.C s t ∧
            v = evalInt cp₀.B s t / evalInt cp₀.C s t) →
        ∃ cp : CanonicalParam g,
          cp.bitSize ≤ (3 * C₀ * 80 ^ e₀ + 14) * ((encodeDense g).length + 1) ^ (4 * e₀ + 1) ∧
          ∀ x y : ℤ, IsNonsingularIntZero g x y →
            ∃ s t : ℤ, IsCoprime s t ∧
              evalInt cp.C s t ≠ 0 ∧
              evalInt cp.C s t ∣ evalInt cp.A s t ∧
              evalInt cp.C s t ∣ evalInt cp.B s t ∧
              x = evalInt cp.A s t / evalInt cp.C s t ∧
              y = evalInt cp.B s t / evalInt cp.C s t) := by
  have hg_ne : g ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hd2; omega
  obtain ⟨k, hk_le, hYd⟩ := exists_shear_coeff_Y_pow_ne_zero hg_ne
  set g₀ := shearPoly (k : ℤ) g
  have hirr₀ : IsAbsIrreducible g₀ := (isAbsIrreducible_shearPoly_iff (k : ℤ) g).mpr hg
  have htd₀ : g₀.totalDegree = g.totalDegree := totalDegree_shearPoly_eq (k : ℤ) g
  have hdegX₀ : 1 ≤ g₀.degreeOf 0 := degX_pos_of_isAbsIrreducible_of_deg_ge_two hirr₀ (by omega)
  obtain ⟨hdegY₀, hnat₀, hlc₀⟩ := bivToPolyYHom_leadingCoeff_eq_C_of_full_Y_deg htd₀ hYd
  have hnh₀ : IsNonhyperbolic g₀ := isNonhyperbolic_shearPoly (k : ℤ) hnh
  have henc₀ : (encodeDense g₀).length + 1 ≤ 80 * ((encodeDense g).length + 1) ^ 4 :=
    encodeDense_shearPoly_length_le hk_le
  refine ⟨k, hk_le, hirr₀, htd₀, hdegX₀, hdegY₀, hnat₀, hlc₀, hYd, hnh₀, henc₀, ?_, ?_⟩
  · intro x y hns
    have hiff := isNonsingularIntZero_shearPoly_iff (k : ℤ) g ((k + 1 : ℤ) * x - (k : ℤ) * y) (y - x)
    have hx_id : ((k + 1 : ℤ) * x - (k : ℤ) * y) + (k : ℤ) * (y - x) = x := by ring
    have hy_id : ((k + 1 : ℤ) * x - (k : ℤ) * y) + ((k : ℤ) + 1) * (y - x) = y := by ring
    rw [hx_id, hy_id] at hiff
    exact hiff.mpr hns
  · intro C₀ e₀ cp₀ hbit₀ hcov₀
    refine ⟨canonicalParam_of_shear (k : ℤ) g cp₀, ?_, ?_⟩
    · set L := (encodeDense g).length + 1
      have hL_pos : 1 ≤ L := Nat.succ_pos _
      have hbit1 := bitSize_canonicalParam_of_shear_le (k : ℤ) g cp₀
      have hk_sz : ((k : ℤ).natAbs).size ≤ L := by
        rw [Int.natAbs_natCast]
        have hd_le := Smale5.Machine.totalDegree_le_encodeDense_length g
        exact le_trans (nat_size_le_self k) (by omega)
      have hpow_le : ((encodeDense g₀).length + 1) ^ e₀ ≤ 80 ^ e₀ * L ^ (4 * e₀) := by
        calc ((encodeDense g₀).length + 1) ^ e₀
            ≤ (80 * L ^ 4) ^ e₀ := Nat.pow_le_pow_left henc₀ e₀
          _ = 80 ^ e₀ * (L ^ 4) ^ e₀ := mul_pow 80 (L ^ 4) e₀
          _ = 80 ^ e₀ * L ^ (4 * e₀) := by rw [← pow_mul]
      have hL_pow1 : L ^ (4 * e₀) ≤ L ^ (4 * e₀ + 1) :=
        Nat.pow_le_pow_right hL_pos (Nat.le_succ _)
      have hL_le_pow : L ≤ L ^ (4 * e₀ + 1) := by
        simpa [pow_one] using Nat.pow_le_pow_right hL_pos (by omega : 1 ≤ 4 * e₀ + 1)
      have h1_le_pow : 1 ≤ L ^ (4 * e₀ + 1) := one_le_pow₀ hL_pos
      calc (canonicalParam_of_shear (k : ℤ) g cp₀).bitSize
          ≤ 3 * cp₀.bitSize + 2 * (k : ℤ).natAbs.size + 12 := hbit1
        _ ≤ 3 * (C₀ * (80 ^ e₀ * L ^ (4 * e₀))) + 2 * L + 12 := by
            have := Nat.mul_le_mul_left 3 (le_trans hbit₀ (Nat.mul_le_mul_left C₀ hpow_le))
            omega
        _ ≤ 3 * C₀ * 80 ^ e₀ * L ^ (4 * e₀ + 1) + 2 * L ^ (4 * e₀ + 1) + 12 * L ^ (4 * e₀ + 1) := by
            have hA : 3 * (C₀ * (80 ^ e₀ * L ^ (4 * e₀))) ≤ 3 * C₀ * 80 ^ e₀ * L ^ (4 * e₀ + 1) := by
              have : 3 * (C₀ * (80 ^ e₀ * L ^ (4 * e₀))) = (3 * C₀ * 80 ^ e₀) * L ^ (4 * e₀) := by ring
              rw [this]; exact Nat.mul_le_mul_left _ hL_pow1
            omega
        _ = (3 * C₀ * 80 ^ e₀ + 14) * L ^ (4 * e₀ + 1) := by ring
    · intro x y hns
      have hns₀ : IsNonsingularIntZero g₀ ((k + 1 : ℤ) * x - (k : ℤ) * y) (y - x) := by
        have hiff := isNonsingularIntZero_shearPoly_iff (k : ℤ) g ((k + 1 : ℤ) * x - (k : ℤ) * y) (y - x)
        have hx_id : ((k + 1 : ℤ) * x - (k : ℤ) * y) + (k : ℤ) * (y - x) = x := by ring
        have hy_id : ((k + 1 : ℤ) * x - (k : ℤ) * y) + ((k : ℤ) + 1) * (y - x) = y := by ring
        rw [hx_id, hy_id] at hiff
        exact hiff.mpr hns
      exact cover_canonicalParam_of_shear (k : ℤ) g cp₀ x y (hcov₀ _ _ hns₀)

end Smale5
