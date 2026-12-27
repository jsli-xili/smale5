/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.CanonicalDenomReduce
import Smale5.Parametrization.HolzerConic

/-! # Pullback of homogeneous forms

A small zero of the ternary quadratic form, obtained by the Cassels–Holzer argument,
determines the conic parametrization. Substitution gives degree and height bounds for
the binary forms.
-/

namespace Smale5

open MvPolynomial

/-- Ternary integer polynomials `ℤ[X₀, X₁, X₂]`. -/
abbrev IntTernPoly := MvPolynomial (Fin 3) ℤ

/-- Evaluate a ternary integer polynomial at `(x, y, z) ∈ ℤ³`. -/
noncomputable def evalInt3 (P : IntTernPoly) (x y z : ℤ) : ℤ :=
  MvPolynomial.eval ![x, y, z] P

/-- Maximum absolute coefficient of a ternary integer polynomial. -/
noncomputable def maxCoeff3 (P : IntTernPoly) : ℕ :=
  P.support.sup fun e => (P.coeff e).natAbs

lemma natAbs_coeff_le_maxCoeff3 (P : IntTernPoly) (e : Fin 3 →₀ ℕ) :
    (P.coeff e).natAbs ≤ maxCoeff3 P := by
  by_cases he : e ∈ P.support
  · exact Finset.le_sup (f := fun m => (P.coeff m).natAbs) he
  · rw [MvPolynomial.notMem_support_iff.mp he]; simp

/-- Pullback of a ternary polynomial `P(X₀, X₁, X₂)` along `(U, V, W) : IntBivPoly³`. -/
noncomputable def pullback3 (P : IntTernPoly) (U V W : IntBivPoly) : IntBivPoly :=
  MvPolynomial.aeval ![U, V, W] P

@[simp]
lemma evalInt_pullback3 (P : IntTernPoly) (U V W : IntBivPoly) (u v : ℤ) :
    evalInt (pullback3 P U V W) u v = evalInt3 P (evalInt U u v) (evalInt V u v) (evalInt W u v) := by
  unfold evalInt evalInt3 pullback3
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> (simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl)

/-- Pullback preserves homogeneity: if `P` is homogeneous of degree `k` and `U, V, W` are
homogeneous of degree `r`, then `pullback3 P U V W` is homogeneous of degree `r * k`. -/
theorem isHomogeneous_pullback3 {P : IntTernPoly} {U V W : IntBivPoly} {k r : ℕ}
    (hP : P.IsHomogeneous k) (hU : U.IsHomogeneous r) (hV : V.IsHomogeneous r)
    (hW : W.IsHomogeneous r) :
    (pullback3 P U V W).IsHomogeneous (r * k) := by
  unfold pullback3
  rw [MvPolynomial.as_sum P, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hdeg : e 0 + e 1 + e 2 = k := by
    have hsum := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hsum
  have hprod_eq : (e.prod fun i n => (![U, V, W] i) ^ n) = U ^ e 0 * V ^ e 1 * W ^ e 2 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rfl
  rw [hprod_eq]
  have h0 : (U ^ e 0).IsHomogeneous (r * e 0) := by simpa [mul_comm] using hU.pow (e 0)
  have h1 : (V ^ e 1).IsHomogeneous (r * e 1) := by simpa [mul_comm] using hV.pow (e 1)
  have h2 : (W ^ e 2).IsHomogeneous (r * e 2) := by simpa [mul_comm] using hW.pow (e 2)
  have h012 : (U ^ e 0 * V ^ e 1 * W ^ e 2).IsHomogeneous (r * k) := by
    have hmul : r * e 0 + r * e 1 + r * e 2 = r * k := by rw [← hdeg]; ring
    simpa [hmul] using (h0.mul h1).mul h2
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff e)).mul h012

/-! ### 1. L1 norm and coefficient height bounds for `pullback3` -/

private noncomputable def l1Norm2 (f : IntBivPoly) : ℕ :=
  ∑ e ∈ f.support, (f.coeff e).natAbs

private lemma natAbs_coeff_le_l1Norm2 (f : IntBivPoly) (e : Fin 2 →₀ ℕ) :
    (f.coeff e).natAbs ≤ l1Norm2 f := by
  by_cases he : e ∈ f.support
  · exact Finset.single_le_sum (f := fun m => (f.coeff m).natAbs)
      (fun _ _ => Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]; simp

private lemma maxCoeff2_le_l1Norm2 (f : IntBivPoly) : maxCoeff2 f ≤ l1Norm2 f := by
  unfold maxCoeff2
  exact Finset.sup_le fun e _ => natAbs_coeff_le_l1Norm2 f e

private lemma l1Norm2_zero : l1Norm2 0 = 0 := by simp [l1Norm2]

private lemma l1Norm2_one : l1Norm2 1 = 1 := by
  unfold l1Norm2
  rw [MvPolynomial.support_one]
  simp

private lemma l1Norm2_C (c : ℤ) : l1Norm2 (MvPolynomial.C c) = c.natAbs := by
  unfold l1Norm2
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial, ite_eq_right (fun h => absurd h hc),
      Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

private lemma l1Norm2_add_le (f g : IntBivPoly) : l1Norm2 (f + g) ≤ l1Norm2 f + l1Norm2 g := by
  unfold l1Norm2
  have hsub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  calc
    ∑ e ∈ (f + g).support, ((f + g).coeff e).natAbs
      ≤ ∑ e ∈ f.support ∪ g.support, ((f + g).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ e ∈ f.support ∪ g.support,
          ((f.coeff e).natAbs + (g.coeff e).natAbs) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [AddMonoidAlgebra.coeff_add]
        exact Int.natAbs_add_le _ _
    _ = (∑ e ∈ f.support ∪ g.support, (f.coeff e).natAbs) +
        (∑ e ∈ f.support ∪ g.support, (g.coeff e).natAbs) := Finset.sum_add_distrib
    _ = (∑ e ∈ f.support, (f.coeff e).natAbs) +
        (∑ e ∈ g.support, (g.coeff e).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; simp).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            rw [MvPolynomial.notMem_support_iff.mp he]; simp).symm

private lemma l1Norm2_sum_le {ι : Type*} (s : Finset ι) (f : ι → IntBivPoly) :
    l1Norm2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm2_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (l1Norm2_add_le _ _) (Nat.add_le_add_left ih _)

private lemma l1Norm2_mul_le (f g : IntBivPoly) : l1Norm2 (f * g) ≤ l1Norm2 f * l1Norm2 g := by
  classical
  have hfg : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul_monomial]
  rw [hfg]
  refine le_trans (l1Norm2_sum_le _ _) ?_
  calc
    ∑ a ∈ f.support, l1Norm2 (∑ b ∈ g.support,
        MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b))
      ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
          l1Norm2 (MvPolynomial.monomial (a + b) (f.coeff a * g.coeff b)) :=
        Finset.sum_le_sum fun a _ => l1Norm2_sum_le _ _
    _ ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
          (f.coeff a).natAbs * (g.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        unfold l1Norm2
        by_cases h0 : f.coeff a * g.coeff b = 0
        · rw [h0, map_zero]; simp
        · rw [MvPolynomial.support_monomial, ite_eq_right (fun h => absurd h h0)]
          simp [Int.natAbs_mul]
    _ = l1Norm2 f * l1Norm2 g := by
        unfold l1Norm2
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]

private lemma l1Norm2_pow_le (f : IntBivPoly) (n : ℕ) : l1Norm2 (f ^ n) ≤ (l1Norm2 f) ^ n := by
  induction n with
  | zero => simp [l1Norm2_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (l1Norm2_mul_le _ _) (Nat.mul_le_mul_right _ ih)

private lemma support_card_biv_le (f : IntBivPoly) {r : ℕ} (hr : f.totalDegree ≤ r) :
    f.support.card ≤ (r + 1) ^ 2 := by
  have hsub : f.support ⊆
      ((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).image
        (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2) := by
    intro e he
    have hdeg : e 0 + e 1 ≤ r := by
      have := MvPolynomial.le_totalDegree he
      have hsum : e.sum (fun _ n => n) = e 0 + e 1 := by
        simp [Finsupp.sum_fintype, Fin.sum_univ_two]
      omega
    rw [Finset.mem_image]
    refine ⟨(e 0, e 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    ext i
    fin_cases i <;> simp
  calc
    f.support.card
      ≤ (((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).image
          (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single (1 : Fin 2) p.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).card := Finset.card_image_le
    _ = (r + 1) ^ 2 := by simp [Finset.card_product, sq]

private lemma l1Norm2_le_of_totalDegree (f : IntBivPoly) {r H : ℕ}
    (hr : f.totalDegree ≤ r) (hH : maxCoeff2 f ≤ H) :
    l1Norm2 f ≤ (r + 1) ^ 2 * H := by
  unfold l1Norm2
  calc
    ∑ e ∈ f.support, (f.coeff e).natAbs
      ≤ ∑ _e ∈ f.support, H :=
        Finset.sum_le_sum fun e _ => le_trans (natAbs_coeff_le_maxCoeff2 f e) hH
    _ = f.support.card * H := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (r + 1) ^ 2 * H := Nat.mul_le_mul_right H (support_card_biv_le f hr)

private lemma support_card_tern_le (P : IntTernPoly) {k : ℕ} (hk : P.totalDegree ≤ k) :
    P.support.card ≤ (k + 1) ^ 3 := by
  have hsub : P.support ⊆
      (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))) ×ˢ (Finset.range (k + 1))).image
        (fun p : (ℕ × ℕ) × ℕ =>
          Finsupp.single (0 : Fin 3) p.1.1 + Finsupp.single (1 : Fin 3) p.1.2 +
            Finsupp.single (2 : Fin 3) p.2) := by
    intro e he
    have hdeg : e 0 + e 1 + e 2 ≤ k := by
      have := MvPolynomial.le_totalDegree he
      have hsum : e.sum (fun _ n => n) = e 0 + e 1 + e 2 := by
        simp [Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]
      omega
    rw [Finset.mem_image]
    refine ⟨((e 0, e 1), e 2), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext i
      fin_cases i <;> simp
  calc
    P.support.card
      ≤ ((((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))) ×ˢ (Finset.range (k + 1))).image
          (fun p : (ℕ × ℕ) × ℕ =>
            Finsupp.single (0 : Fin 3) p.1.1 + Finsupp.single (1 : Fin 3) p.1.2 +
              Finsupp.single (2 : Fin 3) p.2)).card := Finset.card_le_card hsub
    _ ≤ (((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))) ×ˢ (Finset.range (k + 1))).card :=
        Finset.card_image_le
    _ = (k + 1) ^ 3 := by simp [Finset.card_product]; ring

/-- Explicit coefficient height bound for pulling back a ternary polynomial `P` of total degree
`≤ k` and height `≤ Hp` along binary polynomials `U, V, W` of total degree `≤ r` and height
`≤ Hq` (with `1 ≤ Hq`). -/
theorem maxCoeff2_pullback3_le (P : IntTernPoly) (U V W : IntBivPoly) (k r Hp Hq : ℕ)
    (hPdeg : P.totalDegree ≤ k) (hPH : maxCoeff3 P ≤ Hp)
    (hUdeg : U.totalDegree ≤ r) (hVdeg : V.totalDegree ≤ r) (hWdeg : W.totalDegree ≤ r)
    (hUH : maxCoeff2 U ≤ Hq) (hVH : maxCoeff2 V ≤ Hq) (hWH : maxCoeff2 W ≤ Hq)
    (hHq : 1 ≤ Hq) :
    maxCoeff2 (pullback3 P U V W) ≤ (k + 1) ^ 3 * Hp * ((r + 1) ^ 2 * Hq) ^ k := by
  refine le_trans (maxCoeff2_le_l1Norm2 _) ?_
  unfold pullback3
  rw [MvPolynomial.as_sum P, map_sum]
  refine le_trans (l1Norm2_sum_le _ _) ?_
  set M := (r + 1) ^ 2 * Hq
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos r)) hHq
  have hLU : l1Norm2 U ≤ M := l1Norm2_le_of_totalDegree U hUdeg hUH
  have hLV : l1Norm2 V ≤ M := l1Norm2_le_of_totalDegree V hVdeg hVH
  have hLW : l1Norm2 W ≤ M := l1Norm2_le_of_totalDegree W hWdeg hWH
  calc
    ∑ e ∈ P.support, l1Norm2 (MvPolynomial.aeval ![U, V, W] (MvPolynomial.monomial e (P.coeff e)))
      ≤ ∑ _e ∈ P.support, (Hp * M ^ k) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        have hprod_eq : (e.prod fun i n => (![U, V, W] i) ^ n) = U ^ e 0 * V ^ e 1 * W ^ e 2 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
          rfl
        rw [hprod_eq]
        have hdeg : e 0 + e 1 + e 2 ≤ k := by
          have := MvPolynomial.le_totalDegree he
          have hsum : e.sum (fun _ n => n) = e 0 + e 1 + e 2 := by
            simp [Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]
          omega
        calc
          l1Norm2 (MvPolynomial.C (P.coeff e) * (U ^ e 0 * V ^ e 1 * W ^ e 2))
            ≤ l1Norm2 (MvPolynomial.C (P.coeff e)) *
                l1Norm2 (U ^ e 0 * V ^ e 1 * W ^ e 2) := l1Norm2_mul_le _ _
          _ ≤ Hp * (l1Norm2 (U ^ e 0) * l1Norm2 (V ^ e 1) * l1Norm2 (W ^ e 2)) := by
              rw [l1Norm2_C]
              refine Nat.mul_le_mul (le_trans (natAbs_coeff_le_maxCoeff3 P e) hPH) ?_
              exact le_trans (l1Norm2_mul_le _ _)
                (Nat.mul_le_mul_right _ (l1Norm2_mul_le _ _))
          _ ≤ Hp * (M ^ e 0 * M ^ e 1 * M ^ e 2) := by
              refine Nat.mul_le_mul_left Hp ?_
              refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
              · exact le_trans (l1Norm2_pow_le U _) (Nat.pow_le_pow_left hLU _)
              · exact le_trans (l1Norm2_pow_le V _) (Nat.pow_le_pow_left hLV _)
              · exact le_trans (l1Norm2_pow_le W _) (Nat.pow_le_pow_left hLW _)
          _ = Hp * M ^ (e 0 + e 1 + e 2) := by rw [pow_add, pow_add]
          _ ≤ Hp * M ^ k := Nat.mul_le_mul_left Hp (Nat.pow_le_pow_right hM1 hdeg)
    _ = P.support.card * (Hp * M ^ k) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (k + 1) ^ 3 * (Hp * M ^ k) := Nat.mul_le_mul_right _ (support_card_tern_le P hPdeg)
    _ = (k + 1) ^ 3 * Hp * M ^ k := by ring

/-! ### 2. Explicit homogeneous degree-2 conic projection polynomials -/

private noncomputable def bQuad (c20 c11 c02 : ℤ) : IntBivPoly :=
  MvPolynomial.C c20 * varX ^ 2 + MvPolynomial.C c11 * varX * varY + MvPolynomial.C c02 * varY ^ 2

private lemma evalInt_bQuad (c20 c11 c02 u v : ℤ) :
    evalInt (bQuad c20 c11 c02) u v = c20 * u ^ 2 + c11 * u * v + c02 * v ^ 2 := by
  simp [bQuad, evalInt, varX, varY]

private lemma isHomogeneous_bQuad (c20 c11 c02 : ℤ) :
    (bQuad c20 c11 c02).IsHomogeneous 2 := by
  unfold bQuad
  have hX : varX.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)
  have hY : varY.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)
  have h20 : (MvPolynomial.C c20 * varX ^ 2).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c20).mul (hX.pow 2)
  have h11 : (MvPolynomial.C c11 * varX * varY).IsHomogeneous 2 := by
    simpa [mul_assoc] using ((MvPolynomial.isHomogeneous_C (Fin 2) c11).mul hX).mul hY
  have h02 : (MvPolynomial.C c02 * varY ^ 2).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c02).mul (hY.pow 2)
  exact (h20.add h11).add h02

private lemma l1Norm2_bQuad_le (c20 c11 c02 : ℤ) :
    l1Norm2 (bQuad c20 c11 c02) ≤ c20.natAbs + c11.natAbs + c02.natAbs := by
  have hX1 : l1Norm2 varX = 1 := by
    unfold l1Norm2 varX
    rw [MvPolynomial.support_X]; simp
  have hY1 : l1Norm2 varY = 1 := by
    unfold l1Norm2 varY
    rw [MvPolynomial.support_X]; simp
  have h1 : l1Norm2 (MvPolynomial.C c20 * varX ^ 2) ≤ c20.natAbs := by
    calc
      l1Norm2 (MvPolynomial.C c20 * varX ^ 2)
        ≤ l1Norm2 (MvPolynomial.C c20) * l1Norm2 (varX ^ 2) := l1Norm2_mul_le _ _
      _ ≤ c20.natAbs * (l1Norm2 varX) ^ 2 := by
          rw [l1Norm2_C]; exact Nat.mul_le_mul_left _ (l1Norm2_pow_le _ _)
      _ = c20.natAbs := by rw [hX1]; simp
  have h2 : l1Norm2 (MvPolynomial.C c11 * varX * varY) ≤ c11.natAbs := by
    calc
      l1Norm2 (MvPolynomial.C c11 * varX * varY)
        ≤ l1Norm2 (MvPolynomial.C c11 * varX) * l1Norm2 varY := l1Norm2_mul_le _ _
      _ ≤ (l1Norm2 (MvPolynomial.C c11) * l1Norm2 varX) * l1Norm2 varY :=
          Nat.mul_le_mul_right _ (l1Norm2_mul_le _ _)
      _ = c11.natAbs := by rw [l1Norm2_C, hX1, hY1]; simp
  have h3 : l1Norm2 (MvPolynomial.C c02 * varY ^ 2) ≤ c02.natAbs := by
    calc
      l1Norm2 (MvPolynomial.C c02 * varY ^ 2)
        ≤ l1Norm2 (MvPolynomial.C c02) * l1Norm2 (varY ^ 2) := l1Norm2_mul_le _ _
      _ ≤ c02.natAbs * (l1Norm2 varY) ^ 2 := by
          rw [l1Norm2_C]; exact Nat.mul_le_mul_left _ (l1Norm2_pow_le _ _)
      _ = c02.natAbs := by rw [hY1]; simp
  unfold bQuad
  exact le_trans (l1Norm2_add_le _ _)
    (Nat.add_le_add (le_trans (l1Norm2_add_le _ _) (Nat.add_le_add h1 h2)) h3)

/-- Given a ternary conic `ternaryQuad a b c d e f`, a base point `p = (x₀, y₀, z₀)`, and two
direction vectors `w₁ = (r₁, s₁, t₁)`, `w₂ = (r₂, s₂, t₂)`, the quadratic conic-projection
polynomials `(U(u,v), V(u,v), W(u,v))` satisfy
`(evalInt U u v, evalInt V u v, evalInt W u v) = conicProject a b c d e f p (u • w₁ + v • w₂)`. -/
noncomputable def conicProjectPoly (a b c d e f : ℤ)
    (p w₁ w₂ : ℤ × ℤ × ℤ) : IntBivPoly × IntBivPoly × IntBivPoly :=
  let (x₀, y₀, z₀) := p
  let (r₁, s₁, t₁) := w₁
  let (r₂, s₂, t₂) := w₂
  let q11 := ternaryQuad a b c d e f w₁
  let q22 := ternaryQuad a b c d e f w₂
  let q12 := ternaryQuadPolar a b c d e f w₁ w₂
  let L1 := ternaryQuadPolar a b c d e f p w₁
  let L2 := ternaryQuadPolar a b c d e f p w₂
  ( bQuad (q11 * x₀ - L1 * r₁) (q12 * x₀ - L1 * r₂ - L2 * r₁) (q22 * x₀ - L2 * r₂),
    bQuad (q11 * y₀ - L1 * s₁) (q12 * y₀ - L1 * s₂ - L2 * s₁) (q22 * y₀ - L2 * s₂),
    bQuad (q11 * z₀ - L1 * t₁) (q12 * z₀ - L1 * t₂ - L2 * t₁) (q22 * z₀ - L2 * t₂) )

lemma evalInt_conicProjectPoly (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ) (u v : ℤ) :
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    (evalInt U u v, evalInt V u v, evalInt W u v) =
      conicProject a b c d e f p (u * w₁.1 + v * w₂.1, u * w₁.2.1 + v * w₂.2.1, u * w₁.2.2 + v * w₂.2.2) := by
  rcases p with ⟨x₀, y₀, z₀⟩
  rcases w₁ with ⟨r₁, s₁, t₁⟩
  rcases w₂ with ⟨r₂, s₂, t₂⟩
  simp only [conicProjectPoly, conicProject, ternaryQuad, ternaryQuadPolar, evalInt_bQuad]
  ext <;> ring

lemma isHomogeneous_conicProjectPoly (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ) :
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    U.IsHomogeneous 2 ∧ V.IsHomogeneous 2 ∧ W.IsHomogeneous 2 := by
  rcases p with ⟨x₀, y₀, z₀⟩
  rcases w₁ with ⟨r₁, s₁, t₁⟩
  rcases w₂ with ⟨r₂, s₂, t₂⟩
  exact ⟨isHomogeneous_bQuad _ _ _, isHomogeneous_bQuad _ _ _, isHomogeneous_bQuad _ _ _⟩

theorem ternaryQuad_conicProjectPoly_eq_zero (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ)
    (hp : ternaryQuad a b c d e f p = 0) (u v : ℤ) :
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    ternaryQuad a b c d e f (evalInt U u v, evalInt V u v, evalInt W u v) = 0 := by
  have hev := evalInt_conicProjectPoly a b c d e f p w₁ w₂ u v
  dsimp only at hev ⊢
  rw [hev]
  exact ternaryQuad_conicProject a b c d e f p _ hp

/-- Explicit coefficient height bound for `conicProjectPoly`: if `|a|, ..., |f| ≤ H`,
`|p| ≤ P`, and `|w₁|, |w₂| ≤ W`, then each of `U, V, W` has `maxCoeff2 ≤ 72 * H * P * W^2`. -/
theorem maxCoeff2_conicProjectPoly_le (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ) (H P W : ℕ)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H)
    (hd : d.natAbs ≤ H) (he : e.natAbs ≤ H) (hf : f.natAbs ≤ H)
    (hp1 : p.1.natAbs ≤ P) (hp2 : p.2.1.natAbs ≤ P) (hp3 : p.2.2.natAbs ≤ P)
    (hw11 : w₁.1.natAbs ≤ W) (hw12 : w₁.2.1.natAbs ≤ W) (hw13 : w₁.2.2.natAbs ≤ W)
    (hw21 : w₂.1.natAbs ≤ W) (hw22 : w₂.2.1.natAbs ≤ W) (hw23 : w₂.2.2.natAbs ≤ W) :
    let (U, V, Wp) := conicProjectPoly a b c d e f p w₁ w₂
    maxCoeff2 U ≤ 72 * H * P * W ^ 2 ∧
    maxCoeff2 V ≤ 72 * H * P * W ^ 2 ∧
    maxCoeff2 Wp ≤ 72 * H * P * W ^ 2 := by
  have hQ_le : ∀ q : ℤ × ℤ × ℤ, q.1.natAbs ≤ W → q.2.1.natAbs ≤ W → q.2.2.natAbs ≤ W →
      (ternaryQuad a b c d e f q).natAbs ≤ 6 * H * W ^ 2 := by
    intro ⟨x, y, z⟩ hx hy hz
    dsimp only at hx hy hz
    have hform : ternaryQuad a b c d e f (x, y, z) =
        a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * z + e * y * z + f * z ^ 2 := rfl
    rw [hform]
    have t1 : (a * x ^ 2).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hx 2)
    have t2 : (b * x * y).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, sq, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hb hx) hy
    have t3 : (c * y ^ 2).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hy 2)
    have t4 : (d * x * z).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, sq, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul hd hx) hz
    have t5 : (e * y * z).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul, sq, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul he hy) hz
    have t6 : (f * z ^ 2).natAbs ≤ H * W ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hz 2)
    have hsum := le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
      (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
        (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
          (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
            (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t1 t2)) t3)) t4)) t5)) t6)
    linarith
  have hPol_le : ∀ (q₁ q₂ : ℤ × ℤ × ℤ) (B₁ B₂ : ℕ),
      q₁.1.natAbs ≤ B₁ → q₁.2.1.natAbs ≤ B₁ → q₁.2.2.natAbs ≤ B₁ →
      q₂.1.natAbs ≤ B₂ → q₂.2.1.natAbs ≤ B₂ → q₂.2.2.natAbs ≤ B₂ →
      (ternaryQuadPolar a b c d e f q₁ q₂).natAbs ≤ 12 * H * B₁ * B₂ := by
    intro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ B₁ B₂ hx1 hy1 hz1 hx2 hy2 hz2
    dsimp only at hx1 hy1 hz1 hx2 hy2 hz2
    have hpol : ternaryQuadPolar a b c d e f (x₁, y₁, z₁) (x₂, y₂, z₂) =
        2 * a * x₁ * x₂ + b * (x₁ * y₂ + y₁ * x₂) + 2 * c * y₁ * y₂ +
        d * (x₁ * z₂ + z₁ * x₂) + e * (y₁ * z₂ + z₁ * y₂) + 2 * f * z₁ * z₂ := by
      unfold ternaryQuadPolar ternaryQuad; ring
    rw [hpol]
    have hmul : ∀ (k : ℤ) (_ : k.natAbs ≤ H) (u v : ℤ) (_ : u.natAbs ≤ B₁) (_ : v.natAbs ≤ B₂),
        (k * u * v).natAbs ≤ H * B₁ * B₂ := fun k hk u v hu hv => by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hk hu) hv
    have h2mul : ∀ (k : ℤ) (_ : k.natAbs ≤ H) (u v : ℤ) (_ : u.natAbs ≤ B₁) (_ : v.natAbs ≤ B₂),
        (2 * k * u * v).natAbs ≤ 2 * (H * B₁ * B₂) := fun k hk u v hu hv => by
      have : (2 * k * u * v).natAbs = 2 * (k * u * v).natAbs := by
        simp [Int.natAbs_mul, mul_assoc]
      rw [this]
      exact Nat.mul_le_mul_left 2 (hmul k hk u v hu hv)
    have hsum_mul : ∀ (k : ℤ) (_ : k.natAbs ≤ H) (u₁ v₁ u₂ v₂ : ℤ)
        (_ : u₁.natAbs ≤ B₁) (_ : v₁.natAbs ≤ B₂) (_ : u₂.natAbs ≤ B₁) (_ : v₂.natAbs ≤ B₂),
        (k * (u₁ * v₁ + u₂ * v₂)).natAbs ≤ 2 * (H * B₁ * B₂) := fun k hk u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 => by
      rw [Int.natAbs_mul]
      calc
        k.natAbs * (u₁ * v₁ + u₂ * v₂).natAbs
          ≤ H * ((u₁ * v₁).natAbs + (u₂ * v₂).natAbs) :=
            Nat.mul_le_mul hk (Int.natAbs_add_le _ _)
        _ ≤ H * (B₁ * B₂ + B₁ * B₂) := by
            refine Nat.mul_le_mul_left H (Nat.add_le_add ?_ ?_)
            · rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu1 hv1
            · rw [Int.natAbs_mul]; exact Nat.mul_le_mul hu2 hv2
        _ = 2 * (H * B₁ * B₂) := by ring
    have t1 := h2mul a ha x₁ x₂ hx1 hx2
    have t2 := hsum_mul b hb x₁ y₂ y₁ x₂ hx1 hy2 hy1 hx2
    have t3 := h2mul c hc y₁ y₂ hy1 hy2
    have t4 := hsum_mul d hd x₁ z₂ z₁ x₂ hx1 hz2 hz1 hx2
    have t5 := hsum_mul e he y₁ z₂ z₁ y₂ hy1 hz2 hz1 hy2
    have t6 := h2mul f hf z₁ z₂ hz1 hz2
    have hsum := le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
      (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
        (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
          (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add
            (le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add t1 t2)) t3)) t4)) t5)) t6)
    linarith
  have hq11 := hQ_le w₁ hw11 hw12 hw13
  have hq22 := hQ_le w₂ hw21 hw22 hw23
  have hq12 : (ternaryQuadPolar a b c d e f w₁ w₂).natAbs ≤ 12 * H * W ^ 2 := by
    have := hPol_le w₁ w₂ W W hw11 hw12 hw13 hw21 hw22 hw23
    have hrw : 12 * H * W * W = 12 * H * W ^ 2 := by ring
    rwa [hrw] at this
  have hL1 := hPol_le p w₁ P W hp1 hp2 hp3 hw11 hw12 hw13
  have hL2 := hPol_le p w₂ P W hp1 hp2 hp3 hw21 hw22 hw23
  have hcoord : ∀ (x₀ r₁ r₂ : ℤ), x₀.natAbs ≤ P → r₁.natAbs ≤ W → r₂.natAbs ≤ W →
      maxCoeff2 (bQuad
        (ternaryQuad a b c d e f w₁ * x₀ - ternaryQuadPolar a b c d e f p w₁ * r₁)
        (ternaryQuadPolar a b c d e f w₁ w₂ * x₀ -
          ternaryQuadPolar a b c d e f p w₁ * r₂ - ternaryQuadPolar a b c d e f p w₂ * r₁)
        (ternaryQuad a b c d e f w₂ * x₀ - ternaryQuadPolar a b c d e f p w₂ * r₂)) ≤
        72 * H * P * W ^ 2 := by
    intro x₀ r₁ r₂ hx₀ hr₁ hr₂
    refine le_trans (maxCoeff2_le_l1Norm2 _) (le_trans (l1Norm2_bQuad_le _ _ _) ?_)
    have c1 : (ternaryQuad a b c d e f w₁ * x₀ - ternaryQuadPolar a b c d e f p w₁ * r₁).natAbs ≤
        18 * H * P * W ^ 2 := by
      have ha1 : (ternaryQuad a b c d e f w₁ * x₀).natAbs ≤ 6 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuad a b c d e f w₁).natAbs * x₀.natAbs
          ≤ (6 * H * W ^ 2) * P := Nat.mul_le_mul hq11 hx₀
          _ = 6 * H * P * W ^ 2 := by ring
      have hb1 : (ternaryQuadPolar a b c d e f p w₁ * r₁).natAbs ≤ 12 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuadPolar a b c d e f p w₁).natAbs * r₁.natAbs
          ≤ (12 * H * P * W) * W := Nat.mul_le_mul hL1 hr₁
          _ = 12 * H * P * W ^ 2 := by ring
      have := le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ha1 hb1)
      linarith
    have c2 : (ternaryQuadPolar a b c d e f w₁ w₂ * x₀ -
        ternaryQuadPolar a b c d e f p w₁ * r₂ - ternaryQuadPolar a b c d e f p w₂ * r₁).natAbs ≤
        36 * H * P * W ^ 2 := by
      have ha2 : (ternaryQuadPolar a b c d e f w₁ w₂ * x₀).natAbs ≤ 12 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuadPolar a b c d e f w₁ w₂).natAbs * x₀.natAbs
          ≤ (12 * H * W ^ 2) * P := Nat.mul_le_mul hq12 hx₀
          _ = 12 * H * P * W ^ 2 := by ring
      have hb2 : (ternaryQuadPolar a b c d e f p w₁ * r₂).natAbs ≤ 12 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuadPolar a b c d e f p w₁).natAbs * r₂.natAbs
          ≤ (12 * H * P * W) * W := Nat.mul_le_mul hL1 hr₂
          _ = 12 * H * P * W ^ 2 := by ring
      have hc2 : (ternaryQuadPolar a b c d e f p w₂ * r₁).natAbs ≤ 12 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuadPolar a b c d e f p w₂).natAbs * r₁.natAbs
          ≤ (12 * H * P * W) * W := Nat.mul_le_mul hL2 hr₁
          _ = 12 * H * P * W ^ 2 := by ring
      have := le_trans (Int.natAbs_sub_le _ _)
        (Nat.add_le_add (le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ha2 hb2)) hc2)
      linarith
    have c3 : (ternaryQuad a b c d e f w₂ * x₀ - ternaryQuadPolar a b c d e f p w₂ * r₂).natAbs ≤
        18 * H * P * W ^ 2 := by
      have ha3 : (ternaryQuad a b c d e f w₂ * x₀).natAbs ≤ 6 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuad a b c d e f w₂).natAbs * x₀.natAbs
          ≤ (6 * H * W ^ 2) * P := Nat.mul_le_mul hq22 hx₀
          _ = 6 * H * P * W ^ 2 := by ring
      have hb3 : (ternaryQuadPolar a b c d e f p w₂ * r₂).natAbs ≤ 12 * H * P * W ^ 2 := by
        rw [Int.natAbs_mul]
        calc (ternaryQuadPolar a b c d e f p w₂).natAbs * r₂.natAbs
          ≤ (12 * H * P * W) * W := Nat.mul_le_mul hL2 hr₂
          _ = 12 * H * P * W ^ 2 := by ring
      have := le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ha3 hb3)
      linarith
    linarith
  rcases p with ⟨x₀, y₀, z₀⟩
  rcases w₁ with ⟨r₁, s₁, t₁⟩
  rcases w₂ with ⟨r₂, s₂, t₂⟩
  exact ⟨hcoord x₀ r₁ r₂ hp1 hw11 hw21, hcoord y₀ s₁ s₂ hp2 hw12 hw22, hcoord z₀ t₁ t₂ hp3 hw13 hw23⟩

/-- **Step 4 → Step 5 Pullback Theorem (Arbitrary Degree `k`)**:
Given a ternary conic `G = ternaryQuad a b c d e f` with a base point `p` (`G(p) = 0`),
direction vectors `w₁, w₂`, and a ternary homogeneous rational map `(P₁, P₂, Q)` of degree `k`
mapping `G = 0` onto `g(x, y) = 0`, the pulled-back binary forms `(A, B, C)` are homogeneous of
degree `2 * k`, satisfy the on-curve condition for `g`, and have explicit polynomial-bit-size
coefficient height bounds. -/
theorem conicPullback_of_small_zero {g : IntBivPoly}
    (a b c d e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ)
    (hp : ternaryQuad a b c d e f p = 0)
    (P₁ P₂ Q : IntTernPoly) {k H P W Hp : ℕ}
    (hP1 : P₁.IsHomogeneous k) (hP2 : P₂.IsHomogeneous k) (hQ : Q.IsHomogeneous k)
    (hP1H : maxCoeff3 P₁ ≤ Hp) (hP2H : maxCoeff3 P₂ ≤ Hp) (hQH : maxCoeff3 Q ≤ Hp)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H)
    (hd : d.natAbs ≤ H) (he : e.natAbs ≤ H) (hf : f.natAbs ≤ H)
    (hp1 : p.1.natAbs ≤ P) (hp2 : p.2.1.natAbs ≤ P) (hp3 : p.2.2.natAbs ≤ P)
    (hw11 : w₁.1.natAbs ≤ W) (hw12 : w₁.2.1.natAbs ≤ W) (hw13 : w₁.2.2.natAbs ≤ W)
    (hw21 : w₂.1.natAbs ≤ W) (hw22 : w₂.2.1.natAbs ≤ W) (hw23 : w₂.2.2.natAbs ≤ W)
    (hHpos : 1 ≤ H) (hPpos : 1 ≤ P) (hWpos : 1 ≤ W)
    (hmap : ∀ x y z : ℤ, ternaryQuad a b c d e f (x, y, z) = 0 →
      evalInt3 Q x y z ≠ 0 → evalInt3 Q x y z ∣ evalInt3 P₁ x y z →
      evalInt3 Q x y z ∣ evalInt3 P₂ x y z →
      evalInt g (evalInt3 P₁ x y z / evalInt3 Q x y z)
        (evalInt3 P₂ x y z / evalInt3 Q x y z) = 0) :
    let (U, V, Wp) := conicProjectPoly a b c d e f p w₁ w₂
    let A := pullback3 P₁ U V Wp
    let B := pullback3 P₂ U V Wp
    let C := pullback3 Q U V Wp
    A.IsHomogeneous (2 * k) ∧ B.IsHomogeneous (2 * k) ∧ C.IsHomogeneous (2 * k) ∧
    (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0) ∧
    maxCoeff2 A ≤ (k + 1) ^ 3 * Hp * (648 * H * P * W ^ 2) ^ k ∧
    maxCoeff2 B ≤ (k + 1) ^ 3 * Hp * (648 * H * P * W ^ 2) ^ k ∧
    maxCoeff2 C ≤ (k + 1) ^ 3 * Hp * (648 * H * P * W ^ 2) ^ k := by
  rcases hhom : conicProjectPoly a b c d e f p w₁ w₂ with ⟨U, V, Wp⟩
  have hhom' := isHomogeneous_conicProjectPoly a b c d e f p w₁ w₂
  rw [hhom] at hhom'
  rcases hhom' with ⟨hU, hV, hW⟩
  have hH' := maxCoeff2_conicProjectPoly_le a b c d e f p w₁ w₂ H P W
    ha hb hc hd he hf hp1 hp2 hp3 hw11 hw12 hw13 hw21 hw22 hw23
  rw [hhom] at hH'
  rcases hH' with ⟨hUH, hVH, hWH⟩
  have hHq : 1 ≤ 72 * H * P * W ^ 2 := by
    have h1 : 1 ≤ H * P := Nat.mul_pos hHpos hPpos
    have h2 : 1 ≤ W ^ 2 := Nat.pow_pos hWpos
    nlinarith
  have h648 : 9 * (72 * H * P * W ^ 2) = 648 * H * P * W ^ 2 := by ring
  refine ⟨isHomogeneous_pullback3 hP1 hU hV hW,
    isHomogeneous_pullback3 hP2 hU hV hW,
    isHomogeneous_pullback3 hQ hU hV hW, ?_, ?_, ?_, ?_⟩
  · intro u v hC0 hCA hCB
    have hG := ternaryQuad_conicProjectPoly_eq_zero a b c d e f p w₁ w₂ hp u v
    rw [hhom] at hG
    simp only [evalInt_pullback3] at hC0 hCA hCB ⊢
    exact hmap _ _ _ hG hC0 hCA hCB
  · simpa [h648] using maxCoeff2_pullback3_le P₁ U V Wp k 2 Hp (72 * H * P * W ^ 2)
      hP1.totalDegree_le hP1H hU.totalDegree_le hV.totalDegree_le hW.totalDegree_le
      hUH hVH hWH hHq
  · simpa [h648] using maxCoeff2_pullback3_le P₂ U V Wp k 2 Hp (72 * H * P * W ^ 2)
      hP2.totalDegree_le hP2H hU.totalDegree_le hV.totalDegree_le hW.totalDegree_le
      hUH hVH hWH hHq
  · simpa [h648] using maxCoeff2_pullback3_le Q U V Wp k 2 Hp (72 * H * P * W ^ 2)
      hQ.totalDegree_le hQH hU.totalDegree_le hV.totalDegree_le hW.totalDegree_le
      hUH hVH hWH hHq

end Smale5
