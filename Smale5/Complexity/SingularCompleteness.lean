/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Smale5.Definitions
import Smale5.Arithmetic.FactorBounds
import Smale5.Arithmetic.FactorHeightBound
import Smale5.Geometry.AbsIrredDescent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Singular integer points and univariate factors

Separability gives a nonzero resultant. At a critical point, translation and
specialization give a zero row in the Sylvester matrix. Coefficient bounds then control
both coordinates, and a separate argument handles factors in one variable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial

/-! ### 1. Coefficient and `ℓ₁`-norm bounds for univariate polynomials and matrices -/

lemma polyL1Norm_le_mul_maxCoeff1 (p : ℤ[X]) :
    polyL1Norm p ≤ (p.natDegree + 1) * maxCoeff1 p := by
  unfold polyL1Norm
  have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := by
    intro k hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)
  calc ∑ i ∈ p.support, (p.coeff i).natAbs
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ _i ∈ Finset.range (p.natDegree + 1), maxCoeff1 p :=
        Finset.sum_le_sum fun i _ => natAbs_coeff_le_maxCoeff1 p i
    _ = (p.natDegree + 1) * maxCoeff1 p := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma maxCoeff1_add_le (p q : ℤ[X]) :
    maxCoeff1 (p + q) ≤ maxCoeff1 p + maxCoeff1 q := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro k _
  rw [Polynomial.coeff_add]
  exact le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (natAbs_coeff_le_maxCoeff1 p k) (natAbs_coeff_le_maxCoeff1 q k))

lemma maxCoeff1_neg (p : ℤ[X]) : maxCoeff1 (-p) = maxCoeff1 p := by
  unfold maxCoeff1
  have hsupp : (-p).support = p.support := Polynomial.support_neg
  rw [hsupp]
  congr 1; ext k; rw [Polynomial.coeff_neg, Int.natAbs_neg]

lemma maxCoeff1_zero : maxCoeff1 0 = 0 := by simp [maxCoeff1]

lemma maxCoeff1_one : maxCoeff1 1 = 1 := by
  apply le_antisymm
  · unfold maxCoeff1
    rw [Finset.sup_le_iff]
    intro k _
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Polynomial.coeff_one, hk]
  · simpa using natAbs_coeff_le_maxCoeff1 1 0

lemma maxCoeff1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    maxCoeff1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, maxCoeff1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxCoeff1_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (maxCoeff1_add_le _ _) (Nat.add_le_add_left ih _)

lemma maxCoeff1_mul_le (p q : ℤ[X]) :
    maxCoeff1 (p * q) ≤ (p.natDegree + 1) * maxCoeff1 p * maxCoeff1 q := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro k _
  rw [Polynomial.coeff_mul]
  have hgen : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℤ),
      (∑ x ∈ s, g x).natAbs ≤ ∑ x ∈ s, (g x).natAbs := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans (hgen _ _) ?_
  have hfilt : ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1 * q.coeff x.2).natAbs =
      ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
        (p.coeff x.1 * q.coeff x.2).natAbs := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    rw [Finset.mem_filter] at hnot
    have hnotle : ¬ (x.1 ≤ p.natDegree) := fun h => hnot ⟨hx, h⟩
    have hgt : p.natDegree < x.1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, Int.natAbs_zero]
  rw [hfilt]
  have hcard : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).card ≤
      p.natDegree + 1 := by
    have hinj : Set.InjOn Prod.fst (((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
      ext
      · exact hxy
      · omega
    have himg : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).image Prod.fst ⊆
        Finset.range (p.natDegree + 1) := by
      intro a ha
      rw [Finset.mem_image] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2)
    calc ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).card
        = (((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (p.natDegree + 1)).card := Finset.card_le_card himg
      _ = p.natDegree + 1 := Finset.card_range _
  have hterm : ∀ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
      (p.coeff x.1 * q.coeff x.2).natAbs ≤ maxCoeff1 p * maxCoeff1 q := by
    intro x _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (natAbs_coeff_le_maxCoeff1 p x.1) (natAbs_coeff_le_maxCoeff1 q x.2)
  calc ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
        (p.coeff x.1 * q.coeff x.2).natAbs
      ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
        (maxCoeff1 p * maxCoeff1 q) := Finset.sum_le_sum hterm
    _ = ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).card *
        (maxCoeff1 p * maxCoeff1 q) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (p.natDegree + 1) * (maxCoeff1 p * maxCoeff1 q) :=
        Nat.mul_le_mul_right _ hcard
    _ = (p.natDegree + 1) * maxCoeff1 p * maxCoeff1 q := by ring

lemma maxCoeff1_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (D C : ℕ)
    (hD : ∀ i ∈ s, (f i).natDegree ≤ D) (hC : ∀ i ∈ s, maxCoeff1 (f i) ≤ C) :
    maxCoeff1 (∏ i ∈ s, f i) ≤ (D + 1) ^ s.card * C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxCoeff1_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, pow_succ]
    have haD : (f a).natDegree ≤ D := hD a (Finset.mem_insert_self a s)
    have haC : maxCoeff1 (f a) ≤ C := hC a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hD i (Finset.mem_insert_of_mem hi))
      (fun i hi => hC i (Finset.mem_insert_of_mem hi))
    calc maxCoeff1 (f a * ∏ i ∈ s, f i)
        ≤ ((f a).natDegree + 1) * maxCoeff1 (f a) * maxCoeff1 (∏ i ∈ s, f i) :=
          maxCoeff1_mul_le _ _
      _ ≤ (D + 1) * C * ((D + 1) ^ s.card * C ^ s.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) haC) ih'
      _ = (D + 1) ^ s.card * (D + 1) * (C ^ s.card * C) := by ring

lemma maxCoeff1_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X]) (D C : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) (hC : ∀ i j, maxCoeff1 (M i j) ≤ C) :
    maxCoeff1 M.det ≤ n.factorial * (D + 1) ^ n * C ^ n := by
  rw [Matrix.det_apply]
  refine le_trans (maxCoeff1_sum_le _ _) ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      maxCoeff1 (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) ≤ (D + 1) ^ n * C ^ n := by
    intro σ
    have hsign : maxCoeff1 (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i) =
        maxCoeff1 (∏ i : Fin n, M (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1, one_smul]
      · rw [hm1, Units.neg_smul, one_smul, maxCoeff1_neg]
    rw [hsign]
    have hprod := maxCoeff1_prod_le Finset.univ (fun i : Fin n => M (σ i) i) D C
      (fun i _ => hD (σ i) i) (fun i _ => hC (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using hprod
  calc ∑ σ : Equiv.Perm (Fin n), maxCoeff1 (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin n), ((D + 1) ^ n * C ^ n) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = Fintype.card (Equiv.Perm (Fin n)) * ((D + 1) ^ n * C ^ n) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = n.factorial * (D + 1) ^ n * C ^ n := by
        rw [Fintype.card_perm, Fintype.card_fin]; ring

lemma natDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ[X]) (D : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ n * D := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i).natDegree =
      (∏ i : Fin n, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1, one_smul]
    · rw [hm1, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  rw [hsign]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i : Fin n, (M (σ i) i).natDegree
      ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => hD (σ i) i
    _ = n * D := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### 2. Polynomial towers and partial derivatives -/

private theorem tower_degree {R : Type} [CommRing R] (p : MvPolynomial (Fin 2) R) :
    (asTower R p).natDegree = p.degreeOf 0 := by
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  exact (Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom)
    e.injective (MvPolynomial.finSuccEquiv R 1 p)).trans (MvPolynomial.natDegree_finSuccEquiv p)

lemma bivEquivZ_X0 : bivEquivZ (MvPolynomial.X 0) = Polynomial.X := by
  simp [bivEquivZ, asTower, MvPolynomial.finSuccEquiv_X_zero]

lemma bivEquivZ_X1 : bivEquivZ (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change bivEquivZ (MvPolynomial.X (Fin.succ 0)) = _
  unfold bivEquivZ asTower
  rw [AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ,
    Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  change C (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X)
    (MvPolynomial.X 0)) = _
  rw [MvPolynomial.eval₂_X]

lemma bivEquivZ_C (r : ℤ) : bivEquivZ (MvPolynomial.C r) = Polynomial.C (Polynomial.C r) := by
  exact bivEquivZ.commutes r

lemma natDegree_bivEquivZ (g : IntBivPoly) :
    (bivEquivZ g).natDegree = g.degreeOf 0 := tower_degree g

lemma natDegree_bivEquivQ (g : MvPolynomial (Fin 2) ℚ) :
    (bivEquivQ g).natDegree = g.degreeOf 0 := tower_degree g

lemma eval_bivEquivZ (g : IntBivPoly) (a b : ℤ) :
    ((bivEquivZ g).map (Polynomial.evalRingHom b)).eval a = evalInt g a b := by
  unfold evalInt
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [bivEquivZ_X0, bivEquivZ_X1, hp]

lemma coeff_bivEquivZ (g : IntBivPoly) (i j : ℕ) :
    ((bivEquivZ g).coeff i).coeff j = g.coeff (monomialExp i j) :=
  tower_coeff g i j

/-- Differentiation in X commutes with the identification with ℤ[Y][X]. -/
private theorem derivative_tower (g : IntBivPoly) :
    derivative (bivEquivZ g) = bivEquivZ (MvPolynomial.pderiv 0 g) := by
  ext i j
  have shift : monomialExp i j + Finsupp.single 0 1 = monomialExp (i + 1) j := by
    ext k
    fin_cases k <;> simp [monomialExp]
  rw [coeff_bivEquivZ, MvPolynomial.coeff_pderiv, shift, Polynomial.coeff_derivative,
    ← Polynomial.C_eq_natCast, ← Polynomial.C_1 (R := ℤ), ← map_add,
    Polynomial.coeff_mul_C, coeff_bivEquivZ]
  simp [monomialExp]

lemma maxCoeff1_coeff_bivEquivZ_le (g : IntBivPoly) (i : ℕ) :
    maxCoeff1 ((bivEquivZ g).coeff i) ≤ maxCoeff2 g := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro j _
  rw [coeff_bivEquivZ]
  exact natAbs_coeff_le_maxCoeff2 g (monomialExp i j)

lemma natDegree_coeff_bivEquivZ_le (g : IntBivPoly) (i : ℕ) :
    ((bivEquivZ g).coeff i).natDegree ≤ g.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_bivEquivZ]
  by_contra hne
  have hmem : monomialExp i j ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (monomialExp i j).sum (fun _ k => k) ≤ g.totalDegree := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  simp [monomialExp] at hle
  omega

/-! ### 3. Integer resultant `singResZ` and its bounds -/

/-- Integer singular resultant `Res_X(g, ∂g/∂X) ∈ ℤ[Y]`. -/
def singResZ (g : IntBivPoly) : ℤ[X] :=
  Polynomial.resultant (bivEquivZ g) (Polynomial.derivative (bivEquivZ g))

/-- Rational singular resultant `Res_X(g, ∂g/∂X) ∈ ℚ[Y]`. -/
def singResQ (g : IntBivPoly) : ℚ[X] :=
  Polynomial.resultant (bivEquivQ (toQ g)) (Polynomial.derivative (bivEquivQ (toQ g)))

lemma degreeOf_toQ (g : IntBivPoly) (i : Fin 2) :
    (toQ g).degreeOf i = g.degreeOf i := by
  unfold toQ
  have hsupp : (MvPolynomial.map (Int.castRingHom ℚ) g).support = g.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, Int.coe_castRingHom,
      ne_eq, Int.cast_eq_zero]
  simp only [MvPolynomial.degreeOf_def, MvPolynomial.degrees, hsupp]

lemma singResZ_map_eq_singResQ (g : IntBivPoly) :
    (singResZ g).map (Int.castRingHom ℚ) = singResQ g := by
  unfold singResZ singResQ
  set ι : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := Polynomial.map_injective _ Int.cast_injective
  have hmapG : (bivEquivZ g).map ι = bivEquivQ (toQ g) := (bivEquivQ_toQ g).symm
  have hmapdG : (Polynomial.derivative (bivEquivZ g)).map ι =
      Polynomial.derivative (bivEquivQ (toQ g)) := by
    rw [← hmapG, Polynomial.derivative_map]
  have hdeg1 : (bivEquivQ (toQ g)).natDegree = (bivEquivZ g).natDegree := by
    rw [← hmapG, Polynomial.natDegree_map_eq_of_injective hinj]
  have hdeg2 : (Polynomial.derivative (bivEquivQ (toQ g))).natDegree =
      (Polynomial.derivative (bivEquivZ g)).natDegree := by
    rw [← hmapdG, Polynomial.natDegree_map_eq_of_injective hinj]
  change ι (Polynomial.resultant (bivEquivZ g) (Polynomial.derivative (bivEquivZ g))) = _
  rw [← hmapdG, ← hmapG]
  have hres := Polynomial.resultant_map_map (bivEquivZ g) (Polynomial.derivative (bivEquivZ g))
    (bivEquivZ g).natDegree (Polynomial.derivative (bivEquivZ g)).natDegree ι
  rw [Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.natDegree_map_eq_of_injective hinj]
  exact hres.symm

/-- Separability over the fraction field detects the nonzero resultant. -/
private theorem derivative_resultant {R : Type} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] [CharZero R] (p : R[X]) (hp : Irreducible p)
    (degree : p.natDegree ≠ 0) : p.resultant (derivative p) ≠ 0 := by
  let j := algebraMap R (FractionRing R)
  have hj : Function.Injective j := IsFractionRing.injective R (FractionRing R)
  have sep : (p.map j).Separable :=
    (hp.isPrimitive degree |>.irreducible_iff_irreducible_map_fraction_map.mp
      hp).separable
  have hn := Polynomial.resultant_ne_zero _ _ (Polynomial.separable_def _ |>.mp sep)
  rw [derivative_map, natDegree_map_eq_of_injective hj,
    natDegree_map_eq_of_injective hj, resultant_map_map] at hn
  exact fun e => hn (by rw [e, map_zero])

/-- Translate a common zero to the origin before specializing the coefficients.
The constant coefficients then vanish, making the first Sylvester row zero.
The dimensions are taken before specialization, so a drop in degree is harmless. -/
private theorem resultant_at_common_zero {R S : Type} [CommRing R] [CommRing S]
    (p q : R[X]) (φ : R →+* S) (a : R) (pos : 0 < p.natDegree)
    (hp : φ (p.eval a) = 0) (hq : φ (q.eval a) = 0) :
    φ (p.resultant q) = 0 := by
  rw [← resultant_taylor p q a, ← resultant_map_map, resultant]
  have m : 0 < (taylor a p).natDegree + (taylor a q).natDegree := by
    rw [natDegree_taylor]; omega
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, m⟩
  intro col
  cases col using Fin.addCases with
  | left i =>
    simp [sylvester, taylor_coeff_zero, hq]
  | right i =>
    simp [sylvester, taylor_coeff_zero, hp]

lemma singResQ_ne_zero (g : IntBivPoly) (hirr : Irreducible (toQ g))
    (hdx : 1 ≤ g.degreeOf 0) : singResQ g ≠ 0 := by
  apply derivative_resultant
  · exact (MulEquiv.irreducible_iff bivEquivQ.toMulEquiv).mpr hirr
  · rw [natDegree_bivEquivQ, degreeOf_toQ]
    exact Nat.ne_of_gt hdx

lemma singResZ_ne_zero (g : IntBivPoly) (hirr : Irreducible (toQ g))
    (hdx : 1 ≤ g.degreeOf 0) : singResZ g ≠ 0 := by
  apply mt (congrArg (Polynomial.map (Int.castRingHom ℚ)))
  rw [singResZ_map_eq_singResQ, Polynomial.map_zero]
  exact singResQ_ne_zero g hirr hdx

lemma eval_toQ_pair (g : IntBivPoly) (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = (evalInt g a b : ℚ) := by
  have points : (Int.castRingHom ℚ) ∘ ![a, b] = ![(a : ℚ), (b : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  exact points ▸ (MvPolynomial.map_eval (Int.castRingHom ℚ) ![a,b] g).symm

lemma singResZ_eval_eq_zero (g : IntBivPoly) (hdx : 1 ≤ g.degreeOf 0) {a b : ℤ}
    (h0 : evalInt g a b = 0)
    (h1 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0) :
    (singResZ g).eval b = 0 := by
  have hz : evalInt (MvPolynomial.pderiv 0 g) a b = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [← eval_toQ_pair, Int.cast_zero]
    simpa only [toQ, MvPolynomial.pderiv_map] using h1
  apply resultant_at_common_zero _ _ (Polynomial.evalRingHom b) (C a)
  · rwa [natDegree_bivEquivZ]
  · rw [← Polynomial.eval_map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      eval_bivEquivZ, h0]
  · rw [derivative_tower, ← Polynomial.eval_map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, eval_bivEquivZ, hz]

/-- Explicit coefficient bound on `singResZ g` from the Sylvester determinant. -/
theorem maxCoeff1_singResZ_le (g : IntBivPoly) :
    let d := g.totalDegree
    maxCoeff1 (singResZ g) ≤
      (2 * d).factorial * (d + 1) ^ (2 * d) * (d * maxCoeff2 g) ^ (2 * d) := by
  intro d
  unfold singResZ Polynomial.resultant
  set G := bivEquivZ g
  set dG := Polynomial.derivative G
  set m := G.natDegree
  set n := dG.natDegree
  have hm_le : m ≤ d := by
    have h1 : m = g.degreeOf 0 := natDegree_bivEquivZ g
    rw [h1]
    exact MvPolynomial.degreeOf_le_totalDegree g 0
  have hn_le : n ≤ d := le_trans (Polynomial.natDegree_derivative_le G) (by omega)
  have hmn_le : m + n ≤ 2 * d := by omega
  set M := Polynomial.sylvester G dG m n
  have hcoeff_dG : ∀ k, maxCoeff1 (dG.coeff k) ≤ d * maxCoeff2 g := by
    intro k
    have hdk : dG.coeff k = G.coeff (k + 1) * Polynomial.C ((k + 1 : ℕ) : ℤ) := by
      rw [Polynomial.coeff_derivative, Polynomial.C_eq_natCast]; push_cast; rfl
    by_cases hk : k + 1 ≤ m
    · rw [hdk]
      unfold maxCoeff1
      rw [Finset.sup_le_iff]
      intro j _
      rw [Polynomial.coeff_mul_C, Int.natAbs_mul, Int.natAbs_natCast]
      have hc := natAbs_coeff_le_maxCoeff1 (G.coeff (k + 1)) j
      have hcg := maxCoeff1_coeff_bivEquivZ_le g (k + 1)
      calc (G.coeff (k + 1) |>.coeff j).natAbs * (k + 1)
          ≤ maxCoeff2 g * d := Nat.mul_le_mul (le_trans hc hcg) (by omega)
        _ = d * maxCoeff2 g := Nat.mul_comm _ _
    · have h0 : G.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hdk, h0, zero_mul, maxCoeff1_zero]
      exact Nat.zero_le _
  have hdeg_dG : ∀ k, (dG.coeff k).natDegree ≤ d := by
    intro k
    have hdk : dG.coeff k = G.coeff (k + 1) * Polynomial.C ((k + 1 : ℕ) : ℤ) := by
      rw [Polynomial.coeff_derivative, Polynomial.C_eq_natCast]; push_cast; rfl
    rw [hdk]
    exact le_trans (Polynomial.natDegree_mul_C_le _ _) (natDegree_coeff_bivEquivZ_le g (k + 1))
  have hM_deg : ∀ i j, (M i j).natDegree ≤ d := by
    intro i j
    dsimp only [M]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hdeg_dG _
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact natDegree_coeff_bivEquivZ_le g _
      · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hM_coeff : ∀ i j, maxCoeff1 (M i j) ≤ d * maxCoeff2 g := by
    intro i j
    dsimp only [M]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hcoeff_dG _
      · rw [maxCoeff1_zero]; exact Nat.zero_le _
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · by_cases hd0 : d = 0
        · have hn0 : n = 0 := by omega
          exact Fin.elim0 (hn0 ▸ j₁)
        · exact le_trans (maxCoeff1_coeff_bivEquivZ_le g _) (Nat.le_mul_of_pos_left _ (by omega))
      · rw [maxCoeff1_zero]; exact Nat.zero_le _
  have hbound := maxCoeff1_det_le M d (d * maxCoeff2 g) hM_deg hM_coeff
  by_cases hC0 : d * maxCoeff2 g = 0
  · rcases mul_eq_zero.mp hC0 with hd0 | hM0
    · have hmn0 : m + n = 0 := by omega
      simp only [hmn0, Nat.factorial_zero, pow_zero, one_mul] at hbound
      simp only [hd0, Nat.mul_zero, Nat.factorial_zero, pow_zero, one_mul]
      exact hbound
    · by_cases hmn0 : m + n = 0
      · simp only [hmn0, Nat.factorial_zero, pow_zero, one_mul] at hbound
        have hg0 : g = 0 := by
          ext e
          have := natAbs_coeff_le_maxCoeff2 g e
          rw [hM0] at this
          have h0 : (g.coeff e).natAbs = 0 := Nat.le_zero.mp this
          exact Int.natAbs_eq_zero.mp h0
        simp [hg0, G, dG, M] at hbound ⊢
        -- `g = 0` has `d = 0`
        have hd0 : d = 0 := by simp [d, hg0]
        simp [hd0, hbound]
      · rw [hM0, Nat.mul_zero, zero_pow hmn0, Nat.mul_zero] at hbound
        exact le_trans hbound (Nat.zero_le _)
  · refine le_trans hbound ?_
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.factorial_le hmn_le) (Nat.pow_le_pow_right (by omega) hmn_le))
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hC0) hmn_le)

private lemma natDegree_sylvester_det_le (G H : ℤ[X][X]) (m n D : ℕ)
    (hG : ∀ k, (G.coeff k).natDegree ≤ D) (hH : ∀ k, (H.coeff k).natDegree ≤ D) :
    (Polynomial.sylvester G H m n).det.natDegree ≤ (m + n) * D := by
  refine natDegree_det_le (Polynomial.sylvester G H m n) D fun i j => ?_
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hH _
    · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _
  | right j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hG _
    · rw [Polynomial.natDegree_zero]; exact Nat.zero_le _

theorem natDegree_singResZ_le (g : IntBivPoly) :
    (singResZ g).natDegree ≤ 2 * g.totalDegree * g.totalDegree := by
  unfold singResZ Polynomial.resultant
  set G := bivEquivZ g
  set dG := Polynomial.derivative G
  have hm_le : G.natDegree ≤ g.totalDegree := by
    rw [natDegree_bivEquivZ]; exact MvPolynomial.degreeOf_le_totalDegree g 0
  have hn_le : dG.natDegree ≤ g.totalDegree := le_trans (Polynomial.natDegree_derivative_le G) (by omega)
  have hG : ∀ k, (G.coeff k).natDegree ≤ g.totalDegree := natDegree_coeff_bivEquivZ_le g
  have hdG : ∀ k, (dG.coeff k).natDegree ≤ g.totalDegree := by
    intro k
    have hdk : dG.coeff k = G.coeff (k + 1) * Polynomial.C ((k + 1 : ℕ) : ℤ) := by
      rw [Polynomial.coeff_derivative, Polynomial.C_eq_natCast]; push_cast; rfl
    rw [hdk]
    exact le_trans (Polynomial.natDegree_mul_C_le _ _) (hG (k + 1))
  refine le_trans (natDegree_sylvester_det_le G dG G.natDegree dG.natDegree g.totalDegree hG hdG) ?_
  exact Nat.mul_le_mul_right g.totalDegree (by omega)

/-! ### 4. Singular integer point height bound and finiteness -/

/-- Integer fibre polynomial `g(X, b) ∈ ℤ[X]`. -/
def fibreZ (g : IntBivPoly) (b : ℤ) : ℤ[X] :=
  (bivEquivZ g).map (Polynomial.evalRingHom b)

lemma fibreZ_eval (g : IntBivPoly) (a b : ℤ) :
    (fibreZ g b).eval a = evalInt g a b :=
  eval_bivEquivZ g a b

lemma natDegree_fibreZ_le (g : IntBivPoly) (b : ℤ) :
    (fibreZ g b).natDegree ≤ g.totalDegree := by
  unfold fibreZ
  refine le_trans Polynomial.natDegree_map_le ?_
  rw [natDegree_bivEquivZ]
  exact MvPolynomial.degreeOf_le_totalDegree g 0

lemma maxCoeff1_fibreZ_le (g : IntBivPoly) (b : ℤ) :
    maxCoeff1 (fibreZ g b) ≤
      (g.totalDegree + 1) * (b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g := by
  unfold maxCoeff1 fibreZ
  rw [Finset.sup_le_iff]
  intro i _
  rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  set p := (bivEquivZ g).coeff i
  have hp_deg : p.natDegree ≤ g.totalDegree := natDegree_coeff_bivEquivZ_le g i
  have hp_coeff : maxCoeff1 p ≤ maxCoeff2 g := maxCoeff1_coeff_bivEquivZ_le g i
  rw [Polynomial.eval_eq_sum_range]
  have hgen : ∀ (s : Finset ℕ) (h : ℕ → ℤ), (∑ k ∈ s, h k).natAbs ≤ ∑ k ∈ s, (h k).natAbs := by
    intro s h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans (hgen _ _) ?_
  have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
      (p.coeff k * b ^ k).natAbs ≤ (b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Int.natAbs_mul, Int.natAbs_pow, mul_comm]
    refine Nat.mul_le_mul ?_ (le_trans (natAbs_coeff_le_maxCoeff1 p k) hp_coeff)
    calc b.natAbs ^ k ≤ (b.natAbs + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ (b.natAbs + 1) ^ g.totalDegree := Nat.pow_le_pow_right (by omega) (by omega)
  calc ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k * b ^ k).natAbs
      ≤ ∑ _k ∈ Finset.range (p.natDegree + 1), ((b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g) :=
        Finset.sum_le_sum hterm
    _ = (p.natDegree + 1) * ((b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ (g.totalDegree + 1) * ((b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = (g.totalDegree + 1) * (b.natAbs + 1) ^ g.totalDegree * maxCoeff2 g := by ring

/-- Explicit coordinate bound for every `X`-critical (hence every singular) integer zero of
a `ℚ`-irreducible `g ∈ ℤ[X, Y]` with `1 ≤ g.degreeOf 0`: either `(0, b)` is a zero of `g`
with bounded `|b|`, or `(a, b)` itself has bounded `|a|` and `|b|`. -/
theorem exists_bounded_intZero_of_singular (g : IntBivPoly)
    (hirr : Irreducible (toQ g)) (hdx : 1 ≤ g.degreeOf 0) {a b : ℤ}
    (h0 : evalInt g a b = 0)
    (h1 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0) :
    let d := g.totalDegree
    let B_y := (2 * d * d + 1) * ((2 * d).factorial * (d + 1) ^ (2 * d) * (d * maxCoeff2 g) ^ (2 * d))
    let B_x := (d + 1) ^ 2 * (B_y + 1) ^ d * maxCoeff2 g
    ∃ x y : ℤ, evalInt g x y = 0 ∧ x.natAbs ≤ B_x ∧ y.natAbs ≤ B_y := by
  intro d B_y B_x
  have hres_ne : singResZ g ≠ 0 := singResZ_ne_zero g hirr hdx
  have hres_ev : (singResZ g).eval b = 0 := singResZ_eval_eq_zero g hdx h0 h1
  have hb_le : b.natAbs ≤ B_y := by
    calc b.natAbs
        ≤ polyL1Norm (singResZ g) := cauchy_int_root_bound (singResZ g) hres_ne b hres_ev
      _ ≤ ((singResZ g).natDegree + 1) * maxCoeff1 (singResZ g) := polyL1Norm_le_mul_maxCoeff1 _
      _ ≤ (2 * d * d + 1) * ((2 * d).factorial * (d + 1) ^ (2 * d) * (d * maxCoeff2 g) ^ (2 * d)) :=
          Nat.mul_le_mul (Nat.add_le_add_right (natDegree_singResZ_le g) 1) (maxCoeff1_singResZ_le g)
  by_cases hfib : fibreZ g b = 0
  · refine ⟨0, b, ?_, Nat.zero_le _, hb_le⟩
    rw [← fibreZ_eval, hfib, Polynomial.eval_zero]
  · refine ⟨a, b, h0, ?_, hb_le⟩
    have ha_ev : (fibreZ g b).eval a = 0 := by rw [fibreZ_eval]; exact h0
    calc a.natAbs
        ≤ polyL1Norm (fibreZ g b) := cauchy_int_root_bound (fibreZ g b) hfib a ha_ev
      _ ≤ ((fibreZ g b).natDegree + 1) * maxCoeff1 (fibreZ g b) := polyL1Norm_le_mul_maxCoeff1 _
      _ ≤ (d + 1) * ((d + 1) * (b.natAbs + 1) ^ d * maxCoeff2 g) :=
          Nat.mul_le_mul (Nat.add_le_add_right (natDegree_fibreZ_le g b) 1) (maxCoeff1_fibreZ_le g b)
      _ ≤ (d + 1) * ((d + 1) * (B_y + 1) ^ d * maxCoeff2 g) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)))
      _ = B_x := by dsimp only [B_x]; ring

/-- Every `ℚ`-irreducible `g ∈ ℤ[X, Y]` with `1 ≤ g.degreeOf 0` and `1 ≤ g.degreeOf 1` has
only finitely many singular integer points. -/
theorem finite_singular_intZeros (g : IntBivPoly)
    (hirr : Irreducible (toQ g)) (hdx : 1 ≤ g.degreeOf 0) :
    { p : ℤ × ℤ | evalInt g p.1 p.2 = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) = 0 }.Finite := by
  have hres_ne : singResZ g ≠ 0 := singResZ_ne_zero g hirr hdx
  -- Every such point has `b ∈ (singResZ g).roots` and `fibreZ g b ≠ 0` (else `Y - b ∣ g`,
  -- impossible if `1 ≤ g.degreeOf 0` and `g` is irreducible).
  have hfib_ne : ∀ b : ℤ, fibreZ g b ≠ 0 := by
    intro b hfib0
    have hdiv : (Polynomial.C (Polynomial.X - Polynomial.C (b : ℚ))) ∣ bivEquivQ (toQ g) := by
      have hroot : ∀ k, ((bivEquivQ (toQ g)).coeff k).eval (b : ℚ) = 0 := by
        intro k
        have h1 : (fibreZ g b).coeff k = 0 := by rw [hfib0, Polynomial.coeff_zero]
        have h2 : ((bivEquivZ g).coeff k).eval b = 0 := by
          simpa [fibreZ, Polynomial.coeff_map] using h1
        have h3 : (bivEquivQ (toQ g)).coeff k =
            ((bivEquivZ g).coeff k).map (Int.castRingHom ℚ) := by
          rw [bivEquivQ_toQ, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
        rw [h3, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        have h4 : ((Polynomial.eval b ((bivEquivZ g).coeff k) : ℤ) : ℚ) = 0 := by exact_mod_cast h2
        rw [Polynomial.eval_eq_sum_range] at h4
        simpa [Int.coe_castRingHom] using h4
      have hdvd_k : ∀ k, (Polynomial.X - Polynomial.C (b : ℚ)) ∣ (bivEquivQ (toQ g)).coeff k :=
        fun k => Polynomial.dvd_iff_isRoot.mpr (hroot k)
      choose q hq using hdvd_k
      refine ⟨∑ k ∈ (bivEquivQ (toQ g)).support, Polynomial.monomial k (q k), ?_⟩
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      by_cases hk : k ∈ (bivEquivQ (toQ g)).support
      · rw [Finset.sum_eq_single k]
        · rw [Polynomial.coeff_monomial, if_pos rfl]; exact hq k
        · intro k' _ hne; rw [Polynomial.coeff_monomial, if_neg hne]
        · intro hnot; exact absurd hk hnot
      · rw [Polynomial.mem_support_iff, not_not] at hk
        have hqk0 : q k = 0 := by
          have := hq k
          rw [hk] at this
          have hne : (Polynomial.X - Polynomial.C (b : ℚ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
          exact (mul_eq_zero.mp this.symm).resolve_left hne
        rw [hk, Finset.sum_eq_zero]
        · rw [mul_zero]
        · intro k' hk'
          rw [Polynomial.coeff_monomial, if_neg (by intro h; subst h; exact (Polynomial.mem_support_iff.mp hk') hk)]
    have hGirr : Irreducible (bivEquivQ (toQ g)) :=
      (MulEquiv.irreducible_iff bivEquivQ.toMulEquiv).mpr hirr
    obtain ⟨Q, hQ⟩ := hdiv
    rcases hGirr.isUnit_or_isUnit hQ with hu | hu
    · have h1 := Polynomial.isUnit_C.mp hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      omega
    · have hQdeg : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hGdeg : (bivEquivQ (toQ g)).natDegree = 0 := by
        rw [hQ, Polynomial.natDegree_C_mul (Polynomial.X_sub_C_ne_zero _), hQdeg]
      rw [natDegree_bivEquivQ, degreeOf_toQ] at hGdeg
      omega
  set d := g.totalDegree
  set B_y := (2 * d * d + 1) * ((2 * d).factorial * (d + 1) ^ (2 * d) * (d * maxCoeff2 g) ^ (2 * d))
  set B_x := (d + 1) ^ 2 * (B_y + 1) ^ d * maxCoeff2 g
  have hsub : { p : ℤ × ℤ | evalInt g p.1 p.2 = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) = 0 } ⊆
      (Set.Icc (-(B_x : ℤ)) (B_x : ℤ)) ×ˢ (Set.Icc (-(B_y : ℤ)) (B_y : ℤ)) := by
    rintro ⟨a, b⟩ ⟨h0, h1, _⟩
    have hres_ev : (singResZ g).eval b = 0 := singResZ_eval_eq_zero g hdx h0 h1
    have hb_le : b.natAbs ≤ B_y := by
      calc b.natAbs
          ≤ polyL1Norm (singResZ g) := cauchy_int_root_bound (singResZ g) hres_ne b hres_ev
        _ ≤ ((singResZ g).natDegree + 1) * maxCoeff1 (singResZ g) := polyL1Norm_le_mul_maxCoeff1 _
        _ ≤ B_y := Nat.mul_le_mul (Nat.add_le_add_right (natDegree_singResZ_le g) 1) (maxCoeff1_singResZ_le g)
    have ha_le : a.natAbs ≤ B_x := by
      have ha_ev : (fibreZ g b).eval a = 0 := by rw [fibreZ_eval]; exact h0
      calc a.natAbs
          ≤ polyL1Norm (fibreZ g b) := cauchy_int_root_bound (fibreZ g b) (hfib_ne b) a ha_ev
        _ ≤ ((fibreZ g b).natDegree + 1) * maxCoeff1 (fibreZ g b) := polyL1Norm_le_mul_maxCoeff1 _
        _ ≤ (d + 1) * ((d + 1) * (b.natAbs + 1) ^ d * maxCoeff2 g) :=
            Nat.mul_le_mul (Nat.add_le_add_right (natDegree_fibreZ_le g b) 1) (maxCoeff1_fibreZ_le g b)
        _ ≤ (d + 1) * ((d + 1) * (B_y + 1) ^ d * maxCoeff2 g) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)))
        _ = B_x := by dsimp only [B_x]; ring
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset hsub

/-- If `g ∈ ℤ[X, Y]` is `ℚ`-irreducible with `1 ≤ g.degreeOf 0` and has infinitely many
integer zeros, then `g` has a nonsingular integer point and is therefore absolutely irreducible. -/
theorem exists_nonsingular_intZero_of_infinite (g : IntBivPoly)
    (hirr : Irreducible (toQ g)) (hdx : 1 ≤ g.degreeOf 0)
    (hinf : HasInfinitelyManyIntZeros g) :
    (∃ a b : ℤ, evalInt g a b = 0 ∧
      (MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) ≠ 0 ∨
       MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) ≠ 0)) ∧
    IsAbsIrreducible g := by
  have hfin := finite_singular_intZeros g hirr hdx
  have hdiff : (IntZeros g \ { p : ℤ × ℤ | evalInt g p.1 p.2 = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 ∧
        MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) = 0 }).Nonempty :=
    (hinf.diff hfin).nonempty
  obtain ⟨⟨a, b⟩, hmem, hnot⟩ := hdiff
  have hns : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) ≠ 0 ∨
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot ⟨hmem, h.1, h.2⟩
  have hP : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = 0 := by
    rw [eval_toQ_pair, hmem, Int.cast_zero]
  exact ⟨⟨a, b, hmem, hns⟩, isAbsIrreducible_of_nonsingular_rat_point g hirr a b hP hns⟩

/-! ### 5. Univariate factor case (`g.degreeOf 0 = 0 ∨ g.degreeOf 1 = 0`) -/

/-- If `g ∈ ℤ[X, Y]` is nonzero, `g.degreeOf 0 = 0`, and `evalInt g a b = 0`, then `b` has
bounded absolute value and `g(t, b) = 0` for all `t : ℤ` (a horizontal integer line). -/
theorem exists_horizontal_line_of_degreeOf_zero (g : IntBivPoly) (hg : g ≠ 0)
    (hdx : g.degreeOf 0 = 0) {a b : ℤ} (h0 : evalInt g a b = 0) :
    b.natAbs ≤ (g.totalDegree + 1) * maxCoeff2 g ∧ ∀ t : ℤ, evalInt g t b = 0 := by
  have hdeg0 : (bivEquivZ g).natDegree = 0 := by rw [natDegree_bivEquivZ, hdx]
  set p : ℤ[X] := (bivEquivZ g).coeff 0
  have hgEq : bivEquivZ g = Polynomial.C p := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hg
    apply bivEquivZ.injective
    rw [hgEq, hp0, map_zero, map_zero]
  have heval_t : ∀ t : ℤ, evalInt g t b = p.eval b := by
    intro t
    rw [← eval_bivEquivZ, hgEq, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
  have hpb : p.eval b = 0 := by rw [← heval_t a]; exact h0
  refine ⟨?_, fun t => by rw [heval_t t, hpb]⟩
  calc b.natAbs
      ≤ polyL1Norm p := cauchy_int_root_bound p hp_ne b hpb
    _ ≤ (p.natDegree + 1) * maxCoeff1 p := polyL1Norm_le_mul_maxCoeff1 p
    _ ≤ (g.totalDegree + 1) * maxCoeff2 g :=
        Nat.mul_le_mul (Nat.add_le_add_right (natDegree_coeff_bivEquivZ_le g 0) 1)
          (maxCoeff1_coeff_bivEquivZ_le g 0)

/-- Swap of variables `(X, Y) ↦ (Y, X)` on `IntBivPoly`. -/
def swapXY : IntBivPoly ≃ₐ[ℤ] IntBivPoly :=
  MvPolynomial.renameEquiv ℤ (Equiv.swap (0 : Fin 2) 1)

lemma evalInt_swapXY (g : IntBivPoly) (x y : ℤ) :
    evalInt (swapXY g) x y = evalInt g y x := by
  unfold evalInt swapXY
  rw [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  have hfun : (![x, y] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![y, x] := by
    ext i; fin_cases i <;> rfl
  rw [hfun]

lemma totalDegree_swapXY (g : IntBivPoly) :
    (swapXY g).totalDegree = g.totalDegree := by
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le _ _
  · have h := MvPolynomial.totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (swapXY g)
    have hinv : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (swapXY g) = g := by
      unfold swapXY
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
      have : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
        ext i; simp
      rw [this, MvPolynomial.rename_id, AlgHom.id_apply]
    rwa [hinv] at h

lemma maxCoeff2_swapXY (g : IntBivPoly) :
    maxCoeff2 (swapXY g) ≤ maxCoeff2 g := by
  unfold maxCoeff2
  rw [Finset.sup_le_iff]
  intro e _
  set e' : Fin 2 →₀ ℕ := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e
  have he : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e' = e := by
    dsimp only [e']
    rw [← Finsupp.mapDomain_comp]
    have : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
      ext i; simp
    rw [this, Finsupp.mapDomain_id]
  have hc : (swapXY g).coeff e = g.coeff e' := by
    unfold swapXY
    rw [← he, MvPolynomial.renameEquiv_apply,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]
  rw [hc]
  exact natAbs_coeff_le_maxCoeff2 g e'

lemma coeff_swapXY (g : IntBivPoly) (e : Fin 2 →₀ ℕ) :
    (swapXY g).coeff e = g.coeff (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) := by
  set e' : Fin 2 →₀ ℕ := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e
  have he : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e' = e := by
    dsimp only [e']
    rw [← Finsupp.mapDomain_comp]
    have : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by
      ext i; simp
    rw [this, Finsupp.mapDomain_id]
  unfold swapXY
  rw [← he, MvPolynomial.renameEquiv_apply,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

lemma degreeOf_swapXY_zero (g : IntBivPoly) :
    (swapXY g).degreeOf 0 = g.degreeOf 1 := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro e he
    set e' := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e
    have he' : e' ∈ g.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rwa [coeff_swapXY] at he
    have hval : e 0 = e' 1 := by
      dsimp only [e']
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    rw [hval]
    exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 1) he'
  · rw [Finset.sup_le_iff]
    intro e he
    set e' := Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e
    have he' : e' ∈ (swapXY g).support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [coeff_swapXY]
      have hinv : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e' = e := by
        dsimp only [e']; rw [← Finsupp.mapDomain_comp]
        have : (⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = id := by ext i; simp
        rw [this, Finsupp.mapDomain_id]
      rwa [hinv]
    have hval : e 1 = e' 0 := by
      dsimp only [e']
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    rw [hval]
    exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0) he'

/-- If `g ∈ ℤ[X, Y]` is nonzero, `g.degreeOf 1 = 0`, and `evalInt g a b = 0`, then `a` has
bounded absolute value and `g(a, t) = 0` for all `t : ℤ` (a vertical integer line). -/
theorem exists_vertical_line_of_degreeOf_zero (g : IntBivPoly) (hg : g ≠ 0)
    (hdy : g.degreeOf 1 = 0) {a b : ℤ} (h0 : evalInt g a b = 0) :
    a.natAbs ≤ (g.totalDegree + 1) * maxCoeff2 g ∧ ∀ t : ℤ, evalInt g a t = 0 := by
  have hsg_ne : swapXY g ≠ 0 := by
    intro h; apply hg; exact swapXY.injective (by rw [h, map_zero])
  have hsdx : (swapXY g).degreeOf 0 = 0 := by rw [degreeOf_swapXY_zero, hdy]
  have hs0 : evalInt (swapXY g) b a = 0 := by rw [evalInt_swapXY]; exact h0
  obtain ⟨ha_le, hline⟩ := exists_horizontal_line_of_degreeOf_zero (swapXY g) hsg_ne hsdx hs0
  refine ⟨?_, fun t => by have := hline t; rwa [evalInt_swapXY] at this⟩
  rw [totalDegree_swapXY] at ha_le
  exact le_trans ha_le (Nat.mul_le_mul_left _ (maxCoeff2_swapXY g))

end Smale5
