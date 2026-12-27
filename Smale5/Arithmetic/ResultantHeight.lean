/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.SiegelsLemma
import Smale5.Arithmetic.FactorHeightBound

/-! # Heights of determinants and resultants

Entry bounds give determinant and resultant bounds. Integer kernel estimates provide
small solutions of the associated homogeneous systems.
-/

namespace Smale5

open Polynomial Matrix

/-! ### 0. Local `Int.natAbs` sum/product helpers -/

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

/-! ### 1. `maxCoeff1` arithmetic helpers on `ℤ[X]` -/

private lemma maxCoeff1_zero : maxCoeff1 0 = 0 := by
  simp [maxCoeff1]

private lemma maxCoeff1_le_iff (p : ℤ[X]) (H : ℕ) :
    maxCoeff1 p ≤ H ↔ ∀ k, (p.coeff k).natAbs ≤ H := by
  constructor
  · intro h k
    exact le_trans (natAbs_coeff_le_maxCoeff1 p k) h
  · intro h
    unfold maxCoeff1
    exact Finset.sup_le fun k _ => h k

private lemma maxCoeff1_neg (p : ℤ[X]) : maxCoeff1 (-p) = maxCoeff1 p := by
  apply le_antisymm
  · rw [maxCoeff1_le_iff]
    intro k
    simpa [Polynomial.coeff_neg] using natAbs_coeff_le_maxCoeff1 p k
  · rw [maxCoeff1_le_iff]
    intro k
    have := natAbs_coeff_le_maxCoeff1 (-p) k
    simpa [Polynomial.coeff_neg] using this

private lemma maxCoeff1_add_le (p q : ℤ[X]) : maxCoeff1 (p + q) ≤ maxCoeff1 p + maxCoeff1 q := by
  rw [maxCoeff1_le_iff]
  intro k
  rw [Polynomial.coeff_add]
  exact le_trans (Int.natAbs_add_le _ _)
    (Nat.add_le_add (natAbs_coeff_le_maxCoeff1 p k) (natAbs_coeff_le_maxCoeff1 q k))

private lemma maxCoeff1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    maxCoeff1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, maxCoeff1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [maxCoeff1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (maxCoeff1_add_le _ _) (Nat.add_le_add_left ih _)

private lemma maxCoeff1_zsmul_le (c : ℤ) (p : ℤ[X]) :
    maxCoeff1 (c • p) ≤ c.natAbs * maxCoeff1 p := by
  rw [maxCoeff1_le_iff]
  intro k
  rw [Polynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (natAbs_coeff_le_maxCoeff1 p k)

private lemma maxCoeff1_mul_le (p q : ℤ[X]) :
    maxCoeff1 (p * q) ≤ (p.natDegree + 1) * maxCoeff1 p * maxCoeff1 q := by
  rw [maxCoeff1_le_iff]
  intro k
  rw [Polynomial.coeff_mul]
  have hsub : (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree) ⊆
      (Finset.range (p.natDegree + 1)).image (fun i => (i, k - i)) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rw [Finset.mem_image]
    refine ⟨x.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2), ?_⟩
    ext
    · rfl
    · dsimp; omega
  have hsum_eq : ∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2 =
      ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
        p.coeff x.1 * q.coeff x.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x _ hxnot
    have hgt : p.natDegree < x.1 := by
      simp only [Finset.mem_filter, not_and, not_le] at hxnot
      exact hxnot ‹_›
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [hsum_eq]
  calc
    (∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
        p.coeff x.1 * q.coeff x.2).natAbs
      ≤ ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
          (p.coeff x.1 * q.coeff x.2).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree),
          (maxCoeff1 p * maxCoeff1 q) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (natAbs_coeff_le_maxCoeff1 p x.1) (natAbs_coeff_le_maxCoeff1 q x.2)
    _ = ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).card *
          (maxCoeff1 p * maxCoeff1 q) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (p.natDegree + 1) * (maxCoeff1 p * maxCoeff1 q) := by
        refine Nat.mul_le_mul_right _ ?_
        calc
          ((Finset.antidiagonal k).filter (fun x => x.1 ≤ p.natDegree)).card
            ≤ ((Finset.range (p.natDegree + 1)).image (fun i => (i, k - i))).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (p.natDegree + 1)).card := Finset.card_image_le
          _ = p.natDegree + 1 := Finset.card_range _
    _ = (p.natDegree + 1) * maxCoeff1 p * maxCoeff1 q := by ring

private lemma maxCoeff1_one : maxCoeff1 1 = 1 := by
  apply le_antisymm
  · rw [maxCoeff1_le_iff]
    intro k
    rcases k with _ | k <;> simp [Polynomial.coeff_one]
  · simpa using natAbs_coeff_le_maxCoeff1 1 0

private lemma maxCoeff1_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (D : ℕ) (H : ι → ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ D) (hH : ∀ i ∈ s, maxCoeff1 (f i) ≤ H i) :
    maxCoeff1 (∏ i ∈ s, f i) ≤ (D + 1) ^ s.card * ∏ i ∈ s, H i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [maxCoeff1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hda : (f a).natDegree ≤ D := hdeg a (Finset.mem_insert_self a s)
    have hHa : maxCoeff1 (f a) ≤ H a := hH a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hH i (Finset.mem_insert_of_mem hi))
    calc
      maxCoeff1 (f a * ∏ i ∈ s, f i)
        ≤ ((f a).natDegree + 1) * maxCoeff1 (f a) * maxCoeff1 (∏ i ∈ s, f i) :=
          maxCoeff1_mul_le _ _
      _ ≤ (D + 1) * H a * ((D + 1) ^ s.card * ∏ i ∈ s, H i) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hda 1) hHa) ih'
      _ = (D + 1) ^ (s.card + 1) * (H a * ∏ i ∈ s, H i) := by
          rw [pow_succ]; ring

private lemma natDegree_prod_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (D : ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ D) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hda : (f a).natDegree ≤ D := hdeg a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
    calc
      (f a * ∏ i ∈ s, f i).natDegree
        ≤ (f a).natDegree + (∏ i ∈ s, f i).natDegree := Polynomial.natDegree_mul_le
      _ ≤ D + s.card * D := Nat.add_le_add hda ih'
      _ = (s.card + 1) * D := by ring

/-! ### 2. Leibniz determinant bounds over `ℤ` and `ℤ[X]` -/

/-- Leibniz bound on the determinant of an `N × N` integer matrix whose entries satisfy
`|(M i j)| ≤ H j` (column-wise height bound). -/
theorem natAbs_det_le_factorial_mul_prod {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (H : Fin N → ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ H j) :
    M.det.natAbs ≤ N.factorial * ∏ j : Fin N, H j := by
  rw [Matrix.det_apply]
  calc
    (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i).natAbs := natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∏ j : Fin N, H j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [smul_eq_mul, Int.natAbs_mul]
        have hsign : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, natAbs_prod]
        exact Finset.prod_le_prod fun j _ => hM (σ j) j
    _ = (Finset.univ : Finset (Equiv.Perm (Fin N))).card * ∏ j : Fin N, H j := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = N.factorial * ∏ j : Fin N, H j := by
        simp [Fintype.card_perm]

/-- Uniform Leibniz bound on the determinant of an `N × N` integer matrix with entries bounded
by `H`. -/
theorem natAbs_det_le_factorial_mul_pow {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) (H : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ H) :
    M.det.natAbs ≤ N.factorial * H ^ N := by
  simpa using natAbs_det_le_factorial_mul_prod M (fun _ => H) hM

/-- Degree bound for the determinant of an `N × N` matrix over `ℤ[X]` whose entries have
`natDegree ≤ D`. -/
theorem natDegree_det_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ[X]) (D : ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ N * D := by
  rw [Matrix.det_apply]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsign : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i).natDegree ≤
      (∏ i : Fin N, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp [h]
  refine le_trans hsign ?_
  simpa using natDegree_prod_le_card_mul Finset.univ (fun i : Fin N => M (σ i) i) D
    (fun i _ => hdeg (σ i) i)

/-- Column-wise coefficient height bound for the determinant of an `N × N` matrix over `ℤ[X]`. -/
theorem maxCoeff1_det_le_prod {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ[X]) (D : ℕ) (H : Fin N → ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ D)
    (hH : ∀ i j, maxCoeff1 (M i j) ≤ H j) :
    maxCoeff1 M.det ≤ N.factorial * (D + 1) ^ N * ∏ j : Fin N, H j := by
  rw [Matrix.det_apply]
  calc
    maxCoeff1 (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin N),
          maxCoeff1 ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i) := maxCoeff1_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), ((D + 1) ^ N * ∏ j : Fin N, H j) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : maxCoeff1 ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i) =
            maxCoeff1 (∏ i : Fin N, M (σ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
          · simp [h]
          · simp [h, maxCoeff1_neg]
        rw [hsign]
        simpa using maxCoeff1_prod_le Finset.univ (fun i : Fin N => M (σ i) i) D H
          (fun i _ => hdeg (σ i) i) (fun i _ => hH (σ i) i)
    _ = (Finset.univ : Finset (Equiv.Perm (Fin N))).card * ((D + 1) ^ N * ∏ j : Fin N, H j) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = N.factorial * (D + 1) ^ N * ∏ j : Fin N, H j := by
        simp [Fintype.card_perm, mul_assoc]

/-- Uniform coefficient height bound for the determinant of an `N × N` matrix over `ℤ[X]`. -/
theorem maxCoeff1_det_le_uniform {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ[X]) (D H : ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ D) (hH : ∀ i j, maxCoeff1 (M i j) ≤ H) :
    maxCoeff1 M.det ≤ N.factorial * (D + 1) ^ N * H ^ N := by
  simpa using maxCoeff1_det_le_prod M D (fun _ => H) hdeg hH

/-! ### 3. Univariate and bivariate Sylvester resultant bounds -/

private lemma prod_addCases_const {m n : ℕ} (a b : ℕ) :
    (∏ j : Fin (m + n), j.addCases (fun _ => a) (fun _ => b)) = a ^ m * b ^ n := by
  rw [Fin.prod_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Explicit coefficient bound for the univariate integer resultant `resultant f g m n`. -/
theorem natAbs_resultant_le (f g : ℤ[X]) (m n Hf Hg : ℕ)
    (hf : maxCoeff1 f ≤ Hf) (hg : maxCoeff1 g ≤ Hg) :
    (Polynomial.resultant f g m n).natAbs ≤ (m + n).factorial * (Hg ^ m * Hf ^ n) := by
  rw [Polynomial.resultant]
  let H : Fin (m + n) → ℕ := fun j => j.addCases (fun _ => Hg) (fun _ => Hf)
  have hbound : ∀ i j : Fin (m + n), (Polynomial.sylvester f g m n i j).natAbs ≤ H j := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, H]
      split_ifs
      · exact le_trans (natAbs_coeff_le_maxCoeff1 g _) hg
      · simp
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, H]
      split_ifs
      · exact le_trans (natAbs_coeff_le_maxCoeff1 f _) hf
      · simp
  have hdet := natAbs_det_le_factorial_mul_prod (Polynomial.sylvester f g m n) H hbound
  simpa [H, prod_addCases_const] using hdet

/-- Degree bound for the bivariate resultant `resultant F G m n : ℤ[X]` where `F, G : ℤ[X][X]`
have inner `X`-degrees bounded by `D`. -/
theorem natDegree_bivResultant_le (F G : ℤ[X][X]) (m n D : ℕ)
    (hFdeg : ∀ k, (F.coeff k).natDegree ≤ D)
    (hGdeg : ∀ k, (G.coeff k).natDegree ≤ D) :
    (Polynomial.resultant F G m n).natDegree ≤ (m + n) * D := by
  rw [Polynomial.resultant]
  refine natDegree_det_le (Polynomial.sylvester F G m n) D ?_
  intro i j
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hGdeg _
    · simp
  | right j₁ =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hFdeg _
    · simp

/-- Coefficient height bound for the bivariate resultant `resultant F G m n : ℤ[X]` where
`F, G : ℤ[X][X]` have inner `X`-degrees bounded by `D` and inner heights bounded by `Hf, Hg`. -/
theorem maxCoeff1_bivResultant_le (F G : ℤ[X][X]) (m n D Hf Hg : ℕ)
    (hFdeg : ∀ k, (F.coeff k).natDegree ≤ D)
    (hGdeg : ∀ k, (G.coeff k).natDegree ≤ D)
    (hFH : ∀ k, maxCoeff1 (F.coeff k) ≤ Hf)
    (hGH : ∀ k, maxCoeff1 (G.coeff k) ≤ Hg) :
    maxCoeff1 (Polynomial.resultant F G m n) ≤
      (m + n).factorial * (D + 1) ^ (m + n) * (Hg ^ m * Hf ^ n) := by
  rw [Polynomial.resultant]
  let H : Fin (m + n) → ℕ := fun j => j.addCases (fun _ => Hg) (fun _ => Hf)
  have hdeg : ∀ i j : Fin (m + n), (Polynomial.sylvester F G m n i j).natDegree ≤ D := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hGdeg _
      · simp
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hFdeg _
      · simp
  have hH : ∀ i j : Fin (m + n), maxCoeff1 (Polynomial.sylvester F G m n i j) ≤ H j := by
    intro i j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, H]
      split_ifs
      · exact hGH _
      · simp [maxCoeff1_zero]
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, H]
      split_ifs
      · exact hFH _
      · simp [maxCoeff1_zero]
  have hdet := maxCoeff1_det_le_prod (Polynomial.sylvester F G m n) D H hdeg hH
  simpa [H, prod_addCases_const] using hdet

/-- Elimination property: if `F, G : R[X][X]` vanish simultaneously at `(x₀, y₀) ∈ R × R`,
then their resultant `resultant F G m n : R[X]` vanishes at `x₀`. -/
theorem bivResultant_eval_eq_zero_of_common_root {R : Type*} [CommRing R]
    (F G : R[X][X]) (m n : ℕ) (hF : F.natDegree ≤ m) (hG : G.natDegree ≤ n)
    (hmn : m ≠ 0 ∨ n ≠ 0) (x₀ y₀ : R)
    (hFx : (F.map (Polynomial.evalRingHom x₀)).eval y₀ = 0)
    (hGx : (G.map (Polynomial.evalRingHom x₀)).eval y₀ = 0) :
    (Polynomial.resultant F G m n).eval x₀ = 0 := by
  obtain ⟨P, Q, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G hF hG hmn
  have hmap := congrArg (fun H => (H.map (Polynomial.evalRingHom x₀)).eval y₀) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom, hFx, hGx, zero_mul,
    add_zero] at hmap
  exact hmap.symm

/-- Combined elimination + factor height bound: any nonzero factor `p : ℤ[X]` dividing a nonzero
bivariate resultant `R = resultant F G m n` has coefficients explicitly bounded in terms of
`m, n, D, Hf, Hg`. -/
theorem bivResultant_factor_coeff_bound (F G : ℤ[X][X]) (m n D Hf Hg : ℕ)
    (hFdeg : ∀ k, (F.coeff k).natDegree ≤ D)
    (hGdeg : ∀ k, (G.coeff k).natDegree ≤ D)
    (hFH : ∀ k, maxCoeff1 (F.coeff k) ≤ Hf)
    (hGH : ∀ k, maxCoeff1 (G.coeff k) ≤ Hg)
    {p : ℤ[X]} (hdvd : p ∣ Polynomial.resultant F G m n)
    (hp : p ≠ 0) (hR : Polynomial.resultant F G m n ≠ 0) (k : ℕ) :
    (p.coeff k).natAbs ≤
      ((m + n) * D + 1) ^ 2 * (2 * ((m + n) * D) + 2) ^ (2 * ((m + n) * D)) *
        ((m + n).factorial * (D + 1) ^ (m + n) * (Hg ^ m * Hf ^ n)) := by
  set R := Polynomial.resultant F G m n
  have hdegR : R.natDegree ≤ (m + n) * D := natDegree_bivResultant_le F G m n D hFdeg hGdeg
  have hHR : maxCoeff1 R ≤ (m + n).factorial * (D + 1) ^ (m + n) * (Hg ^ m * Hf ^ n) :=
    maxCoeff1_bivResultant_le F G m n D Hf Hg hFdeg hGdeg hFH hGH
  have hfac := univariate_factor_coeff_bound hdvd hp hR k
  have h1 : (R.natDegree + 1) ^ 2 ≤ ((m + n) * D + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hdegR 1) 2
  have h2 : (2 * R.natDegree + 2) ^ (2 * R.natDegree) ≤
      (2 * ((m + n) * D) + 2) ^ (2 * ((m + n) * D)) := by
    calc
      (2 * R.natDegree + 2) ^ (2 * R.natDegree)
        ≤ (2 * ((m + n) * D) + 2) ^ (2 * R.natDegree) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * ((m + n) * D) + 2) ^ (2 * ((m + n) * D)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
  exact le_trans hfac (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hHR)

/-! ### 4. Effective Siegel's Lemma in clean `ℕ`/`ℤ` arithmetic -/

/-- Effective Siegel's Lemma in integer power form: any `m × n` integer matrix `A` with
`0 < m < n` and entries bounded by `H` has a nonzero integer kernel vector `t` satisfying
`|(t j)| ^ (n - m) ≤ (n * max 1 H) ^ m` for every `j`. -/
theorem siegel_int_kernel_pow_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (H : ℕ)
    (hm : 0 < m) (hmn : m < n) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    ∃ t : Fin n → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j : Fin n, (t j).natAbs ^ (n - m) ≤ (n * max 1 H) ^ m := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℤ) := Matrix.seminormedAddCommGroup
  have hcard_lt : Fintype.card (Fin m) < Fintype.card (Fin n) := by simpa using hmn
  have hcard_pos : 0 < Fintype.card (Fin m) := by simpa using hm
  obtain ⟨t, ht0, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hcard_lt hcard_pos
  refine ⟨t, ht0, hAt, fun j => ?_⟩
  have hAnorm : ‖A‖ ≤ (H : ℝ) := by
    rw [Matrix.norm_le_iff (Nat.cast_nonneg H)]
    intro i j
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hA i j
  have hmax : max 1 ‖A‖ ≤ ((max 1 H : ℕ) : ℝ) := by
    rw [max_le_iff]
    constructor
    · exact_mod_cast le_max_left 1 H
    · exact le_trans hAnorm (by exact_mod_cast le_max_right 1 H)
  have hbase_nn : (0 : ℝ) ≤ (n : ℝ) * max 1 ‖A‖ := by positivity
  have hbase_le : (n : ℝ) * max 1 ‖A‖ ≤ ((n * max 1 H : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n)
  have hsub_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hexp_nn : (0 : ℝ) ≤ (m : ℝ) / ((n : ℝ) - (m : ℝ)) :=
    div_nonneg (Nat.cast_nonneg m) hsub_pos.le
  have ht_j : ((t j).natAbs : ℝ) ≤ ((n * max 1 H : ℕ) : ℝ) ^ ((m : ℝ) / ((n : ℝ) - (m : ℝ))) := by
    have hj1 : ‖t j‖ ≤ ‖t‖ := norm_le_pi_norm t j
    have hj2 : ((t j).natAbs : ℝ) = ‖t j‖ := by
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hj2]
    refine le_trans hj1 (le_trans ?_ (Real.rpow_le_rpow hbase_nn hbase_le hexp_nn))
    simpa [Fintype.card_fin] using hnorm
  have hpow_r : (((t j).natAbs ^ (n - m) : ℕ) : ℝ) ≤ (((n * max 1 H) ^ m : ℕ) : ℝ) := by
    have hnm_cast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn.le
    calc
      (((t j).natAbs ^ (n - m) : ℕ) : ℝ)
        = ((t j).natAbs : ℝ) ^ ((n - m : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (((n * max 1 H : ℕ) : ℝ) ^ ((m : ℝ) / ((n : ℝ) - (m : ℝ)))) ^ ((n - m : ℕ) : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) ht_j (Nat.cast_nonneg _)
      _ = ((n * max 1 H : ℕ) : ℝ) ^ (((m : ℝ) / ((n : ℝ) - (m : ℝ))) * ((n : ℝ) - (m : ℝ))) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), hnm_cast]
      _ = ((n * max 1 H : ℕ) : ℝ) ^ (m : ℝ) := by
          rw [div_mul_cancel₀ _ hsub_pos.ne']
      _ = (((n * max 1 H) ^ m : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow]
  exact_mod_cast hpow_r

/-- Simplified Siegel's Lemma integer bound: `|(t j)| ≤ (n * max 1 H) ^ m`. -/
theorem siegel_int_kernel_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (H : ℕ)
    (hm : 0 < m) (hmn : m < n) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    ∃ t : Fin n → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ∀ j : Fin n, (t j).natAbs ≤ (n * max 1 H) ^ m := by
  obtain ⟨t, ht0, hAt, hpow⟩ := siegel_int_kernel_pow_bound A H hm hmn hA
  refine ⟨t, ht0, hAt, fun j => ?_⟩
  have hle : (t j).natAbs ≤ (t j).natAbs ^ (n - m) := by
    rcases Nat.eq_zero_or_pos (t j).natAbs with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exact Nat.le_self_pow (by omega) _
  exact le_trans hle (hpow j)

end Smale5
