/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.HenselTailBound

/-! # Singular roots and discriminant order

The discriminant order restricts the multiplicity of a singular residue root. This gives
the initial coefficient bound in the singular case of order two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

private abbrev QbarSing := AlgebraicClosure ℚ

/-! ### 1. Exact Product Discriminant Formula Over Any Commutative Ring -/

/-- Helper: adjust the second degree parameter of `resultant f g m _` for monic `f`. -/
private lemma resultant_monic_right_deg {R : Type*} [CommRing R] {f g : R[X]} {m n₁ n₂ : ℕ}
    (hf : f.Monic) (hfm : f.natDegree = m) (h1 : g.natDegree ≤ n₁) (h2 : n₁ ≤ n₂) :
    f.resultant g m n₂ = f.resultant g m n₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Polynomial.resultant_add_right_deg f g m n₁ k h1]
  have hfc : f.coeff m = 1 := by rw [← hfm]; exact hf.leadingCoeff
  rw [hfc, one_pow, one_mul]

/-- **Exact Product Discriminant Formula**:
For any monic polynomials `F, H : R[X]` over a commutative ring `R` of degrees `m` and `n`
with `1 ≤ m`,
`Res(F * H, (F * H)', m + n, m + n - 1) = (-1)^(m * n) * Res(F, F', m, m - 1) * Res(H, H', n, n - 1) * Res(F, H, m, n)^2`. -/
theorem resultant_mul_deriv {R : Type*} [CommRing R] {F H : R[X]} {m n : ℕ}
    (hm1 : 1 ≤ m) (hFm : F.Monic) (hHm : H.Monic)
    (hFd : F.natDegree = m) (hHd : H.natDegree = n) :
    (F * H).resultant (F * H).derivative (m + n) (m + n - 1) =
      (-1 : R) ^ (m * n) *
        F.resultant F.derivative m (m - 1) *
        H.resultant H.derivative n (n - 1) *
        (F.resultant H m n) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hH1 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHm hHd
    subst hH1
    have hres_F1 : F.resultant 1 m 0 = 1 := by simp
    have hres_10 : (1 : R[X]).resultant (1 : R[X]).derivative 0 0 = 1 := by simp
    rw [mul_one]
    simp [hres_F1, hres_10]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hderiv_mul : (F * H).derivative = F.derivative * H + F * H.derivative :=
      Polynomial.derivative_mul
    have hdeg_FH' : (F * H).derivative.natDegree ≤ m + n - 1 := by
      have h1 : (F * H).natDegree = m + n := by
        rw [hFm.natDegree_mul hHm, hFd, hHd]
      exact le_trans (Polynomial.natDegree_derivative_le _) (by omega)
    rw [← hFd, ← hHd]
    have hleft := Polynomial.resultant_mul_left F H (F * H).derivative (m + n - 1) (by omega)
    rw [hFd, hHd] at hleft ⊢
    rw [hleft, hderiv_mul]
    have hF'_deg : F.derivative.natDegree ≤ m - 1 := by
      rw [← hFd]; exact Polynomial.natDegree_derivative_le F
    have hH'_deg : H.derivative.natDegree ≤ n - 1 := by
      rw [← hHd]; exact Polynomial.natDegree_derivative_le H
    have h1 : F.resultant (F.derivative * H + F * H.derivative) m (m + n - 1) =
        F.resultant F.derivative m (m - 1) * F.resultant H m n := by
      rw [Polynomial.resultant_add_mul_right F (F.derivative * H) H.derivative m (m + n - 1)
        (by omega) (le_of_eq hFd)]
      have hdeg_prod : (F.derivative * H).natDegree ≤ F.derivative.natDegree + H.natDegree :=
        Polynomial.natDegree_mul_le
      rw [resultant_monic_right_deg hFm hFd hdeg_prod (by omega : F.derivative.natDegree + H.natDegree ≤ m + n - 1)]
      rw [Polynomial.resultant_mul_right F F.derivative H m (le_of_eq hFd)]
      rw [resultant_monic_right_deg hFm hFd (le_refl _) hF'_deg, hHd]
    have h2 : H.resultant (F.derivative * H + F * H.derivative) n (m + n - 1) =
        (-1 : R) ^ (m * n) * F.resultant H m n * H.resultant H.derivative n (n - 1) := by
      rw [add_comm, mul_comm F.derivative H]
      rw [Polynomial.resultant_add_mul_right H (F * H.derivative) F.derivative n (m + n - 1)
        (by omega) (le_of_eq hHd)]
      have hdeg_prod : (F * H.derivative).natDegree ≤ F.natDegree + H.derivative.natDegree :=
        Polynomial.natDegree_mul_le
      rw [resultant_monic_right_deg hHm hHd hdeg_prod (by omega : F.natDegree + H.derivative.natDegree ≤ m + n - 1)]
      rw [Polynomial.resultant_mul_right H F H.derivative n (le_of_eq hHd)]
      rw [resultant_monic_right_deg hHm hHd (le_refl _) hH'_deg, hFd]
      rw [Polynomial.resultant_comm H F n m, mul_comm n m]
    rw [h1, h2]
    ring

/-! ### 2. Triple-Root Singularity Obstruction (`X^3 ∣ Δ`) for All `d ≥ 3` -/

/-- **Triple-Root Singularity Obstruction**:
For any `d ≥ 3` and `G : Polynomial (Polynomial K)` with `G.natDegree ≤ d`,
`X^2 ∣ G.coeff 0`, `X ∣ G.coeff 1`, and `X ∣ G.coeff 2`, we have
`X^3 ∣ G.resultant G.derivative d (d - 1)`. -/
theorem X_cube_dvd_resultant_of_triple {K : Type*} [Field K]
    {d : ℕ} {G : Polynomial (Polynomial K)}
    (hd : 3 ≤ d) (_hGdeg : G.natDegree ≤ d)
    (h0 : (Polynomial.X : Polynomial K) ^ 2 ∣ G.coeff 0)
    (h1 : (Polynomial.X : Polynomial K) ∣ G.coeff 1)
    (h2 : (Polynomial.X : Polynomial K) ∣ G.coeff 2) :
    (Polynomial.X : Polynomial K) ^ 3 ∣ G.resultant G.derivative d (d - 1) := by
  have h0_1 : (Polynomial.X : Polynomial K) ∣ G.coeff 0 := dvd_trans (dvd_pow_self _ (by decide)) h0
  change (Polynomial.X : Polynomial K) ^ 3 ∣ (Polynomial.sylvester G G.derivative d (d - 1)).det
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  let r0 : Fin (d + (d - 1)) := ⟨0, by omega⟩
  let r1 : Fin (d + (d - 1)) := ⟨1, by omega⟩
  let r2 : Fin (d + (d - 1)) := ⟨2, by omega⟩
  have hr01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hr02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r0, r2] at this; omega
  have hr12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
  let S : Finset (Fin (d + (d - 1))) := {r0, r1, r2}
  have hS_dvd : (∏ i ∈ S, (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i) ∣
      ∏ i : Fin (d + (d - 1)), (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i :=
    Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)
  refine dvd_trans ?_ hS_dvd
  have hprodS : ∏ i ∈ S, (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i =
      Polynomial.sylvester G G.derivative d (d - 1) r0 (σ r0) *
      Polynomial.sylvester G G.derivative d (d - 1) r1 (σ r1) *
      Polynomial.sylvester G G.derivative d (d - 1) r2 (σ r2) := by
    have h0_notin : r0 ∉ ({r1, r2} : Finset (Fin (d + (d - 1)))) := by simp [hr01, hr02]
    have h1_notin : r1 ∉ ({r2} : Finset (Fin (d + (d - 1)))) := by simp [hr12]
    change ∏ i ∈ insert r0 (insert r1 {r2}), _ = _
    rw [Finset.prod_insert h0_notin, Finset.prod_insert h1_notin, Finset.prod_singleton, mul_assoc]
    rfl
  rw [hprodS]
  have hd0 : (Polynomial.X : Polynomial K) ∣ G.derivative.coeff 0 := by
    rw [Polynomial.coeff_derivative]; simpa using h1
  have hd1 : (Polynomial.X : Polynomial K) ∣ G.derivative.coeff 1 := by
    rw [Polynomial.coeff_derivative]
    exact dvd_mul_of_dvd_left h2 _
  have hrow1 : ∀ j : Fin (d + (d - 1)), (Polynomial.X : Polynomial K) ∣
      Polynomial.sylvester G G.derivative d (d - 1) r1 j := by
    intro j
    simp only [Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Fin.addCases_left, Set.mem_Icc]
      split_ifs with hmem
      · have hj1 : j₁.val = 0 ∨ j₁.val = 1 := by dsimp [r1] at hmem; omega
        rcases hj1 with hj1 | hj1 <;> simp [r1, hj1]
        · exact hd1
        · exact hd0
      · exact dvd_zero _
    · simp only [Fin.addCases_right, Set.mem_Icc]
      split_ifs with hmem
      · have hj1 : j₁.val = 0 ∨ j₁.val = 1 := by dsimp [r1] at hmem; omega
        rcases hj1 with hj1 | hj1 <;> simp [r1, hj1]
        · exact h1
        · exact h0_1
      · exact dvd_zero _
  have hr1_dvd : (Polynomial.X : Polynomial K) ∣
      Polynomial.sylvester G G.derivative d (d - 1) r1 (σ r1) := hrow1 (σ r1)
  by_cases hσ0 : (σ r0).val = 0
  · have hr0_dvd : (Polynomial.X : Polynomial K) ∣
        Polynomial.sylvester G G.derivative d (d - 1) r0 (σ r0) := by
      have hσ0_eq : σ r0 = Fin.castAdd (d - 1) ⟨0, by omega⟩ := Fin.ext hσ0
      rw [hσ0_eq]
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, r0]
      split_ifs
      · simpa using hd0
      · exact dvd_zero _
    have hσ2_ne : (σ r2).val ≠ 0 := by
      intro heq
      have hfin : σ r2 = σ r0 := Fin.ext (heq.trans hσ0.symm)
      exact hr02 (σ.injective hfin).symm
    have hr2_dvd : (Polynomial.X : Polynomial K) ∣
        Polynomial.sylvester G G.derivative d (d - 1) r2 (σ r2) := by
      have hgen : ∀ j : Fin (d + (d - 1)), j.val ≠ 0 → (Polynomial.X : Polynomial K) ∣
          Polynomial.sylvester G G.derivative d (d - 1) r2 j := by
        intro j
        refine Fin.addCases (fun j₁ hjne => ?_) (fun j₁ _ => ?_) j
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
          split_ifs with hmem
          · have hj1_ne : j₁.val ≠ 0 := by simpa using hjne
            have hj1 : j₁.val = 1 ∨ j₁.val = 2 := by dsimp [r2] at hmem; omega
            rcases hj1 with hj1 | hj1 <;> simp [r2, hj1]
            · exact hd1
            · exact hd0
          · exact dvd_zero _
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
          split_ifs with hmem
          · have hj1 : j₁.val = 0 ∨ j₁.val = 1 ∨ j₁.val = 2 := by dsimp [r2] at hmem; omega
            rcases hj1 with hj1 | hj1 | hj1 <;> simp [r2, hj1]
            · exact h2
            · exact h1
            · exact h0_1
          · exact dvd_zero _
      exact hgen (σ r2) hσ2_ne
    have h3 : (Polynomial.X : Polynomial K) ^ 3 = Polynomial.X * Polynomial.X * Polynomial.X := by ring
    rw [h3]
    exact mul_dvd_mul (mul_dvd_mul hr0_dvd hr1_dvd) hr2_dvd
  · have hr0_dvd2 : (Polynomial.X : Polynomial K) ^ 2 ∣
        Polynomial.sylvester G G.derivative d (d - 1) r0 (σ r0) := by
      have hgen : ∀ j : Fin (d + (d - 1)), j.val ≠ 0 → (Polynomial.X : Polynomial K) ^ 2 ∣
          Polynomial.sylvester G G.derivative d (d - 1) r0 j := by
        intro j
        refine Fin.addCases (fun j₁ hjne => ?_) (fun j₁ _ => ?_) j
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
          split_ifs with hmem
          · exfalso
            have hj1_ne : j₁.val ≠ 0 := by simpa using hjne
            dsimp [r0] at hmem
            omega
          · exact dvd_zero _
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
          split_ifs with hmem
          · have hj1 : j₁.val = 0 := by dsimp [r0] at hmem; omega
            simp [r0, hj1]; exact h0
          · exact dvd_zero _
      exact hgen (σ r0) hσ0
    have h3 : (Polynomial.X : Polynomial K) ^ 3 = Polynomial.X ^ 2 * Polynomial.X := by ring
    rw [h3]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hr0_dvd2 hr1_dvd) _

/-! ### 3. Exact `coeff 2` Formula for Double Roots at `T = 0` (All `d ≥ 2`) -/

/-- Congruence of discriminant resultants mod `X^M` when two bivariate polynomials agree mod `X^M`. -/
lemma resultant_congr_mod_X_pow {K : Type*} [Field K] {G₁ G₂ : Polynomial (Polynomial K)}
    {m n M : ℕ} (h : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ G₁.coeff j - G₂.coeff j) :
    (Polynomial.X : Polynomial K) ^ M ∣
      G₁.resultant G₁.derivative m n - G₂.resultant G₂.derivative m n := by
  have hderiv : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣
      G₁.derivative.coeff j - G₂.derivative.coeff j := by
    intro j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, ← sub_mul]
    exact dvd_mul_of_dvd_left (h (j + 1)) _
  set A := Polynomial.sylvester G₁ G₁.derivative m n
  set B := Polynomial.sylvester G₂ G₂.derivative m n
  have hentry : ∀ i j, (Polynomial.X : Polynomial K) ^ M ∣ A i j - B i j := by
    intro i j
    simp only [A, B, Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Fin.addCases_left]
      split_ifs
      · exact hderiv _
      · rw [sub_self]; exact dvd_zero _
    · simp only [Fin.addCases_right]
      split_ifs
      · exact h _
      · rw [sub_self]; exact dvd_zero _
  change (Polynomial.X : Polynomial K) ^ M ∣ A.det - B.det
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have hprod : ∀ s : Finset (Fin (m + n)),
      (Polynomial.X : Polynomial K) ^ M ∣
        (∏ i ∈ s, A (σ i) i) - (∏ i ∈ s, B (σ i) i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hdecomp : A (σ a) a * (∏ i ∈ s, A (σ i) i) - B (σ a) a * (∏ i ∈ s, B (σ i) i) =
          (A (σ a) a - B (σ a) a) * (∏ i ∈ s, A (σ i) i) +
          B (σ a) a * ((∏ i ∈ s, A (σ i) i) - (∏ i ∈ s, B (σ i) i)) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_of_dvd_left (hentry (σ a) a) _) (dvd_mul_of_dvd_right ih _)
  exact hprod Finset.univ

/-- Discriminant resultant of a monic quadratic `Y^2 + b Y + c` over any commutative ring `R`:
`Res(Y^2 + b Y + c, 2 Y + b, 2, 1) = -(b^2 - 4 c)`. -/
lemma resultant_monic_quadratic_deriv {R : Type*} [CommRing R] (b c : R) :
    let F : R[X] := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    F.resultant F.derivative 2 1 = -(b ^ 2 - 4 * c) := by
  intro F
  have hF0 : F.coeff 0 = c := by simp [F, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hF1 : F.coeff 1 = b := by simp [F, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_mul_X]
  have hF2 : F.coeff 2 = 1 := by simp [F, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X]
  have hD0 : F.derivative.coeff 0 = b := by rw [Polynomial.coeff_derivative]; simpa using hF1
  have hD1 : F.derivative.coeff 1 = 2 := by
    rw [Polynomial.coeff_derivative, hF2]; norm_num
  set M := Polynomial.sylvester F F.derivative 2 1
  have hM_left : ∀ (i : Fin (2 + 1)) (j₁ : Fin 2),
      M i (Fin.castAdd 1 j₁) = if i.val ∈ Set.Icc j₁.val (j₁.val + 1) then F.derivative.coeff (i.val - j₁.val) else 0 := by
    intro i j₁; simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
  have hM_right : ∀ (i : Fin (2 + 1)) (j₁ : Fin 1),
      M i (Fin.natAdd 2 j₁) = if i.val ∈ Set.Icc j₁.val (j₁.val + 2) then F.coeff (i.val - j₁.val) else 0 := by
    intro i j₁; simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
  have hM00 : M 0 0 = b := by simpa [hD0] using hM_left 0 0
  have hM01 : M 0 1 = 0 := by simpa using hM_left 0 1
  have hM02 : M 0 2 = c := by simpa [hF0] using hM_right 0 0
  have hM10 : M 1 0 = 2 := by simpa [hD1] using hM_left 1 0
  have hM11 : M 1 1 = b := by simpa [hD0] using hM_left 1 1
  have hM12 : M 1 2 = b := by simpa [hF1] using hM_right 1 0
  have hM20 : M 2 0 = 0 := by simpa using hM_left 2 0
  have hM21 : M 2 1 = 2 := by simpa [hD1] using hM_left 2 1
  have hM22 : M 2 2 = 1 := by simpa [hF2] using hM_right 2 0
  change M.det = -(b ^ 2 - 4 * c)
  rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
  ring

/-- **Exact `T^2`-Coefficient Formula for Double Roots at `T = 0` (All `d ≥ 2`)**:
Let `G ∈ K[T][Y]` be monic of degree `d ≥ 2` with `X^2 ∣ G.coeff 0`, `X ∣ G.coeff 1`, and
`b₂ = (G.coeff 2).coeff 0 ≠ 0`. Write `Q₀(Y) = ∑_{j=0}^{d-2} ((G.coeff (j+2)).coeff 0) Y^j`.
Then:
`(G.resultant G.derivative d (d - 1)).coeff 2 = -(b₂ ^ 2 * ((G.coeff 1).coeff 1 ^ 2 - 4 * b₂ * (G.coeff 0).coeff 2) * Q₀.resultant Q₀.derivative (d - 2) (d - 3))`. -/
theorem resultant_coeff_two_of_double_root {K : Type*} [Field K]
    {d : ℕ} {G : Polynomial (Polynomial K)}
    (hd : 2 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (h0 : (Polynomial.X : Polynomial K) ^ 2 ∣ G.coeff 0)
    (h1 : (Polynomial.X : Polynomial K) ∣ G.coeff 1)
    (hb2 : (G.coeff 2).coeff 0 ≠ 0) :
    let b₂ : K := (G.coeff 2).coeff 0
    let g11 : K := (G.coeff 1).coeff 1
    let g02 : K := (G.coeff 0).coeff 2
    let Q₀ : Polynomial K := ∑ j ∈ Finset.range (d - 1), Polynomial.monomial j ((G.coeff (j + 2)).coeff 0)
    (G.resultant G.derivative d (d - 1)).coeff 2 =
      -(b₂ ^ 2 * (g11 ^ 2 - 4 * b₂ * g02) * Q₀.resultant Q₀.derivative (d - 2) (d - 3)) := by
  intro b₂ g11 g02 Q₀
  -- Define `F₀ = Y^2 + (g11/b₂) T Y + (g02/b₂) T^2`.
  let u₁ : K := g11 / b₂
  let u₀ : K := g02 / b₂
  let F₀ : Polynomial (Polynomial K) :=
    Polynomial.X ^ 2 + Polynomial.C (Polynomial.C u₁ * Polynomial.X) * Polynomial.X +
      Polynomial.C (Polynomial.C u₀ * Polynomial.X ^ 2)
  have hmon_quad : ∀ (p q : Polynomial K),
      (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q).natDegree = 2 := by
    intro p q
    have hdeg_lt : (Polynomial.C p * Polynomial.X + Polynomial.C q).degree <
        (Polynomial.X ^ 2 : Polynomial (Polynomial K)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have hc : (Polynomial.C p : Polynomial (Polynomial K)).degree ≤ 0 := Polynomial.degree_C_le
        rw [Polynomial.degree_X]
        exact lt_of_le_of_lt (add_le_add_left hc _) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hnat_lt : (Polynomial.C p * Polynomial.X + Polynomial.C q).natDegree < 2 := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp [Polynomial.natDegree_C])
      · simp [Polynomial.natDegree_C]
    have heq : Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q =
        Polynomial.X ^ 2 + (Polynomial.C p * Polynomial.X + Polynomial.C q) := by ring
    refine ⟨?_, ?_⟩
    · rw [heq]; exact (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
    · rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X_pow]; exact hnat_lt), Polynomial.natDegree_X_pow]
  have hF₀_mon : F₀.Monic := (hmon_quad _ _).1
  have hF₀_deg : F₀.natDegree = 2 := (hmon_quad _ _).2
  -- Divide `G` by `F₀`: `R₀ + F₀ * H₀ = G`.
  let H₀ := G /ₘ F₀
  let R₀ := G %ₘ F₀
  have hdiv₀ : R₀ + F₀ * H₀ = G := Polynomial.modByMonic_add_div G F₀
  have hH₀_mon : H₀.Monic := by
    have h := hmon
    rw [← hdiv₀] at h
    have hlt : R₀.degree < (F₀ * H₀).degree := by
      have hR : R₀.degree < F₀.degree := Polynomial.degree_modByMonic_lt G hF₀_mon
      have hG_deg : G.degree = d := by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      have hF_deg : F₀.degree = 2 := by rw [Polynomial.degree_eq_natDegree hF₀_mon.ne_zero, hF₀_deg]; rfl
      have hFH_eq : (F₀ * H₀).degree = G.degree := by
        by_contra hne
        have hle : G.degree ≤ max (F₀ * H₀).degree R₀.degree := by
          rw [← hdiv₀, add_comm]; exact Polynomial.degree_add_le _ _
        have hlt2 : R₀.degree < G.degree := by rw [hG_deg]; exact lt_of_lt_of_le hR (by rw [hF_deg]; exact_mod_cast hd)
        have hge : (F₀ * H₀).degree ≤ G.degree := by
          have : F₀ * H₀ = G - R₀ := eq_sub_of_add_eq' hdiv₀
          rw [this]; exact le_trans (Polynomial.degree_sub_le _ _) (max_le (le_refl _) (le_of_lt hlt2))
        have hlt3 : (F₀ * H₀).degree < G.degree := lt_of_le_of_ne hge hne
        exact not_lt.mpr hle (max_lt hlt3 hlt2)
      rw [hFH_eq, hG_deg]
      exact lt_of_lt_of_le hR (by rw [hF_deg]; exact_mod_cast hd)
    have hFH_mon : (F₀ * H₀).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt hlt] at h
      exact h
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, hF₀_mon.leadingCoeff, one_mul] at hFH_mon
    exact hFH_mon
  have hH₀_deg : H₀.natDegree = d - 2 := by
    have h := Polynomial.natDegree_divByMonic G hF₀_mon
    rw [hdeg, hF₀_deg] at h; exact h
  have hR₀_coeff_ge2 : ∀ j ≥ 2, R₀.coeff j = 0 := by
    intro j hj
    rcases eq_or_ne R₀ 0 with h0' | hne
    · simp [h0']
    · have hlt : R₀.natDegree < 2 := by
        have h := Polynomial.degree_modByMonic_lt G hF₀_mon
        rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hF₀_mon.ne_zero, hF₀_deg] at h
        exact_mod_cast h
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hF₀_c0 : F₀.coeff 0 = Polynomial.C u₀ * Polynomial.X ^ 2 := by
    simp only [F₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF₀_c1 : F₀.coeff 1 = Polynomial.C u₁ * Polynomial.X := by
    simp only [F₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF₀_c2 : F₀.coeff 2 = 1 := by
    simp only [F₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hF₀_cgt : ∀ j ≥ 3, F₀.coeff j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  -- Identify `H₀(0, Y) = Q₀(Y)` and `R₀` mod `T^3`.
  have hH₀_t0 : ∀ j, (H₀.coeff j).coeff 0 = (G.coeff (j + 2)).coeff 0 := by
    intro j
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff (j + 2)).coeff 0) hdiv₀
    rw [Polynomial.coeff_add, hR₀_coeff_ge2 (j + 2) (by omega), zero_add,
      Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single (2, j)] at hcoeff
    · rw [hF₀_c2, one_mul] at hcoeff; exact hcoeff
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      rcases x with ⟨a, b⟩; dsimp only at hxsum hne ⊢
      by_cases ha : a ≥ 3
      · rw [hF₀_cgt a ha, zero_mul, Polynomial.coeff_zero]
      · interval_cases a
        · rw [hF₀_c0, Polynomial.mul_coeff_zero]; simp
        · rw [hF₀_c1, Polynomial.mul_coeff_zero]; simp
        · exfalso; exact hne (Prod.ext rfl (by omega))
    · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_comm 2 j)))
  have hR₀_0_t0 : (R₀.coeff 0).coeff 0 = 0 := by
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff 0).coeff 0) hdiv₀
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hF₀_c0, Polynomial.coeff_add,
      Polynomial.mul_coeff_zero] at hcoeff
    have hg00 : (G.coeff 0).coeff 0 = 0 := (Polynomial.X_pow_dvd_iff.mp h0) 0 (by omega)
    simpa [hg00] using hcoeff
  have hR₀_0_t1 : (R₀.coeff 0).coeff 1 = 0 := by
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff 0).coeff 1) hdiv₀
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hF₀_c0, Polynomial.coeff_add] at hcoeff
    have hmul1 : (Polynomial.C u₀ * Polynomial.X ^ 2 * H₀.coeff 0).coeff 1 = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']; simp
    have hg01 : (G.coeff 0).coeff 1 = 0 := (Polynomial.X_pow_dvd_iff.mp h0) 1 (by omega)
    simpa [hmul1, hg01] using hcoeff
  have hR₀_0_t2 : (R₀.coeff 0).coeff 2 = 0 := by
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff 0).coeff 2) hdiv₀
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, hF₀_c0, Polynomial.coeff_add] at hcoeff
    have hmul2 : (Polynomial.C u₀ * Polynomial.X ^ 2 * H₀.coeff 0).coeff 2 = g02 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, hH₀_t0 0, zero_add]
      exact div_mul_cancel₀ g02 hb2
    rw [hmul2] at hcoeff
    exact add_right_cancel (hcoeff.trans (zero_add g02).symm)
  have hR₀_1_t0 : (R₀.coeff 1).coeff 0 = 0 := by
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff 1).coeff 0) hdiv₀
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hcoeff
    have hsum0 : ∑ x ∈ Finset.antidiagonal 1, (F₀.coeff x.1 * H₀.coeff x.2).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      rcases x with ⟨a, b⟩; dsimp only at hxsum ⊢
      have ha : a ≤ 1 := by omega
      interval_cases a
      · rw [hF₀_c0, Polynomial.mul_coeff_zero]; simp
      · rw [hF₀_c1, Polynomial.mul_coeff_zero]; simp
    have hg10 : (G.coeff 1).coeff 0 = 0 := Polynomial.X_dvd_iff.mp h1
    rw [hsum0, add_zero, hg10] at hcoeff; exact hcoeff
  have hR₀_1_t1 : (R₀.coeff 1).coeff 1 = 0 := by
    have hcoeff := congrArg (fun P : Polynomial (Polynomial K) => (P.coeff 1).coeff 1) hdiv₀
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.finsetSum_coeff] at hcoeff
    have hsum1 : ∑ x ∈ Finset.antidiagonal 1, (F₀.coeff x.1 * H₀.coeff x.2).coeff 1 = g11 := by
      rw [Finset.sum_eq_single (1, 0)]
      · rw [hF₀_c1, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hH₀_t0 0, zero_add]
        exact div_mul_cancel₀ g11 hb2
      · intro x hx hne
        have hxsum := Finset.mem_antidiagonal.mp hx
        rcases x with ⟨a, b⟩; dsimp only at hxsum hne ⊢
        have ha0 : a = 0 := by
          have ha : a ≤ 1 := by omega
          interval_cases a
          · rfl
          · exfalso; exact hne (Prod.ext rfl (by omega))
        subst ha0
        rw [hF₀_c0, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero 1)))
    rw [hsum1] at hcoeff
    exact add_right_cancel (hcoeff.trans (zero_add g11).symm)
  -- Adjust `F₀` and `H₀` at `O(T^2)` so `G ≡ F₁ * H₁ (mod T^3)`.
  let c₁ : K := (R₀.coeff 1).coeff 2 / b₂
  let p₁ : Polynomial K := Polynomial.C u₁ * Polynomial.X + Polynomial.C c₁ * Polynomial.X ^ 2
  let q₁ : Polynomial K := Polynomial.C u₀ * Polynomial.X ^ 2
  let F₁ : Polynomial (Polynomial K) :=
    Polynomial.X ^ 2 + Polynomial.C p₁ * Polynomial.X + Polynomial.C q₁
  have hF₁_mon : F₁.Monic := (hmon_quad p₁ q₁).1
  have hF₁_deg : F₁.natDegree = 2 := (hmon_quad p₁ q₁).2
  have hF₁_eq : F₁ = F₀ + Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) * Polynomial.X := by
    simp only [F₁, F₀, p₁, q₁, map_add]; ring
  let ΔH : Polynomial (Polynomial K) :=
    Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) *
      ∑ j ∈ Finset.range (d - 2), Polynomial.monomial j (Polynomial.C ((H₀.coeff (j + 1)).coeff 0))
  let H₁ : Polynomial (Polynomial K) := H₀ - ΔH
  have hΔH_coeff : ∀ j, ΔH.coeff j =
      if j < d - 2 then Polynomial.C (c₁ * (H₀.coeff (j + 1)).coeff 0) * Polynomial.X ^ 2 else 0 := by
    intro j
    simp only [ΔH, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    split_ifs with hj
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, map_mul]; ring
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero, mul_zero]
      intro i hi
      have hi_lt : i < d - 2 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]
  have hΔH_deg_lt : ΔH.degree < H₀.degree := by
    rcases eq_or_ne ΔH 0 with h0' | hne
    · rw [h0', Polynomial.degree_zero, Polynomial.degree_eq_natDegree hH₀_mon.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hH₀_mon.ne_zero, hH₀_deg]
      have hlt : ΔH.natDegree < d - 2 := by
        by_contra hge
        have hnz := Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.leadingCoeff, hΔH_coeff, ite_eq_right (by omega : ¬ ΔH.natDegree < d - 2)] at hnz
        exact hnz rfl
      exact_mod_cast hlt
  have hH₁_mon : H₁.Monic := by
    have hsub : H₁ = H₀ + (-ΔH) := sub_eq_add_neg H₀ ΔH
    rw [hsub]
    exact hH₀_mon.add_of_left (by rw [Polynomial.degree_neg]; exact hΔH_deg_lt)
  have hH₁_deg : H₁.natDegree = d - 2 := by
    have hsub : H₁ = H₀ + (-ΔH) := sub_eq_add_neg H₀ ΔH
    rw [hsub, Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_neg]; exact hΔH_deg_lt), hH₀_deg]
  -- Verify `X^3 ∣ G.coeff j - (F₁ * H₁).coeff j` for all `j`.
  have hcongr : ∀ j, (Polynomial.X : Polynomial K) ^ 3 ∣ G.coeff j - (F₁ * H₁).coeff j := by
    intro j
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub]
    refine sub_eq_zero.mpr ?_
    -- Expand `F₁ * H₁ = F₀ * H₀ + (c₁ X^2 Y * H₀ - F₀ * ΔH) - c₁ X^2 Y * ΔH`.
    have hFH_expand : F₁ * H₁ - G =
        (Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) * Polynomial.X * H₀ - F₀ * ΔH - R₀) -
        Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) * Polynomial.X * ΔH := by
      rw [hF₁_eq, show H₁ = H₀ - ΔH from rfl, ← hdiv₀]; ring
    suffices hdiff : ((F₁ * H₁ - G).coeff j).coeff k = 0 by
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hdiff
      exact (sub_eq_zero.mp hdiff).symm
    rw [hFH_expand, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub]
    -- The quadratic term `c₁ X^2 Y * ΔH` is divisible by `X^4`, hence vanishes at `k < 3`.
    have hquad0 : ((Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) * Polynomial.X * ΔH).coeff j).coeff k = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
      rcases j with _ | j'
      · rw [Polynomial.coeff_X_mul_zero, mul_zero, Polynomial.coeff_zero, mul_zero]
      · rw [Polynomial.coeff_X_mul, hΔH_coeff]
        split_ifs
        · rw [show Polynomial.X ^ 2 * (Polynomial.C (c₁ * (H₀.coeff (j' + 1)).coeff 0) * Polynomial.X ^ 2) =
              Polynomial.C (c₁ * (H₀.coeff (j' + 1)).coeff 0) * Polynomial.X ^ 4 by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have : k ≠ 4 := by omega
          simp [this]
        · simp
    rw [hquad0, sub_zero]
    -- Show `((c₁ X^2 Y * H₀ - F₀ * ΔH - R₀).coeff j).coeff k = 0` for `k < 3`.
    -- First compute `((c₁ X^2 Y * H₀).coeff j).coeff k`.
    have htermA : ((Polynomial.C (Polynomial.C c₁ * Polynomial.X ^ 2) * Polynomial.X * H₀).coeff j).coeff k =
        if k = 2 ∧ 1 ≤ j then c₁ * (H₀.coeff (j - 1)).coeff 0 else 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul]
      rcases j with _ | j'
      · rw [Polynomial.coeff_X_mul_zero, mul_zero, Polynomial.coeff_zero, mul_zero]; simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
        split_ifs with h1' h2' h3'
        · have hk2 : k = 2 := by omega
          subst hk2; simp
        · exfalso; omega
        · exfalso; omega
        · simp
    -- Next compute `((F₀ * ΔH).coeff j).coeff k` for `k < 3`.
    have htermB : ((F₀ * ΔH).coeff j).coeff k =
        if k = 2 ∧ 2 ≤ j ∧ j - 2 < d - 2 then c₁ * (H₀.coeff (j - 1)).coeff 0 else 0 := by
      rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
      by_cases hk2 : k = 2
      · subst hk2
        by_cases hj2 : 2 ≤ j
        · rw [Finset.sum_eq_single (2, j - 2)]
          · dsimp only
            rw [hF₀_c2, one_mul, hΔH_coeff]
            by_cases hlt : j - 2 < d - 2
            · rw [ite_eq_left hlt, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                ite_eq_left rfl, mul_one, show j - 2 + 1 = j - 1 by omega,
                ite_eq_left ⟨rfl, hj2, hlt⟩]
            · rw [ite_eq_right hlt, Polynomial.coeff_zero,
                ite_eq_right (by intro ⟨_, _, h⟩; exact hlt h)]
          · intro x hx hne
            have hxsum := Finset.mem_antidiagonal.mp hx
            rcases x with ⟨a, b⟩; dsimp only at hxsum hne ⊢
            by_cases ha : a ≥ 3
            · rw [hF₀_cgt a ha, zero_mul, Polynomial.coeff_zero]
            · interval_cases a
              · rw [hF₀_c0, hΔH_coeff]; split_ifs
                · rw [show Polynomial.C u₀ * Polynomial.X ^ 2 * (Polynomial.C (c₁ * (H₀.coeff (b + 1)).coeff 0) * Polynomial.X ^ 2) =
                      Polynomial.C (u₀ * (c₁ * (H₀.coeff (b + 1)).coeff 0)) * Polynomial.X ^ 4 by simp only [map_mul]; ring,
                    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
                · simp
              · rw [hF₀_c1, hΔH_coeff]; split_ifs
                · rw [show Polynomial.C u₁ * Polynomial.X * (Polynomial.C (c₁ * (H₀.coeff (b + 1)).coeff 0) * Polynomial.X ^ 2) =
                      Polynomial.C (u₁ * (c₁ * (H₀.coeff (b + 1)).coeff 0)) * Polynomial.X ^ 3 by simp only [map_mul]; ring,
                    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
                · simp
              · exfalso; exact hne (Prod.ext rfl (by omega))
          · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · simp [hj2]
          · intro x hx
            have hxsum := Finset.mem_antidiagonal.mp hx
            rcases x with ⟨a, b⟩; dsimp only at hxsum ⊢
            have ha : a < 2 := by omega
            interval_cases a
            · rw [hF₀_c0, hΔH_coeff]; split_ifs
              · rw [show Polynomial.C u₀ * Polynomial.X ^ 2 * (Polynomial.C (c₁ * (H₀.coeff (b + 1)).coeff 0) * Polynomial.X ^ 2) =
                    Polynomial.C (u₀ * (c₁ * (H₀.coeff (b + 1)).coeff 0)) * Polynomial.X ^ 4 by simp only [map_mul]; ring,
                  Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
              · simp
            · rw [hF₀_c1, hΔH_coeff]; split_ifs
              · rw [show Polynomial.C u₁ * Polynomial.X * (Polynomial.C (c₁ * (H₀.coeff (b + 1)).coeff 0) * Polynomial.X ^ 2) =
                    Polynomial.C (u₁ * (c₁ * (H₀.coeff (b + 1)).coeff 0)) * Polynomial.X ^ 3 by simp only [map_mul]; ring,
                  Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
              · simp
      · rw [Finset.sum_eq_zero]
        · simp [hk2]
        · intro x _
          rw [hΔH_coeff]; split_ifs
          · rw [show F₀.coeff x.1 * (Polynomial.C (c₁ * (H₀.coeff (x.2 + 1)).coeff 0) * Polynomial.X ^ 2) =
                Polynomial.X ^ 2 * (F₀.coeff x.1 * Polynomial.C (c₁ * (H₀.coeff (x.2 + 1)).coeff 0)) by ring,
              Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ 2 ≤ k)]
          · simp
    rw [htermA, htermB]
    rcases j with _ | j
    · -- `j = 0`: `R₀.coeff 0` vanishes at `k < 3`.
      have hr : (R₀.coeff 0).coeff k = 0 := by interval_cases k <;> assumption
      simp [hr]
    · rcases j with _ | j
      · -- `j = 1`: at `k = 2`, `c₁ * (H₀.coeff 0).coeff 0 - (R₀.coeff 1).coeff 2 = 0`.
        interval_cases k
        · simp [hR₀_1_t0]
        · simp [hR₀_1_t1]
        · simp only [true_and, le_refl, Nat.reduceSub, Nat.reduceLeDiff, false_and, ↓reduceIte, sub_zero,
            hH₀_t0 0, zero_add]
          exact sub_eq_zero.mpr (div_mul_cancel₀ ((R₀.coeff 1).coeff 2) hb2)
      · -- `j + 2 ≥ 2`: `R₀.coeff (j + 2) = 0`, and if `j ≥ d - 2` then `H₀.coeff (j + 1) = 0`.
        rw [hR₀_coeff_ge2 (j + 2) (by omega), Polynomial.coeff_zero, sub_zero]
        by_cases hk2 : k = 2
        · subst hk2
          by_cases hjlt : j < d - 2
          · simp [hjlt]
          · have hH0_zero : H₀.coeff (j + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [hjlt, hH0_zero]
        · simp [hk2]
  -- Apply `resultant_congr_mod_X_pow` and `resultant_mul_deriv`.
  have hres_congr : (G.resultant G.derivative d (d - 1)).coeff 2 =
      ((F₁ * H₁).resultant (F₁ * H₁).derivative d (d - 1)).coeff 2 := by
    have hdvd := resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := 3) hcongr
    have h0' := (Polynomial.X_pow_dvd_iff.mp hdvd) 2 (by omega)
    rw [Polynomial.coeff_sub] at h0'
    exact sub_eq_zero.mp h0'
  rw [hres_congr]
  have hd_eq : 2 + (d - 2) = d := by omega
  rw [← hd_eq]
  rw [resultant_mul_deriv (by omega) hF₁_mon hH₁_mon hF₁_deg hH₁_deg]
  -- Compute the three factors at `X^0`, `X^1`, `X^2`:
  -- Factor 1: `Res(F₁, F₁', 2, 1) = -(p₁^2 - 4 q₁)`.
  have hResF : F₁.resultant F₁.derivative 2 1 = -(p₁ ^ 2 - 4 * q₁) :=
    resultant_monic_quadratic_deriv p₁ q₁
  have hResF_0 : (F₁.resultant F₁.derivative 2 1).coeff 0 = 0 := by
    rw [hResF]; simp [p₁, q₁, sq, Polynomial.mul_coeff_zero]
  have hResF_1 : (F₁.resultant F₁.derivative 2 1).coeff 1 = 0 := by
    rw [hResF, Polynomial.coeff_neg, Polynomial.coeff_sub, sq]
    have hp1_sq : (p₁ * p₁).coeff 1 = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hp0 : p₁.coeff 0 = 0 := by simp [p₁]
      rcases x with ⟨a, b⟩; dsimp only at hxsum ⊢
      have ha : a ≤ 1 := by omega
      interval_cases a
      · rw [hp0, zero_mul]
      · rw [show b = 0 by omega, hp0, mul_zero]
    have hq1_1 : (4 * q₁).coeff 1 = 0 := by
      simp [q₁, Polynomial.coeff_X_pow]
    rw [hp1_sq, hq1_1]; ring
  have hResF_2 : (F₁.resultant F₁.derivative 2 1).coeff 2 = -(u₁ ^ 2 - 4 * u₀) := by
    rw [hResF, Polynomial.coeff_neg, Polynomial.coeff_sub, sq]
    have hp1_sq : (p₁ * p₁).coeff 2 = u₁ ^ 2 := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (1, 1)]
      · have hp1 : p₁.coeff 1 = u₁ := by simp [p₁, Polynomial.coeff_X_pow]
        rw [hp1, sq]
      · intro x hx hne
        have hxsum := Finset.mem_antidiagonal.mp hx
        have hp0 : p₁.coeff 0 = 0 := by simp [p₁]
        rcases x with ⟨a, b⟩; dsimp only at hxsum hne ⊢
        have ha : a ≤ 2 := by omega
        interval_cases a
        · rw [hp0, zero_mul]
        · exfalso; exact hne (Prod.ext rfl (by omega))
        · rw [show b = 0 by omega, hp0, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by decide)))
    have hq1_2 : (4 * q₁).coeff 2 = 4 * u₀ := by
      have : 4 * q₁ = Polynomial.C (4 * u₀) * Polynomial.X ^ 2 := by
        simp only [q₁, map_mul, map_ofNat]; ring
      rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
    rw [hp1_sq, hq1_2]
  -- Evaluate `Res(H₁, H₁')` and `Res(F₁, H₁)` at `X = 0` via `evalRingHom 0`.
  let ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
  have hev0_apply : ∀ p : Polynomial K, ev0 p = p.coeff 0 := fun p => by simp [ev0, Polynomial.coeff_zero_eq_eval_zero]
  have hF₁_ev0 : F₁.map ev0 = Polynomial.X ^ 2 := by
    ext j
    rw [Polynomial.coeff_map, hev0_apply]
    by_cases hj : j ≥ 3
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₁.natDegree < j),
        Polynomial.coeff_zero, Polynomial.coeff_X_pow, ite_eq_right (by omega : j ≠ 2)]
    · interval_cases j
      · simp only [F₁, q₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
      · simp only [F₁, p₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
      · simp only [F₁, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
  have hH₁_ev0 : H₁.map ev0 = Q₀ := by
    ext j
    rw [Polynomial.coeff_map, hev0_apply]
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, H₁, Polynomial.coeff_sub,
      Polynomial.coeff_sub, hΔH_coeff]
    have hΔ0 : (if j < d - 2 then Polynomial.C (c₁ * (H₀.coeff (j + 1)).coeff 0) * Polynomial.X ^ 2 else 0).coeff 0 = 0 := by
      split_ifs <;> simp
    rw [hΔ0, sub_zero, hH₀_t0 j]
    by_cases hj : j < d - 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j + 2), Polynomial.coeff_zero]
      · intro i hi
        have hi_lt : i < d - 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hQ₀_deg : Q₀.natDegree ≤ d - 2 := by
    rw [← hH₁_ev0, ← hH₁_deg]
    exact Polynomial.natDegree_map_le
  have hResH_0 : (H₁.resultant H₁.derivative (d - 2) (d - 3)).coeff 0 =
      Q₀.resultant Q₀.derivative (d - 2) (d - 3) := by
    rw [← hev0_apply, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hH₁_ev0]
  have hResFH_0 : (F₁.resultant H₁ 2 (d - 2)).coeff 0 = b₂ ^ 2 := by
    rw [← hev0_apply, ← Polynomial.resultant_map_map, hF₁_ev0, hH₁_ev0,
      Polynomial.resultant_X_pow_left Q₀ 2 (d - 2) hQ₀_deg]
    have hQ0 : Q₀.coeff 0 = b₂ := by
      rw [← hH₁_ev0, Polynomial.coeff_map, hev0_apply]
      dsimp only [H₁]
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hΔH_coeff]
      have hΔ0 : (if 0 < d - 2 then Polynomial.C (c₁ * (H₀.coeff 1).coeff 0) * Polynomial.X ^ 2 else 0).coeff 0 = 0 := by
        split_ifs <;> simp
      rw [hΔ0, sub_zero, hH₀_t0 0, zero_add]
    rw [hQ0]
  -- Extract the `X^2` coefficient of the product.
  have hsign1 : (-1 : Polynomial K) ^ (2 * (d - 2)) = 1 := by
    rw [pow_mul]; norm_num
  rw [hsign1, one_mul, mul_assoc]
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (2, 0)]
  · rw [show d - 2 - 1 = d - 3 by omega, show 2 + (d - 2) - 2 = d - 2 by omega,
      show 2 + (d - 2) - 3 = d - 3 by omega]
    rw [hResF_2, Polynomial.mul_coeff_zero, hResH_0, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hResFH_0]
    simp only [u₁, u₀]
    field_simp [hb2]
  · intro x hx hne
    have hxsum := Finset.mem_antidiagonal.mp hx
    rcases x with ⟨a, b⟩; dsimp only at hxsum hne ⊢
    have ha : a ≤ 2 := by omega
    interval_cases a
    · rw [hResF_0, zero_mul]
    · rw [hResF_1, zero_mul]
    · exfalso; exact hne (Prod.ext rfl (by omega))
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero 2)))

/-! ### 4. `ν = 2` Singular-Root Valuation Bound (All `d ≥ 2`, All `n : ℕ`) -/

section NuTwoSingular

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- Helper: if `b₂ * x^2 + b₁ * x + b₀ = 0` with `v b₂, v b₁, v b₀ ≤ 1`, then `v (b₂ * x) ≤ 1`. -/
private lemma val_mul_le_one_of_quad {b₂ b₁ b₀ x : K}
    (hb2 : v b₂ ≤ 1) (hb1 : v b₁ ≤ 1) (hb0 : v b₀ ≤ 1)
    (heq : b₂ * x ^ 2 + b₁ * x + b₀ = 0) :
    v (b₂ * x) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hmon : (b₂ * x) ^ 2 = -(b₁ * (b₂ * x) + b₂ * b₀) := by
    have h0 : (b₂ * x) ^ 2 + (b₁ * (b₂ * x) + b₂ * b₀) = 0 := by
      linear_combination b₂ * heq
    exact eq_neg_of_add_eq_zero_left h0
  have hlt1 : v (b₁ * (b₂ * x)) < v (b₂ * x) ^ 2 := by
    rw [map_mul, sq]
    calc v b₁ * v (b₂ * x) ≤ 1 * v (b₂ * x) := mul_le_mul_of_nonneg_right hb1 zero_le
      _ = v (b₂ * x) := one_mul _
      _ < v (b₂ * x) * v (b₂ * x) := by
          have := mul_lt_mul_of_pos_right hgt (lt_trans zero_lt_one hgt)
          rwa [one_mul] at this
  have hlt2 : v (b₂ * b₀) < v (b₂ * x) ^ 2 := by
    rw [map_mul]
    have h1 : v b₂ * v b₀ ≤ 1 := by
      calc v b₂ * v b₀ ≤ 1 * 1 := mul_le_mul' hb2 hb0
        _ = 1 := one_mul 1
    have hsq : (1 : Γ₀) < v (b₂ * x) ^ 2 := by
      rw [sq]
      exact lt_trans hgt (by have := mul_lt_mul_of_pos_right hgt (lt_trans zero_lt_one hgt); rwa [one_mul] at this)
    exact lt_of_le_of_lt h1 hsq
  have hle : v (b₂ * x) ^ 2 ≤ max (v (b₁ * (b₂ * x))) (v (b₂ * b₀)) := by
    rw [← map_pow, hmon, Valuation.map_neg]
    exact v.map_add _ _
  exact not_lt.mpr hle (max_lt hlt1 hlt2)

/-- Valuation bound for a resultant of univariate polynomials over `O_v`. -/
private lemma val_univariate_resultant_le_one {P Q : Polynomial K} {m n : ℕ}
    (hP : ∀ j, v (P.coeff j) ≤ 1) (hQ : ∀ j, v (Q.coeff j) ≤ 1) :
    v (P.resultant Q m n) ≤ 1 := by
  let P₀ : Polynomial v.integer :=
    ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j ⟨P.coeff j, hP j⟩
  let Q₀ : Polynomial v.integer :=
    ∑ j ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial j ⟨Q.coeff j, hQ j⟩
  have hP₀ : P₀.map v.integer.subtype = P := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [P₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ P.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j)]
      · intro i hi
        have hi_lt : i < P.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hQ₀ : Q₀.map v.integer.subtype = Q := by
    ext j
    rw [Polynomial.coeff_map]
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ Q.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
      · intro i hi
        have hi_lt : i < Q.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hres : v.integer.subtype (P₀.resultant Q₀ m n) = P.resultant Q m n := by
    rw [← Polynomial.resultant_map_map, hP₀, hQ₀]
  rw [← hres]
  exact (P₀.resultant Q₀ m n).2

/-- Helper: `ν = 2` singular-root local bound when `y 0 = 0`. -/
private theorem local_nu_two_singular_bound_zero {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 2 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hy0_eq : y 0 = 0)
    (hsing : (G.coeff 1).coeff 0 = 0) :
    let δ₂ := (G.resultant G.derivative d (d - 1)).coeff 2
    v (δ₂ * y 1) ≤ 1 ∧
      ∀ k : ℕ, v (δ₂ ^ ((d + 1) * (2 * k + 1)) * y (2 + k)) ≤ 1 := by
  intro δ₂
  have hseq1 : seqTrunc y 1 = 0 := by
    ext k; rw [seqTrunc_coeff, Polynomial.coeff_zero]
    split_ifs with hk
    · rw [Nat.lt_one_iff.mp hk, hy0_eq]
    · rfl
  have hseq2 : seqTrunc y 2 = Polynomial.C (y 1) * Polynomial.X := by
    ext k; rw [seqTrunc_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    rcases k with _ | k
    · simp [hy0_eq]
    · rcases k with _ | k
      · simp
      · simp [show ¬ k + 2 < 2 by omega]
  have hg00 : (G.coeff 0).coeff 0 = 0 := by
    have h := (Polynomial.X_pow_dvd_iff.mp (hroot 1)) 0 (by omega)
    rw [hseq1, ← Polynomial.coeff_zero_eq_eval_zero] at h; exact h
  have hg01 : (G.coeff 0).coeff 1 = 0 := by
    have h := (Polynomial.X_pow_dvd_iff.mp (hroot 2)) 1 (by omega)
    rw [hseq2, Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff] at h
    rw [Finset.sum_eq_single 0] at h
    · simpa using h
    · intro j _ hj
      rcases j with _ | j
      · exact False.elim (hj rfl)
      · rcases j with _ | j
        · rw [pow_one, mul_comm (G.coeff 1), mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, hsing, mul_zero]
        · rw [mul_pow, ← Polynomial.C_pow, mul_comm (G.coeff (j + 2)), mul_assoc,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
            ite_eq_right (by omega : ¬ j + 2 ≤ 1), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hX2_g0 : (Polynomial.X : Polynomial K) ^ 2 ∣ G.coeff 0 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk; interval_cases k <;> assumption
  have hX_g1 : (Polynomial.X : Polynomial K) ∣ G.coeff 1 := Polynomial.X_dvd_iff.mpr hsing
  set b₂ : K := (G.coeff 2).coeff 0
  set g11 : K := (G.coeff 1).coeff 1
  set g02 : K := (G.coeff 0).coeff 2
  have hb2_ne : b₂ ≠ 0 := by
    intro hb0
    by_cases hd3 : 3 ≤ d
    · have hX_g2 : (Polynomial.X : Polynomial K) ∣ G.coeff 2 := Polynomial.X_dvd_iff.mpr hb0
      have hdvd3 := X_cube_dvd_resultant_of_triple hd3 (le_of_eq hdeg) hX2_g0 hX_g1 hX_g2
      exact hΔ₂ ((Polynomial.X_pow_dvd_iff.mp hdvd3) 2 (by omega))
    · have hd2 : d = 2 := by omega
      have hlc : G.coeff 2 = 1 := by rw [← hd2, ← hdeg]; exact hmon.leadingCoeff
      have : b₂ = 1 := by simp only [b₂, hlc, Polynomial.coeff_one_zero]
      exact one_ne_zero (this.symm.trans hb0)
  -- Quadratic equation `b₂ * (y 1)^2 + g11 * (y 1) + g02 = 0` from `coeff 2` of `G.eval (seqTrunc y 3) = 0`.
  have hquad : b₂ * y 1 ^ 2 + g11 * y 1 + g02 = 0 := by
    have hseq3 : seqTrunc y 3 = Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2 := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases k with _ | k
      · simp [hy0_eq]
      · rcases k with _ | k
        · simp
        · rcases k with _ | k
          · simp
          · simp [show ¬ k + 3 < 3 by omega]
    have h2 := (Polynomial.X_pow_dvd_iff.mp (hroot 3)) 2 (by omega)
    rw [hseq3, Polynomial.eval_eq_sum_range, hdeg, Polynomial.finsetSum_coeff] at h2
    have h0_mem : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have h1_mem : 1 ∈ (Finset.range (d + 1)).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h2_mem : 2 ∈ ((Finset.range (d + 1)).erase 0).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem,
      ← Finset.add_sum_erase _ _ h2_mem] at h2
    have hrest : ∑ j ∈ (((Finset.range (d + 1)).erase 0).erase 1).erase 2,
        (G.coeff j * (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ j).coeff 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj3 : 3 ≤ j := by
        simp only [Finset.mem_erase, Finset.mem_range] at hj
        omega
      have hdvdX : (Polynomial.X : Polynomial K) ^ 3 ∣
          (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ j := by
        have h1' : (Polynomial.X : Polynomial K) ∣
            Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2 := by
          refine dvd_add (dvd_mul_left _ _) ?_
          rw [sq, ← mul_assoc]; exact dvd_mul_left _ _
        exact dvd_trans (pow_dvd_pow Polynomial.X hj3) (pow_dvd_pow_of_dvd h1' j)
      exact (Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hdvdX _)) 2 (by omega)
    rw [hrest, add_zero] at h2
    have ht0 : (G.coeff 0 * (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ 0).coeff 2 = g02 := by
      simp [g02]
    have ht1 : (G.coeff 1 * (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ 1).coeff 2 = g11 * y 1 := by
      rw [pow_one, mul_add, Polynomial.coeff_add]
      have h1a : (G.coeff 1 * (Polynomial.C (y 1) * Polynomial.X)).coeff 2 = g11 * y 1 := by
        rw [mul_comm (G.coeff 1), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]; ring
      have h1b : (G.coeff 1 * (Polynomial.C (y 2) * Polynomial.X ^ 2)).coeff 2 = 0 := by
        rw [mul_comm (G.coeff 1), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp [hsing]
      rw [h1a, h1b, add_zero]
    have ht2 : (G.coeff 2 * (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ 2).coeff 2 = b₂ * y 1 ^ 2 := by
      have hexp : (Polynomial.C (y 1) * Polynomial.X + Polynomial.C (y 2) * Polynomial.X ^ 2) ^ 2 =
          Polynomial.C (y 1 ^ 2) * Polynomial.X ^ 2 +
          Polynomial.X ^ 3 * (Polynomial.C (2 * y 1 * y 2) + Polynomial.C (y 2 ^ 2) * Polynomial.X) := by
        simp only [map_pow, map_mul, map_ofNat]; ring
      rw [hexp, mul_add, Polynomial.coeff_add]
      have h2a : (G.coeff 2 * (Polynomial.C (y 1 ^ 2) * Polynomial.X ^ 2)).coeff 2 = b₂ * y 1 ^ 2 := by
        rw [mul_comm (G.coeff 2), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        simp [b₂]; ring
      have h2b : (G.coeff 2 * (Polynomial.X ^ 3 * (Polynomial.C (2 * y 1 * y 2) + Polynomial.C (y 2 ^ 2) * Polynomial.X))).coeff 2 = 0 := by
        have hdvd3 : (Polynomial.X : Polynomial K) ^ 3 ∣
            G.coeff 2 * (Polynomial.X ^ 3 * (Polynomial.C (2 * y 1 * y 2) + Polynomial.C (y 2 ^ 2) * Polynomial.X)) :=
          dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        exact (Polynomial.X_pow_dvd_iff.mp hdvd3) 2 (by omega)
      rw [h2a, h2b, add_zero]
    rw [ht0, ht1, ht2] at h2
    linear_combination h2
  -- Deduce `v (b₂ * y 1) ≤ 1`.
  have hv_b2y1 : v (b₂ * y 1) ≤ 1 :=
    val_mul_le_one_of_quad v (hG 2 0) (hG 1 1) (hG 0 2) hquad
  -- Compute `c₁ = (G.derivative.eval (seqTrunc y 2)).coeff 1 = 2 * b₂ * y 1 + g11`.
  set c₁ : K := (G.derivative.eval (seqTrunc y 2)).coeff 1
  have hc1_eq : c₁ = 2 * b₂ * y 1 + g11 := by
    have hDdeg : G.derivative.natDegree ≤ d - 1 := by rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
    simp only [c₁, hseq2]
    rw [Polynomial.eval_eq_sum_range' (by omega : G.derivative.natDegree < d),
      Polynomial.finsetSum_coeff]
    have h0_mem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have h1_mem : 1 ∈ (Finset.range d).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
    have hrest : ∑ j ∈ ((Finset.range d).erase 0).erase 1,
        (G.derivative.coeff j * (Polynomial.C (y 1) * Polynomial.X) ^ j).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : 2 ≤ j := by simp only [Finset.mem_erase, Finset.mem_range] at hj; omega
      rw [mul_pow, ← Polynomial.C_pow, mul_comm (G.derivative.coeff j), mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_right (by omega : ¬ j ≤ 1), mul_zero]
    rw [hrest, add_zero, pow_zero, mul_one, pow_one, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    simp only [zero_add, Nat.cast_zero, mul_one, Nat.cast_one]
    rw [show (1 : Polynomial K) + 1 = ((2 : ℕ) : Polynomial K) by norm_num,
      mul_comm (G.coeff 2 * _), mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul_natCast]
    simp only [Nat.cast_ofNat, b₂, g11]; ring
  have hc1_sq : c₁ ^ 2 = g11 ^ 2 - 4 * b₂ * g02 := by
    rw [hc1_eq]; linear_combination 4 * b₂ * hquad
  have hv_c1 : v c₁ ≤ 1 := by
    rw [hc1_eq]
    refine le_trans (v.map_add _ _) (max_le ?_ (hG 1 1))
    rw [mul_assoc, map_mul]
    have h2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
    calc v (2 : K) * v (b₂ * y 1) ≤ 1 * 1 := mul_le_mul' h2 hv_b2y1
      _ = 1 := one_mul 1
  -- Apply `resultant_coeff_two_of_double_root` to relate `δ₂` to `b₂` and `c₁`.
  have hδ₂_eq := resultant_coeff_two_of_double_root hd hmon hdeg hX2_g0 hX_g1 hb2_ne
  dsimp only at hδ₂_eq
  rw [← hc1_sq] at hδ₂_eq
  set Q₀ : Polynomial K := ∑ j ∈ Finset.range (d - 1), Polynomial.monomial j ((G.coeff (j + 2)).coeff 0)
  have hQ₀_val : ∀ j, v (Q₀.coeff j) ≤ 1 := by
    intro j
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < d - 1
    · rw [Finset.sum_eq_single j]
      · simp [hG (j + 2) 0]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
    · rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hi_lt : i < d - 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hQ₀'_val : ∀ j, v (Q₀.derivative.coeff j) ≤ 1 := by
    intro j
    rw [Polynomial.coeff_derivative, map_mul]
    have hnat : v ((j : K) + 1) ≤ 1 := by
      have := val_natCast_le_one v (j + 1); simpa using this
    calc v (Q₀.coeff (j + 1)) * v ((j : K) + 1) ≤ 1 * 1 := mul_le_mul' (hQ₀_val (j + 1)) hnat
      _ = 1 := one_mul 1
  have hResQ_val : v (Q₀.resultant Q₀.derivative (d - 2) (d - 3)) ≤ 1 :=
    val_univariate_resultant_le_one v hQ₀_val hQ₀'_val
  have hvδ₂_le : v δ₂ ≤ v b₂ ^ 2 * v c₁ ^ 2 := by
    change v ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ _
    rw [hδ₂_eq, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow]
    calc v b₂ ^ 2 * v c₁ ^ 2 * v (Q₀.resultant Q₀.derivative (d - 2) (d - 3))
        ≤ v b₂ ^ 2 * v c₁ ^ 2 * 1 := mul_le_mul_of_nonneg_left hResQ_val zero_le
      _ = v b₂ ^ 2 * v c₁ ^ 2 := mul_one _
  have hvc1_sq : v c₁ ^ 2 ≤ 1 := by
    rw [sq]
    calc v c₁ * v c₁ ≤ 1 * 1 := mul_le_mul' hv_c1 hv_c1
      _ = 1 := one_mul 1
  have hvb2_sq : v b₂ ^ 2 ≤ 1 := by
    rw [sq]
    calc v b₂ * v b₂ ≤ 1 * 1 := mul_le_mul' (hG 2 0) (hG 2 0)
      _ = 1 := one_mul 1
  have hvδ₂_le_b2 : v δ₂ ≤ v b₂ := by
    calc v δ₂ ≤ v b₂ ^ 2 * v c₁ ^ 2 := hvδ₂_le
      _ ≤ v b₂ ^ 2 * 1 := mul_le_mul_of_nonneg_left hvc1_sq zero_le
      _ = v b₂ * v b₂ := by rw [mul_one, sq]
      _ ≤ v b₂ * 1 := mul_le_mul_of_nonneg_left (hG 2 0) zero_le
      _ = v b₂ := mul_one _
  have hvδ₂_le_c1 : v δ₂ ≤ v c₁ := by
    calc v δ₂ ≤ v b₂ ^ 2 * v c₁ ^ 2 := hvδ₂_le
      _ ≤ 1 * v c₁ ^ 2 := mul_le_mul_of_nonneg_right hvb2_sq zero_le
      _ = v c₁ * v c₁ := by rw [one_mul, sq]
      _ ≤ v c₁ * 1 := mul_le_mul_of_nonneg_left hv_c1 zero_le
      _ = v c₁ := mul_one _
  refine ⟨?_, ?_⟩
  · rw [map_mul]
    calc v δ₂ * v (y 1) ≤ v b₂ * v (y 1) := mul_le_mul_of_nonneg_right hvδ₂_le_b2 zero_le
      _ = v (b₂ * y 1) := (map_mul v b₂ (y 1)).symm
      _ ≤ 1 := hv_b2y1
  · -- Apply `local_hensel_tail_bound` with `r = 1` and `M = (v b₂)⁻¹`.
    have hvb2_ne : v b₂ ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hb2_ne
    have hvb2_pos : (0 : Γ₀) < v b₂ := lt_of_le_of_ne zero_le hvb2_ne.symm
    let M : Γ₀ := (v b₂)⁻¹
    have hM_ge : 1 ≤ M := by
      have h := mul_le_mul_of_nonneg_right (hG 2 0) (zero_le (a := (v b₂)⁻¹))
      rwa [mul_inv_cancel₀ hvb2_ne, one_mul] at h
    have hy_pre : ∀ k ≤ 1, v (y k) ≤ M := by
      intro k hk
      rcases k with _ | k
      · rw [hy0_eq, map_zero]; exact zero_le
      · have hk0 : k = 0 := by omega
        subst hk0
        have h := mul_le_mul_of_nonneg_left hv_b2y1 (zero_le (a := (v b₂)⁻¹))
        rw [map_mul, ← mul_assoc, inv_mul_cancel₀ hvb2_ne, one_mul, mul_one] at h
        exact h
    have hderiv0 : ∀ k < 1, (G.derivative.eval (seqTrunc y (1 + 1))).coeff k = 0 := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [eval_seqTrunc_coeff_eq G.derivative y (by omega : 0 < 2) (by omega : 0 < 1),
        hseq1, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simpa using hsing
    intro k
    have htail := local_hensel_tail_bound v (r := 1) hdeg hG hroot hderiv0 hM_ge hy_pre k
    -- `htail : v (c₁ ^ (2*k+1) * y (2 + k)) ≤ (v b₂)⁻¹ ^ (d * (2*k+1))`
    have hmul_b2 : v b₂ ^ (d * (2 * k + 1)) * v (c₁ ^ (2 * k + 1) * y (2 + k)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left htail (zero_le (a := v b₂ ^ (d * (2 * k + 1))))
      have hinv : v b₂ ^ (d * (2 * k + 1)) * M ^ (d * (2 * k + 1)) = 1 := by
        simp only [M, ← mul_pow, mul_inv_cancel₀ hvb2_ne, one_pow]
      rwa [hinv] at h
    have hexp : (d + 1) * (2 * k + 1) = d * (2 * k + 1) + (2 * k + 1) := by ring
    rw [hexp, pow_add, mul_assoc, map_mul, map_pow]
    rw [map_mul, map_pow] at hmul_b2 ⊢
    calc v δ₂ ^ (d * (2 * k + 1)) * (v δ₂ ^ (2 * k + 1) * v (y (2 + k)))
        ≤ v b₂ ^ (d * (2 * k + 1)) * (v c₁ ^ (2 * k + 1) * v (y (2 + k))) :=
          mul_le_mul' (pow_le_pow_left' hvδ₂_le_b2 _)
            (mul_le_mul_of_nonneg_right (pow_le_pow_left' hvδ₂_le_c1 _) zero_le)
      _ ≤ 1 := hmul_b2

/-- **`ν = 2` Singular-Root Local Bound (All `d ≥ 2`, All `n : ℕ`)**:
For any monic `G ∈ O_v[T][Y]` of degree `d ≥ 2` with `δ₂ = (Res_Y(G, G', d, d-1)).coeff 2 ≠ 0`
and any formal root `y : ℕ → K` with `G'(0, y 0) = 0`:
1. `v (y 0) ≤ 1`,
2. `v (δ₂ * y 1) ≤ 1`,
3. `∀ k : ℕ, v (δ₂ ^ ((d + 1) * (2 * k + 1)) * y (2 + k)) ≤ 1`. -/
theorem local_nu_two_singular_bound {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 2 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hsing : (G.derivative.eval (seqTrunc y 1)).coeff 0 = 0) :
    let δ₂ := (G.resultant G.derivative d (d - 1)).coeff 2
    v (y 0) ≤ 1 ∧ v (δ₂ * y 1) ≤ 1 ∧
      ∀ k : ℕ, v (δ₂ ^ ((d + 1) * (2 * k + 1)) * y (2 + k)) ≤ 1 := by
  intro δ₂
  have hy0 : v (y 0) ≤ 1 := local_val_y_zero_le_one v hmon hG (hroot 1)
  -- Explicit shift `G₁ = G.comp (X + C (C (y 0)))`, preserving `Monic`, `natDegree`, `O_v`, `Res`, and `G₁'(0, 0) = 0`.
  set c : Polynomial K := Polynomial.C (y 0)
  set G₁ : Polynomial (Polynomial K) := G.comp (Polynomial.X + Polynomial.C c)
  set y₁ : ℕ → K := fun n => if n = 0 then 0 else y n
  have hXc_mon : (Polynomial.X + Polynomial.C c : Polynomial (Polynomial K)).Monic :=
    Polynomial.monic_X_add_C c
  have hXc_deg : (Polynomial.X + Polynomial.C c : Polynomial (Polynomial K)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C c
  have hG₁_mon : G₁.Monic := hmon.comp hXc_mon (by rw [hXc_deg]; decide)
  have hG₁_deg : G₁.natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, hXc_deg, mul_one]
  have hG₁_val : ∀ j k, v ((G₁.coeff j).coeff k) ≤ 1 := by
    have hcomp_eq : G₁ = ∑ i ∈ Finset.range (d + 1),
        Polynomial.C (G.coeff i) * (Polynomial.X + Polynomial.C c) ^ i := by
      simp only [G₁, Polynomial.comp, Polynomial.eval₂_eq_sum_range, hdeg]
    intro j k
    rw [hcomp_eq, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun i _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hpow_val : ∀ s, v ((((Polynomial.X + Polynomial.C c) ^ i).coeff j).coeff s) ≤ 1 := by
      intro s
      rw [add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
      refine val_finset_sum_le v _ _ fun r _ => ?_
      rw [← Polynomial.C_pow, mul_assoc, Polynomial.coeff_X_pow_mul']
      split_ifs
      · rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_C]
        split_ifs
        · rw [Polynomial.coeff_mul_natCast, map_mul]
          have hcs : v ((c ^ (i - r)).coeff s) ≤ 1 := by
            have h1 := val_poly_pow_le v (M := 1) (p := c) (fun t => by
              rw [Polynomial.coeff_C]; split_ifs
              · exact hy0
              · rw [map_zero]; exact zero_le) (i - r) s
            rwa [one_pow] at h1
          -- The binomial coefficient is integral, so multiplication preserves the valuation
          -- bound.
          have h1' : v ((c ^ (i - r)).coeff s) * v ((Nat.choose i r : ℕ) : K) ≤ 1 * 1 :=
            mul_le_mul' hcs (val_natCast_le_one v _)
          simpa using h1'
        · rw [zero_mul, Polynomial.coeff_zero, map_zero]; exact zero_le
      · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
    exact val_poly_mul_le_one v (hG i) hpow_val k
  have hG₁_res : G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) := by
    have hderiv_G₁ : G₁.derivative = G.derivative.comp (Polynomial.X + Polynomial.C c) := by
      simp only [G₁, Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
    have hG₁_eq : G₁ = Polynomial.taylor c G := by
      simp [G₁, Polynomial.taylor_apply]
    have hD₁_eq : G₁.derivative = Polynomial.taylor c G.derivative := by
      simp [hderiv_G₁, Polynomial.taylor_apply]
    rw [resultant_monic_right_deg hG₁_mon hG₁_deg (le_refl _)
      (by rw [← hG₁_deg]; exact Polynomial.natDegree_derivative_le G₁)]
    rw [resultant_monic_right_deg hmon hdeg (le_refl _)
      (by rw [← hdeg]; exact Polynomial.natDegree_derivative_le G)]
    change G₁.resultant G₁.derivative d G₁.derivative.natDegree =
      G.resultant G.derivative d G.derivative.natDegree
    have hL : G₁.resultant G₁.derivative d G₁.derivative.natDegree =
        G₁.resultant G₁.derivative := by rw [← hG₁_deg]
    have hR : G.resultant G.derivative d G.derivative.natDegree =
        G.resultant G.derivative := by rw [← hdeg]
    rw [hL, hR, hD₁_eq, hG₁_eq]
    exact Polynomial.resultant_taylor G G.derivative c
  have hG₁_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G₁.eval (seqTrunc y₁ M) := by
    intro M
    rcases M with _ | M
    · simp
    · have hseq : seqTrunc y₁ (M + 1) + c = seqTrunc y (M + 1) := by
        ext k
        rw [Polynomial.coeff_add, seqTrunc_coeff, seqTrunc_coeff, Polynomial.coeff_C]
        rcases k with _ | k
        · simp [y₁]
        · simp [y₁]
      rw [show G₁.eval (seqTrunc y₁ (M + 1)) = G.eval (seqTrunc y₁ (M + 1) + c) by
        simp [G₁, Polynomial.eval_comp], hseq]
      exact hroot (M + 1)
  have hG₁_sing : (G₁.coeff 1).coeff 0 = 0 := by
    have hderiv_G₁ : G₁.derivative = G.derivative.comp (Polynomial.X + Polynomial.C c) := by
      simp only [G₁, Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul]
    have h1 : G₁.coeff 1 = G₁.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
    have hseq1 : seqTrunc y 1 = c := by
      ext k; rw [seqTrunc_coeff, Polynomial.coeff_C]
      rcases k with _ | k <;> simp
    rw [h1, hderiv_G₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, zero_add, ← hseq1]
    exact hsing
  have hbound := local_nu_two_singular_bound_zero v hd hG₁_mon hG₁_deg hG₁_val
    (by rw [hG₁_res]; exact hΔ₂) hG₁_root (by simp [y₁]) hG₁_sing
  dsimp only at hbound
  rw [hG₁_res] at hbound
  refine ⟨hy0, ?_, ?_⟩
  · simpa [y₁] using hbound.1
  · intro k; simpa [y₁] using hbound.2 k

end NuTwoSingular

/-! ### 5. Global Corollary: `ν = 2` Singular Case of `MonicInitialPrefixHyp` (All `d ≥ 2`) -/

/-- **`ν = 2` Singular-Root Global Prefix Bound (All `d ≥ 2`)**:
For any monic `Gt ∈ O[T][Y]` of degree `d ≥ 2` whose discriminant resultant `Δ` has
`Δ.coeff 2 ≠ 0` with `D_R / Δ.coeff 2 ∈ O`, and any formal root `yt` with `Gt'(0, yt 0) = 0`,
the integer `D_μ = D_R ^ (d + 1)` clears the denominators of `yt 0, yt 1, yt 2`
(`∀ n ≤ 2, IsIntegral ℤ ((D_R ^ (d + 1) : QbarSing) * yt n)`). -/
theorem monicInitialPrefix_nu_two_singular
    {d D_R : ℕ} {Gt : Polynomial (Polynomial QbarSing)} {yt : ℕ → QbarSing}
    (hd : 2 ≤ d) (hmon : Gt.Monic) (hdeg : Gt.natDegree = d)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hΔ₂ : (Gt.resultant Gt.derivative d (d - 1)).coeff 2 ≠ 0)
    (hinv : IsIntegral ℤ ((D_R : QbarSing) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarSing) ^ M ∣ Gt.eval (seqTrunc yt M))
    (hsing : (Gt.derivative.eval (seqTrunc yt 1)).coeff 0 = 0) :
    ∀ n ≤ 2, IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : QbarSing) * yt n) := by
  classical
  let S_G : Finset QbarSing :=
    (Finset.range (Gt.natDegree + 1)).biUnion fun j =>
      (Finset.range ((Gt.coeff j).natDegree + 1)).image fun k => (Gt.coeff j).coeff k
  let S_y : Finset QbarSing := (Finset.range 3).image yt
  let S : Finset QbarSing := S_G ∪ S_y
  let K : IntermediateField ℚ QbarSing := IntermediateField.adjoin ℚ (S : Set QbarSing)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { to_finiteDimensional := hK_fin }
  have hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K := by
    intro j k
    by_cases hj : j ≤ Gt.natDegree
    · by_cases hk : k ≤ (Gt.coeff j).natDegree
      · refine IntermediateField.subset_adjoin ℚ (S : Set QbarSing) ?_
        rw [Finset.mem_coe]
        refine Finset.mem_union_left S_y ?_
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
        exact K.zero_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j),
        Polynomial.coeff_zero]
      exact K.zero_mem
  have hy_pre : ∀ i ≤ 2, yt i ∈ K := by
    intro i hi
    refine IntermediateField.subset_adjoin ℚ (S : Set QbarSing) ?_
    rw [Finset.mem_coe]
    refine Finset.mem_union_right S_G ?_
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_all : ∀ m : ℕ, yt m ∈ K :=
    formal_root_mem_subfield_of_prefix K (by omega) hdeg hG_mem hy_pre hΔ₂ hroot
  let G : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range (Gt.natDegree + 1),
      Polynomial.monomial j
        (∑ k ∈ Finset.range ((Gt.coeff j).natDegree + 1),
          Polynomial.monomial k ⟨(Gt.coeff j).coeff k, hG_mem j k⟩)
  let y : ℕ → K := fun m => ⟨yt m, hy_all m⟩
  have hmapG : mapBivPoly K.val.toRingHom G = Gt := by
    ext j k
    rw [mapBivPoly_coeff]
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ Gt.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ≤ (Gt.coeff j).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hr; simp [hr]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
          · intro r hr
            have hr_lt : r < (Gt.coeff j).natDegree + 1 := Finset.mem_range.mp hr
            simp [show r ≠ k by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j)]
      · intro i hi
        have hi_lt : i < Gt.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hmap_inj : Function.Injective (Polynomial.mapRingHom K.val.toRingHom) :=
    fun p q hpq => Polynomial.map_injective K.val.toRingHom K.val.injective hpq
  have hG_deg : G.natDegree = d := by
    have h1 : (mapBivPoly K.val.toRingHom G).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G
    rw [hmapG, hdeg] at h1; exact h1.symm
  have hG_mon : G.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg]
    apply hmap_inj
    have hlc : Gt.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    calc (Polynomial.mapRingHom K.val.toRingHom) (G.coeff d)
        = (mapBivPoly K.val.toRingHom G).coeff d := by simp [mapBivPoly]
      _ = Gt.coeff d := by rw [hmapG]
      _ = 1 := hlc
      _ = (Polynomial.mapRingHom K.val.toRingHom) 1 := by simp
  have hmap_res : (G.resultant G.derivative d (d - 1)).map K.val.toRingHom =
      Gt.resultant Gt.derivative d (d - 1) := by
    rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmapG]
  have hG_Δ2 : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0 := by
    intro h0; apply hΔ₂
    rw [← hmap_res, Polynomial.coeff_map, h0, map_zero]
  have hG_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M) := by
    intro M
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    apply K.val.injective
    change K.val.toRingHom _ = K.val.toRingHom 0
    rw [map_zero, ← Polynomial.coeff_map, ← mapBivPoly_eval, hmapG, seqTrunc_map]
    exact (Polynomial.X_pow_dvd_iff.mp (hroot M)) k hk
  have hG_sing : (G.derivative.eval (seqTrunc y 1)).coeff 0 = 0 := by
    apply K.val.injective
    change K.val.toRingHom _ = K.val.toRingHom 0
    rw [RingHom.map_zero, ← Polynomial.coeff_map, ← mapBivPoly_eval, ← mapBivPoly_derivative, hmapG, seqTrunc_map]
    exact hsing
  intro n hn
  have hval_all : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K (((D_R ^ (d + 1) : ℕ) : K) * y n) ≤ 1 := by
    intro v
    have hG_v : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1 := by
      intro j k
      have hcoeff : K.val ((G.coeff j).coeff k) = (Gt.coeff j).coeff k := by
        change K.val.toRingHom ((G.coeff j).coeff k) = (Gt.coeff j).coeff k
        rw [← mapBivPoly_coeff, hmapG]
      have hxK : IsIntegral ℤ ((G.coeff j).coeff k) :=
        (isIntegral_algebraMap_iff (A := K) (B := QbarSing)).mp
          (by change IsIntegral ℤ (K.val ((G.coeff j).coeff k)); rw [hcoeff]; exact hint j k)
      exact v.valuation_le_one ⟨(G.coeff j).coeff k, hxK⟩
    obtain ⟨hy0_v, hy1_v, hy2_v⟩ := local_nu_two_singular_bound (v.valuation K) hd hG_mon hG_deg
      hG_v hG_Δ2 hG_root hG_sing
    set δ_K : K := (G.resultant G.derivative d (d - 1)).coeff 2
    have hdiv_val : K.val ((D_R : K) / δ_K) =
        (D_R : QbarSing) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2 := by
      rw [map_div₀, map_natCast, ← hmap_res, Polynomial.coeff_map]; rfl
    have hdiv_int : IsIntegral ℤ ((D_R : K) / δ_K) :=
      (isIntegral_algebraMap_iff (A := K) (B := QbarSing)).mp
        (by change IsIntegral ℤ (K.val ((D_R : K) / δ_K)); rw [hdiv_val]; exact hinv)
    have hle1 : v.valuation K ((D_R : K) / δ_K) ≤ 1 :=
      v.valuation_le_one ⟨(D_R : K) / δ_K, hdiv_int⟩
    have hδ_pos : v.valuation K δ_K ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hG_Δ2
    rw [map_div₀] at hle1
    have hDR_le_δ : v.valuation K (D_R : K) ≤ v.valuation K δ_K := by
      have hmul := mul_le_mul_of_nonneg_right hle1 (zero_le (a := v.valuation K δ_K))
      rwa [div_mul_cancel₀ _ hδ_pos, one_mul] at hmul
    have hDR_le1 : v.valuation K (D_R : K) ≤ 1 := val_natCast_le_one (v.valuation K) D_R
    rw [Nat.cast_pow, map_mul, map_pow]
    interval_cases n
    · calc v.valuation K (D_R : K) ^ (d + 1) * v.valuation K (y 0)
          ≤ 1 ^ (d + 1) * 1 := mul_le_mul' (pow_le_pow_left' hDR_le1 _) hy0_v
        _ = 1 := by simp
    · rw [map_mul] at hy1_v
      have hpow_le : v.valuation K (D_R : K) ^ (d + 1) ≤ v.valuation K δ_K := by
        rw [pow_succ]
        calc v.valuation K (D_R : K) ^ d * v.valuation K (D_R : K)
            ≤ 1 ^ d * v.valuation K δ_K := mul_le_mul' (pow_le_pow_left' hDR_le1 _) hDR_le_δ
          _ = v.valuation K δ_K := by simp
      exact le_trans (mul_le_mul_of_nonneg_right hpow_le zero_le) hy1_v
    · have h2 := hy2_v 0
      simp only [mul_zero, zero_add, mul_one, map_mul, map_pow] at h2
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' hDR_le_δ _) zero_le) h2
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
    (((D_R ^ (d + 1) : ℕ) : K) * y n) hval_all
  have hr_int : IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : K) * y n) := by
    rw [← hr]; exact NumberField.RingOfIntegers.isIntegral_coe r
  simpa [y] using hr_int.map K.val

end Smale5
