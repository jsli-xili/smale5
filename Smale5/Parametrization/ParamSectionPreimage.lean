/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.SectionModMatrix
import Smale5.Parametrization.BirationalNonsingularSurj

/-! # Fibers of a section

Finite preimages of sections provide the base point conditions for the linear system
associated with a birational parametrization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open scoped Polynomial Matrix

/-- Algebraic closure of `ℚ` used in this module (`AlgebraicNumbers`). -/
abbrev QbarPS := AlgebraicNumbers
/-- Rational function field over `ℚ̄`. -/
abbrev QbarFunPS := RatFunc QbarPS

/-! ### 1. Finite Preimage Lifting for Basepoint-Free Birational `ℚ̄`-Parametrizations -/

/-- Bivariate homogenization of a univariate polynomial `P ∈ ℚ̄[t]` of degree `≤ m` evaluated at
`(R₁, R₂) ∈ ℚ̄[X, Y]²`: `∑ i ≤ m, P.coeff i * R₁ ^ i * R₂ ^ (m - i)`. -/
def evalHom1 (P : Polynomial QbarPS) (R₁ R₂ : MvPolynomial (Fin 2) QbarPS) (m : ℕ) :
    MvPolynomial (Fin 2) QbarPS :=
  ∑ i ∈ Finset.range (m + 1),
    MvPolynomial.C (P.coeff i) * R₁ ^ i * R₂ ^ (m - i)

private lemma aeval_evalHom1 (P : Polynomial QbarPS) (R₁ R₂ : MvPolynomial (Fin 2) QbarPS)
    {m : ℕ} (hP : P.natDegree ≤ m) {x y : QbarFunPS}
    (hXt : algebraMap (Polynomial QbarPS) QbarFunPS Polynomial.X * MvPolynomial.aeval ![x, y] R₂ =
      MvPolynomial.aeval ![x, y] R₁) :
    MvPolynomial.aeval ![x, y] (evalHom1 P R₁ R₂ m) =
      (MvPolynomial.aeval ![x, y] R₂) ^ m * algebraMap (Polynomial QbarPS) QbarFunPS P := by
  unfold evalHom1
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hP)]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_C, ← hXt, mul_pow]
  rw [map_mul, map_pow]
  have hC : algebraMap (Polynomial QbarPS) QbarFunPS (Polynomial.C (P.coeff i)) =
      algebraMap QbarPS QbarFunPS (P.coeff i) := rfl
  rw [hC]
  have hexp : i + (m - i) = m := Nat.add_sub_of_le hi_le
  calc
    algebraMap QbarPS QbarFunPS (P.coeff i) *
        ((algebraMap (Polynomial QbarPS) QbarFunPS Polynomial.X) ^ i *
          (MvPolynomial.aeval ![x, y] R₂) ^ i) *
        (MvPolynomial.aeval ![x, y] R₂) ^ (m - i)
      = ((MvPolynomial.aeval ![x, y] R₂) ^ i * (MvPolynomial.aeval ![x, y] R₂) ^ (m - i)) *
          (algebraMap QbarPS QbarFunPS (P.coeff i) *
            (algebraMap (Polynomial QbarPS) QbarFunPS Polynomial.X) ^ i) := by ring
    _ = (MvPolynomial.aeval ![x, y] R₂) ^ m *
          (algebraMap QbarPS QbarFunPS (P.coeff i) *
            (algebraMap (Polynomial QbarPS) QbarFunPS Polynomial.X) ^ i) := by
        rw [← pow_add, hexp]

private lemma evalPoly2_evalHom1 (P : Polynomial QbarPS) (R₁ R₂ : MvPolynomial (Fin 2) QbarPS)
    (m : ℕ) (u v : Polynomial QbarPS) :
    evalPoly2 (evalHom1 P R₁ R₂ m) u v =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (P.coeff i) * (evalPoly2 R₁ u v) ^ i * (evalPoly2 R₂ u v) ^ (m - i) := by
  unfold evalHom1 evalPoly2
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_C]
  rfl

private lemma evalPoly2_aeval_X0' (D u v : Polynomial QbarPS) :
    evalPoly2 (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D) u v = D.comp u := by
  unfold evalPoly2
  rw [Polynomial.comp_eq_aeval]
  induction D using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma eval_sum_hom_of_u2_zero (P : Polynomial QbarPS) (m : ℕ) (a : QbarPS) :
    (∑ i ∈ Finset.range (m + 1), P.coeff i * a ^ i * (0 : QbarPS) ^ (m - i)) =
      P.coeff m * a ^ m := by
  rw [Finset.sum_eq_single m]
  · simp
  · intro i hi hne
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : m - i ≠ 0 := by omega
    rw [zero_pow hpos, mul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

private lemma eval_sum_hom_of_u2_ne_zero (P : Polynomial QbarPS) {m : ℕ} (hP : P.natDegree ≤ m)
    {a b : QbarPS} (hb : b ≠ 0) :
    (∑ i ∈ Finset.range (m + 1), P.coeff i * a ^ i * b ^ (m - i)) =
      b ^ m * P.eval (a / b) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp : i + (m - i) = m := Nat.add_sub_of_le hi_le
  rw [div_pow]
  have hbi : b ^ i ≠ 0 := pow_ne_zero i hb
  calc
    P.coeff i * a ^ i * b ^ (m - i)
      = P.coeff i * (a ^ i * b ^ (m - i)) := by ring
    _ = b ^ m * (P.coeff i * (a ^ i / b ^ i)) := by
        have hbm : b ^ m = b ^ i * b ^ (m - i) := by rw [← pow_add, hexp]
        rw [hbm]
        field_simp [hbi]

/-- **Finite Preimage Lifting at Smooth Points**:
Given a basepoint-free birational `ℚ̄`-parametrization `(A, B, C)` of degree `≤ m`
(with at least one leading `m`-th coefficient nonzero) of an absolutely irreducible plane curve
`g(X, Y) = 0`, every smooth affine point `(α, β) ∈ ℚ̄²` with `g(α, β) = 0` and `(∂_Y g)(α, β) ≠ 0`
whose `x`-coordinate avoids the single possible affine image of `t = ∞`
(`C.coeff m = 0 ∨ A.coeff m / C.coeff m ≠ α`) lifts to a finite parameter `r ∈ ℚ̄` with
`C.eval r ≠ 0`, `A.eval r / C.eval r = α`, and `B.eval r / C.eval r = β`. -/
theorem exists_finite_preimage_of_nonsingular_dY
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    {m : ℕ} {A B C : Polynomial QbarPS}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hlead : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 ∨ C.coeff m ≠ 0)
    (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarPS, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hbirat : IntermediateField.adjoin QbarPS
      ({algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C} :
        Set QbarFunPS) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C]
      (toAlgClosure g) = 0)
    {α β : QbarPS}
    (hg0 : MvPolynomial.eval ![α, β] (toAlgClosure g) = 0)
    (hdY : MvPolynomial.eval ![α, β] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0)
    (hnot_inf : C.coeff m = 0 ∨ A.coeff m / C.coeff m ≠ α) :
    ∃ r : QbarPS, C.eval r ≠ 0 ∧ A.eval r / C.eval r = α ∧ B.eval r / C.eval r = β := by
  classical
  let x : QbarFunPS := algebraMap (Polynomial QbarPS) QbarFunPS A /
    algebraMap (Polynomial QbarPS) QbarFunPS C
  let y : QbarFunPS := algebraMap (Polynomial QbarPS) QbarFunPS B /
    algebraMap (Polynomial QbarPS) QbarFunPS C
  have hC_alg : algebraMap (Polynomial QbarPS) QbarFunPS C ≠ 0 := by
    intro h0
    exact hC_ne (IsFractionRing.injective (Polynomial QbarPS) QbarFunPS
      (h0.trans (map_zero _).symm))
  have htrans := transcendental_or_of_adjoin_eq_top hbirat
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  -- Step 1: Rational parameter recovery `X * R₂(x, y) = R₁(x, y)` with `g ∤ R₂`.
  obtain ⟨R₁, R₂, hR₂_ne, hXt⟩ := exists_ratFunc_X_eq_div_mvPoly hbirat
  have hndvd : ¬ (toAlgClosure g ∣ R₂) := by
    intro hdvd
    apply hR₂_ne
    have hmem : R₂ ∈ Ideal.span ({toAlgClosure g} : Set (MvPolynomial (Fin 2) QbarPS)) :=
      Ideal.mem_span_singleton.mpr hdvd
    rw [← hker] at hmem
    exact hmem
  -- Step 2: `Y`-elimination `U * g + V * R₂ = D(X₀)` with `D ≠ 0`.
  obtain ⟨U, V, D, hD_ne, hbez⟩ := exists_elim_Y_of_not_dvd hg hdegY hndvd
  let k : ℕ := D.rootMultiplicity α
  have hD_shift_ndvd : ¬ (Polynomial.X ^ (k + 1) ∣ D.comp (Polynomial.C α + Polynomial.X)) := by
    intro hdvd
    rcases hdvd with ⟨q, hq⟩
    have hcomp := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C α)) hq
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.mul_comp, Polynomial.pow_comp] at hcomp
    have hlin : Polynomial.C α + (Polynomial.X - Polynomial.C α) = Polynomial.X := by ring
    rw [hlin, Polynomial.comp_X] at hcomp
    have hpow_dvd : (Polynomial.X - Polynomial.C α) ^ (k + 1) ∣ D := ⟨_, hcomp⟩
    have hle : k + 1 ≤ D.rootMultiplicity α :=
      (Polynomial.le_rootMultiplicity_iff hD_ne).mpr hpow_dvd
    omega
  -- Step 3: Truncated Taylor polynomial `S` of order `M = m * k + k + 1` at `(α, β)`.
  let M : ℕ := m * k + k + 1
  obtain ⟨S, hS0, hS_dvd⟩ := exists_taylor_poly (toAlgClosure g) α β hg0 hdY M
  let u_t : Polynomial QbarPS := Polynomial.C α + Polynomial.X
  let v_t : Polynomial QbarPS := Polynomial.C β + S
  let r₁ : Polynomial QbarPS := evalPoly2 R₁ u_t v_t
  let r₂ : Polynomial QbarPS := evalPoly2 R₂ u_t v_t
  -- Show `X ^ (k + 1) ∤ r₂`, hence `r₂ ≠ 0` and `r₂.rootMultiplicity 0 ≤ k`.
  have hr₂_ndvd : ¬ (Polynomial.X ^ (k + 1) ∣ r₂) := by
    intro hr₂_d
    apply hD_shift_ndvd
    have hbez_ev := congrArg (fun P => evalPoly2 P u_t v_t) hbez
    have hU_dvd : Polynomial.X ^ (k + 1) ∣ evalPoly2 (toAlgClosure g) u_t v_t :=
      dvd_trans (pow_dvd_pow Polynomial.X (by omega : k + 1 ≤ M)) hS_dvd
    have hsum_eq : evalPoly2 U u_t v_t * evalPoly2 (toAlgClosure g) u_t v_t +
        evalPoly2 V u_t v_t * r₂ = D.comp u_t := by
      rw [← evalPoly2_aeval_X0' D u_t v_t, ← hbez]
      simp [evalPoly2, r₂]
    rw [← hsum_eq]
    exact dvd_add (dvd_mul_of_dvd_right hU_dvd _) (dvd_mul_of_dvd_right hr₂_d _)
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0; exact hr₂_ndvd (by rw [h0]; exact dvd_zero _)
  let m₂ : ℕ := r₂.rootMultiplicity 0
  have hm₂_le : m₂ ≤ k := by
    by_contra hgt
    push Not at hgt
    have hdvd : (Polynomial.X - Polynomial.C (0 : QbarPS)) ^ (k + 1) ∣ r₂ :=
      (Polynomial.le_rootMultiplicity_iff hr₂_ne).mp (by omega)
    simp only [map_zero, sub_zero] at hdvd
    exact hr₂_ndvd hdvd
  -- Factor out `X ^ e` with `e = min (r₁.rootMultiplicity 0) m₂` (or `m₂` if `r₁ = 0`).
  let e : ℕ := if r₁ = 0 then m₂ else min (r₁.rootMultiplicity 0) m₂
  have he_le_m₂ : e ≤ m₂ := by
    dsimp only [e]
    split_ifs
    · exact le_refl _
    · exact min_le_right _ _
  have he_le_k : e ≤ k := le_trans he_le_m₂ hm₂_le
  have hr₁_dvd : Polynomial.X ^ e ∣ r₁ := by
    dsimp only [e]
    split_ifs with hr₁0
    · rw [hr₁0]; exact dvd_zero _
    · have h1 : (Polynomial.X - Polynomial.C (0 : QbarPS)) ^ (min (r₁.rootMultiplicity 0) m₂) ∣ r₁ :=
        (Polynomial.le_rootMultiplicity_iff hr₁0).mp (min_le_left _ _)
      simpa using h1
  have hr₂_dvd : Polynomial.X ^ e ∣ r₂ := by
    have h1 : (Polynomial.X - Polynomial.C (0 : QbarPS)) ^ e ∣ r₂ :=
      (Polynomial.le_rootMultiplicity_iff hr₂_ne).mp he_le_m₂
    simpa using h1
  rcases hr₁_dvd with ⟨u₁, hu₁⟩
  rcases hr₂_dvd with ⟨u₂, hu₂⟩
  -- At least one of `u₁.eval 0`, `u₂.eval 0` is nonzero.
  have hu_nz : u₁.eval 0 ≠ 0 ∨ u₂.eval 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hu₁0, hu₂0⟩
    have hX_u₁ : Polynomial.X ∣ u₁ := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hu₁0
    have hX_u₂ : Polynomial.X ∣ u₂ := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hu₂0
    have hpow_r₂ : Polynomial.X ^ (e + 1) ∣ r₂ := by
      rcases hX_u₂ with ⟨q₂, rfl⟩
      refine ⟨q₂, ?_⟩
      rw [hu₂, pow_succ]; ring
    have he_lt_m₂ : e + 1 ≤ m₂ := by
      have h1 : (Polynomial.X - Polynomial.C (0 : QbarPS)) ^ (e + 1) ∣ r₂ := by simpa using hpow_r₂
      exact (Polynomial.le_rootMultiplicity_iff hr₂_ne).mpr h1
    by_cases hr₁0 : r₁ = 0
    · have heq : e = m₂ := by dsimp only [e]; simp [hr₁0]
      omega
    · have hpow_r₁ : Polynomial.X ^ (e + 1) ∣ r₁ := by
        rcases hX_u₁ with ⟨q₁, rfl⟩
        refine ⟨q₁, ?_⟩
        rw [hu₁, pow_succ]; ring
      have he_lt_m₁ : e + 1 ≤ r₁.rootMultiplicity 0 := by
        have h1 : (Polynomial.X - Polynomial.C (0 : QbarPS)) ^ (e + 1) ∣ r₁ := by simpa using hpow_r₁
        exact (Polynomial.le_rootMultiplicity_iff hr₁0).mpr h1
      have heq : e = min (r₁.rootMultiplicity 0) m₂ := by dsimp only [e]; simp [hr₁0]
      omega
  -- Step 4: `Q_A = evalHom1 A - X_0 * evalHom1 C` and `Q_B = evalHom1 B - X_1 * evalHom1 C`
  -- lie in `ker (aeval ![x, y]) = ⟨toAlgClosure g⟩`.
  let Q_A : MvPolynomial (Fin 2) QbarPS :=
    evalHom1 A R₁ R₂ m - MvPolynomial.X 0 * evalHom1 C R₁ R₂ m
  let Q_B : MvPolynomial (Fin 2) QbarPS :=
    evalHom1 B R₁ R₂ m - MvPolynomial.X 1 * evalHom1 C R₁ R₂ m
  have hg_dvd_QA : toAlgClosure g ∣ Q_A := by
    rw [← Ideal.mem_span_singleton, ← hker]
    change MvPolynomial.aeval ![x, y] Q_A = 0
    dsimp only [Q_A]
    rw [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      aeval_evalHom1 A R₁ R₂ hA_deg hXt, aeval_evalHom1 C R₁ R₂ hC_deg hXt]
    dsimp only [x]
    field_simp [hC_alg]
    ring
  have hg_dvd_QB : toAlgClosure g ∣ Q_B := by
    rw [← Ideal.mem_span_singleton, ← hker]
    change MvPolynomial.aeval ![x, y] Q_B = 0
    dsimp only [Q_B]
    rw [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      aeval_evalHom1 B R₁ R₂ hB_deg hXt, aeval_evalHom1 C R₁ R₂ hC_deg hXt]
    dsimp only [y]
    field_simp [hC_alg]
    ring
  -- Factor `X ^ (m * e)` out of `evalPoly2 (evalHom1 P R₁ R₂ m) u_t v_t`.
  have hfactor : ∀ P : Polynomial QbarPS,
      evalPoly2 (evalHom1 P R₁ R₂ m) u_t v_t =
        Polynomial.X ^ (m * e) *
          ∑ i ∈ Finset.range (m + 1), Polynomial.C (P.coeff i) * u₁ ^ i * u₂ ^ (m - i) := by
    intro P
    rw [evalPoly2_evalHom1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    change Polynomial.C (P.coeff i) * r₁ ^ i * r₂ ^ (m - i) = _
    rw [hu₁, hu₂, mul_pow, mul_pow]
    have hexp : e * i + e * (m - i) = m * e := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hi_le, mul_comm]
    calc
      Polynomial.C (P.coeff i) * ((Polynomial.X ^ e) ^ i * u₁ ^ i) *
          ((Polynomial.X ^ e) ^ (m - i) * u₂ ^ (m - i))
        = (Polynomial.X ^ (e * i) * Polynomial.X ^ (e * (m - i))) *
            (Polynomial.C (P.coeff i) * u₁ ^ i * u₂ ^ (m - i)) := by
          rw [← pow_mul, ← pow_mul]; ring
      _ = Polynomial.X ^ (m * e) *
            (Polynomial.C (P.coeff i) * u₁ ^ i * u₂ ^ (m - i)) := by
          rw [← pow_add, hexp]
  -- Extract the vanishing at `X = 0` after canceling `X ^ (m * e)`.
  have hme_le : m * e + 1 ≤ M := by
    have h1 : m * e ≤ m * k := Nat.mul_le_mul_left m he_le_k
    omega
  have hQA_eval0 :
      (∑ i ∈ Finset.range (m + 1), A.coeff i * (u₁.eval 0) ^ i * (u₂.eval 0) ^ (m - i)) =
        α * (∑ i ∈ Finset.range (m + 1), C.coeff i * (u₁.eval 0) ^ i * (u₂.eval 0) ^ (m - i)) := by
    rcases hg_dvd_QA with ⟨W, hW⟩
    have hpow_dvd : Polynomial.X ^ (m * e + 1) ∣ evalPoly2 Q_A u_t v_t := by
      have h1 : Polynomial.X ^ (m * e + 1) ∣ evalPoly2 (toAlgClosure g) u_t v_t :=
        dvd_trans (pow_dvd_pow Polynomial.X hme_le) hS_dvd
      have h2 : evalPoly2 Q_A u_t v_t = evalPoly2 (toAlgClosure g) u_t v_t * evalPoly2 W u_t v_t := by
        rw [hW]; simp [evalPoly2]
      rw [h2]; exact dvd_mul_of_dvd_left h1 _
    have hQA_fac : evalPoly2 Q_A u_t v_t =
        Polynomial.X ^ (m * e) *
          ((∑ i ∈ Finset.range (m + 1), Polynomial.C (A.coeff i) * u₁ ^ i * u₂ ^ (m - i)) -
            u_t * (∑ i ∈ Finset.range (m + 1), Polynomial.C (C.coeff i) * u₁ ^ i * u₂ ^ (m - i))) := by
      have h1 : evalPoly2 Q_A u_t v_t =
          evalPoly2 (evalHom1 A R₁ R₂ m) u_t v_t - u_t * evalPoly2 (evalHom1 C R₁ R₂ m) u_t v_t := by
        dsimp only [Q_A, evalPoly2]
        simp
      rw [h1, hfactor A, hfactor C]; ring
    rw [hQA_fac, pow_succ] at hpow_dvd
    have hX_ne : (Polynomial.X : Polynomial QbarPS) ^ (m * e) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hX_dvd : Polynomial.X ∣
        ((∑ i ∈ Finset.range (m + 1), Polynomial.C (A.coeff i) * u₁ ^ i * u₂ ^ (m - i)) -
          u_t * (∑ i ∈ Finset.range (m + 1), Polynomial.C (C.coeff i) * u₁ ^ i * u₂ ^ (m - i))) :=
      (mul_dvd_mul_iff_left hX_ne).mp hpow_dvd
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hX_dvd
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_pow, u_t, Polynomial.eval_add, Polynomial.eval_X,
      add_zero] at hX_dvd
    exact sub_eq_zero.mp hX_dvd
  have hQB_eval0 :
      (∑ i ∈ Finset.range (m + 1), B.coeff i * (u₁.eval 0) ^ i * (u₂.eval 0) ^ (m - i)) =
        β * (∑ i ∈ Finset.range (m + 1), C.coeff i * (u₁.eval 0) ^ i * (u₂.eval 0) ^ (m - i)) := by
    rcases hg_dvd_QB with ⟨W, hW⟩
    have hpow_dvd : Polynomial.X ^ (m * e + 1) ∣ evalPoly2 Q_B u_t v_t := by
      have h1 : Polynomial.X ^ (m * e + 1) ∣ evalPoly2 (toAlgClosure g) u_t v_t :=
        dvd_trans (pow_dvd_pow Polynomial.X hme_le) hS_dvd
      have h2 : evalPoly2 Q_B u_t v_t = evalPoly2 (toAlgClosure g) u_t v_t * evalPoly2 W u_t v_t := by
        rw [hW]; simp [evalPoly2]
      rw [h2]; exact dvd_mul_of_dvd_left h1 _
    have hQB_fac : evalPoly2 Q_B u_t v_t =
        Polynomial.X ^ (m * e) *
          ((∑ i ∈ Finset.range (m + 1), Polynomial.C (B.coeff i) * u₁ ^ i * u₂ ^ (m - i)) -
            v_t * (∑ i ∈ Finset.range (m + 1), Polynomial.C (C.coeff i) * u₁ ^ i * u₂ ^ (m - i))) := by
      have h1 : evalPoly2 Q_B u_t v_t =
          evalPoly2 (evalHom1 B R₁ R₂ m) u_t v_t - v_t * evalPoly2 (evalHom1 C R₁ R₂ m) u_t v_t := by
        dsimp only [Q_B, evalPoly2]
        simp
      rw [h1, hfactor B, hfactor C]; ring
    rw [hQB_fac, pow_succ] at hpow_dvd
    have hX_ne : (Polynomial.X : Polynomial QbarPS) ^ (m * e) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hX_dvd : Polynomial.X ∣
        ((∑ i ∈ Finset.range (m + 1), Polynomial.C (B.coeff i) * u₁ ^ i * u₂ ^ (m - i)) -
          v_t * (∑ i ∈ Finset.range (m + 1), Polynomial.C (C.coeff i) * u₁ ^ i * u₂ ^ (m - i))) :=
      (mul_dvd_mul_iff_left hX_ne).mp hpow_dvd
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at hX_dvd
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_C, Polynomial.eval_pow, v_t, Polynomial.eval_add, hS0, add_zero] at hX_dvd
    exact sub_eq_zero.mp hX_dvd
  -- Step 5: Split on `u₂.eval 0 = 0` vs `u₂.eval 0 ≠ 0`.
  by_cases hu₂0 : u₂.eval 0 = 0
  · exfalso
    have hu₁_ne : u₁.eval 0 ≠ 0 := by
      rcases hu_nz with h | h
      · exact h
      · exact absurd hu₂0 h
    rw [hu₂0, eval_sum_hom_of_u2_zero, eval_sum_hom_of_u2_zero] at hQA_eval0
    rw [hu₂0, eval_sum_hom_of_u2_zero, eval_sum_hom_of_u2_zero] at hQB_eval0
    have hpow_ne : (u₁.eval 0) ^ m ≠ 0 := pow_ne_zero m hu₁_ne
    have hAm : A.coeff m = α * C.coeff m :=
      mul_right_cancel₀ hpow_ne (by linear_combination hQA_eval0)
    have hBm : B.coeff m = β * C.coeff m :=
      mul_right_cancel₀ hpow_ne (by linear_combination hQB_eval0)
    rcases hnot_inf with hCm0 | hratio
    · rw [hCm0, mul_zero] at hAm hBm
      rcases hlead with h | h | h
      · exact h hAm
      · exact h hBm
      · exact h hCm0
    · by_cases hCm0 : C.coeff m = 0
      · rw [hCm0, mul_zero] at hAm hBm
        rcases hlead with h | h | h
        · exact h hAm
        · exact h hBm
        · exact h hCm0
      · exact hratio (by rw [hAm, mul_div_cancel_right₀ _ hCm0])
  · let r : QbarPS := u₁.eval 0 / u₂.eval 0
    rw [eval_sum_hom_of_u2_ne_zero A hA_deg hu₂0,
      eval_sum_hom_of_u2_ne_zero C hC_deg hu₂0] at hQA_eval0
    rw [eval_sum_hom_of_u2_ne_zero B hB_deg hu₂0,
      eval_sum_hom_of_u2_ne_zero C hC_deg hu₂0] at hQB_eval0
    have hpow_ne : (u₂.eval 0) ^ m ≠ 0 := pow_ne_zero m hu₂0
    have hAr : A.eval r = α * C.eval r :=
      mul_left_cancel₀ hpow_ne (by linear_combination hQA_eval0)
    have hBr : B.eval r = β * C.eval r :=
      mul_left_cancel₀ hpow_ne (by linear_combination hQB_eval0)
    have hCr : C.eval r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hAr hBr
      exact hbp r ⟨hAr, hBr, h0⟩
    exact ⟨r, hCr, by rw [hAr, mul_div_cancel_right₀ _ hCr],
      by rw [hBr, mul_div_cancel_right₀ _ hCr]⟩

/-! ### 2. Lifting Smooth Vertical-Line Sections to Distinct Preimages -/

/-- The univariate derivative of `h_c(Y) = g(c, Y)` evaluated at `β ∈ ℚ̄` equals the bivariate
partial derivative `(∂_Y g)(c, β)`. -/
lemma deriv_section_eq_pderiv_one (g : IntBivPoly) (c : ℤ) (β : QbarPS) :
    (Polynomial.derivative
      (((bivToPolyYHom g).map (Polynomial.evalRingHom c)).map (Int.castRingHom QbarPS))).eval β =
      MvPolynomial.eval ![(c : QbarPS), β] (MvPolynomial.pderiv 1 (toAlgClosure g)) := by
  have hmap : ((bivToPolyYHom g).map (Polynomial.evalRingHom c)).map (Int.castRingHom QbarPS) =
      MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X] (toAlgClosure g) := by
    let lhs : IntBivPoly →+* Polynomial QbarPS :=
      (Polynomial.mapRingHom (Int.castRingHom QbarPS)).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom c)).comp bivToPolyYHom)
    let rhs : IntBivPoly →+* Polynomial QbarPS :=
      (MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X]).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom QbarPS))
    change lhs g = rhs g
    have hEq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [lhs, rhs, bivToPolyYHom]
      · intro i
        fin_cases i
        · simp [lhs, rhs, bivToPolyYHom]
        · simp [lhs, rhs, bivToPolyYHom]
    exact RingHom.congr_fun hEq g
  rw [hmap]
  have hderiv : ∀ P : MvPolynomial (Fin 2) QbarPS,
      Polynomial.derivative (MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X] P) =
        MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X] (MvPolynomial.pderiv 1 P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq =>
      rw [map_add, Polynomial.derivative_add, map_add, map_add, ihp, ihq]
    | mul_X p i ihp =>
      fin_cases i
      · change Polynomial.derivative
          (MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X] (p * MvPolynomial.X 0)) =
          MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X]
            (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.derivative_mul,
          Polynomial.derivative_C, mul_zero, add_zero, ihp, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp
      · change Polynomial.derivative
          (MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X] (p * MvPolynomial.X 1)) =
          MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X]
            (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
        rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
          Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, ihp, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self]
        simp
  rw [hderiv]
  have hcomp : (Polynomial.evalRingHom β).comp
      (MvPolynomial.aeval ![Polynomial.C (c : QbarPS), Polynomial.X]).toRingHom =
      MvPolynomial.eval ![(c : QbarPS), β] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp
  exact RingHom.congr_fun hcomp (MvPolynomial.pderiv 1 (toAlgClosure g))

/-- **Single Smooth Section Preimage Lifting**:
Given a smooth vertical-line section `(c, h_c)` avoiding `x₀` and the possible affine image of
`t = ∞`, lifts its `g.degreeOf 1` distinct roots in `ℚ̄` to a `Finset` `S_c` of `g.degreeOf 1`
distinct preimages `r ∈ ℚ̄` such that every `r ∈ S_c` satisfies:
- `C.eval r ≠ 0`, `A.eval r / C.eval r = c`, `Polynomial.aeval (B.eval r / C.eval r) h_c = 0`,
- `r ≠ t₀`, `D_adj.eval r ≠ 0`,
- and every homogeneous degree-`k` form `P` in `ker (sectionModMatrix k c h_c)` satisfies
  `(X - C r) ∣ P(A, B, C)`. -/
theorem exists_preimages_of_smooth_section
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d)
    {A B C D_adj : Polynomial QbarPS}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hlead : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 ∨ C.coeff m ≠ 0)
    (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarPS, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hbirat : IntermediateField.adjoin QbarPS
      ({algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C} :
        Set QbarFunPS) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C]
      (toAlgClosure g) = 0)
    (hD_dvd0 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 0 ((homogBiv g d).map (Int.castRingHom QbarPS))))
    (hD_dvd1 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarPS))))
    {t₀ : QbarPS} {x₀ : ℤ}
    (_hC_t₀ : C.eval t₀ ≠ 0) (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarPS))
    {c : ℤ} (hc_ne_x₀ : c ≠ x₀)
    (hnot_inf : C.coeff m = 0 ∨ A.coeff m / C.coeff m ≠ (c : QbarPS))
    (h_c_deg : ((bivToPolyYHom g).map (Polynomial.evalRingHom c)).natDegree = g.degreeOf 1)
    (h_c_smooth : ∀ β : QbarPS,
      Polynomial.aeval β ((bivToPolyYHom g).map (Polynomial.evalRingHom c)) = 0 →
        MvPolynomial.aeval ![(c : QbarPS), β] g = 0 ∧
        (Polynomial.derivative
          (((bivToPolyYHom g).map (Polynomial.evalRingHom c)).map (Int.castRingHom QbarPS))).eval β ≠ 0)
    {roots : Finset QbarPS} (hroots_card : roots.card = g.degreeOf 1)
    (hroots_mem : ∀ β ∈ roots,
      Polynomial.aeval β ((bivToPolyYHom g).map (Polynomial.evalRingHom c)) = 0) :
    let h_c : ℤ[X] := (bivToPolyYHom g).map (Polynomial.evalRingHom c)
    ∃ S_c : Finset QbarPS,
      S_c.card = g.degreeOf 1 ∧
      t₀ ∉ S_c ∧
      (∀ r ∈ S_c, C.eval r ≠ 0 ∧ A.eval r / C.eval r = (c : QbarPS) ∧
        Polynomial.aeval (B.eval r / C.eval r) h_c = 0 ∧ D_adj.eval r ≠ 0) ∧
      (∀ (k : ℕ) (P : IntTernPoly), P.IsHomogeneous k →
        sectionModMatrix k c h_c *ᵥ vecOfTernPoly k P = 0 →
        ∀ r ∈ S_c, Polynomial.X - Polynomial.C r ∣
          MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarPS))) := by
  classical
  intro h_c
  -- For each `β ∈ roots`, choose a finite preimage `r = lift β ∈ ℚ̄`.
  have hlift_ex : ∀ β : QbarPS, β ∈ roots →
      ∃ r : QbarPS, C.eval r ≠ 0 ∧ A.eval r / C.eval r = (c : QbarPS) ∧
        B.eval r / C.eval r = β := by
    intro β hβ
    have hsm := h_c_smooth β (hroots_mem β hβ)
    have hg0 : MvPolynomial.eval ![(c : QbarPS), β] (toAlgClosure g) = 0 := by
      have h1 : MvPolynomial.eval ![(c : QbarPS), β] (toAlgClosure g) =
          MvPolynomial.aeval ![(c : QbarPS), β] g := by
        unfold toAlgClosure
        rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
        rfl
      rw [h1]; exact hsm.1
    have hdY : MvPolynomial.eval ![(c : QbarPS), β] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0 := by
      rw [← deriv_section_eq_pderiv_one g c β]
      exact hsm.2
    exact exists_finite_preimage_of_nonsingular_dY hg hdegX hdegY hA_deg hB_deg hC_deg hlead
      hC_ne hbp hbirat hon hg0 hdY hnot_inf
  let lift : QbarPS → QbarPS := fun β =>
    if hβ : β ∈ roots then Classical.choose (hlift_ex β hβ) else 0
  have hlift_spec : ∀ β (hβ : β ∈ roots),
      C.eval (lift β) ≠ 0 ∧ A.eval (lift β) / C.eval (lift β) = (c : QbarPS) ∧
        B.eval (lift β) / C.eval (lift β) = β := by
    intro β hβ
    simp only [lift, hβ, ↓reduceDIte]
    exact Classical.choose_spec (hlift_ex β hβ)
  let S_c : Finset QbarPS := roots.image lift
  have hlift_inj : Set.InjOn lift roots := by
    intro β₁ hβ₁ β₂ hβ₂ heq
    have h1 := (hlift_spec β₁ hβ₁).2.2
    have h2 := (hlift_spec β₂ hβ₂).2.2
    rw [← h1, ← h2, heq]
  have hS_card : S_c.card = g.degreeOf 1 := by
    rw [Finset.card_image_of_injOn hlift_inj, hroots_card]
  have hS_props : ∀ r ∈ S_c, C.eval r ≠ 0 ∧ A.eval r / C.eval r = (c : QbarPS) ∧
      Polynomial.aeval (B.eval r / C.eval r) h_c = 0 ∧ D_adj.eval r ≠ 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨β, hβ, rfl⟩
    obtain ⟨hCr, hAr, hBr⟩ := hlift_spec β hβ
    have hβ_root : Polynomial.aeval β h_c = 0 := hroots_mem β hβ
    have hsm := h_c_smooth β hβ_root
    have hdY : MvPolynomial.eval ![(c : QbarPS), β] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0 := by
      rw [← deriv_section_eq_pderiv_one g c β]
      exact hsm.2
    have hDr : D_adj.eval (lift β) ≠ 0 :=
      conductor_eval_ne_zero_of_nonsingular hd hD_dvd0 hD_dvd1 hCr hAr hBr (Or.inr hdY)
    exact ⟨hCr, hAr, by rw [hBr]; exact hβ_root, hDr⟩
  have ht₀_not : t₀ ∉ S_c := by
    intro ht₀
    have hAr := (hS_props t₀ ht₀).2.1
    rw [hx₀] at hAr
    exact hc_ne_x₀ (Int.cast_injective hAr.symm)
  refine ⟨S_c, hS_card, ht₀_not, hS_props, ?_⟩
  intro k P hP hker r hr
  obtain ⟨hCr, hAr, hBr_root, _⟩ := hS_props r hr
  have hr_deg : 1 ≤ h_c.natDegree := by rw [h_c_deg]; exact hdegY
  exact sectionModMatrix_dvd_pullback hr_deg hP hker hCr hAr rfl hBr_root

/-! ### 3. Iterated Multi-Section Construction and Polynomial Bit-Size Bound -/

/-- **Iterated Smooth Vertical-Line Sections**:
Given `g` absolutely irreducible with `1 ≤ g.degreeOf 1`, `g.totalDegree = d`, `maxCoeff2 g ≤ HF`,
and any initial forbidden set `badX₀ : Finset ℤ`, iterating `exists_smooth_vertical_line_section`
`q` times produces `q` distinct nonnegative integers `cs : Fin q → ℤ` avoiding `badX₀`, each
bounded by `(2 * d - 1) * d + d + badX₀.card + q + 1`, together with their smooth vertical-line
polynomials `hs : Fin q → ℤ[X]` of common degree `g.degreeOf 1`. -/
theorem exists_multi_smooth_sections
    {g : IntBivPoly} {d HF : ℕ}
    (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (badX₀ : Finset ℤ) (q : ℕ) :
    ∃ (cs : Fin q → ℤ),
      Function.Injective cs ∧
      (∀ t : Fin q, (cs t).natAbs ≤ (2 * d - 1) * d + d + badX₀.card + q + 1) ∧
      (∀ t : Fin q, cs t ∉ badX₀) ∧
      let hs : Fin q → ℤ[X] := fun t => (bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))
      (∀ t : Fin q, (hs t).natDegree = g.degreeOf 1) ∧
      (∀ t : Fin q, maxCoeff1 (hs t) ≤
        (d + 1) * HF * (max 1 ((2 * d - 1) * d + d + badX₀.card + q + 1)) ^ d) ∧
      (∀ t : Fin q, ∀ β : QbarPS, Polynomial.aeval β (hs t) = 0 →
        MvPolynomial.aeval ![(cs t : QbarPS), β] g = 0 ∧
        (Polynomial.derivative ((hs t).map (Int.castRingHom QbarPS))).eval β ≠ 0) ∧
      (∀ t : Fin q, ∃ roots : Finset QbarPS, roots.card = g.degreeOf 1 ∧
        ∀ β ∈ roots, Polynomial.aeval β (hs t) = 0) := by
  classical
  induction q with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ q ih =>
    obtain ⟨cs_prev, hinj_prev, hbd_prev, hnot_prev, hdeg_prev, hmc_prev, hsm_prev, hrt_prev⟩ := ih
    let prevSet : Finset ℤ := Finset.univ.image cs_prev
    let badX_next : Finset ℤ := badX₀ ∪ prevSet
    have hcard_next : badX_next.card ≤ badX₀.card + q := by
      calc
        badX_next.card ≤ badX₀.card + prevSet.card := Finset.card_union_le _ _
        _ ≤ badX₀.card + (Finset.univ : Finset (Fin q)).card :=
            Nat.add_le_add_left Finset.card_image_le _
        _ = badX₀.card + q := by simp
    obtain ⟨c_new, hc_le, hc_not_bad, hc_deg, hc_coeff, hc_sm, hc_rt⟩ :=
      exists_smooth_vertical_line_section hg hdegY hd hHF badX_next
    let cs : Fin (q + 1) → ℤ := Fin.snoc cs_prev (c_new : ℤ)
    have hbound_new : c_new ≤ (2 * d - 1) * d + d + badX₀.card + (q + 1) + 1 := by omega
    have hinj : Function.Injective cs := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij
          exfalso
          simp only [cs, Fin.snoc_last, Fin.snoc_castSucc] at hij
          apply hc_not_bad
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hij.symm⟩
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij
          exfalso
          simp only [cs, Fin.snoc_last, Fin.snoc_castSucc] at hij
          apply hc_not_bad
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hij⟩
        · intro hij
          simp only [cs, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hinj_prev hij)
    have hbd : ∀ t : Fin (q + 1),
        (cs t).natAbs ≤ (2 * d - 1) * d + d + badX₀.card + (q + 1) + 1 := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last, Int.natAbs_natCast]; exact hbound_new
      · simp only [cs, Fin.snoc_castSucc]
        exact le_trans (hbd_prev t') (by omega)
    have hnot : ∀ t : Fin (q + 1), cs t ∉ badX₀ := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last]
        exact fun h => hc_not_bad (Finset.mem_union_left _ h)
      · simp only [cs, Fin.snoc_castSucc]
        exact hnot_prev t'
    have hdeg : ∀ t : Fin (q + 1),
        ((bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))).natDegree = g.degreeOf 1 := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last]; exact hc_deg
      · simp only [cs, Fin.snoc_castSucc]; exact hdeg_prev t'
    have hmc : ∀ t : Fin (q + 1),
        maxCoeff1 ((bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))) ≤
          (d + 1) * HF * (max 1 ((2 * d - 1) * d + d + badX₀.card + (q + 1) + 1)) ^ d := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last]
        unfold maxCoeff1
        apply Finset.sup_le
        intro j _
        exact le_trans (hc_coeff j) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (max_le_max_left 1 hbound_new) d))
      · simp only [cs, Fin.snoc_castSucc]
        exact le_trans (hmc_prev t') (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (max_le_max_left 1 (by omega)) d))
    have hsm : ∀ t : Fin (q + 1), ∀ β : QbarPS,
        Polynomial.aeval β ((bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))) = 0 →
        MvPolynomial.aeval ![(cs t : QbarPS), β] g = 0 ∧
        (Polynomial.derivative
          (((bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))).map
            (Int.castRingHom QbarPS))).eval β ≠ 0 := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last]; exact hc_sm
      · simp only [cs, Fin.snoc_castSucc]; exact hsm_prev t'
    have hrt : ∀ t : Fin (q + 1), ∃ roots : Finset QbarPS, roots.card = g.degreeOf 1 ∧
        ∀ β ∈ roots,
          Polynomial.aeval β ((bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))) = 0 := by
      intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp only [cs, Fin.snoc_last]; exact hc_rt
      · simp only [cs, Fin.snoc_castSucc]; exact hrt_prev t'
    exact ⟨cs, hinj, hbd, hnot, hdeg, hmc, hsm, hrt⟩

/-- **Multi-Section Basepoint Matrix and Preimage System**:
Given an absolutely irreducible curve `g` (`totalDegree = d`, `maxCoeff2 g ≤ HF`), a degree-`m`
basepoint-free birational `ℚ̄`-parametrization `(A, B, C)` with Wronskian conductor `D_adj`
and finite lift `t₀` of `(x₀, y₀)`, and any `k, q : ℕ`, constructs:
- an integer matrix `A_base : Matrix (Fin (q * g.degreeOf 1)) (Fin (ternMonoms k).card) ℤ`,
- an explicit entry bound `H_base` depending only on `k, d, q, HF` (independent of `(A, B, C)`
  and `(x₀, y₀)`),
- a `Finset QbarPS` `S` of exact cardinality `q * g.degreeOf 1` with `t₀ ∉ S` and
  `∀ r ∈ S, D_adj.eval r ≠ 0`,
such that every homogeneous degree-`k` form `P` in `ker A_base` satisfies
`∀ r ∈ S, (X - C r) ∣ P(A, B, C)`. -/
theorem exists_multi_section_basepoint_system
    {g : IntBivPoly} {d HF m : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    {A B C D_adj : Polynomial QbarPS}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hlead : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 ∨ C.coeff m ≠ 0)
    (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarPS, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hbirat : IntermediateField.adjoin QbarPS
      ({algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C} :
        Set QbarFunPS) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarPS) QbarFunPS A / algebraMap (Polynomial QbarPS) QbarFunPS C,
        algebraMap (Polynomial QbarPS) QbarFunPS B / algebraMap (Polynomial QbarPS) QbarFunPS C]
      (toAlgClosure g) = 0)
    (hD_dvd0 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 0 ((homogBiv g d).map (Int.castRingHom QbarPS))))
    (hD_dvd1 : D_adj ∣ MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarPS))))
    {t₀ : QbarPS} {x₀ : ℤ}
    (_hC_t₀ : C.eval t₀ ≠ 0) (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarPS))
    (k q : ℕ) :
    let C_max : ℕ := (2 * d - 1) * d + d + 2 + q + 1
    let H_sec : ℕ := (d + 1) * HF * (max 1 C_max) ^ d
    let H_base : ℕ := (max 1 C_max) ^ k * (2 * max 1 H_sec) ^ k
    ∃ (A_base : Matrix (Fin (q * g.degreeOf 1)) (Fin (ternMonoms k).card) ℤ)
      (S : Finset QbarPS),
      (∀ idx j, (A_base idx j).natAbs ≤ H_base) ∧
      S.card = q * g.degreeOf 1 ∧
      t₀ ∉ S ∧
      (∀ r ∈ S, D_adj.eval r ≠ 0) ∧
      (∀ P : IntTernPoly, P.IsHomogeneous k →
        A_base *ᵥ vecOfTernPoly k P = 0 →
        ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣
          MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarPS))) := by
  classical
  intro C_max H_sec H_base
  -- Build the tiny forbidden set `badX₀` of cardinality `≤ 2` containing `x₀` and (if integral)
  -- `A.coeff m / C.coeff m`.
  let badX₀ : Finset ℤ :=
    if h : ∃ c_inf : ℤ, C.coeff m ≠ 0 ∧ A.coeff m / C.coeff m = (c_inf : QbarPS)
    then {x₀, Classical.choose h}
    else {x₀}
  have hbad_card : badX₀.card ≤ 2 := by
    dsimp only [badX₀]
    split_ifs
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
    · simp
  have hx₀_mem : x₀ ∈ badX₀ := by
    dsimp only [badX₀]
    split_ifs <;> simp
  have hnot_inf_of_not_mem : ∀ c : ℤ, c ∉ badX₀ →
      C.coeff m = 0 ∨ A.coeff m / C.coeff m ≠ (c : QbarPS) := by
    intro c hc
    by_cases hCm : C.coeff m = 0
    · exact Or.inl hCm
    · right
      intro heq
      have hex : ∃ c_inf : ℤ, C.coeff m ≠ 0 ∧ A.coeff m / C.coeff m = (c_inf : QbarPS) :=
        ⟨c, hCm, heq⟩
      have hspec := Classical.choose_spec hex
      have hceq : c = Classical.choose hex := Int.cast_injective (heq.symm.trans hspec.2)
      apply hc
      simp [badX₀, hex, hceq]
  obtain ⟨cs, hinj, hbd, hnot, hdeg, hmc, hsm, hrt⟩ :=
    exists_multi_smooth_sections hg hdegY hd hHF badX₀ q
  let hs : Fin q → ℤ[X] := fun t => (bivToPolyYHom g).map (Polynomial.evalRingHom (cs t))
  have hbd' : ∀ t : Fin q, (cs t).natAbs ≤ C_max := fun t => le_trans (hbd t) (by omega)
  have hmc' : ∀ t : Fin q, maxCoeff1 (hs t) ≤ H_sec := fun t =>
    le_trans (hmc t) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le_max_left 1 (by omega)) d))
  let A_base : Matrix (Fin (q * g.degreeOf 1)) (Fin (ternMonoms k).card) ℤ :=
    multiSectionModMatrix k q (g.degreeOf 1) cs hs hdeg
  have hA_bound : ∀ idx j, (A_base idx j).natAbs ≤ H_base :=
    multiSectionModMatrix_entry_bound k q (g.degreeOf 1) C_max H_sec cs hs hdeg hbd' hmc'
  -- Lift each section `t : Fin q` to its `g.degreeOf 1` distinct preimages `S_t`.
  have hsec_lift : ∀ t : Fin q,
      ∃ S_t : Finset QbarPS,
        S_t.card = g.degreeOf 1 ∧
        t₀ ∉ S_t ∧
        (∀ r ∈ S_t, C.eval r ≠ 0 ∧ A.eval r / C.eval r = (cs t : QbarPS) ∧
          Polynomial.aeval (B.eval r / C.eval r) (hs t) = 0 ∧ D_adj.eval r ≠ 0) ∧
        (∀ P : IntTernPoly, P.IsHomogeneous k →
          sectionModMatrix k (cs t) (hs t) *ᵥ vecOfTernPoly k P = 0 →
          ∀ r ∈ S_t, Polynomial.X - Polynomial.C r ∣
            MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarPS))) := by
    intro t
    obtain ⟨roots, hrcard, hrmem⟩ := hrt t
    have hc_ne_x₀ : cs t ≠ x₀ := fun heq => hnot t (heq ▸ hx₀_mem)
    obtain ⟨S_t, hSc, ht₀, hSp, hSdvd⟩ := exists_preimages_of_smooth_section
      hg hdegX hdegY hd hA_deg hB_deg hC_deg hlead hC_ne hbp hbirat hon hD_dvd0 hD_dvd1
      _hC_t₀ hx₀ hc_ne_x₀ (hnot_inf_of_not_mem (cs t) (hnot t)) (hdeg t) (hsm t) hrcard hrmem
    exact ⟨S_t, hSc, ht₀, hSp, fun P hP hker => hSdvd k P hP hker⟩
  let S_fam : Fin q → Finset QbarPS := fun t => Classical.choose (hsec_lift t)
  have hS_fam_spec : ∀ t : Fin q,
      (S_fam t).card = g.degreeOf 1 ∧
      t₀ ∉ S_fam t ∧
      (∀ r ∈ S_fam t, C.eval r ≠ 0 ∧ A.eval r / C.eval r = (cs t : QbarPS) ∧
        Polynomial.aeval (B.eval r / C.eval r) (hs t) = 0 ∧ D_adj.eval r ≠ 0) ∧
      (∀ P : IntTernPoly, P.IsHomogeneous k →
        sectionModMatrix k (cs t) (hs t) *ᵥ vecOfTernPoly k P = 0 →
        ∀ r ∈ S_fam t, Polynomial.X - Polynomial.C r ∣
          MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarPS))) :=
    fun t => Classical.choose_spec (hsec_lift t)
  -- Distinct sections have pairwise disjoint preimage sets (separated by `A(r) / C(r) = cs t`).
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) S_fam := by
    intro t₁ _ t₂ _ hne
    change Disjoint (S_fam t₁) (S_fam t₂)
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := (hS_fam_spec t₁).2.2.1 r hr₁
    have h2 := (hS_fam_spec t₂).2.2.1 r hr₂
    have heq : (cs t₁ : QbarPS) = (cs t₂ : QbarPS) := h1.2.1.symm.trans h2.2.1
    exact hne (hinj (Int.cast_injective heq))
  let S : Finset QbarPS := Finset.univ.biUnion S_fam
  have hS_card : S.card = q * g.degreeOf 1 := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∑ t : Fin q, (S_fam t).card = ∑ _t : Fin q, g.degreeOf 1 :=
      Finset.sum_congr rfl fun t _ => (hS_fam_spec t).1
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have ht₀_not : t₀ ∉ S := by
    intro ht₀
    rcases Finset.mem_biUnion.mp ht₀ with ⟨t, _, ht⟩
    exact (hS_fam_spec t).2.1 ht
  have hS_avoid : ∀ r ∈ S, D_adj.eval r ≠ 0 := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨t, _, ht⟩
    exact ((hS_fam_spec t).2.2.1 r ht).2.2.2
  have hS_dvd : ∀ P : IntTernPoly, P.IsHomogeneous k →
      A_base *ᵥ vecOfTernPoly k P = 0 →
      ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣
        MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarPS)) := by
    intro P hP hker r hr
    rcases Finset.mem_biUnion.mp hr with ⟨t, _, ht⟩
    have hker_t := sectionModMatrix_mulVec_eq_zero_of_multi hdeg hker t
    exact (hS_fam_spec t).2.2.2 P hP hker_t r ht
  exact ⟨A_base, S, hA_bound, hS_card, ht₀_not, hS_avoid, hS_dvd⟩

end Smale5
