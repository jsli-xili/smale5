/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointStep34Auto

/-! # Rational equations for the adjoint conic

A rational linear retraction transfers the conic equation and the identities for its
birational inverse from the algebraic closure to the rationals.
-/

namespace Smale5

open Polynomial

private abbrev QbarR := AlgebraicNumbers
private abbrev QbarFunR := RatFunc QbarR

/-! ### 1. `ℚ`-Linear Retraction `ℚ̄ →ₗ[ℚ] ℚ` and Coefficientwise Polynomial Retraction -/

/-- There exists a `ℚ`-linear retraction `π : ℚ̄ →ₗ[ℚ] ℚ` satisfying `π 1 = 1`. -/
theorem exists_ratLinear_retract_qbar :
    ∃ π : QbarR →ₗ[ℚ] ℚ, π 1 = 1 := by
  have hinj : Function.Injective (Algebra.linearMap ℚ QbarR) :=
    (algebraMap ℚ QbarR).injective
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ QbarR).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨π, ?_⟩
  have h1 := LinearMap.congr_fun hπ (1 : ℚ)
  simpa using h1

/-- Coefficientwise `ℚ`-linear retraction `MvPolynomial σ ℚ̄ → MvPolynomial σ ℚ`. -/
noncomputable def mapCoeffRetract {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    (P : MvPolynomial σ QbarR) : MvPolynomial σ ℚ :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (π (P.coeff e))

lemma coeff_mapCoeffRetract {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    (P : MvPolynomial σ QbarR) (e : σ →₀ ℕ) :
    (mapCoeffRetract π P).coeff e = π (P.coeff e) := by
  classical
  unfold mapCoeffRetract
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp [MvPolynomial.coeff_monomial]
    · intro e' _ hne
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot; exact absurd he hnot
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    apply Finset.sum_eq_zero
    intro e' he'
    have hne : e' ≠ e := fun h => he (h ▸ he')
    simp [MvPolynomial.coeff_monomial, hne]

lemma mapCoeffRetract_zero {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ) :
    mapCoeffRetract π (0 : MvPolynomial σ QbarR) = 0 := by
  ext e; simp [coeff_mapCoeffRetract]

lemma mapCoeffRetract_add {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ) (P Q : MvPolynomial σ QbarR) :
    mapCoeffRetract π (P + Q) = mapCoeffRetract π P + mapCoeffRetract π Q := by
  ext e; simp [coeff_mapCoeffRetract, map_add]

lemma mapCoeffRetract_sub {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ) (P Q : MvPolynomial σ QbarR) :
    mapCoeffRetract π (P - Q) = mapCoeffRetract π P - mapCoeffRetract π Q := by
  ext e; simp [coeff_mapCoeffRetract, map_sub]

lemma mapCoeffRetract_sum {σ ι : Type*} (π : QbarR →ₗ[ℚ] ℚ) (s : Finset ι)
    (f : ι → MvPolynomial σ QbarR) :
    mapCoeffRetract π (∑ i ∈ s, f i) = ∑ i ∈ s, mapCoeffRetract π (f i) := by
  ext e
  simp only [coeff_mapCoeffRetract, MvPolynomial.coeff_sum, map_sum]

lemma mapCoeffRetract_isHomogeneous {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    {P : MvPolynomial σ QbarR} {m : ℕ} (hP : P.IsHomogeneous m) :
    (mapCoeffRetract π P).IsHomogeneous m := by
  intro e he
  rw [coeff_mapCoeffRetract] at he
  have hPe : P.coeff e ≠ 0 := fun h0 => he (by rw [h0, map_zero])
  exact hP hPe

lemma mapCoeffRetract_C_mul_map_rat {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    (c : QbarR) (A : MvPolynomial σ ℚ) :
    mapCoeffRetract π (MvPolynomial.C c * A.map (algebraMap ℚ QbarR)) =
      MvPolynomial.C (π c) * A := by
  ext e
  rw [coeff_mapCoeffRetract, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_map, mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma mapCoeffRetract_map_rat_mul {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    (A : MvPolynomial σ ℚ) (B : MvPolynomial σ QbarR) :
    mapCoeffRetract π (A.map (algebraMap ℚ QbarR) * B) = A * mapCoeffRetract π B := by
  classical
  ext e
  rw [coeff_mapCoeffRetract, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [MvPolynomial.coeff_map, coeff_mapCoeffRetract, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma mapCoeffRetract_mul_map_rat {σ : Type*} (π : QbarR →ₗ[ℚ] ℚ)
    (B : MvPolynomial σ QbarR) (A : MvPolynomial σ ℚ) :
    mapCoeffRetract π (B * A.map (algebraMap ℚ QbarR)) = mapCoeffRetract π B * A := by
  rw [mul_comm, mapCoeffRetract_map_rat_mul, mul_comm]

lemma eval_mapCoeffRetract {σ : Type*} [Fintype σ] (π : QbarR →ₗ[ℚ] ℚ) (q : σ → ℚ)
    (B : MvPolynomial σ QbarR) :
    MvPolynomial.eval q (mapCoeffRetract π B) =
      π (MvPolynomial.eval (fun i => (algebraMap ℚ QbarR) (q i)) B) := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum]
  have hsub : (mapCoeffRetract π B).support ⊆ B.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff, coeff_mapCoeffRetract] at he
    rw [MvPolynomial.mem_support_iff]
    exact fun h0 => he (by rw [h0, map_zero])
  rw [Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro e _
    rw [coeff_mapCoeffRetract]
    have hprod : (∏ i : σ, (algebraMap ℚ QbarR) (q i) ^ e i) =
        (algebraMap ℚ QbarR) (∏ i : σ, q i ^ e i) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _; rw [map_pow]
    rw [hprod, mul_comm (B.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro e _ hnot
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]

lemma mapCoeffRetract_aeval_rat (π : QbarR →ₗ[ℚ] ℚ)
    (P₀ P₁ P₂ : MvPolynomial (Fin 3) ℚ) (ψ : MvPolynomial (Fin 3) QbarR) :
    mapCoeffRetract π (MvPolynomial.aeval
      ![P₀.map (algebraMap ℚ QbarR), P₁.map (algebraMap ℚ QbarR), P₂.map (algebraMap ℚ QbarR)] ψ) =
      MvPolynomial.aeval ![P₀, P₁, P₂] (mapCoeffRetract π ψ) := by
  classical
  rw [MvPolynomial.as_sum ψ]
  conv_lhs => rw [map_sum, mapCoeffRetract_sum]
  conv_rhs => rw [mapCoeffRetract_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hret_mon : mapCoeffRetract π (MvPolynomial.monomial e (ψ.coeff e)) =
      MvPolynomial.monomial e (π (ψ.coeff e)) := by
    ext e'
    rw [coeff_mapCoeffRetract, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  rw [hret_mon, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
  have hprod : (e.prod fun i k =>
      ![P₀.map (algebraMap ℚ QbarR), P₁.map (algebraMap ℚ QbarR), P₂.map (algebraMap ℚ QbarR)] i ^ k) =
      (e.prod fun i k => ![P₀, P₁, P₂] i ^ k).map (algebraMap ℚ QbarR) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp [map_mul, map_pow]
  rw [hprod]
  exact mapCoeffRetract_C_mul_map_rat π (ψ.coeff e) _

/-! ### 2. `ℚ̄ → ℚ` Descent for Step 3 Conic Relation and Step 3b Birational Inverse -/

/-- **Step 3 `ℚ̄ → ℚ` Descent**:
If `(P₀, P₁, P₂)` satisfies a nontrivial homogeneous quadratic relation modulo `F` over `ℚ̄`,
then it satisfies one over `ℚ`. -/
theorem exists_rat_conic_rel_of_exists_qbar
    {F P₀ P₁ P₂ : IntTernPoly} {d k : ℕ}
    (hqbar : ∃ (q : Fin 6 → QbarR) (RQ : MvPolynomial (Fin 3) QbarR),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fB : IntTernPoly →+* MvPolynomial (Fin 3) QbarR := MvPolynomial.map (Int.castRingHom QbarR)
      MvPolynomial.C (q 0) * (fB P₀ * fB P₀) +
      MvPolynomial.C (q 1) * (fB P₀ * fB P₁) +
      MvPolynomial.C (q 2) * (fB P₁ * fB P₁) +
      MvPolynomial.C (q 3) * (fB P₀ * fB P₂) +
      MvPolynomial.C (q 4) * (fB P₁ * fB P₂) +
      MvPolynomial.C (q 5) * (fB P₂ * fB P₂) = fB F * RQ) :
    ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ F * RQ := by
  rcases hqbar with ⟨q, RQ, hq_ne, hRQ_hom, hrel⟩
  have hex_j : ∃ j : Fin 6, q j ≠ 0 := by
    by_contra hall; push Not at hall; exact hq_ne (funext hall)
  rcases hex_j with ⟨j₀, hj₀⟩
  obtain ⟨π, hπ1⟩ := exists_ratLinear_retract_qbar
  let inv : QbarR := (q j₀)⁻¹
  let q' : Fin 6 → QbarR := fun j => inv * q j
  let RQ' : MvPolynomial (Fin 3) QbarR := MvPolynomial.C inv * RQ
  have hRQ'_hom : RQ'.IsHomogeneous (2 * k - d) := by
    simpa [RQ', zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) inv).mul hRQ_hom
  let fB : IntTernPoly →+* MvPolynomial (Fin 3) QbarR := MvPolynomial.map (Int.castRingHom QbarR)
  have hrel' :
      MvPolynomial.C (q' 0) * (fB P₀ * fB P₀) +
      MvPolynomial.C (q' 1) * (fB P₀ * fB P₁) +
      MvPolynomial.C (q' 2) * (fB P₁ * fB P₁) +
      MvPolynomial.C (q' 3) * (fB P₀ * fB P₂) +
      MvPolynomial.C (q' 4) * (fB P₁ * fB P₂) +
      MvPolynomial.C (q' 5) * (fB P₂ * fB P₂) = fB F * RQ' := by
    dsimp only [q', RQ']
    have hmul := congrArg (fun T => MvPolynomial.C inv * T) hrel
    simp only [mul_add, ← mul_assoc, ← MvPolynomial.C_mul] at hmul
    calc MvPolynomial.C (inv * q 0) * (fB P₀ * fB P₀) +
          MvPolynomial.C (inv * q 1) * (fB P₀ * fB P₁) +
          MvPolynomial.C (inv * q 2) * (fB P₁ * fB P₁) +
          MvPolynomial.C (inv * q 3) * (fB P₀ * fB P₂) +
          MvPolynomial.C (inv * q 4) * (fB P₁ * fB P₂) +
          MvPolynomial.C (inv * q 5) * (fB P₂ * fB P₂)
        = MvPolynomial.C (inv * q 0) * fB P₀ * fB P₀ +
          MvPolynomial.C (inv * q 1) * fB P₀ * fB P₁ +
          MvPolynomial.C (inv * q 2) * fB P₁ * fB P₁ +
          MvPolynomial.C (inv * q 3) * fB P₀ * fB P₂ +
          MvPolynomial.C (inv * q 4) * fB P₁ * fB P₂ +
          MvPolynomial.C (inv * q 5) * fB P₂ * fB P₂ := by ring
      _ = MvPolynomial.C inv * fB F * RQ := hmul
      _ = fB F * (MvPolynomial.C inv * RQ) := by ring
  have hmap_comp : ∀ T : IntTernPoly,
      T.map (Int.castRingHom QbarR) = (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ QbarR) := by
    intro T
    rw [MvPolynomial.map_map]
    congr 1
  refine ⟨fun j => π (q' j), mapCoeffRetract π RQ', ?_,
    mapCoeffRetract_isHomogeneous π hRQ'_hom, ?_⟩
  · intro h0
    have hj := congrFun h0 j₀
    dsimp only [q', inv] at hj
    rw [inv_mul_cancel₀ hj₀, hπ1] at hj
    exact one_ne_zero hj
  · dsimp only
    have happ := congrArg (mapCoeffRetract π) hrel'
    simp only [fB, mapCoeffRetract_add, hmap_comp, ← map_mul,
      mapCoeffRetract_C_mul_map_rat, mapCoeffRetract_map_rat_mul] at happ
    simpa only [map_mul] using happ

/-- **Step 3b `ℚ̄ → ℚ` Descent**:
If `(P₀, P₁, P₂)` admits a homogeneous degree-`m` birational inverse `(ψ₀, ψ₁, ψ₂)` over `ℚ̄`
non-vanishing at a rational point `q₀ : Fin 3 → ℚ`, then it admits one over `ℚ`. -/
theorem exists_rat_birational_inverse_of_exists_qbar
    {F P₀ P₁ P₂ : IntTernPoly} {d k m : ℕ} (q₀ : Fin 3 → ℚ)
    (hqbar : ∃ (ψ₀B ψ₁B ψ₂B R₀B R₁B : MvPolynomial (Fin 3) QbarR),
      ψ₀B.IsHomogeneous m ∧ ψ₁B.IsHomogeneous m ∧ ψ₂B.IsHomogeneous m ∧
      R₀B.IsHomogeneous (k * m + 1 - d) ∧ R₁B.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval (fun i => (algebraMap ℚ QbarR) (q₀ i)) ψ₂B ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
          P₂.map (Int.castRingHom QbarR)] ψ₀B * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
          P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 0 =
        F.map (Int.castRingHom QbarR) * R₀B ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
          P₂.map (Int.castRingHom QbarR)] ψ₁B * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
          P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 1 =
        F.map (Int.castRingHom QbarR) * R₁B) :
    ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
      ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
      R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval q₀ ψ₂Q ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₀Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 0 =
        F.map (Int.castRingHom ℚ) * R₀Q ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₁Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 1 =
        F.map (Int.castRingHom ℚ) * R₁Q := by
  rcases hqbar with ⟨ψ₀B, ψ₁B, ψ₂B, R₀B, R₁B, hψ₀, hψ₁, hψ₂, hR₀, hR₁, hq₀_ne, hEq0, hEq1⟩
  obtain ⟨π, hπ1⟩ := exists_ratLinear_retract_qbar
  let inv : QbarR := (MvPolynomial.eval (fun i => (algebraMap ℚ QbarR) (q₀ i)) ψ₂B)⁻¹
  let ψ₀' := MvPolynomial.C inv * ψ₀B
  let ψ₁' := MvPolynomial.C inv * ψ₁B
  let ψ₂' := MvPolynomial.C inv * ψ₂B
  let R₀' := MvPolynomial.C inv * R₀B
  let R₁' := MvPolynomial.C inv * R₁B
  have hhom_scale : ∀ {P : MvPolynomial (Fin 3) QbarR} {n : ℕ},
      P.IsHomogeneous n → (MvPolynomial.C inv * P).IsHomogeneous n := by
    intro P n hP
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) inv).mul hP
  have hmap_comp : ∀ T : IntTernPoly,
      T.map (Int.castRingHom QbarR) = (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ QbarR) := by
    intro T
    rw [MvPolynomial.map_map]; congr 1
  have hX_map : ∀ i : Fin 3,
      (MvPolynomial.X i : MvPolynomial (Fin 3) QbarR) =
        (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ).map (algebraMap ℚ QbarR) := by
    intro i; simp
  refine ⟨mapCoeffRetract π ψ₀', mapCoeffRetract π ψ₁', mapCoeffRetract π ψ₂',
    mapCoeffRetract π R₀', mapCoeffRetract π R₁',
    mapCoeffRetract_isHomogeneous π (hhom_scale hψ₀),
    mapCoeffRetract_isHomogeneous π (hhom_scale hψ₁),
    mapCoeffRetract_isHomogeneous π (hhom_scale hψ₂),
    mapCoeffRetract_isHomogeneous π (hhom_scale hR₀),
    mapCoeffRetract_isHomogeneous π (hhom_scale hR₁),
    ?_, ?_, ?_⟩
  · rw [eval_mapCoeffRetract]
    simp only [ψ₂', map_mul, MvPolynomial.eval_C, inv, inv_mul_cancel₀ hq₀_ne, hπ1]
    exact one_ne_zero
  · have hEq0' :
        MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
            P₂.map (Int.castRingHom QbarR)] ψ₀' * MvPolynomial.X 2 -
          MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
            P₂.map (Int.castRingHom QbarR)] ψ₂' * MvPolynomial.X 0 =
          F.map (Int.castRingHom QbarR) * R₀' := by
      have hmul := congrArg (fun T => MvPolynomial.C inv * T) hEq0
      simp only [ψ₀', ψ₂', R₀', map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc MvPolynomial.C inv *
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₀B * MvPolynomial.X 2 -
            MvPolynomial.C inv *
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 0
          = MvPolynomial.C inv *
              (MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₀B * MvPolynomial.X 2 -
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 0) := by ring
        _ = MvPolynomial.C inv * (F.map (Int.castRingHom QbarR) * R₀B) := hmul
        _ = F.map (Int.castRingHom QbarR) * (MvPolynomial.C inv * R₀B) := by ring
    have happ := congrArg (mapCoeffRetract π) hEq0'
    rw [mapCoeffRetract_sub, hX_map 2, hX_map 0, mapCoeffRetract_mul_map_rat,
      mapCoeffRetract_mul_map_rat, hmap_comp F, mapCoeffRetract_map_rat_mul,
      hmap_comp P₀, hmap_comp P₁, hmap_comp P₂, mapCoeffRetract_aeval_rat,
      mapCoeffRetract_aeval_rat] at happ
    exact happ
  · have hEq1' :
        MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
            P₂.map (Int.castRingHom QbarR)] ψ₁' * MvPolynomial.X 2 -
          MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
            P₂.map (Int.castRingHom QbarR)] ψ₂' * MvPolynomial.X 1 =
          F.map (Int.castRingHom QbarR) * R₁' := by
      have hmul := congrArg (fun T => MvPolynomial.C inv * T) hEq1
      simp only [ψ₁', ψ₂', R₁', map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc MvPolynomial.C inv *
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₁B * MvPolynomial.X 2 -
            MvPolynomial.C inv *
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 1
          = MvPolynomial.C inv *
              (MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₁B * MvPolynomial.X 2 -
              MvPolynomial.aeval ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR),
                P₂.map (Int.castRingHom QbarR)] ψ₂B * MvPolynomial.X 1) := by ring
        _ = MvPolynomial.C inv * (F.map (Int.castRingHom QbarR) * R₁B) := hmul
        _ = F.map (Int.castRingHom QbarR) * (MvPolynomial.C inv * R₁B) := by ring
    have happ := congrArg (mapCoeffRetract π) hEq1'
    rw [mapCoeffRetract_sub, hX_map 2, hX_map 1, mapCoeffRetract_mul_map_rat,
      mapCoeffRetract_mul_map_rat, hmap_comp F, mapCoeffRetract_map_rat_mul,
      hmap_comp P₀, hmap_comp P₁, hmap_comp P₂, mapCoeffRetract_aeval_rat,
      mapCoeffRetract_aeval_rat] at happ
    exact happ

/-! ### 3. Homogenization Divisibility over `ℚ̄` -/

/-- Homogenize a bivariate polynomial `q ∈ ℚ̄[X, Y]` to degree `D` in `ℚ̄[X₀, X₁, X₂]`. -/
noncomputable def homogBivQbar (q : MvPolynomial (Fin 2) QbarR) (D : ℕ) :
    MvPolynomial (Fin 3) QbarR :=
  ∑ e ∈ q.support, MvPolynomial.monomial (monomialExp3 (e 0) (e 1) (D - (e 0 + e 1))) (q.coeff e)

lemma isHomogeneous_homogBivQbar {q : MvPolynomial (Fin 2) QbarR} {D : ℕ}
    (hq : q.totalDegree ≤ D) :
    (homogBivQbar q D).IsHomogeneous D := by
  unfold homogBivQbar
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  have hdeg : e 0 + e 1 ≤ D := by
    have h1 : e.sum (fun _ n => n) ≤ q.totalDegree := MvPolynomial.le_totalDegree he
    have h2 : e.sum (fun _ n => n) = e 0 + e 1 := by
      simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    omega
  apply MvPolynomial.isHomogeneous_monomial
  change (monomialExp3 (e 0) (e 1) (D - (e 0 + e 1))).sum (fun _ n => n) = D
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  simp [monomialExp3]
  omega

lemma dehomog3_homogBivQbar {q : MvPolynomial (Fin 2) QbarR} {D : ℕ} :
    dehomog3 (homogBivQbar q D) = q := by
  unfold dehomog3 homogBivQbar
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum q]
  apply Finset.sum_congr rfl
  intro e _
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp [monomialExp3]

/-- Two homogeneous ternary polynomials of the same degree `D` with equal `dehomog3` are equal. -/
theorem eq_of_dehomog3_eq_of_isHomogeneous {H₁ H₂ : MvPolynomial (Fin 3) QbarR} {D : ℕ}
    (hH₁ : H₁.IsHomogeneous D) (hH₂ : H₂.IsHomogeneous D)
    (heq : dehomog3 H₁ = dehomog3 H₂) :
    H₁ = H₂ := by
  have hcoeff : ∀ (H : MvPolynomial (Fin 3) QbarR), H.IsHomogeneous D →
      ∀ e : Fin 3 →₀ ℕ, e 0 + e 1 + e 2 = D →
      (dehomog3 H).coeff (monomialExp (e 0) (e 1)) = H.coeff e := by
    intro H hH e hdeg
    unfold dehomog3
    rw [MvPolynomial.as_sum H, map_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ e' ∈ H.support,
        ((MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          (1 : MvPolynomial (Fin 2) QbarR)]) (MvPolynomial.monomial e' (H.coeff e'))).coeff
          (monomialExp (e 0) (e 1)) = if e' = e then H.coeff e' else 0 := by
      intro e' he'
      have hdeg' : e' 0 + e' 1 + e' 2 = D := by
        have hmem := hH (MvPolynomial.mem_support_iff.mp he')
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
      have haev : (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          (1 : MvPolynomial (Fin 2) QbarR)]) (MvPolynomial.monomial e' (H.coeff e')) =
          MvPolynomial.monomial (monomialExp (e' 0) (e' 1)) (H.coeff e') := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_two]
        simp [monomialExp]
      rw [haev, MvPolynomial.coeff_monomial]
      by_cases hEq : e' = e
      · subst hEq; simp
      · have hne_m : monomialExp (e' 0) (e' 1) ≠ monomialExp (e 0) (e 1) := by
          intro hmeq
          apply hEq
          have h0 : e' 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hmeq
            simpa [monomialExp] using this
          have h1 : e' 1 = e 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hmeq
            simpa [monomialExp] using this
          ext i; fin_cases i
          · exact h0
          · exact h1
          · change e' 2 = e 2; omega
        simp [hne_m, hEq]
    rw [Finset.sum_congr rfl hterm]
    by_cases he : e ∈ H.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [hne]
      · intro hnot; exact absurd he hnot
    · rw [← MvPolynomial.as_sum H, MvPolynomial.notMem_support_iff.mp he]
      apply Finset.sum_eq_zero
      intro e' he'
      have hne : e' ≠ e := fun h => he (h ▸ he')
      simp [hne]
  ext e
  by_cases hdeg : e 0 + e 1 + e 2 = D
  · rw [← hcoeff H₁ hH₁ e hdeg, ← hcoeff H₂ hH₂ e hdeg, heq]
  · have h1 : H₁.coeff e = 0 := by
      by_contra hne
      have hmem := hH₁ hne
      apply hdeg
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    have h2 : H₂.coeff e = 0 := by
      by_contra hne
      have hmem := hH₂ hne
      apply hdeg
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    rw [h1, h2]

/-- Total degree of a product of nonzero polynomials over a field `QbarR` equals the sum of
total degrees. -/
private lemma totalDegree_mul_eq_add {σ : Type*} [Finite σ]
    {A B : MvPolynomial σ QbarR} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * B).totalDegree = A.totalDegree + B.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul A B)
  -- The top homogeneous components `A_top` and `B_top` are nonzero, hence their product is nonzero
  -- and homogeneous of degree `A.totalDegree + B.totalDegree`, equal to the top homogeneous
  -- component of `A * B`.
  let dA := A.totalDegree
  let dB := B.totalDegree
  have hA_top : MvPolynomial.homogeneousComponent dA A ≠ 0 := by
    intro h0
    have hle : A.totalDegree < dA := by
      -- Since `A ≠ 0`, `A.support` is nonempty and achieves `dA`.
      obtain ⟨e, he, hde⟩ : ∃ e ∈ A.support, e.sum (fun _ n => n) = dA := by
        have hne_s : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA
        obtain ⟨e, he, hmax⟩ := Finset.exists_max_image A.support (fun s => s.sum fun _ n => n) hne_s
        refine ⟨e, he, le_antisymm (MvPolynomial.le_totalDegree he) ?_⟩
        exact Finset.sup_le (fun s hs => hmax s hs)
      have hde' : Finsupp.degree e = dA := hde
      have hc : (MvPolynomial.homogeneousComponent dA A).coeff e = A.coeff e := by
        rw [MvPolynomial.coeff_homogeneousComponent]; simp [hde']
      rw [h0, AddMonoidAlgebra.coeff_zero] at hc
      exact absurd hc.symm (MvPolynomial.mem_support_iff.mp he)
    omega
  have hB_top : MvPolynomial.homogeneousComponent dB B ≠ 0 := by
    intro h0
    obtain ⟨e, he, hde⟩ : ∃ e ∈ B.support, e.sum (fun _ n => n) = dB := by
      have hne_s : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB
      obtain ⟨e, he, hmax⟩ := Finset.exists_max_image B.support (fun s => s.sum fun _ n => n) hne_s
      refine ⟨e, he, le_antisymm (MvPolynomial.le_totalDegree he) ?_⟩
      exact Finset.sup_le (fun s hs => hmax s hs)
    have hde' : Finsupp.degree e = dB := hde
    have hc : (MvPolynomial.homogeneousComponent dB B).coeff e = B.coeff e := by
      rw [MvPolynomial.coeff_homogeneousComponent]; simp [hde']
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact absurd hc.symm (MvPolynomial.mem_support_iff.mp he)
  have hprod_ne : MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B ≠ 0 :=
    mul_ne_zero hA_top hB_top
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hprod_hom : (MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B).IsHomogeneous (dA + dB) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous dA A).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous dB B)
  have he_deg : e.sum (fun _ n => n) = dA + dB := by
    have hmem := hprod_hom (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply] using hmem
  have hcoeff_eq : (A * B).coeff e =
      (MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B).coeff e := by
    classical
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx_sum : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
    have h1_le : x.1.sum (fun _ n => n) ≤ dA ∨ A.coeff x.1 = 0 := by
      by_cases h0 : A.coeff x.1 = 0
      · exact Or.inr h0
      · exact Or.inl (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h0))
    have h2_le : x.2.sum (fun _ n => n) ≤ dB ∨ B.coeff x.2 = 0 := by
      by_cases h0 : B.coeff x.2 = 0
      · exact Or.inr h0
      · exact Or.inl (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h0))
    have hsum_deg : x.1.sum (fun _ n => n) + x.2.sum (fun _ n => n) = dA + dB := by
      rw [← he_deg, ← hx_sum, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    rcases h1_le with h1 | h1
    · rcases h2_le with h2 | h2
      · have h1eq : Finsupp.degree x.1 = dA := by change x.1.sum (fun _ n => n) = dA; omega
        have h2eq : Finsupp.degree x.2 = dB := by change x.2.sum (fun _ n => n) = dB; omega
        simp [h1eq, h2eq]
      · simp [h2]
    · simp [h1]
  have he_AB : e ∈ (A * B).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact MvPolynomial.mem_support_iff.mp he
  rw [← he_deg]
  exact MvPolynomial.le_totalDegree he_AB

/-- **Homogenization Divisibility over `ℚ̄`**:
If `g ≠ 0` has `g.totalDegree = d`, `H ∈ ℚ̄[X₀, X₁, X₂]` is homogeneous of degree `D ≥ d`,
and `toAlgClosure g ∣ dehomog3 H`, then there exists a homogeneous `R ∈ ℚ̄[X₀, X₁, X₂]` of
degree `D - d` with `H = (homogBiv g d).map (Int.castRingHom QbarR) * R`. -/
theorem homog_dvd_of_dehomog3_dvd {g : IntBivPoly} {d D : ℕ}
    (hg_ne : g ≠ 0) (hd : g.totalDegree = d) (hD : d ≤ D)
    {H : MvPolynomial (Fin 3) QbarR} (hH : H.IsHomogeneous D)
    (hdvd : toAlgClosure g ∣ dehomog3 H) :
    ∃ R : MvPolynomial (Fin 3) QbarR,
      R.IsHomogeneous (D - d) ∧
      H = (homogBiv g d).map (Int.castRingHom QbarR) * R := by
  rcases hdvd with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
    rw [mul_zero]
    apply eq_of_dehomog3_eq_of_isHomogeneous hH (MvPolynomial.isHomogeneous_zero _ _ _)
    rw [hq, hq0, mul_zero]; simp [dehomog3]
  · have hg_qbar_ne : toAlgClosure g ≠ 0 := by
      intro h0
      exact hg_ne (MvPolynomial.map_injective (Int.castRingHom QbarR) Int.cast_injective
        (by simpa [toAlgClosure] using h0))
    have hdeg_g : (toAlgClosure g).totalDegree = d := by
      rw [← hd]
      unfold toAlgClosure
      apply le_antisymm
      · apply Finset.sup_le
        intro e he
        have he' : e ∈ g.support := by
          rw [MvPolynomial.mem_support_iff] at he ⊢
          rw [MvPolynomial.coeff_map] at he
          exact fun h0 => he (by rw [h0, map_zero])
        exact MvPolynomial.le_totalDegree he'
      apply Finset.sup_le
      intro e he
      have he' : e ∈ (g.map (Int.castRingHom QbarR)).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        exact fun h0 => MvPolynomial.mem_support_iff.mp he (Int.cast_eq_zero.mp h0)
      exact MvPolynomial.le_totalDegree he'
    have hdeg_dehom : (dehomog3 H).totalDegree ≤ D := by
      apply Finset.sup_le
      intro e he
      -- Every monomial in `dehomog3 H` comes from a monomial of total degree `D` in `H`.
      unfold dehomog3 at he
      rw [MvPolynomial.as_sum H, map_sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨e', he', hc_ne⟩ : ∃ e' ∈ H.support,
          ((MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
            (1 : MvPolynomial (Fin 2) QbarR)]) (MvPolynomial.monomial e' (H.coeff e'))).coeff e ≠ 0 := by
        by_contra hall; push Not at hall
        exact he (Finset.sum_eq_zero hall)
      have haev : (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
          (1 : MvPolynomial (Fin 2) QbarR)]) (MvPolynomial.monomial e' (H.coeff e')) =
          MvPolynomial.monomial (monomialExp (e' 0) (e' 1)) (H.coeff e') := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Fin.prod_univ_two]
        simp [monomialExp]
      rw [haev, MvPolynomial.coeff_monomial] at hc_ne
      have he_eq : monomialExp (e' 0) (e' 1) = e := by
        by_contra hne; exact hc_ne (ite_eq_right hne)
      rw [← he_eq]
      have hdeg' : e' 0 + e' 1 + e' 2 = D := by
        have hmem := hH (MvPolynomial.mem_support_iff.mp he')
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp only [monomialExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
      omega
    have hdeg_q : q.totalDegree ≤ D - d := by
      have hmul_deg := totalDegree_mul_eq_add hg_qbar_ne hq0
      rw [← hq, hdeg_g] at hmul_deg
      omega
    let R : MvPolynomial (Fin 3) QbarR := homogBivQbar q (D - d)
    have hR_hom : R.IsHomogeneous (D - d) := isHomogeneous_homogBivQbar hdeg_q
    have hF_hom : ((homogBiv g d).map (Int.castRingHom QbarR)).IsHomogeneous d :=
      (isHomogeneous_homogBiv hd.le).map (Int.castRingHom QbarR)
    have hFR_hom : ((homogBiv g d).map (Int.castRingHom QbarR) * R).IsHomogeneous D := by
      have h := hF_hom.mul hR_hom
      have hadd : d + (D - d) = D := Nat.add_sub_of_le hD
      rwa [hadd] at h
    refine ⟨R, hR_hom, eq_of_dehomog3_eq_of_isHomogeneous hH hFR_hom ?_⟩
    have hdeh_mul : dehomog3 ((homogBiv g d).map (Int.castRingHom QbarR) * R) =
        dehomog3 ((homogBiv g d).map (Int.castRingHom QbarR)) * dehomog3 R := by
      unfold dehomog3; rw [map_mul]
    rw [hdeh_mul, dehomog3_homogBivQbar, hq]
    congr 1
    have hto : toAlgClosure g = ∑ e ∈ g.support,
        (MvPolynomial.monomial e (g.coeff e)).map (Int.castRingHom QbarR) := by
      unfold toAlgClosure
      conv_lhs => rw [MvPolynomial.as_sum g]
      rw [map_sum]
    rw [hto]
    unfold dehomog3 homogBiv
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
      MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp [monomialExp3]

/-! ### 4. Step 3 Rational Conic Existence (Pigeonhole `6 > 5`) -/

/-- Helper: `aeval ![x, y] (dehomog3 H) = aeval ![x, y, 1] H` in any `QbarR`-algebra `Ω`. -/
private lemma aeval_dehomog3 {Ω : Type*} [CommRing Ω] [Algebra QbarR Ω]
    (H : MvPolynomial (Fin 3) QbarR) (x y : Ω) :
    MvPolynomial.aeval ![x, y] (dehomog3 H) = MvPolynomial.aeval ![x, y, 1] H := by
  unfold dehomog3
  have h : (MvPolynomial.aeval ![x, y]).comp
      (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
        (1 : MvPolynomial (Fin 2) QbarR)]) =
      MvPolynomial.aeval ![x, y, (1 : Ω)] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  exact AlgHom.congr_fun h H

/-- **Step 3 Rational Conic Existence**:
Given an absolutely irreducible curve `g` (`g.totalDegree = d`, `1 ≤ deg_X g`, `1 ≤ deg_Y g`),
a `RatFunc ℚ̄` parametrization `(x, y)` on `g = 0` (`x` or `y` transcendental), and homogeneous
degree-`k` forms `(P₀, P₁, P₂)` (`d ≤ 2 * k`) whose projective image `(P₀(x, y, 1), P₁(x, y, 1),
P₂(x, y, 1))` is proportional to a triple `(q₀, q₁, q₂) ∈ (ℚ̄[X])³` of degree `≤ 2`, unconditionally
produces a nontrivial **rational** conic relation `hrat_Q` modulo `homogBiv g d`. -/
theorem exists_rat_conic_rel_of_deg_le_two
    {g : IntBivPoly} {d k : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (h2k : d ≤ 2 * k)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    {x y : QbarFunR} (htrans : Transcendental QbarR x ∨ Transcendental QbarR y)
    (hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0)
    {lam : QbarFunR} {q₀ q₁ q₂ : Polynomial QbarR}
    (hq₀_deg : q₀.natDegree ≤ 2) (hq₁_deg : q₁.natDegree ≤ 2) (hq₂_deg : q₂.natDegree ≤ 2)
    (hP₀_ev : MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR)) =
      lam * algebraMap (Polynomial QbarR) QbarFunR q₀)
    (hP₁_ev : MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR)) =
      lam * algebraMap (Polynomial QbarR) QbarFunR q₁)
    (hP₂_ev : MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR)) =
      lam * algebraMap (Polynomial QbarR) QbarFunR q₂) :
    ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ (homogBiv g d) * RQ := by
  apply exists_rat_conic_rel_of_exists_qbar (F := homogBiv g d) (d := d) (k := k)
  -- The 6 quadratic products of `q₀, q₁, q₂` have `natDegree ≤ 4`, hence lie in `QbarR^5`.
  let quads : Fin 6 → Polynomial QbarR := ![q₀ * q₀, q₀ * q₁, q₁ * q₁, q₀ * q₂, q₁ * q₂, q₂ * q₂]
  have hdeg4 : ∀ j : Fin 6, (quads j).natDegree ≤ 4 := by
    intro j
    fin_cases j <;>
    · dsimp only [quads]
      exact le_trans (Polynomial.natDegree_mul_le) (by omega)
  let T : (Fin 6 → QbarR) →ₗ[QbarR] (Fin 5 → QbarR) :=
    { toFun := fun c r => ∑ j : Fin 6, c j * (quads j).coeff r.1
      map_add' := fun c₁ c₂ => by
        ext r; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hc_mem
  have hpoly_zero : ∑ j : Fin 6, Polynomial.C (c j) * quads j = 0 := by
    ext n
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    by_cases hn : n < 5
    · have h := congrFun hc_mem ⟨n, hn⟩
      simpa [T, Polynomial.coeff_C_mul] using h
    · apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_C_mul]
      have hgt : (quads j).natDegree < n := lt_of_le_of_lt (hdeg4 j) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  let fB : IntTernPoly →+* MvPolynomial (Fin 3) QbarR := MvPolynomial.map (Int.castRingHom QbarR)
  let H : MvPolynomial (Fin 3) QbarR :=
    MvPolynomial.C (c 0) * (fB P₀ * fB P₀) +
    MvPolynomial.C (c 1) * (fB P₀ * fB P₁) +
    MvPolynomial.C (c 2) * (fB P₁ * fB P₁) +
    MvPolynomial.C (c 3) * (fB P₀ * fB P₂) +
    MvPolynomial.C (c 4) * (fB P₁ * fB P₂) +
    MvPolynomial.C (c 5) * (fB P₂ * fB P₂)
  have hH_hom : H.IsHomogeneous (2 * k) := by
    have h2k_eq : k + k = 2 * k := by ring
    have hterm : ∀ (a : QbarR) {A B : IntTernPoly}, A.IsHomogeneous k → B.IsHomogeneous k →
        (MvPolynomial.C a * (fB A * fB B)).IsHomogeneous (2 * k) := by
      intro a A B hA hB
      have hAB : (fB A * fB B).IsHomogeneous (2 * k) := by
        simpa [h2k_eq] using (hA.map (Int.castRingHom QbarR)).mul (hB.map (Int.castRingHom QbarR))
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) a).mul hAB
    exact (((((hterm _ hP₀ hP₀).add (hterm _ hP₀ hP₁)).add (hterm _ hP₁ hP₁)).add
      (hterm _ hP₀ hP₂)).add (hterm _ hP₁ hP₂)).add (hterm _ hP₂ hP₂)
  have hH_zero : MvPolynomial.aeval ![x, y] (dehomog3 H) = 0 := by
    rw [aeval_dehomog3]
    simp only [H, fB, map_add, map_mul, MvPolynomial.aeval_C, hP₀_ev, hP₁_ev, hP₂_ev]
    have halg_zero := congrArg (algebraMap (Polynomial QbarR) QbarFunR) hpoly_zero
    have hq3 : quads 3 = q₀ * q₂ := rfl
    have hq4 : quads 4 = q₁ * q₂ := rfl
    have hq5 : quads 5 = q₂ * q₂ := rfl
    simp only [Fin.sum_univ_six, hq3, hq4, hq5, quads, map_add, map_mul, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at halg_zero
    have hC_alg : ∀ a : QbarR,
        algebraMap (Polynomial QbarR) QbarFunR (Polynomial.C a) = algebraMap QbarR QbarFunR a :=
      fun a => (IsScalarTower.algebraMap_apply QbarR (Polynomial QbarR) QbarFunR a).symm
    simp only [hC_alg] at halg_zero
    calc algebraMap QbarR QbarFunR (c 0) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₀ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₀)) +
          algebraMap QbarR QbarFunR (c 1) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₀ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₁)) +
          algebraMap QbarR QbarFunR (c 2) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₁ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₁)) +
          algebraMap QbarR QbarFunR (c 3) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₀ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₂)) +
          algebraMap QbarR QbarFunR (c 4) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₁ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₂)) +
          algebraMap QbarR QbarFunR (c 5) * (lam * algebraMap (Polynomial QbarR) QbarFunR q₂ *
            (lam * algebraMap (Polynomial QbarR) QbarFunR q₂))
        = lam ^ 2 * (algebraMap QbarR QbarFunR (c 0) * (algebraMap (Polynomial QbarR) QbarFunR q₀ *
              algebraMap (Polynomial QbarR) QbarFunR q₀) +
            algebraMap QbarR QbarFunR (c 1) * (algebraMap (Polynomial QbarR) QbarFunR q₀ *
              algebraMap (Polynomial QbarR) QbarFunR q₁) +
            algebraMap QbarR QbarFunR (c 2) * (algebraMap (Polynomial QbarR) QbarFunR q₁ *
              algebraMap (Polynomial QbarR) QbarFunR q₁) +
            algebraMap QbarR QbarFunR (c 3) * (algebraMap (Polynomial QbarR) QbarFunR q₀ *
              algebraMap (Polynomial QbarR) QbarFunR q₂) +
            algebraMap QbarR QbarFunR (c 4) * (algebraMap (Polynomial QbarR) QbarFunR q₁ *
              algebraMap (Polynomial QbarR) QbarFunR q₂) +
            algebraMap QbarR QbarFunR (c 5) * (algebraMap (Polynomial QbarR) QbarFunR q₂ *
              algebraMap (Polynomial QbarR) QbarFunR q₂)) := by ring
      _ = lam ^ 2 * 0 := by rw [halg_zero]
      _ = 0 := mul_zero _
  have hdvd : toAlgClosure g ∣ dehomog3 H := by
    have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
    have hmem : dehomog3 H ∈ Ideal.span {toAlgClosure g} := by
      rw [← hker, RingHom.mem_ker]; exact hH_zero
    exact Ideal.mem_span_singleton.mp hmem
  have hg_ne : g ≠ 0 := fun h0 => by subst h0; simp at hdegX
  obtain ⟨RQ, hRQ_hom, hRQ_eq⟩ := homog_dvd_of_dehomog3_dvd hg_ne hd h2k hH_hom hdvd
  exact ⟨c, RQ, hc_ne, hRQ_hom, hRQ_eq⟩

/-! ### 5. Step 3b Rational Birational Inverse Existence -/

/-- Homogenize a univariate polynomial `p ∈ ℚ̄[X]` to degree `m` evaluated at two homogeneous
degree-1 ternary forms `L₁, L₂ ∈ ℚ̄[U, V, W]`:
`homogEvalLinear p m L₁ L₂ = ∑ j ≤ m, p.coeff j * L₁^j * L₂^(m - j)`. -/
noncomputable def homogEvalLinear (p : Polynomial QbarR) (m : ℕ)
    (L₁ L₂ : MvPolynomial (Fin 3) QbarR) : MvPolynomial (Fin 3) QbarR :=
  ∑ j ∈ Finset.range (m + 1), MvPolynomial.C (p.coeff j) * L₁ ^ j * L₂ ^ (m - j)

lemma isHomogeneous_homogEvalLinear (p : Polynomial QbarR) (m : ℕ)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarR}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1) :
    (homogEvalLinear p m L₁ L₂).IsHomogeneous m := by
  unfold homogEvalLinear
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (MvPolynomial.C (p.coeff j) * L₁ ^ j).IsHomogeneous j := by
    simpa [zero_add, mul_one] using (MvPolynomial.isHomogeneous_C (Fin 3) (p.coeff j)).mul (hL₁.pow j)
  have h2 : (L₂ ^ (m - j)).IsHomogeneous (m - j) := by
    simpa [mul_one] using hL₂.pow (m - j)
  have h3 := h1.mul h2
  have hadd : j + (m - j) = m := Nat.add_sub_of_le hjm
  rwa [hadd] at h3

private lemma aeval_homogEvalLinear {Ω : Type*} [Field Ω] [Algebra QbarR Ω]
    {p : Polynomial QbarR} {m : ℕ} (hp : p.natDegree ≤ m)
    (L₁ L₂ : MvPolynomial (Fin 3) QbarR) (v : Fin 3 → Ω)
    (hL₂_ne : MvPolynomial.aeval v L₂ ≠ 0) :
    MvPolynomial.aeval v (homogEvalLinear p m L₁ L₂) =
      (MvPolynomial.aeval v L₂) ^ m *
        Polynomial.aeval (MvPolynomial.aeval v L₁ / MvPolynomial.aeval v L₂) p := by
  set a := MvPolynomial.aeval v L₁
  set b := MvPolynomial.aeval v L₂
  unfold homogEvalLinear
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, Algebra.smul_def]
  rw [div_pow]
  have hbm : b ^ m = b ^ j * b ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  have hbj_ne : b ^ j ≠ 0 := pow_ne_zero j hL₂_ne
  rw [hbm]
  field_simp [hbj_ne]
  dsimp only [a, b]
  ring

/-- **Step 3b Rational Birational Inverse Existence**:
Given an absolutely irreducible curve `g` (`g.totalDegree = d`, `1 ≤ deg_X g`, `1 ≤ deg_Y g`),
a `RatFunc ℚ̄` parametrization `x = A/C`, `y = B/C` (`A, B, C ∈ ℚ̄[X]` of `natDegree ≤ m`,
`C ≠ 0`), homogeneous degree-`k` forms `(P₀, P₁, P₂)` (`d ≤ k * m + 1`), and homogeneous
degree-1 forms `L₁, L₂ ∈ ℚ̄[U, V, W]` recovering the parameter `t = L₁(P(x, y, 1)) / L₂(P(x, y, 1))`
such that `homogEvalLinear C m L₁ L₂` does not vanish at `q₀ : Fin 3 → ℚ`, unconditionally
produces the Step 3b **rational** birational inverse `hrat_inv` of degree `m`. -/
theorem exists_rat_birational_inverse_of_linear_recovery
    {g : IntBivPoly} {d k m : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hdeg_inv : d ≤ k * m + 1)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    {A B C : Polynomial QbarR}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR A /
        algebraMap (Polynomial QbarR) QbarFunR C) ∨
      Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR B /
        algebraMap (Polynomial QbarR) QbarFunR C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C]
      (toAlgClosure g) = 0)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarR}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hL₂_ne :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₂ ≠ 0)
    (hrec :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₁ / MvPolynomial.aeval ![p₀, p₁, p₂] L₂ =
        algebraMap (Polynomial QbarR) QbarFunR Polynomial.X)
    (q₀ : Fin 3 → ℚ)
    (hq₀_ne : MvPolynomial.eval (fun i => (algebraMap ℚ QbarR) (q₀ i))
      (homogEvalLinear C m L₁ L₂) ≠ 0) :
    ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
      ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
      R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval q₀ ψ₂Q ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₀Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 0 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₀Q ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₁Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 1 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₁Q := by
  apply exists_rat_birational_inverse_of_exists_qbar (F := homogBiv g d) (d := d) (k := k) (m := m) q₀
  let ψ₀B := homogEvalLinear A m L₁ L₂
  let ψ₁B := homogEvalLinear B m L₁ L₂
  let ψ₂B := homogEvalLinear C m L₁ L₂
  have hψ₀ : ψ₀B.IsHomogeneous m := isHomogeneous_homogEvalLinear A m hL₁ hL₂
  have hψ₁ : ψ₁B.IsHomogeneous m := isHomogeneous_homogEvalLinear B m hL₁ hL₂
  have hψ₂ : ψ₂B.IsHomogeneous m := isHomogeneous_homogEvalLinear C m hL₁ hL₂
  let PB : Fin 3 → MvPolynomial (Fin 3) QbarR :=
    ![P₀.map (Int.castRingHom QbarR), P₁.map (Int.castRingHom QbarR), P₂.map (Int.castRingHom QbarR)]
  have hPB_hom : ∀ i : Fin 3, (PB i).IsHomogeneous k := by
    intro i; fin_cases i
    · exact hP₀.map _
    · exact hP₁.map _
    · exact hP₂.map _
  have haeval_hom : ∀ {ψ : MvPolynomial (Fin 3) QbarR}, ψ.IsHomogeneous m →
      (MvPolynomial.aeval PB ψ).IsHomogeneous (k * m) := by
    intro ψ hψ
    rw [MvPolynomial.as_sum ψ, map_sum]
    apply MvPolynomial.IsHomogeneous.sum
    intro e he
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hdeg_e : e 0 + e 1 + e 2 = m := by
      have hmem := hψ (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    have hprod_hom : (e.prod fun i n => PB i ^ n).IsHomogeneous (k * m) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      have h0 := (hPB_hom 0).pow (e 0)
      have h1 := (hPB_hom 1).pow (e 1)
      have h2 := (hPB_hom 2).pow (e 2)
      have h012 := (h0.mul h1).mul h2
      have hmul_eq : k * e 0 + k * e 1 + k * e 2 = k * m := by
        calc k * e 0 + k * e 1 + k * e 2 = k * (e 0 + e 1 + e 2) := by ring
          _ = k * m := by rw [hdeg_e]
      rwa [hmul_eq] at h012
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (ψ.coeff e)).mul hprod_hom
  let H₀ := MvPolynomial.aeval PB ψ₀B * MvPolynomial.X 2 - MvPolynomial.aeval PB ψ₂B * MvPolynomial.X 0
  let H₁ := MvPolynomial.aeval PB ψ₁B * MvPolynomial.X 2 - MvPolynomial.aeval PB ψ₂B * MvPolynomial.X 1
  have hH₀_hom : H₀.IsHomogeneous (k * m + 1) :=
    ((haeval_hom hψ₀).mul (MvPolynomial.isHomogeneous_X QbarR (2 : Fin 3))).sub
      ((haeval_hom hψ₂).mul (MvPolynomial.isHomogeneous_X QbarR (0 : Fin 3)))
  have hH₁_hom : H₁.IsHomogeneous (k * m + 1) :=
    ((haeval_hom hψ₁).mul (MvPolynomial.isHomogeneous_X QbarR (2 : Fin 3))).sub
      ((haeval_hom hψ₂).mul (MvPolynomial.isHomogeneous_X QbarR (1 : Fin 3)))
  let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
  let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
  let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
  let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
  let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
  have haev_comp : ∀ ψ : MvPolynomial (Fin 3) QbarR,
      MvPolynomial.aeval ![x, y, 1] (MvPolynomial.aeval PB ψ) =
        MvPolynomial.aeval ![p₀, p₁, p₂] ψ := by
    intro ψ
    have h : (MvPolynomial.aeval ![x, y, 1]).comp (MvPolynomial.aeval PB) =
        MvPolynomial.aeval ![p₀, p₁, p₂] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [PB, p₀, p₁, p₂]
    exact AlgHom.congr_fun h ψ
  have haev_X_poly : ∀ P : Polynomial QbarR,
      Polynomial.aeval (algebraMap (Polynomial QbarR) QbarFunR Polynomial.X) P =
        algebraMap (Polynomial QbarR) QbarFunR P := by
    intro P
    induction P using Polynomial.induction_on with
    | C r =>
      rw [Polynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply QbarR (Polynomial QbarR) QbarFunR r).symm
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n r _ =>
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_mul, map_pow,
        IsScalarTower.algebraMap_apply QbarR (Polynomial QbarR) QbarFunR r, Polynomial.algebraMap_eq]
  have hC_rf_ne : algebraMap (Polynomial QbarR) QbarFunR C ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarR)).mpr hC_ne
  have hH₀_zero : MvPolynomial.aeval ![x, y] (dehomog3 H₀) = 0 := by
    rw [aeval_dehomog3]
    simp only [H₀, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, haev_comp]
    rw [aeval_homogEvalLinear hA_deg L₁ L₂ ![p₀, p₁, p₂] hL₂_ne,
      aeval_homogEvalLinear hC_deg L₁ L₂ ![p₀, p₁, p₂] hL₂_ne,
      hrec, haev_X_poly A, haev_X_poly C]
    dsimp only [x]
    rw [mul_assoc, mul_div_cancel₀ _ hC_rf_ne, sub_self]
  have hH₁_zero : MvPolynomial.aeval ![x, y] (dehomog3 H₁) = 0 := by
    rw [aeval_dehomog3]
    simp only [H₁, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      mul_one, haev_comp]
    rw [aeval_homogEvalLinear hB_deg L₁ L₂ ![p₀, p₁, p₂] hL₂_ne,
      aeval_homogEvalLinear hC_deg L₁ L₂ ![p₀, p₁, p₂] hL₂_ne,
      hrec, haev_X_poly B, haev_X_poly C]
    dsimp only [y]
    rw [mul_assoc, mul_div_cancel₀ _ hC_rf_ne, sub_self]
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  have hdvd0 : toAlgClosure g ∣ dehomog3 H₀ :=
    Ideal.mem_span_singleton.mp (by rw [← hker, RingHom.mem_ker]; exact hH₀_zero)
  have hdvd1 : toAlgClosure g ∣ dehomog3 H₁ :=
    Ideal.mem_span_singleton.mp (by rw [← hker, RingHom.mem_ker]; exact hH₁_zero)
  have hg_ne : g ≠ 0 := fun h0 => by subst h0; simp at hdegX
  obtain ⟨R₀B, hR₀_hom, hR₀_eq⟩ := homog_dvd_of_dehomog3_dvd hg_ne hd hdeg_inv hH₀_hom hdvd0
  obtain ⟨R₁B, hR₁_hom, hR₁_eq⟩ := homog_dvd_of_dehomog3_dvd hg_ne hd hdeg_inv hH₁_hom hdvd1
  exact ⟨ψ₀B, ψ₁B, ψ₂B, R₀B, R₁B, hψ₀, hψ₁, hψ₂, hR₀_hom, hR₁_hom, hq₀_ne, hR₀_eq, hR₁_eq⟩

/-! ### 6. A canonical parametrization from the conic image -/

/-- **Adjoint-to-CanonicalParam Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g` (`d = g.totalDegree`, `maxCoeff2 g ≤ HF`),
three `ℚ`-linearly independent homogeneous degree-`k` forms `(P₀, P₁, P₂)` (`k < d ≤ 2 * k`,
`maxCoeff3 ≤ HP`), an integer zero `(x₀, y₀)` of `g` with `P(x₀, y₀, 1) ≠ (0, 0, 0)`, and a
`RatFunc ℚ̄` parametrization `(A(t)/C(t), B(t)/C(t))` of degree `≤ m` (`1 ≤ m`, `d ≤ k * m + 1`)
such that:
1. `(P₀, P₁, P₂)(x, y, 1)` is proportional to a degree-`≤ 2` polynomial triple `(q₀, q₁, q₂)` in `ℚ̄[t]`;
2. `t` is linearly recovered as `L₁(P(x, y, 1)) / L₂(P(x, y, 1))` with `homogEvalLinear C m L₁ L₂`
   non-vanishing at `P(x₀, y₀, 1)`;

unconditionally constructs a full `CanonicalParam g` with explicit polynomial bit-size bound
(completely independent of `(x₀, y₀)`) and **full nonsingular integer-point surjectivity**. -/
theorem effective_adjoint_to_canonicalParam_of_deg_le_two_and_linear_recovery
    {g : IntBivPoly} {d k m HF HP : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hli_rat : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P₀, P₁, P₂] i).map (Int.castRingHom ℚ)))
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    (hP_pt : (evalInt3 P₀ x₀ y₀ 1, evalInt3 P₁ x₀ y₀ 1, evalInt3 P₂ x₀ y₀ 1) ≠ (0, 0, 0))
    {A B C : Polynomial QbarR}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR A /
        algebraMap (Polynomial QbarR) QbarFunR C) ∨
      Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR B /
        algebraMap (Polynomial QbarR) QbarFunR C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C]
      (toAlgClosure g) = 0)
    {lam : QbarFunR} {q₀ q₁ q₂ : Polynomial QbarR}
    (hq₀_deg : q₀.natDegree ≤ 2) (hq₁_deg : q₁.natDegree ≤ 2) (hq₂_deg : q₂.natDegree ≤ 2)
    (hP₀_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₀.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₀)
    (hP₁_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₁.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₁)
    (hP₂_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₂.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₂)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarR}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hL₂_ne :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₂ ≠ 0)
    (hrec :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₁ / MvPolynomial.aeval ![p₀, p₁, p₂] L₂ =
        algebraMap (Polynomial QbarR) QbarFunR Polynomial.X)
    (hq₀_ne : MvPolynomial.eval
      (fun i => (algebraMap ℚ QbarR)
        (![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)] i))
      (homogEvalLinear C m L₁ L₂) ≠ 0) :
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ 2 * m ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  have hrat_Q := exists_rat_conic_rel_of_deg_le_two hg hdegX hdegY hd h2k
    hP₀_hom hP₁_hom hP₂_hom htrans hon hq₀_deg hq₁_deg hq₂_deg hP₀_ev hP₁_ev hP₂_ev
  have hrat_inv := exists_rat_birational_inverse_of_linear_recovery hg hdegX hdegY hd hdeg_inv
    hP₀_hom hP₁_hom hP₂_hom hA_deg hB_deg hC_deg hC_ne htrans hon hL₁ hL₂ hL₂_ne hrec
    ![(evalInt3 P₀ x₀ y₀ 1 : ℚ), (evalInt3 P₁ x₀ y₀ 1 : ℚ), (evalInt3 P₂ x₀ y₀ 1 : ℚ)] hq₀_ne
  exact effective_step3_step3b_step4_to_canonicalParam hg hdegX hdegY hnh hd hHF
    hk_lt h2k hm hdeg_inv hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hli_rat hg0 hP_pt
    hrat_Q hrat_inv

end Smale5
