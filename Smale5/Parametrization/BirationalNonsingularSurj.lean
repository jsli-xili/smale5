/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Parametrization.ConicProjectionBirat

/-! # Lifting nonsingular integer points

A nonsingular point on the curve lifts through the birational parametrization. A
rational parameter can be represented by a coprime pair of integers.
-/

namespace Smale5

open Polynomial MvPolynomial
open scoped Classical

private abbrev QbarS : Type := AlgebraicNumbers
private abbrev QbarFunS : Type := RatFunc QbarS

/-! ### 1. Truncated Taylor Expansion Modulo `X ^ n` in `ℚ̄[X]` -/

/-- Evaluate a bivariate polynomial `P ∈ ℚ̄[X, Y]` at `(u, v) ∈ ℚ̄[T]²`. -/
noncomputable def evalPoly2 (P : MvPolynomial (Fin 2) QbarS)
    (u v : Polynomial QbarS) : Polynomial QbarS :=
  MvPolynomial.aeval ![u, v] P

lemma evalPoly2_eval (P : MvPolynomial (Fin 2) QbarS) (u v : Polynomial QbarS) (t : QbarS) :
    (evalPoly2 P u v).eval t = MvPolynomial.eval ![u.eval t, v.eval t] P := by
  unfold evalPoly2
  have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval ![u, v]) =
      MvPolynomial.aeval ![u.eval t, v.eval t] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp
  have h := AlgHom.congr_fun hcomp P
  simpa [Polynomial.aeval_def, MvPolynomial.aeval_def, Polynomial.eval₂_at_apply,
    MvPolynomial.eval_eq'] using h

lemma evalPoly2_comp (P : MvPolynomial (Fin 2) QbarS) (u v w : Polynomial QbarS) :
    (evalPoly2 P u v).comp w = evalPoly2 P (u.comp w) (v.comp w) := by
  unfold evalPoly2
  have hcomp : (Polynomial.aeval w).comp (MvPolynomial.aeval ![u, v]) =
      MvPolynomial.aeval ![u.comp w, v.comp w] := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i <;> simp [Polynomial.aeval_def, Polynomial.comp_eq_aeval]
  have h := AlgHom.congr_fun hcomp P
  simpa [Polynomial.comp_eq_aeval] using h

private lemma evalPoly2_aeval_X0 (D u v : Polynomial QbarS) :
    evalPoly2 (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D) u v = D.comp u := by
  unfold evalPoly2
  rw [Polynomial.comp_eq_aeval]
  induction D using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n a => simp [Polynomial.aeval_monomial]

private lemma derivative_aeval_C_X (P : MvPolynomial (Fin 2) QbarS) (x₀ : QbarS) :
    Polynomial.derivative (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] P) =
      MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    fin_cases i
    · change Polynomial.derivative
        (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] (p * MvPolynomial.X 0)) =
        MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X]
          (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero, Polynomial.derivative_mul,
        Polynomial.derivative_C, mul_zero, add_zero, ihp, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      simp
    · change Polynomial.derivative
        (MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X] (p * MvPolynomial.X 1)) =
        MvPolynomial.aeval ![Polynomial.C x₀, Polynomial.X]
          (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      rw [map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, ihp, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self]
      simp

/-- First-order Taylor factorization in the second variable `Y`:
`P(u, v₂) - P(u, v₁) = (v₂ - v₁) * H` where `H(0) = (∂_Y P)(u(0), v₁(0))` whenever
`v₁(0) = v₂(0)`. -/
lemma evalPoly2_sub_dvd_and_const (P : MvPolynomial (Fin 2) QbarS)
    (u v₁ v₂ : Polynomial QbarS) (hv0 : v₁.eval 0 = v₂.eval 0) :
    ∃ H : Polynomial QbarS,
      evalPoly2 P u v₂ - evalPoly2 P u v₁ = (v₂ - v₁) * H ∧
      H.eval 0 = MvPolynomial.eval ![u.eval 0, v₁.eval 0] (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp [evalPoly2]
    · simp
  | add p q ihp ihq =>
    rcases ihp with ⟨Hp, hHp_eq, hHp_0⟩
    rcases ihq with ⟨Hq, hHq_eq, hHq_0⟩
    refine ⟨Hp + Hq, ?_, ?_⟩
    · have h1 : evalPoly2 (p + q) u v₂ = evalPoly2 p u v₂ + evalPoly2 q u v₂ := by
        simp [evalPoly2]
      have h2 : evalPoly2 (p + q) u v₁ = evalPoly2 p u v₁ + evalPoly2 q u v₁ := by
        simp [evalPoly2]
      rw [h1, h2]
      linear_combination hHp_eq + hHq_eq
    · simp only [Polynomial.eval_add, map_add, hHp_0, hHq_0]
  | mul_X p i ihp =>
    rcases ihp with ⟨Hp, hHp_eq, hHp_0⟩
    fin_cases i
    · change ∃ H : Polynomial QbarS,
        evalPoly2 (p * MvPolynomial.X 0) u v₂ - evalPoly2 (p * MvPolynomial.X 0) u v₁ =
          (v₂ - v₁) * H ∧
        H.eval 0 = MvPolynomial.eval ![u.eval 0, v₁.eval 0]
          (MvPolynomial.pderiv 1 (p * MvPolynomial.X 0))
      refine ⟨Hp * u, ?_, ?_⟩
      · have h1 : evalPoly2 (p * MvPolynomial.X 0) u v₂ = evalPoly2 p u v₂ * u := by
          simp [evalPoly2]
        have h2 : evalPoly2 (p * MvPolynomial.X 0) u v₁ = evalPoly2 p u v₁ * u := by
          simp [evalPoly2]
        rw [h1, h2]
        linear_combination u * hHp_eq
      · rw [Polynomial.eval_mul, hHp_0, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp
    · change ∃ H : Polynomial QbarS,
        evalPoly2 (p * MvPolynomial.X 1) u v₂ - evalPoly2 (p * MvPolynomial.X 1) u v₁ =
          (v₂ - v₁) * H ∧
        H.eval 0 = MvPolynomial.eval ![u.eval 0, v₁.eval 0]
          (MvPolynomial.pderiv 1 (p * MvPolynomial.X 1))
      refine ⟨Hp * v₂ + evalPoly2 p u v₁, ?_, ?_⟩
      · have h1 : evalPoly2 (p * MvPolynomial.X 1) u v₂ = evalPoly2 p u v₂ * v₂ := by
          simp [evalPoly2]
        have h2 : evalPoly2 (p * MvPolynomial.X 1) u v₁ = evalPoly2 p u v₁ * v₁ := by
          simp [evalPoly2]
        rw [h1, h2]
        linear_combination v₂ * hHp_eq
      · rw [Polynomial.eval_add, Polynomial.eval_mul, hHp_0, ← hv0, evalPoly2_eval,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        simp

/-- Congruence of `evalPoly2` in both arguments modulo any polynomial `M`. -/
lemma evalPoly2_sub_dvd_of_dvd (P : MvPolynomial (Fin 2) QbarS)
    {M u₁ u₂ v₁ v₂ : Polynomial QbarS}
    (hu : M ∣ (u₂ - u₁)) (hv : M ∣ (v₂ - v₁)) :
    M ∣ (evalPoly2 P u₂ v₂ - evalPoly2 P u₁ v₁) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [evalPoly2]
  | add p q ihp ihq =>
    have h : evalPoly2 (p + q) u₂ v₂ - evalPoly2 (p + q) u₁ v₁ =
        (evalPoly2 p u₂ v₂ - evalPoly2 p u₁ v₁) + (evalPoly2 q u₂ v₂ - evalPoly2 q u₁ v₁) := by
      simp only [evalPoly2, map_add]; ring
    rw [h]
    exact dvd_add ihp ihq
  | mul_X p i ihp =>
    fin_cases i
    · change M ∣ (evalPoly2 (p * MvPolynomial.X 0) u₂ v₂ - evalPoly2 (p * MvPolynomial.X 0) u₁ v₁)
      have h : evalPoly2 (p * MvPolynomial.X 0) u₂ v₂ - evalPoly2 (p * MvPolynomial.X 0) u₁ v₁ =
          (evalPoly2 p u₂ v₂ - evalPoly2 p u₁ v₁) * u₂ + evalPoly2 p u₁ v₁ * (u₂ - u₁) := by
        have h1 : evalPoly2 (p * MvPolynomial.X 0) u₂ v₂ = evalPoly2 p u₂ v₂ * u₂ := by
          simp [evalPoly2]
        have h2 : evalPoly2 (p * MvPolynomial.X 0) u₁ v₁ = evalPoly2 p u₁ v₁ * u₁ := by
          simp [evalPoly2]
        rw [h1, h2]; ring
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_left ihp _) (dvd_mul_of_dvd_right hu _)
    · change M ∣ (evalPoly2 (p * MvPolynomial.X 1) u₂ v₂ - evalPoly2 (p * MvPolynomial.X 1) u₁ v₁)
      have h : evalPoly2 (p * MvPolynomial.X 1) u₂ v₂ - evalPoly2 (p * MvPolynomial.X 1) u₁ v₁ =
          (evalPoly2 p u₂ v₂ - evalPoly2 p u₁ v₁) * v₂ + evalPoly2 p u₁ v₁ * (v₂ - v₁) := by
        have h1 : evalPoly2 (p * MvPolynomial.X 1) u₂ v₂ = evalPoly2 p u₂ v₂ * v₂ := by
          simp [evalPoly2]
        have h2 : evalPoly2 (p * MvPolynomial.X 1) u₁ v₁ = evalPoly2 p u₁ v₁ * v₁ := by
          simp [evalPoly2]
        rw [h1, h2]; ring
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_left ihp _) (dvd_mul_of_dvd_right hv _)

/-- Divisibility by `X ^ n` in `ℚ̄[X]` is equivalent to vanishing of the first `n` coefficients. -/
lemma X_pow_dvd_iff_coeff_zero {p : Polynomial QbarS} {n : ℕ} :
    Polynomial.X ^ n ∣ p ↔ ∀ k < n, p.coeff k = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ k hk
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (not_le.mpr hk)
  · intro h
    rw [Polynomial.X_pow_dvd_iff]
    exact h

/-- Existence of a truncated Taylor polynomial `S_n ∈ ℚ̄[T]` modulo `T ^ n` at a point `(x₀, y₀)`
where `P(x₀, y₀) = 0` and `(∂_Y P)(x₀, y₀) ≠ 0`. -/
theorem exists_taylor_poly (P : MvPolynomial (Fin 2) QbarS) (x₀ y₀ : QbarS)
    (hP0 : MvPolynomial.eval ![x₀, y₀] P = 0)
    (hdY : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 P) ≠ 0) :
    ∀ n : ℕ, ∃ S : Polynomial QbarS,
      S.eval 0 = 0 ∧
      Polynomial.X ^ n ∣ evalPoly2 P (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S) := by
  intro n
  induction n with
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨S, hS0, hdvd⟩
    cases n with
    | zero =>
      refine ⟨0, by simp, ?_⟩
      rw [pow_one, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, evalPoly2_eval]
      simpa using hP0
    | succ m =>
      let r : QbarS :=
        (evalPoly2 P (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S)).coeff (m + 1)
      let dY : QbarS := MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 P)
      let c : QbarS := -r / dY
      let S' : Polynomial QbarS := S + Polynomial.C c * Polynomial.X ^ (m + 1)
      have hS'0 : S'.eval 0 = 0 := by
        simp [S', hS0, zero_pow (Nat.succ_ne_zero m)]
      refine ⟨S', hS'0, ?_⟩
      have hv0 : (Polynomial.C y₀ + S).eval 0 = (Polynomial.C y₀ + S').eval 0 := by
        simp [hS0, hS'0]
      obtain ⟨H, hHeq, hH0⟩ := evalPoly2_sub_dvd_and_const P
        (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S) (Polynomial.C y₀ + S') hv0
      have hsub : (Polynomial.C y₀ + S') - (Polynomial.C y₀ + S) =
          Polynomial.C c * Polynomial.X ^ (m + 1) := by
        simp [S']
      rw [hsub] at hHeq
      have hnew : evalPoly2 P (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S') =
          evalPoly2 P (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S) +
          Polynomial.C c * (Polynomial.X ^ (m + 1) * H) := by
        linear_combination hHeq
      rw [X_pow_dvd_iff_coeff_zero] at hdvd ⊢
      intro k hk
      rw [hnew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      by_cases hlt : k < m + 1
      · rw [hdvd k hlt, ite_eq_right (not_le.mpr hlt), mul_zero, add_zero]
      · have hk_eq : k = m + 1 := by omega
        subst hk_eq
        rw [ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, hH0]
        have hu0 : (Polynomial.C x₀ + Polynomial.X).eval 0 = x₀ := by simp
        have hv10 : (Polynomial.C y₀ + S).eval 0 = y₀ := by simp [hS0]
        rw [hu0, hv10]
        change r + (-r / dY) * dY = 0
        rw [div_mul_cancel₀ _ hdY]
        ring

/-- Uniqueness of the truncated Taylor polynomial modulo `X ^ n` after composing with any
`X' ∈ ℚ̄[T]` vanishing at `0`. -/
theorem taylor_poly_unique (P : MvPolynomial (Fin 2) QbarS) (x₀ y₀ : QbarS)
    (hdY : MvPolynomial.eval ![x₀, y₀] (MvPolynomial.pderiv 1 P) ≠ 0)
    {n : ℕ} {S X' Y' : Polynomial QbarS}
    (hS0 : S.eval 0 = 0) (hX'0 : X'.eval 0 = 0) (hY'0 : Y'.eval 0 = 0)
    (hS_dvd : Polynomial.X ^ n ∣ evalPoly2 P (Polynomial.C x₀ + Polynomial.X) (Polynomial.C y₀ + S))
    (hY'_dvd : Polynomial.X ^ n ∣ evalPoly2 P (Polynomial.C x₀ + X') (Polynomial.C y₀ + Y')) :
    Polynomial.X ^ n ∣ (Y' - S.comp X') := by
  have hX_dvd_X' : Polynomial.X ∣ X' := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hX'0
  have hcomp_dvd : Polynomial.X ^ n ∣
      evalPoly2 P (Polynomial.C x₀ + X') (Polynomial.C y₀ + S.comp X') := by
    rcases hS_dvd with ⟨Q, hQ⟩
    have h1 := congrArg (fun p => p.comp X') hQ
    rw [evalPoly2_comp] at h1
    simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.mul_comp, Polynomial.pow_comp] at h1
    rw [h1]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_dvd_X' n) _
  have hScomp0 : (S.comp X').eval 0 = 0 := by
    rw [Polynomial.eval_comp, hX'0, hS0]
  have hv0 : (Polynomial.C y₀ + S.comp X').eval 0 = (Polynomial.C y₀ + Y').eval 0 := by
    simp [hScomp0, hY'0]
  obtain ⟨H, hHeq, hH0⟩ := evalPoly2_sub_dvd_and_const P
    (Polynomial.C x₀ + X') (Polynomial.C y₀ + S.comp X') (Polynomial.C y₀ + Y') hv0
  have hsub_dvd : Polynomial.X ^ n ∣ (Y' - S.comp X') * H := by
    have hdiff : (Polynomial.C y₀ + Y') - (Polynomial.C y₀ + S.comp X') = Y' - S.comp X' := by
      ring
    rw [← hdiff, ← hHeq]
    exact dvd_sub hY'_dvd hcomp_dvd
  have hH0_ne : H.eval 0 ≠ 0 := by
    rw [hH0]
    have hu0 : (Polynomial.C x₀ + X').eval 0 = x₀ := by simp [hX'0]
    have hv10 : (Polynomial.C y₀ + S.comp X').eval 0 = y₀ := by simp [hScomp0]
    rw [hu0, hv10]
    exact hdY
  have hcop : IsCoprime (Polynomial.X ^ n) H := by
    apply IsCoprime.pow_left
    have hndvd : ¬ (Polynomial.X ∣ H) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact hH0_ne
    exact (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hndvd
  exact hcop.dvd_of_dvd_mul_right hsub_dvd

/-! ### 2. Rational Parameter Recovery and `Y`-Elimination Over `ℚ̄[X]` -/

/-- If `adjoin ℚ̄ {x, y} = ⊤` in `RatFunc ℚ̄`, then `X = R₁(x, y) / R₂(x, y)` for some
bivariate polynomials `R₁, R₂ ∈ ℚ̄[X, Y]` with `R₂(x, y) ≠ 0`. -/
theorem exists_ratFunc_X_eq_div_mvPoly {x y : QbarFunS}
    (hbirat : IntermediateField.adjoin QbarS ({x, y} : Set QbarFunS) = ⊤) :
    ∃ R₁ R₂ : MvPolynomial (Fin 2) QbarS,
      MvPolynomial.aeval ![x, y] R₂ ≠ 0 ∧
      algebraMap (Polynomial QbarS) QbarFunS Polynomial.X * MvPolynomial.aeval ![x, y] R₂ =
        MvPolynomial.aeval ![x, y] R₁ := by
  let S : IntermediateField QbarS QbarFunS :=
    { carrier := { z : QbarFunS | ∃ R₁ R₂ : MvPolynomial (Fin 2) QbarS,
        MvPolynomial.aeval ![x, y] R₂ ≠ 0 ∧
        z = MvPolynomial.aeval ![x, y] R₁ / MvPolynomial.aeval ![x, y] R₂ }
      mul_mem' := by
        rintro _ _ ⟨a₁, a₂, ha₂, rfl⟩ ⟨b₁, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₁, a₂ * b₂, by rw [map_mul]; exact mul_ne_zero ha₂ hb₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, a₂, ha₂, rfl⟩ ⟨b₁, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, a₂ * b₂, by rw [map_mul]; exact mul_ne_zero ha₂ hb₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ ha₂ hb₂]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro z ⟨a₁, a₂, ha₂, rfl⟩
        by_cases ha₁ : MvPolynomial.aeval ![x, y] a₁ = 0
        · refine ⟨0, 1, by simp, ?_⟩
          rw [ha₁, zero_div, inv_zero, map_zero, map_one, zero_div]
        · exact ⟨a₂, a₁, ha₁, inv_div _ _⟩
      algebraMap_mem' := fun c => ⟨MvPolynomial.C c, 1, by simp, by simp⟩ }
  have hxy : ({x, y} : Set QbarFunS) ⊆ (S : Set QbarFunS) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨MvPolynomial.X 0, 1, by simp, by simp⟩
    · exact ⟨MvPolynomial.X 1, 1, by simp, by simp⟩
  have hle : IntermediateField.adjoin QbarS ({x, y} : Set QbarFunS) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr hxy
  rw [hbirat] at hle
  have hXmem : algebraMap (Polynomial QbarS) QbarFunS Polynomial.X ∈ S := hle trivial
  rcases hXmem with ⟨R₁, R₂, hR₂, hXeq⟩
  refine ⟨R₁, R₂, hR₂, ?_⟩
  rw [hXeq, div_mul_cancel₀ _ hR₂]

/-- Clear denominators of a polynomial `P ∈ (RatFunc ℚ̄)[Y]`. -/
private lemma clear_denom_ratFunc_poly_s (P : Polynomial QbarFunS) :
    ∃ (d : Polynomial QbarS) (Q : Polynomial (Polynomial QbarS)),
      d ≠ 0 ∧
      Q.map (algebraMap (Polynomial QbarS) QbarFunS) =
        Polynomial.C (algebraMap (Polynomial QbarS) QbarFunS d) * P := by
  let ι := algebraMap (Polynomial QbarS) QbarFunS
  let d : Polynomial QbarS := ∏ i ∈ P.support, (P.coeff i).denom
  have hd_ne : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact RatFunc.denom_ne_zero (P.coeff i)
  let Q : Polynomial (Polynomial QbarS) :=
    ∑ i ∈ P.support, Polynomial.monomial i
      ((P.coeff i).num * ∏ j ∈ P.support.erase i, (P.coeff j).denom)
  refine ⟨d, Q, hd_ne, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  change ι (Q.coeff k) = ι d * P.coeff k
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
      have hd_split : d = (P.coeff k).denom * ∏ j ∈ P.support.erase k, (P.coeff j).denom :=
        (Finset.mul_prod_erase P.support (fun j => (P.coeff j).denom) hk).symm
      rw [hd_split, map_mul, map_mul]
      have hnum : ι (P.coeff k).num = ι (P.coeff k).denom * P.coeff k := by
        have h := RatFunc.num_div_denom (P.coeff k)
        have hdn : ι (P.coeff k).denom ≠ 0 :=
          (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero _)
        calc ι (P.coeff k).num
            = (ι (P.coeff k).num / ι (P.coeff k).denom) * ι (P.coeff k).denom := by
                rw [div_mul_cancel₀ _ hdn]
          _ = P.coeff k * ι (P.coeff k).denom := by rw [h]
          _ = ι (P.coeff k).denom * P.coeff k := mul_comm _ _
      rw [hnum]; ring
    · intro j _ hjk; exact ite_eq_right hjk
    · intro hnk; exact absurd hk hnk
  · rw [Finset.sum_eq_zero]
    · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, mul_zero, map_zero]
    · intro j hj; exact ite_eq_right (fun (hjk : j = k) => hk (hjk ▸ hj))

/-- `ℚ̄[X, Y] ≃ₐ[ℚ̄] (ℚ̄[X])[Y]`, viewing `Y = X 1` as the outer variable and `X = X 0` as the
inner variable. -/
private noncomputable def bivEquivY :
    MvPolynomial (Fin 2) QbarS ≃ₐ[QbarS] Polynomial (Polynomial QbarS) :=
  swapEquivQbar.trans bivEquivQbar

private lemma bivEquivY_X0 : bivEquivY (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  simp [bivEquivY, swapEquivQbar, MvPolynomial.rename_X, bivEquivQbar_X1]

private lemma bivEquivY_X1 : bivEquivY (MvPolynomial.X 1) = Polynomial.X := by
  simp [bivEquivY, swapEquivQbar, MvPolynomial.rename_X, bivEquivQbar_X0]

private lemma bivEquivY_aeval_X0 (D : Polynomial QbarS) :
    bivEquivY (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D) = Polynomial.C D := by
  induction D using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, bivEquivY_X0, bivEquivY.commutes]
    change Polynomial.C (Polynomial.C a) * Polynomial.C Polynomial.X ^ n =
      Polynomial.C (Polynomial.monomial n a)
    rw [← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

private lemma swapEquivQbar_degreeOf_zero (f : MvPolynomial (Fin 2) QbarS) :
    (swapEquivQbar f).degreeOf 0 = f.degreeOf 1 := by
  let σ := Equiv.swap (0 : Fin 2) 1
  have hσ_inv : ∀ m : Fin 2 →₀ ℕ, (m.mapDomain σ).mapDomain σ = m := by
    intro m
    ext i
    have hcomp : σ ∘ σ = id := by ext j; fin_cases j <;> rfl
    have h1 := Finsupp.mapDomain_comp (f := σ) (g := σ) (v := m)
    rw [hcomp, Finsupp.mapDomain_id] at h1
    exact congrArg (fun f => f i) h1.symm
  have hcoeff : ∀ m : Fin 2 →₀ ℕ,
      (swapEquivQbar f).coeff m = f.coeff (m.mapDomain σ) := by
    intro m
    change (MvPolynomial.rename σ f).coeff m = f.coeff (m.mapDomain σ)
    conv_lhs => rw [← hσ_inv m]
    exact MvPolynomial.coeff_rename_mapDomain σ σ.injective f (m.mapDomain σ)
  simp only [MvPolynomial.degreeOf_eq_sup]
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    have hm' : m.mapDomain σ ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rwa [hcoeff m] at hm
    have hval : m 0 = (m.mapDomain σ) 1 := by
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
      simp [σ]
    rw [hval]
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) hm'
  · apply Finset.sup_le
    intro m hm
    let m' := m.mapDomain σ
    have hm' : m' ∈ (swapEquivQbar f).support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [hcoeff m', hσ_inv m]
      exact hm
    have hval : m 1 = m' 0 := by
      dsimp only [m']
      rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
      simp [σ]
    rw [hval]
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 0) hm'

private lemma natDegree_bivEquivY (f : MvPolynomial (Fin 2) QbarS) :
    (bivEquivY f).natDegree = f.degreeOf 1 := by
  dsimp only [bivEquivY]
  rw [AlgEquiv.trans_apply, natDegree_bivEquivQbar, swapEquivQbar_degreeOf_zero]

/-- If `g ∈ ℤ[X, Y]` is absolutely irreducible with `1 ≤ g.degreeOf 1` and `R₂ ∈ ℚ̄[X, Y]` is not
divisible by `toAlgClosure g`, then there exist `U, V ∈ ℚ̄[X, Y]` and a nonzero univariate
`D ∈ ℚ̄[X]` such that `U * toAlgClosure g + V * R₂ = D(X₀)`. -/
theorem exists_elim_Y_of_not_dvd {g : IntBivPoly}
    (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1)
    {R₂ : MvPolynomial (Fin 2) QbarS} (hndvd : ¬ (toAlgClosure g ∣ R₂)) :
    ∃ (U V : MvPolynomial (Fin 2) QbarS) (D : Polynomial QbarS),
      D ≠ 0 ∧
      U * toAlgClosure g + V * R₂ = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D := by
  let gY : Polynomial (Polynomial QbarS) := bivEquivY (toAlgClosure g)
  let R2Y : Polynomial (Polynomial QbarS) := bivEquivY R₂
  have hgY_irr : Irreducible gY :=
    (MulEquiv.irreducible_iff bivEquivY.toMulEquiv).mpr hg
  have hgY_deg : 1 ≤ gY.natDegree := by
    rw [natDegree_bivEquivY, degreeOf_toAlgClosure]
    exact hdegY
  have hgY_prim : gY.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rcases hr with ⟨q, hq⟩
    rcases hgY_irr.isUnit_or_isUnit hq with hu | hq_u
    · exact Polynomial.isUnit_C.mp hu
    · exfalso
      have hdeg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_u
      have hdeg_gY : gY.natDegree = 0 := by
        rw [hq]
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [Polynomial.natDegree_C_mul hr0, hdeg0]
      omega
  let ι : Polynomial QbarS →+* QbarFunS := algebraMap (Polynomial QbarS) QbarFunS
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial QbarS) QbarFunS
  let gK : Polynomial QbarFunS := gY.map ι
  let R2K : Polynomial QbarFunS := R2Y.map ι
  have hgK_irr : Irreducible gK :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hgY_prim).mp hgY_irr
  have hndvdK : ¬ (gK ∣ R2K) := by
    intro hdvdK
    have hdvd_Y : gY ∣ R2Y :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map QbarFunS hgY_prim).mpr hdvdK
    rcases hdvd_Y with ⟨qY, hqY⟩
    apply hndvd
    refine ⟨bivEquivY.symm qY, ?_⟩
    apply bivEquivY.injective
    rw [map_mul, bivEquivY.apply_symm_apply]
    exact hqY
  have hcopK : IsCoprime gK R2K := (hgK_irr.coprime_iff_not_dvd).mpr hndvdK
  rcases hcopK with ⟨uK, vK, huvK⟩
  obtain ⟨d₁, uY, hd₁, huY⟩ := clear_denom_ratFunc_poly_s uK
  obtain ⟨d₂, vY, hd₂, hvY⟩ := clear_denom_ratFunc_poly_s vK
  let D : Polynomial QbarS := d₁ * d₂
  have hD_ne : D ≠ 0 := mul_ne_zero hd₁ hd₂
  have hmap_bezout :
      (Polynomial.C d₂ * uY * gY + Polynomial.C d₁ * vY * R2Y).map ι =
        (Polynomial.C D).map ι := by
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C]
    change Polynomial.C (ι d₂) * uY.map (algebraMap (Polynomial QbarS) QbarFunS) * gK +
        Polynomial.C (ι d₁) * vY.map (algebraMap (Polynomial QbarS) QbarFunS) * R2K =
      Polynomial.C (ι D)
    rw [huY, hvY]
    change Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * uK) * gK +
        Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * vK) * R2K =
      Polynomial.C (ι (d₁ * d₂))
    calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * uK) * gK +
          Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * vK) * R2K
        = Polynomial.C (ι d₁ * ι d₂) * (uK * gK + vK * R2K) := by
          rw [map_mul]; ring
      _ = Polynomial.C (ι d₁ * ι d₂) * 1 := by rw [huvK]
      _ = Polynomial.C (ι (d₁ * d₂)) := by rw [mul_one, ← map_mul ι]
  have hbezout_Y : Polynomial.C d₂ * uY * gY + Polynomial.C d₁ * vY * R2Y = Polynomial.C D :=
    Polynomial.map_injective ι hι_inj hmap_bezout
  refine ⟨bivEquivY.symm (Polynomial.C d₂ * uY), bivEquivY.symm (Polynomial.C d₁ * vY), D, hD_ne, ?_⟩
  apply bivEquivY.injective
  simp only [map_add, map_mul, bivEquivY.apply_symm_apply, bivEquivY_aeval_X0]
  exact hbezout_Y

/-! ### 3. Order, Homogeneity, and Simple-Root Rationality Lemmas -/

private lemma evalQbar_homog_scale {F : IntBivPoly} {N : ℕ} (hF : F.IsHomogeneous N)
    (c u v : QbarS) :
    evalQbar F (c * u) (c * v) = c ^ N * evalQbar F u v := by
  unfold evalQbar toAlgClosure
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have hdeg : e 0 + e 1 = N := by
    have hmem := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
  calc ((algebraMap QbarS QbarS).comp (Int.castRingHom QbarS)) (F.coeff e) *
        (c ^ e 0 * u ^ e 0 * (c ^ e 1 * v ^ e 1))
      = c ^ (e 0 + e 1) * (((algebraMap QbarS QbarS).comp (Int.castRingHom QbarS)) (F.coeff e) *
          (u ^ e 0 * v ^ e 1)) := by rw [pow_add]; ring
    _ = c ^ N * (((algebraMap QbarS QbarS).comp (Int.castRingHom QbarS)) (F.coeff e) *
          (u ^ e 0 * v ^ e 1)) := by rw [hdeg]

private lemma evalQbar_intCast (F : IntBivPoly) (u v : ℤ) :
    evalQbar F (u : QbarS) (v : QbarS) = ((evalInt F u v : ℤ) : QbarS) := by
  unfold evalQbar evalInt toAlgClosure
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq',
    MvPolynomial.eval_eq', Int.cast_sum]
  apply Finset.sum_congr rfl; intro e _
  rw [Int.cast_mul, Fin.prod_univ_two, Fin.prod_univ_two, Int.cast_mul, Int.cast_pow, Int.cast_pow]
  simp

private lemma evalQbar_eq_eval₂ (F : IntBivPoly) (u v : QbarS) :
    evalQbar F u v = MvPolynomial.eval₂ (Int.castRingHom QbarS) ![u, v] F := by
  unfold evalQbar toAlgClosure
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl

/-- If `F ∈ ℤ[u, v]` is homogeneous of degree `N` and `X ^ m ∣ p`, `X ^ m ∣ q` in `ℚ̄[X]`, then
`X ^ (N * m) ∣ eval₂ (Int.castRingHom _) ![p, q] F`, and its coefficient at `N * m` is
`evalQbar F (p.coeff m) (q.coeff m)`. -/
lemma coeff_homog_eval₂_of_X_pow_dvd {F : IntBivPoly} {N m : ℕ}
    (hF : F.IsHomogeneous N) {p q : Polynomial QbarS}
    (hp : Polynomial.X ^ m ∣ p) (hq : Polynomial.X ^ m ∣ q) :
    Polynomial.X ^ (N * m) ∣
      MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![p, q] F ∧
    (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![p, q] F).coeff (N * m) =
      evalQbar F (p.coeff m) (q.coeff m) := by
  rcases hp with ⟨p₀, hp₀⟩
  rcases hq with ⟨q₀, hq₀⟩
  have hp_c : p.coeff m = p₀.eval 0 := by
    rw [hp₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
  have hq_c : q.coeff m = q₀.eval 0 := by
    rw [hq₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
  have hfac : MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![p, q] F =
      Polynomial.X ^ (N * m) *
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![p₀, q₀] F := by
    rw [hp₀, hq₀, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    have hdeg : e 0 + e 1 = N := by
      have hmem := hF (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
    have hpow : ((Polynomial.X : Polynomial QbarS) ^ m) ^ e 0 * ((Polynomial.X : Polynomial QbarS) ^ m) ^ e 1 = Polynomial.X ^ (N * m) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, hdeg, mul_comm]
    calc (Int.castRingHom (Polynomial QbarS)) (F.coeff e) *
          ((Polynomial.X ^ m) ^ e 0 * p₀ ^ e 0 * ((Polynomial.X ^ m) ^ e 1 * q₀ ^ e 1))
        = ((Polynomial.X ^ m) ^ e 0 * (Polynomial.X ^ m) ^ e 1) *
          ((Int.castRingHom (Polynomial QbarS)) (F.coeff e) * (p₀ ^ e 0 * q₀ ^ e 1)) := by
            ring
      _ = Polynomial.X ^ (N * m) *
          ((Int.castRingHom (Polynomial QbarS)) (F.coeff e) * (p₀ ^ e 0 * q₀ ^ e 1)) := by
            rw [hpow]
  refine ⟨⟨_, hfac⟩, ?_⟩
  rw [hfac, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, hp_c, hq_c, evalQbar_eq_eval₂]
  have hhom : (Polynomial.evalRingHom (0 : QbarS)).comp (Int.castRingHom (Polynomial QbarS)) =
      Int.castRingHom QbarS := by
    apply RingHom.ext; intro n; simp
  change Polynomial.evalRingHom 0
    (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![p₀, q₀] F) = _
  rw [MvPolynomial.hom_eval₂, hhom]
  congr 1; ext i; fin_cases i <;> rfl

/-- For `Q, X' ∈ ℚ̄[T]` with `X ^ m ∣ Q`, `X ^ e ∣ X'`, and `1 ≤ e`, we have
`X ^ (m * e) ∣ Q.comp X'` and `(Q.comp X').coeff (m * e) = Q.coeff m * (X'.coeff e) ^ m`. -/
lemma comp_coeff_mul_of_X_pow_dvd {Q X' : Polynomial QbarS} {m e : ℕ}
    (he : 1 ≤ e) (hQ : Polynomial.X ^ m ∣ Q) (hX' : Polynomial.X ^ e ∣ X') :
    Polynomial.X ^ (m * e) ∣ Q.comp X' ∧
    (Q.comp X').coeff (m * e) = Q.coeff m * (X'.coeff e) ^ m := by
  rcases hQ with ⟨Q₀, hQ₀⟩
  rcases hX' with ⟨X₀, hX₀⟩
  have hQc : Q.coeff m = Q₀.eval 0 := by
    rw [hQ₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
  have hXc : X'.coeff e = X₀.eval 0 := by
    rw [hX₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero]
  have hfac : Q.comp X' = Polynomial.X ^ (m * e) * (X₀ ^ m * Q₀.comp X') := by
    rw [hQ₀, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    conv_lhs => rw [hX₀]
    rw [mul_pow, ← pow_mul, mul_comm e m]
    have hX₀' : Polynomial.X ^ e * X₀ = X' := hX₀.symm
    rw [hX₀']
    ring
  refine ⟨⟨_, hfac⟩, ?_⟩
  rw [hfac, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_comp, hQc, hXc]
  have hX'0 : X'.eval 0 = 0 := by
    rw [hX₀, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega), zero_mul]
  rw [hX'0, mul_comm]

/-- A nonzero polynomial `h ∈ ℚ[X]` whose base-change to `ℚ̄[X]` has only one root `α` and with
`rootMultiplicity α ≤ 1` has `h.natDegree = 1`, hence `α ∈ ℚ`. -/
lemma exists_rat_of_unique_simple_root {h : ℚ[X]} (hh_ne : h ≠ 0) {α : QbarS}
    (hroot : (h.map (algebraMap ℚ QbarS)).eval α = 0)
    (huniq : ∀ β : QbarS, (h.map (algebraMap ℚ QbarS)).eval β = 0 → β = α)
    (hsimple : (h.map (algebraMap ℚ QbarS)).rootMultiplicity α ≤ 1) :
    ∃ q : ℚ, algebraMap ℚ QbarS q = α := by
  let hQ : Polynomial QbarS := h.map (algebraMap ℚ QbarS)
  have hhQ_ne : hQ ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ QbarS).injective).mpr hh_ne
  have hsplits : hQ.Splits := IsAlgClosed.splits hQ
  have hdeg_eq : hQ.natDegree = hQ.roots.card :=
    Polynomial.Splits.natDegree_eq_card_roots hsplits
  have hmem : ∀ β ∈ hQ.roots, β = α := by
    intro β hβ
    exact huniq β ((Polynomial.mem_roots hhQ_ne).mp hβ)
  have hcard_le : hQ.roots.card ≤ 1 := by
    have hsub : hQ.roots ≤ Multiset.replicate (hQ.roots.count α) α := by
      rw [Multiset.le_iff_count]
      intro β
      by_cases hβα : β = α
      · subst hβα; simp
      · have h0 : hQ.roots.count β = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem_β
          exact hβα (hmem β hmem_β)
        rw [h0]; exact Nat.zero_le _
    have hc1 := Multiset.card_le_card hsub
    rw [Multiset.card_replicate, Polynomial.count_roots] at hc1
    exact hc1.trans hsimple
  have hcard_ge : 1 ≤ hQ.roots.card := by
    have hα_mem : α ∈ hQ.roots := (Polynomial.mem_roots hhQ_ne).mpr hroot
    exact (Finset.one_le_card.mpr ⟨α, Multiset.mem_toFinset.mpr hα_mem⟩).trans
      (Multiset.toFinset_card_le hQ.roots)
  have hdegQ : hQ.natDegree = 1 := by omega
  have hdeg : h.natDegree = 1 := by
    have hm : hQ.natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ QbarS).injective h
    omega
  have hc1_ne : h.coeff 1 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hh_ne
  refine ⟨-(h.coeff 0) / h.coeff 1, ?_⟩
  have hh_eq : h = Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hgt : h.natDegree < k + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp
  have hmap_eval : (h.map (algebraMap ℚ QbarS)).eval α =
      algebraMap ℚ QbarS (h.coeff 1) * α + algebraMap ℚ QbarS (h.coeff 0) := by
    conv_lhs => rw [hh_eq]
    simp
  rw [hmap_eval] at hroot
  have hc1Q_ne : algebraMap ℚ QbarS (h.coeff 1) ≠ 0 :=
    (map_ne_zero_iff (algebraMap ℚ QbarS) (algebraMap ℚ QbarS).injective).mpr hc1_ne
  rw [map_div₀, map_neg]
  apply eq_of_sub_eq_zero
  field_simp [hc1Q_ne]
  linear_combination -hroot

/-! ### 4. Denominator-Clearing Congruences Modulo `X ^ n` -/

/-- Homogenized evaluation of `P ∈ ℚ̄[X, Y]` of total degree `≤ M` at `(u, v, w) ∈ ℚ̄[T]³`. -/
private noncomputable def evalHomPoly (P : MvPolynomial (Fin 2) QbarS) (M : ℕ)
    (u v w : Polynomial QbarS) : Polynomial QbarS :=
  ∑ e ∈ P.support, Polynomial.C (P.coeff e) *
    u ^ (e 0) * v ^ (e 1) * w ^ (M - (e 0 + e 1))

private lemma w_pow_mul_evalPoly2_eq_evalHomPoly (P : MvPolynomial (Fin 2) QbarS) {M : ℕ}
    (hPM : P.totalDegree ≤ M) (u v w : Polynomial QbarS) :
    w ^ M * evalPoly2 P u v = evalHomPoly P M (w * u) (w * v) w := by
  dsimp only [evalHomPoly, evalPoly2]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have hle : e 0 + e 1 ≤ M := by
    have := (MvPolynomial.le_totalDegree he).trans hPM
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hpow : w ^ e 0 * w ^ e 1 * w ^ (M - (e 0 + e 1)) = w ^ M := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  change w ^ M * (Polynomial.C (P.coeff e) * (u ^ e 0 * v ^ e 1)) = _
  calc w ^ M * (Polynomial.C (P.coeff e) * (u ^ e 0 * v ^ e 1))
      = (w ^ e 0 * w ^ e 1 * w ^ (M - (e 0 + e 1))) *
          (Polynomial.C (P.coeff e) * (u ^ e 0 * v ^ e 1)) := by rw [hpow]
    _ = Polynomial.C (P.coeff e) * (w ^ e 0 * u ^ e 0) *
          (w ^ e 1 * v ^ e 1) * w ^ (M - (e 0 + e 1)) := by ring

private lemma algebraMap_evalHomPoly (P : MvPolynomial (Fin 2) QbarS) {M : ℕ}
    (hPM : P.totalDegree ≤ M) {aQ bQ cQ : Polynomial QbarS} (hcQ_ne : cQ ≠ 0) :
    let ι := algebraMap (Polynomial QbarS) QbarFunS
    ι (evalHomPoly P M aQ bQ cQ) =
      (ι cQ) ^ M * MvPolynomial.aeval ![ι aQ / ι cQ, ι bQ / ι cQ] P := by
  intro ι
  have hιc_ne : ι cQ ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hcQ_ne
  dsimp only [evalHomPoly]
  rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  have hle : e 0 + e 1 ≤ M := by
    have := (MvPolynomial.le_totalDegree he).trans hPM
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  have hpow : (ι cQ) ^ M = (ι cQ) ^ e 0 * (ι cQ) ^ e 1 * (ι cQ) ^ (M - (e 0 + e 1)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hle]
  have hιC : ι (Polynomial.C (P.coeff e)) = algebraMap QbarS QbarFunS (P.coeff e) := rfl
  rw [hιC, hpow]
  have hax : ι aQ = (ι aQ / ι cQ) * ι cQ := (div_mul_cancel₀ _ hιc_ne).symm
  have hby : ι bQ = (ι bQ / ι cQ) * ι cQ := (div_mul_cancel₀ _ hιc_ne).symm
  conv_lhs => rw [hax, hby, mul_pow, mul_pow]
  ring

private lemma evalHomPoly_comp (P : MvPolynomial (Fin 2) QbarS) (M : ℕ)
    (u v w s : Polynomial QbarS) :
    (evalHomPoly P M u v w).comp s = evalHomPoly P M (u.comp s) (v.comp s) (w.comp s) := by
  dsimp only [evalHomPoly]
  rw [Polynomial.sum_comp]
  apply Finset.sum_congr rfl; intro e _
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp]

private lemma evalHomPoly_sub_dvd (P : MvPolynomial (Fin 2) QbarS) (M : ℕ)
    {K u₁ u₂ v₁ v₂ w : Polynomial QbarS} (hu : K ∣ (u₂ - u₁)) (hv : K ∣ (v₂ - v₁)) :
    K ∣ (evalHomPoly P M u₂ v₂ w - evalHomPoly P M u₁ v₁ w) := by
  dsimp only [evalHomPoly]
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum; intro e _
  have hterm :
      Polynomial.C (P.coeff e) * u₂ ^ e 0 * v₂ ^ e 1 * w ^ (M - (e 0 + e 1)) -
      Polynomial.C (P.coeff e) * u₁ ^ e 0 * v₁ ^ e 1 * w ^ (M - (e 0 + e 1)) =
      Polynomial.C (P.coeff e) * w ^ (M - (e 0 + e 1)) *
        ((u₂ ^ e 0 - u₁ ^ e 0) * v₂ ^ e 1 + u₁ ^ e 0 * (v₂ ^ e 1 - v₁ ^ e 1)) := by ring
  rw [hterm]
  apply dvd_mul_of_dvd_right
  exact dvd_add
    (dvd_mul_of_dvd_left (dvd_trans hu (sub_dvd_pow_sub_pow _ _ (e 0))) _)
    (dvd_mul_of_dvd_right (dvd_trans hv (sub_dvd_pow_sub_pow _ _ (e 1))) _)

private lemma vanish_mod_of_aeval_eq_zero
    {aQ bQ cQ : Polynomial QbarS} (hcQ_ne : cQ ≠ 0)
    (P : MvPolynomial (Fin 2) QbarS)
    (hP0 : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarS) QbarFunS aQ / algebraMap (Polynomial QbarS) QbarFunS cQ,
        algebraMap (Polynomial QbarS) QbarFunS bQ / algebraMap (Polynomial QbarS) QbarFunS cQ] P = 0)
    (x₀Q y₀Q β : QbarS) (n : ℕ) (inv_c : Polynomial QbarS)
    (hcβ : cQ.eval β ≠ 0)
    (hinv : Polynomial.X ^ n ∣ (cQ.comp (Polynomial.C β + Polynomial.X) * inv_c - 1)) :
    Polynomial.X ^ n ∣
      evalPoly2 P
        (Polynomial.C x₀Q + (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c)
        (Polynomial.C y₀Q + (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c) := by
  let c_s := cQ.comp (Polynomial.C β + Polynomial.X)
  let a_s := aQ.comp (Polynomial.C β + Polynomial.X)
  let b_s := bQ.comp (Polynomial.C β + Polynomial.X)
  let X' := (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c
  let Y' := (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c
  let M := P.totalDegree
  have hevalHom_abc : evalHomPoly P M aQ bQ cQ = 0 := by
    apply IsFractionRing.injective (Polynomial QbarS) QbarFunS
    rw [map_zero, algebraMap_evalHomPoly P le_rfl hcQ_ne, hP0, mul_zero]
  have hevalHom_s : evalHomPoly P M a_s b_s c_s = 0 := by
    rw [← evalHomPoly_comp, hevalHom_abc, Polynomial.zero_comp]
  have hcong_u : Polynomial.X ^ n ∣ (c_s * (Polynomial.C x₀Q + X') - a_s) := by
    have heq : c_s * (Polynomial.C x₀Q + X') - a_s =
        (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * (c_s * inv_c - 1) := by
      dsimp only [X', a_s, c_s]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hinv _
  have hcong_v : Polynomial.X ^ n ∣ (c_s * (Polynomial.C y₀Q + Y') - b_s) := by
    have heq : c_s * (Polynomial.C y₀Q + Y') - b_s =
        (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * (c_s * inv_c - 1) := by
      dsimp only [Y', b_s, c_s]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hinv _
  have hdiff := evalHomPoly_sub_dvd P M (w := c_s) hcong_u hcong_v
  rw [hevalHom_s, sub_zero, ← w_pow_mul_evalPoly2_eq_evalHomPoly P le_rfl] at hdiff
  have hcs0 : c_s.eval 0 ≠ 0 := by
    dsimp only [c_s]; rw [Polynomial.eval_comp]; simpa using hcβ
  have hcop_cs : IsCoprime (Polynomial.X ^ n) (c_s ^ M) := by
    apply IsCoprime.pow_left; apply IsCoprime.pow_right
    have hnd : ¬ (Polynomial.X ∣ c_s) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hcs0
    exact (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnd
  exact hcop_cs.dvd_of_dvd_mul_left hdiff

private lemma Xt_rel_mod_of_ratFunc_eq
    {aQ bQ cQ : Polynomial QbarS} (hcQ_ne : cQ ≠ 0)
    (R₁ R₂ : MvPolynomial (Fin 2) QbarS)
    (hXt : algebraMap (Polynomial QbarS) QbarFunS Polynomial.X *
        MvPolynomial.aeval
          ![algebraMap (Polynomial QbarS) QbarFunS aQ / algebraMap (Polynomial QbarS) QbarFunS cQ,
            algebraMap (Polynomial QbarS) QbarFunS bQ / algebraMap (Polynomial QbarS) QbarFunS cQ] R₂ =
        MvPolynomial.aeval
          ![algebraMap (Polynomial QbarS) QbarFunS aQ / algebraMap (Polynomial QbarS) QbarFunS cQ,
            algebraMap (Polynomial QbarS) QbarFunS bQ / algebraMap (Polynomial QbarS) QbarFunS cQ] R₁)
    (x₀Q y₀Q β : QbarS) (n : ℕ) (inv_c : Polynomial QbarS)
    (hcβ : cQ.eval β ≠ 0)
    (hinv : Polynomial.X ^ n ∣ (cQ.comp (Polynomial.C β + Polynomial.X) * inv_c - 1)) :
    Polynomial.X ^ n ∣
      ((Polynomial.C β + Polynomial.X) *
        evalPoly2 R₂
          (Polynomial.C x₀Q + (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c)
          (Polynomial.C y₀Q + (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c) -
       evalPoly2 R₁
          (Polynomial.C x₀Q + (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c)
          (Polynomial.C y₀Q + (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c)) := by
  let c_s := cQ.comp (Polynomial.C β + Polynomial.X)
  let a_s := aQ.comp (Polynomial.C β + Polynomial.X)
  let b_s := bQ.comp (Polynomial.C β + Polynomial.X)
  let X' := (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c
  let Y' := (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * inv_c
  let M := max R₁.totalDegree R₂.totalDegree
  have heval_rel : Polynomial.X * evalHomPoly R₂ M aQ bQ cQ - evalHomPoly R₁ M aQ bQ cQ = 0 := by
    apply IsFractionRing.injective (Polynomial QbarS) QbarFunS
    rw [map_zero, map_sub, map_mul, algebraMap_evalHomPoly R₂ (le_max_right _ _) hcQ_ne,
      algebraMap_evalHomPoly R₁ (le_max_left _ _) hcQ_ne]
    let ι := algebraMap (Polynomial QbarS) QbarFunS
    calc ι Polynomial.X * ((ι cQ) ^ M * MvPolynomial.aeval ![ι aQ / ι cQ, ι bQ / ι cQ] R₂) -
          (ι cQ) ^ M * MvPolynomial.aeval ![ι aQ / ι cQ, ι bQ / ι cQ] R₁
        = (ι cQ) ^ M * (ι Polynomial.X * MvPolynomial.aeval ![ι aQ / ι cQ, ι bQ / ι cQ] R₂ -
            MvPolynomial.aeval ![ι aQ / ι cQ, ι bQ / ι cQ] R₁) := by ring
      _ = 0 := by rw [hXt, sub_self, mul_zero]
  have heval_rel_s : (Polynomial.C β + Polynomial.X) * evalHomPoly R₂ M a_s b_s c_s -
      evalHomPoly R₁ M a_s b_s c_s = 0 := by
    have h1 := congrArg (fun p => p.comp (Polynomial.C β + Polynomial.X)) heval_rel
    rw [Polynomial.zero_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp,
      evalHomPoly_comp, evalHomPoly_comp] at h1
    exact h1
  have hcong_u : Polynomial.X ^ n ∣ (c_s * (Polynomial.C x₀Q + X') - a_s) := by
    have heq : c_s * (Polynomial.C x₀Q + X') - a_s =
        (aQ - Polynomial.C x₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * (c_s * inv_c - 1) := by
      dsimp only [X', a_s, c_s]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hinv _
  have hcong_v : Polynomial.X ^ n ∣ (c_s * (Polynomial.C y₀Q + Y') - b_s) := by
    have heq : c_s * (Polynomial.C y₀Q + Y') - b_s =
        (bQ - Polynomial.C y₀Q * cQ).comp (Polynomial.C β + Polynomial.X) * (c_s * inv_c - 1) := by
      dsimp only [Y', b_s, c_s]
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hinv _
  have hdiffR2 := evalHomPoly_sub_dvd R₂ M (w := c_s) hcong_u hcong_v
  have hdiffR1 := evalHomPoly_sub_dvd R₁ M (w := c_s) hcong_u hcong_v
  have hcomb : Polynomial.X ^ n ∣
      (c_s ^ M * ((Polynomial.C β + Polynomial.X) *
        evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') -
        evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y'))) := by
    have hrew : c_s ^ M * ((Polynomial.C β + Polynomial.X) *
          evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') -
          evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y')) =
        (Polynomial.C β + Polynomial.X) *
          (evalHomPoly R₂ M (c_s * (Polynomial.C x₀Q + X')) (c_s * (Polynomial.C y₀Q + Y')) c_s -
           evalHomPoly R₂ M a_s b_s c_s) -
        (evalHomPoly R₁ M (c_s * (Polynomial.C x₀Q + X')) (c_s * (Polynomial.C y₀Q + Y')) c_s -
         evalHomPoly R₁ M a_s b_s c_s) +
        ((Polynomial.C β + Polynomial.X) * evalHomPoly R₂ M a_s b_s c_s -
         evalHomPoly R₁ M a_s b_s c_s) := by
      rw [← w_pow_mul_evalPoly2_eq_evalHomPoly R₂ (le_max_right _ _),
        ← w_pow_mul_evalPoly2_eq_evalHomPoly R₁ (le_max_left _ _)]; ring
    rw [hrew, heval_rel_s, add_zero]
    exact dvd_sub (dvd_mul_of_dvd_right hdiffR2 _) hdiffR1
  have hcs0 : c_s.eval 0 ≠ 0 := by
    dsimp only [c_s]; rw [Polynomial.eval_comp]; simpa using hcβ
  have hcop_cs : IsCoprime (Polynomial.X ^ n) (c_s ^ M) := by
    apply IsCoprime.pow_left; apply IsCoprime.pow_right
    have hnd : ¬ (Polynomial.X ∣ c_s) := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hcs0
    exact (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnd
  exact hcop_cs.dvd_of_dvd_mul_left hcomb

/-! ### 5. Full Nonsingular Integer-Point Surjectivity of Base-Point-Free Birational Parametrizations -/

/-- Auxiliary identity: for any homogeneous `F ∈ ℤ[u, v]` of degree `N` and `R₁, R₂ ∈ ℚ̄[X, Y]`
with `t · R₂(x, y) = R₁(x, y)` in `RatFunc ℚ̄`, evaluating `F(R₁, R₂)` at `(x, y)` equals
`R₂(x, y) ^ N * toRatFuncQbar (dehomog F)`. -/
private lemma aeval_homog_subst_eq {F : IntBivPoly} {N : ℕ} (hF : F.IsHomogeneous N)
    {x y : QbarFunS} {R₁ R₂ : MvPolynomial (Fin 2) QbarS}
    (hXt : algebraMap (Polynomial QbarS) QbarFunS Polynomial.X * MvPolynomial.aeval ![x, y] R₂ =
      MvPolynomial.aeval ![x, y] R₁) :
    MvPolynomial.aeval ![x, y] (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] F) =
      (MvPolynomial.aeval ![x, y] R₂) ^ N * toRatFuncQbar (dehomog F) := by
  let ι : Polynomial QbarS →+* QbarFunS := algebraMap (Polynomial QbarS) QbarFunS
  let t : QbarFunS := ι Polynomial.X
  have hR₁_eq : MvPolynomial.aeval ![x, y] R₁ = t * MvPolynomial.aeval ![x, y] R₂ := hXt.symm
  have hhom : (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarS →ₐ[QbarS] QbarFunS).toRingHom.comp
      (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) = Int.castRingHom QbarFunS := by
    apply RingHom.ext; intro n; simp
  have hlhs : MvPolynomial.aeval ![x, y]
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] F) =
      MvPolynomial.eval₂ (Int.castRingHom QbarFunS)
        ![t * MvPolynomial.aeval ![x, y] R₂, MvPolynomial.aeval ![x, y] R₂] F := by
    change (MvPolynomial.aeval ![x, y]).toRingHom
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] F) = _
    rw [MvPolynomial.hom_eval₂, hhom]
    congr 1; ext i; fin_cases i
    · exact hR₁_eq
    · rfl
  rw [hlhs, MvPolynomial.eval₂_eq']
  have hrhs : toRatFuncQbar (dehomog F) =
      MvPolynomial.eval₂ (Int.castRingHom QbarFunS) ![t, 1] F := by
    unfold toRatFuncQbar dehomog
    have hcomp1 : (Polynomial.mapRingHom (Int.castRingHom QbarS)).comp (Int.castRingHom ℤ[X]) =
        Int.castRingHom (Polynomial QbarS) := by
      apply RingHom.ext; intro n; simp
    have hcomp2 : ι.comp (Int.castRingHom (Polynomial QbarS)) = Int.castRingHom QbarFunS := by
      apply RingHom.ext; intro n; simp
    change ι (Polynomial.mapRingHom (Int.castRingHom QbarS)
      (MvPolynomial.eval₂ (Int.castRingHom ℤ[X]) ![Polynomial.X, 1] F)) = _
    rw [MvPolynomial.hom_eval₂, hcomp1, MvPolynomial.hom_eval₂, hcomp2]
    congr 1; ext i; fin_cases i
    · simp [t, ι]
    · simp
  rw [hrhs, MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, mul_pow]
  have hdeg : e 0 + e 1 = N := by
    have hmem := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
  calc (Int.castRingHom QbarFunS) (F.coeff e) *
        (t ^ e 0 * (MvPolynomial.aeval ![x, y] R₂) ^ e 0 * (MvPolynomial.aeval ![x, y] R₂) ^ e 1)
      = (MvPolynomial.aeval ![x, y] R₂) ^ (e 0 + e 1) *
        ((Int.castRingHom QbarFunS) (F.coeff e) * t ^ e 0) := by
          rw [pow_add]; ring
    _ = (MvPolynomial.aeval ![x, y] R₂) ^ N *
        ((Int.castRingHom QbarFunS) (F.coeff e) * t ^ e 0) := by
          rw [hdeg]

/-- Core nonsingular surjectivity in the `∂_Y g(x₀, y₀) ≠ 0` branch: every base-point-free
birational homogeneous parametrization `(A, B, C)` of degree `N ≥ 1` attains `(x₀, y₀)` at a
coprime integer pair `(u, v)`. -/
private theorem birational_basepointFree_surj_on_nonsingular_dY
    {g A B C : IntBivPoly} {N : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (_hN : 1 ≤ N) (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC_dehomog : dehomog C ≠ 0)
    (hcop : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B)
    (hon : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0)
    (hbirat : IntermediateField.adjoin QbarS
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunS) = ⊤)
    {x₀ y₀ : ℤ}
    (hg0 : evalInt g x₀ y₀ = 0)
    (hdY : evalInt (MvPolynomial.pderiv 1 g) x₀ y₀ ≠ 0) :
    ∃ u v : ℤ, IsCoprime u v ∧
      evalInt C u v ≠ 0 ∧
      evalInt A u v = x₀ * evalInt C u v ∧
      evalInt B u v = y₀ * evalInt C u v := by
  let x : QbarFunS := toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)
  let y : QbarFunS := toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)
  let x₀Q : QbarS := (x₀ : QbarS)
  let y₀Q : QbarS := (y₀ : QbarS)
  have htrans := transcendental_or_of_adjoin_eq_top hbirat
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  -- Convert `hg0` and `hdY` to `QbarS`.
  have hg0Q : MvPolynomial.eval ![x₀Q, y₀Q] (toAlgClosure g) = 0 := by
    have h1 : MvPolynomial.eval ![x₀Q, y₀Q] (toAlgClosure g) = evalQbar g x₀Q y₀Q := rfl
    rw [h1, evalQbar_intCast, hg0, Int.cast_zero]
  have hdYQ : MvPolynomial.eval ![x₀Q, y₀Q] (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0 := by
    have hpd : MvPolynomial.pderiv 1 (toAlgClosure g) = toAlgClosure (MvPolynomial.pderiv 1 g) := by
      unfold toAlgClosure
      exact MvPolynomial.pderiv_map (φ := Int.castRingHom QbarS) (i := 1) (f := g)
    rw [hpd]
    have h1 : MvPolynomial.eval ![x₀Q, y₀Q] (toAlgClosure (MvPolynomial.pderiv 1 g)) =
        evalQbar (MvPolynomial.pderiv 1 g) x₀Q y₀Q := rfl
    rw [h1, evalQbar_intCast]
    exact Int.cast_ne_zero.mpr hdY
  -- Step 1: Express `t = R₁(x, y) / R₂(x, y)` with `R₂(x, y) ≠ 0`, hence `toAlgClosure g ∤ R₂`.
  obtain ⟨R₁, R₂, hR₂_ne, hXt⟩ := exists_ratFunc_X_eq_div_mvPoly hbirat
  have hndvd : ¬ (toAlgClosure g ∣ R₂) := by
    intro hdvd
    apply hR₂_ne
    have hmem : R₂ ∈ Ideal.span ({toAlgClosure g} : Set (MvPolynomial (Fin 2) QbarS)) :=
      Ideal.mem_span_singleton.mpr hdvd
    rw [← hker] at hmem
    exact hmem
  -- Step 2: Eliminate `Y` to get `U * g + V * R₂ = D(X₀)` with `D ≠ 0`.
  obtain ⟨U, V, D, hD_ne, hbez⟩ := exists_elim_Y_of_not_dvd hg hdegY hndvd
  let k : ℕ := D.rootMultiplicity x₀Q
  have hD_shift_ndvd : ¬ (Polynomial.X ^ (k + 1) ∣ D.comp (Polynomial.C x₀Q + Polynomial.X)) := by
    intro hdvd
    have hcomp := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C x₀Q))
      (Classical.choose_spec hdvd)
    simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.mul_comp, Polynomial.pow_comp] at hcomp
    have hlin : Polynomial.C x₀Q + (Polynomial.X - Polynomial.C x₀Q) = Polynomial.X := by ring
    rw [hlin, Polynomial.comp_X] at hcomp
    have hpow_dvd : (Polynomial.X - Polynomial.C x₀Q) ^ (k + 1) ∣ D := ⟨_, hcomp⟩
    have hle : k + 1 ≤ D.rootMultiplicity x₀Q :=
      (Polynomial.le_rootMultiplicity_iff hD_ne).mpr hpow_dvd
    omega
  obtain ⟨S_base, hS_base0, hS_base_dvd⟩ :=
    exists_taylor_poly (toAlgClosure g) x₀Q y₀Q hg0Q hdYQ (k + 1)
  have hr₂_base_ndvd : ¬ (Polynomial.X ^ (k + 1) ∣
      evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)) := by
    intro hr2_dvd
    apply hD_shift_ndvd
    have hev := congrArg (fun P => evalPoly2 P (Polynomial.C x₀Q + Polynomial.X)
      (Polynomial.C y₀Q + S_base)) hbez
    rw [evalPoly2_aeval_X0] at hev
    rw [← hev]
    simp only [evalPoly2, map_add, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right hS_base_dvd _) (dvd_mul_of_dvd_right hr2_dvd _)
  have hex_m₂ : ∃ m ≤ k,
      (evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)).coeff m ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hr₂_base_ndvd
    rw [X_pow_dvd_iff_coeff_zero]
    intro j hj
    exact hall j (by omega)
  let m₂ : ℕ := Nat.find hex_m₂
  have hm₂_spec := Nat.find_spec hex_m₂
  have hm₂_le : m₂ ≤ k := hm₂_spec.1
  have hm₂_ne : (evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)).coeff m₂ ≠ 0 :=
    hm₂_spec.2
  have hm₂_lt : ∀ j < m₂,
      (evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)).coeff j = 0 := by
    intro j hj
    by_contra hne
    exact Nat.find_min hex_m₂ hj ⟨by omega, hne⟩
  have hTaylor_agree : ∀ (P : MvPolynomial (Fin 2) QbarS) (n : ℕ) (S : Polynomial QbarS),
      m₂ + 1 ≤ n → S.eval 0 = 0 →
      Polynomial.X ^ n ∣ evalPoly2 (toAlgClosure g) (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S) →
      ∀ j ≤ m₂,
        (evalPoly2 P (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S)).coeff j =
        (evalPoly2 P (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)).coeff j := by
    intro P n S hn hS0 hSdvd j hj
    have hSn_m2 : Polynomial.X ^ (m₂ + 1) ∣
        evalPoly2 (toAlgClosure g) (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S) :=
      dvd_trans (pow_dvd_pow Polynomial.X hn) hSdvd
    have hSb_m2 : Polynomial.X ^ (m₂ + 1) ∣
        evalPoly2 (toAlgClosure g) (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base) :=
      dvd_trans (pow_dvd_pow Polynomial.X (by omega : m₂ + 1 ≤ k + 1)) hS_base_dvd
    have hdiffS : Polynomial.X ^ (m₂ + 1) ∣ (S - S_base) := by
      have h := taylor_poly_unique (toAlgClosure g) x₀Q y₀Q hdYQ hS_base0 (by simp) hS0 hSb_m2 hSn_m2
      simpa using h
    have hdiffP : Polynomial.X ^ (m₂ + 1) ∣
        (evalPoly2 P (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S) -
         evalPoly2 P (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)) :=
      evalPoly2_sub_dvd_of_dvd P (by simp) (by
        have : (Polynomial.C y₀Q + S) - (Polynomial.C y₀Q + S_base) = S - S_base := by ring
        rw [this]; exact hdiffS)
    have hcj := (X_pow_dvd_iff_coeff_zero.mp hdiffP) j (by omega)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hcj
    exact hcj
  have hC_map_ne : (dehomog C).map (Int.castRingHom QbarS) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hC_dehomog
  have hC_rf_ne : toRatFuncQbar (dehomog C) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (Polynomial QbarS) QbarFunS)
      (IsFractionRing.injective _ _)).mpr hC_map_ne
  have hg_dvd_AC : toAlgClosure g ∣
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] A -
       MvPolynomial.X 0 * MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C) := by
    rw [← Ideal.mem_span_singleton, ← hker]
    change MvPolynomial.aeval ![x, y]
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] A -
       MvPolynomial.X 0 * MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C) = 0
    rw [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      aeval_homog_subst_eq hA hXt, aeval_homog_subst_eq hC hXt]
    change (MvPolynomial.aeval ![x, y] R₂) ^ N * toRatFuncQbar (dehomog A) -
      (toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)) *
        ((MvPolynomial.aeval ![x, y] R₂) ^ N * toRatFuncQbar (dehomog C)) = 0
    field_simp [hC_rf_ne]
    ring
  have hg_dvd_BC : toAlgClosure g ∣
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] B -
       MvPolynomial.X 1 * MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C) := by
    rw [← Ideal.mem_span_singleton, ← hker]
    change MvPolynomial.aeval ![x, y]
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] B -
       MvPolynomial.X 1 * MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C) = 0
    rw [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
      aeval_homog_subst_eq hB hXt, aeval_homog_subst_eq hC hXt]
    change (MvPolynomial.aeval ![x, y] R₂) ^ N * toRatFuncQbar (dehomog B) -
      (toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)) *
        ((MvPolynomial.aeval ![x, y] R₂) ^ N * toRatFuncQbar (dehomog C)) = 0
    field_simp [hC_rf_ne]
    ring
  have hevalPoly2_subst : ∀ (F : IntBivPoly) (S : Polynomial QbarS),
      evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] F)
        (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S) =
      MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS))
        ![evalPoly2 R₁ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S),
          evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S)] F := by
    intro F S
    unfold evalPoly2
    have hhom : (MvPolynomial.aeval ![Polynomial.C x₀Q + Polynomial.X, Polynomial.C y₀Q + S] :
        MvPolynomial (Fin 2) QbarS →ₐ[QbarS] Polynomial QbarS).toRingHom.comp
        (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) = Int.castRingHom (Polynomial QbarS) := by
      apply RingHom.ext; intro n; simp
    change (MvPolynomial.aeval ![Polynomial.C x₀Q + Polynomial.X, Polynomial.C y₀Q + S]).toRingHom
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] F) = _
    rw [MvPolynomial.hom_eval₂, hhom]
    congr 1; ext i; fin_cases i <;> rfl
  -- Step 3: Case split on whether `r₁_base` has a nonzero coefficient below `m₂`.
  let r₁_base := evalPoly2 R₁ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)
  let r₂_base := evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_base)
  by_cases hr₁_lt : ∃ m < m₂, r₁_base.coeff m ≠ 0
  · -- Case 1: `m₁ < m₂`. Then `(1, 0)` is already a coprime integer preimage.
    let m₁ : ℕ := Nat.find hr₁_lt
    have hm₁_spec := Nat.find_spec hr₁_lt
    have hm₁_lt : m₁ < m₂ := hm₁_spec.1
    have hm₁_ne : r₁_base.coeff m₁ ≠ 0 := hm₁_spec.2
    have hm₁_zero : ∀ j < m₁, r₁_base.coeff j = 0 := by
      intro j hj; by_contra hne; exact Nat.find_min hr₁_lt hj ⟨by omega, hne⟩
    let n₁ : ℕ := max (m₂ + 1) (N * m₁ + 1)
    obtain ⟨S₁, hS₁0, hS₁_dvd⟩ := exists_taylor_poly (toAlgClosure g) x₀Q y₀Q hg0Q hdYQ n₁
    let r₁ := evalPoly2 R₁ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁)
    let r₂ := evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁)
    have hr₁_dvd : Polynomial.X ^ m₁ ∣ r₁ := by
      rw [X_pow_dvd_iff_coeff_zero]; intro j hj
      rw [hTaylor_agree R₁ n₁ S₁ (le_max_left _ _) hS₁0 hS₁_dvd j (by omega)]
      exact hm₁_zero j hj
    have hr₂_dvd : Polynomial.X ^ m₁ ∣ r₂ := by
      rw [X_pow_dvd_iff_coeff_zero]; intro j hj
      rw [hTaylor_agree R₂ n₁ S₁ (le_max_left _ _) hS₁0 hS₁_dvd j (by omega)]
      exact hm₂_lt j (by omega)
    have hr₁_c : r₁.coeff m₁ = r₁_base.coeff m₁ :=
      hTaylor_agree R₁ n₁ S₁ (le_max_left _ _) hS₁0 hS₁_dvd m₁ (by omega)
    have hr₂_c : r₂.coeff m₁ = 0 := by
      rw [hTaylor_agree R₂ n₁ S₁ (le_max_left _ _) hS₁0 hS₁_dvd m₁ (by omega)]
      exact hm₂_lt m₁ hm₁_lt
    have hAC_dvd : Polynomial.X ^ (N * m₁ + 1) ∣
        (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] A -
         (Polynomial.C x₀Q + Polynomial.X) *
           MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C) := by
      rcases hg_dvd_AC with ⟨Q, hQ⟩
      have hev := congrArg (fun P => evalPoly2 P (Polynomial.C x₀Q + Polynomial.X)
        (Polynomial.C y₀Q + S₁)) hQ
      rw [evalPoly2, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hev
      change evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] A)
          (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁) -
        (Polynomial.C x₀Q + Polynomial.X) *
          evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C)
            (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁) = _ at hev
      rw [hevalPoly2_subst A S₁, hevalPoly2_subst C S₁] at hev
      rw [hev, evalPoly2, map_mul]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow Polynomial.X (le_max_right _ _)) hS₁_dvd) _
    have hBC_dvd : Polynomial.X ^ (N * m₁ + 1) ∣
        (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] B -
         (Polynomial.C y₀Q + S₁) *
           MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C) := by
      rcases hg_dvd_BC with ⟨Q, hQ⟩
      have hev := congrArg (fun P => evalPoly2 P (Polynomial.C x₀Q + Polynomial.X)
        (Polynomial.C y₀Q + S₁)) hQ
      rw [evalPoly2, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one] at hev
      change evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] B)
          (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁) -
        (Polynomial.C y₀Q + S₁) *
          evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C)
            (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₁) = _ at hev
      rw [hevalPoly2_subst B S₁, hevalPoly2_subst C S₁] at hev
      rw [hev, evalPoly2, map_mul]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow Polynomial.X (le_max_right _ _)) hS₁_dvd) _
    obtain ⟨_, hA_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hA hr₁_dvd hr₂_dvd
    obtain ⟨_, hB_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hB hr₁_dvd hr₂_dvd
    obtain ⟨hC_dvd_pow, hC_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hC hr₁_dvd hr₂_dvd
    have hX_C_c : ((Polynomial.C x₀Q + Polynomial.X) *
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C).coeff (N * m₁) =
        x₀Q * evalQbar C (r₁.coeff m₁) (r₂.coeff m₁) := by
      rcases hC_dvd_pow with ⟨C₀, hC₀⟩
      have hC₀_0 : C₀.eval 0 = evalQbar C (r₁.coeff m₁) (r₂.coeff m₁) := by
        rw [← hC_c, hC₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          Polynomial.coeff_zero_eq_eval_zero]
      have hmul : (Polynomial.C x₀Q + Polynomial.X) *
          MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C =
          Polynomial.X ^ (N * m₁) * ((Polynomial.C x₀Q + Polynomial.X) * C₀) := by
        rw [hC₀]; ring
      rw [hmul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, hC₀_0]
      simp
    have hY_C_c : ((Polynomial.C y₀Q + S₁) *
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C).coeff (N * m₁) =
        y₀Q * evalQbar C (r₁.coeff m₁) (r₂.coeff m₁) := by
      rcases hC_dvd_pow with ⟨C₀, hC₀⟩
      have hC₀_0 : C₀.eval 0 = evalQbar C (r₁.coeff m₁) (r₂.coeff m₁) := by
        rw [← hC_c, hC₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          Polynomial.coeff_zero_eq_eval_zero]
      have hmul : (Polynomial.C y₀Q + S₁) *
          MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C =
          Polynomial.X ^ (N * m₁) * ((Polynomial.C y₀Q + S₁) * C₀) := by
        rw [hC₀]; ring
      rw [hmul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, hC₀_0]
      simp [hS₁0]
    have hA10Q : evalQbar A 1 0 = x₀Q * evalQbar C 1 0 := by
      have h0 := (X_pow_dvd_iff_coeff_zero.mp hAC_dvd) (N * m₁) (by omega)
      rw [Polynomial.coeff_sub, hA_c, hX_C_c, hr₁_c, hr₂_c, sub_eq_zero] at h0
      have hscA : evalQbar A (r₁_base.coeff m₁) 0 = (r₁_base.coeff m₁) ^ N * evalQbar A 1 0 := by
        simpa using evalQbar_homog_scale hA (r₁_base.coeff m₁) 1 0
      have hscC : evalQbar C (r₁_base.coeff m₁) 0 = (r₁_base.coeff m₁) ^ N * evalQbar C 1 0 := by
        simpa using evalQbar_homog_scale hC (r₁_base.coeff m₁) 1 0
      rw [hscA, hscC] at h0
      exact mul_left_cancel₀ (pow_ne_zero N hm₁_ne) (by linear_combination h0)
    have hB10Q : evalQbar B 1 0 = y₀Q * evalQbar C 1 0 := by
      have h0 := (X_pow_dvd_iff_coeff_zero.mp hBC_dvd) (N * m₁) (by omega)
      rw [Polynomial.coeff_sub, hB_c, hY_C_c, hr₁_c, hr₂_c, sub_eq_zero] at h0
      have hscB : evalQbar B (r₁_base.coeff m₁) 0 = (r₁_base.coeff m₁) ^ N * evalQbar B 1 0 := by
        simpa using evalQbar_homog_scale hB (r₁_base.coeff m₁) 1 0
      have hscC : evalQbar C (r₁_base.coeff m₁) 0 = (r₁_base.coeff m₁) ^ N * evalQbar C 1 0 := by
        simpa using evalQbar_homog_scale hC (r₁_base.coeff m₁) 1 0
      rw [hscB, hscC] at h0
      exact mul_left_cancel₀ (pow_ne_zero N hm₁_ne) (by linear_combination h0)
    have hC10Q_ne : evalQbar C 1 0 ≠ 0 := by
      intro h0
      have hA0 : evalQbar A 1 0 = 0 := by rw [hA10Q, h0, mul_zero]
      have hB0 : evalQbar B 1 0 = 0 := by rw [hB10Q, h0, mul_zero]
      rcases hcop none h0 with hnotA | hnotB
      · exact hnotA hA0
      · exact hnotB hB0
    refine ⟨1, 0, isCoprime_one_left, ?_, ?_, ?_⟩
    · intro h0
      apply hC10Q_ne
      have := evalQbar_intCast C 1 0
      simpa [h0] using this
    · exact Int.cast_injective (α := QbarS) (by
        rw [Int.cast_mul]; have h1 := evalQbar_intCast A 1 0; have h2 := evalQbar_intCast C 1 0
        simpa [← h1, ← h2] using hA10Q)
    · exact Int.cast_injective (α := QbarS) (by
        rw [Int.cast_mul]; have h1 := evalQbar_intCast B 1 0; have h2 := evalQbar_intCast C 1 0
        simpa [← h1, ← h2] using hB10Q)
  · -- Case 2: `∀ j < m₂, r₁_base.coeff j = 0`.
    push Not at hr₁_lt
    let α : QbarS := r₁_base.coeff m₂ / r₂_base.coeff m₂
    let n₂ : ℕ := max (m₂ + 1) (N * m₂ + 1)
    obtain ⟨S₂, hS₂0, hS₂_dvd⟩ := exists_taylor_poly (toAlgClosure g) x₀Q y₀Q hg0Q hdYQ n₂
    let r₁ := evalPoly2 R₁ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂)
    let r₂ := evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂)
    have hr₁_dvd : Polynomial.X ^ m₂ ∣ r₁ := by
      rw [X_pow_dvd_iff_coeff_zero]; intro j hj
      rw [hTaylor_agree R₁ n₂ S₂ (le_max_left _ _) hS₂0 hS₂_dvd j (by omega)]
      exact hr₁_lt j hj
    have hr₂_dvd : Polynomial.X ^ m₂ ∣ r₂ := by
      rw [X_pow_dvd_iff_coeff_zero]; intro j hj
      rw [hTaylor_agree R₂ n₂ S₂ (le_max_left _ _) hS₂0 hS₂_dvd j (by omega)]
      exact hm₂_lt j hj
    have hr₁_c : r₁.coeff m₂ = r₁_base.coeff m₂ :=
      hTaylor_agree R₁ n₂ S₂ (le_max_left _ _) hS₂0 hS₂_dvd m₂ le_rfl
    have hr₂_c : r₂.coeff m₂ = r₂_base.coeff m₂ :=
      hTaylor_agree R₂ n₂ S₂ (le_max_left _ _) hS₂0 hS₂_dvd m₂ le_rfl
    have hAC_dvd : Polynomial.X ^ (N * m₂ + 1) ∣
        (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] A -
         (Polynomial.C x₀Q + Polynomial.X) *
           MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C) := by
      rcases hg_dvd_AC with ⟨Q, hQ⟩
      have hev := congrArg (fun P => evalPoly2 P (Polynomial.C x₀Q + Polynomial.X)
        (Polynomial.C y₀Q + S₂)) hQ
      rw [evalPoly2, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hev
      change evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] A)
          (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂) -
        (Polynomial.C x₀Q + Polynomial.X) *
          evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C)
            (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂) = _ at hev
      rw [hevalPoly2_subst A S₂, hevalPoly2_subst C S₂] at hev
      rw [hev, evalPoly2, map_mul]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow Polynomial.X (le_max_right _ _)) hS₂_dvd) _
    have hBC_dvd : Polynomial.X ^ (N * m₂ + 1) ∣
        (MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] B -
         (Polynomial.C y₀Q + S₂) *
           MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C) := by
      rcases hg_dvd_BC with ⟨Q, hQ⟩
      have hev := congrArg (fun P => evalPoly2 P (Polynomial.C x₀Q + Polynomial.X)
        (Polynomial.C y₀Q + S₂)) hQ
      rw [evalPoly2, map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one] at hev
      change evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] B)
          (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂) -
        (Polynomial.C y₀Q + S₂) *
          evalPoly2 (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarS)) ![R₁, R₂] C)
            (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S₂) = _ at hev
      rw [hevalPoly2_subst B S₂, hevalPoly2_subst C S₂] at hev
      rw [hev, evalPoly2, map_mul]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow Polynomial.X (le_max_right _ _)) hS₂_dvd) _
    obtain ⟨_, hA_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hA hr₁_dvd hr₂_dvd
    obtain ⟨_, hB_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hB hr₁_dvd hr₂_dvd
    obtain ⟨hC_dvd_pow, hC_c⟩ := coeff_homog_eval₂_of_X_pow_dvd hC hr₁_dvd hr₂_dvd
    have hX_C_c : ((Polynomial.C x₀Q + Polynomial.X) *
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C).coeff (N * m₂) =
        x₀Q * evalQbar C (r₁.coeff m₂) (r₂.coeff m₂) := by
      rcases hC_dvd_pow with ⟨C₀, hC₀⟩
      have hC₀_0 : C₀.eval 0 = evalQbar C (r₁.coeff m₂) (r₂.coeff m₂) := by
        rw [← hC_c, hC₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          Polynomial.coeff_zero_eq_eval_zero]
      have hmul : (Polynomial.C x₀Q + Polynomial.X) *
          MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C =
          Polynomial.X ^ (N * m₂) * ((Polynomial.C x₀Q + Polynomial.X) * C₀) := by
        rw [hC₀]; ring
      rw [hmul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, hC₀_0]
      simp
    have hY_C_c : ((Polynomial.C y₀Q + S₂) *
        MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C).coeff (N * m₂) =
        y₀Q * evalQbar C (r₁.coeff m₂) (r₂.coeff m₂) := by
      rcases hC_dvd_pow with ⟨C₀, hC₀⟩
      have hC₀_0 : C₀.eval 0 = evalQbar C (r₁.coeff m₂) (r₂.coeff m₂) := by
        rw [← hC_c, hC₀, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          Polynomial.coeff_zero_eq_eval_zero]
      have hmul : (Polynomial.C y₀Q + S₂) *
          MvPolynomial.eval₂ (Int.castRingHom (Polynomial QbarS)) ![r₁, r₂] C =
          Polynomial.X ^ (N * m₂) * ((Polynomial.C y₀Q + S₂) * C₀) := by
        rw [hC₀]; ring
      rw [hmul, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, hC₀_0]
      simp [hS₂0]
    have hα_mul : r₂_base.coeff m₂ * α = r₁_base.coeff m₂ := mul_div_cancel₀ _ hm₂_ne
    have hAα : evalQbar A α 1 = x₀Q * evalQbar C α 1 := by
      have h0 := (X_pow_dvd_iff_coeff_zero.mp hAC_dvd) (N * m₂) (by omega)
      rw [Polynomial.coeff_sub, hA_c, hX_C_c, hr₁_c, hr₂_c, sub_eq_zero] at h0
      have hscA : evalQbar A (r₁_base.coeff m₂) (r₂_base.coeff m₂) =
          (r₂_base.coeff m₂) ^ N * evalQbar A α 1 := by
        simpa [hα_mul, mul_one] using evalQbar_homog_scale hA (r₂_base.coeff m₂) α 1
      have hscC : evalQbar C (r₁_base.coeff m₂) (r₂_base.coeff m₂) =
          (r₂_base.coeff m₂) ^ N * evalQbar C α 1 := by
        simpa [hα_mul, mul_one] using evalQbar_homog_scale hC (r₂_base.coeff m₂) α 1
      rw [hscA, hscC] at h0
      exact mul_left_cancel₀ (pow_ne_zero N hm₂_ne) (by linear_combination h0)
    have hBα : evalQbar B α 1 = y₀Q * evalQbar C α 1 := by
      have h0 := (X_pow_dvd_iff_coeff_zero.mp hBC_dvd) (N * m₂) (by omega)
      rw [Polynomial.coeff_sub, hB_c, hY_C_c, hr₁_c, hr₂_c, sub_eq_zero] at h0
      have hscB : evalQbar B (r₁_base.coeff m₂) (r₂_base.coeff m₂) =
          (r₂_base.coeff m₂) ^ N * evalQbar B α 1 := by
        simpa [hα_mul, mul_one] using evalQbar_homog_scale hB (r₂_base.coeff m₂) α 1
      have hscC : evalQbar C (r₁_base.coeff m₂) (r₂_base.coeff m₂) =
          (r₂_base.coeff m₂) ^ N * evalQbar C α 1 := by
        simpa [hα_mul, mul_one] using evalQbar_homog_scale hC (r₂_base.coeff m₂) α 1
      rw [hscB, hscC] at h0
      exact mul_left_cancel₀ (pow_ne_zero N hm₂_ne) (by linear_combination h0)
    let aQ : Polynomial QbarS := (dehomog A).map (Int.castRingHom QbarS)
    let bQ : Polynomial QbarS := (dehomog B).map (Int.castRingHom QbarS)
    let cQ : Polynomial QbarS := (dehomog C).map (Int.castRingHom QbarS)
    let P_x : Polynomial QbarS := aQ - Polynomial.C x₀Q * cQ
    let P_y : Polynomial QbarS := bQ - Polynomial.C y₀Q * cQ
    have heval_dehomog : ∀ (F : IntBivPoly) (t : QbarS),
        ((dehomog F).map (Int.castRingHom QbarS)).eval t = evalQbar F t 1 := by
      intro F t
      rw [evalQbar_eq_eval₂]
      unfold dehomog
      have hcomp : (Polynomial.evalRingHom t).comp
          ((Polynomial.mapRingHom (Int.castRingHom QbarS)).comp (Int.castRingHom ℤ[X])) =
          Int.castRingHom QbarS := by
        apply RingHom.ext; intro n; simp
      change Polynomial.evalRingHom t (Polynomial.mapRingHom (Int.castRingHom QbarS)
        (MvPolynomial.eval₂ (Int.castRingHom ℤ[X]) ![Polynomial.X, 1] F)) = _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hcomp]
      congr 1; ext i; fin_cases i <;> simp
    have hPx_ne : P_x ≠ 0 := by
      intro h0
      have hx_const : x = algebraMap QbarS QbarFunS x₀Q := by
        have haQ_eq : aQ = Polynomial.C x₀Q * cQ := sub_eq_zero.mp h0
        have hrf : toRatFuncQbar (dehomog A) =
            algebraMap QbarS QbarFunS x₀Q * toRatFuncQbar (dehomog C) := by
          unfold toRatFuncQbar
          change algebraMap (Polynomial QbarS) QbarFunS aQ = _
          rw [haQ_eq, map_mul]
          rfl
        change toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C) = _
        rw [hrf, mul_div_cancel_right₀ _ hC_rf_ne]
      have hnot_tx : ¬ Transcendental QbarS x := by
        rw [hx_const]
        intro ht
        exact ht ⟨Polynomial.X - Polynomial.C x₀Q, Polynomial.X_sub_C_ne_zero x₀Q, by simp⟩
      have hty : Transcendental QbarS y := htrans.resolve_left hnot_tx
      let g_x0 : Polynomial QbarS := MvPolynomial.aeval ![Polynomial.C x₀Q, Polynomial.X] (toAlgClosure g)
      have hgx0_y : Polynomial.aeval y g_x0 = 0 := by
        have hcomp : (Polynomial.aeval y).comp (MvPolynomial.aeval ![Polynomial.C x₀Q, Polynomial.X]) =
            MvPolynomial.aeval ![x, y] := by
          apply MvPolynomial.algHom_ext
          intro i; fin_cases i
          · simp [hx_const]
          · simp
        exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon
      have hgx0_ne : g_x0 ≠ 0 := by
        intro hg0'
        apply hdYQ
        have h0d : (Polynomial.derivative g_x0).eval y₀Q = 0 := by
          rw [hg0', map_zero, Polynomial.eval_zero]
        rw [derivative_aeval_C_X (toAlgClosure g) x₀Q] at h0d
        have hev : (MvPolynomial.aeval ![Polynomial.C x₀Q, Polynomial.X]
            (MvPolynomial.pderiv 1 (toAlgClosure g))).eval y₀Q =
            MvPolynomial.eval ![x₀Q, y₀Q] (MvPolynomial.pderiv 1 (toAlgClosure g)) := by
          simpa [evalPoly2] using evalPoly2_eval (MvPolynomial.pderiv 1 (toAlgClosure g))
            (Polynomial.C x₀Q) Polynomial.X y₀Q
        rw [← hev]; exact h0d
      exact hty ⟨g_x0, hgx0_ne, hgx0_y⟩
    -- Uniqueness & simple-root property for any common root `β` of `P_x` and `P_y`.
    have huniq_and_simple : ∀ β : QbarS, P_x.eval β = 0 → P_y.eval β = 0 →
        β = α ∧ P_x.rootMultiplicity β ≤ 1 := by
      intro β hPxβ hPyβ
      have hAβ : evalQbar A β 1 = x₀Q * evalQbar C β 1 := by
        have h : aQ.eval β - x₀Q * cQ.eval β = 0 := by
          simpa [P_x, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hPxβ
        rw [heval_dehomog A β, heval_dehomog C β] at h
        exact sub_eq_zero.mp h
      have hBβ : evalQbar B β 1 = y₀Q * evalQbar C β 1 := by
        have h : bQ.eval β - y₀Q * cQ.eval β = 0 := by
          simpa [P_y, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] using hPyβ
        rw [heval_dehomog B β, heval_dehomog C β] at h
        exact sub_eq_zero.mp h
      have hcβ : cQ.eval β ≠ 0 := by
        rw [heval_dehomog C β]
        intro h0
        have hA0 : evalQbar A β 1 = 0 := by rw [hAβ, h0, mul_zero]
        have hB0 : evalQbar B β 1 = 0 := by rw [hBβ, h0, mul_zero]
        rcases hcop (some β) h0 with hnotA | hnotB
        · exact hnotA hA0
        · exact hnotB hB0
      let e : ℕ := P_x.rootMultiplicity β
      have he_pos : 1 ≤ e :=
        (Polynomial.rootMultiplicity_pos hPx_ne).mpr hPxβ
      let n := max (m₂ + 1) ((m₂ + 1) * e + 2)
      let c_s := cQ.comp (Polynomial.C β + Polynomial.X)
      have hcs0 : c_s.eval 0 ≠ 0 := by
        dsimp only [c_s]; rw [Polynomial.eval_comp]; simpa using hcβ
      have hcop_cs : IsCoprime c_s (Polynomial.X ^ n) := by
        apply IsCoprime.pow_right
        have hnd : ¬ (Polynomial.X ∣ c_s) := by
          rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hcs0
        exact ((Polynomial.irreducible_X.coprime_iff_not_dvd).mpr hnd).symm
      rcases hcop_cs with ⟨inv_c, u_c, hinv_eq⟩
      have hinv : Polynomial.X ^ n ∣ (c_s * inv_c - 1) := by
        refine ⟨-u_c, ?_⟩
        linear_combination hinv_eq
      have hinv0 : inv_c.eval 0 ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) hinv_eq
        simp [h0, zero_pow (by omega : n ≠ 0)] at hev
      let X' := P_x.comp (Polynomial.C β + Polynomial.X) * inv_c
      let Y' := P_y.comp (Polynomial.C β + Polynomial.X) * inv_c
      have hpx_dvd_e : Polynomial.X ^ e ∣ P_x.comp (Polynomial.C β + Polynomial.X) := by
        rcases Polynomial.pow_rootMultiplicity_dvd P_x β with ⟨q, hq⟩
        have hc := congrArg (fun p => p.comp (Polynomial.C β + Polynomial.X)) hq
        simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp] at hc
        have hlin : Polynomial.C β + Polynomial.X - Polynomial.C β = Polynomial.X := by ring
        rw [hlin] at hc
        exact ⟨_, hc⟩
      have hpx_ndvd : ¬ (Polynomial.X ^ (e + 1) ∣ P_x.comp (Polynomial.C β + Polynomial.X)) := by
        intro hdvd
        rcases hdvd with ⟨q, hq⟩
        have hc := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C β)) hq
        simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp,
          Polynomial.mul_comp, Polynomial.pow_comp] at hc
        have hlin : Polynomial.C β + (Polynomial.X - Polynomial.C β) = Polynomial.X := by ring
        rw [hlin, Polynomial.comp_X] at hc
        have hle := (Polynomial.le_rootMultiplicity_iff hPx_ne).mpr ⟨_, hc⟩
        omega
      have hX'_dvd : Polynomial.X ^ e ∣ X' := dvd_mul_of_dvd_left hpx_dvd_e _
      have hX'_ce_ne : X'.coeff e ≠ 0 := by
        rcases hpx_dvd_e with ⟨px0, hpx0⟩
        have hpx0_ne : px0.eval 0 ≠ 0 := by
          intro h0
          apply hpx_ndvd
          have hXdvd : Polynomial.X ∣ px0 := by
            rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact h0
          rcases hXdvd with ⟨px1, hpx1⟩
          exact ⟨px1, by rw [hpx0, hpx1]; ring⟩
        have hX'eq : X' = Polynomial.X ^ e * (px0 * inv_c) := by
          dsimp only [X']; rw [hpx0]; ring
        rw [hX'eq, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul]
        exact mul_ne_zero hpx0_ne hinv0
      have hX'0 : X'.eval 0 = 0 := by
        dsimp only [X']; rw [Polynomial.eval_mul, Polynomial.eval_comp]; simp [hPxβ]
      have hY'0 : Y'.eval 0 = 0 := by
        dsimp only [Y']; rw [Polynomial.eval_mul, Polynomial.eval_comp]; simp [hPyβ]
      obtain ⟨S_n, hSn0, hSn_dvd⟩ := exists_taylor_poly (toAlgClosure g) x₀Q y₀Q hg0Q hdYQ n
      have hg_X'Y' : Polynomial.X ^ n ∣
          evalPoly2 (toAlgClosure g) (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') :=
        vanish_mod_of_aeval_eq_zero hC_map_ne (toAlgClosure g) hon x₀Q y₀Q β n inv_c hcβ hinv
      have hY'_uniq : Polynomial.X ^ n ∣ (Y' - S_n.comp X') :=
        taylor_poly_unique (toAlgClosure g) x₀Q y₀Q hdYQ hSn0 hX'0 hY'0 hSn_dvd hg_X'Y'
      have hXt_n : Polynomial.X ^ n ∣
          ((Polynomial.C β + Polynomial.X) *
            evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') -
           evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y')) :=
        Xt_rel_mod_of_ratFunc_eq hC_map_ne R₁ R₂ hXt x₀Q y₀Q β n inv_c hcβ hinv
      let r₁n := evalPoly2 R₁ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_n)
      let r₂n := evalPoly2 R₂ (Polynomial.C x₀Q + Polynomial.X) (Polynomial.C y₀Q + S_n)
      have hcomp_R1 : r₁n.comp X' =
          evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + S_n.comp X') := by
        dsimp only [r₁n]; rw [evalPoly2_comp]; simp
      have hcomp_R2 : r₂n.comp X' =
          evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + S_n.comp X') := by
        dsimp only [r₂n]; rw [evalPoly2_comp]; simp
      have hR1_cong : Polynomial.X ^ n ∣
          (evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') - r₁n.comp X') := by
        rw [hcomp_R1]
        exact evalPoly2_sub_dvd_of_dvd R₁ (by simp)
          (by have : (Polynomial.C y₀Q + Y') - (Polynomial.C y₀Q + S_n.comp X') = Y' - S_n.comp X' := by ring
              rw [this]; exact hY'_uniq)
      have hR2_cong : Polynomial.X ^ n ∣
          (evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') - r₂n.comp X') := by
        rw [hcomp_R2]
        exact evalPoly2_sub_dvd_of_dvd R₂ (by simp)
          (by have : (Polynomial.C y₀Q + Y') - (Polynomial.C y₀Q + S_n.comp X') = Y' - S_n.comp X' := by ring
              rw [this]; exact hY'_uniq)
      have hmaster : Polynomial.X ^ n ∣
          (Polynomial.X * r₂n.comp X' - (r₁n - Polynomial.C β * r₂n).comp X') := by
        have hrew : Polynomial.X * r₂n.comp X' - (r₁n - Polynomial.C β * r₂n).comp X' =
            ((Polynomial.C β + Polynomial.X) *
              evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') -
             evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y')) -
            (Polynomial.C β + Polynomial.X) *
              (evalPoly2 R₂ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') - r₂n.comp X') +
            (evalPoly2 R₁ (Polynomial.C x₀Q + X') (Polynomial.C y₀Q + Y') - r₁n.comp X') := by
          simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]; ring
        rw [hrew]
        exact dvd_add (dvd_sub hXt_n (dvd_mul_of_dvd_right hR2_cong _)) hR1_cong
      have hr₁n_dvd : Polynomial.X ^ m₂ ∣ r₁n := by
        rw [X_pow_dvd_iff_coeff_zero]; intro j hj
        rw [hTaylor_agree R₁ n S_n (le_max_left _ _) hSn0 hSn_dvd j (by omega)]
        exact hr₁_lt j hj
      have hr₂n_dvd : Polynomial.X ^ m₂ ∣ r₂n := by
        rw [X_pow_dvd_iff_coeff_zero]; intro j hj
        rw [hTaylor_agree R₂ n S_n (le_max_left _ _) hSn0 hSn_dvd j (by omega)]
        exact hm₂_lt j hj
      have hr₁n_c : r₁n.coeff m₂ = r₁_base.coeff m₂ :=
        hTaylor_agree R₁ n S_n (le_max_left _ _) hSn0 hSn_dvd m₂ le_rfl
      have hr₂n_c : r₂n.coeff m₂ = r₂_base.coeff m₂ :=
        hTaylor_agree R₂ n S_n (le_max_left _ _) hSn0 hSn_dvd m₂ le_rfl
      obtain ⟨hXr₂_dvd, hr₂_comp_c⟩ := comp_coeff_mul_of_X_pow_dvd he_pos hr₂n_dvd hX'_dvd
      have hQβ_dvd : Polynomial.X ^ m₂ ∣ (r₁n - Polynomial.C β * r₂n) :=
        dvd_sub hr₁n_dvd (dvd_mul_of_dvd_right hr₂n_dvd _)
      obtain ⟨_, hQβ_comp_c⟩ := comp_coeff_mul_of_X_pow_dvd he_pos hQβ_dvd hX'_dvd
      have hβα : β = α := by
        have hlt_n : m₂ * e < n := by
          have : m₂ * e < (m₂ + 1) * e + 2 := by nlinarith
          exact lt_of_lt_of_le this (le_max_right _ _)
        have h0 := (X_pow_dvd_iff_coeff_zero.mp hmaster) (m₂ * e) hlt_n
        rw [Polynomial.coeff_sub] at h0
        have h1 : (Polynomial.X * r₂n.comp X').coeff (m₂ * e) = 0 := by
          have hd : Polynomial.X ^ (m₂ * e + 1) ∣ Polynomial.X * r₂n.comp X' := by
            rw [pow_succ']
            exact mul_dvd_mul_left Polynomial.X hXr₂_dvd
          exact (X_pow_dvd_iff_coeff_zero.mp hd) (m₂ * e) (by omega)
        rw [h1, zero_sub, neg_eq_zero, hQβ_comp_c, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          hr₁n_c, hr₂n_c] at h0
        have hpow_ne : (X'.coeff e) ^ m₂ ≠ 0 := pow_ne_zero m₂ hX'_ce_ne
        have hsub0 : r₁_base.coeff m₂ - β * r₂_base.coeff m₂ = 0 :=
          (mul_eq_zero.mp h0).resolve_right hpow_ne
        dsimp only [α]
        rw [eq_div_iff hm₂_ne]
        linear_combination -hsub0
      refine ⟨hβα, ?_⟩
      by_contra he_gt
      have he_ge2 : 2 ≤ e := by omega
      have hQα_dvd : Polynomial.X ^ (m₂ + 1) ∣ (r₁n - Polynomial.C β * r₂n) := by
        rw [X_pow_dvd_iff_coeff_zero]
        intro j hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hlt : j < m₂
        · rw [hTaylor_agree R₁ n S_n (le_max_left _ _) hSn0 hSn_dvd j (by omega),
            hTaylor_agree R₂ n S_n (le_max_left _ _) hSn0 hSn_dvd j (by omega),
            hr₁_lt j hlt, hm₂_lt j hlt, mul_zero, sub_zero]
        · have hjm : j = m₂ := by omega
          subst hjm
          rw [hr₁n_c, hr₂n_c, hβα]
          dsimp only [α]
          rw [div_mul_cancel₀ _ hm₂_ne, sub_self]
      obtain ⟨hQα_comp_dvd, _⟩ := comp_coeff_mul_of_X_pow_dvd he_pos hQα_dvd hX'_dvd
      have hlt_n : m₂ * e + 1 < n := by
        have : m₂ * e + 1 < (m₂ + 1) * e + 2 := by nlinarith
        exact lt_of_lt_of_le this (le_max_right _ _)
      have h0 := (X_pow_dvd_iff_coeff_zero.mp hmaster) (m₂ * e + 1) hlt_n
      rw [Polynomial.coeff_sub] at h0
      have hQα_zero : ((r₁n - Polynomial.C β * r₂n).comp X').coeff (m₂ * e + 1) = 0 := by
        have hlt_me : m₂ * e + 1 < (m₂ + 1) * e := by nlinarith
        exact (X_pow_dvd_iff_coeff_zero.mp hQα_comp_dvd) (m₂ * e + 1) hlt_me
      have hXr₂_val : (Polynomial.X * r₂n.comp X').coeff (m₂ * e + 1) =
          r₂_base.coeff m₂ * (X'.coeff e) ^ m₂ := by
        rw [Polynomial.coeff_X_mul, hr₂_comp_c, hr₂n_c]
      rw [hQα_zero, sub_zero, hXr₂_val] at h0
      exact mul_ne_zero hm₂_ne (pow_ne_zero m₂ hX'_ce_ne) h0
    -- Rationality of `α` via `gcd` in `ℚ[X]`.
    let P_x_rat : ℚ[X] := (dehomog A - Polynomial.C x₀ * dehomog C).map (Int.castRingHom ℚ)
    let P_y_rat : ℚ[X] := (dehomog B - Polynomial.C y₀ * dehomog C).map (Int.castRingHom ℚ)
    have hPx_map : P_x_rat.map (algebraMap ℚ QbarS) = P_x := by
      dsimp only [P_x_rat, P_x, aQ, cQ]
      rw [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
      have hcomp : (algebraMap ℚ QbarS).comp (Int.castRingHom ℚ) = Int.castRingHom QbarS := by
        apply RingHom.ext; intro n; simp
      rw [hcomp]; rfl
    have hPy_map : P_y_rat.map (algebraMap ℚ QbarS) = P_y := by
      dsimp only [P_y_rat, P_y, bQ, cQ]
      rw [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]
      have hcomp : (algebraMap ℚ QbarS).comp (Int.castRingHom ℚ) = Int.castRingHom QbarS := by
        apply RingHom.ext; intro n; simp
      rw [hcomp]; rfl
    let h_rat : ℚ[X] := EuclideanDomain.gcd P_x_rat P_y_rat
    have hPx_rat_ne : P_x_rat ≠ 0 := by
      intro h0; apply hPx_ne; rw [← hPx_map, h0, Polynomial.map_zero]
    have hh_ne : h_rat ≠ 0 := by
      intro h0
      have hdvd : h_rat ∣ P_x_rat := EuclideanDomain.gcd_dvd_left _ _
      rw [h0, zero_dvd_iff] at hdvd
      exact hPx_rat_ne hdvd
    have hh_root : (h_rat.map (algebraMap ℚ QbarS)).eval α = 0 := by
      have hbez := EuclideanDomain.gcd_eq_gcd_ab P_x_rat P_y_rat
      have hmap := congrArg (Polynomial.map (algebraMap ℚ QbarS)) hbez
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hPx_map, hPy_map] at hmap
      have hev := congrArg (Polynomial.eval α) hmap
      have hPxα : P_x.eval α = 0 := by
        dsimp only [P_x]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          heval_dehomog A α, heval_dehomog C α, hAα, sub_self]
      have hPyα : P_y.eval α = 0 := by
        dsimp only [P_y]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          heval_dehomog B α, heval_dehomog C α, hBα, sub_self]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hPxα, hPyα, zero_mul,
        add_zero] at hev
      exact hev
    have hh_uniq : ∀ β : QbarS, (h_rat.map (algebraMap ℚ QbarS)).eval β = 0 → β = α := by
      intro β hβ
      have hdx : h_rat.map (algebraMap ℚ QbarS) ∣ P_x := by
        rw [← hPx_map]; exact Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left _ _)
      have hdy : h_rat.map (algebraMap ℚ QbarS) ∣ P_y := by
        rw [← hPy_map]; exact Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_right _ _)
      rcases hdx with ⟨qx, hqx⟩
      rcases hdy with ⟨qy, hqy⟩
      have hPxβ : P_x.eval β = 0 := by rw [hqx, Polynomial.eval_mul, hβ, zero_mul]
      have hPyβ : P_y.eval β = 0 := by rw [hqy, Polynomial.eval_mul, hβ, zero_mul]
      exact (huniq_and_simple β hPxβ hPyβ).1
    have hh_simple : (h_rat.map (algebraMap ℚ QbarS)).rootMultiplicity α ≤ 1 := by
      have hPxα : P_x.eval α = 0 := by
        dsimp only [P_x]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          heval_dehomog A α, heval_dehomog C α, hAα, sub_self]
      have hPyα : P_y.eval α = 0 := by
        dsimp only [P_y]; rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          heval_dehomog B α, heval_dehomog C α, hBα, sub_self]
      have hdx : h_rat.map (algebraMap ℚ QbarS) ∣ P_x := by
        rw [← hPx_map]; exact Polynomial.map_dvd _ (EuclideanDomain.gcd_dvd_left _ _)
      exact (Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hPx_ne hdx α).trans
        (huniq_and_simple α hPxα hPyα).2
    obtain ⟨q, hqα⟩ := exists_rat_of_unique_simple_root hh_ne hh_root hh_uniq hh_simple
    -- Lift `q = u / v` to coprime `(u, v) ∈ ℤ²`.
    let u : ℤ := q.num
    let v : ℤ := (q.den : ℤ)
    have hv_ne : v ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
    have hvQ_ne : (v : QbarS) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
    have hcop_uv : IsCoprime u v := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced
    have huv_α : (u : QbarS) = (v : QbarS) * α := by
      rw [← hqα]
      have hq_eq : (q.num : ℚ) = (q.den : ℚ) * q := by
        rw [mul_comm, Rat.mul_den_eq_num]
      have hq_map := congrArg (algebraMap ℚ QbarS) hq_eq
      rw [map_mul, map_intCast, map_natCast] at hq_map
      exact hq_map
    have hscale : ∀ (F : IntBivPoly), F.IsHomogeneous N →
        evalQbar F (u : QbarS) (v : QbarS) = (v : QbarS) ^ N * evalQbar F α 1 := by
      intro F hF
      simpa [huv_α, mul_one] using evalQbar_homog_scale hF (v : QbarS) α 1
    have hCα_ne : evalQbar C α 1 ≠ 0 := by
      intro h0
      have hA0 : evalQbar A α 1 = 0 := by rw [hAα, h0, mul_zero]
      have hB0 : evalQbar B α 1 = 0 := by rw [hBα, h0, mul_zero]
      rcases hcop (some α) h0 with hnotA | hnotB
      · exact hnotA hA0
      · exact hnotB hB0
    refine ⟨u, v, hcop_uv, ?_, ?_, ?_⟩
    · intro h0
      have h1 : evalQbar C (u : QbarS) (v : QbarS) = 0 := by
        rw [evalQbar_intCast, h0, Int.cast_zero]
      rw [hscale C hC] at h1
      exact mul_ne_zero (pow_ne_zero N hvQ_ne) hCα_ne h1
    · exact Int.cast_injective (α := QbarS) (by
        rw [Int.cast_mul, ← evalQbar_intCast A, ← evalQbar_intCast C, hscale A hA, hscale C hC, hAα]
        ring)
    · exact Int.cast_injective (α := QbarS) (by
        rw [Int.cast_mul, ← evalQbar_intCast B, ← evalQbar_intCast C, hscale B hB, hscale C hC, hBα]
        ring)

/-- Swap the two variables `0 ↔ 1` of an `IntBivPoly`. -/
private noncomputable def swapIntBiv (g : IntBivPoly) : IntBivPoly :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g

private lemma pderiv_one_swapIntBiv (g : IntBivPoly) :
    MvPolynomial.pderiv 1 (swapIntBiv g) = swapIntBiv (MvPolynomial.pderiv 0 g) := by
  unfold swapIntBiv
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ihp =>
    fin_cases i
    · change MvPolynomial.pderiv 1 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (p * MvPolynomial.X 0)) =
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0))
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      have h01 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
      rw [h01, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_self, map_add, map_mul,
        MvPolynomial.rename_X, h01, ihp]
      simp
    · change MvPolynomial.pderiv 1 (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (p * MvPolynomial.X 1)) =
        MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1))
      rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      have h10 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
      rw [h10, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_add, map_mul,
        MvPolynomial.rename_X, h10, ihp]
      simp

/-- **Full Nonsingular Integer-Point Surjectivity of Base-Point-Free Birational Parametrizations**:
Every base-point-free birational homogeneous parametrization `(A, B, C)` of degree `N ≥ 1` of an
absolutely irreducible curve `g ∈ ℤ[X, Y]` (`1 ≤ deg_X g`, `1 ≤ deg_Y g`) attains **every**
nonsingular integer zero `(x₀, y₀)` of `g` at a coprime integer pair `(u, v)`. -/
theorem birational_basepointFree_surj_on_nonsingular
    {g A B C : IntBivPoly} {N : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hN : 1 ≤ N) (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC_dehomog : dehomog C ≠ 0)
    (hcop : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B)
    (hon : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0)
    (hbirat : IntermediateField.adjoin QbarS
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunS) = ⊤)
    {x₀ y₀ : ℤ} (hns : IsNonsingularIntZero g x₀ y₀) :
    ∃ u v : ℤ, IsCoprime u v ∧
      evalInt C u v ≠ 0 ∧
      evalInt A u v = x₀ * evalInt C u v ∧
      evalInt B u v = y₀ * evalInt C u v := by
  rcases hns with ⟨hg0, hdX | hdY⟩
  · -- `∂_X g(x₀, y₀) ≠ 0`: swap `X ↔ Y`, `A ↔ B`, `x₀ ↔ y₀` and apply the `∂_Y` theorem.
    let g' := swapIntBiv g
    have htoAlg : toAlgClosure g' = swapEquivQbar (toAlgClosure g) := by
      unfold toAlgClosure g' swapIntBiv swapEquivQbar
      rw [MvPolynomial.renameEquiv_apply]
      exact MvPolynomial.map_rename (Int.castRingHom QbarS) (Equiv.swap (0 : Fin 2) 1) g
    have hg' : IsAbsIrreducible g' := by
      unfold IsAbsIrreducible
      rw [htoAlg]
      exact (MulEquiv.irreducible_iff swapEquivQbar.toMulEquiv).mpr hg
    have hdegX' : 1 ≤ g'.degreeOf 0 := by
      rw [← degreeOf_toAlgClosure g' 0, htoAlg, swapEquivQbar_degreeOf_zero, degreeOf_toAlgClosure]
      exact hdegY
    have hdegY' : 1 ≤ g'.degreeOf 1 := by
      have h1 : g'.degreeOf 1 = (swapEquivQbar (toAlgClosure g')).degreeOf 0 := by
        rw [swapEquivQbar_degreeOf_zero, degreeOf_toAlgClosure]
      have h2 : swapEquivQbar (toAlgClosure g') = toAlgClosure g := by
        rw [htoAlg]
        unfold swapEquivQbar
        change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (toAlgClosure g)) = toAlgClosure g
        rw [MvPolynomial.rename_rename]
        have : (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) ∘ Equiv.swap (0 : Fin 2) 1 = id := by
          ext i; fin_cases i <;> rfl
        rw [this, MvPolynomial.rename_id]
        rfl
      rw [h1, h2, degreeOf_toAlgClosure]
      exact hdegX
    have hcop' : ∀ pt ∈ projRoots C, pt ∉ projRoots B ∨ pt ∉ projRoots A := fun pt hpt =>
      (hcop pt hpt).symm
    have hon' : MvPolynomial.aeval
        ![toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C),
          toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)]
        (toAlgClosure g') = 0 := by
      rw [htoAlg]
      unfold swapEquivQbar
      change MvPolynomial.aeval _ (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (toAlgClosure g)) = 0
      rw [MvPolynomial.aeval_rename]
      have hcomp : ![toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C),
          toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)] ∘ (Equiv.swap (0 : Fin 2) 1) =
          ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
            toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hon
    have hbirat' : IntermediateField.adjoin QbarS
        ({toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C),
          toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)} : Set QbarFunS) = ⊤ := by
      rw [Set.pair_comm]; exact hbirat
    have hg0' : evalInt g' y₀ x₀ = 0 := by
      unfold evalInt g' swapIntBiv
      rw [MvPolynomial.eval_rename]
      have hcomp : ![y₀, x₀] ∘ (Equiv.swap (0 : Fin 2) 1) = ![x₀, y₀] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hg0
    have hdY' : evalInt (MvPolynomial.pderiv 1 g') y₀ x₀ ≠ 0 := by
      rw [pderiv_one_swapIntBiv]
      unfold evalInt swapIntBiv
      rw [MvPolynomial.eval_rename]
      have hcomp : ![y₀, x₀] ∘ (Equiv.swap (0 : Fin 2) 1) = ![x₀, y₀] := by
        ext i; fin_cases i <;> rfl
      rw [hcomp]; exact hdX
    obtain ⟨u, v, hcop_uv, hCuv, hBuv, hAuv⟩ :=
      birational_basepointFree_surj_on_nonsingular_dY hg' hdegX' hdegY' hN hB hA hC hC_dehomog
        hcop' hon' hbirat' hg0' hdY'
    exact ⟨u, v, hcop_uv, hCuv, hAuv, hBuv⟩
  · exact birational_basepointFree_surj_on_nonsingular_dY hg hdegX hdegY hN hA hB hC hC_dehomog
      hcop hon hbirat hg0 hdY

/-! ### 6. Upgraded Parametrization with Full Nonsingular Integer-Point Surjectivity -/

/-- **Arbitrary-Degree Birational Parametrization → Full-Surjective `CanonicalParam g`**:
Upgrades `canonicalParam_of_birational_param` (`Smale5.Parametrization.NonhyperbolicArbDeg`) so that the produced
`CanonicalParam g` is unconditionally surjective via coprime `(u, v)` onto **every** nonsingular
integer zero of `g`, with explicit polynomial bit-size bound. -/
theorem canonicalParam_of_birational_param_full
    {g A B C : IntBivPoly} {d N H : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree ≤ d)
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC_dehomog : dehomog C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hpoly : pullback3 (homogBiv g d) A B C = 0)
    (hbirat : IntermediateField.adjoin QbarS
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunS) = ⊤)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁)) :
    let H' := (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ N ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧ evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  have hC0 : C ≠ 0 := fun h0 => hC_dehomog (by rw [h0]; simp [dehomog])
  obtain ⟨N', G, A', B', C', hN'_pos, hN'_le, _, hG_ne, hA'_hom, hB'_hom, hC'_hom, hC'_ne,
    hA_eq, hB_eq, hC_eq, hA'_H, hB'_H, hC'_H, hcop', hrat_A, hrat_B, _, hnonconst'⟩ :=
    remove_basepoints_homog hA hB hC hC0 hAH hBH hCH hnonconst
  obtain ⟨hpoly', hon'⟩ := onCurve_of_remove_basepoints hd hG_ne hA_eq hB_eq hC_eq hpoly
  have hC'_dehomog : dehomog C' ≠ 0 := by
    intro h0
    apply hC'_ne
    rw [← homogUniv_dehomog hC'_hom, h0]
    simp [homogUniv]
  have hon_rat : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0 :=
    aeval_toAlgClosure_eq_zero_of_pullback3 hd hC_dehomog hpoly
  have hon_rat' : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C'),
        toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C')]
      (toAlgClosure g) = 0 := by
    rw [hrat_A, hrat_B]; exact hon_rat
  have hbirat' : IntermediateField.adjoin QbarS
      ({toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C'),
        toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C')} : Set QbarFunS) = ⊤ := by
    rw [hrat_A, hrat_B]; exact hbirat
  have htrans := transcendental_or_of_adjoin_eq_top hbirat
  have hinf_orig : { v : CurvePlace QbarFunS |
      1 < v.1 (toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)) ∨
      1 < v.1 (toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)) }.encard ≤ 2 :=
    placesAtInf_le_two_of_birational_param hg hdegX hdegY hnh htrans hbirat hon_rat
  have hinf' : { v : CurvePlace QbarFunS |
      1 < v.1 (toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C')) ∨
      1 < v.1 (toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C')) }.encard ≤ 2 := by
    rw [hrat_A, hrat_B]; exact hinf_orig
  obtain ⟨cp, hcp_bit, hcp_surj⟩ :=
    canonicalParam_of_step4_placesAtInf_le_two_surj_arbDeg hN'_pos hA'_hom hB'_hom hC'_hom hC'_ne
      hA'_H hB'_H hC'_H hon' hcop' hnonconst' hinf'
  refine ⟨N', cp, hN'_pos, hN'_le, hcp_bit, fun x y hns => ?_⟩
  obtain ⟨u, v, _, hC'uv, hA'uv, hB'uv⟩ :=
    birational_basepointFree_surj_on_nonsingular hg hdegX hdegY hN'_pos hA'_hom hB'_hom hC'_hom
      hC'_dehomog hcop' hon_rat' hbirat' hns
  have hdivA' : evalInt C' u v ∣ evalInt A' u v := ⟨x, by linarith⟩
  have hdivB' : evalInt C' u v ∣ evalInt B' u v := ⟨y, by linarith⟩
  obtain ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, hAp, hBp⟩ := hcp_surj u v hC'uv hdivA' hdivB'
  refine ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, ?_, ?_⟩
  · rw [hAp, hA'uv, Int.mul_ediv_cancel _ hC'uv]
  · rw [hBp, hB'uv, Int.mul_ediv_cancel _ hC'uv]

/-- **Adjoint-Conic Pullback → Full-Surjective `CanonicalParam g`**:
Upgrades `canonicalParam_of_adjoint_conic_pullback` (`Smale5.Parametrization.ConicProjectionBirat`) to cover
**every** nonsingular integer zero `(x, y)` of `g` via coprime `(u', v')`, eliminating all
exceptional-point hypotheses (`B_Q(p, q) ≠ 0`, `ψ₂(q) ≠ 0`). -/
theorem canonicalParam_of_adjoint_conic_pullback_full
    {g : IntBivPoly} {d k m H : ℕ}
    {a b c d' e f : ℤ} {p : ℤ × ℤ × ℤ}
    {P₀ P₁ P₂ ψ₀ ψ₁ ψ₂ : IntTernPoly}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree ≤ d)
    (hp_ne : p ≠ (0, 0, 0)) (hns : IsNonsingularConicPoint a b c d' e f p)
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    (hC_dehomog :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ₂ U V W) ≠ 0)
    (hAH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₀ U V W) ≤ H)
    (hBH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₁ U V W) ≤ H)
    (hCH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₂ U V W) ≤ H)
    (hpoly :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 (homogBiv g d) (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0)
    (hcross02 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 P₀ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * W =
      pullback3 P₂ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * U)
    (hcross12 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 P₁ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * W =
      pullback3 P₂ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * V)
    (hcross01 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 P₀ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * V =
      pullback3 P₁ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) * U)
    (hP_ne :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 P₀ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W)) ≠ 0 ∨
      dehomog (pullback3 P₁ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W)) ≠ 0 ∨
      dehomog (pullback3 P₂ (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W)) ≠ 0)
    (hnonconst :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      let A := pullback3 ψ₀ U V W
      let B := pullback3 ψ₁ U V W
      let C := pullback3 ψ₂ U V W
      ∃ u₁ v₁ u₂ v₂ : ℤ,
        evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
        (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
         evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁)) :
    let H' := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H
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
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_dehomog hAH hBH hCH hpoly hcross02 hcross12 hcross01 hP_ne hnonconst
  dsimp only at hC_dehomog hAH hBH hCH hpoly hcross02 hcross12 hcross01 hP_ne hnonconst
  rw [hcp] at hC_dehomog hAH hBH hCH hpoly hcross02 hcross12 hcross01 hP_ne hnonconst
  dsimp only at hC_dehomog hAH hBH hCH hpoly hcross02 hcross12 hcross01 hP_ne hnonconst
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  rcases hUVW with ⟨hU, hV, hW⟩
  have hA_hom : (pullback3 ψ₀ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₀ hU hV hW
  have hB_hom : (pullback3 ψ₁ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₁ hU hV hW
  have hC_hom : (pullback3 ψ₂ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₂ hU hV hW
  have hbirat : IntermediateField.adjoin QbarS
      ({toRatFuncQbar (dehomog (pullback3 ψ₀ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W)),
        toRatFuncQbar (dehomog (pullback3 ψ₁ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W))} :
        Set QbarFunS) = ⊤ :=
    adjoin_eq_top_of_conic_inverse_cross hp_ne hns hC_dehomog hP₀ hP₁ hP₂
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross02)
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross12)
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross01)
      hP_ne
  obtain ⟨N', cp, hN'_pos, hN'_le, hbit, hsurj⟩ :=
    canonicalParam_of_birational_param_full hg hdegX hdegY hnh hd hA_hom hB_hom hC_hom
      hC_dehomog hAH hBH hCH hpoly hbirat hnonconst
  refine ⟨N', cp, hN'_pos, hN'_le, ?_, hsurj⟩
  have hH_eq : (2 * m + 1) ^ 2 * (2 * (2 * m) + 2) ^ (2 * (2 * m)) * H =
      (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H := by
    congr 2; ring
  simpa [hH_eq] using hbit

end Smale5
