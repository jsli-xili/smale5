/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.NonhyperbolicArbDeg
import Smale5.Geometry.SingularChartHeight

/-! # Birationality of projection from a conic

The inverse identities show that projection from the chosen point gives a birational
parametrization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial

private abbrev QbarC := AlgebraicNumbers
private abbrev QbarFunC := RatFunc AlgebraicNumbers

/-! ### 1. Nonsingular Conic Point and Polar Nonvanishing -/

/-- A point `p = (x₀, y₀, z₀) : ℤ × ℤ × ℤ` is a nonsingular zero of the ternary quadratic form
`Q(X, Y, Z) = a X² + b X Y + c Y² + d X Z + e Y Z + f Z²` if `Q(p) = 0` and its gradient
`∇Q(p) = (2 a x₀ + b y₀ + d z₀, b x₀ + 2 c y₀ + e z₀, d x₀ + e y₀ + 2 f z₀)` is nonzero. -/
def IsNonsingularConicPoint (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ) : Prop :=
  ternaryQuad a b c d e f p = 0 ∧
  (2 * a * p.1 + b * p.2.1 + d * p.2.2 ≠ 0 ∨
   b * p.1 + 2 * c * p.2.1 + e * p.2.2 ≠ 0 ∨
   d * p.1 + e * p.2.1 + 2 * f * p.2.2 ≠ 0)

/-- If `p ≠ (0, 0, 0)` is a nonsingular point on `Q = 0`, then at least one of the two
complementary basis vectors `(w₁, w₂) = conicDirectionBasis p` has nonzero polar pairing
`ternaryQuadPolar a b c d e f p wᵢ ≠ 0`. -/
theorem conicPolar_ne_zero_of_nonsingular (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ)
    (hp_ne : p ≠ (0, 0, 0)) (hns : IsNonsingularConicPoint a b c d e f p) :
    let (w₁, w₂) := conicDirectionBasis p
    ternaryQuadPolar a b c d e f p w₁ ≠ 0 ∨ ternaryQuadPolar a b c d e f p w₂ ≠ 0 := by
  rcases p with ⟨x₀, y₀, z₀⟩
  rcases hns with ⟨hp0, hgrad⟩
  unfold conicDirectionBasis
  by_cases hx : x₀ ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    simp only [ternaryQuadPolar, ternaryQuad] at h1 h2 hp0
    have hg1 : b * x₀ + 2 * c * y₀ + e * z₀ = 0 := by linarith
    have hg2 : d * x₀ + e * y₀ + 2 * f * z₀ = 0 := by linarith
    have hg0 : x₀ * (2 * a * x₀ + b * y₀ + d * z₀) = 0 := by
      linear_combination 2 * hp0 - y₀ * hg1 - z₀ * hg2
    have hg0' : 2 * a * x₀ + b * y₀ + d * z₀ = 0 := (mul_eq_zero.mp hg0).resolve_left hx
    rcases hgrad with h | h | h
    · exact h hg0'
    · exact h hg1
    · exact h hg2
  · push Not at hx
    subst hx
    by_cases hy : y₀ ≠ 0
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true]
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      simp only [ternaryQuadPolar, ternaryQuad] at h1 h2 hp0
      have hg0 : 2 * a * 0 + b * y₀ + d * z₀ = 0 := by linarith
      have hg2 : d * 0 + e * y₀ + 2 * f * z₀ = 0 := by linarith
      have hg1 : y₀ * (b * 0 + 2 * c * y₀ + e * z₀) = 0 := by
        linear_combination 2 * hp0 - z₀ * hg2
      have hg1' : b * 0 + 2 * c * y₀ + e * z₀ = 0 := (mul_eq_zero.mp hg1).resolve_left hy
      rcases hgrad with h | h | h
      · exact h hg0
      · exact h hg1'
      · exact h hg2
    · push Not at hy
      subst hy
      have hz : z₀ ≠ 0 := fun h0 => hp_ne (by simp [h0])
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1, h2⟩
      simp only [ternaryQuadPolar, ternaryQuad] at h1 h2 hp0
      have hg0 : 2 * a * 0 + b * 0 + d * z₀ = 0 := by linarith
      have hg1 : b * 0 + 2 * c * 0 + e * z₀ = 0 := by linarith
      have hg2 : z₀ * (d * 0 + e * 0 + 2 * f * z₀) = 0 := by
        linear_combination 2 * hp0
      have hg2' : d * 0 + e * 0 + 2 * f * z₀ = 0 := (mul_eq_zero.mp hg2).resolve_left hz
      rcases hgrad with h | h | h
      · exact h hg0
      · exact h hg1
      · exact h hg2'

/-! ### 2. Exact Linear Fractional Recovery of `t = X ∈ RatFunc ℚ̄` from `conicProjectPoly` -/

private lemma dehomog_eq_of_evalInt_biv {P : IntBivPoly} {N : ℕ} {q : ℤ[X]}
    (hP : P.IsHomogeneous N) (hq : ∀ u : ℤ, evalInt P u 1 = q.eval u) :
    dehomog P = q := by
  by_contra hne
  have hsub : dehomog P - q ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ u : ℤ, (dehomog P - q).eval u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : Set.Infinite {u : ℤ | (dehomog P - q).eval u = 0} :=
      Set.infinite_univ.mono (fun u _ => hall u)
    have hfin : ({u : ℤ | (dehomog P - q).eval u = 0} : Set ℤ).Finite := by
      have hsub' : {u : ℤ | (dehomog P - q).eval u = 0} ⊆
          ((dehomog P - q).roots.toFinset : Set ℤ) := by
        intro u _
        simp [Polynomial.mem_roots hsub, Polynomial.IsRoot, hall u]
      exact ((dehomog P - q).roots.toFinset.finite_toSet).subset hsub'
    exact hinf hfin
  rcases hex with ⟨u, hu⟩
  apply hu
  rw [Polynomial.eval_sub, ← hq u, evalInt_eq_sum_dehomog hP u 1,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dehomog_natDegree_le hP))]
  have hsum : ∑ i ∈ Finset.range (N + 1), (dehomog P).coeff i * u ^ i * 1 ^ (N - i) =
      ∑ i ∈ Finset.range (N + 1), (dehomog P).coeff i * u ^ i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hsum, sub_self]

private lemma toRatFuncQbar_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    toRatFuncQbar p ≠ 0 := by
  unfold toRatFuncQbar
  have hmap : p.map (Int.castRingHom QbarC) ≠ 0 := by
    intro h0
    apply hp
    ext i
    have h := congrArg (fun f => f.coeff i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h
    exact Int.cast_injective (α := QbarC) (by simpa using h)
  exact (map_ne_zero_iff (algebraMap (Polynomial QbarC) QbarFunC)
    (IsFractionRing.injective (Polynomial QbarC) QbarFunC)).mpr hmap

private lemma toRatFuncQbar_linear_ne_zero {c₁ c₂ : ℤ} (h : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    toRatFuncQbar (Polynomial.C c₁ * X + Polynomial.C c₂) ≠ 0 := by
  apply toRatFuncQbar_ne_zero
  intro h0
  rcases h with h1 | h2
  · have hc := congrArg (fun f => f.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, ↓reduceIte,
      mul_one, Polynomial.coeff_C, (by decide : (1 : ℕ) ≠ 0), ↓reduceIte, add_zero, Polynomial.coeff_zero] at hc
    exact h1 hc
  · have hc := congrArg (fun f => f.coeff 0) h0
    simp at hc
    exact h2 hc

private lemma toRatFuncQbar_add (p q : ℤ[X]) :
    toRatFuncQbar (p + q) = toRatFuncQbar p + toRatFuncQbar q := by
  unfold toRatFuncQbar
  rw [Polynomial.map_add, map_add]

private lemma toRatFuncQbar_sub (p q : ℤ[X]) :
    toRatFuncQbar (p - q) = toRatFuncQbar p - toRatFuncQbar q := by
  unfold toRatFuncQbar
  rw [Polynomial.map_sub, map_sub]

private lemma toRatFuncQbar_mul (p q : ℤ[X]) :
    toRatFuncQbar (p * q) = toRatFuncQbar p * toRatFuncQbar q := by
  unfold toRatFuncQbar
  rw [Polynomial.map_mul, map_mul]

private lemma toRatFuncQbar_C (c : ℤ) :
    toRatFuncQbar (Polynomial.C c) = (c : QbarFunC) := by
  unfold toRatFuncQbar
  rw [Polynomial.map_C]
  simp

private lemma toRatFuncQbar_X :
    toRatFuncQbar X = algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
  unfold toRatFuncQbar
  rw [Polynomial.map_X]

private lemma dehomog_C_mul (c : ℤ) (P : IntBivPoly) :
    dehomog (MvPolynomial.C c * P) = Polynomial.C c * dehomog P := by
  unfold dehomog
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]

private lemma dehomog_sub (P Q : IntBivPoly) :
    dehomog (P - Q) = dehomog P - dehomog Q := by
  unfold dehomog
  exact map_sub (MvPolynomial.eval₂Hom Polynomial.C ![X, 1]) P Q

/-- **Exact Linear Fractional Parameter Recovery for `conicProjectPoly`**:
For any nonsingular point `p = (x₀, y₀, z₀) ≠ (0, 0, 0)` on `Q = 0`, using
`(w₁, w₂) = conicDirectionBasis p` and `(U, V, W) = conicProjectPoly a b c d e f p w₁ w₂`,
there exist integers `α₀ α₁ α₂ β₀ β₁ β₂` such that, letting
`u₀ = toRatFuncQbar (dehomog U)`, `v₀ = toRatFuncQbar (dehomog V)`, `w₀ = toRatFuncQbar (dehomog W)`:
1. `(β₀ : QbarFunC) * u₀ + (β₁ : QbarFunC) * v₀ + (β₂ : QbarFunC) * w₀ ≠ 0`, and
2. `((α₀ : QbarFunC) * u₀ + (α₁ : QbarFunC) * v₀ + (α₂ : QbarFunC) * w₀) /
    ((β₀ : QbarFunC) * u₀ + (β₁ : QbarFunC) * v₀ + (β₂ : QbarFunC) * w₀) =
    algebraMap (Polynomial QbarC) QbarFunC Polynomial.X`. -/
theorem ratFunc_X_eq_of_conicProjectPoly (a b c d e f : ℤ)
    (p : ℤ × ℤ × ℤ) (hp_ne : p ≠ (0, 0, 0)) (hns : IsNonsingularConicPoint a b c d e f p) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    let u₀ : QbarFunC := toRatFuncQbar (dehomog U)
    let v₀ : QbarFunC := toRatFuncQbar (dehomog V)
    let w₀ : QbarFunC := toRatFuncQbar (dehomog W)
    ∃ (α₀ α₁ α₂ β₀ β₁ β₂ : ℤ),
      (β₀ : QbarFunC) * u₀ + (β₁ : QbarFunC) * v₀ + (β₂ : QbarFunC) * w₀ ≠ 0 ∧
      ((α₀ : QbarFunC) * u₀ + (α₁ : QbarFunC) * v₀ + (α₂ : QbarFunC) * w₀) /
        ((β₀ : QbarFunC) * u₀ + (β₁ : QbarFunC) * v₀ + (β₂ : QbarFunC) * w₀) =
        algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
  have hpol := conicPolar_ne_zero_of_nonsingular a b c d e f p hp_ne hns
  rcases p with ⟨x₀, y₀, z₀⟩
  unfold conicDirectionBasis at hpol ⊢
  by_cases hx : x₀ ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hpol ⊢
    rcases hcp : conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1) with ⟨U, V, W⟩
    dsimp only
    have hhom := isHomogeneous_conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1)
    rw [hcp] at hhom
    rcases hhom with ⟨hU, hV, hW⟩
    let L₁ : ℤ := ternaryQuadPolar a b c d e f (x₀, y₀, z₀) (0, 1, 0)
    let L₂ : ℤ := ternaryQuadPolar a b c d e f (x₀, y₀, z₀) (0, 0, 1)
    let Lpoly : ℤ[X] := Polynomial.C L₁ * X + Polynomial.C L₂
    have hL_ne : toRatFuncQbar Lpoly ≠ 0 := toRatFuncQbar_linear_ne_zero hpol
    have hnum_hom : (MvPolynomial.C x₀ * V - MvPolynomial.C y₀ * U).IsHomogeneous 2 := by
      have h1 : (MvPolynomial.C x₀ * V).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) x₀).mul hV
      have h2 : (MvPolynomial.C y₀ * U).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) y₀).mul hU
      exact h1.sub h2
    have hden_hom : (MvPolynomial.C x₀ * W - MvPolynomial.C z₀ * U).IsHomogeneous 2 := by
      have h1 : (MvPolynomial.C x₀ * W).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) x₀).mul hW
      have h2 : (MvPolynomial.C z₀ * U).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) z₀).mul hU
      exact h1.sub h2
    have hnum_dehom : dehomog (MvPolynomial.C x₀ * V - MvPolynomial.C y₀ * U) =
        Polynomial.C (-x₀) * Lpoly * X := by
      apply dehomog_eq_of_evalInt_biv hnum_hom
      intro u
      have hev := evalInt_conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1) u 1
      rw [hcp] at hev; dsimp only at hev
      have hU' := congrArg Prod.fst hev
      have hV' := congrArg (fun t => t.2.1) hev
      simp only [Lpoly, evalInt, map_sub, map_mul, MvPolynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only at hU' hV'; unfold evalInt at hU' hV'
      rw [hU', hV']
      simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
      ring
    have hden_dehom : dehomog (MvPolynomial.C x₀ * W - MvPolynomial.C z₀ * U) =
        Polynomial.C (-x₀) * Lpoly := by
      apply dehomog_eq_of_evalInt_biv hden_hom
      intro u
      have hev := evalInt_conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1) u 1
      rw [hcp] at hev; dsimp only at hev
      have hU' := congrArg Prod.fst hev
      have hW' := congrArg (fun t => t.2.2) hev
      simp only [Lpoly, evalInt, map_sub, map_mul, MvPolynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only at hU' hW'; unfold evalInt at hU' hW'
      rw [hU', hW']
      simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
      ring
    refine ⟨-y₀, x₀, 0, -z₀, 0, x₀, ?_, ?_⟩
    · have hden_eq : ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
          ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
          ((x₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
          ((-x₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
        have h := congrArg toRatFuncQbar hden_dehom
        rw [dehomog_sub, dehomog_C_mul, dehomog_C_mul, toRatFuncQbar_sub,
          toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
          toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_C] at h
        push_cast at h ⊢
        linear_combination h
      rw [hden_eq]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hx)) hL_ne
    · have hnum_eq : ((-y₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
          ((x₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
          ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
          ((-x₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly *
            algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
        have h := congrArg toRatFuncQbar hnum_dehom
        rw [dehomog_sub, dehomog_C_mul, dehomog_C_mul, toRatFuncQbar_sub,
          toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
          toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_X] at h
        push_cast at h ⊢
        linear_combination h
      have hden_eq : ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
          ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
          ((x₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
          ((-x₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
        have h := congrArg toRatFuncQbar hden_dehom
        rw [dehomog_sub, dehomog_C_mul, dehomog_C_mul, toRatFuncQbar_sub,
          toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
          toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_C] at h
        push_cast at h ⊢
        linear_combination h
      rw [hnum_eq, hden_eq]
      exact mul_div_cancel_left₀ _ (mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hx)) hL_ne)
  · push Not at hx
    subst hx
    by_cases hy : y₀ ≠ 0
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true] at hpol ⊢
      rcases hcp : conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1) with ⟨U, V, W⟩
      dsimp only
      have hhom := isHomogeneous_conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1)
      rw [hcp] at hhom
      rcases hhom with ⟨hU, hV, hW⟩
      let L₁ : ℤ := ternaryQuadPolar a b c d e f (0, y₀, z₀) (1, 0, 0)
      let L₂ : ℤ := ternaryQuadPolar a b c d e f (0, y₀, z₀) (0, 0, 1)
      let Lpoly : ℤ[X] := Polynomial.C L₁ * X + Polynomial.C L₂
      have hL_ne : toRatFuncQbar Lpoly ≠ 0 := toRatFuncQbar_linear_ne_zero hpol
      have hnum_hom : (MvPolynomial.C y₀ * U).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) y₀).mul hU
      have hden_hom : (MvPolynomial.C y₀ * W - MvPolynomial.C z₀ * V).IsHomogeneous 2 := by
        have h1 : (MvPolynomial.C y₀ * W).IsHomogeneous 2 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 2) y₀).mul hW
        have h2 : (MvPolynomial.C z₀ * V).IsHomogeneous 2 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 2) z₀).mul hV
        exact h1.sub h2
      have hnum_dehom : dehomog (MvPolynomial.C y₀ * U) =
          Polynomial.C (-y₀) * Lpoly * X := by
        apply dehomog_eq_of_evalInt_biv hnum_hom
        intro u
        have hev := evalInt_conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1) u 1
        rw [hcp] at hev; dsimp only at hev
        have hU' := congrArg Prod.fst hev
        simp only [Lpoly, evalInt, map_mul, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only at hU'; unfold evalInt at hU'
        rw [hU']
        simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
        ring
      have hden_dehom : dehomog (MvPolynomial.C y₀ * W - MvPolynomial.C z₀ * V) =
          Polynomial.C (-y₀) * Lpoly := by
        apply dehomog_eq_of_evalInt_biv hden_hom
        intro u
        have hev := evalInt_conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1) u 1
        rw [hcp] at hev; dsimp only at hev
        have hV' := congrArg (fun t => t.2.1) hev
        have hW' := congrArg (fun t => t.2.2) hev
        simp only [Lpoly, evalInt, map_sub, map_mul, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only at hV' hW'; unfold evalInt at hV' hW'
        rw [hV', hW']
        simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
        ring
      refine ⟨y₀, 0, 0, 0, -z₀, y₀, ?_, ?_⟩
      · have hden_eq : ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((y₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-y₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
          have h := congrArg toRatFuncQbar hden_dehom
          rw [dehomog_sub, dehomog_C_mul, dehomog_C_mul, toRatFuncQbar_sub,
            toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_C] at h
          push_cast at h ⊢
          linear_combination h
        rw [hden_eq]
        exact mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hy)) hL_ne
      · have hnum_eq : ((y₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-y₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly *
              algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
          have h := congrArg toRatFuncQbar hnum_dehom
          rw [dehomog_C_mul, toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_X] at h
          push_cast at h ⊢
          linear_combination h
        have hden_eq : ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((y₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-y₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
          have h := congrArg toRatFuncQbar hden_dehom
          rw [dehomog_sub, dehomog_C_mul, dehomog_C_mul, toRatFuncQbar_sub,
            toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_C] at h
          push_cast at h ⊢
          linear_combination h
        rw [hnum_eq, hden_eq]
        exact mul_div_cancel_left₀ _ (mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hy)) hL_ne)
    · push Not at hy
      subst hy
      have hz : z₀ ≠ 0 := fun h0 => hp_ne (by simp [h0])
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hpol ⊢
      rcases hcp : conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0) with ⟨U, V, W⟩
      dsimp only
      have hhom := isHomogeneous_conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0)
      rw [hcp] at hhom
      rcases hhom with ⟨hU, hV, _⟩
      let L₁ : ℤ := ternaryQuadPolar a b c d e f (0, 0, z₀) (1, 0, 0)
      let L₂ : ℤ := ternaryQuadPolar a b c d e f (0, 0, z₀) (0, 1, 0)
      let Lpoly : ℤ[X] := Polynomial.C L₁ * X + Polynomial.C L₂
      have hL_ne : toRatFuncQbar Lpoly ≠ 0 := toRatFuncQbar_linear_ne_zero hpol
      have hnum_hom : (MvPolynomial.C z₀ * U).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) z₀).mul hU
      have hden_hom : (MvPolynomial.C z₀ * V).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) z₀).mul hV
      have hnum_dehom : dehomog (MvPolynomial.C z₀ * U) =
          Polynomial.C (-z₀) * Lpoly * X := by
        apply dehomog_eq_of_evalInt_biv hnum_hom
        intro u
        have hev := evalInt_conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0) u 1
        rw [hcp] at hev; dsimp only at hev
        have hU' := congrArg Prod.fst hev
        simp only [Lpoly, evalInt, map_mul, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only at hU'; unfold evalInt at hU'
        rw [hU']
        simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
        ring
      have hden_dehom : dehomog (MvPolynomial.C z₀ * V) =
          Polynomial.C (-z₀) * Lpoly := by
        apply dehomog_eq_of_evalInt_biv hden_hom
        intro u
        have hev := evalInt_conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0) u 1
        rw [hcp] at hev; dsimp only at hev
        have hV' := congrArg (fun t => t.2.1) hev
        simp only [Lpoly, evalInt, map_mul, MvPolynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only at hV'; unfold evalInt at hV'
        rw [hV']
        simp only [conicProject, ternaryQuadPolar, ternaryQuad, L₁, L₂]
        ring
      refine ⟨z₀, 0, 0, 0, z₀, 0, ?_, ?_⟩
      · have hden_eq : ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
          have h := congrArg toRatFuncQbar hden_dehom
          rw [dehomog_C_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C] at h
          push_cast at h ⊢
          linear_combination h
        rw [hden_eq]
        exact mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hz)) hL_ne
      · have hnum_eq : ((z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly *
              algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
          have h := congrArg toRatFuncQbar hnum_dehom
          rw [dehomog_C_mul, toRatFuncQbar_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C, toRatFuncQbar_X] at h
          push_cast at h ⊢
          linear_combination h
        have hden_eq : ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog U) +
            ((z₀ : ℤ) : QbarFunC) * toRatFuncQbar (dehomog V) +
            ((0 : ℤ) : QbarFunC) * toRatFuncQbar (dehomog W) =
            ((-z₀ : ℤ) : QbarFunC) * toRatFuncQbar Lpoly := by
          have h := congrArg toRatFuncQbar hden_dehom
          rw [dehomog_C_mul, toRatFuncQbar_mul, toRatFuncQbar_mul,
            toRatFuncQbar_C, toRatFuncQbar_C] at h
          push_cast at h ⊢
          linear_combination h
        rw [hnum_eq, hden_eq]
        exact mul_div_cancel_left₀ _ (mul_ne_zero (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hz)) hL_ne)

/-! ### 3. Pullback Birationality via Adjoint Inverse Cross-Identities -/

private lemma aeval_pullback3_ratFunc {P : IntTernPoly} {A B C : IntBivPoly} {k : ℕ}
    (hP : P.IsHomogeneous k) (hC_dehomog : dehomog C ≠ 0) :
    let a : QbarFunC := toRatFuncQbar (dehomog A)
    let b : QbarFunC := toRatFuncQbar (dehomog B)
    let c : QbarFunC := toRatFuncQbar (dehomog C)
    MvPolynomial.aeval ![a / c, b / c, 1] (P.map (Int.castRingHom QbarC)) =
      toRatFuncQbar (dehomog (pullback3 P A B C)) / c ^ k := by
  intro a b c
  have hc_ne : c ≠ 0 := toRatFuncQbar_ne_zero hC_dehomog
  have hck_ne : c ^ k ≠ 0 := pow_ne_zero k hc_ne
  rw [eq_div_iff hck_ne]
  have hpull : toRatFuncQbar (dehomog (pullback3 P A B C)) =
      MvPolynomial.aeval ![a, b, c] (P.map (Int.castRingHom QbarC)) := by
    unfold toRatFuncQbar dehomog pullback3
    have hcomp :
        (((algebraMap (Polynomial QbarC) QbarFunC).comp
          (Polynomial.mapRingHom (Int.castRingHom QbarC))).comp
          (MvPolynomial.eval₂Hom Polynomial.C ![X, 1])).comp
          (MvPolynomial.aeval ![A, B, C]).toRingHom =
        (MvPolynomial.aeval ![a, b, c]).toRingHom.comp (MvPolynomial.map (Int.castRingHom QbarC)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.map_X, Polynomial.coe_mapRingHom] <;> rfl
    exact RingHom.congr_fun hcomp P
  rw [hpull]
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_map, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 = k := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    simpa [add_assoc] using h1
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
    div_pow]
  have hck : c ^ k = c ^ (e 0) * c ^ (e 1) * c ^ (e 2) := by
    rw [← pow_add, ← pow_add, hdeg]
  have hc0 : c ^ (e 0) ≠ 0 := pow_ne_zero _ hc_ne
  have hc1 : c ^ (e 1) ≠ 0 := pow_ne_zero _ hc_ne
  rw [hck]
  calc ((algebraMap QbarC QbarFunC).comp (Int.castRingHom QbarC)) (P.coeff e) *
        (a ^ (e 0) / c ^ (e 0) * (b ^ (e 1) / c ^ (e 1))) * (c ^ (e 0) * c ^ (e 1) * c ^ (e 2))
      = ((algebraMap QbarC QbarFunC).comp (Int.castRingHom QbarC)) (P.coeff e) *
        (c ^ (e 0) * (a ^ (e 0) / c ^ (e 0))) * (c ^ (e 1) * (b ^ (e 1) / c ^ (e 1))) * c ^ (e 2) := by ring
    _ = ((algebraMap QbarC QbarFunC).comp (Int.castRingHom QbarC)) (P.coeff e) *
        (a ^ (e 0) * b ^ (e 1) * c ^ (e 2)) := by
        rw [mul_div_cancel₀ _ hc0, mul_div_cancel₀ _ hc1]; ring

private lemma aeval_mem_adjoin {x y : QbarFunC} (P : IntTernPoly) :
    MvPolynomial.aeval ![x, y, 1] (P.map (Int.castRingHom QbarC)) ∈
      IntermediateField.adjoin QbarC ({x, y} : Set QbarFunC) := by
  let K := IntermediateField.adjoin QbarC ({x, y} : Set QbarFunC)
  have hx : x ∈ K := IntermediateField.subset_adjoin QbarC _ (by simp)
  have hy : y ∈ K := IntermediateField.subset_adjoin QbarC _ (by simp)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq']
  refine K.sum_mem fun e _ => K.mul_mem ?_ ?_
  · exact K.algebraMap_mem _
  · rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one]
    exact K.mul_mem (pow_mem hx (e 0)) (pow_mem hy (e 1))

/-- **Birationality of Adjoint-Conic Pullback Parametrization**:
If `(U, V, W) = conicProjectPoly a b c d e f p w₁ w₂` from a nonsingular point `p ≠ (0, 0, 0)`
on `Q = 0`, `(A, B, C)` has `dehomog C ≠ 0`, and homogeneous degree-`k` ternary polynomials
`P₀, P₁, P₂` satisfy the projective inverse cross-identities on `(U, V, W)` with at least one
`dehomog (pullback3 Pᵢ A B C) ≠ 0`, then
`IntermediateField.adjoin ℚ̄ {A/C, B/C} = ⊤`. -/
theorem adjoin_eq_top_of_conic_inverse_cross
    {a b c d e f : ℤ} {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0))
    (hns : IsNonsingularConicPoint a b c d e f p)
    {A B C : IntBivPoly} (hC_dehomog : dehomog C ≠ 0)
    {P₀ P₁ P₂ : IntTernPoly} {k : ℕ}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    (hcross02 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, _, W) := conicProjectPoly a b c d e f p w₁ w₂
      pullback3 P₀ A B C * W = pullback3 P₂ A B C * U)
    (hcross12 :
      let (w₁, w₂) := conicDirectionBasis p
      let (_, V, W) := conicProjectPoly a b c d e f p w₁ w₂
      pullback3 P₁ A B C * W = pullback3 P₂ A B C * V)
    (hcross01 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, _) := conicProjectPoly a b c d e f p w₁ w₂
      pullback3 P₀ A B C * V = pullback3 P₁ A B C * U)
    (hP_ne : dehomog (pullback3 P₀ A B C) ≠ 0 ∨
      dehomog (pullback3 P₁ A B C) ≠ 0 ∨
      dehomog (pullback3 P₂ A B C) ≠ 0) :
    IntermediateField.adjoin QbarC
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunC) = ⊤ := by
  apply adjoin_eq_top_of_ratFunc_X_mem
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hcross02 hcross12 hcross01
  dsimp only at hcross02 hcross12 hcross01
  rw [hcp] at hcross02 hcross12 hcross01
  dsimp only at hcross02 hcross12 hcross01
  have hrec := ratFunc_X_eq_of_conicProjectPoly a b c d e f p hp_ne hns
  rw [hdir] at hrec; dsimp only at hrec; rw [hcp] at hrec
  dsimp only at hrec
  rcases hrec with ⟨α₀, α₁, α₂, β₀, β₁, β₂, hden_ne, hX_eq⟩
  set x : QbarFunC := toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)
  set y : QbarFunC := toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)
  set u₀ : QbarFunC := toRatFuncQbar (dehomog U)
  set v₀ : QbarFunC := toRatFuncQbar (dehomog V)
  set w₀ : QbarFunC := toRatFuncQbar (dehomog W)
  set r₀ : QbarFunC := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarC))
  set r₁ : QbarFunC := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarC))
  set r₂ : QbarFunC := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarC))
  have hr₀_eq : r₀ = toRatFuncQbar (dehomog (pullback3 P₀ A B C)) / (toRatFuncQbar (dehomog C)) ^ k :=
    aeval_pullback3_ratFunc hP₀ hC_dehomog
  have hr₁_eq : r₁ = toRatFuncQbar (dehomog (pullback3 P₁ A B C)) / (toRatFuncQbar (dehomog C)) ^ k :=
    aeval_pullback3_ratFunc hP₁ hC_dehomog
  have hr₂_eq : r₂ = toRatFuncQbar (dehomog (pullback3 P₂ A B C)) / (toRatFuncQbar (dehomog C)) ^ k :=
    aeval_pullback3_ratFunc hP₂ hC_dehomog
  have hck_ne : (toRatFuncQbar (dehomog C)) ^ k ≠ 0 :=
    pow_ne_zero k (toRatFuncQbar_ne_zero hC_dehomog)
  have hr_ne : r₀ ≠ 0 ∨ r₁ ≠ 0 ∨ r₂ ≠ 0 := by
    rcases hP_ne with h0 | h1 | h2
    · left; rw [hr₀_eq]; exact div_ne_zero (toRatFuncQbar_ne_zero h0) hck_ne
    · right; left; rw [hr₁_eq]; exact div_ne_zero (toRatFuncQbar_ne_zero h1) hck_ne
    · right; right; rw [hr₂_eq]; exact div_ne_zero (toRatFuncQbar_ne_zero h2) hck_ne
  have hdehom_mul : ∀ X₁ X₂ : IntBivPoly, dehomog (X₁ * X₂) = dehomog X₁ * dehomog X₂ := fun _ _ =>
    MvPolynomial.eval₂_mul _ _
  have hc02 : r₀ * w₀ = r₂ * u₀ := by
    rw [hr₀_eq, hr₂_eq, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    rw [← toRatFuncQbar_mul, ← toRatFuncQbar_mul, ← hdehom_mul, ← hdehom_mul, hcross02]
  have hc12 : r₁ * w₀ = r₂ * v₀ := by
    rw [hr₁_eq, hr₂_eq, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    rw [← toRatFuncQbar_mul, ← toRatFuncQbar_mul, ← hdehom_mul, ← hdehom_mul, hcross12]
  have hc01 : r₀ * v₀ = r₁ * u₀ := by
    rw [hr₀_eq, hr₁_eq, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    rw [← toRatFuncQbar_mul, ← toRatFuncQbar_mul, ← hdehom_mul, ← hdehom_mul, hcross01]
  have huvw_ne : u₀ ≠ 0 ∨ v₀ ≠ 0 ∨ w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hu0, hv0, hw0⟩
    apply hden_ne
    rw [hu0, hv0, hw0]; ring
  have hscale : ∃ lam : QbarFunC, lam ≠ 0 ∧ r₀ = lam * u₀ ∧ r₁ = lam * v₀ ∧ r₂ = lam * w₀ := by
    rcases huvw_ne with hu | hv | hw
    · refine ⟨r₀ / u₀, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hr0 : r₀ = 0 := (div_eq_zero_iff.mp h0).resolve_right hu
        have hr1 : r₁ = 0 := by
          have : r₁ * u₀ = 0 := by rw [← hc01, hr0, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hu
        have hr2 : r₂ = 0 := by
          have : r₂ * u₀ = 0 := by rw [← hc02, hr0, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hu
        rcases hr_ne with h | h | h <;> exact h (by assumption)
      · exact (div_mul_cancel₀ r₀ hu).symm
      · rw [div_mul_eq_mul_div, hc01, mul_div_cancel_right₀ r₁ hu]
      · rw [div_mul_eq_mul_div, hc02, mul_div_cancel_right₀ r₂ hu]
    · refine ⟨r₁ / v₀, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hr1 : r₁ = 0 := (div_eq_zero_iff.mp h0).resolve_right hv
        have hr0 : r₀ = 0 := by
          have : r₀ * v₀ = 0 := by rw [hc01, hr1, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hv
        have hr2 : r₂ = 0 := by
          have : r₂ * v₀ = 0 := by rw [← hc12, hr1, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hv
        rcases hr_ne with h | h | h <;> exact h (by assumption)
      · rw [div_mul_eq_mul_div, ← hc01, mul_div_cancel_right₀ r₀ hv]
      · exact (div_mul_cancel₀ r₁ hv).symm
      · rw [div_mul_eq_mul_div, hc12, mul_div_cancel_right₀ r₂ hv]
    · refine ⟨r₂ / w₀, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hr2 : r₂ = 0 := (div_eq_zero_iff.mp h0).resolve_right hw
        have hr0 : r₀ = 0 := by
          have : r₀ * w₀ = 0 := by rw [hc02, hr2, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hw
        have hr1 : r₁ = 0 := by
          have : r₁ * w₀ = 0 := by rw [hc12, hr2, zero_mul]
          exact (mul_eq_zero.mp this).resolve_right hw
        rcases hr_ne with h | h | h <;> exact h (by assumption)
      · rw [div_mul_eq_mul_div, ← hc02, mul_div_cancel_right₀ r₀ hw]
      · rw [div_mul_eq_mul_div, ← hc12, mul_div_cancel_right₀ r₁ hw]
      · exact (div_mul_cancel₀ r₂ hw).symm
  rcases hscale with ⟨lam, hlam_ne, h0, h1, h2⟩
  have hX_r :
      ((α₀ : QbarFunC) * r₀ + (α₁ : QbarFunC) * r₁ + (α₂ : QbarFunC) * r₂) /
        ((β₀ : QbarFunC) * r₀ + (β₁ : QbarFunC) * r₁ + (β₂ : QbarFunC) * r₂) =
      algebraMap (Polynomial QbarC) QbarFunC Polynomial.X := by
    rw [h0, h1, h2]
    have hnum_fac : (α₀ : QbarFunC) * (lam * u₀) + (α₁ : QbarFunC) * (lam * v₀) +
        (α₂ : QbarFunC) * (lam * w₀) =
        lam * ((α₀ : QbarFunC) * u₀ + (α₁ : QbarFunC) * v₀ + (α₂ : QbarFunC) * w₀) := by ring
    have hden_fac : (β₀ : QbarFunC) * (lam * u₀) + (β₁ : QbarFunC) * (lam * v₀) +
        (β₂ : QbarFunC) * (lam * w₀) =
        lam * ((β₀ : QbarFunC) * u₀ + (β₁ : QbarFunC) * v₀ + (β₂ : QbarFunC) * w₀) := by ring
    rw [hnum_fac, hden_fac, mul_div_mul_left _ _ hlam_ne, hX_eq]
  change algebraMap (Polynomial QbarC) QbarFunC Polynomial.X ∈ IntermediateField.adjoin QbarC ({x, y} : Set QbarFunC)
  rw [← hX_r]
  let K := IntermediateField.adjoin QbarC ({x, y} : Set QbarFunC)
  have hr₀_mem : r₀ ∈ K := aeval_mem_adjoin P₀
  have hr₁_mem : r₁ ∈ K := aeval_mem_adjoin P₁
  have hr₂_mem : r₂ ∈ K := aeval_mem_adjoin P₂
  have hcast_mem : ∀ z : ℤ, (z : QbarFunC) ∈ K := fun z => by
    have : (z : QbarFunC) = algebraMap QbarC QbarFunC (z : QbarC) := by simp
    rw [this]; exact K.algebraMap_mem _
  refine K.div_mem ?_ ?_
  · exact K.add_mem (K.add_mem (K.mul_mem (hcast_mem α₀) hr₀_mem)
      (K.mul_mem (hcast_mem α₁) hr₁_mem)) (K.mul_mem (hcast_mem α₂) hr₂_mem)
  · exact K.add_mem (K.add_mem (K.mul_mem (hcast_mem β₀) hr₀_mem)
      (K.mul_mem (hcast_mem β₁) hr₁_mem)) (K.mul_mem (hcast_mem β₂) hr₂_mem)

/-! ### 4. Pointwise Surjectivity on Integer Points of `g = 0` -/

/-- **Pointwise Surjectivity of Adjoint-Conic Pullback**:
If `p ≠ (0, 0, 0)` lies on `Q = 0`, `(U, V, W) = conicProjectPoly a b c d e f p (conicDirectionBasis p)`,
`(A, B, C) = (pullback3 ψ₀ U V W, pullback3 ψ₁ U V W, pullback3 ψ₂ U V W)` with `ψ₀, ψ₁, ψ₂`
homogeneous of degree `m`, and `q = (q₀, q₁, q₂)` is an integer point on `Q = 0` with
`ternaryQuadPolar a b c d e f p q ≠ 0`, `evalInt3 ψ₂ q₀ q₁ q₂ ≠ 0`, and
`(evalInt3 ψ₀ q₀ q₁ q₂, evalInt3 ψ₁ q₀ q₁ q₂) = (evalInt3 ψ₂ q₀ q₁ q₂ * x, evalInt3 ψ₂ q₀ q₁ q₂ * y)`,
then there exist integers `(u, v)` such that `evalInt C u v ≠ 0`, `evalInt C u v ∣ evalInt A u v`,
`evalInt C u v ∣ evalInt B u v`, and `(evalInt A u v / evalInt C u v, evalInt B u v / evalInt C u v) = (x, y)`. -/
theorem attained_of_adjoint_conic_pullback
    {a b c d e f : ℤ} {p q : ℤ × ℤ × ℤ} {x y : ℤ}
    (hp_ne : p ≠ (0, 0, 0)) (hp : ternaryQuad a b c d e f p = 0)
    (hq : ternaryQuad a b c d e f q = 0)
    (hpol_ne : ternaryQuadPolar a b c d e f p q ≠ 0)
    {ψ₀ ψ₁ ψ₂ : IntTernPoly} {m : ℕ}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    (hψ₂_ne : evalInt3 ψ₂ q.1 q.2.1 q.2.2 ≠ 0)
    (hψ₀_eq : evalInt3 ψ₀ q.1 q.2.1 q.2.2 = evalInt3 ψ₂ q.1 q.2.1 q.2.2 * x)
    (hψ₁_eq : evalInt3 ψ₁ q.1 q.2.1 q.2.2 = evalInt3 ψ₂ q.1 q.2.1 q.2.2 * y) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    let A := pullback3 ψ₀ U V W
    let B := pullback3 ψ₁ U V W
    let C := pullback3 ψ₂ U V W
    ∃ u v : ℤ, evalInt C u v ≠ 0 ∧
      evalInt C u v ∣ evalInt A u v ∧
      evalInt C u v ∣ evalInt B u v ∧
      evalInt A u v / evalInt C u v = x ∧
      evalInt B u v / evalInt C u v = y := by
  have hsurj := conicProjectPoly_surj_on_conic a b c d e f p hp_ne hp q hq
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hsurj; dsimp only at hsurj ⊢; rw [hcp] at hsurj ⊢
  dsimp only at hsurj ⊢
  rcases hsurj with ⟨u, v, s, hs_ne, hU, hV, hW⟩
  set lam : ℤ := -(s ^ 2 * ternaryQuadPolar a b c d e f p q)
  have hlam_ne : lam ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hs_ne) hpol_ne)
  have hA_ev : evalInt (pullback3 ψ₀ U V W) u v = lam ^ m * evalInt3 ψ₀ q.1 q.2.1 q.2.2 := by
    rw [evalInt_pullback3, hU, hV, hW]
    exact evalInt3_homog_scale hψ₀ lam q.1 q.2.1 q.2.2
  have hB_ev : evalInt (pullback3 ψ₁ U V W) u v = lam ^ m * evalInt3 ψ₁ q.1 q.2.1 q.2.2 := by
    rw [evalInt_pullback3, hU, hV, hW]
    exact evalInt3_homog_scale hψ₁ lam q.1 q.2.1 q.2.2
  have hC_ev : evalInt (pullback3 ψ₂ U V W) u v = lam ^ m * evalInt3 ψ₂ q.1 q.2.1 q.2.2 := by
    rw [evalInt_pullback3, hU, hV, hW]
    exact evalInt3_homog_scale hψ₂ lam q.1 q.2.1 q.2.2
  have hC_ne : evalInt (pullback3 ψ₂ U V W) u v ≠ 0 := by
    rw [hC_ev]
    exact mul_ne_zero (pow_ne_zero m hlam_ne) hψ₂_ne
  have hA_mul : evalInt (pullback3 ψ₀ U V W) u v = evalInt (pullback3 ψ₂ U V W) u v * x := by
    rw [hA_ev, hC_ev, hψ₀_eq]; ring
  have hB_mul : evalInt (pullback3 ψ₁ U V W) u v = evalInt (pullback3 ψ₂ U V W) u v * y := by
    rw [hB_ev, hC_ev, hψ₁_eq]; ring
  exact ⟨u, v, hC_ne, ⟨x, hA_mul⟩, ⟨y, hB_mul⟩,
    by rw [hA_mul, Int.mul_ediv_cancel_left _ hC_ne],
    by rw [hB_mul, Int.mul_ediv_cancel_left _ hC_ne]⟩

/-! ### 5. Adjoint-Conic Pullback → `CanonicalParam g` Bridge -/

/-- **Adjoint-Conic Pullback → `CanonicalParam g` Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g ∈ ℤ[X, Y]` (`deg_X g ≥ 1`, `deg_Y g ≥ 1`,
`totalDegree ≤ d`), a ternary conic `Q(X, Y, Z) = 0` with nonsingular base point `p ≠ (0, 0, 0)`,
homogeneous degree-`m` inverse map `(ψ₀, ψ₁, ψ₂)` pulling back along
`(U, V, W) = conicProjectPoly a b c d e f p (conicDirectionBasis p)` to `(A, B, C)` with
`maxCoeff2 ≤ H`, `pullback3 (homogBiv g d) A B C = 0`, `dehomog C ≠ 0`, and degree-`k` adjoint
map `(P₀, P₁, P₂)` satisfying the projective inverse cross-identities, produces `cp : CanonicalParam g`
with:
1. explicit polynomial bit-size bound `cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H'` for some
   `1 ≤ N' ≤ 2 * m` and `H' = (2 * m + 1)^2 * (4 * m + 2)^(4 * m) * H`, and
2. coprime preimage lifting for every integer point `(x, y)` whose adjoint image `q` lies on
   `Q = 0` with `ternaryQuadPolar a b c d e f p q ≠ 0` and `ψ(q) = (ψ₂(q) * x, ψ₂(q) * y, ψ₂(q))`
   (`ψ₂(q) ≠ 0`). -/
theorem canonicalParam_of_adjoint_conic_pullback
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
      (∀ (x y : ℤ) (q : ℤ × ℤ × ℤ),
        ternaryQuad a b c d' e f q = 0 →
        ternaryQuadPolar a b c d' e f p q ≠ 0 →
        evalInt3 ψ₂ q.1 q.2.1 q.2.2 ≠ 0 →
        evalInt3 ψ₀ q.1 q.2.1 q.2.2 = evalInt3 ψ₂ q.1 q.2.1 q.2.2 * x →
        evalInt3 ψ₁ q.1 q.2.1 q.2.2 = evalInt3 ψ₂ q.1 q.2.1 q.2.2 * y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          evalInt cp.A u' v' / evalInt cp.C u' v' = x ∧
          evalInt cp.B u' v' / evalInt cp.C u' v' = y) := by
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
  have hbirat : IntermediateField.adjoin QbarC
      ({toRatFuncQbar (dehomog (pullback3 ψ₀ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W)),
        toRatFuncQbar (dehomog (pullback3 ψ₁ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W))} :
        Set QbarFunC) = ⊤ :=
    adjoin_eq_top_of_conic_inverse_cross hp_ne hns hC_dehomog hP₀ hP₁ hP₂
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross02)
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross12)
      (by rw [hdir]; dsimp only; rw [hcp]; exact hcross01)
      hP_ne
  obtain ⟨N', cp, hN'_pos, hN'_le, hbit, hsurj⟩ :=
    canonicalParam_of_birational_param hg hdegX hdegY hnh hd hA_hom hB_hom hC_hom
      hC_dehomog hAH hBH hCH hpoly hbirat hnonconst
  refine ⟨N', cp, hN'_pos, hN'_le, ?_, ?_⟩
  · have hH_eq : (2 * m + 1) ^ 2 * (2 * (2 * m) + 2) ^ (2 * (2 * m)) * H =
        (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H := by
      congr 2; ring
    simpa [hH_eq] using hbit
  · intro x y q hq hpol hψ₂_ne hψ₀_eq hψ₁_eq
    have hatt := attained_of_adjoint_conic_pullback hp_ne hns.1 hq hpol hψ₀ hψ₁ hψ₂ hψ₂_ne hψ₀_eq hψ₁_eq
    rw [hdir] at hatt; dsimp only at hatt; rw [hcp] at hatt
    dsimp only at hatt
    rcases hatt with ⟨u, v, hCuv, hdivA, hdivB, hqA, hqB⟩
    obtain ⟨u', v', hcop, hCp0, hdivAp, hdivBp, hAp, hBp⟩ := hsurj u v hCuv hdivA hdivB
    exact ⟨u', v', hcop, hCp0, hdivAp, hdivBp, hAp.trans hqA, hBp.trans hqB⟩

end Smale5
