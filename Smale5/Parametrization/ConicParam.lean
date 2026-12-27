/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.HolzerConic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Parametrizing a conic

A small solution of the ternary quadratic equation gives the starting point for
projection. The resulting forms have explicit degree and height bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

/-! ### 1. Degree-2 Evaluation and Hessian Nondegeneracy -/

/-- Hessian determinant `det [[2a, b, d], [b, 2c, e], [d, e, 2f]]` of a ternary quadratic form. -/
def hessDet {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  8 * a * c * f + 2 * b * d * e - 2 * a * e ^ 2 - 2 * c * d ^ 2 - 2 * f * b ^ 2

/-- Ternary quadratic form over an arbitrary commutative ring `R`. -/
def ternaryQuadR {R : Type*} [CommRing R] (a b c d e f : R) (p : R × R × R) : R :=
  a * p.1 ^ 2 + b * p.1 * p.2.1 + c * p.2.1 ^ 2 +
    d * p.1 * p.2.2 + e * p.2.1 * p.2.2 + f * p.2.2 ^ 2

/-- Polar bilinear form `Q(p + q) - Q(p) - Q(q)` over an arbitrary commutative ring `R`. -/
def ternaryQuadPolarR {R : Type*} [CommRing R] (a b c d e f : R) (p q : R × R × R) : R :=
  2 * a * p.1 * q.1 + b * (p.1 * q.2.1 + p.2.1 * q.1) + 2 * c * p.2.1 * q.2.1 +
    d * (p.1 * q.2.2 + p.2.2 * q.1) + e * (p.2.1 * q.2.2 + p.2.2 * q.2.1) +
    2 * f * p.2.2 * q.2.2

lemma ternaryQuadR_int (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ) :
    ternaryQuadR a b c d e f p = ternaryQuad a b c d e f p := rfl

lemma ternaryQuadPolarR_int (a b c d e f : ℤ) (p q : ℤ × ℤ × ℤ) :
    ternaryQuadPolarR a b c d e f p q = ternaryQuadPolar a b c d e f p q := by
  unfold ternaryQuadPolarR ternaryQuadPolar ternaryQuad; ring

/-- Pure ring identity for `det([p, w, r])^2 * hessDet`. -/
lemma det_sq_mul_hessDet_eq {R : Type*} [CommRing R]
    (a b c d e f : R) (p w r : R × R × R) :
    let D := p.1 * (w.2.1 * r.2.2 - w.2.2 * r.2.1) -
             p.2.1 * (w.1 * r.2.2 - w.2.2 * r.1) +
             p.2.2 * (w.1 * r.2.1 - w.2.1 * r.1)
    let qp := ternaryQuadR a b c d e f p
    let qw := ternaryQuadR a b c d e f w
    let qr := ternaryQuadR a b c d e f r
    let bpw := ternaryQuadPolarR a b c d e f p w
    let bpr := ternaryQuadPolarR a b c d e f p r
    let bwr := ternaryQuadPolarR a b c d e f w r
    D ^ 2 * hessDet a b c d e f =
      2 * qp * (4 * qw * qr - bwr ^ 2) -
      bpw * (2 * bpw * qr - bpr * bwr) +
      bpr * (bpw * bwr - 2 * qw * bpr) := by
  dsimp only [hessDet, ternaryQuadR, ternaryQuadPolarR]
  ring

lemma det_sq_mul_hessDet_eq_zero {R : Type*} [CommRing R]
    (a b c d e f : R) (p w r : R × R × R)
    (hp : ternaryQuadR a b c d e f p = 0)
    (hw : ternaryQuadR a b c d e f w = 0)
    (hpw : ternaryQuadPolarR a b c d e f p w = 0) :
    (p.1 * (w.2.1 * r.2.2 - w.2.2 * r.2.1) -
     p.2.1 * (w.1 * r.2.2 - w.2.2 * r.1) +
     p.2.2 * (w.1 * r.2.1 - w.2.1 * r.1)) ^ 2 * hessDet a b c d e f = 0 := by
  rw [det_sq_mul_hessDet_eq a b c d e f p w r, hp, hw, hpw]; ring

lemma det_sq_mul_hessDet_eq_zero_of_polar {R : Type*} [CommRing R]
    (a b c d e f : R) (p w r : R × R × R)
    (hp : ternaryQuadR a b c d e f p = 0)
    (hpw : ternaryQuadPolarR a b c d e f p w = 0)
    (hpr : ternaryQuadPolarR a b c d e f p r = 0) :
    (p.1 * (w.2.1 * r.2.2 - w.2.2 * r.2.1) -
     p.2.1 * (w.1 * r.2.2 - w.2.2 * r.1) +
     p.2.2 * (w.1 * r.2.1 - w.2.1 * r.1)) ^ 2 * hessDet a b c d e f = 0 := by
  rw [det_sq_mul_hessDet_eq a b c d e f p w r, hp, hpw, hpr]; ring

/-- Over an integral domain `R`, if `hessDet ≠ 0`, then no two linearly independent vectors
`p, w ∈ R³` can satisfy `Q(p) = 0`, `Q(w) = 0`, and `B(p, w) = 0`. -/
lemma not_isotropic_plane_of_hessDet_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {a b c d e f : R} (hdet : hessDet a b c d e f ≠ 0)
    {p w : R × R × R}
    (hindep : p.2.1 * w.2.2 - p.2.2 * w.2.1 ≠ 0 ∨
              p.2.2 * w.1 - p.1 * w.2.2 ≠ 0 ∨
              p.1 * w.2.1 - p.2.1 * w.1 ≠ 0)
    (hp : ternaryQuadR a b c d e f p = 0)
    (hw : ternaryQuadR a b c d e f w = 0)
    (hpw : ternaryQuadPolarR a b c d e f p w = 0) : False := by
  rcases hindep with h0 | h1 | h2
  · have h := det_sq_mul_hessDet_eq_zero a b c d e f p w (1, 0, 0) hp hw hpw
    have hD : p.1 * (w.2.1 * 0 - w.2.2 * 0) - p.2.1 * (w.1 * 0 - w.2.2 * 1) +
        p.2.2 * (w.1 * 0 - w.2.1 * 1) = p.2.1 * w.2.2 - p.2.2 * w.2.1 := by ring
    rw [hD] at h
    exact absurd ((mul_eq_zero.mp h).resolve_right hdet) (pow_ne_zero 2 h0)
  · have h := det_sq_mul_hessDet_eq_zero a b c d e f p w (0, 1, 0) hp hw hpw
    have hD : p.1 * (w.2.1 * 0 - w.2.2 * 1) - p.2.1 * (w.1 * 0 - w.2.2 * 0) +
        p.2.2 * (w.1 * 1 - w.2.1 * 0) = p.2.2 * w.1 - p.1 * w.2.2 := by ring
    rw [hD] at h
    exact absurd ((mul_eq_zero.mp h).resolve_right hdet) (pow_ne_zero 2 h1)
  · have h := det_sq_mul_hessDet_eq_zero a b c d e f p w (0, 0, 1) hp hw hpw
    have hD : p.1 * (w.2.1 * 1 - w.2.2 * 0) - p.2.1 * (w.1 * 1 - w.2.2 * 0) +
        p.2.2 * (w.1 * 0 - w.2.1 * 0) = p.1 * w.2.1 - p.2.1 * w.1 := by ring
    rw [hD] at h
    exact absurd ((mul_eq_zero.mp h).resolve_right hdet) (pow_ne_zero 2 h2)


/-- Helper: `C c * X 0 ^ i * X 1 ^ j = monomial (monomialExp i j) c`. -/
private lemma C_mul_X_pow_eq_monomial {R : Type*} [CommRing R] (c : R) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp i j) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
  rfl

private lemma monomialExp_inj {i j a b : ℕ} :
    monomialExp i j = monomialExp a b ↔ i = a ∧ j = b := by
  constructor
  · intro h
    have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
    simp [monomialExp] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Explicit expansion of a bivariate polynomial of total degree `≤ 2`. -/
lemma eq_quad_of_totalDegree_le_two {R : Type*} [CommRing R]
    {g : MvPolynomial (Fin 2) R} (hg : g.totalDegree ≤ 2) :
    g = MvPolynomial.C (g.coeff (monomialExp 2 0)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (g.coeff (monomialExp 1 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (g.coeff (monomialExp 0 2)) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (g.coeff (monomialExp 1 0)) * MvPolynomial.X 0 +
        MvPolynomial.C (g.coeff (monomialExp 0 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (g.coeff (monomialExp 0 0)) := by
  classical
  have hm20 : (MvPolynomial.C (g.coeff (monomialExp 2 0)) * MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 2 0) (g.coeff (monomialExp 2 0)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 2 0)) 2 0
  have hm11 : (MvPolynomial.C (g.coeff (monomialExp 1 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 1 1) (g.coeff (monomialExp 1 1)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 1 1)) 1 1
  have hm02 : (MvPolynomial.C (g.coeff (monomialExp 0 2)) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 0 2) (g.coeff (monomialExp 0 2)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 0 2)) 0 2
  have hm10 : (MvPolynomial.C (g.coeff (monomialExp 1 0)) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 1 0) (g.coeff (monomialExp 1 0)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 1 0)) 1 0
  have hm01 : (MvPolynomial.C (g.coeff (monomialExp 0 1)) * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 0 1) (g.coeff (monomialExp 0 1)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 0 1)) 0 1
  have hm00 : (MvPolynomial.C (g.coeff (monomialExp 0 0)) : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (monomialExp 0 0) (g.coeff (monomialExp 0 0)) := by
    simpa using C_mul_X_pow_eq_monomial (g.coeff (monomialExp 0 0)) 0 0
  rw [hm20, hm11, hm02, hm10, hm01, hm00]
  ext e
  have he_eq : e = monomialExp (e 0) (e 1) := by
    ext k; fin_cases k <;> simp [monomialExp]
  by_cases hle : e 0 + e 1 ≤ 2
  · have hcases :
        (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) ∨
        (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 0) := by omega
    rw [he_eq]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1, MvPolynomial.coeff_monomial, monomialExp_inj]
  · have hnot : e ∉ g.support := by
      intro he
      have hd := le_trans (MvPolynomial.le_totalDegree he) hg
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
      omega
    rw [MvPolynomial.notMem_support_iff.mp hnot, he_eq]
    simp [MvPolynomial.coeff_monomial, monomialExp_inj,
      show ¬(2 = e 0 ∧ 0 = e 1) by omega,
      show ¬(1 = e 0 ∧ 1 = e 1) by omega,
      show ¬(0 = e 0 ∧ 2 = e 1) by omega,
      show ¬(1 = e 0 ∧ 0 = e 1) by omega,
      show ¬(0 = e 0 ∧ 1 = e 1) by omega,
      show ¬(0 = e 0 ∧ 0 = e 1) by omega]

lemma evalInt_of_totalDegree_le_two {g : IntBivPoly} (hg : g.totalDegree ≤ 2) (x y : ℤ) :
    evalInt g x y =
      ternaryQuad (coeffIJ g 2 0) (coeffIJ g 1 1) (coeffIJ g 0 2)
        (coeffIJ g 1 0) (coeffIJ g 0 1) (coeffIJ g 0 0) (x, y, 1) := by
  have heq := eq_quad_of_totalDegree_le_two hg
  conv_lhs => rw [heq]
  unfold evalInt ternaryQuad coeffIJ
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- A linear polynomial `p X + q Y + r` with `p ≠ 0 ∨ q ≠ 0` is not a unit in `K[X, Y]`. -/
private lemma linear_not_isUnit {K : Type*} [Field K] (p q r : K) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ¬ IsUnit (MvPolynomial.C p * MvPolynomial.X 0 +
              MvPolynomial.C q * MvPolynomial.X 1 +
              MvPolynomial.C r : MvPolynomial (Fin 2) K) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  have h1 : (MvPolynomial.C p * MvPolynomial.X 0 +
             MvPolynomial.C q * MvPolynomial.X 1 +
             MvPolynomial.C r : MvPolynomial (Fin 2) K) * u.inv = 1 := by
    rw [← hu]; exact u.val_inv
  rcases hpq with hp | hq
  · have hev := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]) h1
    simp only [map_mul, map_add, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hev
    set L : Polynomial K := Polynomial.C p * Polynomial.X + Polynomial.C r
    set Q : Polynomial K := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] u.inv
    have hL_deg : L.natDegree = 1 := by
      have h1' : (Polynomial.C p * Polynomial.X : Polynomial K).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hp, Polynomial.natDegree_X]
      have h2' : (Polynomial.C r : Polynomial K).natDegree < 1 := by simp
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1'
    have hL_ne : L ≠ 0 := by intro h0; rw [h0] at hL_deg; simp at hL_deg
    have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
    have hdeg := congrArg Polynomial.natDegree hev
    rw [Polynomial.natDegree_mul hL_ne hQ_ne, hL_deg, Polynomial.natDegree_one] at hdeg
    omega
  · have hev := congrArg (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X]) h1
    simp only [map_mul, map_add, map_one, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hev
    set L : Polynomial K := Polynomial.C q * Polynomial.X + Polynomial.C r
    set Q : Polynomial K := MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] u.inv
    have hL_deg : L.natDegree = 1 := by
      have h1' : (Polynomial.C q * Polynomial.X : Polynomial K).natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hq, Polynomial.natDegree_X]
      have h2' : (Polynomial.C r : Polynomial K).natDegree < 1 := by simp
      exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h1'
    have hL_ne : L ≠ 0 := by intro h0; rw [h0] at hL_deg; simp at hL_deg
    have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev
    have hdeg := congrArg Polynomial.natDegree hev
    rw [Polynomial.natDegree_mul hL_ne hQ_ne, hL_deg, Polynomial.natDegree_one] at hdeg
    omega

/-- Over an algebraically closed field `K`, any quadratic `α T² + β T + γ` with `α ≠ 0`
splits into `α (T - r₁)(T - r₂)`. -/
private lemma quad_splits_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    (α β γ : K) (hα : α ≠ 0) :
    ∃ r₁ r₂ : K, ∀ T : MvPolynomial (Fin 2) K,
      MvPolynomial.C α * T ^ 2 + MvPolynomial.C β * T + MvPolynomial.C γ =
      (MvPolynomial.C α * T - MvPolynomial.C (α * r₁)) * (T - MvPolynomial.C r₂) := by
  let p : Polynomial K := Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X + Polynomial.C γ
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      have h1 : (Polynomial.C α * Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul hα, Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.C β * Polynomial.X + Polynomial.C γ : Polynomial K).natDegree < 2 := by
        calc (Polynomial.C β * Polynomial.X + Polynomial.C γ).natDegree
            ≤ max (Polynomial.C β * Polynomial.X).natDegree (Polynomial.C γ).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := by
              apply max_le_max
              · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
              · simp
          _ < 2 := by decide
      rw [show p = Polynomial.C α * Polynomial.X ^ 2 + (Polynomial.C β * Polynomial.X + Polynomial.C γ) by ring]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    intro h0
    have hle : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root p hdeg
  have hroot : α * r₁ ^ 2 + β * r₁ + γ = 0 := by
    simpa [p, Polynomial.IsRoot] using hr₁
  set r₂ : K := -(β / α + r₁)
  have hβ : β = -α * r₁ - α * r₂ := by dsimp only [r₂]; field_simp [hα]; ring
  have hγ : γ = α * r₁ * r₂ := by
    have : γ = -(α * r₁ ^ 2 + β * r₁) := eq_neg_of_add_eq_zero_right hroot
    rw [this]; dsimp only [r₂]; field_simp [hα]; ring
  refine ⟨r₁, r₂, fun T => ?_⟩
  rw [hβ, hγ]
  simp only [map_neg, map_sub, map_mul]
  ring

/-- **Nondegeneracy of Absolutely Irreducible Conics**:
If `g ∈ ℤ[X, Y]` has total degree `2` and is absolutely irreducible over `ℚ̄`, then
the Hessian determinant of its homogenization is nonzero. -/
theorem hessDet_ne_zero_of_absIrred {g : IntBivPoly}
    (hdeg : g.totalDegree = 2) (hirr : IsAbsIrreducible g) :
    hessDet (coeffIJ g 2 0) (coeffIJ g 1 1) (coeffIJ g 0 2)
      (coeffIJ g 1 0) (coeffIJ g 0 1) (coeffIJ g 0 0) ≠ 0 := by
  set a := coeffIJ g 2 0
  set b := coeffIJ g 1 1
  set c := coeffIJ g 0 2
  set d := coeffIJ g 1 0
  set e := coeffIJ g 0 1
  set f := coeffIJ g 0 0
  intro hdet0
  let K := AlgebraicNumbers
  let A : K := (a : K)
  let B : K := (b : K)
  let C : K := (c : K)
  let D : K := (d : K)
  let E : K := (e : K)
  let F : K := (f : K)
  have hdetK : hessDet A B C D E F = 0 := by
    have h0z : @hessDet ℤ _ a b c d e f = 0 := hdet0
    unfold hessDet at h0z ⊢; dsimp only [A, B, C, D, E, F]
    have h1 := congrArg (Int.castRingHom K) h0z
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, eq_intCast] at h1
    exact h1
  have htop_ne : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    by_contra h0
    push_neg at h0
    rcases h0 with ⟨hA, hB, hC⟩
    have ha0 : g.coeff (monomialExp 2 0) = 0 := Int.cast_eq_zero.mp hA
    have hb0 : g.coeff (monomialExp 1 1) = 0 := Int.cast_eq_zero.mp hB
    have hc0 : g.coeff (monomialExp 0 2) = 0 := Int.cast_eq_zero.mp hC
    have hge := eq_quad_of_totalDegree_le_two (le_of_eq hdeg)
    have hle1 : g.totalDegree ≤ 1 := by
      rw [hge, ha0, hb0, hc0]
      simp only [map_zero, zero_mul, zero_add]
      have h1 : (MvPolynomial.C (g.coeff (monomialExp 1 0)) * (MvPolynomial.X 0 : IntBivPoly)).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have h2 : (MvPolynomial.C (g.coeff (monomialExp 0 1)) * (MvPolynomial.X 1 : IntBivPoly)).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have h3 : (MvPolynomial.C (g.coeff (monomialExp 0 0)) : IntBivPoly).totalDegree ≤ 1 := by
        rw [MvPolynomial.totalDegree_C]; norm_num
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (le_trans (MvPolynomial.totalDegree_add _ _) (max_le h1 h2)) h3)
    omega
  have hgK : toAlgClosure g =
      MvPolynomial.C A * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C B * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C C * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C D * MvPolynomial.X 0 +
      MvPolynomial.C E * MvPolynomial.X 1 +
      MvPolynomial.C F := by
    have hge := eq_quad_of_totalDegree_le_two (le_of_eq hdeg)
    unfold toAlgClosure
    conv_lhs => rw [hge]
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      Int.coe_castRingHom, A, B, C, D, E, F, a, b, c, d, e, f, coeffIJ]
  let M : Matrix (Fin 3) (Fin 3) K :=
    !![2 * A, B, D;
       B, 2 * C, E;
       D, E, 2 * F]
  have hMdet : M.det = 0 := by
    rw [Matrix.det_fin_three]
    change (2 * A) * (2 * C) * (2 * F) - (2 * A) * E * E - B * B * (2 * F) +
      B * E * D + D * B * E - D * (2 * C) * D = 0
    rw [← hdetK]; unfold hessDet; ring
  obtain ⟨v, hv_ne, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  have hMv0 : 2 * A * v 0 + B * v 1 + D * v 2 = 0 := by
    have := congrFun hMv 0
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hMv1 : B * v 0 + 2 * C * v 1 + E * v 2 = 0 := by
    have := congrFun hMv 1
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have hMv2 : D * v 0 + E * v 1 + 2 * F * v 2 = 0 := by
    have := congrFun hMv 2
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have contra_factor : ∀ (p₁ q₁ r₁ p₂ q₂ r₂ : K),
      (p₁ ≠ 0 ∨ q₁ ≠ 0) → (p₂ ≠ 0 ∨ q₂ ≠ 0) →
      toAlgClosure g =
        (MvPolynomial.C p₁ * MvPolynomial.X 0 + MvPolynomial.C q₁ * MvPolynomial.X 1 + MvPolynomial.C r₁) *
        (MvPolynomial.C p₂ * MvPolynomial.X 0 + MvPolynomial.C q₂ * MvPolynomial.X 1 + MvPolynomial.C r₂) →
      False := by
    intro p₁ q₁ r₁ p₂ q₂ r₂ h1 h2 hfac
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · exact linear_not_isUnit p₁ q₁ r₁ h1 hu1
    · exact linear_not_isUnit p₂ q₂ r₂ h2 hu2
  by_cases hv2 : v 2 ≠ 0
  · set x₀ : K := v 0 / v 2
    set y₀ : K := v 1 / v 2
    have hx₀ : x₀ * v 2 = v 0 := div_mul_cancel₀ (v 0) hv2
    have hy₀ : y₀ * v 2 = v 1 := div_mul_cancel₀ (v 1) hv2
    have hD : D = -(2 * A * x₀ + B * y₀) := by
      apply mul_right_cancel₀ hv2
      linear_combination hMv0 + 2 * A * hx₀ + B * hy₀
    have hE : E = -(B * x₀ + 2 * C * y₀) := by
      apply mul_right_cancel₀ hv2
      linear_combination hMv1 + B * hx₀ + 2 * C * hy₀
    have hF : F = A * x₀ ^ 2 + B * x₀ * y₀ + C * y₀ ^ 2 := by
      have h2F : D * x₀ + E * y₀ + 2 * F = 0 := by
        apply mul_right_cancel₀ hv2
        linear_combination hMv2 + D * hx₀ + E * hy₀
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ h2ne
      rw [hD, hE] at h2F
      linear_combination h2F
    let X' : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - MvPolynomial.C x₀
    let Y' : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - MvPolynomial.C y₀
    have hg_hom : toAlgClosure g =
        MvPolynomial.C A * X' ^ 2 + MvPolynomial.C B * X' * Y' + MvPolynomial.C C * Y' ^ 2 := by
      rw [hgK, hD, hE, hF]
      simp only [X', Y', map_neg, map_add, map_mul, map_pow, map_ofNat]
      ring
    by_cases hA0 : A ≠ 0
    · obtain ⟨r₁, r₂, hsp⟩ := quad_splits_algClosed A B C hA0
      have hfac : toAlgClosure g =
          (MvPolynomial.C A * MvPolynomial.X 0 + MvPolynomial.C (-(A * r₁)) * MvPolynomial.X 1 +
            MvPolynomial.C (A * r₁ * y₀ - A * x₀)) *
          (MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C (-r₂) * MvPolynomial.X 1 +
            MvPolynomial.C (r₂ * y₀ - x₀)) := by
        have hsp_poly := hsp (MvPolynomial.X 0)
        have hsp1 := congrArg (MvPolynomial.eval ![1, 0]) hsp_poly
        have hsp0 := congrArg (MvPolynomial.eval ![0, 0]) hsp_poly
        have hsp2 := congrArg (MvPolynomial.eval ![-1, 0]) hsp_poly
        simp only [map_add, map_mul, map_sub, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero] at hsp1 hsp0 hsp2
        have hCeq : C = A * r₁ * r₂ := by linear_combination hsp0
        have hBeq : B = -(A * r₁ + A * r₂) := by
          have h2ne : (2 : K) ≠ 0 := two_ne_zero
          apply mul_left_cancel₀ h2ne
          linear_combination hsp1 - hsp2
        rw [hg_hom, hBeq, hCeq]
        simp only [X', Y', map_neg, map_add, map_mul, map_sub, map_one]
        ring
      exact contra_factor _ _ _ _ _ _ (Or.inl hA0) (Or.inl one_ne_zero) hfac
    · push_neg at hA0
      have hBC : B ≠ 0 ∨ C ≠ 0 := htop_ne.resolve_left (not_not.mpr hA0)
      have hfac : toAlgClosure g =
          (MvPolynomial.C 0 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 + MvPolynomial.C (-y₀)) *
          (MvPolynomial.C B * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1 +
            MvPolynomial.C (-(B * x₀ + C * y₀))) := by
        rw [hg_hom, hA0]
        simp only [X', Y', map_zero, map_one, map_neg, map_add, map_mul, zero_mul, zero_add]
        ring
      exact contra_factor _ _ _ _ _ _ (Or.inr one_ne_zero) hBC hfac
  · push_neg at hv2
    rw [hv2, mul_zero, add_zero] at hMv0 hMv1 hMv2
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0
      push_neg at h0
      apply hv_ne
      ext i; fin_cases i
      · exact h0.1
      · exact h0.2
      · exact hv2
    by_cases hv1 : v 1 ≠ 0
    · set s : K := v 0 / v 1
      have hs : s * v 1 = v 0 := div_mul_cancel₀ (v 0) hv1
      have hB : B = -2 * A * s := by
        apply mul_right_cancel₀ hv1
        linear_combination hMv0 + 2 * A * hs
      have hC : C = A * s ^ 2 := by
        have h2ne : (2 : K) ≠ 0 := two_ne_zero
        have : B * s + 2 * C = 0 := by
          apply mul_right_cancel₀ hv1
          linear_combination hMv1 + B * hs
        rw [hB] at this
        apply mul_left_cancel₀ h2ne
        linear_combination this
      have hE : E = -D * s := by
        apply mul_right_cancel₀ hv1
        linear_combination hMv2 + D * hs
      have hA0 : A ≠ 0 := by
        intro hA
        rcases htop_ne with h | h | h
        · exact h hA
        · exact h (by simp [hB, hA])
        · exact h (by simp [hC, hA])
      obtain ⟨r₁, r₂, hsp⟩ := quad_splits_algClosed A D F hA0
      let T : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - MvPolynomial.C s * MvPolynomial.X 1
      have hgT : toAlgClosure g =
          MvPolynomial.C A * T ^ 2 + MvPolynomial.C D * T + MvPolynomial.C F := by
        rw [hgK, hB, hC, hE]
        simp only [T, map_neg, map_mul, map_pow, map_ofNat]
        ring
      have hfac : toAlgClosure g =
          (MvPolynomial.C A * MvPolynomial.X 0 + MvPolynomial.C (-(A * s)) * MvPolynomial.X 1 +
            MvPolynomial.C (-(A * r₁))) *
          (MvPolynomial.C 1 * MvPolynomial.X 0 + MvPolynomial.C (-s) * MvPolynomial.X 1 +
            MvPolynomial.C (-r₂)) := by
        rw [hgT, hsp T]
        simp only [T, map_neg, map_mul, map_one]
        ring
      exact contra_factor _ _ _ _ _ _ (Or.inl hA0) (Or.inl one_ne_zero) hfac
    · push_neg at hv1
      have hv0 : v 0 ≠ 0 := hv01.resolve_right (not_not.mpr hv1)
      rw [hv1, mul_zero, add_zero] at hMv0 hMv1 hMv2
      have hA0 : A = 0 := by
        have : 2 * A = 0 := (mul_eq_zero.mp hMv0).resolve_right hv0
        exact (mul_eq_zero.mp this).resolve_left two_ne_zero
      have hB0 : B = 0 := (mul_eq_zero.mp hMv1).resolve_right hv0
      have hD0 : D = 0 := (mul_eq_zero.mp hMv2).resolve_right hv0
      have hC0 : C ≠ 0 := by
        rcases htop_ne with h | h | h
        · exact absurd hA0 h
        · exact absurd hB0 h
        · exact h
      obtain ⟨r₁, r₂, hsp⟩ := quad_splits_algClosed C E F hC0
      have hgY : toAlgClosure g =
          MvPolynomial.C C * MvPolynomial.X 1 ^ 2 + MvPolynomial.C E * MvPolynomial.X 1 + MvPolynomial.C F := by
        rw [hgK, hA0, hB0, hD0]; simp
      have hfac : toAlgClosure g =
          (MvPolynomial.C 0 * MvPolynomial.X 0 + MvPolynomial.C C * MvPolynomial.X 1 +
            MvPolynomial.C (-(C * r₁))) *
          (MvPolynomial.C 0 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 +
            MvPolynomial.C (-r₂)) := by
        rw [hgY, hsp (MvPolynomial.X 1)]
        simp only [map_zero, map_neg, map_one, zero_mul, zero_add]
        ring
      exact contra_factor _ _ _ _ _ _ (Or.inr hC0) (Or.inr one_ne_zero) hfac

/-! ### 2. Homogeneous Quadratic Parametrization via Conic Projection -/

/-- The `i`-th coordinate (`i ∈ {0, 1, 2}`) of a triple. -/
private def tripleCoord {R : Type*} (i : Fin 3) (p : R × R × R) : R :=
  match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2

/-- Homogeneous degree-2 polynomial `c20 U² + c11 U V + c02 V²`. -/
def homogQuadPoly (c20 c11 c02 : ℤ) : IntBivPoly :=
  MvPolynomial.C c20 * varX ^ 2 + MvPolynomial.C c11 * varX * varY + MvPolynomial.C c02 * varY ^ 2

private lemma homogQuadPoly_eq_monomials (c20 c11 c02 : ℤ) :
    homogQuadPoly c20 c11 c02 =
      MvPolynomial.monomial (monomialExp 2 0) c20 +
      MvPolynomial.monomial (monomialExp 1 1) c11 +
      MvPolynomial.monomial (monomialExp 0 2) c02 := by
  unfold homogQuadPoly varX varY
  have h1 := C_mul_X_pow_eq_monomial c20 2 0
  have h2 := C_mul_X_pow_eq_monomial c11 1 1
  have h3 := C_mul_X_pow_eq_monomial c02 0 2
  simp only [pow_zero, pow_one, mul_one] at h1 h2 h3
  rw [h1, h2, h3]

lemma evalInt_homogQuadPoly (c20 c11 c02 u v : ℤ) :
    evalInt (homogQuadPoly c20 c11 c02) u v = c20 * u ^ 2 + c11 * u * v + c02 * v ^ 2 := by
  unfold homogQuadPoly evalInt varX varY
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]

lemma isHomogeneous_homogQuadPoly (c20 c11 c02 : ℤ) :
    (homogQuadPoly c20 c11 c02).IsHomogeneous 2 := by
  have h1 : (MvPolynomial.C c20 * varX ^ 2 : IntBivPoly).IsHomogeneous 2 := by
    have := (MvPolynomial.isHomogeneous_C (Fin 2) c20).mul
      ((MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).pow 2)
    simpa [varX] using this
  have h2 : (MvPolynomial.C c11 * varX * varY : IntBivPoly).IsHomogeneous 2 := by
    have := ((MvPolynomial.isHomogeneous_C (Fin 2) c11).mul
      (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))).mul
      (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [varX, varY] using this
  have h3 : (MvPolynomial.C c02 * varY ^ 2 : IntBivPoly).IsHomogeneous 2 := by
    have := (MvPolynomial.isHomogeneous_C (Fin 2) c02).mul
      ((MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)).pow 2)
    simpa [varY] using this
  exact (h1.add h2).add h3

lemma coeff_homogQuadPoly_20 (c20 c11 c02 : ℤ) :
    (homogQuadPoly c20 c11 c02).coeff (monomialExp 2 0) = c20 := by
  rw [homogQuadPoly_eq_monomials]
  simp [MvPolynomial.coeff_monomial, monomialExp_inj]

lemma coeff_homogQuadPoly_11 (c20 c11 c02 : ℤ) :
    (homogQuadPoly c20 c11 c02).coeff (monomialExp 1 1) = c11 := by
  rw [homogQuadPoly_eq_monomials]
  simp [MvPolynomial.coeff_monomial, monomialExp_inj]

lemma coeff_homogQuadPoly_02 (c20 c11 c02 : ℤ) :
    (homogQuadPoly c20 c11 c02).coeff (monomialExp 0 2) = c02 := by
  rw [homogQuadPoly_eq_monomials]
  simp [MvPolynomial.coeff_monomial, monomialExp_inj]

lemma maxCoeff2_homogQuadPoly_le (c20 c11 c02 : ℤ) :
    maxCoeff2 (homogQuadPoly c20 c11 c02) ≤ max c20.natAbs (max c11.natAbs c02.natAbs) := by
  change (homogQuadPoly c20 c11 c02).support.sup (fun e => ((homogQuadPoly c20 c11 c02).coeff e).natAbs) ≤ _
  apply Finset.sup_le
  intro e _
  by_cases h20 : e = monomialExp 2 0
  · subst h20; rw [coeff_homogQuadPoly_20]; exact le_max_left _ _
  · by_cases h11 : e = monomialExp 1 1
    · subst h11; rw [coeff_homogQuadPoly_11]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · by_cases h02 : e = monomialExp 0 2
      · subst h02; rw [coeff_homogQuadPoly_02]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · have hc : (homogQuadPoly c20 c11 c02).coeff e = 0 := by
          rw [homogQuadPoly_eq_monomials]
          simp [MvPolynomial.coeff_monomial, Ne.symm h20, Ne.symm h11, Ne.symm h02]
        rw [hc]; simp

/-- Projective conic parametrization polynomials `(A, B, C)` from base point `P` and
complementary basis vectors `W₁, W₂`. -/
def conicProjectPolys (a b c d e f : ℤ) (P W₁ W₂ : ℤ × ℤ × ℤ) :
    IntBivPoly × IntBivPoly × IntBivPoly :=
  let v20 := conicProject a b c d e f P W₁
  let v02 := conicProject a b c d e f P W₂
  let bw12 := ternaryQuadPolar a b c d e f W₁ W₂
  let bpw1 := ternaryQuadPolar a b c d e f P W₁
  let bpw2 := ternaryQuadPolar a b c d e f P W₂
  let v11 : ℤ × ℤ × ℤ :=
    (bw12 * P.1 - bpw1 * W₂.1 - bpw2 * W₁.1,
     bw12 * P.2.1 - bpw1 * W₂.2.1 - bpw2 * W₁.2.1,
     bw12 * P.2.2 - bpw1 * W₂.2.2 - bpw2 * W₁.2.2)
  (homogQuadPoly v20.1 v11.1 v02.1,
   homogQuadPoly v20.2.1 v11.2.1 v02.2.1,
   homogQuadPoly v20.2.2 v11.2.2 v02.2.2)

/-- Evaluation of `conicProjectPolys` equals `conicProject a b c d e f P (u • W₁ + v • W₂)`. -/
lemma evalInt_conicProjectPolys (a b c d e f : ℤ) (P W₁ W₂ : ℤ × ℤ × ℤ) (u v : ℤ) :
    let ABC := conicProjectPolys a b c d e f P W₁ W₂
    let W : ℤ × ℤ × ℤ := (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)
    (evalInt ABC.1 u v, evalInt ABC.2.1 u v, evalInt ABC.2.2 u v) =
      conicProject a b c d e f P W := by
  dsimp only [conicProjectPolys]
  rw [evalInt_homogQuadPoly, evalInt_homogQuadPoly, evalInt_homogQuadPoly]
  ext <;> (unfold conicProject ternaryQuadPolar ternaryQuad; dsimp only; ring)

/-- Evaluation of `toAlgClosure` of `conicProjectPolys` over `ℚ̄` equals the conic projection
over `ℚ̄`. -/
lemma eval_toAlgClosure_conicProjectPolys (a b c d e f : ℤ) (P W₁ W₂ : ℤ × ℤ × ℤ)
    (u v : AlgebraicNumbers) :
    let K := AlgebraicNumbers
    let ABC := conicProjectPolys a b c d e f P W₁ W₂
    let PK : K × K × K := ((P.1 : K), (P.2.1 : K), (P.2.2 : K))
    let W1K : K × K × K := ((W₁.1 : K), (W₁.2.1 : K), (W₁.2.2 : K))
    let W2K : K × K × K := ((W₂.1 : K), (W₂.2.1 : K), (W₂.2.2 : K))
    let WK : K × K × K := (u * W1K.1 + v * W2K.1, u * W1K.2.1 + v * W2K.2.1, u * W1K.2.2 + v * W2K.2.2)
    let qw := ternaryQuadR (a : K) (b : K) (c : K) (d : K) (e : K) (f : K) WK
    let bpw := ternaryQuadPolarR (a : K) (b : K) (c : K) (d : K) (e : K) (f : K) PK WK
    MvPolynomial.eval ![u, v] (toAlgClosure ABC.1) = qw * PK.1 - bpw * WK.1 ∧
    MvPolynomial.eval ![u, v] (toAlgClosure ABC.2.1) = qw * PK.2.1 - bpw * WK.2.1 ∧
    MvPolynomial.eval ![u, v] (toAlgClosure ABC.2.2) = qw * PK.2.2 - bpw * WK.2.2 := by
  have hev : ∀ (c20 c11 c02 : ℤ),
      MvPolynomial.eval ![u, v] (toAlgClosure (homogQuadPoly c20 c11 c02)) =
        (c20 : AlgebraicNumbers) * u ^ 2 + (c11 : AlgebraicNumbers) * u * v +
        (c02 : AlgebraicNumbers) * v ^ 2 := by
    intro c20 c11 c02
    unfold toAlgClosure homogQuadPoly varX varY
    simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.coe_castRingHom]
  dsimp only [conicProjectPolys]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [hev]
    unfold conicProject ternaryQuadPolar ternaryQuad ternaryQuadR ternaryQuadPolarR
    dsimp only
    push_cast
    ring

/-- Algebraic identity: if `G(P) = 0` and `G(Q) = 0`, then for `W = λ • Q + μ • P`,
`conicProject G P W = (-λ² * B(P, Q)) • Q`. -/
lemma conicProject_linComb (a b c d e f : ℤ) (P Q : ℤ × ℤ × ℤ) (lam mu : ℤ)
    (hP : ternaryQuad a b c d e f P = 0) (hQ : ternaryQuad a b c d e f Q = 0) :
    let W : ℤ × ℤ × ℤ := (lam * Q.1 + mu * P.1, lam * Q.2.1 + mu * P.2.1, lam * Q.2.2 + mu * P.2.2)
    let sc : ℤ := -lam ^ 2 * ternaryQuadPolar a b c d e f P Q
    conicProject a b c d e f P W = (sc * Q.1, sc * Q.2.1, sc * Q.2.2) := by
  rcases P with ⟨p0, p1, p2⟩
  rcases Q with ⟨q0, q1, q2⟩
  ext
  · have h : (conicProject a b c d e f (p0, p1, p2)
        (lam * q0 + mu * p0, lam * q1 + mu * p1, lam * q2 + mu * p2)).1 -
        (-lam ^ 2 * ternaryQuadPolar a b c d e f (p0, p1, p2) (q0, q1, q2) * q0) =
        lam ^ 2 * p0 * ternaryQuad a b c d e f (q0, q1, q2) -
        (mu ^ 2 * p0 + 2 * lam * mu * q0) * ternaryQuad a b c d e f (p0, p1, p2) := by
      unfold conicProject ternaryQuadPolar ternaryQuad; dsimp only; ring
    rw [hP, hQ] at h; linarith
  · have h : (conicProject a b c d e f (p0, p1, p2)
        (lam * q0 + mu * p0, lam * q1 + mu * p1, lam * q2 + mu * p2)).2.1 -
        (-lam ^ 2 * ternaryQuadPolar a b c d e f (p0, p1, p2) (q0, q1, q2) * q1) =
        lam ^ 2 * p1 * ternaryQuad a b c d e f (q0, q1, q2) -
        (mu ^ 2 * p1 + 2 * lam * mu * q1) * ternaryQuad a b c d e f (p0, p1, p2) := by
      unfold conicProject ternaryQuadPolar ternaryQuad; dsimp only; ring
    rw [hP, hQ] at h; linarith
  · have h : (conicProject a b c d e f (p0, p1, p2)
        (lam * q0 + mu * p0, lam * q1 + mu * p1, lam * q2 + mu * p2)).2.2 -
        (-lam ^ 2 * ternaryQuadPolar a b c d e f (p0, p1, p2) (q0, q1, q2) * q2) =
        lam ^ 2 * p2 * ternaryQuad a b c d e f (q0, q1, q2) -
        (mu ^ 2 * p2 + 2 * lam * mu * q2) * ternaryQuad a b c d e f (p0, p1, p2) := by
      unfold conicProject ternaryQuadPolar ternaryQuad; dsimp only; ring
    rw [hP, hQ] at h; linarith

/-- Coefficient bound for `conicProjectPolys` when `tripleSup W₁ ≤ 1` and `tripleSup W₂ ≤ 1`. -/
lemma maxCoeff2_conicProjectPolys_le (a b c d e f : ℤ) (P W₁ W₂ : ℤ × ℤ × ℤ)
    (hW1 : tripleSup W₁ ≤ 1) (hW2 : tripleSup W₂ ≤ 1) :
    let ABC := conicProjectPolys a b c d e f P W₁ W₂
    let Bnd := 36 * quadFormHeight a b c d e f * tripleSup P
    maxCoeff2 ABC.1 ≤ Bnd ∧ maxCoeff2 ABC.2.1 ≤ Bnd ∧ maxCoeff2 ABC.2.2 ≤ Bnd := by
  set H := quadFormHeight a b c d e f
  set Mp := tripleSup P
  have hQW1 : (ternaryQuad a b c d e f W₁).natAbs ≤ 6 * H := by
    have := natAbs_ternaryQuad_le a b c d e f W₁
    have h1 : tripleSup W₁ ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ 6 * H * tripleSup W₁ ^ 2 := this
      _ ≤ 6 * H * 1 := Nat.mul_le_mul_left _ h1
      _ = 6 * H := mul_one _
  have hQW2 : (ternaryQuad a b c d e f W₂).natAbs ≤ 6 * H := by
    have := natAbs_ternaryQuad_le a b c d e f W₂
    have h1 : tripleSup W₂ ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ 6 * H * tripleSup W₂ ^ 2 := this
      _ ≤ 6 * H * 1 := Nat.mul_le_mul_left _ h1
      _ = 6 * H := mul_one _
  have hBW12 : (ternaryQuadPolar a b c d e f W₁ W₂).natAbs ≤ 12 * H := by
    have := natAbs_ternaryQuadPolar_le a b c d e f W₁ W₂
    calc _ ≤ 12 * H * tripleSup W₁ * tripleSup W₂ := this
      _ ≤ 12 * H * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW1) hW2
      _ = 12 * H := by ring
  have hBPW1 : (ternaryQuadPolar a b c d e f P W₁).natAbs ≤ 12 * H * Mp := by
    have := natAbs_ternaryQuadPolar_le a b c d e f P W₁
    calc _ ≤ 12 * H * Mp * tripleSup W₁ := this
      _ ≤ 12 * H * Mp * 1 := Nat.mul_le_mul_left _ hW1
      _ = 12 * H * Mp := mul_one _
  have hBPW2 : (ternaryQuadPolar a b c d e f P W₂).natAbs ≤ 12 * H * Mp := by
    have := natAbs_ternaryQuadPolar_le a b c d e f P W₂
    calc _ ≤ 12 * H * Mp * tripleSup W₂ := this
      _ ≤ 12 * H * Mp * 1 := Nat.mul_le_mul_left _ hW2
      _ = 12 * H * Mp := mul_one _
  have hcoord : ∀ (p : ℤ × ℤ × ℤ) (i : Fin 3), (tripleCoord i p).natAbs ≤ tripleSup p := by
    intro p i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound_i : ∀ i : Fin 3,
      (tripleCoord i (conicProject a b c d e f P W₁)).natAbs ≤ 36 * H * Mp ∧
      (tripleCoord i (conicProject a b c d e f P W₂)).natAbs ≤ 36 * H * Mp ∧
      (ternaryQuadPolar a b c d e f W₁ W₂ * tripleCoord i P -
        ternaryQuadPolar a b c d e f P W₁ * tripleCoord i W₂ -
        ternaryQuadPolar a b c d e f P W₂ * tripleCoord i W₁).natAbs ≤ 36 * H * Mp := by
    intro i
    have hpi : (tripleCoord i P).natAbs ≤ Mp := hcoord P i
    have hw1i : (tripleCoord i W₁).natAbs ≤ 1 := le_trans (hcoord W₁ i) hW1
    have hw2i : (tripleCoord i W₂).natAbs ≤ 1 := le_trans (hcoord W₂ i) hW2
    have hproj : ∀ W : ℤ × ℤ × ℤ,
        tripleCoord i (conicProject a b c d e f P W) =
          ternaryQuad a b c d e f W * tripleCoord i P -
          ternaryQuadPolar a b c d e f P W * tripleCoord i W := by
      intro W; fin_cases i <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hproj W₁]
      calc _ ≤ (ternaryQuad a b c d e f W₁ * tripleCoord i P).natAbs +
                (ternaryQuadPolar a b c d e f P W₁ * tripleCoord i W₁).natAbs := Int.natAbs_sub_le _ _
        _ = (ternaryQuad a b c d e f W₁).natAbs * (tripleCoord i P).natAbs +
            (ternaryQuadPolar a b c d e f P W₁).natAbs * (tripleCoord i W₁).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul]
        _ ≤ (6 * H) * Mp + (12 * H * Mp) * 1 :=
              Nat.add_le_add (Nat.mul_le_mul hQW1 hpi) (Nat.mul_le_mul hBPW1 hw1i)
        _ ≤ 36 * H * Mp := by nlinarith
    · rw [hproj W₂]
      calc _ ≤ (ternaryQuad a b c d e f W₂ * tripleCoord i P).natAbs +
                (ternaryQuadPolar a b c d e f P W₂ * tripleCoord i W₂).natAbs := Int.natAbs_sub_le _ _
        _ = (ternaryQuad a b c d e f W₂).natAbs * (tripleCoord i P).natAbs +
            (ternaryQuadPolar a b c d e f P W₂).natAbs * (tripleCoord i W₂).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul]
        _ ≤ (6 * H) * Mp + (12 * H * Mp) * 1 :=
              Nat.add_le_add (Nat.mul_le_mul hQW2 hpi) (Nat.mul_le_mul hBPW2 hw2i)
        _ ≤ 36 * H * Mp := by nlinarith
    · have t1 := Int.natAbs_sub_le
        (ternaryQuadPolar a b c d e f W₁ W₂ * tripleCoord i P -
          ternaryQuadPolar a b c d e f P W₁ * tripleCoord i W₂)
        (ternaryQuadPolar a b c d e f P W₂ * tripleCoord i W₁)
      have t2 := Int.natAbs_sub_le
        (ternaryQuadPolar a b c d e f W₁ W₂ * tripleCoord i P)
        (ternaryQuadPolar a b c d e f P W₁ * tripleCoord i W₂)
      have s1 : (ternaryQuadPolar a b c d e f W₁ W₂ * tripleCoord i P).natAbs ≤ 12 * H * Mp := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul hBW12 hpi
      have s2 : (ternaryQuadPolar a b c d e f P W₁ * tripleCoord i W₂).natAbs ≤ 12 * H * Mp := by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul hBPW1 hw2i
      have s3 : (ternaryQuadPolar a b c d e f P W₂ * tripleCoord i W₁).natAbs ≤ 12 * H * Mp := by
        rw [Int.natAbs_mul]; simpa using Nat.mul_le_mul hBPW2 hw1i
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rcases hbound_i 0 with ⟨h1, h2, h3⟩
    exact le_trans (maxCoeff2_homogQuadPoly_le _ _ _) (max_le h1 (max_le h3 h2))
  · rcases hbound_i 1 with ⟨h1, h2, h3⟩
    exact le_trans (maxCoeff2_homogQuadPoly_le _ _ _) (max_le h1 (max_le h3 h2))
  · rcases hbound_i 2 with ⟨h1, h2, h3⟩
    exact le_trans (maxCoeff2_homogQuadPoly_le _ _ _) (max_le h1 (max_le h3 h2))

/-- For a nondegenerate conic and a complementary basis `W₁, W₂` (meaning `det [P, W₁, W₂] ≠ 0`),
`conicProject G P (u • W₁ + v • W₂)` never vanishes for `(u, v) ≠ (0, 0)` over any integral
domain `R`. -/
lemma conicProject_ne_zero_over_domain {R : Type*} [CommRing R] [IsDomain R]
    {a b c d e f : R} (hdet : hessDet a b c d e f ≠ 0)
    {P W₁ W₂ : R × R × R}
    (hP : ternaryQuadR a b c d e f P = 0)
    (hbasis : P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
              P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
              P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1) ≠ 0)
    {u v : R} (huv : u ≠ 0 ∨ v ≠ 0) :
    let W : R × R × R := (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)
    let qw := ternaryQuadR a b c d e f W
    let bpw := ternaryQuadPolarR a b c d e f P W
    qw * P.1 - bpw * W.1 ≠ 0 ∨
    qw * P.2.1 - bpw * W.2.1 ≠ 0 ∨
    qw * P.2.2 - bpw * W.2.2 ≠ 0 := by
  intro W qw bpw
  by_contra h0
  push_neg at h0
  rcases h0 with ⟨h0, h1, h2⟩
  have hindep : P.2.1 * W.2.2 - P.2.2 * W.2.1 ≠ 0 ∨
                P.2.2 * W.1 - P.1 * W.2.2 ≠ 0 ∨
                P.1 * W.2.1 - P.2.1 * W.1 ≠ 0 := by
    by_contra hdep
    push_neg at hdep
    rcases hdep with ⟨m0, m1, m2⟩
    rcases huv with hu | hv
    · have hid : u * (P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
                      P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
                      P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1)) =
          W₂.1 * (P.2.1 * W.2.2 - P.2.2 * W.2.1) +
          W₂.2.1 * (P.2.2 * W.1 - P.1 * W.2.2) +
          W₂.2.2 * (P.1 * W.2.1 - P.2.1 * W.1) := by
        simp only [W]; ring
      rw [m0, m1, m2] at hid
      exact mul_ne_zero hu hbasis (by simpa using hid)
    · have hid : v * (P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
                      P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
                      P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1)) =
          -(W₁.1 * (P.2.1 * W.2.2 - P.2.2 * W.2.1) +
            W₁.2.1 * (P.2.2 * W.1 - P.1 * W.2.2) +
            W₁.2.2 * (P.1 * W.2.1 - P.2.1 * W.1)) := by
        simp only [W]; ring
      rw [m0, m1, m2] at hid
      exact mul_ne_zero hv hbasis (by simpa using hid)
  have hqw0 : qw = 0 := by
    rcases hindep with m0 | m1 | m2
    · have hid : qw * (P.2.1 * W.2.2 - P.2.2 * W.2.1) =
          (qw * P.2.1 - bpw * W.2.1) * W.2.2 - (qw * P.2.2 - bpw * W.2.2) * W.2.1 := by ring
      rw [h1, h2] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m0
    · have hid : qw * (P.2.2 * W.1 - P.1 * W.2.2) =
          (qw * P.2.2 - bpw * W.2.2) * W.1 - (qw * P.1 - bpw * W.1) * W.2.2 := by ring
      rw [h2, h0] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m1
    · have hid : qw * (P.1 * W.2.1 - P.2.1 * W.1) =
          (qw * P.1 - bpw * W.1) * W.2.1 - (qw * P.2.1 - bpw * W.2.1) * W.1 := by ring
      rw [h0, h1] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m2
  have hbpw0 : bpw = 0 := by
    rcases hindep with m0 | m1 | m2
    · have hid : bpw * (P.2.1 * W.2.2 - P.2.2 * W.2.1) =
          P.2.2 * (qw * P.2.1 - bpw * W.2.1) - P.2.1 * (qw * P.2.2 - bpw * W.2.2) := by ring
      rw [h1, h2] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m0
    · have hid : bpw * (P.2.2 * W.1 - P.1 * W.2.2) =
          P.1 * (qw * P.2.2 - bpw * W.2.2) - P.2.2 * (qw * P.1 - bpw * W.1) := by ring
      rw [h2, h0] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m1
    · have hid : bpw * (P.1 * W.2.1 - P.2.1 * W.1) =
          P.2.1 * (qw * P.1 - bpw * W.1) - P.1 * (qw * P.2.1 - bpw * W.2.1) := by ring
      rw [h0, h1] at hid
      exact (mul_eq_zero.mp (by simpa using hid)).resolve_right m2
  exact not_isotropic_plane_of_hessDet_ne_zero hdet hindep hP hqw0 hbpw0

/-- Among `t ∈ {0, 1, 2, 3, 4}`, a nonzero cubic `(α t² + β t + γ) * (b₁ t + b₂)` has at least
two distinct integer non-roots. -/
private lemma exists_two_nonroots_cubic {α β γ b₁ b₂ : ℤ}
    (hq : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) (hl : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    ∃ t₁ t₂ : ℤ, t₁ ≠ t₂ ∧
      (α * t₁ ^ 2 + β * t₁ + γ) ≠ 0 ∧ (b₁ * t₁ + b₂) ≠ 0 ∧
      (α * t₂ ^ 2 + β * t₂ + γ) ≠ 0 ∧ (b₁ * t₂ + b₂) ≠ 0 := by
  let f : ℤ → ℤ := fun t => (α * t ^ 2 + β * t + γ) * (b₁ * t + b₂)
  have not_four_roots : ∀ s₁ s₂ s₃ s₄ : ℤ,
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₁ ≠ s₄ → s₂ ≠ s₃ → s₂ ≠ s₄ → s₃ ≠ s₄ →
      f s₁ = 0 → f s₂ = 0 → f s₃ = 0 → f s₄ = 0 → False := by
    intro s₁ s₂ s₃ s₄ h12 h13 h14 h23 h24 h34 f1 f2 f3 f4
    have hl_one : ∀ x y : ℤ, x ≠ y → b₁ * x + b₂ = 0 → b₁ * y + b₂ = 0 → False := by
      intro x y hxy hx hy
      have : b₁ * (x - y) = 0 := by linarith
      have hb1 : b₁ = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)
      have hb2 : b₂ = 0 := by rw [hb1, zero_mul, zero_add] at hx; exact hx
      exact hl.elim (fun h => h hb1) (fun h => h hb2)
    have hq_three : ∀ x y z : ℤ, x ≠ y → x ≠ z → y ≠ z →
        α * x ^ 2 + β * x + γ = 0 → α * y ^ 2 + β * y + γ = 0 → α * z ^ 2 + β * z + γ = 0 →
        False := by
      intro x y z hxy hxz hyz hx hy hz
      have h1 : (x - y) * (α * (x + y) + β) = 0 := by linear_combination hx - hy
      have h2 : (x - z) * (α * (x + z) + β) = 0 := by linear_combination hx - hz
      have h1' : α * (x + y) + β = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
      have h2' : α * (x + z) + β = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
      have h3 : α * (y - z) = 0 := by linear_combination h1' - h2'
      have hα : α = 0 := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr hyz)
      have hβ : β = 0 := by rw [hα, zero_mul, zero_add] at h1'; exact h1'
      have hγ : γ = 0 := by rw [hα, hβ] at hx; linarith
      rcases hq with h | h | h
      · exact h hα
      · exact h hβ
      · exact h hγ
    rcases mul_eq_zero.mp f1 with q1 | l1 <;>
    rcases mul_eq_zero.mp f2 with q2 | l2 <;>
    rcases mul_eq_zero.mp f3 with q3 | l3 <;>
    rcases mul_eq_zero.mp f4 with q4 | l4
    · exact hq_three s₁ s₂ s₃ h12 h13 h23 q1 q2 q3
    · exact hq_three s₁ s₂ s₃ h12 h13 h23 q1 q2 q3
    · exact hq_three s₁ s₂ s₄ h12 h14 h24 q1 q2 q4
    · exact hl_one s₃ s₄ h34 l3 l4
    · exact hq_three s₁ s₃ s₄ h13 h14 h34 q1 q3 q4
    · exact hl_one s₂ s₄ h24 l2 l4
    · exact hl_one s₂ s₃ h23 l2 l3
    · exact hl_one s₂ s₃ h23 l2 l3
    · exact hq_three s₂ s₃ s₄ h23 h24 h34 q2 q3 q4
    · exact hl_one s₁ s₄ h14 l1 l4
    · exact hl_one s₁ s₃ h13 l1 l3
    · exact hl_one s₁ s₃ h13 l1 l3
    · exact hl_one s₁ s₂ h12 l1 l2
    · exact hl_one s₁ s₂ h12 l1 l2
    · exact hl_one s₁ s₂ h12 l1 l2
    · exact hl_one s₁ s₂ h12 l1 l2
  by_cases h0 : f 0 ≠ 0
  · by_cases h1 : f 1 ≠ 0
    · exact ⟨0, 1, by norm_num, (mul_ne_zero_iff.mp h0).1, (mul_ne_zero_iff.mp h0).2,
        (mul_ne_zero_iff.mp h1).1, (mul_ne_zero_iff.mp h1).2⟩
    · by_cases h2 : f 2 ≠ 0
      · exact ⟨0, 2, by norm_num, (mul_ne_zero_iff.mp h0).1, (mul_ne_zero_iff.mp h0).2,
          (mul_ne_zero_iff.mp h2).1, (mul_ne_zero_iff.mp h2).2⟩
      · by_cases h3 : f 3 ≠ 0
        · exact ⟨0, 3, by norm_num, (mul_ne_zero_iff.mp h0).1, (mul_ne_zero_iff.mp h0).2,
            (mul_ne_zero_iff.mp h3).1, (mul_ne_zero_iff.mp h3).2⟩
        · by_cases h4 : f 4 ≠ 0
          · exact ⟨0, 4, by norm_num, (mul_ne_zero_iff.mp h0).1, (mul_ne_zero_iff.mp h0).2,
              (mul_ne_zero_iff.mp h4).1, (mul_ne_zero_iff.mp h4).2⟩
          · push_neg at h1 h2 h3 h4
            exact absurd (not_four_roots 1 2 3 4 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 h4) id
  · push_neg at h0
    by_cases h1 : f 1 ≠ 0
    · by_cases h2 : f 2 ≠ 0
      · exact ⟨1, 2, by norm_num, (mul_ne_zero_iff.mp h1).1, (mul_ne_zero_iff.mp h1).2,
          (mul_ne_zero_iff.mp h2).1, (mul_ne_zero_iff.mp h2).2⟩
      · by_cases h3 : f 3 ≠ 0
        · exact ⟨1, 3, by norm_num, (mul_ne_zero_iff.mp h1).1, (mul_ne_zero_iff.mp h1).2,
            (mul_ne_zero_iff.mp h3).1, (mul_ne_zero_iff.mp h3).2⟩
        · by_cases h4 : f 4 ≠ 0
          · exact ⟨1, 4, by norm_num, (mul_ne_zero_iff.mp h1).1, (mul_ne_zero_iff.mp h1).2,
              (mul_ne_zero_iff.mp h4).1, (mul_ne_zero_iff.mp h4).2⟩
          · push_neg at h2 h3 h4
            exact absurd (not_four_roots 0 2 3 4 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h0 h2 h3 h4) id
    · push_neg at h1
      by_cases h2 : f 2 ≠ 0
      · by_cases h3 : f 3 ≠ 0
        · exact ⟨2, 3, by norm_num, (mul_ne_zero_iff.mp h2).1, (mul_ne_zero_iff.mp h2).2,
            (mul_ne_zero_iff.mp h3).1, (mul_ne_zero_iff.mp h3).2⟩
        · by_cases h4 : f 4 ≠ 0
          · exact ⟨2, 4, by norm_num, (mul_ne_zero_iff.mp h2).1, (mul_ne_zero_iff.mp h2).2,
              (mul_ne_zero_iff.mp h4).1, (mul_ne_zero_iff.mp h4).2⟩
          · push_neg at h3 h4
            exact absurd (not_four_roots 0 1 3 4 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h0 h1 h3 h4) id
      · push_neg at h2
        by_cases h3 : f 3 ≠ 0
        · by_cases h4 : f 4 ≠ 0
          · exact ⟨3, 4, by norm_num, (mul_ne_zero_iff.mp h3).1, (mul_ne_zero_iff.mp h3).2,
              (mul_ne_zero_iff.mp h4).1, (mul_ne_zero_iff.mp h4).2⟩
          · push_neg at h4
            exact absurd (not_four_roots 0 1 2 4 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 h4) id
        · push_neg at h3
          exact absurd (not_four_roots 0 1 2 3 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 h3) id

/-- Non-constancy of conic projection: for any nondegenerate conic with `C` not identically zero,
there exist two `(u₁, v₁), (u₂, v₂)` with `C(u₁, v₁) ≠ 0`, `C(u₂, v₂) ≠ 0`, and
`(A₁/C₁, B₁/C₁) ≠ (A₂/C₂, B₂/C₂)`. -/
lemma conicProject_nonconst {a b c d e f : ℤ} (hdet : hessDet a b c d e f ≠ 0)
    {P W₁ W₂ : ℤ × ℤ × ℤ}
    (hP : ternaryQuad a b c d e f P = 0)
    (hbasis : P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
              P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
              P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1) ≠ 0)
    (hC_nz : ∃ u₀ v₀ : ℤ, evalInt (conicProjectPolys a b c d e f P W₁ W₂).2.2 u₀ v₀ ≠ 0) :
    let ABC := conicProjectPolys a b c d e f P W₁ W₂
    ∃ u₁ v₁ u₂ v₂ : ℤ,
      evalInt ABC.2.2 u₁ v₁ ≠ 0 ∧ evalInt ABC.2.2 u₂ v₂ ≠ 0 ∧
      (evalInt ABC.1 u₁ v₁ * evalInt ABC.2.2 u₂ v₂ ≠ evalInt ABC.1 u₂ v₂ * evalInt ABC.2.2 u₁ v₁ ∨
       evalInt ABC.2.1 u₁ v₁ * evalInt ABC.2.2 u₂ v₂ ≠ evalInt ABC.2.1 u₂ v₂ * evalInt ABC.2.2 u₁ v₁) := by
  intro ABC
  have hBP_nz : ternaryQuadPolar a b c d e f P W₁ ≠ 0 ∨ ternaryQuadPolar a b c d e f P W₂ ≠ 0 := by
    by_contra h0
    push_neg at h0
    rcases h0 with ⟨h1, h2⟩
    have hZ := det_sq_mul_hessDet_eq_zero_of_polar a b c d e f P W₁ W₂
      hP (by rw [ternaryQuadPolarR_int]; exact h1) (by rw [ternaryQuadPolarR_int]; exact h2)
    exact absurd ((mul_eq_zero.mp hZ).resolve_right hdet) (pow_ne_zero 2 hbasis)
  set α := (conicProject a b c d e f P W₁).2.2
  set γ := (conicProject a b c d e f P W₂).2.2
  set β := ternaryQuadPolar a b c d e f W₁ W₂ * P.2.2 -
           ternaryQuadPolar a b c d e f P W₁ * W₂.2.2 -
           ternaryQuadPolar a b c d e f P W₂ * W₁.2.2
  have hC_eval : ∀ u v : ℤ, evalInt ABC.2.2 u v = α * u ^ 2 + β * u * v + γ * v ^ 2 := by
    intro u v; exact evalInt_homogQuadPoly α β γ u v
  have hq_nz : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h0
    push_neg at h0
    rcases h0 with ⟨hα, hβ, hγ⟩
    rcases hC_nz with ⟨u₀, v₀, hu₀⟩
    rw [hC_eval, hα, hβ, hγ] at hu₀
    exact hu₀ (by ring)
  obtain ⟨t₁, t₂, htne, hC1, hL1, hC2, hL2⟩ := exists_two_nonroots_cubic hq_nz hBP_nz
  refine ⟨t₁, 1, t₂, 1, ?_, ?_, ?_⟩
  · rw [hC_eval]; simpa using hC1
  · rw [hC_eval]; simpa using hC2
  · by_contra hprop
    push_neg at hprop
    rcases hprop with ⟨hAeq, hBeq⟩
    set Z₁ := (evalInt ABC.1 t₁ 1, evalInt ABC.2.1 t₁ 1, evalInt ABC.2.2 t₁ 1)
    set Z₂ := (evalInt ABC.1 t₂ 1, evalInt ABC.2.1 t₂ 1, evalInt ABC.2.2 t₂ 1)
    set C₁ := evalInt ABC.2.2 t₁ 1
    set C₂ := evalInt ABC.2.2 t₂ 1
    have h0a : C₂ * Z₁.1 - C₁ * Z₂.1 = 0 := by simp only [Z₁, Z₂, C₁, C₂]; linarith
    have h0b : C₂ * Z₁.2.1 - C₁ * Z₂.2.1 = 0 := by simp only [Z₁, Z₂, C₁, C₂]; linarith
    have h0c : C₂ * Z₁.2.2 - C₁ * Z₂.2.2 = 0 := by simp only [Z₁, Z₂, C₁, C₂]; ring
    have hZ1_eq := evalInt_conicProjectPolys a b c d e f P W₁ W₂ t₁ 1
    have hZ2_eq := evalInt_conicProjectPolys a b c d e f P W₁ W₂ t₂ 1
    set D := P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
             P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
             P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1)
    set L₁ := ternaryQuadPolar a b c d e f P W₁ * t₁ + ternaryQuadPolar a b c d e f P W₂
    set L₂ := ternaryQuadPolar a b c d e f P W₁ * t₂ + ternaryQuadPolar a b c d e f P W₂
    set Q₁ := ternaryQuad a b c d e f
      (t₁ * W₁.1 + 1 * W₂.1, t₁ * W₁.2.1 + 1 * W₂.2.1, t₁ * W₁.2.2 + 1 * W₂.2.2)
    set Q₂ := ternaryQuad a b c d e f
      (t₂ * W₁.1 + 1 * W₂.1, t₂ * W₁.2.1 + 1 * W₂.2.1, t₂ * W₁.2.2 + 1 * W₂.2.2)
    have hBP1 : ternaryQuadPolar a b c d e f P
        (t₁ * W₁.1 + 1 * W₂.1, t₁ * W₁.2.1 + 1 * W₂.2.1, t₁ * W₁.2.2 + 1 * W₂.2.2) = L₁ := by
      rcases P with ⟨p0, p1, p2⟩; rcases W₁ with ⟨w10, w11, w12⟩; rcases W₂ with ⟨w20, w21, w22⟩
      dsimp only [L₁]; unfold ternaryQuadPolar ternaryQuad; dsimp only; ring
    have hBP2 : ternaryQuadPolar a b c d e f P
        (t₂ * W₁.1 + 1 * W₂.1, t₂ * W₁.2.1 + 1 * W₂.2.1, t₂ * W₁.2.2 + 1 * W₂.2.2) = L₂ := by
      rcases P with ⟨p0, p1, p2⟩; rcases W₁ with ⟨w10, w11, w12⟩; rcases W₂ with ⟨w20, w21, w22⟩
      dsimp only [L₂]; unfold ternaryQuadPolar ternaryQuad; dsimp only; ring
    have hz1a : Z₁.1 = Q₁ * P.1 - L₁ * (t₁ * W₁.1 + 1 * W₂.1) := by
      have := congrArg Prod.fst hZ1_eq; unfold conicProject at this; rwa [hBP1] at this
    have hz1b : Z₁.2.1 = Q₁ * P.2.1 - L₁ * (t₁ * W₁.2.1 + 1 * W₂.2.1) := by
      have := congrArg (fun p => p.2.1) hZ1_eq; unfold conicProject at this; rwa [hBP1] at this
    have hz1c : Z₁.2.2 = Q₁ * P.2.2 - L₁ * (t₁ * W₁.2.2 + 1 * W₂.2.2) := by
      have := congrArg (fun p => p.2.2) hZ1_eq; unfold conicProject at this; rwa [hBP1] at this
    have hz2a : Z₂.1 = Q₂ * P.1 - L₂ * (t₂ * W₁.1 + 1 * W₂.1) := by
      have := congrArg Prod.fst hZ2_eq; unfold conicProject at this; rwa [hBP2] at this
    have hz2b : Z₂.2.1 = Q₂ * P.2.1 - L₂ * (t₂ * W₁.2.1 + 1 * W₂.2.1) := by
      have := congrArg (fun p => p.2.1) hZ2_eq; unfold conicProject at this; rwa [hBP2] at this
    have hz2c : Z₂.2.2 = Q₂ * P.2.2 - L₂ * (t₂ * W₁.2.2 + 1 * W₂.2.2) := by
      have := congrArg (fun p => p.2.2) hZ2_eq; unfold conicProject at this; rwa [hBP2] at this
    have hd1 : (C₂ * L₁ * t₁ - C₁ * L₂ * t₂) * D = 0 := by
      have hid : (C₂ * L₁ * t₁ - C₁ * L₂ * t₂) * D =
          -(P.1 * ((C₂ * Z₁.2.1 - C₁ * Z₂.2.1) * W₂.2.2 - (C₂ * Z₁.2.2 - C₁ * Z₂.2.2) * W₂.2.1) -
            P.2.1 * ((C₂ * Z₁.1 - C₁ * Z₂.1) * W₂.2.2 - (C₂ * Z₁.2.2 - C₁ * Z₂.2.2) * W₂.1) +
            P.2.2 * ((C₂ * Z₁.1 - C₁ * Z₂.1) * W₂.2.1 - (C₂ * Z₁.2.1 - C₁ * Z₂.2.1) * W₂.1)) := by
        rw [hz1a, hz1b, hz1c, hz2a, hz2b, hz2c]; dsimp only [D]; ring
      rw [hid, h0a, h0b, h0c]; ring
    have hd2 : (C₂ * L₁ - C₁ * L₂) * D = 0 := by
      have hid : (C₂ * L₁ - C₁ * L₂) * D =
          -(P.1 * (W₁.2.1 * (C₂ * Z₁.2.2 - C₁ * Z₂.2.2) - W₁.2.2 * (C₂ * Z₁.2.1 - C₁ * Z₂.2.1)) -
            P.2.1 * (W₁.1 * (C₂ * Z₁.2.2 - C₁ * Z₂.2.2) - W₁.2.2 * (C₂ * Z₁.1 - C₁ * Z₂.1)) +
            P.2.2 * (W₁.1 * (C₂ * Z₁.2.1 - C₁ * Z₂.2.1) - W₁.2.1 * (C₂ * Z₁.1 - C₁ * Z₂.1))) := by
        rw [hz1a, hz1b, hz1c, hz2a, hz2b, hz2c]; dsimp only [D]; ring
      rw [hid, h0a, h0b, h0c]; ring
    have he1 : C₂ * L₁ * t₁ - C₁ * L₂ * t₂ = 0 := (mul_eq_zero.mp hd1).resolve_right hbasis
    have he2 : C₂ * L₁ - C₁ * L₂ = 0 := (mul_eq_zero.mp hd2).resolve_right hbasis
    have hfinal : C₂ * L₁ * (t₁ - t₂) = 0 := by linear_combination he1 - t₂ * he2
    have hC2_ne : C₂ ≠ 0 := by rw [show C₂ = evalInt ABC.2.2 t₂ 1 from rfl, hC_eval]; simpa using hC2
    exact mul_ne_zero (mul_ne_zero hC2_ne hL1) (sub_ne_zero.mpr htne) hfinal

/-! ### 3. Lemma 4 for Degree-2 Conics -/

/-- Helper: for `quadEvenSum` / `quadOddSum` at `m = 2`, evaluating `A'(δ, 1)` over `ℚ̄`
where `δ² = D` gives `quadEvenSum A' 2 D + δ * quadOddSum A' 2 D`. -/
private lemma eval_homog2_algClosed_eq_quadSum {A : IntBivPoly} (hA : A.IsHomogeneous 2)
    (D : ℤ) (δ : AlgebraicNumbers) (hδ : δ ^ 2 = (D : AlgebraicNumbers)) :
    MvPolynomial.eval ![δ, (1 : AlgebraicNumbers)] (toAlgClosure A) =
      (quadEvenSum A 2 D : AlgebraicNumbers) + δ * (quadOddSum A 2 D : AlgebraicNumbers) := by
  have h1 : A = homogQuadPoly (A.coeff (monomialExp 2 0)) (A.coeff (monomialExp 1 1))
      (A.coeff (monomialExp 0 2)) := by
    ext e
    by_cases h2 : e 0 + e 1 = 2
    · have hcases : (e 0 = 2 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 1) ∨ (e 0 = 0 ∧ e 1 = 2) := by omega
      have hmon : ∀ i j : ℕ, e 0 = i → e 1 = j → e = monomialExp i j := by
        intro i j hi hj; ext k; fin_cases k <;> simp [monomialExp, hi, hj]
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [hmon 2 0 h0 h1, coeff_homogQuadPoly_20]
      · rw [hmon 1 1 h0 h1, coeff_homogQuadPoly_11]
      · rw [hmon 0 2 h0 h1, coeff_homogQuadPoly_02]
    · have hA0 : A.coeff e = 0 := by
        by_contra hne
        have hd := hA hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
        simp at hd; omega
      have hH0 : (homogQuadPoly (A.coeff (monomialExp 2 0)) (A.coeff (monomialExp 1 1))
          (A.coeff (monomialExp 0 2))).coeff e = 0 := by
        by_contra hne
        have hd := (isHomogeneous_homogQuadPoly _ _ _) hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
        simp at hd; omega
      rw [hA0, hH0]
  have heven : quadEvenSum A 2 D = A.coeff (monomialExp 0 2) + A.coeff (monomialExp 2 0) * D := by
    simp [quadEvenSum, Finset.sum_range_succ, coeffIJ]
  have hodd : quadOddSum A 2 D = A.coeff (monomialExp 1 1) := by
    simp [quadOddSum, Finset.sum_range_succ, coeffIJ]
  rw [heven, hodd]
  conv_lhs => rw [h1]
  unfold toAlgClosure homogQuadPoly varX varY
  simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.coe_castRingHom]
  rw [hδ]
  push_cast
  ring

/-- Helper: `eval ![u, v] (toAlgClosure (linSubst p q r s P)) = eval ![p u + q v, r u + s v] (toAlgClosure P)`. -/
private lemma eval_toAlgClosure_linSubst (p q r s : ℤ) (P : IntBivPoly) (u v : AlgebraicNumbers) :
    MvPolynomial.eval ![u, v] (toAlgClosure (linSubst p q r s P)) =
      MvPolynomial.eval ![(p : AlgebraicNumbers) * u + (q : AlgebraicNumbers) * v,
                          (r : AlgebraicNumbers) * u + (s : AlgebraicNumbers) * v] (toAlgClosure P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    unfold linSubst toAlgClosure
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      MvPolynomial.eval_C, Int.coe_castRingHom]
  | add P₁ P₂ ih1 ih2 =>
    simp only [linSubst, toAlgClosure, map_add] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | mul_X P₁ i ih =>
    simp only [linSubst, toAlgClosure, map_mul] at ih ⊢
    rw [ih]
    congr 1
    fin_cases i <;>
      simp [MvPolynomial.aeval_X, varX, varY, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Int.coe_castRingHom]

/-- Helper: `maxCoeff2 (C s * P) ≤ s.natAbs * maxCoeff2 P`. -/
private lemma maxCoeff2_C_mul_le (s : ℤ) (P : IntBivPoly) :
    maxCoeff2 (MvPolynomial.C s * P) ≤ s.natAbs * maxCoeff2 P := by
  change (MvPolynomial.C s * P).support.sup (fun e => ((MvPolynomial.C s * P).coeff e).natAbs) ≤ _
  apply Finset.sup_le
  intro e _
  rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (natAbs_coeff_le_maxCoeff2 P e)

/-- Helper: for homogeneous degree-2 `P`, `(evalInt P 1 0).natAbs ≤ maxCoeff2 P` and
`(evalInt P 0 1).natAbs ≤ maxCoeff2 P`. -/
private lemma natAbs_evalInt_10_le_maxCoeff2 {P : IntBivPoly} (hP : P.IsHomogeneous 2) :
    (evalInt P 1 0).natAbs ≤ maxCoeff2 P := by
  rw [evalInt_homog_eq_sum hP]
  simp [Finset.sum_range_succ, coeffIJ]
  exact natAbs_coeff_le_maxCoeff2 P _

private lemma natAbs_evalInt_01_le_maxCoeff2 {P : IntBivPoly} (hP : P.IsHomogeneous 2) :
    (evalInt P 0 1).natAbs ≤ maxCoeff2 P := by
  rw [evalInt_homog_eq_sum hP]
  simp [Finset.sum_range_succ, coeffIJ]
  exact natAbs_coeff_le_maxCoeff2 P _

/-- Helper: bit-size bound on `maxCoeff2 (linSubst p q r s P)` for homogeneous degree-2 `P`. -/
private lemma size_maxCoeff2_linSubst_quad_le {P : IntBivPoly} (hP : P.IsHomogeneous 2)
    (p q r s : ℤ) :
    (maxCoeff2 (linSubst p q r s P)).size ≤
      5 + (maxCoeff2 P).size + 2 * (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1).size := by
  have hdeg : P.totalDegree ≤ 2 := hP.totalDegree_le
  have hle : maxCoeff2 (linSubst p q r s P) ≤
      9 * maxCoeff2 P * (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ 2 := by
    calc maxCoeff2 (linSubst p q r s P)
        ≤ (P.totalDegree + 1) ^ 2 * maxCoeff2 P *
            (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree :=
          maxCoeff2_linSubst_le p q r s P
      _ ≤ 9 * maxCoeff2 P * (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ 2 := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_right _ (by nlinarith)
          · exact Nat.pow_le_pow_right (by omega) hdeg
  have h1 := Nat.size_le_size hle
  have h2 := nat_size_mul_le (9 * maxCoeff2 P) ((p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ 2)
  have h3 := nat_size_mul_le 9 (maxCoeff2 P)
  have h4 := nat_size_pow_le (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) 2
  have h9 : (9 : ℕ).size = 4 := by decide
  omega

/-- Helper: coverage transfer across `linSubst p q r s` for homogeneous degree-2 `(A, B, C)`. -/
private lemma cover_of_linSubst_quad {A B C : IntBivPoly}
    (hA : A.IsHomogeneous 2) (hB : B.IsHomogeneous 2) (hC : C.IsHomogeneous 2)
    {p q r s : ℤ} (hdet : p * s - q * r ≠ 0)
    {x y u v : ℤ} (hCv : evalInt C u v ≠ 0)
    (hAx : evalInt A u v = x * evalInt C u v)
    (hBy : evalInt B u v = y * evalInt C u v) :
    ∃ u' v' : ℤ, IsCoprime u' v' ∧
      evalInt (linSubst p q r s C) u' v' ≠ 0 ∧
      evalInt (linSubst p q r s C) u' v' ∣ evalInt (linSubst p q r s A) u' v' ∧
      evalInt (linSubst p q r s C) u' v' ∣ evalInt (linSubst p q r s B) u' v' ∧
      x = evalInt (linSubst p q r s A) u' v' / evalInt (linSubst p q r s C) u' v' ∧
      y = evalInt (linSubst p q r s B) u' v' / evalInt (linSubst p q r s C) u' v' := by
  have hdivA : evalInt C u v ∣ evalInt A u v := ⟨x, by linarith⟩
  have hdivB : evalInt C u v ∣ evalInt B u v := ⟨y, by linarith⟩
  obtain ⟨u', v', hcop, hC', hdivA', hdivB', hqA, hqB⟩ :=
    coprime_preimage_of_linSubst (by norm_num) hA hB hC hdet hCv hdivA hdivB
  refine ⟨u', v', hcop, hC', hdivA', hdivB', ?_, ?_⟩
  · rw [hqA, hAx, Int.mul_ediv_cancel _ hCv]
  · rw [hqB, hBy, Int.mul_ediv_cancel _ hCv]

set_option maxHeartbeats 1200000 in
/-- **Lemma 4 for Degree-2 Conics**:
Every absolutely irreducible `g ∈ ℤ[X, Y]` of total degree `2` admitting an integer zero
admits a `CanonicalParam g` of linear bit-size `≤ 120 * (maxCoeff2 g).size + 600` whose
coprime integer image covers **every** integer zero of `g`. -/
theorem canonicalParam_of_conic (g : IntBivPoly)
    (hdeg : g.totalDegree = 2)
    (hirr : IsAbsIrreducible g)
    (hzero : ∃ x₀ y₀ : ℤ, evalInt g x₀ y₀ = 0) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ 120 * (maxCoeff2 g).size + 600 ∧
      ∀ x y : ℤ, evalInt g x y = 0 →
        ∃ u v : ℤ, IsCoprime u v ∧
          evalInt cp.C u v ≠ 0 ∧
          evalInt cp.C u v ∣ evalInt cp.A u v ∧
          evalInt cp.C u v ∣ evalInt cp.B u v ∧
          x = evalInt cp.A u v / evalInt cp.C u v ∧
          y = evalInt cp.B u v / evalInt cp.C u v := by
  set a := coeffIJ g 2 0
  set b := coeffIJ g 1 1
  set c := coeffIJ g 0 2
  set d := coeffIJ g 1 0
  set e := coeffIJ g 0 1
  set f := coeffIJ g 0 0
  set H := quadFormHeight a b c d e f
  have hdet : hessDet a b c d e f ≠ 0 := hessDet_ne_zero_of_absIrred hdeg hirr
  have hH_le : H ≤ maxCoeff2 g := by
    unfold H quadFormHeight
    exact max_le
      (max_le (natAbs_coeff_le_maxCoeff2 g _) (natAbs_coeff_le_maxCoeff2 g _))
      (max_le (max_le (natAbs_coeff_le_maxCoeff2 g _) (natAbs_coeff_le_maxCoeff2 g _))
              (max_le (natAbs_coeff_le_maxCoeff2 g _) (natAbs_coeff_le_maxCoeff2 g _)))
  rcases hzero with ⟨x₀, y₀, hxy0⟩
  have hQ0 : ternaryQuad a b c d e f (x₀, y₀, 1) = 0 := by
    rw [← evalInt_of_totalDegree_le_two (le_of_eq hdeg)]; exact hxy0
  -- Step 1: Cassels's small-zero theorem gives `P ≠ 0` with `G(P) = 0` and `tripleSup P ≤ (5 H + 1)²`
  obtain ⟨P, hP_ne, hP_zero, hP_sup⟩ :=
    cassels_ternaryQuad_small_zero a b c d e f (x₀, y₀, 1)
      (by intro h; have := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) h; norm_num at this) hQ0
  -- Step 2: Choose complementary basis `(W₁, W₂)` with `tripleSup W₁, W₂ ≤ 1` and `det [P, W₁, W₂] ≠ 0`
  let W₁ : ℤ × ℤ × ℤ :=
    if P.2.2 ≠ 0 then (1, 0, 0) else if P.1 ≠ 0 then (0, 1, 0) else (1, 0, 0)
  let W₂ : ℤ × ℤ × ℤ :=
    if P.2.2 ≠ 0 then (0, 1, 0) else if P.1 ≠ 0 then (0, 0, 1) else (0, 0, 1)
  have hW1_sup : tripleSup W₁ ≤ 1 := by
    dsimp only [W₁]; split_ifs <;> decide
  have hW2_sup : tripleSup W₂ ≤ 1 := by
    dsimp only [W₂]; split_ifs <;> decide
  have hbasis : P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
      P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
      P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1) ≠ 0 := by
    dsimp only [W₁, W₂]
    split_ifs with hp2 hp0
    · simpa using hp2
    · simpa using hp0
    · push_neg at hp2 hp0
      have hp1 : P.2.1 ≠ 0 := by
        intro h1; apply hP_ne; rcases P with ⟨p0, p1, p2⟩; simp_all
      simpa using neg_ne_zero.mpr hp1
  -- Step 3: Build raw homogeneous degree-2 parametrization `(A, B, C)` via conic projection
  let ABC := conicProjectPolys a b c d e f P W₁ W₂
  let A : IntBivPoly := ABC.1
  let B : IntBivPoly := ABC.2.1
  let C : IntBivPoly := ABC.2.2
  have hA_hom : A.IsHomogeneous 2 := isHomogeneous_homogQuadPoly _ _ _
  have hB_hom : B.IsHomogeneous 2 := isHomogeneous_homogQuadPoly _ _ _
  have hC_hom : C.IsHomogeneous 2 := isHomogeneous_homogQuadPoly _ _ _
  have hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0 := by
    intro u v hCv hdivA hdivB
    obtain ⟨qx, hqx⟩ := hdivA
    obtain ⟨qy, hqy⟩ := hdivB
    rw [hqx, hqy, Int.mul_ediv_cancel_left _ hCv, Int.mul_ediv_cancel_left _ hCv]
    rw [evalInt_of_totalDegree_le_two (le_of_eq hdeg)]
    have hproj : ternaryQuad a b c d e f (evalInt A u v, evalInt B u v, evalInt C u v) = 0 := by
      have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
      rw [show (evalInt A u v, evalInt B u v, evalInt C u v) =
          conicProject a b c d e f P (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)
          from hev]
      exact ternaryQuad_conicProject a b c d e f P _ hP_zero
    have hsc := ternaryQuad_scale a b c d e f (evalInt C u v) (qx, qy, 1)
    have heq_t : (evalInt C u v * qx, evalInt C u v * qy, evalInt C u v * 1) =
        (evalInt A u v, evalInt B u v, evalInt C u v) := by
      ext
      · exact hqx.symm
      · exact hqy.symm
      · ring
    rw [heq_t, hproj] at hsc
    exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero 2 hCv)
  -- Step 4: Every integer zero `(x, y)` of `g` is covered by `(A, B, C)`
  have hcover : ∀ x y : ℤ, evalInt g x y = 0 →
      ∃ u v : ℤ, evalInt C u v ≠ 0 ∧
        evalInt A u v = x * evalInt C u v ∧
        evalInt B u v = y * evalInt C u v := by
    intro x y hxy
    have hQ : ternaryQuad a b c d e f (x, y, 1) = 0 := by
      rw [← evalInt_of_totalDegree_le_two (le_of_eq hdeg)]; exact hxy
    by_cases hdep : P.2.1 * 1 - P.2.2 * y = 0 ∧ P.2.2 * x - P.1 * 1 = 0 ∧ P.1 * y - P.2.1 * x = 0
    · rcases hdep with ⟨hd0, hd1, hd2⟩
      have hp2 : P.2.2 ≠ 0 := by
        intro hp20
        have hp0 : P.1 = 0 := by rw [hp20] at hd1; linarith
        have hp1 : P.2.1 = 0 := by rw [hp20] at hd0; linarith
        apply hP_ne; rcases P with ⟨p0, p1, p2⟩; simp_all
      let u := ternaryQuadPolar a b c d e f P W₂
      let v := -ternaryQuadPolar a b c d e f P W₁
      have huv : u ≠ 0 ∨ v ≠ 0 := by
        by_contra h0; push_neg at h0
        rcases h0 with ⟨hu, hv⟩
        have h1 : ternaryQuadPolar a b c d e f P W₁ = 0 := by simp [v] at hv; exact hv
        have hZ := det_sq_mul_hessDet_eq_zero_of_polar a b c d e f P W₁ W₂ hP_zero
          (by rw [ternaryQuadPolarR_int]; exact h1) (by rw [ternaryQuadPolarR_int]; exact hu)
        exact absurd ((mul_eq_zero.mp hZ).resolve_right hdet) (pow_ne_zero 2 hbasis)
      set W : ℤ × ℤ × ℤ := (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)
      have hbpw0 : ternaryQuadPolar a b c d e f P W = 0 := by
        have hlin : ∀ (p q1 q2 : ℤ × ℤ × ℤ) (s1 s2 : ℤ),
            ternaryQuadPolar a b c d e f p
              (s1 * q1.1 + s2 * q2.1, s1 * q1.2.1 + s2 * q2.2.1, s1 * q1.2.2 + s2 * q2.2.2) =
            s1 * ternaryQuadPolar a b c d e f p q1 + s2 * ternaryQuadPolar a b c d e f p q2 := by
          rintro ⟨p0, p1, p2⟩ ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ s1 s2
          unfold ternaryQuadPolar ternaryQuad; dsimp only; ring
        dsimp only [W]; rw [hlin]; dsimp only [u, v]; ring
      have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
      have hA_eq : evalInt A u v = ternaryQuad a b c d e f W * P.1 := by
        have := congrArg Prod.fst hev
        change evalInt A u v = ternaryQuad a b c d e f W * P.1 - ternaryQuadPolar a b c d e f P W * W.1 at this
        rw [hbpw0, zero_mul, sub_zero] at this; exact this
      have hB_eq : evalInt B u v = ternaryQuad a b c d e f W * P.2.1 := by
        have := congrArg (fun p => p.2.1) hev
        change evalInt B u v = ternaryQuad a b c d e f W * P.2.1 - ternaryQuadPolar a b c d e f P W * W.2.1 at this
        rw [hbpw0, zero_mul, sub_zero] at this; exact this
      have hC_eq : evalInt C u v = ternaryQuad a b c d e f W * P.2.2 := by
        have := congrArg (fun p => p.2.2) hev
        change evalInt C u v = ternaryQuad a b c d e f W * P.2.2 - ternaryQuadPolar a b c d e f P W * W.2.2 at this
        rw [hbpw0, zero_mul, sub_zero] at this; exact this
      have hQW_ne : ternaryQuad a b c d e f W ≠ 0 := by
        intro hqw0
        have hnz := conicProject_ne_zero_over_domain hdet hP_zero hbasis huv
        have hbpw0' : ternaryQuadPolarR a b c d e f P W = 0 := by rw [ternaryQuadPolarR_int]; exact hbpw0
        simp only [W, ternaryQuadR_int, hqw0, hbpw0', zero_mul, sub_self, ne_eq, not_true_eq_false,
          or_self] at hnz
      refine ⟨u, v, by rw [hC_eq]; exact mul_ne_zero hQW_ne hp2, ?_, ?_⟩
      · rw [hA_eq, hC_eq]; linear_combination -ternaryQuad a b c d e f W * hd1
      · rw [hB_eq, hC_eq]; linear_combination ternaryQuad a b c d e f W * hd0
    · have hindep : P.2.1 * 1 - P.2.2 * y ≠ 0 ∨ P.2.2 * x - P.1 * 1 ≠ 0 ∨ P.1 * y - P.2.1 * x ≠ 0 := by
        tauto
      have hBPQ_ne : ternaryQuadPolar a b c d e f P (x, y, 1) ≠ 0 := by
        intro h0
        exact not_isotropic_plane_of_hessDet_ne_zero hdet hindep hP_zero hQ
          (by rw [ternaryQuadPolarR_int]; exact h0)
      by_cases hp2 : P.2.2 ≠ 0
      · let u := P.2.2 * x - P.1
        let v := P.2.2 * y - P.2.1
        have hW : (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2) =
            (P.2.2 * x + (-1) * P.1, P.2.2 * y + (-1) * P.2.1, P.2.2 * 1 + (-1) * P.2.2) := by
          have h1 : W₁ = (1, 0, 0) := by simp [W₁, hp2]
          have h2 : W₂ = (0, 1, 0) := by simp [W₂, hp2]
          rw [h1, h2]
          exact Prod.ext (by dsimp only [u, v]; ring)
            (Prod.ext (by dsimp only [u, v]; ring) (by dsimp only [u, v]; ring))
        have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
        have hlc := conicProject_linComb a b c d e f P (x, y, 1) P.2.2 (-1) hP_zero hQ
        dsimp only at hev hlc
        rw [hW, hlc] at hev
        set sc : ℤ := -P.2.2 ^ 2 * ternaryQuadPolar a b c d e f P (x, y, 1)
        have hsc : sc ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp2)) hBPQ_ne
        have hA_eq : evalInt A u v = sc * x := congrArg Prod.fst hev
        have hB_eq : evalInt B u v = sc * y := congrArg (fun p => p.2.1) hev
        have hC_eq : evalInt C u v = sc * 1 := congrArg (fun p => p.2.2) hev
        refine ⟨u, v, by rw [hC_eq, mul_one]; exact hsc, by rw [hA_eq, hC_eq]; ring,
          by rw [hB_eq, hC_eq]; ring⟩
      · push_neg at hp2
        by_cases hp0 : P.1 ≠ 0
        · let u := P.1 * y - x * P.2.1
          let v := P.1
          have hW : (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2) =
              (P.1 * x + (-x) * P.1, P.1 * y + (-x) * P.2.1, P.1 * 1 + (-x) * P.2.2) := by
            have h1 : W₁ = (0, 1, 0) := by simp [W₁, hp2, hp0]
            have h2 : W₂ = (0, 0, 1) := by simp [W₂, hp2, hp0]
            rw [h1, h2]
            exact Prod.ext (by dsimp only [u, v]; ring)
              (Prod.ext (by dsimp only [u, v]; ring) (by dsimp only [u, v]; rw [hp2]; ring))
          have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
          have hlc := conicProject_linComb a b c d e f P (x, y, 1) P.1 (-x) hP_zero hQ
          dsimp only at hev hlc
          rw [hW, hlc] at hev
          set sc : ℤ := -P.1 ^ 2 * ternaryQuadPolar a b c d e f P (x, y, 1)
          have hsc : sc ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp0)) hBPQ_ne
          have hA_eq : evalInt A u v = sc * x := congrArg Prod.fst hev
          have hB_eq : evalInt B u v = sc * y := congrArg (fun p => p.2.1) hev
          have hC_eq : evalInt C u v = sc * 1 := congrArg (fun p => p.2.2) hev
          refine ⟨u, v, by rw [hC_eq, mul_one]; exact hsc, by rw [hA_eq, hC_eq]; ring,
            by rw [hB_eq, hC_eq]; ring⟩
        · push_neg at hp0
          have hp1 : P.2.1 ≠ 0 := by
            intro h1; apply hP_ne; rcases P with ⟨p0, p1, p2⟩; simp_all
          let u := P.2.1 * x
          let v := P.2.1
          have hW : (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2) =
              (P.2.1 * x + (-y) * P.1, P.2.1 * y + (-y) * P.2.1, P.2.1 * 1 + (-y) * P.2.2) := by
            have h1 : W₁ = (1, 0, 0) := by simp [W₁, hp2, hp0]
            have h2 : W₂ = (0, 0, 1) := by simp [W₂, hp2, hp0]
            rw [h1, h2]
            exact Prod.ext (by dsimp only [u, v]; rw [hp0]; ring)
              (Prod.ext (by dsimp only [u, v]; ring) (by dsimp only [u, v]; rw [hp2]; ring))
          have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
          have hlc := conicProject_linComb a b c d e f P (x, y, 1) P.2.1 (-y) hP_zero hQ
          dsimp only at hev hlc
          rw [hW, hlc] at hev
          set sc : ℤ := -P.2.1 ^ 2 * ternaryQuadPolar a b c d e f P (x, y, 1)
          have hsc : sc ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp1)) hBPQ_ne
          have hA_eq : evalInt A u v = sc * x := congrArg Prod.fst hev
          have hB_eq : evalInt B u v = sc * y := congrArg (fun p => p.2.1) hev
          have hC_eq : evalInt C u v = sc * 1 := congrArg (fun p => p.2.2) hev
          refine ⟨u, v, by rw [hC_eq, mul_one]; exact hsc, by rw [hA_eq, hC_eq]; ring,
            by rw [hB_eq, hC_eq]; ring⟩
  -- Step 5: Extract coefficients of `C(U, V) = α U² + β U V + γ V²`, non-constancy, and size bounds
  have hC_nz : ∃ u₀ v₀ : ℤ, evalInt C u₀ v₀ ≠ 0 := by
    obtain ⟨u₀, v₀, hC0, _, _⟩ := hcover x₀ y₀ hxy0
    exact ⟨u₀, v₀, hC0⟩
  have hnonconst := conicProject_nonconst hdet hP_zero hbasis hC_nz
  set M : ℕ := 36 * H * (5 * H + 1) ^ 2
  have hABC_bnd := maxCoeff2_conicProjectPolys_le a b c d e f P W₁ W₂ hW1_sup hW2_sup
  have hA_bnd : maxCoeff2 A ≤ M := le_trans hABC_bnd.1 (Nat.mul_le_mul_left _ hP_sup)
  have hB_bnd : maxCoeff2 B ≤ M := le_trans hABC_bnd.2.1 (Nat.mul_le_mul_left _ hP_sup)
  have hC_bnd : maxCoeff2 C ≤ M := le_trans hABC_bnd.2.2 (Nat.mul_le_mul_left _ hP_sup)
  have hM_size : M.size ≤ 3 * (maxCoeff2 g).size + 15 := by
    set S := (maxCoeff2 g).size
    have hH_size : H.size ≤ S := Nat.size_le_size hH_le
    have h5H1 : (5 * H + 1).size ≤ S + 4 := by
      have h5H : (5 * H).size ≤ 3 + S := by
        have := nat_size_mul_le 5 H
        have h5 : (5 : ℕ).size = 3 := by decide
        omega
      have := nat_size_add_le (5 * H) 1
      have h1 : (1 : ℕ).size = 1 := by decide
      omega
    have hsq : ((5 * H + 1) ^ 2).size ≤ 2 * S + 9 := by
      have := nat_size_pow_le (5 * H + 1) 2
      omega
    have h36H : (36 * H).size ≤ 6 + S := by
      have := nat_size_mul_le 36 H
      have h36 : (36 : ℕ).size = 6 := by decide
      omega
    have hMmul : (36 * H * (5 * H + 1) ^ 2).size ≤ (36 * H).size + ((5 * H + 1) ^ 2).size :=
      nat_size_mul_le (36 * H) ((5 * H + 1) ^ 2)
    change (36 * H * (5 * H + 1) ^ 2).size ≤ 3 * S + 15
    omega
  set α := (conicProject a b c d e f P W₁).2.2
  set γ := (conicProject a b c d e f P W₂).2.2
  set β := ternaryQuadPolar a b c d e f W₁ W₂ * P.2.2 -
           ternaryQuadPolar a b c d e f P W₁ * W₂.2.2 -
           ternaryQuadPolar a b c d e f P W₂ * W₁.2.2
  have hC_eq : ∀ u v : ℤ, evalInt C u v = α * u ^ 2 + β * u * v + γ * v ^ 2 :=
    evalInt_homogQuadPoly α β γ
  have hα_le : α.natAbs ≤ M := by
    have : α = C.coeff (monomialExp 2 0) := (coeff_homogQuadPoly_20 α β γ).symm
    rw [this]; exact le_trans (natAbs_coeff_le_maxCoeff2 C _) hC_bnd
  have hβ_le : β.natAbs ≤ M := by
    have : β = C.coeff (monomialExp 1 1) := (coeff_homogQuadPoly_11 α β γ).symm
    rw [this]; exact le_trans (natAbs_coeff_le_maxCoeff2 C _) hC_bnd
  have hγ_le : γ.natAbs ≤ M := by
    have : γ = C.coeff (monomialExp 0 2) := (coeff_homogQuadPoly_02 α β γ).symm
    rw [this]; exact le_trans (natAbs_coeff_le_maxCoeff2 C _) hC_bnd
  have hnoBase_int : ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → evalInt C u v = 0 →
      evalInt A u v ≠ 0 ∨ evalInt B u v ≠ 0 := by
    intro u v huv hCv
    have hnz := conicProject_ne_zero_over_domain hdet hP_zero hbasis huv
    have hev := evalInt_conicProjectPolys a b c d e f P W₁ W₂ u v
    have h1 : evalInt A u v = (conicProject a b c d e f P
        (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)).1 :=
      congrArg Prod.fst hev
    have h2 : evalInt B u v = (conicProject a b c d e f P
        (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)).2.1 :=
      congrArg (fun p => p.2.1) hev
    have h3 : evalInt C u v = (conicProject a b c d e f P
        (u * W₁.1 + v * W₂.1, u * W₁.2.1 + v * W₂.2.1, u * W₁.2.2 + v * W₂.2.2)).2.2 :=
      congrArg (fun p => p.2.2) hev
    unfold conicProject at h1 h2 h3
    dsimp only at h1 h2 h3
    simp only [ternaryQuadR_int, ternaryQuadPolarR_int] at hnz
    rcases hnz with h | h | h
    · exact Or.inl (by rw [h1]; exact h)
    · exact Or.inr (by rw [h2]; exact h)
    · exact absurd (by rw [← h3]; exact hCv) h
  -- Step 6: Classify `C(U, V) = α U² + β U V + γ V²` by discriminant `Δ = β² - 4 α γ`
  set Δ : ℤ := β ^ 2 - 4 * α * γ
  have hΔ_le : Δ.natAbs ≤ 5 * M ^ 2 := by
    have t1 := Int.natAbs_sub_le (β ^ 2) (4 * α * γ)
    have t2 : (β ^ 2).natAbs ≤ M ^ 2 := by
      rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hβ_le 2
    have t3 : (4 * α * γ).natAbs ≤ 4 * M ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have h4 : (4 : ℤ).natAbs = 4 := by decide
      rw [h4]
      calc 4 * α.natAbs * γ.natAbs ≤ 4 * M * M :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hα_le) hγ_le
        _ = 4 * M ^ 2 := by ring
    omega
  by_cases hΔsq : IsSquare Δ
  · rcases hΔsq with ⟨δ, hδ⟩
    have hδ_le : δ.natAbs ≤ 3 * M := by
      have hsq : δ.natAbs ^ 2 ≤ (3 * M) ^ 2 := by
        have h1 : δ.natAbs ^ 2 = Δ.natAbs := by rw [hδ, Int.natAbs_mul]; ring
        nlinarith
      nlinarith
    by_cases hδ0 : δ = 0
    · -- **Case 1: `Δ = 0` → `singleLinear`**
      have hΔ0 : Δ = 0 := by rw [hδ, hδ0]; ring
      by_cases hα0 : α = 0
      · -- Case 1a: `α = 0, β = 0, γ ≠ 0`, `C(U, V) = γ * (0 * U + 1 * V)²`
        have hβ0 : β = 0 := by
          have : β ^ 2 = 0 := by simp only [Δ, hα0] at hΔ0; linarith
          exact sq_eq_zero_iff.mp this
        have hγ0 : γ ≠ 0 := by
          intro h0; rcases hC_nz with ⟨u₀, v₀, hu₀⟩
          rw [hC_eq, hα0, hβ0, h0] at hu₀; exact hu₀ (by ring)
        have hC_sl : ∀ u v : ℤ, evalInt C u v = γ * (0 * u + 1 * v) ^ 2 := by
          intro u v; rw [hC_eq, hα0, hβ0]; ring
        have hnb : evalInt A 1 (-0) ≠ 0 ∨ evalInt B 1 (-0) ≠ 0 :=
          hnoBase_int 1 0 (Or.inl one_ne_zero) (by rw [hC_sl]; ring)
        have hnc : ∃ u₁ v₁ u₂ v₂ : ℤ,
            0 * u₁ + 1 * v₁ ≠ 0 ∧ 0 * u₂ + 1 * v₂ ≠ 0 ∧
            (evalInt A u₁ v₁ * (0 * u₂ + 1 * v₂) ^ 2 ≠ evalInt A u₂ v₂ * (0 * u₁ + 1 * v₁) ^ 2 ∨
             evalInt B u₁ v₁ * (0 * u₂ + 1 * v₂) ^ 2 ≠ evalInt B u₂ v₂ * (0 * u₁ + 1 * v₁) ^ 2) := by
          rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hc1, hc2, hne⟩
          change evalInt C u₁ v₁ ≠ 0 at hc1
          change evalInt C u₂ v₂ ≠ 0 at hc2
          change evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
                 evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁ at hne
          simp only [hC_sl] at hc1 hc2 hne
          refine ⟨u₁, v₁, u₂, v₂, by intro h; exact hc1 (by rw [h]; ring),
            by intro h; exact hc2 (by rw [h]; ring), ?_⟩
          rcases hne with hneA | hneB
          · left; intro heq; apply hneA; linear_combination γ * heq
          · right; intro heq; apply hneB; linear_combination γ * heq
        let cp := canonicalParam_of_singleLinearForm (by norm_num) hA_hom hB_hom hC_hom hon
          hγ0 (Or.inr one_ne_zero) hC_sl hnb hnc
        refine ⟨cp, ?_, ?_⟩
        · have hA'_sz : (maxCoeff2 cp.A).size ≤ M.size + 9 := by
            have := size_maxCoeff2_linSubst_quad_le hA_hom 1 0 (-0) 1
            have h1 : (maxCoeff2 A).size ≤ M.size := Nat.size_le_size hA_bnd
            have h2 : ((1 : ℤ).natAbs + (0 : ℤ).natAbs + (-0 : ℤ).natAbs + (1 : ℤ).natAbs + 1).size = 2 := by decide
            change (maxCoeff2 (linSubst 1 0 (-0) 1 A)).size ≤ M.size + 9
            omega
          have hB'_sz : (maxCoeff2 cp.B).size ≤ M.size + 9 := by
            have := size_maxCoeff2_linSubst_quad_le hB_hom 1 0 (-0) 1
            have h1 : (maxCoeff2 B).size ≤ M.size := Nat.size_le_size hB_bnd
            have h2 : ((1 : ℤ).natAbs + (0 : ℤ).natAbs + (-0 : ℤ).natAbs + (1 : ℤ).natAbs + 1).size = 2 := by decide
            change (maxCoeff2 (linSubst 1 0 (-0) 1 B)).size ≤ M.size + 9
            omega
          have hc_sz : (γ * ((0 : ℤ) ^ 2 + 1 ^ 2) ^ 2).natAbs.size ≤ M.size := by
            have : γ * ((0 : ℤ) ^ 2 + 1 ^ 2) ^ 2 = γ := by ring
            rw [this]; exact Nat.size_le_size hγ_le
          have hK_sz : (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size ≤
              M.size + 9 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hA_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hB_hom _ _ _ _))) hB'_sz
          have hbit : cp.bitSize = 2 + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
              ((γ * ((0 : ℤ) ^ 2 + 1 ^ 2) ^ 2).natAbs.size +
                (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size + 1) + 1 := rfl
          rw [hbit]; omega
        · intro x y hxy
          obtain ⟨u, v, hCv, hAx, hBy⟩ := hcover x y hxy
          exact cover_of_linSubst_quad hA_hom hB_hom hC_hom (p := 1) (q := 0) (r := -0) (s := 1)
            (by norm_num) hCv hAx hBy
      · -- Case 1b: `α ≠ 0, Δ = 0`: scale `(A, B, C)` by `4 * α` so `C₁ = 1 * (2 α U + β V)²`
        set s : ℤ := 4 * α
        have hs0 : s ≠ 0 := mul_ne_zero (by norm_num) hα0
        let A₁ : IntBivPoly := MvPolynomial.C s * A
        let B₁ : IntBivPoly := MvPolynomial.C s * B
        let C₁ : IntBivPoly := MvPolynomial.C s * C
        have hA₁_hom : A₁.IsHomogeneous 2 := by
          simpa [A₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hA_hom
        have hB₁_hom : B₁.IsHomogeneous 2 := by
          simpa [B₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hB_hom
        have hC₁_hom : C₁.IsHomogeneous 2 := by
          simpa [C₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hC_hom
        have hevA₁ : ∀ u v, evalInt A₁ u v = s * evalInt A u v := fun u v => by
          simp [A₁, evalInt]
        have hevB₁ : ∀ u v, evalInt B₁ u v = s * evalInt B u v := fun u v => by
          simp [B₁, evalInt]
        have hevC₁ : ∀ u v, evalInt C₁ u v = s * evalInt C u v := fun u v => by
          simp [C₁, evalInt]
        have hon₁ : ∀ u v : ℤ, evalInt C₁ u v ≠ 0 → evalInt C₁ u v ∣ evalInt A₁ u v →
            evalInt C₁ u v ∣ evalInt B₁ u v →
            evalInt g (evalInt A₁ u v / evalInt C₁ u v) (evalInt B₁ u v / evalInt C₁ u v) = 0 := by
          intro u v hCv1 hdivA1 hdivB1
          simp only [hevA₁, hevB₁, hevC₁] at hCv1 hdivA1 hdivB1 ⊢
          have hCv : evalInt C u v ≠ 0 := (mul_ne_zero_iff.mp hCv1).2
          have hdivA : evalInt C u v ∣ evalInt A u v := (mul_dvd_mul_iff_left hs0).mp hdivA1
          have hdivB : evalInt C u v ∣ evalInt B u v := (mul_dvd_mul_iff_left hs0).mp hdivB1
          obtain ⟨qx, hqx⟩ := hdivA
          obtain ⟨qy, hqy⟩ := hdivB
          have h1 : s * evalInt A u v / (s * evalInt C u v) = evalInt A u v / evalInt C u v := by
            rw [hqx, show s * (evalInt C u v * qx) = (s * evalInt C u v) * qx by ring,
                Int.mul_ediv_cancel_left _ (mul_ne_zero hs0 hCv), Int.mul_ediv_cancel_left _ hCv]
          have h2 : s * evalInt B u v / (s * evalInt C u v) = evalInt B u v / evalInt C u v := by
            rw [hqy, show s * (evalInt C u v * qy) = (s * evalInt C u v) * qy by ring,
                Int.mul_ediv_cancel_left _ (mul_ne_zero hs0 hCv), Int.mul_ediv_cancel_left _ hCv]
          rw [h1, h2]
          exact hon u v hCv ⟨qx, hqx⟩ ⟨qy, hqy⟩
        have hC₁_sl : ∀ u v : ℤ, evalInt C₁ u v = 1 * ((2 * α) * u + β * v) ^ 2 := by
          intro u v
          rw [hevC₁, hC_eq]
          have : 4 * α * γ = β ^ 2 := by simp only [Δ] at hΔ0; linarith
          dsimp only [s]; linear_combination v ^ 2 * this
        have hnb₁ : evalInt A₁ β (-(2 * α)) ≠ 0 ∨ evalInt B₁ β (-(2 * α)) ≠ 0 := by
          rw [hevA₁, hevB₁]
          have h0 : evalInt C β (-(2 * α)) = 0 := by
            have := hC₁_sl β (-(2 * α))
            rw [hevC₁] at this
            exact (mul_eq_zero.mp (by linear_combination this)).resolve_left hs0
          rcases hnoBase_int β (-(2 * α)) (Or.inr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hα0))) h0 with h | h
          · exact Or.inl (mul_ne_zero hs0 h)
          · exact Or.inr (mul_ne_zero hs0 h)
        have hnc₁ : ∃ u₁ v₁ u₂ v₂ : ℤ,
            (2 * α) * u₁ + β * v₁ ≠ 0 ∧ (2 * α) * u₂ + β * v₂ ≠ 0 ∧
            (evalInt A₁ u₁ v₁ * ((2 * α) * u₂ + β * v₂) ^ 2 ≠ evalInt A₁ u₂ v₂ * ((2 * α) * u₁ + β * v₁) ^ 2 ∨
             evalInt B₁ u₁ v₁ * ((2 * α) * u₂ + β * v₂) ^ 2 ≠ evalInt B₁ u₂ v₂ * ((2 * α) * u₁ + β * v₁) ^ 2) := by
          rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hc1, hc2, hne⟩
          have h1 : (2 * α) * u₁ + β * v₁ ≠ 0 := by
            intro h; have := hC₁_sl u₁ v₁; rw [hevC₁, h] at this
            exact mul_ne_zero hs0 hc1 (by linear_combination this)
          have h2 : (2 * α) * u₂ + β * v₂ ≠ 0 := by
            intro h; have := hC₁_sl u₂ v₂; rw [hevC₁, h] at this
            exact mul_ne_zero hs0 hc2 (by linear_combination this)
          refine ⟨u₁, v₁, u₂, v₂, h1, h2, ?_⟩
          have hc1' : s * evalInt C u₁ v₁ = ((2 * α) * u₁ + β * v₁) ^ 2 := by
            have := hC₁_sl u₁ v₁; rw [hevC₁] at this; linarith
          have hc2' : s * evalInt C u₂ v₂ = ((2 * α) * u₂ + β * v₂) ^ 2 := by
            have := hC₁_sl u₂ v₂; rw [hevC₁] at this; linarith
          rcases hne with hneA | hneB
          · left; intro heq; apply hneA
            rw [hevA₁, hevA₁, ← hc1', ← hc2'] at heq
            have : s ^ 2 * (evalInt A u₁ v₁ * evalInt C u₂ v₂ - evalInt A u₂ v₂ * evalInt C u₁ v₁) = 0 := by
              linear_combination heq
            have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hs0)
            linarith
          · right; intro heq; apply hneB
            rw [hevB₁, hevB₁, ← hc1', ← hc2'] at heq
            have : s ^ 2 * (evalInt B u₁ v₁ * evalInt C u₂ v₂ - evalInt B u₂ v₂ * evalInt C u₁ v₁) = 0 := by
              linear_combination heq
            have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hs0)
            linarith
        let cp := canonicalParam_of_singleLinearForm (by norm_num) hA₁_hom hB₁_hom hC₁_hom hon₁
          one_ne_zero (Or.inl (mul_ne_zero (by norm_num) hα0)) hC₁_sl hnb₁ hnc₁
        refine ⟨cp, ?_, ?_⟩
        · have hs_le : s.natAbs ≤ 4 * M := by
            dsimp only [s]; rw [Int.natAbs_mul]; have h4 : (4 : ℤ).natAbs = 4 := by decide
            rw [h4]; omega
          have hA₁_sz : (maxCoeff2 A₁).size ≤ 2 * M.size + 5 := by
            have hle : maxCoeff2 A₁ ≤ 4 * M * M :=
              le_trans (maxCoeff2_C_mul_le s A) (Nat.mul_le_mul hs_le hA_bnd)
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_mul_le (4 * M) M
            have h3 := nat_size_mul_le 4 M
            have h4 : (4 : ℕ).size = 3 := by decide
            omega
          have hB₁_sz : (maxCoeff2 B₁).size ≤ 2 * M.size + 5 := by
            have hle : maxCoeff2 B₁ ≤ 4 * M * M :=
              le_trans (maxCoeff2_C_mul_le s B) (Nat.mul_le_mul hs_le hB_bnd)
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_mul_le (4 * M) M
            have h3 := nat_size_mul_le 4 M
            have h4 : (4 : ℕ).size = 3 := by decide
            omega
          have hsum_sz : (β.natAbs + (2 * α).natAbs + (-(2 * α)).natAbs + β.natAbs + 1).size ≤ M.size + 4 := by
            have hle : β.natAbs + (2 * α).natAbs + (-(2 * α)).natAbs + β.natAbs + 1 ≤ 6 * M + 1 := by
              rw [Int.natAbs_neg, Int.natAbs_mul]; have h2 : (2 : ℤ).natAbs = 2 := by decide
              rw [h2]; omega
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_add_le (6 * M) 1
            have h3 := nat_size_mul_le 6 M
            have h6 : (6 : ℕ).size = 3 := by decide
            have h1s : (1 : ℕ).size = 1 := by decide
            omega
          have hA'_sz : (maxCoeff2 cp.A).size ≤ 4 * M.size + 18 := by
            have := size_maxCoeff2_linSubst_quad_le hA₁_hom β (2 * α) (-(2 * α)) β
            change (maxCoeff2 (linSubst β (2 * α) (-(2 * α)) β A₁)).size ≤ 4 * M.size + 18
            omega
          have hB'_sz : (maxCoeff2 cp.B).size ≤ 4 * M.size + 18 := by
            have := size_maxCoeff2_linSubst_quad_le hB₁_hom β (2 * α) (-(2 * α)) β
            change (maxCoeff2 (linSubst β (2 * α) (-(2 * α)) β B₁)).size ≤ 4 * M.size + 18
            omega
          have hc_sz : (1 * ((2 * α) ^ 2 + β ^ 2) ^ 2).natAbs.size ≤ 4 * M.size + 15 := by
            have hbase : ((2 * α) ^ 2 + β ^ 2).natAbs ≤ 5 * M ^ 2 := by
              have t1 := Int.natAbs_add_le ((2 * α) ^ 2) (β ^ 2)
              have t2 : ((2 * α) ^ 2).natAbs ≤ 4 * M ^ 2 := by
                rw [Int.natAbs_pow, Int.natAbs_mul]
                have h2 : (2 : ℤ).natAbs = 2 := by decide
                rw [h2]; calc (2 * α.natAbs) ^ 2 = 4 * α.natAbs ^ 2 := by ring
                  _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hα_le 2)
              have t3 : (β ^ 2).natAbs ≤ M ^ 2 := by
                rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hβ_le 2
              omega
            have hle : (1 * ((2 * α) ^ 2 + β ^ 2) ^ 2).natAbs ≤ (5 * M ^ 2) ^ 2 := by
              rw [one_mul, Int.natAbs_pow]; exact Nat.pow_le_pow_left hbase 2
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_pow_le (5 * M ^ 2) 2
            have h3 := nat_size_mul_le 5 (M ^ 2)
            have h4 := nat_size_pow_le M 2
            have h5 : (5 : ℕ).size = 3 := by decide
            omega
          have hK_sz : (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size ≤
              4 * M.size + 18 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hA₁_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hB₁_hom _ _ _ _))) hB'_sz
          have hbit : cp.bitSize = 2 + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
              ((1 * ((2 * α) ^ 2 + β ^ 2) ^ 2).natAbs.size +
                (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size + 1) + 1 := rfl
          rw [hbit]; omega
        · intro x y hxy
          obtain ⟨u, v, hCv, hAx, hBy⟩ := hcover x y hxy
          have hdet_sub : β * β - (2 * α) * (-(2 * α)) ≠ 0 := by
            have : 0 < (2 * α) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hα0)
            nlinarith [sq_nonneg β]
          exact cover_of_linSubst_quad hA₁_hom hB₁_hom hC₁_hom hdet_sub
            (by rw [hevC₁]; exact mul_ne_zero hs0 hCv)
            (by rw [hevA₁, hevC₁, hAx]; ring)
            (by rw [hevB₁, hevC₁, hBy]; ring)
    · -- **Case 2: `Δ = δ² ≠ 0` → `splitLinear`**
      by_cases hα0 : α = 0
      · -- Case 2a: `α = 0, β ≠ 0`: `C(U, V) = 1 * (0 * U + 1 * V)^1 * (β * U + γ * V)^1`
        have hβ0 : β ≠ 0 := by
          intro h0; apply hδ0
          have : δ * δ = 0 := by rw [← hδ]; simp [Δ, hα0, h0]
          exact mul_self_eq_zero.mp this
        have hC_sp : ∀ u v : ℤ, evalInt C u v = 1 * (0 * u + 1 * v) ^ 1 * (β * u + γ * v) ^ 1 := by
          intro u v; rw [hC_eq, hα0]; ring
        have hΔlin : (0 : ℤ) * γ - β * 1 ≠ 0 := by
          have : (0 : ℤ) * γ - β * 1 = -β := by ring
          rw [this]; exact neg_ne_zero.mpr hβ0
        have hnb1 : evalInt A (-1) 0 ≠ 0 ∨ evalInt B (-1) 0 ≠ 0 :=
          hnoBase_int (-1) 0 (Or.inl (by norm_num)) (by rw [hC_sp]; ring)
        have hnb2 : evalInt A γ (-β) ≠ 0 ∨ evalInt B γ (-β) ≠ 0 :=
          hnoBase_int γ (-β) (Or.inr (neg_ne_zero.mpr hβ0)) (by rw [hC_sp]; ring)
        let cp := canonicalParam_of_splitLinearForm (by norm_num) (by norm_num) (by norm_num) rfl
          hA_hom hB_hom hC_hom hon one_ne_zero hΔlin hC_sp hnb1 hnb2
        refine ⟨cp, ?_, ?_⟩
        · have hsum_sz : (γ.natAbs + (-1 : ℤ).natAbs + (-β).natAbs + (0 : ℤ).natAbs + 1).size ≤ M.size + 3 := by
            have hle : γ.natAbs + (-1 : ℤ).natAbs + (-β).natAbs + (0 : ℤ).natAbs + 1 ≤ 2 * M + 2 := by
              rw [Int.natAbs_neg, Int.natAbs_neg]
              have h1 : (1 : ℤ).natAbs = 1 := by decide
              have h0 : (0 : ℤ).natAbs = 0 := by decide
              rw [h1, h0]; omega
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_add_le (2 * M) 2
            have h3 := nat_size_mul_le 2 M
            have h2s : (2 : ℕ).size = 2 := by decide
            omega
          have hA'_sz : (maxCoeff2 cp.A).size ≤ 3 * M.size + 11 := by
            have := size_maxCoeff2_linSubst_quad_le hA_hom γ (-1) (-β) 0
            have h1 : (maxCoeff2 A).size ≤ M.size := Nat.size_le_size hA_bnd
            change (maxCoeff2 (linSubst γ (-1) (-β) 0 A)).size ≤ 3 * M.size + 11
            omega
          have hB'_sz : (maxCoeff2 cp.B).size ≤ 3 * M.size + 11 := by
            have := size_maxCoeff2_linSubst_quad_le hB_hom γ (-1) (-β) 0
            have h1 : (maxCoeff2 B).size ≤ M.size := Nat.size_le_size hB_bnd
            change (maxCoeff2 (linSubst γ (-1) (-β) 0 B)).size ≤ 3 * M.size + 11
            omega
          have hc_sz : (1 * ((0 : ℤ) * γ - β * 1) ^ 2).natAbs.size ≤ 2 * M.size + 1 := by
            have : (1 * ((0 : ℤ) * γ - β * 1) ^ 2).natAbs = β.natAbs ^ 2 := by
              have : (1 : ℤ) * ((0 : ℤ) * γ - β * 1) ^ 2 = β ^ 2 := by ring
              rw [this, Int.natAbs_pow]
            rw [this]
            exact le_trans (nat_size_pow_le β.natAbs 2) (by have := Nat.size_le_size hβ_le; omega)
          have hKu_sz : (if evalInt cp.A 0 1 ≠ 0 then evalInt cp.A 0 1 else evalInt cp.B 0 1).natAbs.size ≤
              3 * M.size + 11 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_01_le_maxCoeff2 (isHomogeneous_linSubst hA_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_01_le_maxCoeff2 (isHomogeneous_linSubst hB_hom _ _ _ _))) hB'_sz
          have hKv_sz : (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size ≤
              3 * M.size + 11 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hA_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hB_hom _ _ _ _))) hB'_sz
          have hbit : cp.bitSize = 2 + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
              (1 + 1 + (1 * ((0 : ℤ) * γ - β * 1) ^ 2).natAbs.size +
                (if evalInt cp.A 0 1 ≠ 0 then evalInt cp.A 0 1 else evalInt cp.B 0 1).natAbs.size +
                (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size + 1) + 1 := rfl
          rw [hbit]; omega
        · intro x y hxy
          obtain ⟨u, v, hCv, hAx, hBy⟩ := hcover x y hxy
          have hdet_sub : γ * 0 - (-1) * (-β) ≠ 0 := by
            have : γ * 0 - (-1) * (-β) = -β := by ring
            rw [this]; exact neg_ne_zero.mpr hβ0
          exact cover_of_linSubst_quad hA_hom hB_hom hC_hom hdet_sub hCv hAx hBy
      · -- Case 2b: `α ≠ 0, Δ = δ² ≠ 0`: scale by `4 * α`, `C₁ = 1 * (2α U + (β+δ) V)(2α U + (β-δ) V)`
        set s : ℤ := 4 * α
        have hs0 : s ≠ 0 := mul_ne_zero (by norm_num) hα0
        let A₁ : IntBivPoly := MvPolynomial.C s * A
        let B₁ : IntBivPoly := MvPolynomial.C s * B
        let C₁ : IntBivPoly := MvPolynomial.C s * C
        have hA₁_hom : A₁.IsHomogeneous 2 := by
          simpa [A₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hA_hom
        have hB₁_hom : B₁.IsHomogeneous 2 := by
          simpa [B₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hB_hom
        have hC₁_hom : C₁.IsHomogeneous 2 := by
          simpa [C₁] using (MvPolynomial.isHomogeneous_C (Fin 2) s).mul hC_hom
        have hevA₁ : ∀ u v, evalInt A₁ u v = s * evalInt A u v := fun u v => by simp [A₁, evalInt]
        have hevB₁ : ∀ u v, evalInt B₁ u v = s * evalInt B u v := fun u v => by simp [B₁, evalInt]
        have hevC₁ : ∀ u v, evalInt C₁ u v = s * evalInt C u v := fun u v => by simp [C₁, evalInt]
        have hon₁ : ∀ u v : ℤ, evalInt C₁ u v ≠ 0 → evalInt C₁ u v ∣ evalInt A₁ u v →
            evalInt C₁ u v ∣ evalInt B₁ u v →
            evalInt g (evalInt A₁ u v / evalInt C₁ u v) (evalInt B₁ u v / evalInt C₁ u v) = 0 := by
          intro u v hCv1 hdivA1 hdivB1
          simp only [hevA₁, hevB₁, hevC₁] at hCv1 hdivA1 hdivB1 ⊢
          have hCv : evalInt C u v ≠ 0 := (mul_ne_zero_iff.mp hCv1).2
          have hdivA : evalInt C u v ∣ evalInt A u v := (mul_dvd_mul_iff_left hs0).mp hdivA1
          have hdivB : evalInt C u v ∣ evalInt B u v := (mul_dvd_mul_iff_left hs0).mp hdivB1
          obtain ⟨qx, hqx⟩ := hdivA
          obtain ⟨qy, hqy⟩ := hdivB
          have h1 : s * evalInt A u v / (s * evalInt C u v) = evalInt A u v / evalInt C u v := by
            rw [hqx, show s * (evalInt C u v * qx) = (s * evalInt C u v) * qx by ring,
                Int.mul_ediv_cancel_left _ (mul_ne_zero hs0 hCv), Int.mul_ediv_cancel_left _ hCv]
          have h2 : s * evalInt B u v / (s * evalInt C u v) = evalInt B u v / evalInt C u v := by
            rw [hqy, show s * (evalInt C u v * qy) = (s * evalInt C u v) * qy by ring,
                Int.mul_ediv_cancel_left _ (mul_ne_zero hs0 hCv), Int.mul_ediv_cancel_left _ hCv]
          rw [h1, h2]
          exact hon u v hCv ⟨qx, hqx⟩ ⟨qy, hqy⟩
        have hC₁_sp : ∀ u v : ℤ, evalInt C₁ u v =
            1 * ((2 * α) * u + (β + δ) * v) ^ 1 * ((2 * α) * u + (β - δ) * v) ^ 1 := by
          intro u v
          rw [hevC₁, hC_eq]
          have hδsq : δ * δ = β ^ 2 - 4 * α * γ := hδ.symm
          dsimp only [s]; linear_combination v ^ 2 * hδsq
        have hΔlin : (2 * α) * (β - δ) - (2 * α) * (β + δ) ≠ 0 := by
          have : (2 * α) * (β - δ) - (2 * α) * (β + δ) = -4 * α * δ := by ring
          rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) hα0) hδ0
        have hnb1 : evalInt A₁ (-(β + δ)) (2 * α) ≠ 0 ∨ evalInt B₁ (-(β + δ)) (2 * α) ≠ 0 := by
          rw [hevA₁, hevB₁]
          have h0 : evalInt C (-(β + δ)) (2 * α) = 0 := by
            have := hC₁_sp (-(β + δ)) (2 * α); rw [hevC₁] at this
            exact (mul_eq_zero.mp (by linear_combination this)).resolve_left hs0
          rcases hnoBase_int (-(β + δ)) (2 * α) (Or.inr (mul_ne_zero (by norm_num) hα0)) h0 with h | h
          · exact Or.inl (mul_ne_zero hs0 h)
          · exact Or.inr (mul_ne_zero hs0 h)
        have hnb2 : evalInt A₁ (β - δ) (-(2 * α)) ≠ 0 ∨ evalInt B₁ (β - δ) (-(2 * α)) ≠ 0 := by
          rw [hevA₁, hevB₁]
          have h0 : evalInt C (β - δ) (-(2 * α)) = 0 := by
            have := hC₁_sp (β - δ) (-(2 * α)); rw [hevC₁] at this
            exact (mul_eq_zero.mp (by linear_combination this)).resolve_left hs0
          rcases hnoBase_int (β - δ) (-(2 * α)) (Or.inr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hα0))) h0 with h | h
          · exact Or.inl (mul_ne_zero hs0 h)
          · exact Or.inr (mul_ne_zero hs0 h)
        let cp := canonicalParam_of_splitLinearForm (by norm_num) (by norm_num) (by norm_num) rfl
          hA₁_hom hB₁_hom hC₁_hom hon₁ one_ne_zero hΔlin hC₁_sp hnb1 hnb2
        refine ⟨cp, ?_, ?_⟩
        · have hs_le : s.natAbs ≤ 4 * M := by
            dsimp only [s]; rw [Int.natAbs_mul]; have h4 : (4 : ℤ).natAbs = 4 := by decide
            rw [h4]; omega
          have hA₁_sz : (maxCoeff2 A₁).size ≤ 2 * M.size + 5 := by
            have hle : maxCoeff2 A₁ ≤ 4 * M * M :=
              le_trans (maxCoeff2_C_mul_le s A) (Nat.mul_le_mul hs_le hA_bnd)
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_mul_le (4 * M) M
            have h3 := nat_size_mul_le 4 M
            have h4 : (4 : ℕ).size = 3 := by decide
            omega
          have hB₁_sz : (maxCoeff2 B₁).size ≤ 2 * M.size + 5 := by
            have hle : maxCoeff2 B₁ ≤ 4 * M * M :=
              le_trans (maxCoeff2_C_mul_le s B) (Nat.mul_le_mul hs_le hB_bnd)
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_mul_le (4 * M) M
            have h3 := nat_size_mul_le 4 M
            have h4 : (4 : ℕ).size = 3 := by decide
            omega
          have hsum_sz : ((β - δ).natAbs + (-(β + δ)).natAbs + (-(2 * α)).natAbs + (2 * α).natAbs + 1).size ≤
              M.size + 5 := by
            have h1 : (β - δ).natAbs ≤ 4 * M := le_trans (Int.natAbs_sub_le β δ) (by omega)
            have h2 : (-(β + δ)).natAbs ≤ 4 * M := by
              rw [Int.natAbs_neg]; exact le_trans (Int.natAbs_add_le β δ) (by omega)
            have h3 : (2 * α).natAbs ≤ 2 * M := by
              rw [Int.natAbs_mul]
              have h2s : (2 : ℤ).natAbs = 2 := by decide
              rw [h2s]; omega
            have hle : (β - δ).natAbs + (-(β + δ)).natAbs + (-(2 * α)).natAbs + (2 * α).natAbs + 1 ≤ 12 * M + 1 := by
              rw [Int.natAbs_neg]; omega
            have ha := Nat.size_le_size hle
            have hb := nat_size_add_le (12 * M) 1
            have hc := nat_size_mul_le 12 M
            have h12 : (12 : ℕ).size = 4 := by decide
            have h1s : (1 : ℕ).size = 1 := by decide
            omega
          have hA'_sz : (maxCoeff2 cp.A).size ≤ 4 * M.size + 20 := by
            have := size_maxCoeff2_linSubst_quad_le hA₁_hom (β - δ) (-(β + δ)) (-(2 * α)) (2 * α)
            change (maxCoeff2 (linSubst (β - δ) (-(β + δ)) (-(2 * α)) (2 * α) A₁)).size ≤ 4 * M.size + 20
            omega
          have hB'_sz : (maxCoeff2 cp.B).size ≤ 4 * M.size + 20 := by
            have := size_maxCoeff2_linSubst_quad_le hB₁_hom (β - δ) (-(β + δ)) (-(2 * α)) (2 * α)
            change (maxCoeff2 (linSubst (β - δ) (-(β + δ)) (-(2 * α)) (2 * α) B₁)).size ≤ 4 * M.size + 20
            omega
          have hc_sz : (1 * ((2 * α) * (β - δ) - (2 * α) * (β + δ)) ^ 2).natAbs.size ≤ 4 * M.size + 11 := by
            have heq : (1 : ℤ) * ((2 * α) * (β - δ) - (2 * α) * (β + δ)) ^ 2 = (4 * α * δ) ^ 2 := by ring
            rw [heq, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul]
            have h4 : (4 : ℤ).natAbs = 4 := by decide
            rw [h4]
            have hle : (4 * α.natAbs * δ.natAbs) ^ 2 ≤ (12 * M ^ 2) ^ 2 := by
              apply Nat.pow_le_pow_left
              calc 4 * α.natAbs * δ.natAbs ≤ 4 * M * (3 * M) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hα_le) hδ_le
                _ = 12 * M ^ 2 := by ring
            have h1 := Nat.size_le_size hle
            have h2 := nat_size_pow_le (12 * M ^ 2) 2
            have h3 := nat_size_mul_le 12 (M ^ 2)
            have h4s := nat_size_pow_le M 2
            have h12 : (12 : ℕ).size = 4 := by decide
            omega
          have hKu_sz : (if evalInt cp.A 0 1 ≠ 0 then evalInt cp.A 0 1 else evalInt cp.B 0 1).natAbs.size ≤
              4 * M.size + 20 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_01_le_maxCoeff2 (isHomogeneous_linSubst hA₁_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_01_le_maxCoeff2 (isHomogeneous_linSubst hB₁_hom _ _ _ _))) hB'_sz
          have hKv_sz : (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size ≤
              4 * M.size + 20 := by
            split_ifs
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hA₁_hom _ _ _ _))) hA'_sz
            · exact le_trans (Nat.size_le_size (natAbs_evalInt_10_le_maxCoeff2 (isHomogeneous_linSubst hB₁_hom _ _ _ _))) hB'_sz
          have hbit : cp.bitSize = 2 + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
              (1 + 1 + (1 * ((2 * α) * (β - δ) - (2 * α) * (β + δ)) ^ 2).natAbs.size +
                (if evalInt cp.A 0 1 ≠ 0 then evalInt cp.A 0 1 else evalInt cp.B 0 1).natAbs.size +
                (if evalInt cp.A 1 0 ≠ 0 then evalInt cp.A 1 0 else evalInt cp.B 1 0).natAbs.size + 1) + 1 := rfl
          rw [hbit]; omega
        · intro x y hxy
          obtain ⟨u, v, hCv, hAx, hBy⟩ := hcover x y hxy
          have hdet_sub : (β - δ) * (2 * α) - (-(β + δ)) * (-(2 * α)) ≠ 0 := by
            have : (β - δ) * (2 * α) - (-(β + δ)) * (-(2 * α)) = -4 * α * δ := by ring
            rw [this]; exact mul_ne_zero (mul_ne_zero (by norm_num) hα0) hδ0
          exact cover_of_linSubst_quad hA₁_hom hB₁_hom hC₁_hom hdet_sub
            (by rw [hevC₁]; exact mul_ne_zero hs0 hCv)
            (by rw [hevA₁, hevC₁, hAx]; ring)
            (by rw [hevB₁, hevC₁, hBy]; ring)
  · -- **Case 3: `¬ IsSquare Δ` → `imagQuad` / `realQuad`**
    have hα0 : α ≠ 0 := by
      intro h0
      apply hΔsq
      exact ⟨β, by simp [Δ, h0, sq]⟩
    have hC_q : ∀ u v : ℤ, evalInt C u v = 1 * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ 1 := by
      intro u v; rw [hC_eq]; ring
    have hnb_q :
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * 1) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * 1) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
        (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * 1) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
         quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * 1) (β ^ 2 - 4 * α * γ) ≠ 0) := by
      by_contra h0
      push_neg at h0
      rcases h0 with ⟨⟨hAe, hAo⟩, ⟨hBe, hBo⟩⟩
      let pD : Polynomial AlgebraicNumbers := Polynomial.X ^ 2 - Polynomial.C (Δ : AlgebraicNumbers)
      have hpD_deg : pD.degree ≠ 0 := by
        have hnat : pD.natDegree = 2 := by
          have h1 : (Polynomial.X ^ 2 : Polynomial AlgebraicNumbers).natDegree = 2 := Polynomial.natDegree_X_pow 2
          have h2 : (-Polynomial.C (Δ : AlgebraicNumbers) : Polynomial AlgebraicNumbers).natDegree < 2 := by simp
          rw [show pD = Polynomial.X ^ 2 + (-Polynomial.C (Δ : AlgebraicNumbers)) by ring]
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
        intro hd0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd0)
        omega
      obtain ⟨δ₀, hδ₀_root⟩ := IsAlgClosed.exists_root pD hpD_deg
      have hδ₀_sq : δ₀ ^ 2 = (Δ : AlgebraicNumbers) := by
        have : δ₀ ^ 2 - (Δ : AlgebraicNumbers) = 0 := by simpa [pD, Polynomial.IsRoot] using hδ₀_root
        exact sub_eq_zero.mp this
      let uK : AlgebraicNumbers := ((1 : ℤ) : AlgebraicNumbers) * δ₀ + ((-β : ℤ) : AlgebraicNumbers) * 1
      let vK : AlgebraicNumbers := ((0 : ℤ) : AlgebraicNumbers) * δ₀ + ((2 * α : ℤ) : AlgebraicNumbers) * 1
      have hvK_ne : vK ≠ 0 := by
        dsimp only [vK]
        simp only [Int.cast_zero, zero_mul, zero_add, mul_one, Int.cast_mul, Int.cast_ofNat]
        exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hα0)
      have hA_zero : MvPolynomial.eval ![uK, vK] (toAlgClosure A) = 0 := by
        have h1 := eval_toAlgClosure_linSubst 1 (-β) 0 (2 * α) A δ₀ 1
        have h2 := eval_homog2_algClosed_eq_quadSum (isHomogeneous_linSubst hA_hom 1 (-β) 0 (2 * α)) Δ δ₀ hδ₀_sq
        rw [hAe, hAo] at h2
        simp only [Int.cast_zero, mul_zero, add_zero] at h2
        rw [← h1]; exact h2
      have hB_zero : MvPolynomial.eval ![uK, vK] (toAlgClosure B) = 0 := by
        have h1 := eval_toAlgClosure_linSubst 1 (-β) 0 (2 * α) B δ₀ 1
        have h2 := eval_homog2_algClosed_eq_quadSum (isHomogeneous_linSubst hB_hom 1 (-β) 0 (2 * α)) Δ δ₀ hδ₀_sq
        rw [hBe, hBo] at h2
        simp only [Int.cast_zero, mul_zero, add_zero] at h2
        rw [← h1]; exact h2
      have hC_zero : MvPolynomial.eval ![uK, vK] (toAlgClosure C) = 0 := by
        have h1 : MvPolynomial.eval ![uK, vK] (toAlgClosure C) =
            (α : AlgebraicNumbers) * uK ^ 2 + (β : AlgebraicNumbers) * uK * vK + (γ : AlgebraicNumbers) * vK ^ 2 := by
          have hCeq : C = homogQuadPoly α β γ := rfl
          rw [hCeq]
          unfold toAlgClosure homogQuadPoly varX varY
          simp only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
            MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            Int.coe_castRingHom]
        rw [h1]
        have hΔK : (Δ : AlgebraicNumbers) =
            (β : AlgebraicNumbers) ^ 2 - 4 * (α : AlgebraicNumbers) * (γ : AlgebraicNumbers) := by
          dsimp only [Δ]; push_cast; ring
        dsimp only [uK, vK]
        push_cast
        linear_combination (α : AlgebraicNumbers) * (hδ₀_sq.trans hΔK)
      have hevK := eval_toAlgClosure_conicProjectPolys a b c d e f P W₁ W₂ uK vK
      have hdetK : hessDet (a : AlgebraicNumbers) (b : AlgebraicNumbers) (c : AlgebraicNumbers)
          (d : AlgebraicNumbers) (e : AlgebraicNumbers) (f : AlgebraicNumbers) ≠ 0 := by
        have h1 : ((hessDet (R := ℤ) a b c d e f : ℤ) : AlgebraicNumbers) ≠ 0 :=
          Int.cast_ne_zero.mpr (show hessDet (R := ℤ) a b c d e f ≠ 0 from hdet)
        unfold hessDet at h1 ⊢; push_cast at h1; exact h1
      have hPK : ternaryQuadR (a : AlgebraicNumbers) (b : AlgebraicNumbers) (c : AlgebraicNumbers)
          (d : AlgebraicNumbers) (e : AlgebraicNumbers) (f : AlgebraicNumbers)
          ((P.1 : AlgebraicNumbers), (P.2.1 : AlgebraicNumbers), (P.2.2 : AlgebraicNumbers)) = 0 := by
        have h1 : (ternaryQuad a b c d e f P : AlgebraicNumbers) = 0 := by rw [hP_zero]; exact Int.cast_zero
        unfold ternaryQuad at h1; unfold ternaryQuadR; dsimp only; push_cast at h1; exact h1
      have hbasK : (P.1 : AlgebraicNumbers) * ((W₁.2.1 : AlgebraicNumbers) * (W₂.2.2 : AlgebraicNumbers) -
            (W₁.2.2 : AlgebraicNumbers) * (W₂.2.1 : AlgebraicNumbers)) -
          (P.2.1 : AlgebraicNumbers) * ((W₁.1 : AlgebraicNumbers) * (W₂.2.2 : AlgebraicNumbers) -
            (W₁.2.2 : AlgebraicNumbers) * (W₂.1 : AlgebraicNumbers)) +
          (P.2.2 : AlgebraicNumbers) * ((W₁.1 : AlgebraicNumbers) * (W₂.2.1 : AlgebraicNumbers) -
            (W₁.2.1 : AlgebraicNumbers) * (W₂.1 : AlgebraicNumbers)) ≠ 0 := by
        have hcast : (P.1 : AlgebraicNumbers) * ((W₁.2.1 : AlgebraicNumbers) * (W₂.2.2 : AlgebraicNumbers) -
              (W₁.2.2 : AlgebraicNumbers) * (W₂.2.1 : AlgebraicNumbers)) -
            (P.2.1 : AlgebraicNumbers) * ((W₁.1 : AlgebraicNumbers) * (W₂.2.2 : AlgebraicNumbers) -
              (W₁.2.2 : AlgebraicNumbers) * (W₂.1 : AlgebraicNumbers)) +
            (P.2.2 : AlgebraicNumbers) * ((W₁.1 : AlgebraicNumbers) * (W₂.2.1 : AlgebraicNumbers) -
              (W₁.2.1 : AlgebraicNumbers) * (W₂.1 : AlgebraicNumbers)) =
            ((P.1 * (W₁.2.1 * W₂.2.2 - W₁.2.2 * W₂.2.1) -
              P.2.1 * (W₁.1 * W₂.2.2 - W₁.2.2 * W₂.1) +
              P.2.2 * (W₁.1 * W₂.2.1 - W₁.2.1 * W₂.1) : ℤ) : AlgebraicNumbers) := by push_cast; ring
        rw [hcast]; exact Int.cast_ne_zero.mpr hbasis
      have hnzK := conicProject_ne_zero_over_domain
        (W₁ := ((W₁.1 : AlgebraicNumbers), (W₁.2.1 : AlgebraicNumbers), (W₁.2.2 : AlgebraicNumbers)))
        (W₂ := ((W₂.1 : AlgebraicNumbers), (W₂.2.1 : AlgebraicNumbers), (W₂.2.2 : AlgebraicNumbers)))
        (u := uK) (v := vK)
        hdetK hPK hbasK (Or.inr hvK_ne)
      rcases hevK with ⟨eA, eB, eC⟩
      rw [hA_zero] at eA; rw [hB_zero] at eB; rw [hC_zero] at eC
      rcases hnzK with h | h | h
      · exact h eA.symm
      · exact h eB.symm
      · exact h eC.symm
    have hnc_q : ∃ u₁ v₁ u₂ v₂ : ℤ,
        α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2 ≠ 0 ∧
        α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2 ≠ 0 ∧
        (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ 1 ≠
           evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ 1 ∨
         evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ 1 ≠
           evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ 1) := by
      rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hc1, hc2, hne⟩
      change evalInt C u₁ v₁ ≠ 0 at hc1
      change evalInt C u₂ v₂ ≠ 0 at hc2
      change evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
             evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁ at hne
      simp only [hC_eq] at hc1 hc2 hne
      exact ⟨u₁, v₁, u₂, v₂, hc1, hc2, by simpa only [pow_one] using hne⟩
    let cp := canonicalParam_of_quadForm (e := 1) (by norm_num) hA_hom hB_hom hC_hom hon
      one_ne_zero hα0 hΔsq hC_q hnb_q hnc_q
    have hcpA : cp.A = linSubst 1 (-β) 0 (2 * α) A := by
      simp only [cp, canonicalParam_of_quadForm]; split_ifs <;> rfl
    have hcpB : cp.B = linSubst 1 (-β) 0 (2 * α) B := by
      simp only [cp, canonicalParam_of_quadForm]; split_ifs <;> rfl
    have hcpC : cp.C = linSubst 1 (-β) 0 (2 * α) C := by
      simp only [cp, canonicalParam_of_quadForm]; split_ifs <;> rfl
    refine ⟨cp, ?_, ?_⟩
    · have hsum_sz : ((1 : ℤ).natAbs + (-β).natAbs + (0 : ℤ).natAbs + (2 * α).natAbs + 1).size ≤ M.size + 4 := by
        have hle : (1 : ℤ).natAbs + (-β).natAbs + (0 : ℤ).natAbs + (2 * α).natAbs + 1 ≤ 3 * M + 2 := by
          rw [Int.natAbs_neg, Int.natAbs_mul]
          have h1 : (1 : ℤ).natAbs = 1 := by decide
          have h0 : (0 : ℤ).natAbs = 0 := by decide
          have h2 : (2 : ℤ).natAbs = 2 := by decide
          rw [h1, h0, h2]; omega
        have ha := Nat.size_le_size hle
        have hb := nat_size_add_le (3 * M) 2
        have hc := nat_size_mul_le 3 M
        have h3 : (3 : ℕ).size = 2 := by decide
        have h2s : (2 : ℕ).size = 2 := by decide
        omega
      have hA'_sz : (maxCoeff2 cp.A).size ≤ 3 * M.size + 13 := by
        rw [hcpA]
        have := size_maxCoeff2_linSubst_quad_le hA_hom 1 (-β) 0 (2 * α)
        have h1 : (maxCoeff2 A).size ≤ M.size := Nat.size_le_size hA_bnd
        omega
      have hB'_sz : (maxCoeff2 cp.B).size ≤ 3 * M.size + 13 := by
        rw [hcpB]
        have := size_maxCoeff2_linSubst_quad_le hB_hom 1 (-β) 0 (2 * α)
        have h1 : (maxCoeff2 B).size ≤ M.size := Nat.size_le_size hB_bnd
        omega
      have hc_sz : (1 * α ^ 1).natAbs.size ≤ M.size := by
        simpa using Nat.size_le_size hα_le
      have hD_sz : Δ.natAbs.size ≤ 2 * M.size + 5 := by
        have h1 := Nat.size_le_size hΔ_le
        have h2 := nat_size_mul_le 5 (M ^ 2)
        have h3 := nat_size_pow_le M 2
        have h5 : (5 : ℕ).size = 3 := by decide
        omega
      have hnorm_sz : ∀ P' : IntBivPoly, (maxCoeff2 P').size ≤ 3 * M.size + 13 →
          (quadNormK P' 2 Δ).natAbs.size ≤ 16 * M.size + 66 := by
        intro P' hP'sz
        have hle := natAbs_quadNormK_le P' 2 Δ
        have hbase : (Δ.natAbs + 1).size ≤ 2 * M.size + 6 := by
          have ha := nat_size_add_le Δ.natAbs 1
          have h1s : (1 : ℕ).size = 1 := by decide
          omega
        have h1 := Nat.size_le_size hle
        have h2 := nat_size_mul_le (2 * (2 + 1) ^ 2 * maxCoeff2 P' ^ 2) ((Δ.natAbs + 1) ^ (2 * 2 + 1))
        have h3 := nat_size_mul_le (2 * (2 + 1) ^ 2) (maxCoeff2 P' ^ 2)
        have h4 := nat_size_pow_le (maxCoeff2 P') 2
        have h5 := nat_size_pow_le (Δ.natAbs + 1) (2 * 2 + 1)
        have h18 : (2 * (2 + 1) ^ 2 : ℕ).size = 5 := by decide
        omega
      have hK_sz : (if quadNormK cp.A 2 Δ ≠ 0 then quadNormK cp.A 2 Δ else quadNormK cp.B 2 Δ).natAbs.size ≤
          16 * M.size + 66 := by
        split_ifs
        · exact hnorm_sz cp.A hA'_sz
        · exact hnorm_sz cp.B hB'_sz
      have hbit : cp.bitSize = 2 + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
          (1 + (1 * α ^ 1).natAbs.size + Δ.natAbs.size +
            (if quadNormK cp.A 2 Δ ≠ 0 then quadNormK cp.A 2 Δ else quadNormK cp.B 2 Δ).natAbs.size + 1) + 1 := by
        rw [hcpA, hcpB]
        dsimp only [CanonicalParam.bitSize, cp, canonicalParam_of_quadForm, Δ]
        by_cases hD_neg : β ^ 2 - 4 * α * γ < 0
        · rw [dif_pos hD_neg]; simp only [CanonicalDenom.paramBitSize, mul_one, one_mul, pow_one]
        · rw [dif_neg hD_neg]; simp only [CanonicalDenom.paramBitSize, mul_one, one_mul, pow_one]
      rw [hbit]; omega
    · intro x y hxy
      obtain ⟨u, v, hCv, hAx, hBy⟩ := hcover x y hxy
      have hdet_sub : (1 : ℤ) * (2 * α) - (-β) * 0 ≠ 0 := by
        have : (1 : ℤ) * (2 * α) - (-β) * 0 = 2 * α := by ring
        rw [this]; exact mul_ne_zero (by norm_num) hα0
      rw [hcpA, hcpB, hcpC]
      exact cover_of_linSubst_quad hA_hom hB_hom hC_hom hdet_sub hCv hAx hBy

end Smale5
