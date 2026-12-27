/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ParamPolyBounds

/-! # Canonical parametrizations of nonhyperbolic curves

The three denominator forms in Section 2 enter the certificate construction through
CanonicalParam. The geometric hypothesis records the effective parametrization following
Poulakis and the qualitative finiteness condition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

/-! ### 1. Unimodular Shear `x = X + k Y, y = X + (k + 1) Y` -/

/-- Unimodular shear transformation of `g ∈ ℤ[X, Y]`:
`(shearPoly k g)(u, v) = g(u + k v, u + (k + 1) v)`. -/
def shearPoly (k : ℤ) (g : IntBivPoly) : IntBivPoly :=
  MvPolynomial.aeval ![varX + MvPolynomial.C k * varY, varX + MvPolynomial.C (k + 1) * varY] g

/-- The unimodular shear bijection `(u, v) ↦ (u + k v, u + (k + 1) v)` on `ℤ × ℤ`
with determinant `1` and inverse `(x, y) ↦ ((k + 1) x - k y, y - x)`. -/
def shearEquiv (k : ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 + k * p.2, p.1 + (k + 1) * p.2)
  invFun q := ((k + 1) * q.1 - k * q.2, q.2 - q.1)
  left_inv p := by ext <;> dsimp only <;> ring
  right_inv q := by ext <;> dsimp only <;> ring

theorem evalInt_shearPoly (k : ℤ) (g : IntBivPoly) (u v : ℤ) :
    evalInt (shearPoly k g) u v = evalInt g (u + k * v) (u + (k + 1) * v) := by
  unfold evalInt shearPoly
  have hhom :
      (MvPolynomial.eval ![u, v]).comp
        (MvPolynomial.aeval ![varX + MvPolynomial.C k * varY,
          varX + MvPolynomial.C (k + 1) * varY]).toRingHom =
      MvPolynomial.eval ![u + k * v, u + (k + 1) * v] := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; fin_cases i <;> simp [varX, varY]
  exact RingHom.congr_fun hhom g

theorem intZeros_shearPoly_iff (k : ℤ) (g : IntBivPoly) (p : ℤ × ℤ) :
    p ∈ IntZeros (shearPoly k g) ↔ shearEquiv k p ∈ IntZeros g := by
  simp only [IntZeros, Set.mem_ofPred_eq, shearEquiv, Equiv.coe_fn_mk, evalInt_shearPoly]

theorem hasIntZero_shearPoly_iff (k : ℤ) (g : IntBivPoly) :
    HasIntZero (shearPoly k g) ↔ HasIntZero g := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨shearEquiv k p, (intZeros_shearPoly_iff k g p).mp hp⟩
  · rintro ⟨q, hq⟩
    refine ⟨(shearEquiv k).symm q, (intZeros_shearPoly_iff k g _).mpr ?_⟩
    simpa using hq

theorem hasInfinitelyManyIntZeros_shearPoly_iff (k : ℤ) (g : IntBivPoly) :
    HasInfinitelyManyIntZeros (shearPoly k g) ↔ HasInfinitelyManyIntZeros g := by
  unfold HasInfinitelyManyIntZeros
  constructor
  · intro h
    exact (h.image (shearEquiv k).injective.injOn).mono (by
      rintro q ⟨p, hp, rfl⟩; exact (intZeros_shearPoly_iff k g p).mp hp)
  · intro h
    exact (h.image (shearEquiv k).symm.injective.injOn).mono (by
      rintro p ⟨q, hq, rfl⟩; exact (intZeros_shearPoly_iff k g _).mpr (by simpa using hq))

theorem hasFinitelyManyIntZeros_shearPoly_iff (k : ℤ) (g : IntBivPoly) :
    HasFinitelyManyIntZeros (shearPoly k g) ↔ HasFinitelyManyIntZeros g := by
  rw [hasFinitelyManyIntZeros_iff_not_infinite, hasFinitelyManyIntZeros_iff_not_infinite,
    hasInfinitelyManyIntZeros_shearPoly_iff]

theorem totalDegree_shearPoly_le (k : ℤ) (g : IntBivPoly) :
    (shearPoly k g).totalDegree ≤ g.totalDegree := by
  unfold shearPoly
  have hX : (varX + MvPolynomial.C k * varY).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp [varX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varY]
  have hY : (varX + MvPolynomial.C (k + 1) * varY).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · simp [varX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varY]
  have h1 := totalDegree_compose_le g
    (varX + MvPolynomial.C k * varY) (varX + MvPolynomial.C (k + 1) * varY)
  have hmax : max 1 (max (varX + MvPolynomial.C k * varY).totalDegree
      (varX + MvPolynomial.C (k + 1) * varY).totalDegree) ≤ 1 :=
    max_le le_rfl (max_le hX hY)
  exact le_trans h1 (by simpa using Nat.mul_le_mul_left g.totalDegree hmax)

/-! ### 2. Projective Conic Parametrization `G(W) · P - B_G(P, W) · W` -/

/-- General ternary quadratic form `G(X, Y, Z) = a X² + b X Y + c Y² + d X Z + e Y Z + f Z²`. -/
def ternaryQuad (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ) : ℤ :=
  a * p.1 ^ 2 + b * p.1 * p.2.1 + c * p.2.1 ^ 2 +
    d * p.1 * p.2.2 + e * p.2.1 * p.2.2 + f * p.2.2 ^ 2

/-- Symmetric polar bilinear form `B_G(P, W) = G(P + W) - G(P) - G(W)`. -/
def ternaryQuadPolar (a b c d e f : ℤ) (p w : ℤ × ℤ × ℤ) : ℤ :=
  ternaryQuad a b c d e f (p.1 + w.1, p.2.1 + w.2.1, p.2.2 + w.2.2) -
    ternaryQuad a b c d e f p - ternaryQuad a b c d e f w

/-- Projective conic projection from base point `P`: `Φ(W) = G(W) · P - B_G(P, W) · W`. -/
def conicProject (a b c d e f : ℤ) (p w : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let gw := ternaryQuad a b c d e f w
  let bp := ternaryQuadPolar a b c d e f p w
  (gw * p.1 - bp * w.1, gw * p.2.1 - bp * w.2.1, gw * p.2.2 - bp * w.2.2)

/-- Every projected point `Φ(W)` lies on the conic `G = 0` whenever `G(P) = 0`. -/
theorem ternaryQuad_conicProject (a b c d e f : ℤ) (p w : ℤ × ℤ × ℤ)
    (hp : ternaryQuad a b c d e f p = 0) :
    ternaryQuad a b c d e f (conicProject a b c d e f p w) = 0 := by
  rcases p with ⟨p0, p1, p2⟩
  rcases w with ⟨w0, w1, w2⟩
  have hid :
      ternaryQuad a b c d e f (conicProject a b c d e f (p0, p1, p2) (w0, w1, w2)) =
      (ternaryQuad a b c d e f (w0, w1, w2)) ^ 2 * ternaryQuad a b c d e f (p0, p1, p2) := by
    unfold conicProject ternaryQuadPolar ternaryQuad
    dsimp only
    ring
  rw [hid, hp, mul_zero]

/-! ### 3. Section 2 (Lemma 4) Interface for Nonhyperbolic Curves -/

/-- A point `(x, y) ∈ ℤ²` is a nonsingular integer zero of `g ∈ ℤ[X, Y]`. -/
def IsNonsingularIntZero (g : IntBivPoly) (x y : ℤ) : Prop :=
  evalInt g x y = 0 ∧
  (evalInt (MvPolynomial.pderiv 0 g) x y ≠ 0 ∨ evalInt (MvPolynomial.pderiv 1 g) x y ≠ 0)

/-- **Section 2 (Lemma 4) Hypothesis (`NonhyperbolicParamHyp`)**:
Encapsulates the algebraic-geometry parametrization theorem (Lemma 4 of the paper, built on
Poulakis's effective Riemann–Roch `L(E)` basis and projective conic parametrization), together
with the curve-type trichotomy and qualitative Siegel finiteness for hyperbolic curves:
there exist uniform polynomial constants `Cp, Dp` such that for every absolutely irreducible
`g ∈ ℤ[X, Y]` genuinely depending on both variables (`1 ≤ deg_X g`, `1 ≤ deg_Y g`):
1. `g` is either nonhyperbolic (`2g + r ≤ 2`) or hyperbolic (`2g + r > 2`);
2. if `g` has infinitely many integer zeros, then `g` is nonhyperbolic (qualitative Siegel);
3. if `g` is nonhyperbolic and admits a nonsingular integer zero, then `g` admits a
   `CanonicalParam g` of polynomial bit-size `≤ Cp * (|encodeDense g| + 1) ^ Dp` whose
   coprime integer image covers every nonsingular integer zero of `g`.

Notice that `NonhyperbolicParamHyp` is independent of `QuantitativeSiegelHyp`
(Alpöge's quantitative height bound for hyperbolic curves). -/
def NonhyperbolicParamHyp : Prop :=
  ∃ Cp Dp : ℕ, ∀ g : IntBivPoly,
    IsAbsIrreducible g →
    1 ≤ g.degreeOf 0 →
    1 ≤ g.degreeOf 1 →
    (IsNonhyperbolic g ∨ IsHyperbolic g) ∧
    (HasInfinitelyManyIntZeros g → IsNonhyperbolic g) ∧
    (IsNonhyperbolic g →
      (∃ x₀ y₀ : ℤ, IsNonsingularIntZero g x₀ y₀) →
      ∃ cp : CanonicalParam g,
        cp.bitSize ≤ Cp * ((encodeDense g).length + 1) ^ Dp ∧
        ∀ x y : ℤ, IsNonsingularIntZero g x y →
          ∃ u v : ℤ, IsCoprime u v ∧
            evalInt cp.C u v ≠ 0 ∧
            evalInt cp.C u v ∣ evalInt cp.A u v ∧
            evalInt cp.C u v ∣ evalInt cp.B u v ∧
            x = evalInt cp.A u v / evalInt cp.C u v ∧
            y = evalInt cp.B u v / evalInt cp.C u v)

end Smale5
