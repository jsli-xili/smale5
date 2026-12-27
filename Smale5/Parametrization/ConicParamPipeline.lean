/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.EffectiveConicImplicit
import Smale5.Parametrization.EffectiveBirationalInverse
import Smale5.Parametrization.ConicPullback
import Smale5.Parametrization.CanonicalBitSize
import Smale5.Parametrization.HolzerConic

/-! # Parametrization through the adjoint conic

The conic equation and the rational inverse determine a pullback to the original curve.
Reducing the denominator gives a canonical parameter.
-/

namespace Smale5

/-! ### 1. Homogeneity Scaling for `evalInt3` -/

/-- Scaling a homogeneous degree-`d` ternary polynomial by `t : ℤ` multiplies `evalInt3` by `t ^ d`. -/
theorem evalInt3_homog_scale {F : IntTernPoly} {d : ℕ} (hF : F.IsHomogeneous d)
    (t x y z : ℤ) :
    evalInt3 F (t * x) (t * y) (t * z) = t ^ d * evalInt3 F x y z := by
  unfold evalInt3
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : e 0 + e 1 + e 2 = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, mul_pow, mul_pow]
  have hpow : t ^ e 0 * t ^ e 1 * t ^ e 2 = t ^ d := by
    rw [← pow_add, ← pow_add, hdeg]
  calc
    F.coeff e * (t ^ e 0 * x ^ e 0 * (t ^ e 1 * y ^ e 1) * (t ^ e 2 * z ^ e 2))
      = (t ^ e 0 * t ^ e 1 * t ^ e 2) * (F.coeff e * (x ^ e 0 * y ^ e 1 * z ^ e 2)) := by ring
    _ = t ^ d * (F.coeff e * (x ^ e 0 * y ^ e 1 * z ^ e 2)) := by rw [hpow]

/-- If `F` is a homogeneous degree-`d` homogenization of `g` (`evalInt3 F x y 1 = evalInt g x y`),
then `evalInt3 F X Y Z = 0` with `Z ≠ 0` and `Z ∣ X`, `Z ∣ Y` implies `evalInt g (X / Z) (Y / Z) = 0`. -/
theorem evalInt_of_homog_dvd {g : IntBivPoly} {F : IntTernPoly} {d : ℕ}
    (hF : F.IsHomogeneous d) (hFg : ∀ x y : ℤ, evalInt3 F x y 1 = evalInt g x y)
    {X Y Z : ℤ} (hF0 : evalInt3 F X Y Z = 0) (hZ : Z ≠ 0) (hZX : Z ∣ X) (hZY : Z ∣ Y) :
    evalInt g (X / Z) (Y / Z) = 0 := by
  have hX : Z * (X / Z) = X := Int.mul_ediv_cancel' hZX
  have hY : Z * (Y / Z) = Y := Int.mul_ediv_cancel' hZY
  have hZ1 : Z * 1 = Z := mul_one Z
  have hsc := evalInt3_homog_scale hF Z (X / Z) (Y / Z) 1
  rw [hX, hY, hZ1, hF0, hFg] at hsc
  exact (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero d hZ)

/-! ### 2. Unit-Height Direction Basis and Exact Conic Projection Surjectivity -/

/-- Given a point `p = (x₀, y₀, z₀) : ℤ × ℤ × ℤ`, returns two standard basis direction vectors
`(w₁, w₂)` complementary to the first nonzero coordinate of `p`. -/
def conicDirectionBasis (p : ℤ × ℤ × ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  if p.1 ≠ 0 then ((0, 1, 0), (0, 0, 1))
  else if p.2.1 ≠ 0 then ((1, 0, 0), (0, 0, 1))
  else ((1, 0, 0), (0, 1, 0))

/-- Every coordinate of both direction vectors in `conicDirectionBasis p` has `natAbs ≤ 1`. -/
lemma conicDirectionBasis_height (p : ℤ × ℤ × ℤ) :
    let (w₁, w₂) := conicDirectionBasis p
    w₁.1.natAbs ≤ 1 ∧ w₁.2.1.natAbs ≤ 1 ∧ w₁.2.2.natAbs ≤ 1 ∧
    w₂.1.natAbs ≤ 1 ∧ w₂.2.1.natAbs ≤ 1 ∧ w₂.2.2.natAbs ≤ 1 := by
  unfold conicDirectionBasis
  split_ifs <;> decide

/-- **Exact Surjectivity of `conicProjectPoly` on `Q = 0`**:
For any nonzero point `p` with `Q(p) = 0` and any point `q = (x, y, z)` with `Q(q) = 0`, using
`(w₁, w₂) = conicDirectionBasis p`, there exist explicit integers `(u, v)` and a nonzero coordinate
`s` of `p` such that
`(evalInt U u v, evalInt V u v, evalInt W u v) = (-(s² · L) · x, -(s² · L) · y, -(s² · L) · z)`,
where `L = ternaryQuadPolar a b c d e f p q`. -/
theorem conicProjectPoly_surj_on_conic (a b c d e f : ℤ)
    (p : ℤ × ℤ × ℤ) (hp_ne : p ≠ (0, 0, 0)) (hp : ternaryQuad a b c d e f p = 0)
    (q : ℤ × ℤ × ℤ) (hq : ternaryQuad a b c d e f q = 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d e f p w₁ w₂
    ∃ (u v s : ℤ), s ≠ 0 ∧
      let L := ternaryQuadPolar a b c d e f p q
      evalInt U u v = -(s ^ 2 * L) * q.1 ∧
      evalInt V u v = -(s ^ 2 * L) * q.2.1 ∧
      evalInt W u v = -(s ^ 2 * L) * q.2.2 := by
  rcases p with ⟨x₀, y₀, z₀⟩
  rcases q with ⟨x, y, z⟩
  unfold conicDirectionBasis
  by_cases hx : x₀ ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    refine ⟨x₀ * y - y₀ * x, x₀ * z - z₀ * x, x₀, hx, ?_⟩
    have hev := evalInt_conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1)
      (x₀ * y - y₀ * x) (x₀ * z - z₀ * x)
    rcases hcp : conicProjectPoly a b c d e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1) with ⟨U, V, W⟩
    rw [hcp] at hev
    dsimp only at hev ⊢
    have hU := congrArg Prod.fst hev
    have hV := congrArg (fun t => t.2.1) hev
    have hW := congrArg (fun t => t.2.2) hev
    simp only [conicProject, ternaryQuad, ternaryQuadPolar] at hU hV hW hp hq ⊢
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hU + (x₀ * x * x) * hp + (x₀ * x₀ * x₀) * hq
    · linear_combination hV + (2 * x * x₀ * y - x ^ 2 * y₀) * hp + (x₀ * x₀ * y₀) * hq
    · linear_combination hW + (2 * x * x₀ * z - x ^ 2 * z₀) * hp + (x₀ * x₀ * z₀) * hq
  · push Not at hx
    subst hx
    by_cases hy : y₀ ≠ 0
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true]
      refine ⟨y₀ * x, y₀ * z - z₀ * y, y₀, hy, ?_⟩
      have hev := evalInt_conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1)
        (y₀ * x) (y₀ * z - z₀ * y)
      rcases hcp : conicProjectPoly a b c d e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1) with ⟨U, V, W⟩
      rw [hcp] at hev
      dsimp only at hev ⊢
      have hU := congrArg Prod.fst hev
      have hV := congrArg (fun t => t.2.1) hev
      have hW := congrArg (fun t => t.2.2) hev
      simp only [conicProject, ternaryQuad, ternaryQuadPolar] at hU hV hW hp hq ⊢
      refine ⟨?_, ?_, ?_⟩
      · linear_combination hU + (2 * y * y₀ * x) * hp
      · linear_combination hV + (y₀ * y * y) * hp + (y₀ * y₀ * y₀) * hq
      · linear_combination hW + (2 * y * y₀ * z - y ^ 2 * z₀) * hp + (y₀ * y₀ * z₀) * hq
    · push Not at hy
      subst hy
      have hz : z₀ ≠ 0 := by
        intro hz0
        exact hp_ne (by simp [hz0])
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      refine ⟨z₀ * x, z₀ * y, z₀, hz, ?_⟩
      have hev := evalInt_conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0)
        (z₀ * x) (z₀ * y)
      rcases hcp : conicProjectPoly a b c d e f (0, 0, z₀) (1, 0, 0) (0, 1, 0) with ⟨U, V, W⟩
      rw [hcp] at hev
      dsimp only at hev ⊢
      have hU := congrArg Prod.fst hev
      have hV := congrArg (fun t => t.2.1) hev
      have hW := congrArg (fun t => t.2.2) hev
      simp only [conicProject, ternaryQuad, ternaryQuadPolar] at hU hV hW hp hq ⊢
      refine ⟨?_, ?_, ?_⟩
      · linear_combination hU + (2 * z * z₀ * x) * hp
      · linear_combination hV + (2 * z * z₀ * y) * hp
      · linear_combination hW + (z₀ * z * z) * hp + (z₀ * z₀ * z₀) * hq

/-! ### 3. Step 4: Cassels Small Zero + Conic Pullback with Bit-Size Bound -/

private lemma quadFormHeight_le_of_bounds {a b c d e f : ℤ} {H : ℕ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H)
    (hd : d.natAbs ≤ H) (he : e.natAbs ≤ H) (hf : f.natAbs ≤ H) :
    quadFormHeight a b c d e f ≤ H := by
  unfold quadFormHeight
  omega

private lemma size_five_mul_add_one_sq_le (H : ℕ) :
    ((5 * H + 1) ^ 2).size ≤ 2 * H.size + 7 := by
  have h5 : (5 * H + 1).size ≤ H.size + 3 := by
    have hle : 5 * H + 1 ≤ 8 * H + 7 := by omega
    rcases eq_or_ne H 0 with rfl | hH
    · simp
    · have hlt : H < 2 ^ H.size := Nat.lt_size_self H
      have hlt2 : 5 * H + 1 < 2 ^ (H.size + 3) := by
        rw [pow_add]
        have : (2 : ℕ) ^ 3 = 8 := by decide
        rw [this]
        omega
      exact Nat.size_le.mpr hlt2
  calc
    ((5 * H + 1) ^ 2).size ≤ 2 * (5 * H + 1).size + 1 := nat_size_pow_le (5 * H + 1) 2
    _ ≤ 2 * (H.size + 3) + 1 := by omega
    _ = 2 * H.size + 7 := by omega

/-- **Step 4 Complete Pullback (Cassels + Unit-Height Conic Projection + Bit-Size Bound)**:
Given a ternary conic `ternaryQuad a b c d e f` with coefficients bounded by `H_Q` (`1 ≤ H_Q`),
any nonzero integer zero `p₀`, and homogeneous degree-`m` forms `(ψ₀, ψ₁, ψ₂)` (`maxCoeff3 ≤ H_ψ`)
mapping `Q = 0` onto `g(x, y) = 0`, produces a small zero `p` (`tripleSup p ≤ (5 * H_Q + 1) ^ 2`)
and homogeneous degree-`2 * m` binary forms `(A, B, C)` with on-curve property and explicit
polynomial bit-size bound `H_ψ.size + m * (3 * H_Q.size + 21) + 3 * m + 5`. -/
theorem conicPullback_of_cassels_zero {g : IntBivPoly}
    (a b c d e f : ℤ) (p₀ : ℤ × ℤ × ℤ)
    (hp₀_ne : p₀ ≠ (0, 0, 0)) (hp₀ : ternaryQuad a b c d e f p₀ = 0)
    (ψ₀ ψ₁ ψ₂ : IntTernPoly) {m H_Q H_ψ : ℕ}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    (hψ₀H : maxCoeff3 ψ₀ ≤ H_ψ) (hψ₁H : maxCoeff3 ψ₁ ≤ H_ψ) (hψ₂H : maxCoeff3 ψ₂ ≤ H_ψ)
    (ha : a.natAbs ≤ H_Q) (hb : b.natAbs ≤ H_Q) (hc : c.natAbs ≤ H_Q)
    (hd : d.natAbs ≤ H_Q) (he : e.natAbs ≤ H_Q) (hf : f.natAbs ≤ H_Q)
    (hH_Q : 1 ≤ H_Q)
    (hmap : ∀ x y z : ℤ, ternaryQuad a b c d e f (x, y, z) = 0 →
      evalInt3 ψ₂ x y z ≠ 0 → evalInt3 ψ₂ x y z ∣ evalInt3 ψ₀ x y z →
      evalInt3 ψ₂ x y z ∣ evalInt3 ψ₁ x y z →
      evalInt g (evalInt3 ψ₀ x y z / evalInt3 ψ₂ x y z)
        (evalInt3 ψ₁ x y z / evalInt3 ψ₂ x y z) = 0) :
    ∃ p : ℤ × ℤ × ℤ,
      p ≠ (0, 0, 0) ∧
      ternaryQuad a b c d e f p = 0 ∧
      tripleSup p ≤ (5 * H_Q + 1) ^ 2 ∧
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, Wp) := conicProjectPoly a b c d e f p w₁ w₂
      let A := pullback3 ψ₀ U V Wp
      let B := pullback3 ψ₁ U V Wp
      let C := pullback3 ψ₂ U V Wp
      A.IsHomogeneous (2 * m) ∧ B.IsHomogeneous (2 * m) ∧ C.IsHomogeneous (2 * m) ∧
      (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v →
        evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0) ∧
      (maxCoeff2 A).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
      (maxCoeff2 B).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
      (maxCoeff2 C).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by
  obtain ⟨p, hp_ne, hp_zero, hp_sup⟩ := cassels_ternaryQuad_small_zero a b c d e f p₀ hp₀_ne hp₀
  have hqh : quadFormHeight a b c d e f ≤ H_Q := quadFormHeight_le_of_bounds ha hb hc hd he hf
  have hp_sup' : tripleSup p ≤ (5 * H_Q + 1) ^ 2 :=
    le_trans hp_sup (Nat.pow_le_pow_left (by omega) 2)
  set P := (5 * H_Q + 1) ^ 2
  have hPpos : 1 ≤ P := Nat.pow_pos (by omega)
  have hp1 : p.1.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp2 : p.2.1.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp3 : p.2.2.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  have hwh := conicDirectionBasis_height p
  rw [hdir] at hwh
  rcases hwh with ⟨hw11, hw12, hw13, hw21, hw22, hw23⟩
  have hcb := conicPullback_of_small_zero a b c d e f p w₁ w₂ hp_zero ψ₀ ψ₁ ψ₂
    hψ₀ hψ₁ hψ₂ hψ₀H hψ₁H hψ₂H ha hb hc hd he hf hp1 hp2 hp3
    hw11 hw12 hw13 hw21 hw22 hw23 hH_Q hPpos (le_refl 1) hmap
  have hsz := size_maxCoeff2_conicPullback_le a b c d e f p w₁ w₂ hp_zero ψ₀ ψ₁ ψ₂
    hψ₀ hψ₁ hψ₂ hψ₀H hψ₁H hψ₂H ha hb hc hd he hf hp1 hp2 hp3
    hw11 hw12 hw13 hw21 hw22 hw23 hH_Q hPpos (le_refl 1) hmap
  rcases hcp : conicProjectPoly a b c d e f p w₁ w₂ with ⟨U, V, Wp⟩
  rw [hcp] at hcb hsz
  dsimp only at hcb hsz
  rcases hcb with ⟨hAh, hBh, hCh, hon, _, _, _⟩
  rcases hsz with ⟨hAsz, hBsz, hCsz⟩
  have hP_sz : P.size ≤ 2 * H_Q.size + 7 := size_five_mul_add_one_sq_le H_Q
  have h1_sz : (1 : ℕ).size = 1 := by decide
  have hm_le : m * (H_Q.size + P.size + 2 * (1 : ℕ).size + 11) ≤ m * (3 * H_Q.size + 20) := by
    apply Nat.mul_le_mul_left
    omega
  refine ⟨p, hp_ne, hp_zero, hp_sup', ?_⟩
  rw [hdir]
  have hAsz' : (maxCoeff2 (pullback3 ψ₀ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  have hBsz' : (maxCoeff2 (pullback3 ψ₁ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  have hCsz' : (maxCoeff2 (pullback3 ψ₂ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  dsimp only
  rw [hcp]
  dsimp only
  exact ⟨hAh, hBh, hCh, hon, hAsz', hBsz', hCsz'⟩

/-! ### 4. Combined conic equation, inverse and pullback -/

/-- **Combined Lemma 4 conic equation, inverse and pullback**:
Starting from a homogeneous degree-`d` curve `F` (`F ≠ 0`, `maxCoeff3 F ≤ HF`, homogenization of `g`),
homogeneous degree-`k` forms `(P₀, P₁, P₂)` (`maxCoeff3 ≤ HP`), a base point `(x₀, y₀, z₀)` on
`F = 0` whose image `(P₀, P₁, P₂)(x₀, y₀, z₀)` is nonzero, rational conic implicitization existence
(Step 3), and rational degree-`m` birational inverse existence non-vanishing at `q₀` (Step 3b),
unconditionally constructs:
1. An explicit nonzero integer conic `Q = ternaryQuad a b c d' e f` with `Q(P₀, P₁, P₂) = F · R_Q`
   and explicit polynomial bit-size bound on `H_Q`;
2. An explicit integer birational inverse `(ψ₀, ψ₁, ψ₂)` of degree `m` with exact `ℤ`-identities,
   `ψ₂(q₀) ≠ 0`, pointwise recovery on `F = 0`, and explicit polynomial bit-size bound on `H_ψ`;
3. Whenever `(ψ₀, ψ₁, ψ₂)` maps `Q = 0` into `F = 0`, a Cassels small zero `p` on `Q = 0` and
   pulled-back homogeneous degree-`2 * m` binary forms `(A, B, C)` on `g = 0` with explicit
   polynomial bit-size bound purely in terms of `(d, k, m, HF.size, HP.size)`. -/
theorem effective_step3_to_step4_pipeline
    (g : IntBivPoly) (F P₀ P₁ P₂ : IntTernPoly) (d k m HF HP : ℕ)
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hHF : maxCoeff3 F ≤ HF)
    (hFg : ∀ x y : ℤ, evalInt3 F x y 1 = evalInt g x y)
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hdeg_Q : d ≤ 2 * k) (hdeg_inv : d ≤ k * m + 1)
    (x₀ y₀ z₀ : ℤ) (hF_pt : evalInt3 F x₀ y₀ z₀ = 0)
    (hP_pt : (evalInt3 P₀ x₀ y₀ z₀, evalInt3 P₁ x₀ y₀ z₀, evalInt3 P₂ x₀ y₀ z₀) ≠ (0, 0, 0))
    (hrat_Q : ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ F * RQ)
    (q₀ : Fin 3 → ℚ)
    (hrat_inv : ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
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
        F.map (Int.castRingHom ℚ) * R₁Q) :
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    ∃ (a b c d' e f : ℤ) (ψ₀ ψ₁ ψ₂ : IntTernPoly) (p : ℤ × ℤ × ℤ),
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      (∀ x y z : ℤ, evalInt3 F x y z = 0 →
        ternaryQuad a b c d' e f (evalInt3 P₀ x y z, evalInt3 P₁ x y z, evalInt3 P₂ x y z) = 0) ∧
      a.natAbs ≤ H_Q ∧ b.natAbs ≤ H_Q ∧ c.natAbs ≤ H_Q ∧
      d'.natAbs ≤ H_Q ∧ e.natAbs ≤ H_Q ∧ f.natAbs ≤ H_Q ∧
      H_Q.size ≤ N_Q * (N_Q.size + max HF.size (2 * HP.size + 2 * k + 6) + 3) + 1 ∧
      ψ₀.IsHomogeneous m ∧ ψ₁.IsHomogeneous m ∧ ψ₂.IsHomogeneous m ∧
      MvPolynomial.eval q₀ (ψ₂.map (Int.castRingHom ℚ)) ≠ 0 ∧
      (∀ x y z : ℤ, evalInt3 F x y z = 0 →
        evalInt3 ψ₀ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
          evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * x ∧
        evalInt3 ψ₁ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
          evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * y) ∧
      maxCoeff3 ψ₀ ≤ H_ψ ∧ maxCoeff3 ψ₁ ≤ H_ψ ∧ maxCoeff3 ψ₂ ≤ H_ψ ∧
      H_ψ.size ≤ N_ψ * (N_ψ.size + (max 1 H_mat_ψ).size + 2) + 2 ∧
      p ≠ (0, 0, 0) ∧
      ternaryQuad a b c d' e f p = 0 ∧
      tripleSup p ≤ (5 * H_Q + 1) ^ 2 ∧
      ((∀ x y z : ℤ, ternaryQuad a b c d' e f (x, y, z) = 0 →
          evalInt3 F (evalInt3 ψ₀ x y z) (evalInt3 ψ₁ x y z) (evalInt3 ψ₂ x y z) = 0) →
        let (w₁, w₂) := conicDirectionBasis p
        let (U, V, Wp) := conicProjectPoly a b c d' e f p w₁ w₂
        let A := pullback3 ψ₀ U V Wp
        let B := pullback3 ψ₁ U V Wp
        let C := pullback3 ψ₂ U V Wp
        A.IsHomogeneous (2 * m) ∧ B.IsHomogeneous (2 * m) ∧ C.IsHomogeneous (2 * m) ∧
        (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
          evalInt C u v ∣ evalInt B u v →
          evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0) ∧
        (maxCoeff2 A).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 B).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 C).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5) := by
  -- Step 3: Effective conic implicitization.
  obtain ⟨a, b, c, d', e, f, _RQ, hQ_ne, _hRQ_hom, _hQ_eq, hQ_van,
      ha, hb, hc, hd', he, hf⟩ :=
    effective_conic_implicitization F P₀ P₁ P₂
      hF_ne hF_hom hHF hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hdeg_Q hrat_Q
  -- Step 3b: Effective birational inverse.
  obtain ⟨ψ₀, ψ₁, ψ₂, _R₀, _R₁, hψ₀, hψ₁, hψ₂, _hR₀, _hR₁,
      hψ₂_q₀, _hEq0, _hEq1, hpt_rec, hψ₀H, hψ₁H, hψ₂H⟩ :=
    effective_birational_inverse F P₀ P₁ P₂ d k m HF HP
      hF_hom hHF hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hdeg_inv q₀ hrat_inv
  set N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
  set H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
  set N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
  set H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
  set H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
  have hH_Q_pos : 1 ≤ H_Q := by
    refine Nat.pow_pos (Nat.mul_pos (by omega) ?_)
    exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hHQ_sz : H_Q.size ≤ N_Q * (N_Q.size + max HF.size (2 * HP.size + 2 * k + 6) + 3) + 1 :=
    size_le_of_conic_implicitization_bound (le_refl H_Q)
  have hHψ_sz : H_ψ.size ≤ N_ψ * (N_ψ.size + (max 1 H_mat_ψ).size + 2) + 2 :=
    size_le_of_birational_inverse_bound N_ψ H_mat_ψ
  -- Step 4: Use the base point `(P₀, P₁, P₂)(x₀, y₀, z₀)` on `Q = 0` to invoke Cassels.
  let p₀ : ℤ × ℤ × ℤ := (evalInt3 P₀ x₀ y₀ z₀, evalInt3 P₁ x₀ y₀ z₀, evalInt3 P₂ x₀ y₀ z₀)
  have hp₀_zero : ternaryQuad a b c d' e f p₀ = 0 := hQ_van x₀ y₀ z₀ hF_pt
  obtain ⟨p, hp_ne, hp_zero, hp_sup⟩ := cassels_ternaryQuad_small_zero a b c d' e f p₀ hP_pt hp₀_zero
  have hqh : quadFormHeight a b c d' e f ≤ H_Q := quadFormHeight_le_of_bounds ha hb hc hd' he hf
  have hp_sup' : tripleSup p ≤ (5 * H_Q + 1) ^ 2 :=
    le_trans hp_sup (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨a, b, c, d', e, f, ψ₀, ψ₁, ψ₂, p,
    hQ_ne, hQ_van, ha, hb, hc, hd', he, hf, hHQ_sz,
    hψ₀, hψ₁, hψ₂, hψ₂_q₀, hpt_rec, hψ₀H, hψ₁H, hψ₂H, hHψ_sz,
    hp_ne, hp_zero, hp_sup', ?_⟩
  intro hmap_F
  have hmap_g : ∀ x y z : ℤ, ternaryQuad a b c d' e f (x, y, z) = 0 →
      evalInt3 ψ₂ x y z ≠ 0 → evalInt3 ψ₂ x y z ∣ evalInt3 ψ₀ x y z →
      evalInt3 ψ₂ x y z ∣ evalInt3 ψ₁ x y z →
      evalInt g (evalInt3 ψ₀ x y z / evalInt3 ψ₂ x y z)
        (evalInt3 ψ₁ x y z / evalInt3 ψ₂ x y z) = 0 := by
    intro x y z hQxyz hψ₂0 hdiv0 hdiv1
    exact evalInt_of_homog_dvd hF_hom hFg (hmap_F x y z hQxyz) hψ₂0 hdiv0 hdiv1
  set P := (5 * H_Q + 1) ^ 2
  have hPpos : 1 ≤ P := Nat.pow_pos (by omega)
  have hp1 : p.1.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp2 : p.2.1.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp3 : p.2.2.natAbs ≤ P := le_trans (by unfold tripleSup; omega) hp_sup'
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  have hwh := conicDirectionBasis_height p
  rw [hdir] at hwh
  rcases hwh with ⟨hw11, hw12, hw13, hw21, hw22, hw23⟩
  have hcb := conicPullback_of_small_zero a b c d' e f p w₁ w₂ hp_zero ψ₀ ψ₁ ψ₂
    hψ₀ hψ₁ hψ₂ hψ₀H hψ₁H hψ₂H ha hb hc hd' he hf hp1 hp2 hp3
    hw11 hw12 hw13 hw21 hw22 hw23 hH_Q_pos hPpos (le_refl 1) hmap_g
  have hsz := size_maxCoeff2_conicPullback_le a b c d' e f p w₁ w₂ hp_zero ψ₀ ψ₁ ψ₂
    hψ₀ hψ₁ hψ₂ hψ₀H hψ₁H hψ₂H ha hb hc hd' he hf hp1 hp2 hp3
    hw11 hw12 hw13 hw21 hw22 hw23 hH_Q_pos hPpos (le_refl 1) hmap_g
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, Wp⟩
  rw [hcp] at hcb hsz
  dsimp only at hcb hsz
  rcases hcb with ⟨hAh, hBh, hCh, hon, _, _, _⟩
  rcases hsz with ⟨hAsz, hBsz, hCsz⟩
  have hP_sz : P.size ≤ 2 * H_Q.size + 7 := size_five_mul_add_one_sq_le H_Q
  have h1_sz : (1 : ℕ).size = 1 := by decide
  have hm_le : m * (H_Q.size + P.size + 2 * (1 : ℕ).size + 11) ≤ m * (3 * H_Q.size + 20) := by
    apply Nat.mul_le_mul_left
    omega
  have hAsz' : (maxCoeff2 (pullback3 ψ₀ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  have hBsz' : (maxCoeff2 (pullback3 ψ₁ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  have hCsz' : (maxCoeff2 (pullback3 ψ₂ U V Wp)).size ≤
      H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 := by omega
  dsimp only
  rw [hcp]
  dsimp only
  exact ⟨hAh, hBh, hCh, hon, hAsz', hBsz', hCsz'⟩

/-! ### 5. Step 5: `CanonicalParam` Assembly with Polynomial Bit-Size Bound -/

/-- **Lemma 4 Step 5 Assembly**:
Given homogeneous degree-`2 * m` binary forms `(A, B, C)` (`1 ≤ m`) on `g = 0` with
`maxCoeff2 A ≤ H` and `maxCoeff2 B ≤ H`, if the denominator `C` factors in any of the three
nonhyperbolic canonical forms (single linear power, split linear product, or irreducible quadratic
power) with leading factor `|c₀| ≤ Hc` and linear/quadratic coefficients `≤ L`, then there exists
a `CanonicalParam g` with explicit unified bit-size bound
`p.bitSize ≤ 4 * H.size + Hc.size + (13 * m + 4) * L.size + 88 * m + 34`. -/
theorem canonicalParam_of_step4_pullback_bound {g A B C : IntBivPoly} {m H Hc L : ℕ}
    (hm : 1 ≤ m) (hA : A.IsHomogeneous (2 * m)) (hB : B.IsHomogeneous (2 * m))
    (hC : C.IsHomogeneous (2 * m))
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    (hfactor :
      -- Branch 1: single linear form `c₀ · (α u + β v) ^ (2 * m)`
      (∃ c₀ α β : ℤ, c₀ ≠ 0 ∧ c₀.natAbs ≤ Hc ∧ α.natAbs ≤ L ∧ β.natAbs ≤ L ∧
        (α ≠ 0 ∨ β ≠ 0) ∧
        (∀ u v : ℤ, evalInt C u v = c₀ * (α * u + β * v) ^ (2 * m)) ∧
        (evalInt A β (-α) ≠ 0 ∨ evalInt B β (-α) ≠ 0) ∧
        (∃ u₁ v₁ u₂ v₂ : ℤ, α * u₁ + β * v₁ ≠ 0 ∧ α * u₂ + β * v₂ ≠ 0 ∧
          (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
             evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m) ∨
           evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ (2 * m) ≠
             evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ (2 * m)))) ∨
      -- Branch 2: split linear form `c₀ · (α₁ u + β₁ v) ^ a · (α₂ u + β₂ v) ^ b`
      (∃ (a b : ℕ) (c₀ α₁ β₁ α₂ β₂ : ℤ), 1 ≤ a ∧ 1 ≤ b ∧ a + b = 2 * m ∧
        c₀ ≠ 0 ∧ c₀.natAbs ≤ Hc ∧
        α₁.natAbs ≤ L ∧ β₁.natAbs ≤ L ∧ α₂.natAbs ≤ L ∧ β₂.natAbs ≤ L ∧
        α₁ * β₂ - α₂ * β₁ ≠ 0 ∧
        (∀ u v : ℤ, evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b) ∧
        (evalInt A (-β₁) α₁ ≠ 0 ∨ evalInt B (-β₁) α₁ ≠ 0) ∧
        (evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0)) ∨
      -- Branch 3: irreducible quadratic power `c₀ · (α u² + β u v + γ v²) ^ m`
      (∃ c₀ α β γ : ℤ, c₀ ≠ 0 ∧ c₀.natAbs ≤ Hc ∧ α ≠ 0 ∧
        α.natAbs ≤ L ∧ β.natAbs ≤ L ∧ γ.natAbs ≤ L ∧
        ¬ IsSquare (β ^ 2 - 4 * α * γ) ∧
        (∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ m) ∧
        ((quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
          quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
         (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
          quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * m) (β ^ 2 - 4 * α * γ) ≠ 0)) ∧
        (∃ u₁ v₁ u₂ v₂ : ℤ,
          (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ≠ 0 ∧
          (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ≠ 0 ∧
          (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
             evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m ∨
           evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ m ≠
             evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ m)))) :
    ∃ p : CanonicalParam g,
      p.bitSize ≤ 4 * H.size + Hc.size + (13 * m + 4) * L.size + 88 * m + 34 := by
  have h2m : 1 ≤ 2 * m := by omega
  rcases hfactor with
    ⟨c₀, α, β, hc₀, hc₀H, hαL, hβL, hαβ, hC_eq, hnoBase, hnonconst⟩ |
    ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀H, hα₁L, hβ₁L, hα₂L, hβ₂L, hΔ,
      hC_eq, hnoBase1, hnoBase2⟩ |
    ⟨c₀, α, β, γ, hc₀, hc₀H, hα, hαL, hβL, hγL, hnonsq, hC_eq, hnoBase, hnonconst⟩
  · refine ⟨canonicalParam_of_singleLinearForm h2m hA hB hC hon hc₀ hαβ hC_eq hnoBase hnonconst, ?_⟩
    have hbit := bitSize_canonicalParam_of_singleLinearForm h2m hA hB hC hAH hBH hon
      hc₀ hc₀H hαL hβL hαβ hC_eq hnoBase hnonconst
    have hml : 5 * (2 * m) * L.size ≤ (13 * m + 4) * L.size := by nlinarith
    omega
  · refine ⟨canonicalParam_of_splitLinearForm h2m ha hb hab hA hB hC hon hc₀ hΔ hC_eq
      hnoBase1 hnoBase2, ?_⟩
    have hbit := bitSize_canonicalParam_of_splitLinearForm h2m ha hb hab hA hB hC hAH hBH hon
      hc₀ hc₀H hα₁L hβ₁L hα₂L hβ₂L hΔ hC_eq hnoBase1 hnoBase2
    have hml : 6 * (2 * m) * L.size ≤ (13 * m + 4) * L.size := by nlinarith
    omega
  · refine ⟨canonicalParam_of_quadForm hm hA hB hC hon hc₀ hα hnonsq hC_eq hnoBase hnonconst, ?_⟩
    have hbit := bitSize_canonicalParam_of_quadForm hm hA hB hC hAH hBH hon
      hc₀ hα hc₀H hαL hβL hγL hnonsq hC_eq hnoBase hnonconst
    omega

end Smale5
