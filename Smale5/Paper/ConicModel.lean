/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.ConicProjection

/-! # The conic parametrization in Lemma 4 starting with a rational point
The inverse is stated as a ratio of two linear forms on the image.
The given rational point need not have bounded height. -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper

def conicHeight (H : ℕ) := 72 * H * (5*H+1)^2

theorem conicHeight_size (H : ℕ) : (conicHeight H).size ≤ 3 * H.size + 16 := by
  have mul := nat_size_mul_le 5 H
  have add := nat_size_add_le (5*H) 1
  have sq := nat_size_pow_le (5*H+1) 2
  have a := nat_size_mul_le 72 H
  have b := nat_size_mul_le (72*H) ((5*H+1)^2)
  have h1 : (1:ℕ).size = 1 := by decide
  have h5 : (5:ℕ).size = 3 := by decide
  have h72 : (72:ℕ).size = 7 := by decide
  unfold conicHeight
  omega

def InverseParameter (A B C : IntBivPoly) : Prop :=
  let u := toRatFuncQbar (dehomog A)
  let v := toRatFuncQbar (dehomog B)
  let w := toRatFuncQbar (dehomog C)
  ∃ (l m n i j k : ℤ),
    i*u + j*v + k*w ≠ 0 ∧
      (l*u + m*v + n*w) / (i*u + j*v + k*w) =
        algebraMap (Polynomial AlgebraicNumbers) (RatFunc AlgebraicNumbers) Polynomial.X

theorem small_projection (a b c d e f : ℤ) {x y z : ℚ}
    (hd : hessDet a b c d e f ≠ 0)
    (hne : (x,y,z) ≠ (0,0,0))
    (h : ternaryQuadR (a : ℚ) b c d e f (x,y,z) = 0) :
    let H := quadFormHeight a b c d e f
    ∃ p : Triple, p ≠ (0,0,0) ∧ PrimitiveTriple p ∧
      ternaryQuad a b c d e f p = 0 ∧ tripleSup p ≤ (5 * H + 1)^2 ∧
      let (l,r) := conicDirectionBasis p
      let (A,B,C) := conicProjectPoly a b c d e f p l r
      A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C.IsHomogeneous 2 ∧
      maxCoeff2 A ≤ conicHeight H ∧ maxCoeff2 B ≤ conicHeight H ∧ maxCoeff2 C ≤ conicHeight H ∧
      (∀ u v : ℤ, ternaryQuad a b c d e f (evalInt A u v,evalInt B u v,evalInt C u v) = 0) ∧
      (∀ u v : AlgebraicNumbers, (u ≠ 0 ∨ v ≠ 0) →
        evalQbar A u v ≠ 0 ∨ evalQbar B u v ≠ 0 ∨ evalQbar C u v ≠ 0) ∧
      InverseParameter A B C := by
  intro H
  obtain ⟨p,hp,hprim,hzero,hs⟩ := primitive_small a b c d e f hne h
  have hinv := ratFunc_X_eq_of_conicProjectPoly a b c d e f p hp (smooth_of_det hd hp hzero)
  have hfree := projection_free hd hp hzero
  refine ⟨p,hp,hprim,hzero,hs,?_⟩
  have hdir := conicDirectionBasis_height p
  rcases h₁ : conicDirectionBasis p with ⟨l,r⟩
  rw [h₁] at hinv hfree hdir
  obtain ⟨hl1,hl2,hl3,hr1,hr2,hr3⟩ := hdir
  have height := maxCoeff2_conicProjectPoly_le a b c d e f p l r H ((5*H+1)^2) 1
    (by unfold H quadFormHeight; omega) (by unfold H quadFormHeight; omega)
    (by unfold H quadFormHeight; omega) (by unfold H quadFormHeight; omega)
    (by unfold H quadFormHeight; omega) (by unfold H quadFormHeight; omega)
    (by unfold tripleSup at hs; exact (max_le_iff.mp hs).1)
    (by unfold tripleSup at hs; exact (max_le_iff.mp (max_le_iff.mp hs).2).1)
    (by unfold tripleSup at hs; exact (max_le_iff.mp (max_le_iff.mp hs).2).2)
    hl1 hl2 hl3 hr1 hr2 hr3
  have hom := isHomogeneous_conicProjectPoly a b c d e f p l r
  have hon := ternaryQuad_conicProjectPoly_eq_zero a b c d e f p l r hzero
  simp only [one_pow,mul_one] at height
  exact ⟨hom.1,hom.2.1,hom.2.2,height.1,height.2.1,height.2.2,hon,hfree,hinv⟩

end Smale5.Paper
