/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Parametrization.ConicParam
import Mathlib.Tactic.LinearCombination

/-! # Starting the conic projection from a rational projective point

The integer triple obtained by clearing denominators may be arbitrarily
large. The small point subsequently used in the projection has a bound
depending solely on the equation. -/
set_option autoImplicit false
namespace Smale5.Paper

theorem clear_three (x y z : ℚ) :
    ∃ (l : ℚ) (u v w : ℤ), l ≠ 0 ∧ (u : ℚ) = l*x ∧ (v : ℚ) = l*y ∧ (w : ℚ) = l*z := by
  refine ⟨(x.den : ℚ)*y.den*z.den, x.num*y.den*z.den, x.den*y.num*(z.den : ℤ),
    (x.den : ℤ)*y.den*z.num, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_nz)
      (Nat.cast_ne_zero.mpr y.den_nz)) (Nat.cast_ne_zero.mpr z.den_nz)
  · push_cast
    conv_rhs => rhs; rw [← Rat.num_div_den x]
    field_simp
  · push_cast
    conv_rhs => rhs; rw [← Rat.num_div_den y]
    field_simp
  · push_cast
    conv_rhs => rhs; rw [← Rat.num_div_den z]
    field_simp

theorem int_point_of_rat (a b c d e f : ℤ) {x y z : ℚ}
    (hne : (x,y,z) ≠ (0,0,0))
    (h : ternaryQuadR (a : ℚ) b c d e f (x,y,z) = 0) :
    ∃ P : ℤ × ℤ × ℤ, P ≠ (0,0,0) ∧ ternaryQuad a b c d e f P = 0 := by
  obtain ⟨l,u,v,w,hl,hu,hv,hw⟩ := clear_three x y z
  refine ⟨(u,v,w),?_,?_⟩
  · intro he
    simp only [Prod.mk.injEq] at he
    apply hne
    simp only [he.1,he.2.1,he.2.2,Int.cast_zero] at hu hv hw
    symm at hu hv hw
    simp only [mul_eq_zero,hl,false_or] at hu hv hw
    exact Prod.ext hu (Prod.ext hv hw)
  · apply (Int.cast_injective (α := ℚ))
    unfold ternaryQuad
    unfold ternaryQuadR at h
    dsimp only at h ⊢
    push_cast
    rw [hu,hv,hw]
    linear_combination l^2 * h

def PrimitiveTriple (p : ℤ × ℤ × ℤ) : Prop :=
  ∀ k : ℤ, k ∣ p.1 → k ∣ p.2.1 → k ∣ p.2.2 → IsUnit k

theorem primitive_small (a b c d e f : ℤ) {x y z : ℚ}
    (hne : (x,y,z) ≠ (0,0,0))
    (h : ternaryQuadR (a : ℚ) b c d e f (x,y,z) = 0) :
    ∃ P : ℤ × ℤ × ℤ, P ≠ (0,0,0) ∧ PrimitiveTriple P ∧
      ternaryQuad a b c d e f P = 0 ∧
      tripleSup P ≤ (5 * quadFormHeight a b c d e f + 1)^2 := by
  classical
  obtain ⟨p,hp,hq⟩ := int_point_of_rat a b c d e f hne h
  obtain ⟨s,hs,hsq,hsize⟩ := cassels_ternaryQuad_small_zero a b c d e f p hp hq
  let R (n : ℕ) := ∃ t : ℤ × ℤ × ℤ, t ≠ (0,0,0) ∧
    ternaryQuad a b c d e f t = 0 ∧ tripleSup t = n
  have hex : ∃ n, R n := ⟨_,s,hs,hsq,rfl⟩
  obtain ⟨⟨u,v,w⟩,hp,hq,hn⟩ := Nat.find_spec hex
  refine ⟨(u,v,w),hp,?_,hq,hn.trans_le ((Nat.find_min' hex
    (show R (tripleSup s) from ⟨s,hs,hsq,rfl⟩)).trans hsize)⟩
  rintro k ⟨u',hu⟩ ⟨v',hv⟩ ⟨w',hw⟩
  change u = k * u' at hu
  change v = k * v' at hv
  change w = k * w' at hw
  subst u v w
  have hk : k ≠ 0 := by intro h0; apply hp; simp [h0]
  have hne' : (u',v',w') ≠ (0,0,0) := by
    intro he
    simp only [Prod.mk.injEq] at he
    apply hp
    simp [he.1,he.2.1,he.2.2]
  have hq' : ternaryQuad a b c d e f (u',v',w') = 0 := by
    have hh := ternaryQuad_scale a b c d e f k (u',v',w')
    exact (mul_eq_zero.mp (hh.symm.trans hq)).resolve_left (pow_ne_zero 2 hk)
  have he : tripleSup (k*u',k*v',k*w') = k.natAbs * tripleSup (u',v',w') := by
    simp only [tripleSup,Int.natAbs_mul,Nat.mul_max_mul_left]
  have hle := Nat.find_min' hex (show R (tripleSup (u',v',w')) from ⟨_,hne',hq',rfl⟩)
  have hpos := Nat.pos_of_ne_zero (mt (tripleSup_eq_zero_iff _).mp hne')
  have hk1 : k.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right
    ((he.symm.trans hn).trans_le (hle.trans_eq (one_mul _).symm)) hpos
  exact Int.isUnit_iff_natAbs_eq.mpr (by have := Int.natAbs_pos.mpr hk; omega)

end Smale5.Paper
