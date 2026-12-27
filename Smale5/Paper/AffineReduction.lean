/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Affine
import Smale5.Paper.RationalReduction

/-! # Reduction of the original rational-point statement to its affine coordinates -/
set_option autoImplicit false
namespace Smale5.Paper

def HigherAffine : Prop :=
  ∃ c e : ℕ, ∀ g : IntBivPoly, 3 ≤ g.totalDegree → IsNonhyperbolic g →
    (∃ x y : ℚ, SmoothRat g x y) → AffineParam g (c*((encodeDense g).length+1)^e)

theorem lemma4_iff_affine : Lemma4 ↔ HigherAffine := by
  rw [lemma4_iff_higher]
  constructor
  · rintro ⟨c,e,h⟩
    refine ⟨c,e,fun g hd hn hs => ?_⟩
    obtain ⟨m,H,p,hm,hH⟩ := h g hd hn hs
    exact p.to_affine hm hH
  · rintro ⟨c,e,h⟩
    refine ⟨128*(c+1)^2,e*2,fun g hd hn hs => ?_⟩
    obtain ⟨m,H,p,hm,hH⟩ := (h g hd hn hs).to_forms
    let N := (encodeDense g).length+1
    have hp : 1 ≤ N^e := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hbound : 128*(c*N^e+1)^2 ≤ 128*(c+1)^2*N^(e*2) := by
      rw [pow_mul,mul_assoc,← mul_pow,add_mul,one_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hs' (z : ℕ) : 2*z ≤ 128*(z+1)^2 := by nlinarith only
    exact ⟨m,H,p,hm.trans ((hs' _).trans hbound),hH.trans hbound⟩

end Smale5.Paper
