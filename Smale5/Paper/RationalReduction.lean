/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Lines
import Smale5.Paper.PolePair

/-! # Reduction of Lemma 4 to degree at least three

Lines, including those parallel to a coordinate axis, and conics are treated separately.
The higher-degree case uses no bound on the height of the given rational point.
-/
set_option autoImplicit false
namespace Smale5.Paper

theorem degrees_pos {g : IntBivPoly} (hg : IsAbsIrreducible g) (hd : 2 ≤ g.totalDegree) :
    1 ≤ g.degreeOf 0 ∧ 1 ≤ g.degreeOf 1 := by
  refine ⟨degX_pos_of_isAbsIrreducible_of_deg_ge_two hg hd,?_⟩
  rw [← degreeOf_swapXY_zero]
  apply degX_pos_of_isAbsIrreducible_of_deg_ge_two _ (by rwa [totalDegree_swapXY])
  let σ := MvPolynomial.renameEquiv AlgebraicNumbers (Equiv.swap (0:Fin 2) 1)
  have he : toAlgClosure (swapXY g) = σ (toAlgClosure g) := by
    unfold toAlgClosure swapXY σ
    rw [MvPolynomial.renameEquiv_apply,MvPolynomial.renameEquiv_apply]
    exact MvPolynomial.map_rename (Int.castRingHom AlgebraicNumbers) (Equiv.swap (0:Fin 2) 1) g
  rw [IsAbsIrreducible,he]
  exact (MulEquiv.irreducible_iff σ.toMulEquiv).mpr hg

private theorem low_bound (g : IntBivPoly) :
    1100*(3*(encodeDense g).length+16)^4 ≤
      1100*(16*((encodeDense g).length+1))^4 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem lemma4_low_degree (g : IntBivPoly) (r : ℕ) (hd : g.totalDegree ≤ 2)
    (ht : HasCurveType g 0 r) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hs : ∃ x y : ℚ, SmoothRat g x y) :
    let budget := 1100*(16*((encodeDense g).length+1))^4
    ∃ (m H : ℕ) (p : Forms g m H),
      m ≤ budget ∧ H.size ≤ budget ∧ Denominator p.C m r budget := by
  intro budget
  have hn : 2*(encodeDense g).length+4 ≤ budget := by
    have h := Nat.pow_le_pow_right (show 0 < 16*((encodeDense g).length+1) by omega)
      (by decide : 1 ≤ 4)
    rw [pow_one] at h
    unfold budget
    omega
  rcases hd.eq_or_lt with he|hl
  · obtain ⟨H,p,hH,hD⟩ := lemma4_conic he ht hr hr' hs
    exact ⟨2,H,p,by omega,hH.trans (low_bound g),hD.mono (low_bound g)⟩
  · obtain ⟨H,p,hH,hD⟩ := lemma4_line (by omega) ht hr
    exact ⟨1,H,p,by omega,hH.trans hn,hD.mono hn⟩

theorem lemma4_iff_higher :
    Lemma4 ↔
      ∃ c e : ℕ, ∀ g : IntBivPoly,
        3 ≤ g.totalDegree → IsNonhyperbolic g →
        (∃ x y : ℚ, SmoothRat g x y) →
        let b := c * ((encodeDense g).length+1)^e
        ∃ (m H : ℕ) (_ : Forms g m H), m ≤ b ∧ H.size ≤ b := by
  constructor
  · rintro ⟨c,e,h4⟩
    refine ⟨c,e,?_⟩
    intro g hd hn hs
    have hg : IsAbsIrreducible g := by
      obtain ⟨_,_,h,_⟩ := hn
      exact h.1
    obtain ⟨hx,hy⟩ := degrees_pos hg (by omega)
    obtain ⟨r,hr,ht⟩ := genus_eq_zero_of_isNonhyperbolic hx hy hn
    obtain ⟨m,H,p,hm,hH,_⟩ := h4 g r ht (by omega) (by omega) hs
    exact ⟨m,H,p,hm,hH⟩
  · rintro ⟨c,e,hhigh⟩
    refine ⟨1100*(max c 16)^4,(max e 1)*4,?_⟩
    intro g r ht hr hr' hs
    let N := (encodeDense g).length+1
    let S := (max c 16)*N^(max e 1)
    have hN : 1 ≤ N := Nat.succ_pos _
    have hlow : 16*N ≤ S := Nat.mul_le_mul (le_max_right _ _)
      (by simpa using Nat.pow_le_pow_right hN (le_max_right e 1))
    have hbudget : 1100*(max c 16)^4*N^(max e 1*4) = 1100*S^4 := by
      unfold S
      rw [mul_pow,← pow_mul,← mul_assoc]
    change ∃ (m H : ℕ) (p : Forms g m H),
      m ≤ 1100*(max c 16)^4*N^(max e 1*4) ∧ H.size ≤ 1100*(max c 16)^4*N^(max e 1*4) ∧
        Denominator p.C m r (1100*(max c 16)^4*N^(max e 1*4))
    rw [hbudget]
    by_cases hd : g.totalDegree ≤ 2
    · obtain ⟨m,H,p,hm,hH,hD⟩ := lemma4_low_degree g r hd ht hr hr' hs
      have ht' : 1100*(16*N)^4 ≤ 1100*S^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow _)
      exact ⟨m,H,p,hm.trans ht',hH.trans ht',hD.mono ht'⟩
    · have hnh : IsNonhyperbolic g := ⟨0,r,ht,by omega⟩
      obtain ⟨hx,hy⟩ := degrees_pos ht.1 (by omega)
      obtain ⟨m,H,p,hm,hH⟩ := hhigh g (by omega) hnh hs
      have he : c*N^e ≤ S := Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right hN (le_max_left _ _))
      obtain ⟨H',q,hH',hD⟩ := normalized_forms p hx hy ht hr hr' (hm.trans he) (hH.trans he)
      have hm' : m ≤ S := hm.trans he
      have hpow : S ≤ S^4 := by
        simpa using Nat.pow_le_pow_right (show 0 < S by omega) (by decide : 1 ≤ 4)
      exact ⟨m,H',q,by omega,hH',hD⟩

end Smale5.Paper
