/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.FormsChange

/-! # The three coordinate substitutions on page 3 of the manuscript -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper

private theorem eq_forms (A B : IntBivPoly)
    (h : ∀ u v : ℤ, evalInt A u v = evalInt B u v) : A = B := by
  apply sub_eq_zero.mp
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  unfold evalInt
  rw [map_sub]
  exact sub_eq_zero.mpr (h u v)

theorem one_factor {C : IntBivPoly} {m : ℕ} {a b c : ℤ}
    (h : ∀ u v, evalInt C u v = c*(a*u+b*v)^m) :
    linSubst b a (-a) b C =
      MvPolynomial.C (c*(a^2+b^2)^m) * varY^m := by
  apply eq_forms
  intro u v
  rw [evalInt_linSubst,h,show a*(b*u+a*v)+b*(-a*u+b*v) = (a^2+b^2)*v by ring,mul_pow]
  simp only [evalInt,varY,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Matrix.cons_val_one,Matrix.cons_val_zero,mul_assoc]

theorem two_factors {C : IntBivPoly} {i j : ℕ} {a b c d k : ℤ}
    (h : ∀ u v, evalInt C u v = k*(a*u+b*v)^i*(c*u+d*v)^j) :
    linSubst d (-b) (-c) a C =
      MvPolynomial.C (k*(a*d-b*c)^(i+j)) * varX^i * varY^j := by
  apply eq_forms
  intro u v
  rw [evalInt_linSubst,h,show a*(d*u+ -b*v)+b*(-c*u+a*v)=(a*d-b*c)*u by ring,
    show c*(d*u+ -b*v)+d*(-c*u+a*v)=(a*d-b*c)*v by ring,mul_pow,mul_pow]
  simp only [evalInt,varX,varY,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Matrix.cons_val_one,Matrix.cons_val_zero,pow_add]
  ring

theorem conjugate_factor {C : IntBivPoly} {e : ℕ} {a b c k : ℤ}
    (h : ∀ u v, evalInt C u v = k*(a*u^2+b*u*v+c*v^2)^e) :
    linSubst 1 (-b) 0 (2*a) C =
      MvPolynomial.C (k*a^e) * (varX^2 - MvPolynomial.C (b^2-4*a*c) * varY^2)^e := by
  apply eq_forms
  intro u v
  rw [evalInt_linSubst,h,show a*(1*u+ -b*v)^2+b*(1*u+ -b*v)*(0*u+2*a*v)+
    c*(0*u+2*a*v)^2 = a*(u^2-(b^2-4*a*c)*v^2) by ring,mul_pow]
  simp only [evalInt,varX,varY,map_mul,map_pow,map_sub,MvPolynomial.eval_C,
    MvPolynomial.eval_X,Matrix.cons_val_one,Matrix.cons_val_zero,mul_assoc]

theorem discriminant_size {a b c : ℤ} {L : ℕ}
    (ha : a.natAbs ≤ L) (hb : b.natAbs ≤ L) (hc : c.natAbs ≤ L) :
    (b^2-4*a*c).natAbs.size ≤ 2 * L.size + 5 := by
  have he : (b^2-4*a*c).natAbs ≤ L^2 + 4*L*L := by
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left hb 2)
      (Nat.mul_le_mul (Nat.mul_le_mul (by decide) ha) hc)
  have hc' := nat_size_mul_le 4 L
  have hc'' := nat_size_mul_le (4*L) L
  have hb' := nat_size_pow_le L 2
  have h4 : (4:ℕ).size = 3 := by decide
  exact (Nat.size_le_size he).trans ((nat_size_add_le _ _).trans (by omega))

theorem Forms.normalize {g : IntBivPoly} {m H : ℕ} (P : Forms g m H)
    (hc : (projRoots P.C).encard ≤ 2) :
    let L := denomFactorHeightBoundArb m H
    ∃ (Q : Forms g m (changeHeight m H (2*L))) (s : ℕ),
      Denominator Q.C m s (2*L.size + 5) := by
  intro L
  have hp : 1 ≤ L := denomFactorHeightBound_ge_one _ _
  have hn : P.C ≠ 0 := by
    intro h
    exact P.generic (by rw [h]; simp [dehomog])
  obtain ⟨x,y,hxy⟩ := exists_subset_pair_of_encard_le_two hc
  have fac := denom_factor_of_projRoots_subset_pair_arbDeg P.positive P.homC hn P.heightC hxy
  rcases fac with ⟨k,a,b,hk,_,ha,hb,hab,he⟩ |
    ⟨i,j,k,a,b,c,d,hi,hj,hs,hk,_,ha,hb,hc,hd,hdet,he⟩ |
    ⟨e,k,a,b,c,he',hm,hk,_,han,ha,hb,hc,hnq,he⟩
  · have hn' : a^2+b^2 ≠ 0 := by
      rcases hab with h|h <;> nlinarith [sq_pos_of_ne_zero h]
    have hdet : b*b-a*(-a) ≠ 0 := by rw [show b*b-a*(-a)=a^2+b^2 by ring]; exact hn'
    obtain ⟨Q,_,_,hQ⟩ := P.change b a (-a) b hdet (B := 2*L)
      (by change b.natAbs ≤ L at hb; omega) (by change a.natAbs ≤ L at ha; omega)
      (by rw [Int.natAbs_neg]; change a.natAbs ≤ L at ha; omega)
      (by change b.natAbs ≤ L at hb; omega)
    exact ⟨Q,1,_,mul_ne_zero hk (pow_ne_zero _ hn'),Or.inl ⟨rfl,hQ.trans (one_factor he)⟩⟩
  · have ht : a*d-b*c ≠ 0 := by rwa [mul_comm b c]
    have hn' : d*a-(-b)*(-c) ≠ 0 := by rw [neg_mul_neg,mul_comm d]; exact ht
    obtain ⟨Q,_,_,hQ⟩ := P.change d (-b) (-c) a hn' (B := 2*L)
      (hd.trans (by unfold L; omega)) (by rw [Int.natAbs_neg]; exact hb.trans (by unfold L; omega))
      (by rw [Int.natAbs_neg]; exact hc.trans (by unfold L; omega)) (ha.trans (by unfold L; omega))
    exact ⟨Q,2,_,mul_ne_zero hk (pow_ne_zero _ ht),
      Or.inr (Or.inl ⟨rfl,i,j,hi,hj,hs,hQ.trans (two_factors he)⟩)⟩
  · have ht : 1*(2*a)-(-b)*0 ≠ 0 := by simpa using han
    obtain ⟨Q,_,_,hQ⟩ := P.change 1 (-b) 0 (2*a) ht (B := 2*L)
      (by simp; omega) (by rw [Int.natAbs_neg]; exact hb.trans (by unfold L; omega))
      (by simp) (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by decide) ha)
    exact ⟨Q,2,_,mul_ne_zero hk (pow_ne_zero _ han),
      Or.inr (Or.inr ⟨rfl,e,_,he',hm.symm,hnq,discriminant_size ha hb hc,
        hQ.trans (conjugate_factor he)⟩)⟩

end Smale5.Paper
