/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Shear
import Smale5.Rational.FullY
import Smale5.Paper.OneCoordinate

/-! # From the branch estimate to the full rational-point Lemma 4
The shear and its inverse are defined over ℚ. This argument uses neither
an integral point on the source curve nor a bound for the given rational point.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial


private theorem back_bound {k c e n m : ℕ} (h : m ≤ 80*n^4) (hk : k ≤ n) (hn : 1 ≤ n) :
    c*m^e+k+3 ≤ (c*80^e+4)*n^(4*e+1) := by
  have he : c*m^e ≤ c*80^e*n^(4*e+1) := by
    refine (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h e)).trans ?_
    rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_succ _))
  have hl : n ≤ n^(4*e+1) := by
    simpa using Nat.pow_le_pow_right hn (show 1 ≤ 4*e+1 by omega)
  rw [add_mul]
  omega

theorem affine_of_branches (hb : BranchCommonDenomHyp) : HigherAffine := by
  obtain ⟨c,e,hFY⟩ := bounded_fullY hb
  refine ⟨c*80^e+4,4*e+1,?_⟩
  intro g hd3 hnh
  rintro ⟨x₀,y₀,hns⟩
  have hg : IsAbsIrreducible g := by
    obtain ⟨_,_,ht,_⟩ := hnh
    exact ht.1
  obtain ⟨k, hk, hg₀_irred, hg₀_td, hg₀_degX, hg₀_degY, _hYdeg, _hYlc, hg₀_Yd, hg₀_nh,
    hg₀_enc, _, _⟩ :=
    exists_monicY_shear_reduction hg (by omega : 2 ≤ g.totalDegree) hnh
  have hg₀_degY1 : 1 ≤ (shearPoly (k : ℤ) g).degreeOf 1 := by omega
  have hg₀_td3 : 3 ≤ (shearPoly (k : ℤ) g).totalDegree := by omega
  have hg₀_Yd' : (shearPoly (k : ℤ) g).coeff (Finsupp.single 1 (shearPoly (k : ℤ) g).totalDegree) ≠ 0 := by
    rw [hg₀_td]; exact hg₀_Yd

  obtain ⟨m,H,p,hm,hh⟩ := hFY _ hg₀_irred hg₀_degX hg₀_degY1 hg₀_td3 hg₀_Yd' hg₀_nh
    ⟨_,_,smooth_shear (k:ℤ) hns⟩
  obtain ⟨x,y,hx,hy,hon,hgen⟩ := recover_shear k p hm hh
  have hk' : k ≤ (encodeDense g).length+1 :=
    hk.trans ((Machine.totalDegree_le_encodeDense_length g).trans (Nat.le_succ _))
  have h := back_bound (c := c) (e := e) hg₀_enc hk' (Nat.succ_pos _)
  exact ⟨x,y,hx.mono h,hy.mono h,hon,hgen⟩

theorem lemma4_of_prefix (h : BranchInitialPrefixHyp) : Lemma4 :=
  lemma4_iff_affine.mpr (affine_of_branches (branchCommonDenomHyp_of_initial_prefix_bound h))

theorem higher_one_of_prefix (h : BranchInitialPrefixHyp) : HigherOne :=
  lemma4_iff_one.mp (lemma4_of_prefix h)

end Smale5.Paper
