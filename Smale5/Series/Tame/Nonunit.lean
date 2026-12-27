/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.MonomialRigidity
import Smale5.Series.Cubic.Reduction
import Smale5.Series.Tame.Ratio

/-! # The unit-leading case is impossible for a split tame corner of any degree -/
set_option autoImplicit false
noncomputable section
namespace Smale5
open Polynomial TameBranches ResultantPrecision

namespace TameBranches
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ} {G : Polynomial (Polynomial K)} {d ν a : ℕ}

theorem finite_corner_nonunit (hw : v (d.factorial : K) = 1)
    (hf : FiniteSplitCorner v G d ν a) : v ((res G d).coeff ν) < 1 := by
  obtain ⟨H,hH,hm,hd,hcoe⟩ := finite_residue v hf
  let P := mapBivPoly (reduce v) H
  have hp : P.Monic := hm.map (mapRingHom (reduce v))
  have hpd : P.natDegree = d := (hm.natDegree_map (mapRingHom (reduce v))).trans hd
  have ht : P.coeff (d-1) = 0 := by
    ext1 n
    rw [coeff_zero]
    by_contra hn
    have hu := (hcoe (d-1) n).mp hn
    rw [hf.traceZero,coeff_zero,map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨i,hi,hu⟩ := hf.bottom
  have hb : ∃ j < d, (P.coeff j).coeff 0 ≠ 0 := ⟨i,hi,(hcoe i 0).mpr hu⟩
  have he (n : ℕ) : (res P d).coeff n ≠ 0 ↔ v ((res G d).coeff n) = 1 := by
    unfold P
    rw [← map_res, reduce_ne_zero]
    have he := map_res (d := d) v.valuationSubring.subtype H n
    rw [hH] at he
    rw [← he]
    rfl
  have hle : v ((res G d).coeff ν) ≤ 1 := by
    have he := map_res (d := d) v.valuationSubring.subtype H ν
    rw [hH] at he
    rw [← he]
    exact (Valuation.mem_valuationSubring_iff v _).mp (Subtype.property _)
  let u := (res P d).coeff ν
  have hmono : discrRes P d = C u * X^ν := by
    ext1 n
    rw [coeff_C_mul_X_pow]
    by_cases hn : n = ν
    · subst n
      rw [ite_eq_left rfl]; rfl
    rw [ite_eq_right hn]
    by_contra hne
    have hv := (he n).mp hne
    rcases lt_or_gt_of_ne hn with h | h
    · rw [hf.strict.2.1 n h,map_zero] at hv
      exact zero_ne_one hv
    · exact (hf.strict.2.2 n h).not_ge (hle.trans_eq hv.symm)
  refine lt_of_le_of_ne hle ?_
  intro hunit
  obtain ⟨j,hj,hpos⟩ := hf.top
  exact (hcoe _ _).mpr hpos (monomial_rows_constant hp hpd ht hb (tame_residue v hw)
    ((he ν).mpr hunit) hmono j _ (Nat.mul_pos (Nat.sub_pos_of_lt hj) hf.pos))

theorem BranchChart.more_than_diagonal (b : BranchChart v G d)
    (hw : v (d.factorial : K) = 1) (hf : FiniteSplitCorner v G d ν a) :
    d < eqCount b.r :=
  lt_of_le_of_ne (degree_le_eqCount _) (fun he =>
    (finite_corner_nonunit hw hf).ne ((b.eqCount_unit_iff hf).mp he.symm))

end TameBranches

namespace ResidueNewton
variable {d : ℕ}

/-- The series-level conclusion holds even without decay. -/
theorem split_discriminant_nonunit (M : StrictUnitLeadingCornerModel d)
    (hs : SplitCorner M) :
    M.w.valuation M.L (seriesDiscCoeff M.c₁ d M.ν) < 1 := by
  obtain ⟨P,hP,u,hu,hres⟩ := corner_reduced_resultant_monomial M
  apply hu.mp
  by_contra hn
  obtain ⟨hm,hd,ht⟩ := reduction_monic_depressed M hP
  let f := algebraMap (Constants M) (AlgebraicClosure (Constants M))
  let Q := mapBivPoly f P
  have hqm : Q.Monic := hm.map (mapRingHom f)
  have hqd : Q.natDegree = d := (hm.natDegree_map (mapRingHom f)).trans hd
  have hqt : Q.coeff (d-1) = 0 := by
    ext1 n
    unfold Q
    rw [mapBivPoly_coeff,ht,coeff_zero,coeff_zero,map_zero]
  have hv (j : ℕ) (hj : j < d) (i : ℕ) (hx : M.w.valuation M.L (M.c₁ j i) = 1) :
      (Q.coeff j).coeff i ≠ 0 := by
    unfold Q
    rw [mapBivPoly_coeff]
    exact (_root_.map_ne_zero _).mpr ((coeff_nonzero_iff_unit M hP hj i).mpr hx)
  obtain ⟨i,hi,h0⟩ := hs.2
  have hb : ∃ j < d, (Q.coeff j).coeff 0 ≠ 0 := ⟨i,hi,hv i hi 0 h0⟩
  have hmono : discrRes Q d = C (f u) * X^M.ν := by
    change discrRes (P.map (mapRingHom f)) d = _
    rw [← discrRes_map,discrRes,hres,map_mul,map_pow]
    simp
  have hfac : (d.factorial : AlgebraicClosure (Constants M)) ≠ 0 :=
    tame_residue (M.w.valuation M.L) M.hwfac
  obtain ⟨j,hj,k,hk,hku⟩ := M.htop_unit
  have hpos : 0 < k := by
    have hh := Nat.mul_pos (Nat.sub_pos_of_lt hj) M.ha
    rw [← hk] at hh
    exact Nat.pos_of_mul_pos_left hh
  exact hv j hj k hku (monomial_rows_constant hqm hqd hqt hb hfac
    ((_root_.map_ne_zero f).mpr hn) hmono j k hpos)

end ResidueNewton
end Smale5
