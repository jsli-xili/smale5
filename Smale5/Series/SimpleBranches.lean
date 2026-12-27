/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Preparation
import Smale5.Series.VelocityDisks
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.Separable

/-! # Unramified formal roots above a split simple fiber -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {K : Type*} [Field K] {d : ℕ}

theorem simple_root_exists (F : Polynomial (PowerSeries K))
    (hsp : (F.map PowerSeries.constantCoeff).Splits)
    (hsep : (F.map PowerSeries.constantCoeff).Separable)
    (hp : 0 < (F.map PowerSeries.constantCoeff).natDegree) :
    ∃ r : PowerSeries K, F.eval r = 0 := by
  obtain ⟨x,hx⟩ := hsp.exists_eval_eq_zero (degree_ne_of_natDegree_ne hp.ne')
  have hn : (F.map PowerSeries.constantCoeff).derivative.eval x ≠ 0 := by
    obtain ⟨a,b,he⟩ := hsep
    intro hz
    have := congrArg (eval x) he
    rw [eval_add,eval_mul,eval_mul,hx,hz,mul_zero,mul_zero,add_zero,eval_one] at this
    exact zero_ne_one this
  obtain ⟨g,hm,hl,hr,hg⟩ := smaller_factor (d := 2) (taylor (PowerSeries.C x) F)
    (by rw [map_taylor,PowerSeries.constantCoeff_C,taylor_coeff_zero,hx])
    ⟨1,by decide,by rw [map_taylor,PowerSeries.constantCoeff_C,taylor_coeff_one]; exact hn⟩
  have he := hm.eq_X_add_C (show g.natDegree = 1 by omega)
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨-g.coeff 0 + PowerSeries.C x,?_⟩
  rw [← taylor_eval,hQ,eval_mul]
  have hz : g.eval (-g.coeff 0) = 0 := by
    conv_lhs => arg 2; rw [he]
    simp
  rw [hz,zero_mul]

theorem simple_split {F : Polynomial (PowerSeries K)} (hf : F.Monic)
    (hd : F.natDegree = d) (hsp : (F.map PowerSeries.constantCoeff).Splits)
    (hsep : (F.map PowerSeries.constantCoeff).Separable) :
    ∃ r : Fin d → PowerSeries K, F = branchPoly r := by
  induction d generalizing F with
  | zero =>
    have h1 := hf.degree_le_zero_iff_eq_one.mp (natDegree_eq_zero_iff_degree_le_zero.mp hd)
    exact ⟨fun _ => 0,by simp [branchPoly,h1]⟩
  | succ d ih =>
    obtain ⟨x,hx⟩ := simple_root_exists F hsp hsep (by rw [hf.natDegree_map,hd]; omega)
    obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr (show IsRoot F x from hx)
    have hmon : G.Monic := (monic_X_sub_C x).of_mul_monic_left (hG ▸ hf)
    have hdeg := (monic_X_sub_C x).natDegree_mul hmon
    rw [← hG,natDegree_X_sub_C,hd] at hdeg
    have hv : G.map PowerSeries.constantCoeff ∣ F.map PowerSeries.constantCoeff := by
      rw [hG,Polynomial.map_mul]
      exact dvd_mul_left _ _
    obtain ⟨r,hr⟩ := ih hmon (by omega)
      (hsp.of_dvd (hf.map _).ne_zero hv) (hsep.of_dvd hv)
    refine ⟨Fin.cons x r,?_⟩
    rw [hG,hr,branchPoly,branchPoly,Fin.prod_univ_succ]
    simp

theorem formal_split {F : Polynomial (Polynomial K)} [CharZero K]
    (hf : F.Monic) (hd : F.natDegree = d)
    (hsp : (F.map (evalRingHom 0)).Splits)
    (hne : (discrRes F d).eval 0 ≠ 0) :
    ∃ r : Fin d → PowerSeries K, F.map coeToPowerSeries.ringHom = branchPoly r := by
  have he : (F.map coeToPowerSeries.ringHom).map PowerSeries.constantCoeff =
      F.map (evalRingHom 0) := by
    ext1 j
    rw [coeff_map,coeff_map,coeff_map,coeToPowerSeries.ringHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff,coeff_coe,coeff_zero_eq_eval_zero]; rfl
  refine simple_split (hf.map _) ((hf.natDegree_map _).trans hd) (by rwa [he]) ?_
  rw [he]
  change evalRingHom (0 : K) (discrRes F d) ≠ 0 at hne
  rw [discrRes_map,discrRes] at hne
  have hD := (hf.natDegree_map (evalRingHom 0)).trans hd
  rw [← hD,← natDegree_derivative] at hne
  rw [separable_def]
  exact of_not_not fun h => hne (resultant_eq_zero_iff.mpr ⟨Or.inl (hf.map _).ne_zero,h⟩)

end Smale5.TameBranches
