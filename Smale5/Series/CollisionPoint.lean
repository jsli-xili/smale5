/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.LiftRadical
import Smale5.Series.ShiftDivisor
import Smale5.Series.TranslationDescent
import Smale5.Series.MonomialRigidity

/-!
# A nonzero collision point, even when the ordinary resultant vanishes

The first nonzero coefficient of the translated resultant has a
nonzero zero on the parameter line. The proof passes to a monic
separable divisor, centers it, and descends constancy to the original
polynomial including all its multiplicities.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] [IsAlgClosed k]
    {F : Polynomial (Polynomial k)} {d : ℕ}

theorem shift_degree_tame (hf : F.Monic) (hd : F.natDegree = d)
    (hk : (d.factorial : k) ≠ 0) :
    (shiftRes F d).coeff d = discrRes F d := by
  obtain ⟨e,he,_,r,hs⟩ := split_after_ramification (hf.map coeToPowerSeries.ringHom)
    ((hf.natDegree_map _).trans hd) hk
  have hs' : F.map (toDisk k he) = branchPoly r := by
    rw [toDisk,← Polynomial.map_map]; exact hs
  apply toDisk_injective he
  rw [← coeff_map,shiftRes_map,discrRes_map,hs',shiftRes_at_degree]
  rfl

theorem collision_point (hf : F.Monic) (hd : F.natDegree = d)
    (ht : F.coeff (d-1) = 0) (hb : ∃ j < d, (F.coeff j).coeff 0 ≠ 0)
    (hk : (d.factorial : k) ≠ 0) (hv : F ∉ lifts C) :
    ∃ x : k, x ≠ 0 ∧ (shiftRes F d).trailingCoeff.eval x = 0 := by
  have hd0 : 0 < d := by obtain ⟨i,hi,_⟩ := hb; omega
  obtain ⟨P,hp,hpos,hle,hdiv,⟨N,hN⟩,hne⟩ := separable_part hf hd hd0 hk
  have hkp := tame_lower hk hle
  have hdvd := trailing_divisor (shift_divisor hp hf hdiv)
  rw [shift_lead_separable hp hkp hne,hd] at hdvd
  by_contra! hno
  have hnz (x : k) (hx : x ≠ 0) : (discrRes P P.natDegree).eval x ≠ 0 := by
    intro hz
    obtain ⟨q,hq⟩ := hdvd
    exact hno x hx (by rw [hq,eval_mul,hz,zero_mul])
  obtain ⟨s,hs⟩ := centered_parameter hp hpos (tame_cast hk hpos hle)
  have he : discrRes (taylor s P) P.natDegree = discrRes P P.natDegree := by
    rw [← shift_degree_tame (shift_monic hp s) (natDegree_taylor _ _) hkp,
      shift_translate hp,shift_degree_tame hp rfl hkp]
  have hlow := bottom_survives hf hd ht (tame_cast hk hd0 le_rfl) hb hp hN s
  have hmono := he.trans (only_zero_root hne hnz)
  have hc := monomial_rows_constant (shift_monic hp s) (natDegree_taylor _ _) hs hlow
    hkp (leadingCoeff_ne_zero.mpr hne) hmono
  exact hv (descend_constant hf hd hd0 ht (tame_cast hk hd0 le_rfl) hp hN s
    (constant_rows_lift hc))

end Smale5.TameBranches
