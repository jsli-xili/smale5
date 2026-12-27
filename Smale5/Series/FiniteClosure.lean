/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CollisionTransfer
import Smale5.Series.FiniteRealization
import Smale5.Series.RestrictValuation
import Smale5.Series.Tame.Nonunit

/-!
# Excluding every finite split corner from lower-degree integrality

The algebraic closure is used to minimize a radius. A single finite
extension then realizes all coefficients and the split special fiber.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial NumberField IsDedekindDomain ResultantPrecision CubicDisk
variable {d ν a : ℕ}

theorem visible_extension {K E Γ Γ' : Type*} [Field K] [Field E]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
    {v : Valuation K Γ} {w : Valuation E Γ'} {f : K →+* E}
    (hv : v.IsEquiv (w.comap f))
    {F : Polynomial (Polynomial K)} (hf : FiniteSplitCorner v F d ν a)
    (hw : v (d.factorial : K) = 1) :
    Visible w (mapBivPoly f F) d ∧ GoodBoundary w (mapBivPoly f F) d := by
  let G := mapBivPoly f F
  have hc (j n : ℕ) : w ((G.coeff j).coeff n) = (w.comap f) ((F.coeff j).coeff n) :=
    congrArg w (mapBivPoly_coeff f F j n)
  have he (n : ℕ) : w ((discrRes G d).coeff n) = (w.comap f) ((res F d).coeff n) :=
    congrArg w (ResultantPrecision.map_res (d := d) f F n).symm
  constructor
  · refine ⟨hf.monic.map (mapRingHom f),(hf.monic.natDegree_map _).trans hf.degree,
      ?_,?_,?_,?_⟩
    · intro j n
      exact (hc j n).trans_le (hv.le_one_iff_le_one.mp (hf.integral j n))
    · ext1 n
      rw [mapBivPoly_coeff,hf.traceZero,coeff_zero,map_zero,coeff_zero]
    · obtain ⟨i,hi,hu⟩ := hf.bottom
      exact ⟨i,hi,(hc i _).trans (hv.eq_one_iff_eq_one.mp hu)⟩
    · obtain ⟨i,hi,hu⟩ := hf.top
      exact ⟨i,hi,_,Nat.mul_pos (Nat.sub_pos_of_lt hi) hf.pos,
        (hc i _).trans (hv.eq_one_iff_eq_one.mp hu)⟩
  · have hpeak : Peak w (discrRes G d) ν := by
      unfold Peak
      rw [he]
      refine ⟨hv.pos_iff.mp (zero_lt_iff.mpr (v.ne_zero_iff.mpr hf.strict.1)),
        hv.lt_one_iff_lt_one.mp (finite_corner_nonunit hw hf),?_⟩
      intro i hi
      rw [he]
      apply hv.lt_iff_lt.mp
      rcases lt_or_gt_of_ne hi with h|h
      · rw [hf.strict.2.1 i h,map_zero]
        exact zero_lt_iff.mpr (v.ne_zero_iff.mpr hf.strict.1)
      · exact hf.strict.2.2 i h
    intro x hx
    have hh := peak_eval w hpeak hx
    refine ⟨w.ne_zero_iff.mp (hpeak.1.trans_eq hh.symm).ne',fun n => ?_⟩
    rw [hh]
    rcases eq_or_ne n ν with rfl|hn
    · exact le_rfl
    · exact (hpeak.2.2 n hn).le

def AllIntegralAtUnit (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)),
    w.valuation L (d.factorial : L) = 1 → IntegralAtUnit (w.valuation L) d

theorem finite_exclusion_of_integral_at_unit (hd : 2 ≤ d) (hi : AllIntegralAtUnit d) :
    FiniteSplitExclusion d := by
  intro K _ _ v hw F ν a hf
  let E := AlgebraicClosure K
  let f := algebraMap K E
  obtain ⟨W,hW⟩ := extend_place (v.valuation K) f
  obtain ⟨hG,hb⟩ := visible_extension hW hf hw
  have hfac : W.valuation (d.factorial : E) = 1 := by
    rw [← map_natCast f]
    exact hW.eq_one_iff_eq_one.mp hw
  obtain ⟨P,hP⟩ := bad_fiber_exists W.valuation hd hG hfac hb
  obtain ⟨L,hL,Q,hQ,hsp⟩ := finite_realization (K := K) P
  let _ : FiniteDimensional K L := hL
  let _ : NumberField L := NumberField.of_module_finite K L
  let g := L.val.toRingHom
  have hnt : (W.valuation.comap g).IsNontrivial := by
    obtain ⟨y,hy⟩ := Valuation.IsNontrivial_iff_exists_one_lt.mp
      (inferInstance : (v.valuation K).IsNontrivial)
    exact Valuation.IsNontrivial_iff_exists_one_lt.mpr
      ⟨algebraMap K L y,hW.one_lt_iff_one_lt.mp hy⟩
  obtain ⟨w,hwe⟩ := finite_place (W.valuation.comap g) hnt
  have hfw : w.valuation L (d.factorial : L) = 1 := by
    apply hwe.eq_one_iff_eq_one.mpr
    change W.valuation (g _) = 1
    rwa [map_natCast]
  have hbad : BadFiber (w.valuation L) Q d :=
    badFiber_of_map hwe (by rw [show g = L.val.toRingHom from rfl,hQ]; exact hP)
  exact no_bad_fiber (w.valuation L) (hi L w hfw) hbad hsp

end Smale5.TameBranches
