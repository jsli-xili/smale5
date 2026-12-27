/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ResidueNewton

/-! # Transport of the reduced root to a Newton face

In the residue field, choose a b-th root of T and divide the given root by its a-th
power. The chosen parameter need not generate the entire Laurent series extension.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResidueNewton
open Polynomial
variable {κ L : Type*} [Field κ] [Field L]

local instance {E : Type*} [Field E] (W : ValuationSubring E) :
    IsLocalRing W.toSubring := W.isLocalRing

def polyLift (σ : LaurentSeries κ →+* L) : κ[X] →+* L :=
  σ.comp ((algebraMap (PowerSeries κ) (LaurentSeries κ)).comp
    Polynomial.coeToPowerSeries.ringHom)

/-- The transported root, its reduction and the parameter are all witnessed in
one valuation ring. The last equality concerns the transformed polynomial itself. -/
def TransformedRoot (σ : LaurentSeries κ →+* L) (α : L)
    (G : Polynomial (Polynomial κ)) (d a b : ℕ) : Prop :=
  ∃ (W : ValuationSubring L) (g : PowerSeries κ →+* W.toSubring)
      (s z : W.toSubring),
    W.toSubring.subtype.comp g = σ.comp (algebraMap (PowerSeries κ) (LaurentSeries κ)) ∧
    IsLocalHom g ∧ s ≠ 0 ∧ s ^ b = g PowerSeries.X ∧
    IsLocalRing.residue W.toSubring s = 0 ∧
    (z : L) * (s : L) ^ a = α ∧
    (scaled (g.comp PowerSeries.C) s G d a b).eval z = 0 ∧
    let r := (IsLocalRing.residue W.toSubring).comp (g.comp PowerSeries.C)
    ((scaled (RingHom.id κ) 0 G d a b).map r).eval (IsLocalRing.residue W.toSubring z) = 0

theorem transformedRoot_of_face [IsAlgClosed L]
    (σ : LaurentSeries κ →+* L) (α : L)
    {G : Polynomial (Polynomial κ)} {d a b : ℕ}
    (hmon : G.Monic) (hdeg : G.natDegree = d) (hf : OnFace G d a b)
    (hroot : (G.map (polyLift σ)).eval α = 0) :
    TransformedRoot σ α G d a b := by
  classical
  let u := σ.comp (algebraMap (PowerSeries κ) (LaurentSeries κ))
  obtain ⟨W, hw, hloc⟩ := IsLocalRing.exists_factor_valuationRing u
  let g := u.codRestrict W.toSubring hw
  have hcomp : W.toSubring.subtype.comp g = u := rfl
  letI : IsLocalHom g := hloc
  letI : IsFractionRing W.toSubring L := inferInstanceAs (IsFractionRing W L)
  have hT : u PowerSeries.X ≠ 0 := by
    intro hz
    apply PowerSeries.X_ne_zero (R := κ)
    apply IsFractionRing.injective (PowerSeries κ) (LaurentSeries κ)
    apply σ.injective
    rw [map_zero, map_zero]
    exact hz
  obtain ⟨S, hS⟩ := IsAlgClosed.exists_pow_nat_eq (u PowerSeries.X) hf.1
  have hSne : S ≠ 0 := by
    intro hs
    apply hT
    rw [← hS, hs, zero_pow hf.1.ne']
  have hint : IsIntegral W.toSubring (S ^ b) := by
    rw [hS]
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨g PowerSeries.X, rfl⟩
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hf.1 hint
  change (s : L) = S at hs
  have hspow : s ^ b = g PowerSeries.X := by
    apply W.toSubring.subtype_injective
    rw [map_pow]
    change (s : L) ^ b = u PowerSeries.X
    rw [hs, hS]
  have hsne : s ≠ 0 := by
    intro hz
    exact hSne (hs.symm.trans (congrArg W.toSubring.subtype hz))
  let res := IsLocalRing.residue W.toSubring
  have hsres : res s = 0 := by
    have h : res s ^ b = 0 := by
      rw [← map_pow, hspow]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr
        (map_nonunit g _ (by
          change ¬ IsUnit (PowerSeries.X : PowerSeries κ)
          rw [PowerSeries.isUnit_iff_constantCoeff]
          simp))
    exact eq_zero_of_pow_eq_zero h
  let f := g.comp PowerSeries.C
  let i := W.toSubring.subtype
  have hρ : eval₂RingHom (i.comp f) (S ^ b) = polyLift σ := by
    apply Polynomial.ringHom_ext
    · intro x
      rw [coe_eval₂RingHom, eval₂_C]
      change u (PowerSeries.C x) = u ((C x : κ[X]) : PowerSeries κ)
      rw [Polynomial.coe_C]
    · rw [coe_eval₂RingHom, eval₂_X, hS]
      change u PowerSeries.X = u ((X : κ[X]) : PowerSeries κ)
      rw [Polynomial.coe_X]
  let P := scaled f s G d a b
  let Z := α / S ^ a
  have hZ : Z * S ^ a = α := div_mul_cancel₀ _ (pow_ne_zero _ hSne)
  have hPZ : (P.map i).eval Z = 0 := by
    apply (mul_eq_zero.mp (show (P.map i).eval Z * S ^ (d*a) = 0 from ?_)).resolve_right
      (pow_ne_zero _ hSne)
    unfold P
    rw [scaled_map]
    change (scaled (i.comp f) (s : L) G d a b).eval Z * S ^ (d*a) = 0
    rw [hs, scaled_eval _ _ _ hdeg hf, hρ, hZ, ← eval_map]
    exact hroot
  have hZi : IsIntegral W.toSubring Z := by
    refine ⟨P, (scaled_monic_degree f s hmon hdeg a b).1, ?_⟩
    rw [← eval_map]
    exact hPZ
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hZi
  change (z : L) = Z at hz
  have hPz : P.eval z = 0 := by
    apply W.toSubring.subtype_injective
    rw [map_zero, ← eval_map_apply]
    change (P.map i).eval (z : L) = 0
    rw [hz, hPZ]
  refine ⟨W, g, s, z, hcomp, hloc, hsne, hspow, hsres, ?_, hPz, ?_⟩
  · rw [hz, hs, hZ]
  · have h := congrArg res hPz
    rw [map_zero, ← eval_map_apply] at h
    unfold P at h
    rw [scaled_map, hsres] at h
    change ((scaled (RingHom.id κ) 0 G d a b).map (res.comp f)).eval (res z) = 0
    rw [scaled_map, map_zero]
    exact h

end Smale5.ResidueNewton
