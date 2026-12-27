/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # The vertical prime of a formal disk and its Gauss DVR -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open PowerSeries IsLocalRing IsDiscreteValuationRing
open scoped PowerSeries

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def vertical (O : Type*) [CommRing O] [IsLocalRing O] : Ideal O⟦X⟧ :=
  RingHom.ker (PowerSeries.map (residue O))

instance vertical_prime : (vertical O).IsPrime := RingHom.ker_isPrime _

theorem mem_vertical {f : O⟦X⟧} :
    f ∈ vertical O ↔ ∀ i, coeff i f ∈ maximalIdeal O := by
  change PowerSeries.map (residue O) f = 0 ↔ _
  constructor
  · intro h i
    rw [← residue_eq_zero_iff,← coeff_map,h,map_zero]
  · intro h
    ext i
    rw [coeff_map,map_zero,residue_eq_zero_iff]
    exact h i

theorem vertical_span {p : O} (hp : Irreducible p) :
    vertical O = Ideal.span {C p} := by
  ext f
  rw [mem_vertical,(irreducible_iff_uniformizer p).mp hp,Ideal.mem_span_singleton]
  simp only [Ideal.mem_span_singleton]
  constructor
  · intro h
    choose b hb using h
    exact ⟨PowerSeries.mk b,by ext i; rw [coeff_C_mul,coeff_mk,hb]⟩
  · rintro ⟨a,rfl⟩ i
    rw [coeff_C_mul]
    exact dvd_mul_right _ _

abbrev GaussDVR (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :=
  Localization.AtPrime (vertical O)

theorem gauss_dvr (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsDiscreteValuationRing (GaussDVR O) := by
  obtain ⟨p,hp⟩ := exists_irreducible O
  let R := GaussDVR O
  let u := algebraMap O⟦X⟧ R
  have he : maximalIdeal R = Ideal.span {u (C p)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (vertical O) R]
    exact (congrArg (Ideal.map u) (vertical_span hp)).trans (by rw [Ideal.map_span,Set.image_singleton])
  have hi : Function.Injective u :=
    IsLocalization.injective _ (vertical O).primeCompl_le_nonZeroDivisors
  have hn : u (C p) ≠ 0 := (map_ne_zero_iff _ hi).mpr
    ((map_ne_zero_iff _ C_injective).mpr hp.ne_zero)
  have hnf : ¬IsField R := by
    intro h
    obtain ⟨b,hb⟩ := h.mul_inv_cancel hn
    have hu : u (C p) ∈ maximalIdeal R := he.symm ▸ Ideal.mem_span_singleton_self _
    exact (show ¬IsUnit (u (C p)) from hu) (IsUnit.of_mul_eq_one _ hb)
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (vertical O).primeCompl R inferInstance
  have hpr : (maximalIdeal R).IsPrincipal := ⟨_,he⟩
  exact ((IsDiscreteValuationRing.TFAE R hnf).out 5 1).mp hpr

theorem gauss_nonunit {m : ℕ} (hm : ¬ IsUnit (m : O)) :
    ¬ IsUnit (m : GaussDVR O) := by
  rw [← map_natCast (algebraMap O⟦X⟧ (GaussDVR O)),IsLocalization.AtPrime.isUnit_to_map_iff
    (GaussDVR O) (vertical O)]
  have he : (m : O⟦X⟧) ∈ vertical O := by
    change PowerSeries.map (residue O) _ = 0
    rw [← map_natCast (PowerSeries.C (R := O)),PowerSeries.map_C,
      (residue_eq_zero_iff _).mpr hm,map_zero]
  exact fun h => h he

end Smale5.WildBranches
