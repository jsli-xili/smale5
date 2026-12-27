/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GaussPrime
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Descent of constant denominators from the vertical localization -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open PowerSeries IsDiscreteValuationRing
open scoped PowerSeries
variable {E : Type*} [Field E]

theorem divides_in_base {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Algebra R E] (hi : Function.Injective (algebraMap R E)) {a b : R} {z : E}
    (hz : IsIntegral R z) (he : algebraMap R E b = algebraMap R E a * z) : a ∣ b := by
  by_cases ha : a = 0
  · rw [ha,map_zero,zero_mul,← map_zero (algebraMap R E)] at he
    rw [hi he]
    exact dvd_zero _
  let F := FractionRing R
  let f : F →ₐ[R] E := {
    toRingHom := IsFractionRing.lift hi
    commutes' := IsFractionRing.lift_algebraMap hi
  }
  let x := algebraMap R F b / algebraMap R F a
  have he' : f x = z := by
    have hn : algebraMap R E a ≠ 0 := (map_ne_zero_iff _ hi).mpr ha
    unfold x
    rw [map_div₀,f.commutes,f.commutes,he,mul_comm,mul_div_cancel_right₀ _ hn]
  have hx : IsIntegral R x := (isIntegral_algHom_iff f f.injective).mp (he'.symm ▸ hz)
  obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  refine ⟨c,hi ?_⟩
  rw [map_mul,he,← he',← hc,f.commutes]

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem vertical_cancel {a : O} (ha : a ≠ 0) {b : O⟦X⟧}
    (h : algebraMap O⟦X⟧ (GaussDVR O) (C a) ∣ algebraMap O⟦X⟧ (GaussDVR O) b) :
    C a ∣ b := by
  let R := GaussDVR O
  let u := algebraMap O⟦X⟧ R
  have hi : Function.Injective u :=
    IsLocalization.injective _ (vertical O).primeCompl_le_nonZeroDivisors
  obtain ⟨x,hx⟩ := h
  obtain ⟨⟨t,s⟩,ht⟩ := IsLocalization.surj (vertical O).primeCompl x
  have hdiv : C a ∣ b * (s : O⟦X⟧) := by
    refine ⟨t,hi ?_⟩
    change x * u s.val = u t at ht
    change u b = u (C a) * x at hx
    rw [map_mul,hx,mul_assoc,ht,map_mul]
  obtain ⟨p,hp⟩ := exists_irreducible O
  obtain ⟨n,hn⟩ := associated_pow_irreducible ha hp
  have hprime : Prime (C p) := by
    rw [← Ideal.span_singleton_prime ((map_ne_zero_iff _ C_injective).mpr hp.ne_zero),
      ← vertical_span hp]
    exact vertical_prime
  have hsn : ¬ C p ∣ s.val := by
    intro hs
    apply s.property
    exact (vertical_span hp).symm.le (Ideal.mem_span_singleton.mpr hs)
  have hd : C a ∣ (C p)^n := by rw [← map_pow]; exact map_dvd _ hn.dvd
  have hd' : (C p)^n ∣ C a := by rw [← map_pow]; exact map_dvd _ hn.symm.dvd
  exact hd.trans (hprime.pow_dvd_of_dvd_mul_right n hsn (hd'.trans hdiv))

end Smale5.WildBranches
