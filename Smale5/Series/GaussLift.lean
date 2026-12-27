/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GaussPrime
import Mathlib.Tactic.Ring

/-! # Lifting the disk embedding and its derivation to the Gauss valuation ring -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open scoped PowerSeries
variable {O E : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] (g : O⟦X⟧ →+* E) (hg : Function.Injective g)

include hg in
theorem lift_vertical :
    ∃ f : GaussDVR O →+* E, Function.Injective f ∧
      ∀ a : O⟦X⟧, f (algebraMap O⟦X⟧ (GaussDVR O) a) = g a := by
  let R := GaussDVR O
  let S := (vertical O).primeCompl
  have hi : Function.Injective (algebraMap O⟦X⟧ R) :=
    IsLocalization.injective _ (vertical O).primeCompl_le_nonZeroDivisors
  have h (s : S) : IsUnit (g s.val) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff g hg).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ((vertical O).primeCompl_le_nonZeroDivisors s.property)))
  refine ⟨IsLocalization.lift h,?_,fun a => IsLocalization.lift_eq h a⟩
  rw [IsLocalization.lift_injective_iff]
  exact fun a b => hi.eq_iff.trans hg.eq_iff.symm

include hg in
theorem stable_vertical (f : GaussDVR O →+* E)
    (hf : ∀ a : O⟦X⟧, f (algebraMap O⟦X⟧ (GaussDVR O) a) = g a)
    (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
    (hA : ∀ a : O⟦X⟧, ∃ a' : O⟦X⟧, D (g a) = g a') :
    ∀ x, ∃ y, D (f x) = f y := by
  let R := GaussDVR O
  let u := algebraMap O⟦X⟧ R
  have hu (a : O⟦X⟧) : f (u a) = g a := hf a
  intro x
  obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj (vertical O).primeCompl x
  change x * u s.val = u a at he
  obtain ⟨b,hb⟩ := hA a
  obtain ⟨t,ht⟩ := hA s.val
  obtain ⟨w,hw⟩ := (IsLocalization.map_units R s).exists_right_inv
  change u s.val * w = 1 at hw
  have hn := (map_ne_zero_iff g hg).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp ((vertical O).primeCompl_le_nonZeroDivisors s.property))
  have he' := congrArg (fun z => D (f z)) he
  simp only [map_mul,hu,hD,hb,ht] at he'
  refine ⟨(u b - x * u t)*w,?_⟩
  apply mul_right_cancel₀ hn
  rw [← hu s.val,← map_mul,mul_assoc,mul_comm w,hw,mul_one,map_sub,map_mul]
  simp only [hu]
  exact eq_sub_of_add_eq he'

end Smale5.WildBranches
