/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.TraceDVR

/-! # A degree-controlled derivative bound in a finite extension of a discretely valued field -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Algebra Module

variable (A F : Type*) {L E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
  [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L] [FiniteDimensional F L]
  [CommRing E] (f : L →+* E) (D : E →+ E)
  (hD : ∀ a c, D (a * c) = D a * c + a * D c)
  (hA : ∀ a : A, ∃ a' : A, D (f (algebraMap A L a)) = f (algebraMap A L a'))

def imageIntegral (A : Type*) [CommRing A] [Algebra A L] (f : L →+* E) : Subring E :=
  (integralClosure A L).toSubring.map f

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem mem_imageIntegral {x : E} :
    x ∈ imageIntegral A f ↔ ∃ z : L, IsIntegral A z ∧ f z = x := Iff.rfl

include hD hA in
theorem derivative_integral {d : ℕ} (hd : finrank F L ≤ d) (hw : ¬ IsUnit (d.factorial : A))
    (x : E) (hx : x ∈ imageIntegral A f) :
    (d.factorial : E)^d * D x ∈ imageIntegral A f := by
  classical
  obtain ⟨z,hz,rfl⟩ := (mem_imageIntegral A f).mp hx
  obtain ⟨ι,hi,b,hb,hc⟩ := dvr_basis A F L
  let S := imageIntegral A f
  have hm (w : L) (hw : IsIntegral A w) : f w ∈ S := ⟨w,hw,rfl⟩
  rw [derivative_trace_coordinates b f D hD,Finset.mul_sum]
  apply S.sum_mem
  intro j _
  rw [Finset.mul_sum]
  apply S.sum_mem
  intro i _
  obtain ⟨a,ha⟩ := hc _ (hz.mul (hb j)) i
  obtain ⟨a',ha'⟩ := hA a
  have hj := hm _ (integral_basis_bound b hc hd hw j)
  rw [map_mul,map_pow,map_natCast] at hj
  rw [← ha,← IsScalarTower.algebraMap_apply,ha',← mul_assoc,← mul_assoc]
  exact S.mul_mem (S.mul_mem hj (hm _ isIntegral_algebraMap)) (hm _ (hb i))

end Smale5.WildBranches
