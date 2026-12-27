/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerBudget
import Smale5.Series.Wild.Differentiation

/-! # The uniform wild estimate at the Gauss valuation before coefficient descent -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Algebra Module IntermediateField Polynomial
variable (A F : Type*) {E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Field E] [Algebra F E] [Algebra A E] [IsScalarTower A F E]
    (D : E →+ E)
    (hD : ∀ a c, D (a * c) = D a * c + a * D c)
    (hA : ∀ a : A, ∃ a' : A, D (algebraMap A E a) = algebraMap A E a')

include hD hA in
theorem integral_filtered_of_degree {d : ℕ} (hw : ¬ IsUnit (d.factorial : A))
    {x : E} (hx : IsIntegral A x) (hd : (minpoly F x).natDegree ≤ d) (n : ℕ) :
    IsIntegral A ((d.factorial : E)^(d * cost d n) * filterEuler D n x d) := by
  let L : IntermediateField F E := F⟮x⟯
  have hf : IsIntegral F x := hx.tower_top
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hf
  have hl : finrank F L ≤ d := (IntermediateField.adjoin.finrank hf).trans_le hd
  let f : L →+* E := L.val.toRingHom
  have hmap (a : A) : f (algebraMap A L a) = algebraMap A E a :=
    (L.val.restrictScalars A).commutes a
  have ha (a : A) : ∃ a' : A, D (f (algebraMap A L a)) = f (algebraMap A L a') := by
    simp only [hmap]
    exact hA a
  let S := imageIntegral A f
  have hstep (z : E) (hz : z ∈ S) : (↑(d.factorial^d) : E) * D z ∈ S := by
    rw [Nat.cast_pow]
    exact derivative_integral A F f D hD ha hl hw z hz
  have hmem : x ∈ S := by
    let y : L := ⟨x,IntermediateField.mem_adjoin_simple_self F x⟩
    exact ⟨y,(isIntegral_algHom_iff (L.val.restrictScalars A) L.val.injective).mp hx,rfl⟩
  have hh := filter_integral S D (d.factorial^d) hstep hmem n d
  rw [Nat.cast_pow,← pow_mul] at hh
  obtain ⟨y,hy,he⟩ := (mem_imageIntegral A f).mp hh
  rw [← he]
  exact hy.map L.val

include F hD hA in
theorem integral_filtered_of_monic {d : ℕ} (hw : ¬ IsUnit (d.factorial : A))
    {P : A[X]} (hm : P.Monic) (hd : P.natDegree ≤ d) {x : E}
    (hx : aeval x P = 0) (n : ℕ) :
    IsIntegral A ((d.factorial : E)^(d * cost d n) * filterEuler D n x d) := by
  apply integral_filtered_of_degree A F D hD hA hw (show IsIntegral A x from ⟨P,hm,hx⟩) _ n
  have hroot : aeval x (P.map (algebraMap A F)) = 0 := by
    rw [aeval_map_algebraMap,hx]
  exact (natDegree_le_of_dvd (minpoly.dvd F x hroot) (hm.map _).ne_zero).trans
    (natDegree_map_le.trans hd)

end Smale5.WildBranches
