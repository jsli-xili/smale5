/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Operator
import Smale5.Series.Wild.Symmetric
import Smale5.Series.GaussLift
import Smale5.Series.GaussCancel

/-! # The polynomial of the scaled derivatives has no vertical denominators -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {O E : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [CharZero E] (g : O⟦X⟧ →+* E) (hg : Function.Injective g)
    (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
    (hA : ∀ a : O⟦X⟧, ∃ a' : O⟦X⟧, D (g a) = g a')

theorem X_vertical_unit (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsUnit (algebraMap O⟦X⟧ (GaussDVR O) PowerSeries.X) := by
  rw [IsLocalization.AtPrime.isUnit_to_map_iff (GaussDVR O) (vertical O)]
  change PowerSeries.X ∉ vertical O
  change PowerSeries.map (IsLocalRing.residue O) PowerSeries.X ≠ 0
  rw [PowerSeries.map_X]
  exact PowerSeries.X_ne_zero

include hg hD hA in
theorem vertical_filtered {d : ℕ} (hw : ¬ IsUnit (d.factorial : O))
    {P : O⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d)
    {r : Fin d → E} (hr : P.map g = branchPoly r)
    (n : ℕ) {z : Fin d → E}
    (hz : ∀ i, g PowerSeries.X ^ n * z i =
      (d.factorial : E)^(d * cost d n) * filterEuler D n (r i) d)
    (j M : ℕ) {a : O} (ha : a ≠ 0) {b : O⟦X⟧}
    (he : g b = g (PowerSeries.C a) * (g PowerSeries.X ^ M * (branchPoly z).coeff j)) :
    ∃ c : O⟦X⟧, g c = g PowerSeries.X ^ M * (branchPoly z).coeff j := by
  let R := GaussDVR O
  let u := algebraMap O⟦X⟧ R
  have : IsDiscreteValuationRing R := gauss_dvr O
  obtain ⟨f,hfi,hf⟩ := lift_vertical g hg
  let : Algebra R E := f.toAlgebra
  let F := FractionRing R
  let q : F →+* E := IsFractionRing.lift hfi
  let : Algebra F E := q.toAlgebra
  have : CharZero F := ⟨fun m l heq => Nat.cast_injective (R := E)
    (by rw [← map_natCast q m,← map_natCast q l,heq])⟩
  have : IsScalarTower R F E :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap hfi a).symm
  have hbase (x : O⟦X⟧) : algebraMap R E (u x) = g x := hf x
  have hcomp : (algebraMap R E).comp u = g := RingHom.ext hbase
  have hder : ∀ a : R, ∃ a' : R, D (algebraMap R E a) = algebraMap R E a' :=
    stable_vertical g hg f hf D hD hA
  have hint (i : Fin d) : IsIntegral R (z i) := by
    have hroot : aeval (r i) (P.map u) = 0 := by
      rw [aeval_def,eval₂_eq_eval_map,Polynomial.map_map,hcomp,hr,branchPoly,eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h := integral_filtered_of_monic R F D hD hder (gauss_nonunit hw) (hm.map u)
      (natDegree_map_le.trans hd.le) hroot n
    rw [← hz,← hbase,← map_pow] at h
    obtain ⟨w,hw'⟩ := ((X_vertical_unit O).pow n).exists_left_inv
    have h' := (isIntegral_algebraMap (R := R) (A := E) (x := w)).mul h
    rw [← mul_assoc,← map_mul,hw',map_one,one_mul] at h'
    exact h'
  have hz' := symmetric_integral (A := R) hint j
  have hX : IsIntegral R (g PowerSeries.X) := by rw [← hbase]; exact isIntegral_algebraMap
  have he' : algebraMap R E (u b) =
      algebraMap R E (u (PowerSeries.C a)) * (g PowerSeries.X ^ M * (branchPoly z).coeff j) := by
    rw [hbase,hbase,he]
  obtain ⟨c,hc⟩ := vertical_cancel ha
    (divides_in_base (R := R) (E := E) hfi ((hX.pow M).mul hz') he')
  rw [hc,map_mul] at he
  exact ⟨c,mul_left_cancel₀ ((map_ne_zero_iff g hg).mpr
    ((map_ne_zero_iff _ PowerSeries.C_injective).mpr ha)) he⟩

end Smale5.WildBranches
