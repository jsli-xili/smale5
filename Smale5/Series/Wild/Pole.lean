/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Vertical

/-! # The only possible poles of the symmetric coefficients are powers of the parameter -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {O E : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field E] [CharZero E] (g : O⟦X⟧ →+* E) (hg : Function.Injective g)
    (D : E →+ E) (hD : ∀ a c, D (a * c) = D a * c + a * D c)
    (hA : ∀ a : O⟦X⟧, ∃ a' : O⟦X⟧, D (g a) = g a')

include hg hD hA in
theorem symmetric_poles {d : ℕ} (hw : ¬ IsUnit (d.factorial : O))
    {P : O⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d) (hd0 : 0 < d)
    {r : Fin d → E} (hr : P.map g = branchPoly r)
    {ν : ℕ} {a : O} (ha : a ≠ 0) (hΔ : discrRes P d ∣ PowerSeries.C a * PowerSeries.X ^ ν)
    (n : ℕ) {z : Fin d → E}
    (hz : ∀ i, g PowerSeries.X ^ n * z i =
      (d.factorial : E)^(d * cost d n) * filterEuler D n (r i) d)
    (j : ℕ) : ∃ (M : ℕ) (c : O⟦X⟧), g c = g PowerSeries.X ^ M * (branchPoly z).coeff j := by
  let m := cost d n
  let t := g PowerSeries.X
  obtain ⟨Q,hQ⟩ := symmetric_filtered g D hD hA hd hd0 hr n
    (d.factorial^(d*m)) (z := z) (t^n) (fun i => by rw [Nat.cast_pow]; exact hz i)
  obtain ⟨u,hu⟩ := hΔ
  refine ⟨(ν*m + n)*(d-j),vertical_filtered g hg D hD hA hw hm hd hr n hz j _
    (pow_ne_zero (m*(d-j)) ha) (b := Q.coeff j * (u^m)^(d-j)) ?_⟩
  have he : g (discrRes P d) * g u = g (PowerSeries.C a) * t^ν := by
    rw [← map_mul,← hu,map_mul,map_pow]
  rw [map_mul,hQ,map_pow,map_pow,mul_assoc,← mul_pow]
  have hsub : g (discrRes P d)^m * t^n * g u^m =
      g (PowerSeries.C a)^m * t^(ν*m+n) := by
    rw [mul_right_comm,← mul_pow,he,mul_pow,pow_add,pow_mul]
    ring
  rw [hsub,mul_pow,← pow_mul,← pow_mul,map_pow,map_pow]
  ring

end Smale5.WildBranches
