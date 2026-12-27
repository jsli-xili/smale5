/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Pole
import Smale5.Series.Wild.Disk
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # The constant terms on the filtered disk satisfy a common monic integral equation -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Polynomial TameBranches
open scoped PowerSeries
variable {O k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field k] [CharZero k] (φ : O →+* k) (hφ : Function.Injective φ)
    {e d : ℕ} (he : e ≠ 0)

include hφ in
theorem constant_equation (hw : ¬ IsUnit (d.factorial : O))
    {P : O⟦X⟧[X]} (hm : P.Monic) (hd : P.natDegree = d) (hd0 : 0 < d)
    {r : Fin d → k⟦X⟧}
    (hr : (P.map (PowerSeries.map φ)).map (ram k he) = branchPoly r)
    {ν : ℕ} {a : O} (ha : a ≠ 0) (hΔ : discrRes P d ∣ PowerSeries.C a * PowerSeries.X ^ ν)
    (n : ℕ) {w : Fin d → k⟦X⟧}
    (hw' : ∀ i, PowerSeries.X^(e*n) * w i =
      (d.factorial : k⟦X⟧)^(d * cost d n) * filterEuler (theta e) n (r i) d) :
    ∃ Q : O[X], Q.Monic ∧ ∀ i, (Q.map φ).eval (PowerSeries.constantCoeff (w i)) = 0 := by
  have : CharZero (DiskField k) := by
    refine ⟨fun m l heq => Nat.cast_injective (R := k) ?_⟩
    apply (algebraMap k (DiskField k)).injective
    rw [map_natCast,map_natCast,heq]
  let g := chart φ he
  let z := fun i => inc k (w i)
  let s := fun i => inc k (r i)
  have hg : Function.Injective g := chart_inj φ he hφ
  obtain ⟨D,hD,hA,hθ⟩ := chart_derivative φ he (Nat.cast_ne_zero.mpr he)
  have hs : P.map g = branchPoly s := by
    unfold g chart
    rw [← Polynomial.map_map,← Polynomial.map_map,hr,branchPoly_map]
  have hz (i : Fin d) : g PowerSeries.X ^ n * z i =
      (d.factorial : DiskField k)^(d * cost d n) * filterEuler D n (s i) d := by
    unfold g s z
    rw [chart_X,← map_pow,← map_mul,← pow_mul,hw',map_mul,map_pow,map_natCast,
      filter_map _ _ _ hθ]
  let f := branchPoly (fun i => PowerSeries.constantCoeff (w i))
  have hl : f ∈ lifts φ := by
    rw [lifts_iff_coeff_lifts]
    intro j
    obtain ⟨M,c,hc⟩ := symmetric_poles g hg D hD hA hw hm hd hd0 hs ha hΔ n hz j
    unfold z at hc
    rw [← branchPoly_map,coeff_map] at hc
    unfold f
    rw [← branchPoly_map,coeff_map]
    exact ⟨_,chart_extract φ he c _ M hc⟩
  have hmf : f.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  obtain ⟨Q,hQ,_,hmon⟩ := lifts_and_degree_eq_and_monic hl hmf
  refine ⟨Q,hmon,fun i => ?_⟩
  rw [hQ]
  unfold f branchPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Smale5.WildBranches
