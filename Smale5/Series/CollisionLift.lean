/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CollisionPoint
import Smale5.Series.FiniteResidue

/-! # A unit lift of a residue collision -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {d : ℕ}

theorem residue_closed [IsAlgClosed K] : IsAlgClosed (ResField v) := by
  let A := v.valuationSubring
  let q := IsLocalRing.residue A
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  obtain ⟨f,hf,hd,hmon⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (f := q) IsLocalRing.residue_surjective p) hm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective
    K (IsFractionRing.injective A K)
    f (degree_ne_of_natDegree_ne (hd.trans_ne hi.natDegree_pos.ne'))
  have hint : IsIntegral A x := ⟨f,hmon,hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hy : f.eval y = 0 := by
    apply IsFractionRing.injective A K
    rw [map_zero,← eval₂_at_apply]
    exact hx
  refine ⟨q y,?_⟩
  rw [← hf,eval_map_apply,hy,map_zero]

/-- At the first residue-visible coefficient of the shift polynomial
there is an integral unit input at which the coefficient becomes small. -/
def DropsAt (F : Polynomial (Polynomial K)) (d : ℕ) (x : K) : Prop :=
  ∃ b : ℕ, (∀ i < b, ∀ n : ℕ, v (((shiftRes F d).coeff i).coeff n) < 1) ∧
    (∃ n, v (((shiftRes F d).coeff b).coeff n) = 1) ∧
    v (((shiftRes F d).coeff b).eval x) < 1

structure Visible (F : Polynomial (Polynomial K)) (d : ℕ) : Prop where
  monic : F.Monic
  degree : F.natDegree = d
  integral : ∀ j n, v ((F.coeff j).coeff n) ≤ 1
  traceZero : F.coeff (d-1) = 0
  bottom : ∃ j < d, v ((F.coeff j).coeff 0) = 1
  varies : ∃ j < d, ∃ n : ℕ, 0 < n ∧ v ((F.coeff j).coeff n) = 1

theorem shift_reduction [IsAlgClosed K] {F : Polynomial (Polynomial K)}
    (hf : Visible v F d) (hw : v (d.factorial : K) = 1) :
    ∃ H : Polynomial (Polynomial v.valuationSubring),
      mapBivPoly v.valuationSubring.subtype H = F ∧
      ∃ z : ResField v, z ≠ 0 ∧
        (shiftRes (mapBivPoly (IsLocalRing.residue _) H) d).trailingCoeff.eval z = 0 := by
  let _ := residue_closed v
  let A := v.valuationSubring
  let q := IsLocalRing.residue A
  obtain ⟨H,hH⟩ := lift_integral v hf.integral
  let P := mapBivPoly q H
  have hi : Function.Injective A.subtype := Subtype.val_injective
  have hmap : H.map (mapRingHom A.subtype) = F := hH
  have hmi : Function.Injective (mapRingHom A.subtype) := Polynomial.map_injective _ hi
  have hm : H.Monic := monic_of_injective hmi (by rw [hmap]; exact hf.monic)
  have hp : P.Monic := hm.map (mapRingHom q)
  have hd : P.natDegree = d := by
    rw [show P = H.map (mapRingHom q) from rfl,hm.natDegree_map,
      ← hm.natDegree_map (mapRingHom A.subtype),hmap,hf.degree]
  have hev (j n : ℕ) : A.subtype ((H.coeff j).coeff n) = (F.coeff j).coeff n := by
    rw [← hH,mapBivPoly_coeff]
  have he (j n : ℕ) : (P.coeff j).coeff n ≠ 0 ↔ v ((F.coeff j).coeff n) = 1 := by
    unfold P q
    rw [mapBivPoly_coeff,Ne,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff _ v,
      not_lt,← hev]
    exact ⟨fun h => ((Valuation.mem_valuationSubring_iff v _).mp (Subtype.property _)).antisymm h,
      fun h => h.ge⟩
  have ht : P.coeff (d-1) = 0 := by
    ext1 n
    rw [coeff_zero]
    by_contra hn
    have hu := (he _ _).mp hn
    rw [hf.traceZero,coeff_zero,map_zero] at hu
    exact zero_ne_one hu
  obtain ⟨j,hj,h0⟩ := hf.bottom
  obtain ⟨i,_,n,hn,hu⟩ := hf.varies
  have hk : (d.factorial : ResField v) ≠ 0 := by
    intro hz
    exact tame_residue v hw (by rw [← map_natCast (algebraMap (ResField v) (ResClosure v)),
      hz,map_zero])
  refine ⟨H,hH,?_⟩
  exact collision_point hp hd ht ⟨j,hj,(he j 0).mpr h0⟩ hk
    (nonconstant_of_visible hn ((he i n).mpr hu))

end Smale5.TameBranches
