/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.ChartEuler
import Smale5.Series.Tame.Splitting
import Smale5.Series.RootImage
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Tame splitting on the opposite disk, with poles cleared uniformly -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k] {d : ℕ}

theorem branchPoly_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (r : Fin d → A) :
    (branchPoly r).map φ = branchPoly (fun i => φ (r i)) := by
  simp [branchPoly,Polynomial.map_prod]

theorem branchPoly_scale {L : Type*} [Field L] (r : Fin d → L) (z : L) :
    (branchPoly r).scaleRoots z = branchPoly (fun i => r i * z) := by
  unfold branchPoly
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_scaleRoots_of_noZeroDivisors,
      X_sub_C_scaleRoots,ih]

theorem atPoint_reflect {L : Type u} [Field L] [Algebra k L] (z : L) (hz : z ≠ 0)
    (p : k[X]) (n : ℕ) (hn : p.natDegree ≤ n) :
    atPoint z (reflect n p) = atPoint z⁻¹ p * z ^ n := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (algebraMap k L) z⁻¹ n p hn
  rw [invOf_eq_inv,inv_inv,inv_pow] at he
  change eval₂ (algebraMap k L) z (reflect n p) = eval₂ (algebraMap k L) z⁻¹ p * z ^ n
  rw [← he, mul_assoc,inv_mul_cancel₀ (pow_ne_zero n hz),mul_one]

/-- Reverse each row at the weighted degree, not at its actual degree. -/
theorem reversed_model {F : Polynomial (Polynomial k)} (hf : F.Monic)
    (hd : F.natDegree = d) :
    ∃ (a : ℕ) (P : Polynomial (Polynomial k)), P.Monic ∧ P.natDegree = d ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (z : L), z ≠ 0 →
        P.map (atPoint z) = (F.map (atPoint z⁻¹)).scaleRoots (z^a) := by
  classical
  let a := (Finset.range (d+1)).sup (fun i => (F.coeff i).natDegree)
  have htop : F.coeff d = 1 := hd ▸ hf.coeff_natDegree
  have hbound (j : ℕ) (hj : j ≤ d) : (F.coeff j).natDegree ≤ a*(d-j) := by
    rcases hj.eq_or_lt with rfl | hj'
    · simp [htop]
    · have h : (F.coeff j).natDegree ≤ a :=
        Finset.le_sup (f := fun i => (F.coeff i).natDegree)
          (Finset.mem_range.mpr (by omega : j < d+1))
      exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  let p := fun i : Fin (d+1) => reflect (a*(d-i.val)) (F.coeff i.val)
  let P := ofFn (d+1) p
  have hm : P.coeff d = 1 := by
    unfold P
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self d)]
    simp [p,htop]
  have hdeg : P.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ d+1) p)) (hm.trans_ne one_ne_zero)
  refine ⟨a,P,by rw [Monic,leadingCoeff,hdeg,hm],hdeg,?_⟩
  intro L _ _ z hz
  ext1 j
  rw [coeff_map,coeff_scaleRoots,hf.natDegree_map,hd,coeff_map,← pow_mul]
  by_cases hj : j ≤ d
  · unfold P
    rw [ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj)]
    exact atPoint_reflect z hz _ _ (hbound j hj)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),map_zero,map_zero,zero_mul]

theorem infinity_split [IsAlgClosed k] {F : Polynomial (Polynomial k)}
    (hf : F.Monic) (hd : F.natDegree = d) (hk : (d.factorial : k) ≠ 0) :
    ∃ (w : ℕ) (_ : w ≠ 0), (w : k) ≠ 0 ∧
      ∃ (a : ℕ) (r : Fin d → PowerSeries k), F.map (atPoint (coord k ^ w)⁻¹) =
        branchPoly (fun i => inc k (r i) * ((coord k ^ w)^a)⁻¹) := by
  obtain ⟨a,P,hp,hpd,hs⟩ := reversed_model hf hd
  obtain ⟨w,hw,hkw,r,hr⟩ := split_after_ramification (hp.map coeToPowerSeries.ringHom)
    ((hp.natDegree_map _).trans hpd) hk
  refine ⟨w,hw,hkw,a,r,?_⟩
  have hz : coord k ^ w ≠ 0 := pow_ne_zero _ coord_ne
  have he := hs (DiskField k) (coord k ^ w) hz
  have hp0 : P.map (atPoint (coord k ^ w)) = branchPoly (fun i => inc k (r i)) := by
    rw [atPoint_disk hw,← Polynomial.map_map,toDisk,← Polynomial.map_map,hr]
    exact branchPoly_map _ _
  rw [hp0] at he
  rw [← branchPoly_scale,he,← scaleRoots_mul,mul_inv_cancel₀ (pow_ne_zero _ hz),scaleRoots_one]

end Smale5.TameBranches
