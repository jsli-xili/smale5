/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GapDiscriminant
import Smale5.Series.RootImage
import Smale5.Series.OppositeDisks
import Smale5.Series.Tame.Splitting
import Mathlib.Algebra.Polynomial.Reverse

/-! # The translated resultant of a factor divides that of the product -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {A : Type*} [CommRing A] [IsDomain A]

theorem shift_translate {P : A[X]} (hP : P.Monic) (s : A) :
    shiftRes (taylor s P) P.natDegree = shiftRes P P.natDegree := by
  let Q : Polynomial (Polynomial A) := P.map C
  have he := resultant_taylor Q (taylor X Q) (C s)
  rw [natDegree_taylor,natDegree_taylor,natDegree_taylor] at he
  have hdeg : Q.natDegree = P.natDegree := hP.natDegree_map _
  rw [hdeg] at he
  have ht : taylor (C s) (taylor X Q) = taylor X (taylor (C s) Q) := by
    rw [taylor_taylor,taylor_taylor,add_comm]
  rw [ht] at he
  rw [shiftRes,map_taylor]
  exact he

theorem shift_divisor {P F : A[X]} (hP : P.Monic) (hF : F.Monic) (h : P ∣ F) :
    shiftRes P P.natDegree ∣ shiftRes F F.natDegree := by
  obtain ⟨Q,rfl⟩ := h
  have hQ := hP.of_mul_monic_left hF
  let U : Polynomial (Polynomial A) := P.map C
  let V : Polynomial (Polynomial A) := Q.map C
  have hu : U.natDegree = P.natDegree := hP.natDegree_map _
  have hv : V.natDegree = Q.natDegree := hQ.natDegree_map _
  have hdeg : (taylor X U * taylor X V).natDegree ≤ P.natDegree + Q.natDegree := by
    apply natDegree_mul_le.trans
    rw [natDegree_taylor,natDegree_taylor,hu,hv]
  have hl := resultant_mul_left U V _ _ hdeg
  rw [hu,hv] at hl
  have hr := resultant_mul_right U (taylor X U) (taylor X V) P.natDegree hu.le
  rw [natDegree_taylor,natDegree_taylor,hu,hv] at hr
  rw [shiftRes,shiftRes,Polynomial.map_mul,taylor_mul,hP.natDegree_mul hQ]
  change U.resultant (taylor X U) _ _ ∣
    (U*V).resultant (taylor X U * taylor X V) _ _
  rw [hl,hr]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem trailing_divisor {P F : A[X]} (h : P ∣ F) : P.trailingCoeff ∣ F.trailingCoeff := by
  obtain ⟨Q,rfl⟩ := h
  rw [trailingCoeff_mul]; exact dvd_mul_right _ _

omit [IsDomain A] in
theorem first_nonzero {P : A[X]} {i : ℕ} (h : P.coeff i ≠ 0)
    (hlo : ∀ j < i, P.coeff j = 0) : P.natTrailingDegree = i :=
  le_antisymm (natTrailingDegree_le_of_ne_zero h)
    (le_natTrailingDegree (by intro hp; exact h (by rw [hp,coeff_zero])) hlo)

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem shift_lead_separable {P : Polynomial (Polynomial k)} (hp : P.Monic)
    (hk : (P.natDegree.factorial : k) ≠ 0) (hn : discrRes P P.natDegree ≠ 0) :
    (shiftRes P P.natDegree).trailingCoeff = discrRes P P.natDegree := by
  obtain ⟨e,he,_,r,hs⟩ := split_after_ramification (hp.map coeToPowerSeries.ringHom)
    (hp.natDegree_map _) hk
  have hs' : P.map (toDisk k he) = branchPoly r := by
    rw [toDisk,← Polynomial.map_map]; exact hs
  have hl : (shiftRes P P.natDegree).coeff P.natDegree = discrRes P P.natDegree := by
    apply toDisk_injective he
    rw [← coeff_map,shiftRes_map,discrRes_map,hs',shiftRes_at_degree]
    rfl
  have hz (i : ℕ) (hi : i < P.natDegree) : (shiftRes P P.natDegree).coeff i = 0 := by
    apply toDisk_injective he
    rw [← coeff_map,shiftRes_map,hs',map_zero,shiftRes_diagonal,coeff_X_pow_mul',
      ite_eq_right hi.not_ge]
  rw [trailingCoeff,first_nonzero (hl.trans_ne hn) hz,hl]

end Smale5.TameBranches
