/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.MonomialVelocity
import Smale5.Series.TraceConstant
import Mathlib.Algebra.Polynomial.Expand

/-! # Every coefficient row has zero derivative in the monomial case -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] [IsAlgClosed k] {d n : ℕ}
    {F : Polynomial (Polynomial k)} {u : k}

theorem row_cast_zero (hf : F.Monic) (hd : F.natDegree = d)
    (ht : F.coeff (d-1) = 0) (hb : ∃ j < d, (F.coeff j).coeff 0 ≠ 0)
    (hk : (d.factorial : k) ≠ 0) (hu : u ≠ 0) (hΔ : discrRes F d = C u * X^n)
    (j m : ℕ) (hm : (F.coeff j).coeff m ≠ 0) : (m : k) = 0 := by
  obtain ⟨l,hl,hl'⟩ := hb
  have hd0 : 0 < d := by omega
  obtain ⟨e,he,hek,r,hs⟩ := split_after_ramification (hf.map coeToPowerSeries.ringHom)
    ((hf.natDegree_map _).trans hd) hk
  have hsplit : F.map (toDisk k he) = branchPoly r := by
    rw [toDisk,← Polynomial.map_map]; exact hs
  have htrace : (branchPoly r).coeff (d-1) = 0 := by rw [← hsplit,coeff_map,ht,map_zero]
  have hlow : PowerSeries.constantCoeff ((branchPoly r).coeff l) ≠ 0 := by
    have h := toDisk_coeff he (F.coeff l) 0
    rw [mul_zero,PowerSeries.coeff_zero_eq_constantCoeff] at h
    rw [← hsplit,coeff_map,h]
    exact hl'
  have hr := all_derivatives_zero r (tame_cast hk hd0 le_rfl) htrace ⟨l,hl,hlow⟩
    (fun c => (monomial_velocity_regular hf hd hd0 hk hu hΔ hek hsplit c).constant)
  have heq : eulerHasse 1 ((branchPoly r).coeff j) = 0 := by
    rw [one_euler,derivative_rows r hr,mul_zero]
  have hc := congrArg (PowerSeries.coeff (e*m)) heq
  rw [map_zero,eulerHasse_coeff,Nat.choose_one_right,Nat.cast_mul,← hsplit,
    coeff_map,toDisk_coeff he] at hc
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hm)).resolve_left hek

theorem row_derivative_zero (hf : F.Monic) (hd : F.natDegree = d)
    (ht : F.coeff (d-1) = 0) (hb : ∃ j < d, (F.coeff j).coeff 0 ≠ 0)
    (hk : (d.factorial : k) ≠ 0) (hu : u ≠ 0) (hΔ : discrRes F d = C u * X^n) (j : ℕ) :
    (F.coeff j).derivative = 0 := by
  ext i
  rw [coeff_derivative,coeff_zero]
  by_cases h : (F.coeff j).coeff (i+1) = 0
  · simp [h]
  · have hh := row_cast_zero hf hd ht hb hk hu hΔ j _ h
    rw [Nat.cast_add,Nat.cast_one] at hh
    simp [hh]

end Smale5.TameBranches
