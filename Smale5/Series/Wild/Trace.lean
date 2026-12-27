/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Moments
import Mathlib.RingTheory.Trace.Basic

/-! # A degree-only bound on the trace dual by descent of integral moments -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Algebra Module
variable {A F L : Type*} [CommRing A] [Field F] [Field L] [CharZero F]
  [Algebra A F] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
  [FiniteDimensional F L]

theorem integral_of_trace_moments (A F : Type*) [CommRing A] [Field F] [CharZero F]
    [Algebra A F] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
    [FiniteDimensional F L] {x : L}
    (h : ∀ m : ℕ, 0 < m → m ≤ finrank F L →
      ∀ j : ℕ, 0 < j → j ≤ finrank F L →
        IsIntegral A (trace F L (x^m) / (j : F))) : IsIntegral A x := by
  let E := AlgebraicClosure F
  let f : (L →ₐ[F] E) → E := fun σ => σ x
  have hm : moments A f := by
    intro m hm hm' j hj hj'
    rw [AlgHom.card] at hm' hj'
    have hh := (h m hm hm' j hj hj').algebraMap (B := E)
    rw [map_div₀,map_natCast,trace_eq_sum_embeddings] at hh
    simpa only [map_pow] using hh
  let σ : L →ₐ[F] E := IsAlgClosed.lift
  exact (isIntegral_algHom_iff (σ.restrictScalars A) σ.injective).mp (integral_of_moments hm σ)

theorem nat_integral (A : Type*) [CommRing A] [Algebra A L] (m : ℕ) :
    IsIntegral A (m : L) := by
  simpa only [map_natCast] using isIntegral_algebraMap (R := A) (A := L) (x := (m : A))

theorem trace_descent {x : L} {d N : ℕ} (hd : finrank F L ≤ d) (hN : d ≤ N)
    (ht : ∀ z : L, IsIntegral A z → IsIntegral A (trace F L (x * z)))
    (hx : IsIntegral A ((d.factorial : L)^(N+1)*x)) :
    IsIntegral A ((d.factorial : L)^N*x) := by
  apply integral_of_trace_moments A F
  intro m hm hm' j hj hj'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ((hm'.trans hd).trans hN)
  obtain ⟨a,ha⟩ := Nat.dvd_factorial hj (hj'.trans hd)
  have he : ((d.factorial : L)^N*x)^(m+1) =
      (d.factorial : F)^(r+1) • (x * ((d.factorial : L)^(N+1)*x)^m) := by
    rw [Algebra.smul_def,map_pow,map_natCast,mul_pow,mul_pow,← pow_mul,← pow_mul,
        pow_succ x]
    have hn : N*(m+1) = r+1+(N+1)*m := by rw [hr,Nat.succ_eq_add_one]; ring
    rw [hn,pow_add]
    ring
  rw [he,map_smul,smul_eq_mul,pow_succ]
  have ha' : (d.factorial : F) = j * (a : F) := by exact_mod_cast ha
  have hn : (j : F) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [show ∀ u v : F, u * (d.factorial : F) * v / (j : F) = u * a * v from
    fun u v => (div_eq_iff hn).mpr (by rw [ha']; ring)]
  exact (((nat_integral A d.factorial).pow _).mul (nat_integral A a)).mul (ht _ (hx.pow _))

theorem trace_dual_bound {x : L} {d : ℕ} (hd : finrank F L ≤ d)
    (ht : ∀ z : L, IsIntegral A z → IsIntegral A (trace F L (x * z)))
    (hx : ∃ N : ℕ, IsIntegral A ((d.factorial : L)^N*x)) :
    IsIntegral A ((d.factorial : L)^d*x) := by
  obtain ⟨N,hN⟩ := hx
  by_cases hn : N ≤ d
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
    rw [show (d.factorial : L)^d = (d.factorial : L)^r * (d.factorial : L)^N from
      by rw [← pow_add,add_comm r N,← hr],mul_assoc]
    exact ((nat_integral A _).pow _).mul hN
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
  clear hn
  induction r with
  | zero => exact hN
  | succ r ih => exact ih (trace_descent hd (by omega) ht hN)

end Smale5.WildBranches
