/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Trace
import Smale5.Series.TraceCoordinates
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Integral bases and explicit control on their trace dual over a DVR -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Algebra Module IsDiscreteValuationRing
open scoped nonZeroDivisors
variable {A F L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
  [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L] [FiniteDimensional F L]

theorem dvr_pow_dvd {r a : A} (hr : ¬ IsUnit r) (ha : a ≠ 0) : ∃ n : ℕ, a ∣ r^n := by
  obtain ⟨p,hp⟩ := exists_irreducible A
  obtain ⟨n,hn⟩ := associated_pow_irreducible ha hp
  have hd : p ∣ r := by
    rw [← Ideal.mem_span_singleton,← (irreducible_iff_uniformizer _).mp hp]
    exact hr
  exact ⟨n,hn.dvd.trans (pow_dvd_pow_of_dvd hd n)⟩

include F in
omit [CharZero F] in
theorem dvr_clear {m : ℕ} (hm : ¬ IsUnit (m : A)) (x : L) :
    ∃ n : ℕ, IsIntegral A ((m : L)^n*x) := by
  obtain ⟨a,ha⟩ := IsIntegral.exists_multiple_integral_of_isLocalization A⁰ x
    (IsIntegral.of_finite F x)
  obtain ⟨n,b,hb⟩ := dvr_pow_dvd hm (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  refine ⟨n,?_⟩
  have h : (m : L)^n = algebraMap A L a.val * algebraMap A L b := by
    simpa only [map_pow,map_natCast,map_mul] using congrArg (algebraMap A L) hb
  rw [h,mul_comm _ (algebraMap A L b),mul_assoc]
  apply IsIntegral.mul isIntegral_algebraMap
  simpa only [Submonoid.smul_def,Algebra.smul_def] using ha

theorem integral_basis_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F L)
    (hc : ∀ x : L, IsIntegral A x → ∀ i, ∃ a : A, algebraMap A F a = b.repr x i)
    {d : ℕ} (hd : finrank F L ≤ d) (hw : ¬ IsUnit (d.factorial : A)) (i : ι) :
    IsIntegral A ((d.factorial : L)^d * b.traceDual i) := by
  apply trace_dual_bound (F := F) hd _ (dvr_clear (F := F) hw _)
  intro x hx
  obtain ⟨a,ha⟩ := hc x hx i
  rw [mul_comm,← repr_by_trace,← ha]
  exact isIntegral_algebraMap

universe u

theorem dvr_basis (A F : Type*) (L : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field F] [CharZero F] [Algebra A F] [IsFractionRing A F]
    [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L] [FiniteDimensional F L] :
    ∃ (ι : Type u) (_ : Fintype ι) (b : Basis ι F L),
      (∀ i, IsIntegral A (b i)) ∧
      (∀ x : L, IsIntegral A x → ∀ i, ∃ a : A, algebraMap A F a = b.repr x i) := by
  classical
  let B := integralClosure A L
  have := IsTorsionFree.trans_faithfulSMul A F L
  let : Module.Free A B := IsIntegralClosure.module_free A F L B
  let : Module.Finite A B := IsIntegralClosure.finite A F L B
  let : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    IsIntegralClosure.isLocalization A F L B
  let b := Module.Free.chooseBasis A B
  refine ⟨_,inferInstance,b.localizationLocalization F A⁰ L,?_,?_⟩
  · intro i
    rw [Basis.localizationLocalization_apply]
    exact (b i).property
  · intro x hx i
    let x' : B := ⟨x,hx⟩
    exact ⟨_,(Basis.localizationLocalization_repr_algebraMap F A⁰ L b x' i).symm⟩

end Smale5.WildBranches
