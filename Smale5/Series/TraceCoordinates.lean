/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Trace.Basic

/-! # Trace coordinates for differentiating a multiplication table -/
set_option autoImplicit false
noncomputable section
namespace Smale5.WildBranches
open Algebra Module
variable {F L ι : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  [Algebra.IsSeparable F L] [Fintype ι] [DecidableEq ι] (b : Basis ι F L)

theorem repr_by_trace (x : L) (i : ι) :
    b.repr x i = trace F L (x * b.traceDual i) := by
  simpa only [Basis.traceDual_traceDual,traceForm_apply] using
    b.traceDual.traceDual_repr_apply x i

theorem dual_times_basis : ∑ i, b.traceDual i * b i = 1 := by
  have he (z : L) : trace F L (z * ∑ i, b.traceDual i * b i) = trace F L z := by
    conv => rhs; rw [trace_eq_matrix_trace b,Matrix.trace]
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,leftMulMatrix_eq_repr_mul,repr_by_trace]
    congr 1
    ring
  apply b.traceDual.repr.injective
  ext i
  rw [b.traceDual_repr_apply,b.traceDual_repr_apply,traceForm_apply,traceForm_apply,
      one_mul,mul_comm,he]

theorem dual_times_coordinate (z : L) (i : ι) :
    ∑ j, b.traceDual j * algebraMap F L (b.repr (z * b j) i) = z * b.traceDual i := by
  conv => rhs; rw [← b.traceDual.sum_repr (z * b.traceDual i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,repr_by_trace,b.traceDual_repr_apply,traceForm_apply,mul_comm]
  congr 3
  ring

variable {E : Type*} [CommRing E] (f : L →+* E) (D : E →+ E)
  (hD : ∀ a c, D (a * c) = D a * c + a * D c)
include hD in
theorem derivative_trace_coordinates (z : L) :
    D (f z) = ∑ j, ∑ i, f (b.traceDual j) *
      D (f (algebraMap F L (b.repr (z * b j) i))) * f (b i) := by
  let m := fun i j => f (algebraMap F L (b.repr (z * b j) i))
  have hcol (j : ι) : f z * f (b j) = ∑ i, m i j * f (b i) := by
    simpa only [Algebra.smul_def,map_sum,map_mul,m] using
      (congrArg f (b.sum_repr (z * b j))).symm
  have hrow (i : ι) : ∑ j, f (b.traceDual j) * m i j = f z * f (b.traceDual i) := by
    simpa only [map_sum,map_mul,m] using congrArg f (dual_times_coordinate b z i)
  have htr : ∑ j, f (b.traceDual j) * f (b j) = 1 := by
    simpa only [map_sum,map_mul,map_one] using congrArg f (dual_times_basis b)
  have ht (j : ι) := congrArg (fun x => f (b.traceDual j) * D x) (hcol j)
  simp only [map_sum,hD,Finset.sum_add_distrib,mul_add,Finset.mul_sum] at ht
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => ht j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  have hx : ∑ j, f (b.traceDual j) * (D (f z) * f (b j)) = D (f z) := by
    simp_rw [← mul_assoc,mul_comm _ (D (f z)),mul_assoc,← Finset.mul_sum,htr,mul_one]
  rw [hx] at h
  have hy : ∑ j, ∑ i, f (b.traceDual j) * (m i j * D (f (b i))) =
      ∑ i, f (b.traceDual i) * (f z * D (f (b i))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [← mul_assoc,← Finset.sum_mul,hrow,mul_comm (f z)]
  rw [hy] at h
  simpa only [mul_assoc,m] using add_right_cancel h

end Smale5.WildBranches
