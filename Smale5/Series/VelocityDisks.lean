/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.VelocityInvariant
import Smale5.Series.InfinitySplit

/-! # Local divisibility of the transformed discriminant on both disks -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k] {d w : ℕ}

theorem minus_chart (hw : (w : k) ≠ 0) :
    ∃ D : Derivation k (DiskField k) (DiskField k),
      ActsOnDisk (-(w : k)⁻¹) D ∧ D ((coord k ^ w)⁻¹) = (coord k ^ w)⁻¹ := by
  obtain ⟨D,h⟩ := disk_derivation (-(w : k)⁻¹)
  refine ⟨D,h,?_⟩
  rw [D.leibniz_inv,smul_eq_mul,h.power,mul_neg,mul_inv_cancel₀ hw,map_neg,map_one]
  have hz : coord k ^ w ≠ 0 := pow_ne_zero _ coord_ne
  rw [neg_one_mul,neg_mul_neg,sq,mul_assoc,inv_mul_cancel₀ hz,mul_one]

theorem derivative_eigen {L : Type u} [Field L] [Algebra k L] (D : Derivation k L L)
    {t : L} (ht : D t = t) (n : ℕ) : D (t ^ n) = (n : L) * t ^ n := by
  rw [D.leibniz_pow,ht,smul_eq_mul,nsmul_eq_mul]
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]

theorem velocity_on_pole {D : Derivation k (DiskField k) (DiskField k)}
    {t : DiskField k} {b : k} (h : ActsOnDisk b D) (ht : D t = t)
    (a : ℕ) (c l : k) (x : PowerSeries k) :
    velocity c l D (inc k x * t^a) =
      (inc k x * t^a) * inc k (PowerSeries.C c - PowerSeries.C l *
        (PowerSeries.C (a : k) + PowerSeries.C b * logHasse 1 x)) := by
  unfold velocity
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,derivative_eigen D ht,h,logHasse_spec]
  simp only [map_add,map_sub,map_mul,inc_constant,map_natCast]
  ring

theorem velocity_on_infinity {D : Derivation k (DiskField k) (DiskField k)}
    {t : DiskField k} {b : k} (h : ActsOnDisk b D) (ht : D t = t)
    (a : ℕ) (c l : k) (r : Fin d → PowerSeries k) :
    let y := fun i => inc k (r i) * t^a
    ∃ S : PowerSeries k, discrRes (branchPoly (fun i => velocity c l D (y i))) d =
      discrRes (branchPoly y) d * inc k S := by
  intro y
  let Q : Fin d → Fin d → PowerSeries k := fun i j =>
    PowerSeries.C c - PowerSeries.C l *
        (PowerSeries.C (a : k) + PowerSeries.C b * logHasse 1 (r i - r j))
  refine ⟨∏ i, ∏ j ∈ Finset.univ.erase i, Q i j,?_⟩
  simp only [map_prod]
  refine velocity_ratio c l D y (fun i j => inc k (Q i j)) ?_
  intro i j
  have he : velocity c l D (y i) - velocity c l D (y j) =
      velocity c l D (y i - y j) := by
    unfold velocity
    rw [map_sub]
    ring
  rw [he]
  have hy : y i - y j = inc k (r i - r j) * t^a := by rw [map_sub,sub_mul]
  rw [hy]
  exact velocity_on_pole h ht a c l _

theorem velocity_on_origin {e : ℕ} (he : (e : k) ≠ 0)
    {D : Derivation k (DiskField k) (DiskField k)} (h : ActsOnDisk (e : k)⁻¹ D)
    (c : k) (x : PowerSeries k) :
    velocity c (e : k) D (inc k x) = inc k (PowerSeries.C c * x - eulerHasse 1 x) := by
  rw [velocity,h,map_sub,map_mul,map_mul,inc_constant,inc_constant,← mul_assoc
    (algebraMap k (DiskField k) (e : k)),← map_mul,mul_inv_cancel₀ he,map_one,one_mul]

end Smale5.TameBranches
