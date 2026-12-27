/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.DiskDerivation
import Smale5.Series.EulerTransform
import Smale5.Series.LogHasse
import Smale5.Series.OppositeDisks

/-! # The logarithmic derivative on a ramified disk and its fraction field -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
universe u
variable {k : Type u} [Field k] {e : ℕ}

abbrev DiskField (k : Type u) [Field k] := FractionRing (PowerSeries k)
abbrev inc (k : Type u) [Field k] : PowerSeries k →+* DiskField k :=
  algebraMap _ _
def coord (k : Type u) [Field k] : DiskField k := inc k PowerSeries.X

theorem inc_injective : Function.Injective (inc k) := IsFractionRing.injective _ _
theorem coord_ne : coord k ≠ 0 := by
  intro h
  exact PowerSeries.X_ne_zero (inc_injective (h.trans (map_zero _).symm))

theorem inc_constant (c : k) : inc k (PowerSeries.C c) = algebraMap k (DiskField k) c :=
  (IsScalarTower.algebraMap_apply k (PowerSeries k) (DiskField k) c).symm

theorem one_euler (f : PowerSeries k) :
    eulerHasse 1 f = PowerSeries.X * PowerSeries.derivative f := by
  ext n
  rw [eulerHasse_coeff, Nat.choose_one_right]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    have he := PowerSeries.coeff_X_pow_mul (PowerSeries.derivative f) 1 n
    rw [pow_one, PowerSeries.coeff_derivative] at he
    rw [he,Nat.cast_succ,mul_comm]

def ActsOnDisk (a : k) (D : Derivation k (DiskField k) (DiskField k)) : Prop :=
  ∀ f : PowerSeries k, D (inc k f) = inc k (PowerSeries.C a * eulerHasse 1 f)

theorem disk_derivation (a : k) : ∃ D, ActsOnDisk a D := by
  let δ : Derivation k (PowerSeries k) (PowerSeries k) :=
    (PowerSeries.C a * PowerSeries.X) • PowerSeries.derivative
  obtain ⟨D,h⟩ := extend_derivation (DiskField k) δ
  refine ⟨D,fun f => ?_⟩
  rw [one_euler, ← mul_assoc]
  exact h f

theorem ActsOnDisk.power {a : k} {D : Derivation k (DiskField k) (DiskField k)}
    (h : ActsOnDisk a D) (n : ℕ) :
    D (coord k ^ n) = algebraMap k (DiskField k) ((n : k)*a) * coord k ^ n := by
  unfold coord
  rw [← map_pow,h,one_euler,PowerSeries.derivative_pow,
    PowerSeries.derivative_X,← inc_constant,← map_mul]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,map_mul,map_natCast]
    ring

theorem atPoint_disk (he : e ≠ 0) :
    atPoint (k := k) (coord k ^ e) = (inc k).comp (toDisk k he) := by
  apply Polynomial.ringHom_ext
  · intro x
    change aeval (coord k ^ e) (C x) = inc k (toDisk k he (C x))
    rw [aeval_C]
    change _ = inc k (PowerSeries.expand e he ((C x : k[X]) : PowerSeries k))
    rw [Polynomial.coe_C,PowerSeries.expand_C,inc_constant]
  · change aeval (coord k ^ e) X = inc k (PowerSeries.expand e he ((X : k[X]) : PowerSeries k))
    rw [aeval_X,Polynomial.coe_X,PowerSeries.expand_X,map_pow]
    rfl

end Smale5.TameBranches
