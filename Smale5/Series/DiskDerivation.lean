/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Extending a derivation to the fraction field using dual numbers -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open scoped nonZeroDivisors PowerSeries
open TrivSqZeroExt
section
variable {k A L : Type*} [Field k] [CommRing A] [Algebra k A]
    [Field L] [Algebra A L] [IsFractionRing A L]
    (D : Derivation k A A)

private def tangent (L : Type*) [Field L] [Algebra A L] :
    A →+* TrivSqZeroExt L L where
  toFun x := ⟨algebraMap A L x, algebraMap A L (D x)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change algebraMap A L (D (x*y)) =
        algebraMap A L x * algebraMap A L (D y) + algebraMap A L (D x) * algebraMap A L y
      rw [D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mul_comm (algebraMap A L y)]

variable (L) in
theorem extend_derivation [Algebra k L] [IsScalarTower k A L] :
    ∃ D' : Derivation k L L, ∀ x : A, D' (algebraMap A L x) = algebraMap A L (D x) := by
  let f := tangent D L
  have hu (x : A⁰) : IsUnit (f x.val) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    exact IsLocalization.map_units L x
  let g : L →+* TrivSqZeroExt L L := IsLocalization.lift hu
  have he (x : A) : g (algebraMap A L x) = f x := IsLocalization.lift_eq _ _
  have hfst (z : L) : (g z).fst = z := by
    have hh : (TrivSqZeroExt.fstHom L L L).toRingHom.comp g = RingHom.id L := by
      apply IsLocalization.ringHom_ext A⁰
      apply RingHom.ext
      intro x
      simp only [RingHom.comp_apply,he]
      rfl
    exact DFunLike.congr_fun hh z
  have hmul (x y : L) : (g (x*y)).snd = x * (g y).snd + y * (g x).snd := by
    rw [map_mul,snd_mul,hfst,hfst,smul_eq_mul,mul_comm y]
    rfl
  have hzero (c : k) : (g (algebraMap k L c)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply k A L,he]
    change algebraMap A L (D (algebraMap k A c)) = 0
    rw [D.map_algebraMap, map_zero]
  let d : L →ₗ[k] L := {
    toFun := fun x => (g x).snd
    map_add' := by intro x y; rw [map_add,snd_add]
    map_smul' := by
      intro c x
      change (g (c • x)).snd = c • (g x).snd
      rw [Algebra.smul_def,hmul,hzero,mul_zero,add_zero,Algebra.smul_def]
  }
  refine ⟨Derivation.mk' d hmul, fun x => ?_⟩
  change (g (algebraMap A L x)).snd = _
  rw [he]
  rfl

end

end Smale5.TameBranches
