/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Mathlib.FieldTheory.RatFunc.Basic

/-! # Places of the rational function field

The finite places and the place at infinity give the genus and pole calculations for a
rational parameter.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial
open scoped Classical

private abbrev Qbar := AlgebraicNumbers
private abbrev QbarFun := RatFunc AlgebraicNumbers

private abbrev toRat (p : Polynomial Qbar) : QbarFun :=
  algebraMap (Polynomial Qbar) QbarFun p

private abbrev ratT : QbarFun := toRat Polynomial.X

private lemma toRat_injective : Function.Injective toRat :=
  IsFractionRing.injective (Polynomial Qbar) QbarFun

private lemma toRat_eq_zero_iff (p : Polynomial Qbar) : toRat p = 0 ↔ p = 0 :=
  ⟨fun h => toRat_injective (by simpa [toRat] using h), fun h => by simp [toRat, h]⟩

private lemma toRat_C (a : Qbar) : toRat (Polynomial.C a) = algebraMap Qbar QbarFun a :=
  rfl

private lemma toRat_ne_zero {p : Polynomial Qbar} (hp : p ≠ 0) : toRat p ≠ 0 :=
  fun h => hp ((toRat_eq_zero_iff p).mp h)

private lemma toRat_add (p q : Polynomial Qbar) : toRat (p + q) = toRat p + toRat q := map_add _ p q
private lemma toRat_sub (p q : Polynomial Qbar) : toRat (p - q) = toRat p - toRat q := map_sub _ p q
private lemma toRat_mul (p q : Polynomial Qbar) : toRat (p * q) = toRat p * toRat q := map_mul _ p q
private lemma toRat_pow (p : Polynomial Qbar) (n : ℕ) : toRat (p ^ n) = (toRat p) ^ n := map_pow _ p n
private lemma toRat_multiset_prod (s : Multiset (Polynomial Qbar)) :
    toRat s.prod = (s.map toRat).prod := map_multiset_prod _ s

private lemma valuation_add_eq_right_of_lt (v : Valuation QbarFun (WithZero (Multiplicative ℤ))) {a b : QbarFun}
    (h : v a < v b) : v (a + b) = v b := by
  refine le_antisymm (le_trans (v.map_add a b) (max_le (le_of_lt h) le_rfl)) ?_
  by_contra hlt
  push Not at hlt
  have hb : b = (a + b) - a := by ring
  have hle : v b ≤ max (v (a + b)) (v a) := by
    calc v b = v ((a + b) - a) := congrArg v hb
      _ ≤ max (v (a + b)) (v a) := v.map_sub (a + b) a
  exact not_lt_of_ge hle (max_lt hlt h)

/-! ### 1. Infinite Place `v_∞` on `ℚ̄(t)` -/

private def infValFun (z : QbarFun) : WithZero (Multiplicative ℤ) :=
  if z = 0 then 0
  else WithZero.exp ((z.num.natDegree : ℤ) - (z.denom.natDegree : ℤ))

private lemma infValFun_div (p q : Polynomial Qbar) (hp : p ≠ 0) (hq : q ≠ 0) :
    infValFun (toRat p / toRat q) = WithZero.exp ((p.natDegree : ℤ) - (q.natDegree : ℤ)) := by
  set z := toRat p / toRat q
  have hz : z ≠ 0 := div_ne_zero (toRat_ne_zero hp) (toRat_ne_zero hq)
  have hnum_ne : z.num ≠ 0 := RatFunc.num_ne_zero hz
  have hden_ne : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have heq : toRat z.num / toRat z.denom = toRat p / toRat q := RatFunc.num_div_denom z
  have hcross : toRat (z.num * q) = toRat (p * z.denom) := by
    rw [toRat_mul, toRat_mul]
    exact (div_eq_div_iff (toRat_ne_zero hden_ne) (toRat_ne_zero hq)).mp heq
  have hpoly : z.num * q = p * z.denom := toRat_injective hcross
  have hdeg : (z.num * q).natDegree = (p * z.denom).natDegree := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hnum_ne hq, Polynomial.natDegree_mul hp hden_ne] at hdeg
  simp only [infValFun, hz, ↓reduceIte]
  congr 1
  omega

private lemma infValFun_toRat (p : Polynomial Qbar) (hp : p ≠ 0) :
    infValFun (toRat p) = WithZero.exp (p.natDegree : ℤ) := by
  have h := infValFun_div p 1 hp one_ne_zero
  simpa using h

private def infValuation : Valuation QbarFun (WithZero (Multiplicative ℤ)) where
  toFun := infValFun
  map_zero' := by simp [infValFun]
  map_one' := by
    have h := infValFun_toRat 1 one_ne_zero
    simpa [WithZero.exp_zero] using h
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, infValFun]
    by_cases hy : y = 0
    · simp [hy, infValFun]
    have hxn : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hxd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyn : y.num ≠ 0 := RatFunc.num_ne_zero hy
    have hyd : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hxy : x * y = toRat (x.num * y.num) / toRat (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, ← toRat_mul, ← toRat_mul]
    have hx_val : infValFun x = WithZero.exp ((x.num.natDegree : ℤ) - (x.denom.natDegree : ℤ)) := by
      simp [infValFun, hx]
    have hy_val : infValFun y = WithZero.exp ((y.num.natDegree : ℤ) - (y.denom.natDegree : ℤ)) := by
      simp [infValFun, hy]
    rw [hxy, infValFun_div _ _ (mul_ne_zero hxn hyn) (mul_ne_zero hxd hyd), hx_val, hy_val]
    rw [← WithZero.exp_add, Polynomial.natDegree_mul hxn hyn, Polynomial.natDegree_mul hxd hyd]
    congr 1
    omega
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx, infValFun]
    by_cases hy : y = 0
    · simp [hy, infValFun]
    by_cases hxy : x + y = 0
    · simp [hxy, infValFun]
    have hxn : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hxd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyn : y.num ≠ 0 := RatFunc.num_ne_zero hy
    have hyd : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hsum : x + y = toRat (x.num * y.denom + y.num * x.denom) / toRat (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ (toRat_ne_zero hxd) (toRat_ne_zero hyd),
          mul_comm (toRat x.denom) (toRat y.num),
          ← toRat_mul, ← toRat_mul, ← toRat_mul, ← toRat_add]
    have hnum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := by
      intro h0
      apply hxy
      rw [hsum, h0, show toRat 0 = 0 from map_zero _, zero_div]
    have hx_val : infValFun x = WithZero.exp ((x.num.natDegree : ℤ) - (x.denom.natDegree : ℤ)) := by
      simp [infValFun, hx]
    have hy_val : infValFun y = WithZero.exp ((y.num.natDegree : ℤ) - (y.denom.natDegree : ℤ)) := by
      simp [infValFun, hy]
    rw [hsum, infValFun_div _ _ hnum_ne (mul_ne_zero hxd hyd), hx_val, hy_val]
    rw [le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp]
    have hdeg_add := Polynomial.natDegree_add_le (x.num * y.denom) (y.num * x.denom)
    rw [Polynomial.natDegree_mul hxn hyd, Polynomial.natDegree_mul hyn hxd] at hdeg_add
    rw [Polynomial.natDegree_mul hxd hyd]
    rcases le_max_iff.mp hdeg_add with h1 | h2
    · left; omega
    · right; omega

/-- The place at infinity `v_∞` of `ℚ̄(t)`. -/
def ratFuncPlaceInf : CurvePlace QbarFun :=
  ⟨infValuation, by
    intro w
    cases w with
    | zero => exact ⟨0, by simp [infValuation, infValFun]⟩
    | coe m =>
      set n : ℤ := Multiplicative.toAdd m
      have hm : WithZero.exp n = (m : WithZero (Multiplicative ℤ)) := rfl
      rw [← hm]
      by_cases hn : 0 ≤ n
      · refine ⟨toRat (Polynomial.X ^ n.toNat), ?_⟩
        change infValFun (toRat (Polynomial.X ^ n.toNat)) = WithZero.exp n
        rw [infValFun_toRat _ (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
        congr 1; omega
      · refine ⟨toRat 1 / toRat (Polynomial.X ^ (-n).toNat), ?_⟩
        change infValFun (toRat 1 / toRat (Polynomial.X ^ (-n).toNat)) = WithZero.exp n
        rw [infValFun_div _ _ one_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
            Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        congr 1; omega,
   by
    intro a ha
    change infValFun (toRat (Polynomial.C a)) = 1
    rw [infValFun_toRat _ (Polynomial.C_ne_zero.mpr ha), Polynomial.natDegree_C]
    simp [WithZero.exp_zero]⟩

lemma ratFuncPlaceInf_toRat (p : Polynomial Qbar) (hp : p ≠ 0) :
    ratFuncPlaceInf.1 (toRat p) = WithZero.exp (p.natDegree : ℤ) :=
  infValFun_toRat p hp

lemma ratFuncPlaceInf_ratT : ratFuncPlaceInf.1 ratT = WithZero.exp 1 := by
  simpa [ratT] using ratFuncPlaceInf_toRat Polynomial.X Polynomial.X_ne_zero

/-! ### 2. Finite Places `v_α` on `ℚ̄(t)` -/

private def finValFun (α : Qbar) (z : QbarFun) : WithZero (Multiplicative ℤ) :=
  if z = 0 then 0
  else WithZero.exp ((z.denom.rootMultiplicity α : ℤ) - (z.num.rootMultiplicity α : ℤ))

private lemma finValFun_div (α : Qbar) (p q : Polynomial Qbar) (hp : p ≠ 0) (hq : q ≠ 0) :
    finValFun α (toRat p / toRat q) =
      WithZero.exp ((q.rootMultiplicity α : ℤ) - (p.rootMultiplicity α : ℤ)) := by
  set z := toRat p / toRat q
  have hz : z ≠ 0 := div_ne_zero (toRat_ne_zero hp) (toRat_ne_zero hq)
  have hnum_ne : z.num ≠ 0 := RatFunc.num_ne_zero hz
  have hden_ne : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have heq : toRat z.num / toRat z.denom = toRat p / toRat q := RatFunc.num_div_denom z
  have hcross : toRat (z.num * q) = toRat (p * z.denom) := by
    rw [toRat_mul, toRat_mul]
    exact (div_eq_div_iff (toRat_ne_zero hden_ne) (toRat_ne_zero hq)).mp heq
  have hpoly : z.num * q = p * z.denom := toRat_injective hcross
  have hrm := congrArg (Polynomial.rootMultiplicity α) hpoly
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hnum_ne hq),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp hden_ne)] at hrm
  simp only [finValFun, hz, ↓reduceIte]
  congr 1
  omega

private lemma finValFun_toRat (α : Qbar) (p : Polynomial Qbar) (hp : p ≠ 0) :
    finValFun α (toRat p) = WithZero.exp (-(p.rootMultiplicity α : ℤ)) := by
  have h := finValFun_div α p 1 hp one_ne_zero
  have h1 : (1 : Polynomial Qbar).rootMultiplicity α = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hr; simp at hr
  simpa [h1] using h

private lemma min_rootMultiplicity_le_add (α : Qbar) (p q : Polynomial Qbar) (hpq : p + q ≠ 0) :
    min (p.rootMultiplicity α) (q.rootMultiplicity α) ≤ (p + q).rootMultiplicity α := by
  set k := min (p.rootMultiplicity α) (q.rootMultiplicity α)
  have hdvd_p : (Polynomial.X - Polynomial.C α) ^ k ∣ p :=
    dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (Polynomial.pow_rootMultiplicity_dvd p α)
  have hdvd_q : (Polynomial.X - Polynomial.C α) ^ k ∣ q :=
    dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (Polynomial.pow_rootMultiplicity_dvd q α)
  exact (Polynomial.le_rootMultiplicity_iff hpq).mpr (dvd_add hdvd_p hdvd_q)

private def finValuation (α : Qbar) : Valuation QbarFun (WithZero (Multiplicative ℤ)) where
  toFun := finValFun α
  map_zero' := by simp [finValFun]
  map_one' := by
    have h := finValFun_toRat α 1 one_ne_zero
    have h1 : (1 : Polynomial Qbar).rootMultiplicity α = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]; intro hr; simp at hr
    simpa [h1, WithZero.exp_zero] using h
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx, finValFun]
    by_cases hy : y = 0
    · simp [hy, finValFun]
    have hxn : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hxd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyn : y.num ≠ 0 := RatFunc.num_ne_zero hy
    have hyd : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hxy : x * y = toRat (x.num * y.num) / toRat (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_mul_div_comm, ← toRat_mul, ← toRat_mul]
    have hx_val : finValFun α x = WithZero.exp ((x.denom.rootMultiplicity α : ℤ) - (x.num.rootMultiplicity α : ℤ)) := by
      simp [finValFun, hx]
    have hy_val : finValFun α y = WithZero.exp ((y.denom.rootMultiplicity α : ℤ) - (y.num.rootMultiplicity α : ℤ)) := by
      simp [finValFun, hy]
    rw [hxy, finValFun_div α _ _ (mul_ne_zero hxn hyn) (mul_ne_zero hxd hyd), hx_val, hy_val]
    rw [← WithZero.exp_add,
        Polynomial.rootMultiplicity_mul (mul_ne_zero hxn hyn),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hxd hyd)]
    congr 1
    omega
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx, finValFun]
    by_cases hy : y = 0
    · simp [hy, finValFun]
    by_cases hxy : x + y = 0
    · simp [hxy, finValFun]
    have hxn : x.num ≠ 0 := RatFunc.num_ne_zero hx
    have hxd : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hyn : y.num ≠ 0 := RatFunc.num_ne_zero hy
    have hyd : y.denom ≠ 0 := RatFunc.denom_ne_zero y
    have hsum : x + y = toRat (x.num * y.denom + y.num * x.denom) / toRat (x.denom * y.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
      rw [div_add_div _ _ (toRat_ne_zero hxd) (toRat_ne_zero hyd),
          mul_comm (toRat x.denom) (toRat y.num),
          ← toRat_mul, ← toRat_mul, ← toRat_mul, ← toRat_add]
    have hnum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := by
      intro h0
      apply hxy
      rw [hsum, h0, show toRat 0 = 0 from map_zero _, zero_div]
    have hx_val : finValFun α x = WithZero.exp ((x.denom.rootMultiplicity α : ℤ) - (x.num.rootMultiplicity α : ℤ)) := by
      simp [finValFun, hx]
    have hy_val : finValFun α y = WithZero.exp ((y.denom.rootMultiplicity α : ℤ) - (y.num.rootMultiplicity α : ℤ)) := by
      simp [finValFun, hy]
    rw [hsum, finValFun_div α _ _ hnum_ne (mul_ne_zero hxd hyd), hx_val, hy_val]
    rw [le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp]
    have hrm_add := min_rootMultiplicity_le_add α (x.num * y.denom) (y.num * x.denom) hnum_ne
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hxn hyd),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hyn hxd)] at hrm_add
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hxd hyd)]
    rcases min_le_iff.mp hrm_add with h1 | h2
    · left; omega
    · right; omega

private lemma rootMultiplicity_X_sub_C_pow (α : Qbar) (n : ℕ) :
    ((Polynomial.X - Polynomial.C α) ^ n).rootMultiplicity α = n := by
  induction n with
  | zero =>
    rw [pow_zero, Polynomial.rootMultiplicity_eq_zero_iff]; intro hr; simp at hr
  | succ k ih =>
    have h1 : (Polynomial.X - Polynomial.C α).rootMultiplicity α = 1 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := α)
    rw [pow_succ, Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero α)) (Polynomial.X_sub_C_ne_zero α)),
        ih, h1]

/-- The finite place `v_α` (order of pole at `t = α`) of `ℚ̄(t)`. -/
def ratFuncPlaceFin (α : Qbar) : CurvePlace QbarFun :=
  ⟨finValuation α, by
    intro w
    cases w with
    | zero => exact ⟨0, by simp [finValuation, finValFun]⟩
    | coe m =>
      set n : ℤ := Multiplicative.toAdd m
      have hm : WithZero.exp n = (m : WithZero (Multiplicative ℤ)) := rfl
      rw [← hm]
      have hlin_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
      have hrm_lin : (Polynomial.X - Polynomial.C α).rootMultiplicity α = 1 := by
        simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := α)
      by_cases hn : 0 ≤ n
      · refine ⟨toRat 1 / toRat ((Polynomial.X - Polynomial.C α) ^ n.toNat), ?_⟩
        change finValFun α (toRat 1 / toRat ((Polynomial.X - Polynomial.C α) ^ n.toNat)) =
          WithZero.exp n
        rw [finValFun_div α _ _ one_ne_zero (pow_ne_zero _ hlin_ne)]
        have h1 : (1 : Polynomial Qbar).rootMultiplicity α = 0 := by
          rw [Polynomial.rootMultiplicity_eq_zero_iff]; intro hr; simp at hr
        have hpow : ((Polynomial.X - Polynomial.C α) ^ n.toNat).rootMultiplicity α = n.toNat :=
          rootMultiplicity_X_sub_C_pow α n.toNat
        rw [h1, hpow]; congr 1; omega
      · refine ⟨toRat ((Polynomial.X - Polynomial.C α) ^ (-n).toNat), ?_⟩
        change finValFun α (toRat ((Polynomial.X - Polynomial.C α) ^ (-n).toNat)) =
          WithZero.exp n
        rw [finValFun_toRat α _ (pow_ne_zero _ hlin_ne)]
        have hpow : ((Polynomial.X - Polynomial.C α) ^ (-n).toNat).rootMultiplicity α = (-n).toNat :=
          rootMultiplicity_X_sub_C_pow α (-n).toNat
        rw [hpow]; congr 1; omega,
   by
    intro a ha
    change finValFun α (toRat (Polynomial.C a)) = 1
    rw [finValFun_toRat α _ (Polynomial.C_ne_zero.mpr ha)]
    have h0 : (Polynomial.C a).rootMultiplicity α = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]; intro hr; simp [ha] at hr
    simp [h0, WithZero.exp_zero]⟩

lemma ratFuncPlaceFin_toRat (α : Qbar) (p : Polynomial Qbar) (hp : p ≠ 0) :
    (ratFuncPlaceFin α).1 (toRat p) = WithZero.exp (-(p.rootMultiplicity α : ℤ)) :=
  finValFun_toRat α p hp

lemma ratFuncPlaceFin_ne_inf (α : Qbar) : ratFuncPlaceFin α ≠ ratFuncPlaceInf := by
  intro h
  have h1 : (ratFuncPlaceFin α).1 ratT = ratFuncPlaceInf.1 ratT := by rw [h]
  rw [ratFuncPlaceInf_ratT] at h1
  have hle : (ratFuncPlaceFin α).1 ratT ≤ 1 := by
    rw [ratFuncPlaceFin_toRat α Polynomial.X Polynomial.X_ne_zero]
    rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm, WithZero.exp_le_exp]
    omega
  rw [h1] at hle
  have hgt : (1 : WithZero (Multiplicative ℤ)) < WithZero.exp 1 := by
    rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm, WithZero.exp_lt_exp]
    omega
  exact not_lt_of_ge hle hgt

lemma ratFuncPlaceFin_injective : Function.Injective ratFuncPlaceFin := by
  intro α β h
  by_contra hne
  have h1 : (ratFuncPlaceFin α).1 (toRat (Polynomial.X - Polynomial.C α)) =
      (ratFuncPlaceFin β).1 (toRat (Polynomial.X - Polynomial.C α)) := by rw [h]
  rw [ratFuncPlaceFin_toRat α _ (Polynomial.X_sub_C_ne_zero α),
      ratFuncPlaceFin_toRat β _ (Polynomial.X_sub_C_ne_zero α)] at h1
  have hα : (Polynomial.X - Polynomial.C α).rootMultiplicity α = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := α)
  have hβ : (Polynomial.X - Polynomial.C α).rootMultiplicity β = 0 := by
    rw [Polynomial.rootMultiplicity_eq_zero_iff]
    intro hr
    have h0 : β - α = 0 := by simpa [Polynomial.IsRoot] using hr
    exact False.elim (hne (sub_eq_zero.mp h0).symm)
  rw [hα, hβ] at h1
  have : (-1 : ℤ) = 0 := by simpa using WithZero.exp_injective h1
  omega

/-! ### 3. Classification of All Places of `ℚ̄(t)` -/

private lemma curvePlace_toRat_C (v : CurvePlace QbarFun) (a : Qbar) (ha : a ≠ 0) :
    v.1 (toRat (Polynomial.C a)) = 1 :=
  v.2.2 a ha

private lemma curvePlace_toRat_of_gt_one (v : CurvePlace QbarFun) (ht : 1 < v.1 ratT)
    (p : Polynomial Qbar) (hp : p ≠ 0) :
    v.1 (toRat p) = (v.1 ratT) ^ p.natDegree := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hd0 : d = 0
    · have hp_eq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hc0 : p.coeff 0 ≠ 0 := by intro h0; apply hp; rw [hp_eq, h0, map_zero]
      rw [hp_eq, curvePlace_toRat_C v _ hc0, hd0, pow_zero]
    · set lc := p.leadingCoeff
      have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      set q := p - Polynomial.C lc * Polynomial.X ^ d
      have hp_eq : p = q + Polynomial.C lc * Polynomial.X ^ d := by ring
      have hlead : v.1 (toRat (Polynomial.C lc * Polynomial.X ^ d)) = (v.1 ratT) ^ d := by
        rw [toRat_mul, toRat_pow, map_mul, map_pow, curvePlace_toRat_C v lc hlc, one_mul]
      by_cases hq0 : q = 0
      · rw [hp_eq, hq0, zero_add, hlead]
      · have hq_deg : q.natDegree < d := by
          have hle : q.natDegree ≤ p.natDegree := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl ?_)
            rw [Polynomial.natDegree_C_mul_X_pow d lc hlc]; omega
          have hne_d : q.natDegree ≠ d := by
            intro hqd
            have hcoeff : q.coeff d = 0 := by
              rw [show q.coeff d = p.coeff d - (Polynomial.C lc * Polynomial.X ^ d).coeff d from
                    Polynomial.coeff_sub _ _ d]
              rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
              have : p.coeff d = lc := by rw [← hn]; rfl
              rw [this, sub_self]
            have hlc_q := Polynomial.leadingCoeff_ne_zero.mpr hq0
            rw [Polynomial.leadingCoeff, hqd] at hlc_q
            exact hlc_q hcoeff
          omega
        have hvq : v.1 (toRat q) = (v.1 ratT) ^ q.natDegree := ih q.natDegree hq_deg q hq0 rfl
        have hvq_lt : v.1 (toRat q) < v.1 (toRat (Polynomial.C lc * Polynomial.X ^ d)) := by
          rw [hvq, hlead]
          have ht_ne : v.1 ratT ≠ 0 := ne_of_gt (lt_trans (by simp) ht)
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp ht_ne
          rw [← hm] at ht ⊢
          have hm_pos : (0 : ℤ) < Multiplicative.toAdd m := by
            have : WithZero.exp (0 : ℤ) < WithZero.exp (Multiplicative.toAdd m) := ht
            exact WithZero.exp_lt_exp.mp this
          change WithZero.exp ((q.natDegree : ℤ) * Multiplicative.toAdd m) <
            WithZero.exp ((d : ℤ) * Multiplicative.toAdd m)
          rw [WithZero.exp_lt_exp]
          nlinarith
        rw [hp_eq, toRat_add, valuation_add_eq_right_of_lt v.1 hvq_lt, hlead]

private lemma curvePlace_toRat_le_one_of_le (v : CurvePlace QbarFun) (ht : v.1 ratT ≤ 1)
    (p : Polynomial Qbar) : v.1 (toRat p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [toRat_add]
    exact le_trans (v.1.map_add _ _) (max_le ihp ihq)
  | monomial n a =>
    by_cases ha : a = 0
    · simp [ha]
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, toRat_mul, toRat_pow, map_mul, map_pow,
          curvePlace_toRat_C v a ha, one_mul]
      exact pow_le_one₀ zero_le ht

private lemma curvePlace_toRat_of_linear_lt_one (v : CurvePlace QbarFun) (α : Qbar)
    (hα : v.1 (toRat (Polynomial.X - Polynomial.C α)) < 1) :
    ∀ p : Polynomial Qbar, p ≠ 0 →
      v.1 (toRat p) = (v.1 (toRat (Polynomial.X - Polynomial.C α))) ^ (p.rootMultiplicity α) := by
  have hβ_eq : ∀ β : Qbar, β ≠ α → v.1 (toRat (Polynomial.X - Polynomial.C β)) = 1 := by
    intro β hne
    have hsplit : toRat (Polynomial.X - Polynomial.C β) =
        toRat (Polynomial.X - Polynomial.C α) + toRat (Polynomial.C (α - β)) := by
      simp only [map_sub]
      ring
    have hdiff_ne : α - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hdiff_v : v.1 (toRat (Polynomial.C (α - β))) = 1 := curvePlace_toRat_C v _ hdiff_ne
    rw [hsplit, valuation_add_eq_right_of_lt v.1 (by rwa [hdiff_v]), hdiff_v]
  intro p hp
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hprod := hsplits.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hv_prod : v.1 (toRat p) =
      (p.roots.map (fun r => v.1 (toRat (Polynomial.X - Polynomial.C r)))).prod := by
    conv_lhs => rw [hprod]
    rw [toRat_mul, toRat_multiset_prod, map_mul, curvePlace_toRat_C v _ hlc, one_mul,
        map_multiset_prod, Multiset.map_map, Multiset.map_map]
    rfl
  rw [hv_prod]
  have hcount : p.roots.count α = p.rootMultiplicity α := Polynomial.count_roots p
  rw [← hcount]
  clear hprod hv_prod hsplits hlc hcount hp
  induction p.roots using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.count_cons, ih]
    by_cases hr : r = α
    · subst hr; simp [pow_succ, mul_comm]
    · have hne' : α ≠ r := Ne.symm hr
      rw [hβ_eq r hr, one_mul, ite_eq_right (fun h => absurd h hne'), add_zero]

/-- **Classification of all places of `ℚ̄(t)`**: every `CurvePlace (RatFunc AlgebraicNumbers)` is
either `ratFuncPlaceInf` or `ratFuncPlaceFin α` for some `α : AlgebraicNumbers`. -/
theorem ratFunc_place_eq_inf_or_fin (v : CurvePlace QbarFun) :
    v = ratFuncPlaceInf ∨ ∃ α : Qbar, v = ratFuncPlaceFin α := by
  by_cases ht : 1 < v.1 ratT
  · left
    have hvt_ne : v.1 ratT ≠ 0 := ne_of_gt (lt_trans (by simp) ht)
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hvt_ne
    set k : ℤ := Multiplicative.toAdd m
    have hvt_eq : v.1 ratT = WithZero.exp k := hm.symm
    have hk_pos : 0 < k := by
      rw [hvt_eq, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm,
          WithZero.exp_lt_exp] at ht
      exact ht
    obtain ⟨z, hz⟩ := v.2.1 (WithZero.exp 1)
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, map_zero] at hz
      exact WithZero.exp_ne_zero hz.symm
    have hzn : z.num ≠ 0 := RatFunc.num_ne_zero hz_ne
    have hzd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hval_z : v.1 z = WithZero.exp (((z.num.natDegree : ℤ) - (z.denom.natDegree : ℤ)) * k) := by
      have hdiv : v.1 z = v.1 (toRat z.num) / v.1 (toRat z.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom z]
        exact map_div₀ v.1 _ _
      rw [hdiv, curvePlace_toRat_of_gt_one v ht _ hzn,
          curvePlace_toRat_of_gt_one v ht _ hzd, hvt_eq]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
      congr 1; simp [sub_mul]
    rw [hval_z] at hz
    have hmul1 : ((z.num.natDegree : ℤ) - (z.denom.natDegree : ℤ)) * k = 1 :=
      WithZero.exp_injective hz
    have hk_dvd : k ∣ 1 := ⟨(z.num.natDegree : ℤ) - (z.denom.natDegree : ℤ), by linarith⟩
    have hk1 : k = 1 := Int.eq_one_of_dvd_one (by omega) hk_dvd
    have hvt1 : v.1 ratT = WithZero.exp 1 := by rw [hvt_eq, hk1]
    apply Subtype.ext
    ext w
    by_cases hw : w = 0
    · simp [hw]
    have hwn : w.num ≠ 0 := RatFunc.num_ne_zero hw
    have hwd : w.denom ≠ 0 := RatFunc.denom_ne_zero w
    have hdiv1 : v.1 w = v.1 (toRat w.num) / v.1 (toRat w.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom w]
      exact map_div₀ v.1 _ _
    have hdiv2 : ratFuncPlaceInf.1 w =
        ratFuncPlaceInf.1 (toRat w.num) / ratFuncPlaceInf.1 (toRat w.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom w]
      exact map_div₀ ratFuncPlaceInf.1 _ _
    rw [hdiv1, hdiv2,
        curvePlace_toRat_of_gt_one v ht _ hwn,
        curvePlace_toRat_of_gt_one v ht _ hwd, hvt1,
        ratFuncPlaceInf_toRat _ hwn, ratFuncPlaceInf_toRat _ hwd]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul]; simp
  · right
    push Not at ht
    obtain ⟨z, hz⟩ := v.2.1 (WithZero.exp (-1))
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, map_zero] at hz
      exact WithZero.exp_ne_zero hz.symm
    have hzn : z.num ≠ 0 := RatFunc.num_ne_zero hz_ne
    have hzd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
    have hv_znum_lt : v.1 (toRat z.num) < 1 := by
      have hdiv : v.1 z = v.1 (toRat z.num) / v.1 (toRat z.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom z]
        exact map_div₀ v.1 _ _
      have hden_le : v.1 (toRat z.denom) ≤ 1 := curvePlace_toRat_le_one_of_le v ht z.denom
      have hden_ne : v.1 (toRat z.denom) ≠ 0 := (v.1.ne_zero_iff).mpr (toRat_ne_zero hzd)
      have hmul : v.1 (toRat z.num) = v.1 z * v.1 (toRat z.denom) := by
        rw [hdiv, div_mul_cancel₀ _ hden_ne]
      rw [hmul, hz]
      have hexp_lt : WithZero.exp (-1 : ℤ) < 1 := by
        rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm,
            WithZero.exp_lt_exp]; omega
      calc WithZero.exp (-1 : ℤ) * v.1 (toRat z.denom)
          ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left hden_le zero_le
        _ = WithZero.exp (-1 : ℤ) := mul_one _
        _ < 1 := hexp_lt
    have hsplits : z.num.Splits := IsAlgClosed.splits z.num
    have hprod := hsplits.eq_prod_roots
    have hlc : z.num.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hzn
    have hroot_ex : ∃ α ∈ z.num.roots, v.1 (toRat (Polynomial.X - Polynomial.C α)) < 1 := by
      by_contra hall
      push Not at hall
      have hge : 1 ≤ v.1 (toRat z.num) := by
        conv_rhs => rw [hprod]
        rw [toRat_mul, toRat_multiset_prod, map_mul, curvePlace_toRat_C v _ hlc, one_mul,
            map_multiset_prod, Multiset.map_map, Multiset.map_map]
        have h1 : ∀ x ∈ z.num.roots.map (fun a => v.1 (toRat (Polynomial.X - Polynomial.C a))),
            (1 : WithZero (Multiplicative ℤ)) ≤ x := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          exact hall a ha
        have hprod_ge : ∀ M : Multiset (WithZero (Multiplicative ℤ)),
            (∀ x ∈ M, (1 : WithZero (Multiplicative ℤ)) ≤ x) → 1 ≤ M.prod := by
          intro M hM
          induction M using Multiset.induction_on with
          | empty => simp
          | @cons a s ih =>
            rw [Multiset.prod_cons]
            have ha1 := hM a (Multiset.mem_cons_self a s)
            have hs1 := ih (fun x hx => hM x (Multiset.mem_cons_of_mem hx))
            calc (1 : WithZero (Multiplicative ℤ)) = 1 * 1 := (mul_one 1).symm
              _ ≤ a * s.prod := mul_le_mul' ha1 hs1
        exact hprod_ge _ h1
      exact not_lt_of_ge hge hv_znum_lt
    obtain ⟨α, _, hα⟩ := hroot_ex
    refine ⟨α, ?_⟩
    have hvα_ne : v.1 (toRat (Polynomial.X - Polynomial.C α)) ≠ 0 :=
      (v.1.ne_zero_iff).mpr (toRat_ne_zero (Polynomial.X_sub_C_ne_zero α))
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hvα_ne
    set k : ℤ := Multiplicative.toAdd m
    have hvα_eq : v.1 (toRat (Polynomial.X - Polynomial.C α)) = WithZero.exp k := hm.symm
    have hk_neg : k < 0 := by
      rw [hvα_eq, show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm,
          WithZero.exp_lt_exp] at hα
      exact hα
    have hval_z : v.1 z =
        WithZero.exp (((z.num.rootMultiplicity α : ℤ) - (z.denom.rootMultiplicity α : ℤ)) * k) := by
      have hdiv : v.1 z = v.1 (toRat z.num) / v.1 (toRat z.denom) := by
        conv_lhs => rw [← RatFunc.num_div_denom z]
        exact map_div₀ v.1 _ _
      rw [hdiv,
          curvePlace_toRat_of_linear_lt_one v α hα _ hzn,
          curvePlace_toRat_of_linear_lt_one v α hα _ hzd, hvα_eq]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
      congr 1; simp [sub_mul]
    rw [hval_z] at hz
    have hmul1 : ((z.num.rootMultiplicity α : ℤ) - (z.denom.rootMultiplicity α : ℤ)) * k = -1 :=
      WithZero.exp_injective hz
    have hnegk_dvd : (-k) ∣ 1 := ⟨(z.num.rootMultiplicity α : ℤ) - (z.denom.rootMultiplicity α : ℤ), by linarith⟩
    have hk1 : k = -1 := by
      have := Int.eq_one_of_dvd_one (by omega) hnegk_dvd
      omega
    have hvα1 : v.1 (toRat (Polynomial.X - Polynomial.C α)) = WithZero.exp (-1) := by
      rw [hvα_eq, hk1]
    apply Subtype.ext
    ext w
    by_cases hw : w = 0
    · simp [hw]
    have hwn : w.num ≠ 0 := RatFunc.num_ne_zero hw
    have hwd : w.denom ≠ 0 := RatFunc.denom_ne_zero w
    have hdiv1 : v.1 w = v.1 (toRat w.num) / v.1 (toRat w.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom w]
      exact map_div₀ v.1 _ _
    have hdiv2 : (ratFuncPlaceFin α).1 w =
        (ratFuncPlaceFin α).1 (toRat w.num) / (ratFuncPlaceFin α).1 (toRat w.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom w]
      exact map_div₀ (ratFuncPlaceFin α).1 _ _
    rw [hdiv1, hdiv2,
        curvePlace_toRat_of_linear_lt_one v α hα _ hwn,
        curvePlace_toRat_of_linear_lt_one v α hα _ hwd, hvα1,
        ratFuncPlaceFin_toRat α _ hwn, ratFuncPlaceFin_toRat α _ hwd]
    rw [← WithZero.exp_nsmul, ← WithZero.exp_nsmul]; simp

/-! ### 4. Riemann–Roch for `ℚ̄(t)`: `FunctionFieldGenus (RatFunc AlgebraicNumbers) 0` -/

private lemma finrank_degreeLT_eq (n : ℕ) :
    Module.finrank Qbar (Polynomial.degreeLT Qbar n) = n := by
  let e : Polynomial.degreeLT Qbar n ≃ₗ[Qbar] (Fin n → Qbar) :=
    { toFun := fun p i => p.1.coeff i
      invFun := fun v =>
        ⟨∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ), by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have hne : m ≠ (i : ℕ) := by omega
          simp [hne]⟩
      map_add' := fun p q => by ext i; simp
      map_smul' := fun c p => by ext i; simp
      left_inv := fun p => by
        apply Subtype.ext
        ext k
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        by_cases hk : k < n
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro b _ hb
            have : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · have hdeg := Polynomial.mem_degreeLT.mp p.2
            exact (Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt hk))).symm
          · intro b _
            have : k ≠ (b : ℕ) := by omega
            simp [this]
      right_inv := fun v => by
        ext i
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          have : (i : ℕ) ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- If `z : QbarFun` has `v_α(z) ≤ 1` for every finite place `α : Qbar`, then `z = toRat p`
for a polynomial `p : Polynomial Qbar`. -/
private lemma exists_poly_of_no_finite_poles (z : QbarFun)
    (hfin : ∀ α : Qbar, (ratFuncPlaceFin α).1 z ≤ 1) :
    ∃ p : Polynomial Qbar, toRat p = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  have hzn : z.num ≠ 0 := RatFunc.num_ne_zero hz
  have hzd : z.denom ≠ 0 := RatFunc.denom_ne_zero z
  have hdvd : z.denom ∣ z.num := by
    have hsplit_d : z.denom.Splits := IsAlgClosed.splits z.denom
    have hprod_d := hsplit_d.eq_prod_roots
    have hlc_d : z.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hzd
    have hsplit_n : z.num.Splits := IsAlgClosed.splits z.num
    have hprod_n := hsplit_n.eq_prod_roots
    have hsub : z.denom.roots ≤ z.num.roots := by
      rw [Multiset.le_iff_count]
      intro α
      rw [Polynomial.count_roots, Polynomial.count_roots]
      have hα := hfin α
      rw [← RatFunc.num_div_denom z] at hα
      change finValFun α (toRat z.num / toRat z.denom) ≤ 1 at hα
      rw [finValFun_div α _ _ hzn hzd,
          show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from WithZero.exp_zero.symm,
          WithZero.exp_le_exp] at hα
      omega
    obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hsub
    refine ⟨Polynomial.C (z.num.leadingCoeff * z.denom.leadingCoeff⁻¹) *
        (s.map fun a => Polynomial.X - Polynomial.C a).prod, ?_⟩
    have hc : z.denom.leadingCoeff * (z.num.leadingCoeff * z.denom.leadingCoeff⁻¹) =
        z.num.leadingCoeff := by
      rw [mul_left_comm, mul_inv_cancel₀ hlc_d, mul_one]
    calc z.num
        = Polynomial.C z.num.leadingCoeff *
            ((z.denom.roots + s).map fun a => Polynomial.X - Polynomial.C a).prod := by
            rw [← hs]; exact hprod_n
      _ = Polynomial.C (z.denom.leadingCoeff * (z.num.leadingCoeff * z.denom.leadingCoeff⁻¹)) *
            ((z.denom.roots.map fun a => Polynomial.X - Polynomial.C a).prod *
             (s.map fun a => Polynomial.X - Polynomial.C a).prod) := by
            rw [hc, Multiset.map_add, Multiset.prod_add]
      _ = (Polynomial.C z.denom.leadingCoeff *
            (z.denom.roots.map fun a => Polynomial.X - Polynomial.C a).prod) *
            (Polynomial.C (z.num.leadingCoeff * z.denom.leadingCoeff⁻¹) *
            (s.map fun a => Polynomial.X - Polynomial.C a).prod) := by
            rw [map_mul]; ring
      _ = z.denom * (Polynomial.C (z.num.leadingCoeff * z.denom.leadingCoeff⁻¹) *
            (s.map fun a => Polynomial.X - Polynomial.C a).prod) := by
            rw [← hprod_d]
  obtain ⟨p, hp⟩ := hdvd
  refine ⟨p, ?_⟩
  rw [← RatFunc.num_div_denom z, hp, map_mul, mul_div_cancel_left₀ _ (toRat_ne_zero hzd)]

/-- **Riemann–Roch for `ℚ̄(t)`**: `FunctionFieldGenus (RatFunc AlgebraicNumbers) 0`. -/
theorem functionFieldGenus_ratFunc_zero :
    FunctionFieldGenus (RatFunc AlgebraicNumbers) 0 := by
  refine ⟨0, fun D hDdeg => ?_⟩
  let S : Finset Qbar := D.support.biUnion fun v =>
    if h : ∃ α : Qbar, v = ratFuncPlaceFin α then {Classical.choose h} else ∅
  have hS_mem : ∀ α : Qbar, D (ratFuncPlaceFin α) ≠ 0 → α ∈ S := by
    intro α hne
    refine Finset.mem_biUnion.mpr ⟨ratFuncPlaceFin α, Finsupp.mem_support_iff.mpr hne, ?_⟩
    have hex : ∃ β : Qbar, ratFuncPlaceFin α = ratFuncPlaceFin β := ⟨α, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = α := ratFuncPlaceFin_injective (Classical.choose_spec hex).symm
    simp [hch]
  let P_D : QbarFun := ∏ α ∈ S, (toRat (Polynomial.X - Polynomial.C α)) ^ (D (ratFuncPlaceFin α))
  have hPD_ne : P_D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ =>
      zpow_ne_zero _ (toRat_ne_zero (Polynomial.X_sub_C_ne_zero α))
  have hPD_fin : ∀ α : Qbar,
      (ratFuncPlaceFin α).1 P_D = WithZero.exp (-(D (ratFuncPlaceFin α))) := by
    intro α
    rw [map_prod]
    have hterm : ∀ β ∈ S,
        (ratFuncPlaceFin α).1 ((toRat (Polynomial.X - Polynomial.C β)) ^ (D (ratFuncPlaceFin β))) =
          if β = α then WithZero.exp (-(D (ratFuncPlaceFin α))) else 1 := by
      intro β _
      rw [map_zpow₀, ratFuncPlaceFin_toRat α _ (Polynomial.X_sub_C_ne_zero β)]
      by_cases hβα : β = α
      · subst hβα
        have hrm : (Polynomial.X - Polynomial.C β).rootMultiplicity β = 1 := by
          simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := β)
        simp only [↓reduceIte, hrm]; rw [← WithZero.exp_zsmul]
        congr 1; simp
      · have hrm : (Polynomial.X - Polynomial.C β).rootMultiplicity α = 0 := by
          rw [Polynomial.rootMultiplicity_eq_zero_iff]
          intro hr
          have h0 : α - β = 0 := by simpa [Polynomial.IsRoot] using hr
          exact False.elim (hβα (sub_eq_zero.mp h0).symm)
        rw [ite_eq_right (fun h => absurd h hβα), hrm]
        simp [WithZero.exp_zero]
    rw [Finset.prod_congr rfl hterm]
    by_cases hαS : α ∈ S
    · rw [Finset.prod_ite_eq' S α]; simp only [hαS, ↓reduceIte]
    · rw [Finset.prod_ite_eq' S α, ite_eq_right (fun h => absurd h hαS)]
      have hD0 : D (ratFuncPlaceFin α) = 0 := by
        by_contra hne; exact hαS (hS_mem α hne)
      simp [hD0, WithZero.exp_zero]
  have hPD_inf : ratFuncPlaceInf.1 P_D = WithZero.exp (∑ α ∈ S, D (ratFuncPlaceFin α)) := by
    rw [map_prod]
    have hterm : ∀ α ∈ S,
        ratFuncPlaceInf.1 ((toRat (Polynomial.X - Polynomial.C α)) ^ (D (ratFuncPlaceFin α))) =
          WithZero.exp (D (ratFuncPlaceFin α)) := by
      intro α _
      rw [map_zpow₀, ratFuncPlaceInf_toRat _ (Polynomial.X_sub_C_ne_zero α),
          Polynomial.natDegree_X_sub_C, ← WithZero.exp_zsmul]
      congr 1; simp
    rw [Finset.prod_congr rfl hterm]
    clear hterm
    induction S using Finset.induction_on with
    | empty => simp [WithZero.exp_zero]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, WithZero.exp_add]
  have hdeg_split : D.degree = D ratFuncPlaceInf + ∑ α ∈ S, D (ratFuncPlaceFin α) := by
    have hsub : D.support ⊆ insert ratFuncPlaceInf (S.image ratFuncPlaceFin) := by
      intro v hv
      rcases ratFunc_place_eq_inf_or_fin v with rfl | ⟨α, rfl⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hS_mem α (Finsupp.mem_support_iff.mp hv)))
    have hsum_eq : D.degree = ∑ v ∈ insert ratFuncPlaceInf (S.image ratFuncPlaceFin), D v := by
      change ∑ v ∈ D.support, D v = _
      exact Finset.sum_subset hsub (fun v _ hv => Finsupp.notMem_support_iff.mp hv)
    rw [hsum_eq]
    have hinf_not : ratFuncPlaceInf ∉ S.image ratFuncPlaceFin := by
      intro hmem
      obtain ⟨α, _, hα⟩ := Finset.mem_image.mp hmem
      exact ratFuncPlaceFin_ne_inf α hα
    rw [Finset.sum_insert hinf_not, Finset.sum_image (fun a _ b _ hab => ratFuncPlaceFin_injective hab)]
  let Lset : Set QbarFun := { z : QbarFun | ∀ v : CurvePlace QbarFun, v.1 z ≤ WithZero.exp (D v) }
  let Lsub : Submodule Qbar QbarFun :=
    { carrier := Lset
      zero_mem' := fun v => by simp
      add_mem' := fun {x y} hx hy v => le_trans (v.1.map_add x y) (max_le (hx v) (hy v))
      smul_mem' := fun c {x} hx v => by
        rw [Algebra.smul_def, map_mul]
        by_cases hc : c = 0
        · simp [hc]
        · rw [v.2.2 c hc, one_mul]; exact hx v }
  have hspan_eq : Submodule.span Qbar Lset = Lsub := Submodule.span_eq Lsub
  rw [hspan_eq]
  set N : ℕ := D.degree.toNat + 1
  have hN_cast : (N : ℤ) = D.degree + 1 := by omega
  have hmem_iff : ∀ p : Polynomial Qbar,
      (toRat p / P_D ∈ Lsub) ↔ p ∈ Polynomial.degreeLT Qbar N := by
    intro p
    constructor
    · intro hp
      rw [Polynomial.mem_degreeLT]
      by_cases hp0 : p = 0
      · simp [hp0]
      have hinf := hp ratFuncPlaceInf
      rw [map_div₀, ratFuncPlaceInf_toRat p hp0, hPD_inf, ← WithZero.exp_sub,
          WithZero.exp_le_exp] at hinf
      rw [Polynomial.degree_eq_natDegree hp0]
      exact_mod_cast (show p.natDegree < N by omega)
    · intro hp v
      by_cases hp0 : p = 0
      · simp [hp0]
      have hdeg_lt : p.natDegree < N := by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0] at hp
        exact_mod_cast hp
      rcases ratFunc_place_eq_inf_or_fin v with rfl | ⟨α, rfl⟩
      · rw [map_div₀, ratFuncPlaceInf_toRat p hp0, hPD_inf, ← WithZero.exp_sub,
            WithZero.exp_le_exp]
        omega
      · rw [map_div₀, ratFuncPlaceFin_toRat α p hp0, hPD_fin α, ← WithZero.exp_sub,
            WithZero.exp_le_exp]
        omega
  let e : Polynomial.degreeLT Qbar N ≃ₗ[Qbar] Lsub :=
    LinearEquiv.ofBijective
      { toFun := fun p => ⟨toRat p.1 / P_D, (hmem_iff p.1).mpr p.2⟩
        map_add' := fun p q => by
          apply Subtype.ext; change toRat (p.1 + q.1) / P_D = toRat p.1 / P_D + toRat q.1 / P_D
          simp [add_div]
        map_smul' := fun c p => by
          apply Subtype.ext
          change toRat (c • p.1) / P_D = c • (toRat p.1 / P_D)
          rw [Polynomial.smul_eq_C_mul, show toRat (Polynomial.C c * p.1) =
                algebraMap Qbar QbarFun c * toRat p.1 from by simp [toRat_C],
              mul_div_assoc, Algebra.smul_def] }
      ⟨by
        intro p q hpq
        apply Subtype.ext
        have h1 : toRat p.1 / P_D = toRat q.1 / P_D := congrArg Subtype.val hpq
        have h2 : toRat p.1 = toRat q.1 := by
          have := congrArg (· * P_D) h1
          simpa [div_mul_cancel₀ _ hPD_ne] using this
        exact toRat_injective h2,
       by
        intro ⟨z, hz⟩
        have hfin : ∀ α : Qbar, (ratFuncPlaceFin α).1 (z * P_D) ≤ 1 := by
          intro α
          rw [map_mul, hPD_fin α]
          calc (ratFuncPlaceFin α).1 z * WithZero.exp (-(D (ratFuncPlaceFin α)))
              ≤ WithZero.exp (D (ratFuncPlaceFin α)) * WithZero.exp (-(D (ratFuncPlaceFin α))) :=
                mul_le_mul_of_nonneg_right (hz (ratFuncPlaceFin α)) zero_le
            _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
        obtain ⟨p, hp⟩ := exists_poly_of_no_finite_poles (z * P_D) hfin
        have hz_eq : toRat p / P_D = z := by rw [hp, mul_div_cancel_right₀ _ hPD_ne]
        have hp_mem : p ∈ Polynomial.degreeLT Qbar N := (hmem_iff p).mp (by rwa [hz_eq])
        refine ⟨⟨p, hp_mem⟩, Subtype.ext hz_eq⟩⟩
  have hfr : Module.finrank Qbar Lsub = N := by
    rw [← e.finrank_eq, finrank_degreeLT_eq]
  simp [hfr, hN_cast]

end Smale5
