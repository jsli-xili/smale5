/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.LagariasCert
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic

/-! # Reduced indefinite binary quadratic forms

For positive nonsquare D, the forms of discriminant 4D supply the reduction steps used
in Lagarias certificates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### 1. Integer square root bounds for nonsquare `D > 0` -/

/-- Integer floor of `√D` as an integer. -/
def isqrtZ (D : ℤ) : ℤ := (Nat.sqrt D.toNat : ℤ)

theorem isqrtZ_pos {D : ℤ} (hD : 0 < D) : 1 ≤ isqrtZ D := by
  unfold isqrtZ
  have h1 : 1 ≤ D.toNat := by omega
  have h2 : 1 ≤ Nat.sqrt D.toNat := by
    rw [Nat.le_sqrt]; omega
  omega

theorem isqrtZ_sq_lt {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    (isqrtZ D) ^ 2 < D := by
  unfold isqrtZ
  have hle : (Nat.sqrt D.toNat) ^ 2 ≤ D.toNat := by
    simpa [sq] using Nat.sqrt_le D.toNat
  have hleZ : (Nat.sqrt D.toNat : ℤ) ^ 2 ≤ D := by
    have : ((Nat.sqrt D.toNat : ℤ) ^ 2) = (((Nat.sqrt D.toNat) ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]; omega
  rcases lt_or_eq_of_le hleZ with hlt | heq
  · exact hlt
  · exfalso; exact hns ⟨Nat.sqrt D.toNat, by rw [← sq, heq]⟩

theorem lt_isqrtZ_succ_sq {D : ℤ} (hD : 0 < D) :
    D < (isqrtZ D + 1) ^ 2 := by
  unfold isqrtZ
  have hlt : D.toNat < (Nat.sqrt D.toNat + 1) * (Nat.sqrt D.toNat + 1) := Nat.lt_succ_sqrt D.toNat
  have : ((Nat.sqrt D.toNat + 1 : ℕ) : ℤ) ^ 2 = ((Nat.sqrt D.toNat : ℤ) + 1) ^ 2 := by
    push_cast; ring
  have hltZ : D < ((Nat.sqrt D.toNat + 1 : ℕ) : ℤ) ^ 2 := by
    have h1 : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (by omega)
    rw [← h1, sq]; exact_mod_cast hlt
  linarith

theorem isqrtZ_lt_sqrt {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    (isqrtZ D : ℝ) < Real.sqrt (D : ℝ) := by
  have hsq : ((isqrtZ D : ℝ)) ^ 2 < (D : ℝ) := by
    exact_mod_cast isqrtZ_sq_lt hD hns
  have hnn : (0 : ℝ) ≤ (isqrtZ D : ℝ) := by
    have := isqrtZ_pos hD; exact_mod_cast (by omega : (0 : ℤ) ≤ isqrtZ D)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

theorem sqrt_lt_isqrtZ_succ {D : ℤ} (hD : 0 < D) :
    Real.sqrt (D : ℝ) < (isqrtZ D : ℝ) + 1 := by
  have hsq : (D : ℝ) < ((isqrtZ D : ℝ) + 1) ^ 2 := by
    exact_mod_cast lt_isqrtZ_succ_sq hD
  have hnn : (0 : ℝ) ≤ (isqrtZ D : ℝ) + 1 := by
    have := isqrtZ_pos hD; exact_mod_cast (by omega : (0 : ℤ) ≤ isqrtZ D + 1)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_lt_sqrt (by exact_mod_cast (by omega : (0 : ℤ) ≤ D)) hsq

/-! ### 2. Reduced indefinite binary quadratic forms and `SL₂(ℤ)` action -/

/-- A binary quadratic form `a X² + 2 β X Y + c Y²` of discriminant `4D`. -/
@[ext]
structure BinForm where
  a : ℤ
  beta : ℤ
  c : ℤ
  deriving DecidableEq

/-- `IsReduced D f`: reduced indefinite form of discriminant `4D` (`D > 0` nonsquare). -/
def IsReduced (D : ℤ) (f : BinForm) : Prop :=
  f.beta ^ 2 - f.a * f.c = D ∧
  0 < f.beta ∧ f.beta ≤ isqrtZ D ∧
  isqrtZ D - f.beta < |f.a| ∧ |f.a| ≤ isqrtZ D + f.beta

/-- The initial reduced form `F_init = (1, ⌊√D⌋, ⌊√D⌋² - D)`. -/
def initReducedForm (D : ℤ) : BinForm :=
  ⟨1, isqrtZ D, (isqrtZ D) ^ 2 - D⟩

theorem initReducedForm_isReduced {D : ℤ} (hD : 0 < D) :
    IsReduced D (initReducedForm D) := by
  have hs := isqrtZ_pos hD
  refine ⟨by simp [initReducedForm], by simp [initReducedForm]; omega, le_refl _, ?_, ?_⟩
  · simp [initReducedForm]
  · simp [initReducedForm]; omega

theorem isReduced_a_ne_zero {D : ℤ} {f : BinForm} (hD : 0 < D) (hr : IsReduced D f) :
    f.a ≠ 0 := by
  have : 0 < |f.a| := by linarith [hr.2.2.1, hr.2.2.2.1]
  exact abs_pos.mp this

theorem isReduced_c_ne_zero {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : f.c ≠ 0 := by
  intro hc
  have h1 : f.beta ^ 2 = D := by linarith [hr.1, show f.a * f.c = 0 by simp [hc]]
  exact hns ⟨f.beta, by rw [← sq, h1]⟩

theorem isReduced_a_mul_c_neg {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : f.a * f.c < 0 := by
  have hsq : f.beta ^ 2 ≤ (isqrtZ D) ^ 2 := by nlinarith [hr.2.1, hr.2.2.1]
  have hlt := isqrtZ_sq_lt hD hns
  linarith [hr.1]

theorem isReduced_abs_c_bounds {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) :
    isqrtZ D - f.beta < |f.c| ∧ |f.c| ≤ isqrtZ D + f.beta := by
  have hprod : |f.a| * |f.c| = D - f.beta ^ 2 := by
    rw [← abs_mul, abs_of_neg (isReduced_a_mul_c_neg hD hns hr)]
    linarith [hr.1]
  have hD_lo : (isqrtZ D) ^ 2 < D := isqrtZ_sq_lt hD hns
  have hD_hi : D < (isqrtZ D + 1) ^ 2 := lt_isqrtZ_succ_sq hD
  have ha_lo : isqrtZ D - f.beta + 1 ≤ |f.a| := by linarith [hr.2.2.2.1]
  have ha_hi : |f.a| ≤ isqrtZ D + f.beta := hr.2.2.2.2
  have h1 : (isqrtZ D + f.beta) * (isqrtZ D - f.beta) < |f.a| * |f.c| := by nlinarith
  have h2 : |f.a| * |f.c| < (isqrtZ D - f.beta + 1) * (isqrtZ D + f.beta + 1) := by nlinarith
  constructor <;> nlinarith [hr.2.1, hr.2.2.1]

/-- Action of an `SL₂(ℤ)` matrix `[[t11, t12], [t21, t22]]` on a `BinForm`. -/
def actForm (t11 t12 t21 t22 : ℤ) (f : BinForm) : BinForm :=
  ⟨f.a * t11 ^ 2 + 2 * f.beta * t11 * t21 + f.c * t21 ^ 2,
   f.a * t11 * t12 + f.beta * (t11 * t22 + t12 * t21) + f.c * t21 * t22,
   f.a * t12 ^ 2 + 2 * f.beta * t12 * t22 + f.c * t22 ^ 2⟩

theorem actForm_disc (t11 t12 t21 t22 : ℤ) (hdet : t11 * t22 - t12 * t21 = 1) (f : BinForm) :
    (actForm t11 t12 t21 t22 f).beta ^ 2 -
      (actForm t11 t12 t21 t22 f).a * (actForm t11 t12 t21 t22 f).c =
    f.beta ^ 2 - f.a * f.c := by
  unfold actForm; dsimp only
  have hid :
      (f.a * t11 * t12 + f.beta * (t11 * t22 + t12 * t21) + f.c * t21 * t22) ^ 2 -
        (f.a * t11 ^ 2 + 2 * f.beta * t11 * t21 + f.c * t21 ^ 2) *
          (f.a * t12 ^ 2 + 2 * f.beta * t12 * t22 + f.c * t22 ^ 2) =
      (t11 * t22 - t12 * t21) ^ 2 * (f.beta ^ 2 - f.a * f.c) := by ring
  rw [hid, hdet, one_pow, one_mul]

/-- Forward reduction quotient `q` for `T_ρ = [[0, -1], [1, q]]`. -/
def rhoQ (D : ℤ) (f : BinForm) : ℤ :=
  if 0 < f.c then (isqrtZ D + f.beta) / |f.c|
  else -((isqrtZ D + f.beta) / |f.c|)

/-- Forward reduction step `ρ(f) = actForm 0 (-1) 1 (rhoQ D f) f`. -/
def rhoStep (D : ℤ) (f : BinForm) : BinForm :=
  actForm 0 (-1) 1 (rhoQ D f) f

/-- Backward reduction quotient `q'` for `T_ρ⁻¹ = [[q', 1], [-1, 0]]`. -/
def rhoInvQ (D : ℤ) (f : BinForm) : ℤ :=
  if 0 < f.a then (isqrtZ D + f.beta) / |f.a|
  else -((isqrtZ D + f.beta) / |f.a|)

/-- Backward reduction step `ρ⁻¹(f) = actForm (rhoInvQ D f) 1 (-1) 0 f`. -/
def rhoInv (D : ℤ) (f : BinForm) : BinForm :=
  actForm (rhoInvQ D f) 1 (-1) 0 f

theorem rhoStep_a (D : ℤ) (f : BinForm) : (rhoStep D f).a = f.c := by
  unfold rhoStep actForm; ring

theorem rhoStep_beta (D : ℤ) (f : BinForm) :
    (rhoStep D f).beta = f.c * rhoQ D f - f.beta := by
  unfold rhoStep actForm; ring

theorem rhoStep_isReduced {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : IsReduced D (rhoStep D f) := by
  have hc_ne : f.c ≠ 0 := isReduced_c_ne_zero hD hns hr
  have hc_bds := isReduced_abs_c_bounds hD hns hr
  have hdisc : (rhoStep D f).beta ^ 2 - (rhoStep D f).a * (rhoStep D f).c = D := by
    rw [rhoStep, actForm_disc 0 (-1) 1 (rhoQ D f) (by ring), hr.1]
  set k : ℤ := (isqrtZ D + f.beta) / |f.c|
  have hcq : f.c * rhoQ D f = |f.c| * k := by
    unfold rhoQ
    by_cases hcp : 0 < f.c
    · dsimp only [k]; rw [if_pos hcp, abs_of_pos hcp]
    · dsimp only [k]; rw [if_neg hcp, abs_of_neg (by omega)]; ring
  have hbeta' : (rhoStep D f).beta = |f.c| * k - f.beta := by
    rw [rhoStep_beta, hcq]
  have hc_pos : 0 < |f.c| := abs_pos.mpr hc_ne
  have hk_ge1 : 1 ≤ k := by
    exact Int.le_ediv_of_mul_le hc_pos (by linarith [hc_bds.2])
  have hrem_lo : isqrtZ D + f.beta - |f.c| < |f.c| * k := by
    have hmod := Int.emod_lt_of_pos (isqrtZ D + f.beta) hc_pos
    have hdiv := Int.mul_ediv_add_emod (isqrtZ D + f.beta) |f.c|
    linarith
  have hrem_hi : |f.c| * k ≤ isqrtZ D + f.beta := by
    have hmod := Int.emod_nonneg (isqrtZ D + f.beta) (ne_of_gt hc_pos)
    have hdiv := Int.mul_ediv_add_emod (isqrtZ D + f.beta) |f.c|
    linarith
  have hbeta'_le : (rhoStep D f).beta ≤ isqrtZ D := by linarith
  have hbeta'_lo : isqrtZ D - |f.c| < (rhoStep D f).beta := by linarith
  have hbeta'_pos : 0 < (rhoStep D f).beta := by
    by_cases hle : |f.c| ≤ isqrtZ D
    · omega
    · have hk1 : k = 1 := by
        have : |f.c| * 2 > isqrtZ D + f.beta := by linarith [hr.2.2.1]
        nlinarith
      rw [hbeta', hk1, mul_one]
      have := hc_bds.1; linarith [hr.2.2.1]
  have ha'_eq : (rhoStep D f).a = f.c := rhoStep_a D f
  have ha'_hi : |(rhoStep D f).a| ≤ isqrtZ D + (rhoStep D f).beta := by
    rw [ha'_eq]
    by_cases hk1 : k = 1
    · rw [hbeta', hk1, mul_one]; linarith [hr.2.2.1]
    · have hk2 : 2 ≤ k := by omega
      have : |f.c| ≤ isqrtZ D := by nlinarith [hr.2.2.1]
      omega
  refine ⟨hdisc, hbeta'_pos, hbeta'_le, ?_, ha'_hi⟩
  rw [ha'_eq]; omega

theorem rhoInv_rhoStep {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : rhoInv D (rhoStep D f) = f := by
  have hc_ne : f.c ≠ 0 := isReduced_c_ne_zero hD hns hr
  have hc_pos : 0 < |f.c| := abs_pos.mpr hc_ne
  set k : ℤ := (isqrtZ D + f.beta) / |f.c|
  have hcq : f.c * rhoQ D f = |f.c| * k := by
    unfold rhoQ
    by_cases hcp : 0 < f.c
    · dsimp only [k]; rw [if_pos hcp, abs_of_pos hcp]
    · dsimp only [k]; rw [if_neg hcp, abs_of_neg (by omega)]; ring
  have hbeta' : (rhoStep D f).beta = |f.c| * k - f.beta := by
    rw [rhoStep_beta, hcq]
  -- Prove `(isqrtZ D + (rhoStep D f).beta) / |f.c| = k`
  have hdiv_eq : (isqrtZ D + (rhoStep D f).beta) / |f.c| = k := by
    have hlo : |f.c| * k ≤ isqrtZ D + (rhoStep D f).beta := by
      rw [hbeta']; linarith [hr.2.2.1]
    have hhi : isqrtZ D + (rhoStep D f).beta < |f.c| * (k + 1) := by
      have hc_bds := isReduced_abs_c_bounds hD hns hr
      rw [hbeta']; linarith [hc_bds.1]
    have h1 : k ≤ (isqrtZ D + (rhoStep D f).beta) / |f.c| := Int.le_ediv_of_mul_le hc_pos (by rw [mul_comm]; exact hlo)
    have h2 : (isqrtZ D + (rhoStep D f).beta) / |f.c| < k + 1 := by
      by_contra hge
      have hge' : k + 1 ≤ (isqrtZ D + (rhoStep D f).beta) / |f.c| := by omega
      have := Int.mul_le_of_le_ediv hc_pos hge'
      linarith
    omega
  have hq_eq : rhoInvQ D (rhoStep D f) = rhoQ D f := by
    unfold rhoInvQ rhoQ
    rw [rhoStep_a, hdiv_eq]
  have hq' : rhoInvQ D (rhoStep D f) = rhoQ D f := hq_eq
  unfold rhoInv
  rw [hq']
  unfold rhoStep actForm
  ext <;> dsimp only <;> ring

theorem rhoStep_rhoInv {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : rhoStep D (rhoInv D f) = f := by
  have ha_ne : f.a ≠ 0 := isReduced_a_ne_zero hD hr
  have ha_pos : 0 < |f.a| := abs_pos.mpr ha_ne
  set k : ℤ := (isqrtZ D + f.beta) / |f.a|
  have haq : f.a * rhoInvQ D f = |f.a| * k := by
    unfold rhoInvQ
    by_cases hap : 0 < f.a
    · dsimp only [k]; rw [if_pos hap, abs_of_pos hap]
    · dsimp only [k]; rw [if_neg hap, abs_of_neg (by omega)]; ring
  have hbeta_inv : (rhoInv D f).beta = |f.a| * k - f.beta := by
    unfold rhoInv actForm; dsimp only; linarith
  have hc_inv : (rhoInv D f).c = f.a := by
    unfold rhoInv actForm; dsimp only; ring
  have hdiv_eq : (isqrtZ D + (rhoInv D f).beta) / |f.a| = k := by
    have hlo : |f.a| * k ≤ isqrtZ D + (rhoInv D f).beta := by
      rw [hbeta_inv]; linarith [hr.2.2.1]
    have hhi : isqrtZ D + (rhoInv D f).beta < |f.a| * (k + 1) := by
      rw [hbeta_inv]; linarith [hr.2.2.2.1]
    have h1 : k ≤ (isqrtZ D + (rhoInv D f).beta) / |f.a| := Int.le_ediv_of_mul_le ha_pos (by rw [mul_comm]; exact hlo)
    have h2 : (isqrtZ D + (rhoInv D f).beta) / |f.a| < k + 1 := by
      by_contra hge
      have hge' : k + 1 ≤ (isqrtZ D + (rhoInv D f).beta) / |f.a| := by omega
      have := Int.mul_le_of_le_ediv ha_pos hge'
      linarith
    omega
  have hq_eq : rhoQ D (rhoInv D f) = rhoInvQ D f := by
    unfold rhoQ rhoInvQ
    rw [hc_inv, hdiv_eq]
  have hq' : rhoQ D (rhoInv D f) = rhoInvQ D f := hq_eq
  unfold rhoStep
  rw [hq']
  unfold rhoInv actForm
  ext <;> dsimp only <;> ring

theorem rhoInv_isReduced {D : ℤ} {f : BinForm} (hD : 0 < D) (hns : ¬ IsSquare D)
    (hr : IsReduced D f) : IsReduced D (rhoInv D f) := by
  -- Symmetric to `rhoStep_isReduced` with `a` and `c` swapped
  have ha_ne : f.a ≠ 0 := isReduced_a_ne_zero hD hr
  have ha_pos : 0 < |f.a| := abs_pos.mpr ha_ne
  have hdisc : (rhoInv D f).beta ^ 2 - (rhoInv D f).a * (rhoInv D f).c = D := by
    rw [rhoInv, actForm_disc (rhoInvQ D f) 1 (-1) 0 (by ring), hr.1]
  set k : ℤ := (isqrtZ D + f.beta) / |f.a|
  have haq : f.a * rhoInvQ D f = |f.a| * k := by
    unfold rhoInvQ
    by_cases hap : 0 < f.a
    · dsimp only [k]; rw [if_pos hap, abs_of_pos hap]
    · dsimp only [k]; rw [if_neg hap, abs_of_neg (by omega)]; ring
  have hbeta' : (rhoInv D f).beta = |f.a| * k - f.beta := by
    unfold rhoInv actForm; dsimp only; linarith
  have hc' : (rhoInv D f).c = f.a := by unfold rhoInv actForm; dsimp only; ring
  have hk_ge1 : 1 ≤ k := Int.le_ediv_of_mul_le ha_pos (by linarith [hr.2.2.2.2])
  have hrem_lo : isqrtZ D + f.beta - |f.a| < |f.a| * k := by
    have hmod := Int.emod_lt_of_pos (isqrtZ D + f.beta) ha_pos
    have hdiv := Int.mul_ediv_add_emod (isqrtZ D + f.beta) |f.a|
    linarith
  have hrem_hi : |f.a| * k ≤ isqrtZ D + f.beta := by
    have hmod := Int.emod_nonneg (isqrtZ D + f.beta) (ne_of_gt ha_pos)
    have hdiv := Int.mul_ediv_add_emod (isqrtZ D + f.beta) |f.a|
    linarith
  have hbeta'_le : (rhoInv D f).beta ≤ isqrtZ D := by linarith
  have hbeta'_lo : isqrtZ D - |f.a| < (rhoInv D f).beta := by linarith
  have hbeta'_pos : 0 < (rhoInv D f).beta := by
    by_cases hle : |f.a| ≤ isqrtZ D
    · omega
    · have hk1 : k = 1 := by
        have : |f.a| * 2 > isqrtZ D + f.beta := by linarith [hr.2.2.1]
        nlinarith
      rw [hbeta', hk1, mul_one]; linarith [hr.2.2.1]
  have hc'_hi : |(rhoInv D f).c| ≤ isqrtZ D + (rhoInv D f).beta := by
    rw [hc']
    by_cases hk1 : k = 1
    · rw [hbeta', hk1, mul_one]; linarith [hr.2.2.1]
    · have hk2 : 2 ≤ k := by omega
      have : |f.a| ≤ isqrtZ D := by nlinarith [hr.2.2.1]
      omega
  -- Now deduce `isqrtZ D - beta' < |a'| ≤ isqrtZ D + beta'` from `|a'| * |c'| = D - beta'^2`
  have hac_neg : (rhoInv D f).a * (rhoInv D f).c < 0 := by
    have hsq : (rhoInv D f).beta ^ 2 ≤ (isqrtZ D) ^ 2 := by nlinarith
    linarith [isqrtZ_sq_lt hD hns, hdisc]
  have hprod : |(rhoInv D f).a| * |(rhoInv D f).c| = D - (rhoInv D f).beta ^ 2 := by
    rw [← abs_mul, abs_of_neg hac_neg]; linarith [hdisc]
  have hD_lo := isqrtZ_sq_lt hD hns
  have hD_hi := lt_isqrtZ_succ_sq hD
  have hc'_lo : isqrtZ D - (rhoInv D f).beta + 1 ≤ |(rhoInv D f).c| := by rw [hc']; omega
  have h1 : (isqrtZ D + (rhoInv D f).beta) * (isqrtZ D - (rhoInv D f).beta) <
      |(rhoInv D f).a| * |(rhoInv D f).c| := by nlinarith
  have h2 : |(rhoInv D f).a| * |(rhoInv D f).c| <
      (isqrtZ D - (rhoInv D f).beta + 1) * (isqrtZ D + (rhoInv D f).beta + 1) := by nlinarith
  refine ⟨hdisc, hbeta'_pos, hbeta'_le, ?_, ?_⟩ <;> nlinarith

/-! ### 3. Real distance `|u + v√D|` and exact growth along `rhoStep` -/

/-- The real value `u + v√D`. -/
noncomputable def quadVal (D u v : ℤ) : ℝ := (u : ℝ) + (v : ℝ) * Real.sqrt (D : ℝ)

/-- The conjugate real value `u - v√D`. -/
noncomputable def quadConj (D u v : ℤ) : ℝ := (u : ℝ) - (v : ℝ) * Real.sqrt (D : ℝ)

/-- `SL₂(ℤ)` representation of a `BinForm` by a matrix `[[u, r], [v, s]]`. -/
structure FormRep (D : ℤ) where
  f : BinForm
  u : ℤ
  v : ℤ
  r : ℤ
  s : ℤ
  hdet : u * s - v * r = 1
  ha : u ^ 2 - D * v ^ 2 = f.a
  hb : u * r - D * v * s = f.beta
  hc : r ^ 2 - D * s ^ 2 = f.c

theorem FormRep.disc {D : ℤ} (R : FormRep D) : R.f.beta ^ 2 - R.f.a * R.f.c = D := by
  have hid : (R.u * R.r - D * R.v * R.s) ^ 2 - (R.u ^ 2 - D * R.v ^ 2) * (R.r ^ 2 - D * R.s ^ 2) =
      D * (R.u * R.s - R.v * R.r) ^ 2 := by ring
  rw [← R.ha, ← R.hb, ← R.hc, hid, R.hdet]; ring

theorem quadVal_mul_conj {D : ℤ} (hD : 0 ≤ D) (u v : ℤ) :
    quadVal D u v * quadConj D u v = ((u ^ 2 - D * v ^ 2 : ℤ) : ℝ) := by
  unfold quadVal quadConj
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD)
  push_cast
  nlinarith

/-- Fundamental algebraic identity: `a * (r + s√D) = (β + √D) * (u + v√D)`. -/
theorem FormRep.mul_r_s {D : ℤ} (hD : 0 ≤ D) (R : FormRep D) :
    (R.f.a : ℝ) * quadVal D R.r R.s =
      ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * quadVal D R.u R.v := by
  unfold quadVal
  have hsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) := Real.mul_self_sqrt (by exact_mod_cast hD)
  have h1 : (R.u : ℝ) * (R.f.beta : ℝ) + (D : ℝ) * (R.v : ℝ) = (R.f.a : ℝ) * (R.r : ℝ) := by
    have : R.u * R.f.beta + D * R.v = R.f.a * R.r := by
      rw [← R.ha, ← R.hb]
      have hd := R.hdet
      calc R.u * (R.u * R.r - D * R.v * R.s) + D * R.v
          = R.u * (R.u * R.r - D * R.v * R.s) + D * R.v * (R.u * R.s - R.v * R.r) := by rw [hd, mul_one]
        _ = (R.u ^ 2 - D * R.v ^ 2) * R.r := by ring
    exact_mod_cast this
  have h2 : (R.v : ℝ) * (R.f.beta : ℝ) + (R.u : ℝ) = (R.f.a : ℝ) * (R.s : ℝ) := by
    have : R.v * R.f.beta + R.u = R.f.a * R.s := by
      rw [← R.ha, ← R.hb]
      have hd := R.hdet
      calc R.v * (R.u * R.r - D * R.v * R.s) + R.u
          = R.v * (R.u * R.r - D * R.v * R.s) + R.u * (R.u * R.s - R.v * R.r) := by rw [hd, mul_one]
        _ = (R.u ^ 2 - D * R.v ^ 2) * R.s := by ring
    exact_mod_cast this
  calc (R.f.a : ℝ) * ((R.r : ℝ) + (R.s : ℝ) * Real.sqrt (D : ℝ))
      = ((R.f.a : ℝ) * (R.r : ℝ)) + ((R.f.a : ℝ) * (R.s : ℝ)) * Real.sqrt (D : ℝ) := by ring
    _ = ((R.u : ℝ) * (R.f.beta : ℝ) + (D : ℝ) * (R.v : ℝ)) + ((R.v : ℝ) * (R.f.beta : ℝ) + (R.u : ℝ)) * Real.sqrt (D : ℝ) := by rw [← h1, ← h2]
    _ = ((R.f.beta : ℝ) * (R.u : ℝ) + (R.v : ℝ) * (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ))) +
          ((R.v : ℝ) * (R.f.beta : ℝ) + (R.u : ℝ)) * Real.sqrt (D : ℝ) := by rw [hsq]; ring
    _ = ((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) * ((R.u : ℝ) + (R.v : ℝ) * Real.sqrt (D : ℝ)) := by ring

/-- Apply an `SL₂(ℤ)` matrix `[[t11, t12], [t21, t22]]` to a `FormRep`. -/
def FormRep.act {D : ℤ} (R : FormRep D) (t11 t12 t21 t22 : ℤ)
    (hdet : t11 * t22 - t12 * t21 = 1) : FormRep D where
  f := actForm t11 t12 t21 t22 R.f
  u := R.u * t11 + R.r * t21
  v := R.v * t11 + R.s * t21
  r := R.u * t12 + R.r * t22
  s := R.v * t12 + R.s * t22
  hdet := by
    have := R.hdet
    nlinarith [show (R.u * t11 + R.r * t21) * (R.v * t12 + R.s * t22) -
      (R.v * t11 + R.s * t21) * (R.u * t12 + R.r * t22) =
      (R.u * R.s - R.v * R.r) * (t11 * t22 - t12 * t21) by ring]
  ha := by
    unfold actForm; dsimp only; rw [← R.ha, ← R.hb, ← R.hc]; ring
  hb := by
    unfold actForm; dsimp only; rw [← R.ha, ← R.hb, ← R.hc]; ring
  hc := by
    unfold actForm; dsimp only; rw [← R.ha, ← R.hb, ← R.hc]; ring

/-- Forward `rhoStep` on a `FormRep`. -/
def FormRep.rho {D : ℤ} (R : FormRep D) : FormRep D :=
  R.act 0 (-1) 1 (rhoQ D R.f) (by ring)

/-- Backward `rhoInv` on a `FormRep`. -/
def FormRep.rhoInv {D : ℤ} (R : FormRep D) : FormRep D :=
  R.act (rhoInvQ D R.f) 1 (-1) 0 (by ring)

theorem FormRep.rho_quadVal {D : ℤ} (hD : 0 < D) (R : FormRep D) (hr : IsReduced D R.f) :
    quadVal D R.rho.u R.rho.v =
      (((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) / (R.f.a : ℝ)) * quadVal D R.u R.v := by
  have ha_ne : (R.f.a : ℝ) ≠ 0 := by exact_mod_cast isReduced_a_ne_zero hD hr
  have hu : R.rho.u = R.r := by unfold FormRep.rho FormRep.act; dsimp only; ring
  have hv : R.rho.v = R.s := by unfold FormRep.rho FormRep.act; dsimp only; ring
  rw [hu, hv]
  have hmul := R.mul_r_s (by omega)
  field_simp [ha_ne]
  linarith

theorem FormRep.rho_abs_quadVal_ratio {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) :
    |quadVal D R.rho.u R.rho.v| =
      (((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R.f.a : ℝ)|) * |quadVal D R.u R.v| := by
  rw [R.rho_quadVal hD hr, abs_mul, abs_div]
  have hnum_pos : 0 < (R.f.beta : ℝ) + Real.sqrt (D : ℝ) := by
    have hb : (0 : ℝ) < (R.f.beta : ℝ) := by exact_mod_cast hr.2.1
    have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    linarith
  rw [abs_of_pos hnum_pos]

/-- Each `rhoStep` strictly increases `|u + v√D|` by a factor in `(1, 2√D)`. -/
theorem rho_factor_bounds {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {f : BinForm} (hr : IsReduced D f) :
    1 < ((f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(f.a : ℝ)| ∧
    ((f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(f.a : ℝ)| < 2 * Real.sqrt (D : ℝ) := by
  have ha_pos : (0 : ℝ) < |(f.a : ℝ)| := abs_pos.mpr (by exact_mod_cast isReduced_a_ne_zero hD hr)
  have ha_ge1 : (1 : ℝ) ≤ |(f.a : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |f.a| := Int.one_le_abs (isReduced_a_ne_zero hD hr)
    exact_mod_cast h1
  have hs_lt : (isqrtZ D : ℝ) < Real.sqrt (D : ℝ) := isqrtZ_lt_sqrt hD hns
  have hb_le : (f.beta : ℝ) ≤ (isqrtZ D : ℝ) := by exact_mod_cast hr.2.2.1
  have ha_le : |(f.a : ℝ)| ≤ (isqrtZ D : ℝ) + (f.beta : ℝ) := by
    exact_mod_cast hr.2.2.2.2
  constructor
  · rw [one_lt_div ha_pos]; linarith
  · rw [div_lt_iff₀ ha_pos]
    have h1 : (f.beta : ℝ) + Real.sqrt (D : ℝ) < 2 * Real.sqrt (D : ℝ) := by linarith
    have h2 : 2 * Real.sqrt (D : ℝ) ≤ 2 * Real.sqrt (D : ℝ) * |(f.a : ℝ)| := by
      nlinarith [Real.sqrt_nonneg (D : ℝ)]
    linarith

/-- Two consecutive `rhoStep`s multiply `|u + v√D|` by strictly more than `4/3`. -/
theorem rho_two_step_growth {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {f : BinForm} (hr : IsReduced D f) :
    (4 : ℝ) / 3 <
      (((f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(f.a : ℝ)|) *
      ((((rhoStep D f).beta : ℝ) + Real.sqrt (D : ℝ)) / |((rhoStep D f).a : ℝ)|) := by
  have hr1 := rhoStep_isReduced hD hns hr
  have ha_pos : (0 : ℝ) < |(f.a : ℝ)| := abs_pos.mpr (by exact_mod_cast isReduced_a_ne_zero hD hr)
  have hc_pos : (0 : ℝ) < |(f.c : ℝ)| := abs_pos.mpr (by exact_mod_cast isReduced_c_ne_zero hD hns hr)
  have ha1_eq : (rhoStep D f).a = f.c := rhoStep_a D f
  have hprod : |(f.a : ℝ)| * |(f.c : ℝ)| = (D : ℝ) - (f.beta : ℝ) ^ 2 := by
    have hZ : |f.a| * |f.c| = D - f.beta ^ 2 := by
      rw [← abs_mul, abs_of_neg (isReduced_a_mul_c_neg hD hns hr)]; linarith [hr.1]
    exact_mod_cast hZ
  have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ D))
  have hsD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hb_lt_sqrt : (f.beta : ℝ) < Real.sqrt (D : ℝ) :=
    lt_of_le_of_lt (by exact_mod_cast hr.2.2.1) (isqrtZ_lt_sqrt hD hns)
  have hdenom_pos : 0 < Real.sqrt (D : ℝ) - (f.beta : ℝ) := by linarith
  -- Simplify the product of the two factors to `(beta' + √D) / (√D - beta)`
  have hsimp : (((f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(f.a : ℝ)|) *
      ((((rhoStep D f).beta : ℝ) + Real.sqrt (D : ℝ)) / |((rhoStep D f).a : ℝ)|) =
      (((rhoStep D f).beta : ℝ) + Real.sqrt (D : ℝ)) / (Real.sqrt (D : ℝ) - (f.beta : ℝ)) := by
    rw [ha1_eq]
    have hdiff : |(f.a : ℝ)| * |(f.c : ℝ)| =
        (Real.sqrt (D : ℝ) - (f.beta : ℝ)) * ((f.beta : ℝ) + Real.sqrt (D : ℝ)) := by
      rw [hprod]; nlinarith
    have hnum_ne : (f.beta : ℝ) + Real.sqrt (D : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (f.beta : ℝ) := by exact_mod_cast hr.2.1
      linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (ne_of_gt ha_pos) (ne_of_gt hc_pos)) (ne_of_gt hdenom_pos)]
    rw [hdiff]; ring
  rw [hsimp, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hdenom_pos]
  -- Goal: 4 * (√D - β) < 3 * (β' + √D), i.e., √D < 4β + 3β'
  have hbeta'_pos : (1 : ℝ) ≤ ((rhoStep D f).beta : ℝ) := by
    have : 1 ≤ (rhoStep D f).beta := hr1.2.1; exact_mod_cast this
  have hbeta_pos : (1 : ℝ) ≤ (f.beta : ℝ) := by
    have : 1 ≤ f.beta := hr.2.1; exact_mod_cast this
  have hsqrt_hi : Real.sqrt (D : ℝ) < (isqrtZ D : ℝ) + 1 := sqrt_lt_isqrtZ_succ hD
  -- Key integer inequality: `isqrtZ D < 2 * f.beta + (rhoStep D f).beta`
  have hsumZ : isqrtZ D < 2 * f.beta + (rhoStep D f).beta := by
    have hc_bds := isReduced_abs_c_bounds hD hns hr
    have hk_ge1 : 1 ≤ (isqrtZ D + f.beta) / |f.c| :=
      Int.le_ediv_of_mul_le (abs_pos.mpr (isReduced_c_ne_zero hD hns hr)) (by linarith [hc_bds.2])
    have hcq : f.c * rhoQ D f = |f.c| * ((isqrtZ D + f.beta) / |f.c|) := by
      unfold rhoQ
      have hc_ne := isReduced_c_ne_zero hD hns hr
      by_cases hcp : 0 < f.c
      · rw [if_pos hcp, abs_of_pos hcp]
      · rw [if_neg hcp, abs_of_neg (by omega)]; ring
    have hbeta'_eq : (rhoStep D f).beta = |f.c| * ((isqrtZ D + f.beta) / |f.c|) - f.beta := by
      rw [rhoStep_beta, hcq]
    have h1 : |f.c| ≤ |f.c| * ((isqrtZ D + f.beta) / |f.c|) := by nlinarith [abs_pos.mpr (isReduced_c_ne_zero hD hns hr)]
    omega
  have hsumR : (isqrtZ D : ℝ) + 1 ≤ 2 * (f.beta : ℝ) + ((rhoStep D f).beta : ℝ) := by
    exact_mod_cast (by omega : isqrtZ D + 1 ≤ 2 * f.beta + (rhoStep D f).beta)
  linarith

/-! ### 4. `rhoInv` never jumps over `1`: every reduced principal form lies on the orbit of `F_init` -/

/-- If `R` is reduced and `|u + v√D| = 1`, then `R.f = initReducedForm D`, `v = 0`, `|u| = 1`. -/
theorem isReduced_of_abs_quadVal_eq_one {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {R : FormRep D} (hr : IsReduced D R.f) (h1 : |quadVal D R.u R.v| = 1) :
    R.f = initReducedForm D ∧ R.v = 0 ∧ (R.u = 1 ∨ R.u = -1) := by
  have hv0 : R.v = 0 := by
    by_contra hv
    have habs : (R.u : ℝ) + (R.v : ℝ) * Real.sqrt (D : ℝ) = 1 ∨
        (R.u : ℝ) + (R.v : ℝ) * Real.sqrt (D : ℝ) = -1 := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1
    rcases habs with hpos | hneg
    · have hsq : ((1 - R.u : ℤ) : ℝ) ^ 2 = ((R.v ^ 2 * D : ℤ) : ℝ) := by
        have h2 : (R.v : ℝ) * Real.sqrt (D : ℝ) = (1 : ℝ) - (R.u : ℝ) := by linarith
        have h3 := congrArg (fun x : ℝ => x ^ 2) h2
        rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ D))] at h3
        push_cast; linarith
      have hZ : (1 - R.u) ^ 2 = R.v ^ 2 * D := by exact_mod_cast hsq
      have hdvd : R.v ∣ (1 - R.u) := by
        have hsq_dvd : R.v ^ 2 ∣ (1 - R.u) ^ 2 := ⟨D, hZ⟩
        exact Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp hsq_dvd
      obtain ⟨k, hk⟩ := hdvd
      have hD_sq : D = k ^ 2 := by
        have hv2 : R.v ^ 2 ≠ 0 := pow_ne_zero 2 hv
        have : R.v ^ 2 * k ^ 2 = R.v ^ 2 * D := by rw [← mul_pow, ← hk, hZ]
        exact (mul_left_cancel₀ hv2 this).symm
      exact hns ⟨k, by rw [← sq, hD_sq]⟩
    · have hsq : ((-1 - R.u : ℤ) : ℝ) ^ 2 = ((R.v ^ 2 * D : ℤ) : ℝ) := by
        have h2 : (R.v : ℝ) * Real.sqrt (D : ℝ) = -(1 : ℝ) - (R.u : ℝ) := by linarith
        have h3 := congrArg (fun x : ℝ => x ^ 2) h2
        rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ D))] at h3
        push_cast; linarith
      have hZ : (-1 - R.u) ^ 2 = R.v ^ 2 * D := by exact_mod_cast hsq
      have hdvd : R.v ∣ (-1 - R.u) := by
        have hsq_dvd : R.v ^ 2 ∣ (-1 - R.u) ^ 2 := ⟨D, hZ⟩
        exact Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0) |>.mp hsq_dvd
      obtain ⟨k, hk⟩ := hdvd
      have hD_sq : D = k ^ 2 := by
        have hv2 : R.v ^ 2 ≠ 0 := pow_ne_zero 2 hv
        have : R.v ^ 2 * k ^ 2 = R.v ^ 2 * D := by rw [← mul_pow, ← hk, hZ]
        exact (mul_left_cancel₀ hv2 this).symm
      exact hns ⟨k, by rw [← sq, hD_sq]⟩
  have hu : R.u = 1 ∨ R.u = -1 := by
    rw [hv0] at h1
    unfold quadVal at h1
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    have hZ : |R.u| = 1 := by exact_mod_cast h1
    exact abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp hZ
  have ha1 : R.f.a = 1 := by
    rw [← R.ha, hv0]; rcases hu with h | h <;> simp [h]
  have hb_eq : R.f.beta = isqrtZ D := by
    have hlo := hr.2.2.2.1
    have hhi := hr.2.2.1
    rw [ha1, abs_one] at hlo
    omega
  have hc_eq : R.f.c = (isqrtZ D) ^ 2 - D := by
    have := hr.1
    rw [ha1, hb_eq] at this; linarith
  refine ⟨?_, hv0, hu⟩
  cases hf : R.f
  simp only [hf] at ha1 hb_eq hc_eq
  simp [initReducedForm, ha1, hb_eq, hc_eq]

/-- `rhoInv` never jumps strictly over `1`: if `R` is reduced and `|u + v√D| > 1`,
then `|R.rhoInv.u + R.rhoInv.v * √D| ≥ 1`. -/
theorem rhoInv_abs_quadVal_ge_one {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    {R : FormRep D} (hr : IsReduced D R.f) (hgt : 1 < |quadVal D R.u R.v|) :
    1 ≤ |quadVal D R.rhoInv.u R.rhoInv.v| := by
  by_contra hlt
  push_neg at hlt
  set R' := R.rhoInv
  have hr' : IsReduced D R'.f := rhoInv_isReduced hD hns hr
  -- The inverse step followed by reduction restores both coordinates.
  have hrho_uv : R'.rho.u = R.u ∧ R'.rho.v = R.v := by
    exact ⟨by simp [R', FormRep.rho, FormRep.rhoInv, FormRep.act],
           by simp [R', FormRep.rho, FormRep.rhoInv, FormRep.act]⟩
  have hstep : |quadVal D R.u R.v| =
      (((R'.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R'.f.a : ℝ)|) * |quadVal D R'.u R'.v| := by
    rw [← hrho_uv.1, ← hrho_uv.2]
    exact R'.rho_abs_quadVal_ratio hD hns hr'
  have hprod' : |quadVal D R'.u R'.v| * |quadConj D R'.u R'.v| = |(R'.f.a : ℝ)| := by
    rw [← abs_mul, quadVal_mul_conj (by omega), R'.ha]
  have hx'_pos : 0 < |quadVal D R'.u R'.v| := by
    by_contra h0
    have hz : |quadVal D R'.u R'.v| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [hz, zero_mul] at hprod'
    have := isReduced_a_ne_zero hD hr'
    have : |(R'.f.a : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast this)
    exact this hprod'.symm
  -- Identity: `|quadConj D R'.u R'.v| * |quadVal D R.u R.v| = R'.f.beta + √D`
  have hkey : |quadConj D R'.u R'.v| * |quadVal D R.u R.v| = (R'.f.beta : ℝ) + Real.sqrt (D : ℝ) := by
    rw [hstep]
    have ha'_ne : |(R'.f.a : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast isReduced_a_ne_zero hD hr')
    calc |quadConj D R'.u R'.v| * ((((R'.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R'.f.a : ℝ)|) * |quadVal D R'.u R'.v|)
        = (((R'.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R'.f.a : ℝ)|) * (|quadVal D R'.u R'.v| * |quadConj D R'.u R'.v|) := by ring
      _ = (((R'.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R'.f.a : ℝ)|) * |(R'.f.a : ℝ)| := by rw [hprod']
      _ = (R'.f.beta : ℝ) + Real.sqrt (D : ℝ) := div_mul_cancel₀ _ ha'_ne
  -- Since `|quadVal D R'.u R'.v| < 1` and `(R'.u, R'.v) ≠ (0, 0)`, we must have `R'.v ≠ 0`
  have hv'_ne : R'.v ≠ 0 := by
    intro hv0
    have hdet := R'.hdet
    rw [hv0] at hdet hlt
    have hu_ne : R'.u ≠ 0 := by intro hu0; rw [hu0] at hdet; norm_num at hdet
    unfold quadVal at hlt
    simp only [Int.cast_zero, zero_mul, add_zero] at hlt
    have : (1 : ℝ) ≤ |(R'.u : ℝ)| := by exact_mod_cast Int.one_le_abs hu_ne
    linarith
  have hconj'_gt : 2 * Real.sqrt (D : ℝ) - 1 < |quadConj D R'.u R'.v| := by
    have htri : |2 * (R'.v : ℝ) * Real.sqrt (D : ℝ)| ≤
        |quadVal D R'.u R'.v| + |quadConj D R'.u R'.v| := by
      have heq : 2 * (R'.v : ℝ) * Real.sqrt (D : ℝ) = quadVal D R'.u R'.v - quadConj D R'.u R'.v := by
        unfold quadVal quadConj; ring
      rw [heq]
      exact abs_sub _ _
    have hv_ge1 : (1 : ℝ) ≤ |(R'.v : ℝ)| := by exact_mod_cast Int.one_le_abs hv'_ne
    have h2 : 2 * Real.sqrt (D : ℝ) ≤ |2 * (R'.v : ℝ) * Real.sqrt (D : ℝ)| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hD))]
      nlinarith [Real.sqrt_nonneg (D : ℝ)]
    linarith
  -- From `hkey`, `|quadVal D R.u R.v| < 2`
  have hx_lt2 : |quadVal D R.u R.v| < 2 := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by
      have hD_ge2 : 2 ≤ D := by
        by_contra hlt2
        have hD1 : D = 1 := by omega
        exact hns ⟨1, by simp [hD1]⟩
      exact_mod_cast hD_ge2
    have hsq2 : (1.4 : ℝ) < Real.sqrt (D : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hb'_lt : (R'.f.beta : ℝ) < Real.sqrt (D : ℝ) :=
      lt_of_le_of_lt (by exact_mod_cast hr'.2.2.1) (isqrtZ_lt_sqrt hD hns)
    nlinarith [hkey, hconj'_gt]
  -- Also `|quadConj D R.u R.v| = |R.f.a| / |quadVal D R.u R.v| < 2√D`
  have hprod : |quadVal D R.u R.v| * |quadConj D R.u R.v| = |(R.f.a : ℝ)| := by
    rw [← abs_mul, quadVal_mul_conj (by omega), R.ha]
  have hconj_lt : |quadConj D R.u R.v| < 2 * Real.sqrt (D : ℝ) := by
    have ha_le : |(R.f.a : ℝ)| ≤ (isqrtZ D : ℝ) + (R.f.beta : ℝ) := by exact_mod_cast hr.2.2.2.2
    have hb_le : (R.f.beta : ℝ) ≤ (isqrtZ D : ℝ) := by exact_mod_cast hr.2.2.1
    have hs_lt := isqrtZ_lt_sqrt hD hns
    nlinarith [hprod, hgt, abs_nonneg (quadConj D R.u R.v)]
  -- Therefore `|2 * R.v * √D| < 2 + 2√D`, forcing `|R.v| ≤ 1`.
  have hv_le1 : |R.v| ≤ 1 := by
    have htri : |2 * (R.v : ℝ) * Real.sqrt (D : ℝ)| ≤ |quadVal D R.u R.v| + |quadConj D R.u R.v| := by
      have heq : 2 * (R.v : ℝ) * Real.sqrt (D : ℝ) = quadVal D R.u R.v - quadConj D R.u R.v := by
        unfold quadVal quadConj; ring
      rw [heq]; exact abs_sub _ _
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hD))] at htri
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by
      have : 2 ≤ D := by
        by_contra hlt2
        have hD1 : D = 1 := by omega
        exact hns ⟨1, by simp [hD1]⟩
      exact_mod_cast this
    have hsq2 : (1.4 : ℝ) < Real.sqrt (D : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hv_lt2 : |(R.v : ℝ)| < 2 := by nlinarith
    have hv_lt2Z : |R.v| < 2 := by exact_mod_cast hv_lt2
    linarith
  -- Check the three cases `R.v = 0`, `R.v = 1`, `R.v = -1`
  have hv_ne0 : R.v ≠ 0 := by
    intro hv0
    have hdet := R.hdet; rw [hv0] at hdet
    have hu_eq : R.u = 1 ∨ R.u = -1 := by
      have h1 : R.u * R.s = 1 := by linarith
      exact Int.eq_one_or_neg_one_of_mul_eq_one h1
    unfold quadVal at hgt
    rw [hv0] at hgt; simp only [Int.cast_zero, zero_mul, add_zero] at hgt
    rcases hu_eq with h | h <;> simp [h] at hgt
  -- So `|R.v| = 1`, hence `|R.u + R.v * √D| ∈ (1, 2)` forces `|R.u| = isqrtZ D - 1` or `isqrtZ D + 2`
  have hv_abs1 : |R.v| = 1 := le_antisymm hv_le1 (Int.one_le_abs hv_ne0)
  have hv_sq : R.v ^ 2 = 1 := by
    rw [← sq_abs, hv_abs1, one_pow]
  have hsD_lt := isqrtZ_lt_sqrt hD hns
  have hsD_hi := sqrt_lt_isqrtZ_succ hD
  have habs_u_bounds : (isqrtZ D : ℝ) - 2 < |(R.u : ℝ)| ∧ |(R.u : ℝ)| < (isqrtZ D : ℝ) + 3 := by
    have htri1 : |(R.v : ℝ) * Real.sqrt (D : ℝ)| - |(R.u : ℝ)| ≤ |quadVal D R.u R.v| := by
      have := abs_sub_abs_le_abs_add (R.v * Real.sqrt (D : ℝ)) (R.u : ℝ)
      unfold quadVal; rw [add_comm] at this; linarith
    have htri2 : |(R.u : ℝ)| - |(R.v : ℝ) * Real.sqrt (D : ℝ)| ≤ |quadVal D R.u R.v| := by
      have := abs_sub_abs_le_abs_add (R.u : ℝ) (R.v * Real.sqrt (D : ℝ))
      unfold quadVal; linarith
    have hv1 : |(R.v : ℝ) * Real.sqrt (D : ℝ)| = Real.sqrt (D : ℝ) := by
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by exact_mod_cast hD))]
      have : |(R.v : ℝ)| = 1 := by exact_mod_cast hv_abs1
      rw [this, one_mul]
    rw [hv1] at htri1 htri2
    constructor <;> linarith
  -- Use the bound on the leading coefficient to restrict the possible values of the first
  -- coordinate.
  have ha_eq : R.f.a = R.u ^ 2 - D := by rw [← R.ha, hv_sq, mul_one]
  have ha_le2s : |R.f.a| ≤ 2 * isqrtZ D := by linarith [hr.2.2.1, hr.2.2.2.2]
  -- If `|R.u| ≥ isqrtZ D + 2`, then `R.u^2 - D > 2*isqrtZ D`, contradicting `ha_le2s`.
  have hu_le : |R.u| ≤ isqrtZ D + 1 := by
    by_contra hge
    have hge' : isqrtZ D + 2 ≤ |R.u| := by omega
    have hsq_u : (isqrtZ D + 2) ^ 2 ≤ R.u ^ 2 := by
      rw [← sq_abs R.u]; nlinarith [isqrtZ_pos hD]
    have hD_hiZ := lt_isqrtZ_succ_sq hD
    have : R.f.a > 2 * isqrtZ D := by nlinarith
    linarith [le_abs_self R.f.a]
  -- If `|R.u| ≤ isqrtZ D - 1`, then `R.u^2 - D ≤ -(2*isqrtZ D)` with equality only when `|R.u| = isqrtZ D - 1` and `D = (isqrtZ D)^2 + 1`
  by_cases hcase : |R.u| ≤ isqrtZ D - 1
  · have hsq_u : R.u ^ 2 ≤ (isqrtZ D - 1) ^ 2 := by
      rw [← sq_abs R.u]; nlinarith [isqrtZ_pos hD, abs_nonneg R.u]
    have hD_loZ := isqrtZ_sq_lt hD hns
    -- `D - R.u^2 ≥ (sD^2 + 1) - (sD - 1)^2 = 2*sD`, and `|a| ≤ 2*sD` forces `D = sD^2 + 1`, `|u| = sD - 1`, `a = -2*sD`, `β = sD`.
    have ha_neg_ge : -(2 * isqrtZ D) ≤ R.f.a := (abs_le.mp ha_le2s).1
    have hD_eq : D = (isqrtZ D) ^ 2 + 1 := by nlinarith
    have hsq_eq : R.u ^ 2 = (isqrtZ D - 1) ^ 2 := by nlinarith
    have ha_val : R.f.a = -(2 * isqrtZ D) := by nlinarith
    have hb_val : R.f.beta = isqrtZ D := by
      have : |R.f.a| = 2 * isqrtZ D := by rw [ha_val, abs_neg, abs_of_pos (by linarith [isqrtZ_pos hD])]
      linarith [hr.2.2.1, hr.2.2.2.2]
    -- Eliminate `R.r` from `R.u * R.s - R.v * R.r = 1` and `R.u * R.r - D * R.v * R.s = R.f.beta`:
    -- `R.v * R.f.beta = R.u * (R.u * R.s - 1) - D * R.v^2 * R.s = R.f.a * R.s - R.u`.
    have hmod : R.v * R.f.beta = R.f.a * R.s - R.u := by
      have h1 := R.hdet; have h2 := R.hb; have h3 := R.ha
      calc R.v * R.f.beta = R.v * (R.u * R.r - D * R.v * R.s) := by rw [← h2]
        _ = R.u * (R.v * R.r) - D * R.v ^ 2 * R.s := by ring
        _ = R.u * (R.u * R.s - 1) - D * R.v ^ 2 * R.s := by rw [show R.v * R.r = R.u * R.s - 1 by linarith]
        _ = (R.u ^ 2 - D * R.v ^ 2) * R.s - R.u := by ring
        _ = R.f.a * R.s - R.u := by rw [h3]
    rw [ha_val, hb_val] at hmod
    have hu_eq : R.u = isqrtZ D - 1 ∨ R.u = -(isqrtZ D - 1) := by
      have : |R.u| = isqrtZ D - 1 := by
        have h1 : (|R.u| - (isqrtZ D - 1)) * (|R.u| + (isqrtZ D - 1)) = 0 := by
          rw [← sq_abs R.u] at hsq_eq; nlinarith
        rcases mul_eq_zero.mp h1 with h | h <;> linarith [abs_nonneg R.u, isqrtZ_pos hD]
      exact abs_eq (by linarith [isqrtZ_pos hD]) |>.mp this
    have hv_cases : R.v = 1 ∨ R.v = -1 := abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp (by have := Int.one_le_abs hv_ne0; omega)
    -- In all 4 sign combinations, `2 * isqrtZ D ∣ (R.u + R.v * isqrtZ D)` fails (it's `±1` or `±(2*sD - 1)`).
    have hsD_pos := isqrtZ_pos hD
    rcases hv_cases with hv1 | hv1 <;> rcases hu_eq with hu1 | hu1 <;> rw [hv1, hu1] at hmod
    · have h2 : (2 : ℤ) ∣ 1 := ⟨isqrtZ D * (R.s + 1), by linarith⟩; omega
    · have h2 : (2 : ℤ) ∣ (-1) := ⟨isqrtZ D * R.s, by linarith⟩; omega
    · have h2 : (2 : ℤ) ∣ 1 := ⟨isqrtZ D * R.s, by linarith⟩; omega
    · have h2 : (2 : ℤ) ∣ (-1) := ⟨isqrtZ D * (R.s - 1), by linarith⟩; omega
  · -- Remaining case: `|R.u| = isqrtZ D` or `|R.u| = isqrtZ D + 1`
    have hu_ge : isqrtZ D ≤ |R.u| := by omega
    have hv_cases : R.v = 1 ∨ R.v = -1 := abs_eq (by omega : (0 : ℤ) ≤ 1) |>.mp (by have := Int.one_le_abs hv_ne0; omega)
    have hsD1 : (1 : ℝ) ≤ (isqrtZ D : ℝ) := by exact_mod_cast isqrtZ_pos hD
    -- If `R.u` and `R.v` have opposite signs, `|u + v√D| < 1`; if same sign, `|u + v√D| ≥ sD + √D > 2`.
    rcases hv_cases with hv1 | hv1
    · rw [hv1] at hgt hx_lt2
      unfold quadVal at hgt hx_lt2
      simp only [Int.cast_one, one_mul] at hgt hx_lt2
      by_cases hu_pos : 0 ≤ R.u
      · have hu_R : (isqrtZ D : ℝ) ≤ (R.u : ℝ) := by
          rw [abs_of_nonneg hu_pos] at hu_ge; exact_mod_cast hu_ge
        have : (2 : ℝ) < (R.u : ℝ) + Real.sqrt (D : ℝ) := by linarith
        rw [abs_of_pos (by linarith)] at hx_lt2; linarith
      · have hu_R1 : -(isqrtZ D : ℝ) - 1 ≤ (R.u : ℝ) := by
          rw [abs_of_neg (by omega)] at hu_le
          have hZ : -(isqrtZ D) - 1 ≤ R.u := by omega
          exact_mod_cast hZ
        have hu_R2 : (R.u : ℝ) ≤ -(isqrtZ D : ℝ) := by
          rw [abs_of_neg (by omega)] at hu_ge; exact_mod_cast (by omega : R.u ≤ -isqrtZ D)
        have : |(R.u : ℝ) + Real.sqrt (D : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        linarith
    · rw [hv1] at hgt hx_lt2
      unfold quadVal at hgt hx_lt2
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hgt hx_lt2
      by_cases hu_pos : 0 ≤ R.u
      · have hu_R1 : (isqrtZ D : ℝ) ≤ (R.u : ℝ) := by
          rw [abs_of_nonneg hu_pos] at hu_ge; exact_mod_cast hu_ge
        have hu_R2 : (R.u : ℝ) ≤ (isqrtZ D : ℝ) + 1 := by
          rw [abs_of_nonneg hu_pos] at hu_le; exact_mod_cast hu_le
        have : |(R.u : ℝ) + -Real.sqrt (D : ℝ)| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        linarith
      · have hu_R : (R.u : ℝ) ≤ -(isqrtZ D : ℝ) := by
          rw [abs_of_neg (by omega)] at hu_ge; exact_mod_cast (by omega : R.u ≤ -isqrtZ D)
        have : (R.u : ℝ) + -Real.sqrt (D : ℝ) < -2 := by linarith
        rw [abs_of_neg (by linarith)] at hx_lt2; linarith

/-! ### 5. Finite cardinality of reduced forms and existence of bounded Pell unit -/

/-- All reduced forms of discriminant `4D` live inside a finite box of cardinality `≤ 8 * D`. -/
def reducedFormBox (D : ℤ) : Finset BinForm :=
  let s := Nat.sqrt D.toNat
  ((Finset.Icc (1 : ℤ) (s : ℤ)) ×ˢ
    (Finset.Icc (-(2 * (s : ℤ))) (2 * (s : ℤ)))).image (fun p =>
      ⟨p.2, p.1, (p.1 ^ 2 - D) / p.2⟩)

theorem mem_reducedFormBox {D : ℤ} (hD : 0 < D) {f : BinForm} (hr : IsReduced D f) :
    f ∈ reducedFormBox D := by
  unfold reducedFormBox
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  -- mem_product handles ×ˢ
  refine ⟨(f.beta, f.a), ⟨⟨hr.2.1, hr.2.2.1⟩, ?_⟩, ?_⟩
  · have : |f.a| ≤ 2 * isqrtZ D := by linarith [hr.2.2.1, hr.2.2.2.2]
    exact abs_le.mp this
  · have ha_ne : f.a ≠ 0 := isReduced_a_ne_zero hD hr
    have hc_eq : (f.beta ^ 2 - D) / f.a = f.c := by
      have : f.beta ^ 2 - D = f.a * f.c := by linarith [hr.1]
      rw [this, Int.mul_ediv_cancel_left _ ha_ne]
    cases f; simp_all

theorem card_reducedFormBox_le {D : ℤ} (hD : 0 < D) :
    (reducedFormBox D).card ≤ 8 * D.toNat := by
  unfold reducedFormBox
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  simp only [Int.card_Icc]
  set s := Nat.sqrt D.toNat
  have hs2 : s * s ≤ D.toNat := Nat.sqrt_le D.toNat
  have hs1 : 1 ≤ s := by rw [Nat.le_sqrt]; omega
  have h1 : ((s : ℤ) + 1 - 1).toNat = s := by omega
  have h2 : (2 * (s : ℤ) + 1 - -(2 * (s : ℤ))).toNat = 4 * s + 1 := by omega
  rw [h1, h2]
  nlinarith

/-- The initial `FormRep` for `F_init = (1, ⌊√D⌋, ⌊√D⌋² - D)`, reached in 1 unimodular step from `F₀`. -/
def initFormRep (D : ℤ) : FormRep D where
  f := initReducedForm D
  u := 1
  v := 0
  r := isqrtZ D
  s := 1
  hdet := by ring
  ha := by simp [initReducedForm]
  hb := by simp [initReducedForm]
  hc := by simp [initReducedForm]

/-- Iterate `FormRep.rho` `n` times. -/
def FormRep.rhoIter {D : ℤ} (R : FormRep D) : ℕ → FormRep D
  | 0 => R
  | n + 1 => (R.rhoIter n).rho

theorem FormRep.rhoIter_isReduced {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) : ∀ n : ℕ, IsReduced D (R.rhoIter n).f
  | 0 => hr
  | n + 1 => rhoStep_isReduced hD hns (R.rhoIter_isReduced hD hns hr n)

theorem FormRep.rhoIter_f_eq {D : ℤ} (R : FormRep D) :
    ∀ n : ℕ, (R.rhoIter n).f = (rhoStep D)^[n] R.f
  | 0 => rfl
  | n + 1 => by
    rw [FormRep.rhoIter, Function.iterate_succ_apply']
    change rhoStep D (R.rhoIter n).f = _
    rw [R.rhoIter_f_eq n]

theorem FormRep.rhoIter_abs_quadVal_le {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) :
    ∀ n : ℕ, |quadVal D (R.rhoIter n).u (R.rhoIter n).v| ≤
      (2 * Real.sqrt (D : ℝ)) ^ n * |quadVal D R.u R.v|
  | 0 => by simp [FormRep.rhoIter]
  | n + 1 => by
    have hrn := R.rhoIter_isReduced hD hns hr n
    have hstep := (R.rhoIter n).rho_abs_quadVal_ratio hD hns hrn
    have hfac := (rho_factor_bounds hD hns hrn).2
    have ih := R.rhoIter_abs_quadVal_le hD hns hr n
    rw [FormRep.rhoIter, hstep, pow_succ']
    have hnn : 0 ≤ |quadVal D (R.rhoIter n).u (R.rhoIter n).v| := abs_nonneg _
    have h2s : 0 ≤ 2 * Real.sqrt (D : ℝ) := by positivity
    calc (((R.rhoIter n).f.beta : ℝ) + Real.sqrt (D : ℝ)) / |((R.rhoIter n).f.a : ℝ)| *
          |quadVal D (R.rhoIter n).u (R.rhoIter n).v|
        ≤ (2 * Real.sqrt (D : ℝ)) * |quadVal D (R.rhoIter n).u (R.rhoIter n).v| :=
          mul_le_mul_of_nonneg_right (le_of_lt hfac) hnn
      _ ≤ (2 * Real.sqrt (D : ℝ)) * ((2 * Real.sqrt (D : ℝ)) ^ n * |quadVal D R.u R.v|) :=
          mul_le_mul_of_nonneg_left ih h2s
      _ = (2 * Real.sqrt (D : ℝ)) * (2 * Real.sqrt (D : ℝ)) ^ n * |quadVal D R.u R.v| := by ring

/-- Every `rhoStep` orbit starting from `initFormRep D` returns to `initReducedForm D`
within `1 ≤ L ≤ 8 * D.toNat` steps, giving a Pell unit `u^2 - D v^2 = 1` with
`1 < |u + v√D| ≤ (2√D)^(8D)`. -/
theorem exists_pell_period {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ 8 * D.toNat ∧
      ((initFormRep D).rhoIter L).f = initReducedForm D ∧
      1 < |quadVal D ((initFormRep D).rhoIter L).u ((initFormRep D).rhoIter L).v| := by
  set B := reducedFormBox D
  set N := 8 * D.toNat
  have hcard : B.card ≤ N := card_reducedFormBox_le hD
  have hmaps : ∀ k ∈ Finset.range (N + 1), (rhoStep D)^[k] (initReducedForm D) ∈ B := fun k _ => by
    change (rhoStep D)^[k] (initFormRep D).f ∈ B
    rw [← (initFormRep D).rhoIter_f_eq k]
    exact mem_reducedFormBox hD ((initFormRep D).rhoIter_isReduced hD hns (initReducedForm_isReduced hD) k)
  have hnotinj : ¬ Set.InjOn (fun k => (rhoStep D)^[k] (initReducedForm D)) (Finset.range (N + 1) : Set ℕ) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun k => (rhoStep D)^[k] (initReducedForm D))
      (fun k hk => hmaps k hk) hinj
    rw [Finset.card_range] at hle
    omega
  unfold Set.InjOn at hnotinj
  push_neg at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  -- WLOG `i < j`, cancel `i` applications of `rhoStep` via `rhoInv`.
  have hcancel : ∀ a b : ℕ, a < b →
      (rhoStep D)^[a] (initReducedForm D) = (rhoStep D)^[b] (initReducedForm D) →
      (rhoStep D)^[b - a] (initReducedForm D) = initReducedForm D := by
    intro a b hab heq_ab
    induction a generalizing b with
    | zero => simpa using heq_ab.symm
    | succ a' ih =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hr1 : IsReduced D ((rhoStep D)^[a'] (initReducedForm D)) := by
        change IsReduced D ((rhoStep D)^[a'] (initFormRep D).f)
        rw [← (initFormRep D).rhoIter_f_eq a']
        exact (initFormRep D).rhoIter_isReduced hD hns (initReducedForm_isReduced hD) a'
      have hr2 : IsReduced D ((rhoStep D)^[b'] (initReducedForm D)) := by
        change IsReduced D ((rhoStep D)^[b'] (initFormRep D).f)
        rw [← (initFormRep D).rhoIter_f_eq b']
        exact (initFormRep D).rhoIter_isReduced hD hns (initReducedForm_isReduced hD) b'
      have hstep : rhoStep D ((rhoStep D)^[a'] (initReducedForm D)) =
          rhoStep D ((rhoStep D)^[b'] (initReducedForm D)) := by
        simpa only [Function.iterate_succ_apply'] using heq_ab
      have hprev := congrArg (rhoInv D) hstep
      rw [rhoInv_rhoStep hD hns hr1, rhoInv_rhoStep hD hns hr2] at hprev
      simpa only [Nat.succ_sub_succ_eq_sub] using ih b' (by omega) hprev
  obtain ⟨L, hL1, hLN, hLf⟩ : ∃ L, 1 ≤ L ∧ L ≤ N ∧
      (rhoStep D)^[L] (initReducedForm D) = initReducedForm D := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨j - i, by omega, by omega, hcancel i j hij heq⟩
    · exact ⟨i - j, by omega, by omega, hcancel j i hji heq.symm⟩
  refine ⟨L, hL1, hLN, by rw [(initFormRep D).rhoIter_f_eq L]; exact hLf, ?_⟩
  -- Strictly increasing `|quadVal|` from `|quadVal D 1 0| = 1`
  have hstrict : ∀ m : ℕ, 1 ≤ m →
      1 < |quadVal D ((initFormRep D).rhoIter m).u ((initFormRep D).rhoIter m).v| := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      have hrk := (initFormRep D).rhoIter_isReduced hD hns (initReducedForm_isReduced hD) k
      have hstep := ((initFormRep D).rhoIter k).rho_abs_quadVal_ratio hD hns hrk
      have hfac := (rho_factor_bounds hD hns hrk).1
      rw [FormRep.rhoIter, hstep]
      cases k with
      | zero =>
        have h0 : |quadVal D (initFormRep D).u (initFormRep D).v| = 1 := by
          simp [initFormRep, quadVal]
        rw [FormRep.rhoIter, h0, mul_one]; exact hfac
      | succ k' =>
        have hgt1 := ih (by omega)
        nlinarith
  exact hstrict L hL1

/-! ### 6. Coprime Twist: `T ∈ SL₂(ℤ)` with entries `≤ M` making `gcd(a', M) = 1` -/

/-- Prime-factor product coprime twist: given `R : FormRep D` and `M > 0`, produces
`t11, t12, t21, t22` with `t11 * t22 - t12 * t21 = 1`, all entries `|t_ij| ≤ M`,
and `Int.gcd (R.act t11 t12 t21 t22 _).f.a M = 1`. -/
theorem exists_coprime_twist {D M : ℤ} (hM : 0 < M) (R : FormRep D) :
    ∃ t11 t12 t21 t22 : ℤ,
      t11 * t22 - t12 * t21 = 1 ∧
      |t11| ≤ M ∧ |t12| ≤ M ∧ |t21| ≤ M ∧ |t22| ≤ M ∧
      Int.gcd (actForm t11 t12 t21 t22 R.f).a M = 1 := by
  let P : Finset ℕ := M.natAbs.primeFactors
  let S1 : Finset ℕ := P.filter (fun p => ¬ ((p : ℤ) ∣ R.f.a))
  let S2 : Finset ℕ := P.filter (fun p => ((p : ℤ) ∣ R.f.a) ∧ ¬ ((p : ℤ) ∣ R.f.c))
  set p0Nat : ℕ := ∏ p ∈ S2, p
  set r0Nat : ℕ := ∏ p ∈ S1, p
  have hprime_dvd_prod : ∀ {q : ℕ} {S : Finset ℕ}, Nat.Prime q → q ∣ ∏ p ∈ S, p → ∃ p ∈ S, q ∣ p := by
    intro q S hq hdvd
    induction S using Finset.induction_on with
    | empty => simp at hdvd; exact False.elim (hq.ne_one hdvd)
    | @insert a s has ih =>
      rw [Finset.prod_insert has] at hdvd
      rcases hq.dvd_mul.mp hdvd with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨p, hp, hqp⟩ := ih hs
        exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
  have hp0_dvd : p0Nat ∣ M.natAbs := by
    have hsub : S2 ⊆ P := Finset.filter_subset _ _
    have hsq : ∏ p ∈ P, p ∣ M.natAbs := Nat.prod_primeFactors_dvd M.natAbs
    exact (Finset.prod_dvd_prod_of_subset S2 P id hsub).trans hsq
  have hr0_dvd : r0Nat ∣ M.natAbs := by
    have hsub : S1 ⊆ P := Finset.filter_subset _ _
    have hsq : ∏ p ∈ P, p ∣ M.natAbs := Nat.prod_primeFactors_dvd M.natAbs
    exact (Finset.prod_dvd_prod_of_subset S1 P id hsub).trans hsq
  have hMnat_pos : 0 < M.natAbs := by omega
  have hp0_pos : 0 < p0Nat := Nat.pos_of_dvd_of_pos hp0_dvd hMnat_pos
  have hr0_pos : 0 < r0Nat := Nat.pos_of_dvd_of_pos hr0_dvd hMnat_pos
  have hp0_le : p0Nat ≤ M.natAbs := Nat.le_of_dvd hMnat_pos hp0_dvd
  have hr0_le : r0Nat ≤ M.natAbs := Nat.le_of_dvd hMnat_pos hr0_dvd
  -- `Nat.Coprime p0Nat r0Nat` since `S1` and `S2` are disjoint sets of primes
  have hcop : Nat.Coprime p0Nat r0Nat := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ p0Nat := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ r0Nat := hq_dvd.trans (Nat.gcd_dvd_right _ _)
    have hqS2 : q ∈ S2 := by
      obtain ⟨p, hpS2, hqp⟩ := hprime_dvd_prod hq_prime hq1
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS2).1
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
      rwa [this]
    have hqS1 : q ∈ S1 := by
      obtain ⟨p, hpS1, hqp⟩ := hprime_dvd_prod hq_prime hq2
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS1).1
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
      rwa [this]
    exact (Finset.mem_filter.mp hqS1).2 (Finset.mem_filter.mp hqS2).2.1
  -- Find `t12, t22` with `p0 * t22 - t12 * r0 = 1` and `|t12|, |t22| ≤ M`
  set t11 : ℤ := (p0Nat : ℤ)
  set t21 : ℤ := (r0Nat : ℤ)
  have hgcd_z : Int.gcd t11 t21 = 1 := by
    simpa [t11, t21] using hcop
  -- Use Bezout `t11 * s0 + t21 * q0 = 1`, then reduce `q0` modulo `t11` so `|t12| ≤ t11 ≤ M`
  have hbez := Int.gcd_eq_gcd_ab t11 t21
  rw [hgcd_z] at hbez
  set qRaw : ℤ := -Int.gcdB t11 t21
  set sRaw : ℤ := Int.gcdA t11 t21
  have hdetRaw : t11 * sRaw - qRaw * t21 = 1 := by
    dsimp only [qRaw, sRaw]; push_cast at hbez; linarith
  -- Shift `(qRaw, sRaw) ↦ (qRaw - k * t11, sRaw - k * t21)` with `k = qRaw / t11` so `0 ≤ t12 < t11`
  set k : ℤ := qRaw / t11
  set t12 : ℤ := qRaw - k * t11
  set t22 : ℤ := sRaw - k * t21
  have hdet : t11 * t22 - t12 * t21 = 1 := by dsimp only [t12, t22]; linarith
  have ht11_pos : 0 < t11 := Nat.cast_pos.mpr hp0_pos
  have ht21_pos : 0 < t21 := Nat.cast_pos.mpr hr0_pos
  have ht11_le : |t11| ≤ M := by
    rw [abs_of_pos ht11_pos]; omega
  have ht21_le : |t21| ≤ M := by
    rw [abs_of_pos ht21_pos]; omega
  have ht12_nonneg : 0 ≤ t12 := by
    have hmod := Int.emod_nonneg qRaw (ne_of_gt ht11_pos)
    have hdiv := Int.mul_ediv_add_emod qRaw t11
    dsimp only [t12, k]; linarith
  have ht12_lt : t12 < t11 := by
    have hmod := Int.emod_lt_of_pos qRaw ht11_pos
    have hdiv := Int.mul_ediv_add_emod qRaw t11
    dsimp only [t12, k]; linarith
  have ht12_le : |t12| ≤ M := by rw [abs_of_nonneg ht12_nonneg]; omega
  have ht22_le : |t22| ≤ M := by
    -- `t11 * t22 = 1 + t12 * t21`, with `0 ≤ t12 ≤ t11 - 1`, so `1 ≤ t11 * t22 ≤ t11 * t21`
    have hlo : 1 ≤ t11 * t22 := by nlinarith
    have hhi : t11 * t22 ≤ t11 * t21 := by nlinarith
    have ht22_pos : 0 < t22 := by nlinarith
    have ht22_le_t21 : t22 ≤ t21 := by nlinarith
    rw [abs_of_pos ht22_pos]; omega
  -- Prove `Int.gcd (actForm t11 t12 t21 t22 R.f).a M = 1`
  have hgcd_aM : Int.gcd (actForm t11 t12 t21 t22 R.f).a M = 1 := by
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_dvd_a' : (q : ℤ) ∣ (actForm t11 t12 t21 t22 R.f).a := by
      have := hq_dvd.trans (Nat.gcd_dvd_left _ _)
      exact Int.natCast_dvd.mpr this
    have hq_dvd_M : q ∣ M.natAbs := hq_dvd.trans (Nat.gcd_dvd_right _ _)
    have hqP : q ∈ P := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_M, ne_of_gt hMnat_pos⟩
    -- Key fact: `R.f` represents `1` (`R.f.a * R.s^2 - 2*R.f.beta*R.v*R.s + R.f.c*R.v^2 = 1`)
    have hrep1 : R.f.a * R.s ^ 2 - 2 * R.f.beta * R.v * R.s + R.f.c * R.v ^ 2 = 1 := by
      rw [← R.ha, ← R.hb, ← R.hc]
      have h1 := R.hdet
      nlinarith [show (R.u ^ 2 - D * R.v ^ 2) * R.s ^ 2 -
        2 * (R.u * R.r - D * R.v * R.s) * R.v * R.s +
        (R.r ^ 2 - D * R.s ^ 2) * R.v ^ 2 = (R.u * R.s - R.v * R.r) ^ 2 by ring]
    have hq_primeZ : Prime (q : ℤ) := by
      refine ⟨by exact_mod_cast hq_prime.ne_zero, ?_, ?_⟩
      · intro hu
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> exact hq_prime.ne_one (by omega)
      · intro a b hab
        have hnat : q ∣ (a * b).natAbs := Int.natCast_dvd.mp hab
        rw [Int.natAbs_mul] at hnat
        rcases hq_prime.dvd_mul.mp hnat with ha | hb
        · left; exact Int.natCast_dvd.mpr ha
        · right; exact Int.natCast_dvd.mpr hb
    have hq_not_dvd_prod : ∀ S : Finset ℕ, S ⊆ P → q ∉ S → ¬ ((q : ℤ) ∣ ((∏ p ∈ S, p : ℕ) : ℤ)) := by
      intro S hS hqS hdvd
      have hdvdN : q ∣ ∏ p ∈ S, p := Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨p, hpS, hqp⟩ := hprime_dvd_prod hq_prime hdvdN
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hS hpS)
      have : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
      exact hqS (this ▸ hpS)
    by_cases hqa : (q : ℤ) ∣ R.f.a
    · by_cases hqc : (q : ℤ) ∣ R.f.c
      · -- Case `q ∈ S3`: `q ∣ a` and `q ∣ c`, so `q ∤ p0`, `q ∤ r0`
        have hq_not_S1 : q ∉ S1 := by simp [S1, hqa]
        have hq_not_S2 : q ∉ S2 := by simp [S2, hqc]
        have hqp0 : ¬ ((q : ℤ) ∣ t11) := hq_not_dvd_prod S2 (Finset.filter_subset _ _) hq_not_S2
        have hqr0 : ¬ ((q : ℤ) ∣ t21) := hq_not_dvd_prod S1 (Finset.filter_subset _ _) hq_not_S1
        -- From `hrep1`, `q ∤ 2 * R.f.beta`.
        have hq_not_2b : ¬ ((q : ℤ) ∣ 2 * R.f.beta) := by
          intro h2b
          have h1 : (q : ℤ) ∣ R.f.a * R.s ^ 2 - 2 * R.f.beta * R.v * R.s + R.f.c * R.v ^ 2 :=
            dvd_add (dvd_sub (dvd_mul_of_dvd_left hqa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2b _) _))
              (dvd_mul_of_dvd_left hqc _)
          rw [hrep1] at h1
          exact hq_primeZ.not_unit (isUnit_of_dvd_one h1)
        -- Meanwhile `q ∣ a * t11^2 + 2 * β * t11 * t21 + c * t21^2` implies `q ∣ 2 * β * t11 * t21`
        have hq_mid : (q : ℤ) ∣ 2 * R.f.beta * t11 * t21 := by
          unfold actForm at hq_dvd_a'; dsimp only at hq_dvd_a'
          have hsub := dvd_sub (dvd_sub hq_dvd_a' (dvd_mul_of_dvd_left hqc (t21 ^ 2)))
            (dvd_mul_of_dvd_left hqa (t11 ^ 2))
          simpa only [show R.f.a * t11 ^ 2 + 2 * R.f.beta * t11 * t21 + R.f.c * t21 ^ 2 -
            R.f.c * t21 ^ 2 - R.f.a * t11 ^ 2 = 2 * R.f.beta * t11 * t21 by ring] using hsub
        rcases hq_primeZ.dvd_or_dvd hq_mid with h12 | h3
        · rcases hq_primeZ.dvd_or_dvd h12 with h1 | h2
          · exact hq_not_2b h1
          · exact hqp0 h2
        · exact hqr0 h3
      · -- Case `q ∈ S2`: `q ∣ a`, `q ∤ c`, so `q ∣ t11` and `q ∤ t21`
        have hqS2 : q ∈ S2 := Finset.mem_filter.mpr ⟨hqP, hqa, hqc⟩
        have hq_not_S1 : q ∉ S1 := by simp [S1, hqa]
        have hqp0 : (q : ℤ) ∣ t11 := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hqS2)
        have hqr0 : ¬ ((q : ℤ) ∣ t21) := hq_not_dvd_prod S1 (Finset.filter_subset _ _) hq_not_S1
        have hq_c : (q : ℤ) ∣ R.f.c * t21 ^ 2 := by
          unfold actForm at hq_dvd_a'; dsimp only at hq_dvd_a'
          have h1 : (q : ℤ) ∣ R.f.a * t11 ^ 2 + 2 * R.f.beta * t11 * t21 :=
            dvd_add (dvd_mul_of_dvd_left hqa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqp0 _) _)
          have hsub := dvd_sub hq_dvd_a' h1
          simpa only [show R.f.a * t11 ^ 2 + 2 * R.f.beta * t11 * t21 + R.f.c * t21 ^ 2 -
            (R.f.a * t11 ^ 2 + 2 * R.f.beta * t11 * t21) = R.f.c * t21 ^ 2 by ring] using hsub
        rcases hq_primeZ.dvd_or_dvd hq_c with h1 | h2
        · exact hqc h1
        · exact hqr0 (hq_primeZ.dvd_of_dvd_pow h2)
    · -- Case `q ∈ S1`: `q ∤ a`, so `q ∣ t21` and `q ∤ t11`
      have hqS1 : q ∈ S1 := Finset.mem_filter.mpr ⟨hqP, hqa⟩
      have hq_not_S2 : q ∉ S2 := by simp [S2, hqa]
      have hqr0 : (q : ℤ) ∣ t21 := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem id hqS1)
      have hqp0 : ¬ ((q : ℤ) ∣ t11) := hq_not_dvd_prod S2 (Finset.filter_subset _ _) hq_not_S2
      have hq_a : (q : ℤ) ∣ R.f.a * t11 ^ 2 := by
        unfold actForm at hq_dvd_a'; dsimp only at hq_dvd_a'
        have h1 : (q : ℤ) ∣ 2 * R.f.beta * t11 * t21 + R.f.c * t21 ^ 2 :=
          dvd_add (dvd_mul_of_dvd_right hqr0 _) (dvd_mul_of_dvd_right (dvd_pow hqr0 (by norm_num)) _)
        have hsub := dvd_sub hq_dvd_a' h1
        simpa only [show R.f.a * t11 ^ 2 + 2 * R.f.beta * t11 * t21 + R.f.c * t21 ^ 2 -
          (2 * R.f.beta * t11 * t21 + R.f.c * t21 ^ 2) = R.f.a * t11 ^ 2 by ring] using hsub
      rcases hq_primeZ.dvd_or_dvd hq_a with h1 | h2
      · exact hqa h1
      · exact hqp0 (hq_primeZ.dvd_of_dvd_pow h2)
  exact ⟨t11, t12, t21, t22, hdet, ht11_le, ht12_le, ht21_le, ht22_le, hgcd_aM⟩

end Smale5
