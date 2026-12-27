/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.LagariasForms
import Mathlib.Data.Nat.Log

/-! # Reduction and equivalence of indefinite forms

Euclidean reduction transports a form and its representation to the reduced range. The
orbit estimates bound the reduction steps needed in a Lagarias certificate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### 1. Unimodular step lists, inversion, and negation -/

/-- A single `SL₂(ℤ)` transformation matrix `[[t11, t12], [t21, t22]]`. -/
structure SL2Step where
  t11 : ℤ
  t12 : ℤ
  t21 : ℤ
  t22 : ℤ
  hdet : t11 * t22 - t12 * t21 = 1

/-- Inverse of an `SL₂(ℤ)` matrix: `[[t22, -t12], [-t21, t11]]`. -/
def SL2Step.inv (T : SL2Step) : SL2Step where
  t11 := T.t22
  t12 := -T.t12
  t21 := -T.t21
  t22 := T.t11
  hdet := by linarith [T.hdet]

/-- Maximum absolute value of entries in an `SL2Step`. -/
def SL2Step.maxAbs (T : SL2Step) : ℤ :=
  max |T.t11| (max |T.t12| (max |T.t21| |T.t22|))

theorem SL2Step.inv_maxAbs (T : SL2Step) : T.inv.maxAbs = T.maxAbs := by
  unfold SL2Step.maxAbs SL2Step.inv; dsimp only
  simp only [abs_neg]
  omega

/-- Apply a single `SL2Step` to a `FormRep`. -/
def FormRep.applyStep {D : ℤ} (R : FormRep D) (T : SL2Step) : FormRep D :=
  R.act T.t11 T.t12 T.t21 T.t22 T.hdet

/-- Apply a list of `SL2Step`s in order (left to right). -/
def FormRep.applySteps {D : ℤ} (R : FormRep D) : List SL2Step → FormRep D
  | [] => R
  | T :: ts => (R.applyStep T).applySteps ts

theorem FormRep.applySteps_append {D : ℤ} (R : FormRep D) (ts₁ ts₂ : List SL2Step) :
    R.applySteps (ts₁ ++ ts₂) = (R.applySteps ts₁).applySteps ts₂ := by
  induction ts₁ generalizing R with
  | nil => rfl
  | cons T ts ih => simp only [List.cons_append, FormRep.applySteps, ih]

theorem FormRep.applyStep_inv {D : ℤ} (R : FormRep D) (T : SL2Step) :
    (R.applyStep T).applyStep T.inv = R := by
  have hd := T.hdet
  cases R with
  | mk f u v r s hdet ha hb hc =>
    unfold FormRep.applyStep FormRep.act SL2Step.inv
    simp only [FormRep.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext <;> unfold actForm <;> dsimp only
      · calc (f.a * T.t11 ^ 2 + 2 * f.beta * T.t11 * T.t21 + f.c * T.t21 ^ 2) * T.t22 ^ 2 +
            2 * (f.a * T.t11 * T.t12 + f.beta * (T.t11 * T.t22 + T.t12 * T.t21) + f.c * T.t21 * T.t22) * T.t22 * -T.t21 +
            (f.a * T.t12 ^ 2 + 2 * f.beta * T.t12 * T.t22 + f.c * T.t22 ^ 2) * (-T.t21) ^ 2
            = f.a * (T.t11 * T.t22 - T.t12 * T.t21) ^ 2 := by ring
          _ = f.a := by rw [hd]; ring
      · calc (f.a * T.t11 ^ 2 + 2 * f.beta * T.t11 * T.t21 + f.c * T.t21 ^ 2) * T.t22 * -T.t12 +
            (f.a * T.t11 * T.t12 + f.beta * (T.t11 * T.t22 + T.t12 * T.t21) + f.c * T.t21 * T.t22) * (T.t22 * T.t11 + -T.t12 * -T.t21) +
            (f.a * T.t12 ^ 2 + 2 * f.beta * T.t12 * T.t22 + f.c * T.t22 ^ 2) * -T.t21 * T.t11
            = f.beta * (T.t11 * T.t22 - T.t12 * T.t21) ^ 2 := by ring
          _ = f.beta := by rw [hd]; ring
      · calc (f.a * T.t11 ^ 2 + 2 * f.beta * T.t11 * T.t21 + f.c * T.t21 ^ 2) * (-T.t12) ^ 2 +
            2 * (f.a * T.t11 * T.t12 + f.beta * (T.t11 * T.t22 + T.t12 * T.t21) + f.c * T.t21 * T.t22) * -T.t12 * T.t11 +
            (f.a * T.t12 ^ 2 + 2 * f.beta * T.t12 * T.t22 + f.c * T.t22 ^ 2) * T.t11 ^ 2
            = f.c * (T.t11 * T.t22 - T.t12 * T.t21) ^ 2 := by ring
          _ = f.c := by rw [hd]; ring
    · calc (u * T.t11 + r * T.t21) * T.t22 + (u * T.t12 + r * T.t22) * -T.t21
          = u * (T.t11 * T.t22 - T.t12 * T.t21) := by ring
        _ = u := by rw [hd, mul_one]
    · calc (v * T.t11 + s * T.t21) * T.t22 + (v * T.t12 + s * T.t22) * -T.t21
          = v * (T.t11 * T.t22 - T.t12 * T.t21) := by ring
        _ = v := by rw [hd, mul_one]
    · calc (u * T.t11 + r * T.t21) * -T.t12 + (u * T.t12 + r * T.t22) * T.t11
          = r * (T.t11 * T.t22 - T.t12 * T.t21) := by ring
        _ = r := by rw [hd, mul_one]
    · calc (v * T.t11 + s * T.t21) * -T.t12 + (v * T.t12 + s * T.t22) * T.t11
          = s * (T.t11 * T.t22 - T.t12 * T.t21) := by ring
        _ = s := by rw [hd, mul_one]

/-- Reverse a list of `SL2Step`s to invert `applySteps`. -/
def SL2Step.invList (ts : List SL2Step) : List SL2Step :=
  (ts.map SL2Step.inv).reverse

theorem FormRep.applySteps_invList {D : ℤ} (R : FormRep D) (ts : List SL2Step) :
    (R.applySteps ts).applySteps (SL2Step.invList ts) = R := by
  induction ts generalizing R with
  | nil => rfl
  | cons T ts ih =>
    simp only [FormRep.applySteps]
    rw [SL2Step.invList, List.map_cons, List.reverse_cons, FormRep.applySteps_append]
    change (((R.applyStep T).applySteps ts).applySteps (SL2Step.invList ts)).applySteps [T.inv] = R
    rw [ih (R.applyStep T)]
    simp only [FormRep.applySteps, FormRep.applyStep_inv]

/-- Negation step `-I = [[-1, 0], [0, -1]] ∈ SL₂(ℤ)`. -/
def SL2Step.negStep : SL2Step := ⟨-1, 0, 0, -1, by ring⟩

/-- Negate a `FormRep` (`(u, v, r, s) ↦ (-u, -v, -r, -s)`, preserving `f`). -/
def FormRep.neg {D : ℤ} (R : FormRep D) : FormRep D :=
  R.applyStep SL2Step.negStep

theorem FormRep.neg_f {D : ℤ} (R : FormRep D) : R.neg.f = R.f := by
  unfold FormRep.neg FormRep.applyStep FormRep.act SL2Step.negStep actForm
  ext <;> dsimp only <;> ring

theorem FormRep.neg_rho {D : ℤ} (R : FormRep D) : R.neg.rho = R.rho.neg := by
  unfold FormRep.neg FormRep.rho FormRep.applyStep FormRep.act SL2Step.negStep
  have hf : R.neg.f = R.f := R.neg_f
  simp only [FormRep.mk.injEq]
  refine ⟨?_, by ring, by ring, ?_, ?_⟩
  · have hq : rhoQ D (actForm (-1) 0 0 (-1) R.f) = rhoQ D R.f := congrArg (rhoQ D) hf
    rw [hq]; unfold actForm; ext <;> dsimp only <;> ring
  · have hq : rhoQ D (actForm (-1) 0 0 (-1) R.f) = rhoQ D R.f := congrArg (rhoQ D) hf
    rw [hq]; ring
  · have hq : rhoQ D (actForm (-1) 0 0 (-1) R.f) = rhoQ D R.f := congrArg (rhoQ D) hf
    rw [hq]; ring

theorem FormRep.neg_rhoIter {D : ℤ} (R : FormRep D) :
    ∀ n : ℕ, R.neg.rhoIter n = (R.rhoIter n).neg
  | 0 => rfl
  | n + 1 => by
    simp only [FormRep.rhoIter, R.neg_rhoIter n, FormRep.neg_rho]

/-- Translation step `[[1, k], [0, 1]] ∈ SL₂(ℤ)`. -/
def SL2Step.shift (k : ℤ) : SL2Step := ⟨1, k, 0, 1, by ring⟩

/-- Swap step `[[0, -1], [1, 0]] ∈ SL₂(ℤ)`. -/
def SL2Step.swap : SL2Step := ⟨0, -1, 1, 0, by ring⟩

/-- `rhoStep` as an `SL2Step`. -/
def SL2Step.rhoOf (D : ℤ) (f : BinForm) : SL2Step := ⟨0, -1, 1, rhoQ D f, by ring⟩

/-- `rhoInv` as an `SL2Step`. -/
def SL2Step.rhoInvOf (D : ℤ) (f : BinForm) : SL2Step := ⟨rhoInvQ D f, 1, -1, 0, by ring⟩

theorem FormRep.rhoInv_rho {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) : R.rho.rhoInv = R := by
  have hq : rhoInvQ D R.rho.f = rhoQ D R.f := by
    have h1 := rhoInv_rhoStep hD hns hr
    -- Direct proof from `rhoInv_rhoStep` using `R.rho.f = rhoStep D R.f`
    have hc_ne : R.f.c ≠ 0 := isReduced_c_ne_zero hD hns hr
    have hc_pos : 0 < |R.f.c| := abs_pos.mpr hc_ne
    set k : ℤ := (isqrtZ D + R.f.beta) / |R.f.c|
    have hcq : R.f.c * rhoQ D R.f = |R.f.c| * k := by
      unfold rhoQ
      by_cases hcp : 0 < R.f.c
      · dsimp only [k]; rw [if_pos hcp, abs_of_pos hcp]
      · dsimp only [k]; rw [if_neg hcp, abs_of_neg (by omega)]; ring
    have hbeta' : (rhoStep D R.f).beta = |R.f.c| * k - R.f.beta := by
      rw [rhoStep_beta, hcq]
    have hdiv_eq : (isqrtZ D + (rhoStep D R.f).beta) / |R.f.c| = k := by
      have hlo : |R.f.c| * k ≤ isqrtZ D + (rhoStep D R.f).beta := by
        rw [hbeta']; linarith [hr.2.2.1]
      have hhi : isqrtZ D + (rhoStep D R.f).beta < |R.f.c| * (k + 1) := by
        have hc_bds := isReduced_abs_c_bounds hD hns hr
        rw [hbeta']; linarith [hc_bds.1]
      have h1' : k ≤ (isqrtZ D + (rhoStep D R.f).beta) / |R.f.c| :=
        Int.le_ediv_of_mul_le hc_pos (by rw [mul_comm]; exact hlo)
      have h2' : (isqrtZ D + (rhoStep D R.f).beta) / |R.f.c| < k + 1 := by
        by_contra hge
        have hge' : k + 1 ≤ (isqrtZ D + (rhoStep D R.f).beta) / |R.f.c| := by omega
        have := Int.mul_le_of_le_ediv hc_pos hge'
        linarith
      omega
    change rhoInvQ D (rhoStep D R.f) = rhoQ D R.f
    unfold rhoInvQ rhoQ
    rw [rhoStep_a, hdiv_eq]
  change (R.applyStep (SL2Step.rhoOf D R.f)).applyStep (SL2Step.rhoInvOf D R.rho.f) = R
  have hinv : SL2Step.rhoInvOf D R.rho.f = (SL2Step.rhoOf D R.f).inv := by
    unfold SL2Step.rhoInvOf SL2Step.rhoOf SL2Step.inv
    simp only [hq, neg_neg]
  rw [hinv]
  exact R.applyStep_inv _

theorem FormRep.rho_rhoInv {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) : R.rhoInv.rho = R := by
  have hr' : IsReduced D R.rhoInv.f := rhoInv_isReduced hD hns hr
  have hq : rhoQ D R.rhoInv.f = rhoInvQ D R.f := by
    have ha_ne : R.f.a ≠ 0 := isReduced_a_ne_zero hD hr
    have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
    set k : ℤ := (isqrtZ D + R.f.beta) / |R.f.a|
    have haq : R.f.a * rhoInvQ D R.f = |R.f.a| * k := by
      unfold rhoInvQ
      by_cases hap : 0 < R.f.a
      · dsimp only [k]; rw [if_pos hap, abs_of_pos hap]
      · dsimp only [k]; rw [if_neg hap, abs_of_neg (by omega)]; ring
    have hbeta' : (Smale5.rhoInv D R.f).beta = |R.f.a| * k - R.f.beta := by
      unfold Smale5.rhoInv actForm; dsimp only; linarith
    have hc' : (Smale5.rhoInv D R.f).c = R.f.a := by unfold Smale5.rhoInv actForm; dsimp only; ring
    have hdiv_eq : (isqrtZ D + (Smale5.rhoInv D R.f).beta) / |R.f.a| = k := by
      have hlo : |R.f.a| * k ≤ isqrtZ D + (Smale5.rhoInv D R.f).beta := by
        rw [hbeta']; linarith [hr.2.2.1]
      have hhi : isqrtZ D + (Smale5.rhoInv D R.f).beta < |R.f.a| * (k + 1) := by
        rw [hbeta']; linarith [hr.2.2.2.1]
      have h1' : k ≤ (isqrtZ D + (Smale5.rhoInv D R.f).beta) / |R.f.a| :=
        Int.le_ediv_of_mul_le ha_pos (by rw [mul_comm]; exact hlo)
      have h2' : (isqrtZ D + (Smale5.rhoInv D R.f).beta) / |R.f.a| < k + 1 := by
        by_contra hge
        have hge' : k + 1 ≤ (isqrtZ D + (Smale5.rhoInv D R.f).beta) / |R.f.a| := by omega
        have := Int.mul_le_of_le_ediv ha_pos hge'
        linarith
      omega
    change rhoQ D (Smale5.rhoInv D R.f) = rhoInvQ D R.f
    unfold rhoQ rhoInvQ
    rw [hc', hdiv_eq]
  change (R.applyStep (SL2Step.rhoInvOf D R.f)).applyStep (SL2Step.rhoOf D R.rhoInv.f) = R
  have hinv : SL2Step.rhoOf D R.rhoInv.f = (SL2Step.rhoInvOf D R.f).inv := by
    unfold SL2Step.rhoOf SL2Step.rhoInvOf SL2Step.inv
    simp only [hq, neg_neg]
  rw [hinv]
  exact R.applyStep_inv _

/-! ### 2. Orbit membership for every reduced `FormRep` with `|u + v√D| ≥ 1` -/

/-- Two steps of `rho` multiply `|quadVal|` by strictly more than `4/3`. -/
theorem FormRep.rho_two_abs_quadVal {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) :
    (4 : ℝ) / 3 * |quadVal D R.u R.v| ≤ |quadVal D R.rho.rho.u R.rho.rho.v| := by
  have hr1 : IsReduced D R.rho.f := rhoStep_isReduced hD hns hr
  rw [R.rho.rho_abs_quadVal_ratio hD hns hr1, R.rho_abs_quadVal_ratio hD hns hr, ← mul_assoc]
  have hgrow := rho_two_step_growth hD hns hr
  have hcomm :
      (((R.rho.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R.rho.f.a : ℝ)|) *
        (((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R.f.a : ℝ)|) =
      (((R.f.beta : ℝ) + Real.sqrt (D : ℝ)) / |(R.f.a : ℝ)|) *
        ((((rhoStep D R.f).beta : ℝ) + Real.sqrt (D : ℝ)) / |((rhoStep D R.f).a : ℝ)|) := by
    rw [mul_comm]; rfl
  rw [hcomm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hgrow) (abs_nonneg _)

/-- Every reduced `R : FormRep D` with `1 ≤ |u + v√D|` lies on the forward `rhoIter` orbit
of `initFormRep D` or `(initFormRep D).neg`. -/
theorem exists_rhoIter_of_isReduced {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hr : IsReduced D R.f) (hge : 1 ≤ |quadVal D R.u R.v|) :
    ∃ n : ℕ, R = (initFormRep D).rhoIter n ∨ R = (initFormRep D).neg.rhoIter n := by
  -- Strong induction on `K : ℕ` such that `|quadVal D R.u R.v| < (4/3)^K`
  have haux : ∀ K : ℕ, ∀ R : FormRep D, IsReduced D R.f → 1 ≤ |quadVal D R.u R.v| →
      |quadVal D R.u R.v| < ((4 : ℝ) / 3) ^ K →
      ∃ n : ℕ, R = (initFormRep D).rhoIter n ∨ R = (initFormRep D).neg.rhoIter n := by
    intro K
    induction K with
    | zero =>
      intro R _ hge1 hlt1
      simp only [pow_zero] at hlt1
      linarith
    | succ K ih =>
      intro R hr hge1 hltK
      have hbase : ∀ R0 : FormRep D, IsReduced D R0.f → |quadVal D R0.u R0.v| = 1 →
          R0 = initFormRep D ∨ R0 = (initFormRep D).neg := by
        intro R0 hr0 h0
        obtain ⟨hf_eq, hv0, hu_eq⟩ := isReduced_of_abs_quadVal_eq_one hD hns hr0 h0
        have hs_eq : R0.u * R0.s = 1 := by have := R0.hdet; rw [hv0] at this; linarith
        have hr_eq : R0.u * R0.r = isqrtZ D := by
          have := R0.hb; rw [hv0, hf_eq] at this; simp only [initReducedForm] at this; linarith
        rcases hu_eq with hu1 | hu1
        · left
          cases R0 with
          | mk f u v r s hdet ha hb hc =>
            simp only at hf_eq hv0 hu1 hs_eq hr_eq
            subst hf_eq; subst hv0; subst hu1
            have hs1 : s = 1 := by linarith
            have hr1 : r = isqrtZ D := by linarith
            subst hs1; subst hr1; rfl
        · right
          cases R0 with
          | mk f u v r s hdet ha hb hc =>
            simp only at hf_eq hv0 hu1 hs_eq hr_eq
            subst hf_eq; subst hv0; subst hu1
            have hs1 : s = -1 := by linarith
            have hr1 : r = -isqrtZ D := by linarith
            subst hs1; subst hr1
            unfold FormRep.neg initFormRep FormRep.applyStep FormRep.act SL2Step.negStep actForm
            refine (FormRep.mk.injEq ..).mpr ⟨?_, by ring, by ring, by ring, by ring⟩
            ext <;> dsimp only <;> ring
      rcases eq_or_lt_of_le hge1 with h1 | hgt1
      · exact ⟨0, hbase R hr h1.symm⟩
      · -- Inductive step: `1 < |u + v√D|`, step back via `R.rhoInv` (and `R.rhoInv.rhoInv`)
        have hr1 : IsReduced D R.rhoInv.f := rhoInv_isReduced hD hns hr
        have hge1' : 1 ≤ |quadVal D R.rhoInv.u R.rhoInv.v| := rhoInv_abs_quadVal_ge_one hD hns hr hgt1
        rcases eq_or_lt_of_le hge1' with h1' | hgt1'
        · refine ⟨1, ?_⟩
          rw [← R.rho_rhoInv hD hns hr]
          rcases hbase R.rhoInv hr1 h1'.symm with h | h
          · left; rw [FormRep.rhoIter, FormRep.rhoIter, ← h]
          · right; rw [FormRep.rhoIter, FormRep.rhoIter, ← h]
        · -- Both `R` and `R.rhoInv` have `|quadVal| > 1`, so `R.rhoInv.rhoInv` has `|quadVal| ≥ 1` AND `< (4/3)^K`.
          have hr2 : IsReduced D R.rhoInv.rhoInv.f := rhoInv_isReduced hD hns hr1
          have hge2 : 1 ≤ |quadVal D R.rhoInv.rhoInv.u R.rhoInv.rhoInv.v| :=
            rhoInv_abs_quadVal_ge_one hD hns hr1 hgt1'
          have htwo := R.rhoInv.rhoInv.rho_two_abs_quadVal hD hns hr2
          rw [R.rhoInv.rho_rhoInv hD hns hr1, R.rho_rhoInv hD hns hr] at htwo
          have hlt2 : |quadVal D R.rhoInv.rhoInv.u R.rhoInv.rhoInv.v| < ((4 : ℝ) / 3) ^ K := by
            rw [pow_succ'] at hltK
            have h43 : (0 : ℝ) < 4 / 3 := by norm_num
            nlinarith
          obtain ⟨n, hn⟩ := ih R.rhoInv.rhoInv hr2 hge2 hlt2
          refine ⟨n + 2, ?_⟩
          have hback : R = R.rhoInv.rhoInv.rho.rho := by
            rw [R.rhoInv.rho_rhoInv hD hns hr1, R.rho_rhoInv hD hns hr]
          rw [hback]
          rcases hn with h | h
          · left; rw [FormRep.rhoIter, FormRep.rhoIter, ← h]
          · right; rw [FormRep.rhoIter, FormRep.rhoIter, ← h]
  -- Pick `K : ℕ` with `|quadVal D R.u R.v| < (4/3)^K`
  obtain ⟨K, hK⟩ := exists_nat_gt (3 * |quadVal D R.u R.v|)
  have hbern : 1 + (K : ℝ) * (1 / 3) ≤ (1 + (1 : ℝ) / 3) ^ K :=
    one_add_mul_le_pow (by norm_num) K
  have hltK : |quadVal D R.u R.v| < ((4 : ℝ) / 3) ^ K := by
    have h43 : (1 + (1 : ℝ) / 3) = 4 / 3 := by norm_num
    rw [h43] at hbern
    linarith
  exact haux K R hr hge hltK

/-! ### 3. Fast Euclidean Reduction (`reduceToReduced`) in `O(log |a|)` unimodular steps -/

/-- One Euclidean halving step when `2 * isqrtZ D < |R.f.a|`: shifts `β` into `[-|a|/2, |a|/2]`
and swaps `a` and `c`, strictly halving `|a|`. -/
def euclidHalfSteps (f : BinForm) : List SL2Step :=
  let aAbs := |f.a|
  -- Choose the shift by centered division so that the new middle coefficient has absolute
  -- value at most half the absolute leading coefficient.
  let m := (f.beta + aAbs / 2) / aAbs
  let k := if 0 < f.a then -m else m
  [SL2Step.shift k, SL2Step.swap]

theorem euclidHalfSteps_abs_a_lt {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (hbig : 2 * isqrtZ D + 1 < |R.f.a|) :
    |(R.applySteps (euclidHalfSteps R.f)).f.a| ≤ |R.f.a| / 2 ∧
    ∀ T ∈ euclidHalfSteps R.f, T.maxAbs ≤ (|R.f.beta| + |R.f.a|) / |R.f.a| + 2 := by
  have hsD_pos : 1 ≤ isqrtZ D := isqrtZ_pos hD
  have ha_pos : 0 < |R.f.a| := by omega
  have ha_ne : R.f.a ≠ 0 := abs_pos.mp ha_pos
  set aAbs := |R.f.a|
  set m := (R.f.beta + aAbs / 2) / aAbs
  set k := if 0 < R.f.a then -m else m
  have hshift_a : (R.applyStep (SL2Step.shift k)).f.a = R.f.a := by
    unfold FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
  have hshift_b : (R.applyStep (SL2Step.shift k)).f.beta = R.f.beta + R.f.a * k := by
    unfold FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
  have hak : R.f.a * k = -(aAbs * m) := by
    dsimp only [k, aAbs]
    by_cases hap : 0 < R.f.a
    · rw [if_pos hap, abs_of_pos hap]; ring
    · rw [if_neg hap, abs_of_neg (by omega)]; ring
  have hrem := Int.mul_ediv_add_emod (R.f.beta + aAbs / 2) aAbs
  have hmod_lo := Int.emod_nonneg (R.f.beta + aAbs / 2) (ne_of_gt ha_pos)
  have hmod_hi := Int.emod_lt_of_pos (R.f.beta + aAbs / 2) ha_pos
  have hb'_abs : 2 * |(R.applyStep (SL2Step.shift k)).f.beta| ≤ aAbs := by
    rw [hshift_b, hak]
    have hval : R.f.beta + -(aAbs * m) = (R.f.beta + aAbs / 2) % aAbs - aAbs / 2 := by
      dsimp only [m]; linarith
    rw [hval]
    have hlo : -(aAbs) ≤ 2 * ((R.f.beta + aAbs / 2) % aAbs - aAbs / 2) := by omega
    have hhi : 2 * ((R.f.beta + aAbs / 2) % aAbs - aAbs / 2) ≤ aAbs := by omega
    rw [show 2 * |(R.f.beta + aAbs / 2) % aAbs - aAbs / 2| =
      |2 * ((R.f.beta + aAbs / 2) % aAbs - aAbs / 2)| by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]]
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- After swap, new `a` is `c'` where `a * c' = β'^2 - D`, and `|a| ≥ 2*(sD + 1)` gives `4*D < a^2`.
  have hswap_a : (R.applySteps (euclidHalfSteps R.f)).f.a = (R.applyStep (SL2Step.shift k)).f.c := by
    simp only [euclidHalfSteps, FormRep.applySteps, FormRep.applyStep, FormRep.act,
      SL2Step.swap, SL2Step.shift, actForm]
    dsimp only [aAbs, m, k]; ring
  have hdisc' : (R.applyStep (SL2Step.shift k)).f.beta ^ 2 -
      R.f.a * (R.applyStep (SL2Step.shift k)).f.c = D := by
    rw [← hshift_a]; exact (R.applyStep (SL2Step.shift k)).disc
  have h4D : 4 * D < aAbs ^ 2 := by
    have hD_hi := lt_isqrtZ_succ_sq hD
    have h1 : 2 * (isqrtZ D + 1) ≤ aAbs := by omega
    nlinarith
  have h4b2 : 4 * (R.applyStep (SL2Step.shift k)).f.beta ^ 2 ≤ aAbs ^ 2 := by
    rw [← sq_abs (R.applyStep (SL2Step.shift k)).f.beta]
    nlinarith [abs_nonneg (R.applyStep (SL2Step.shift k)).f.beta]
  have hprod_le : 2 * (aAbs * |(R.applyStep (SL2Step.shift k)).f.c|) < aAbs ^ 2 := by
    have heq : aAbs * |(R.applyStep (SL2Step.shift k)).f.c| =
        |(R.applyStep (SL2Step.shift k)).f.beta ^ 2 - D| := by
      rw [show aAbs = |R.f.a| from rfl, ← abs_mul]
      congr 1; linarith [hdisc']
    rw [heq]
    have hlo : -(aAbs ^ 2) < 2 * ((R.applyStep (SL2Step.shift k)).f.beta ^ 2 - D) := by nlinarith
    have hhi : 2 * ((R.applyStep (SL2Step.shift k)).f.beta ^ 2 - D) < aAbs ^ 2 := by nlinarith
    have habs_lt : |2 * ((R.applyStep (SL2Step.shift k)).f.beta ^ 2 - D)| < aAbs ^ 2 :=
      abs_lt.mpr ⟨hlo, hhi⟩
    rwa [abs_mul, abs_of_pos (by omega)] at habs_lt
  have hc'_le : |(R.applyStep (SL2Step.shift k)).f.c| ≤ aAbs / 2 := by
    have h1 : 2 * |(R.applyStep (SL2Step.shift k)).f.c| < aAbs := by nlinarith
    omega
  refine ⟨by rw [hswap_a]; exact hc'_le, ?_⟩
  intro T hT
  unfold euclidHalfSteps at hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · unfold SL2Step.maxAbs SL2Step.shift; dsimp only
    have hk_abs : |k| = |m| := by
      dsimp only [k]; split_ifs <;> simp [abs_neg]
    have hm_le : |m| ≤ (|R.f.beta| + aAbs) / aAbs + 1 := by
      have h1 : aAbs * |m| ≤ |R.f.beta| + aAbs + aAbs := by
        have htri : |R.f.beta + aAbs / 2| ≤ |R.f.beta| + aAbs / 2 := by
          have := abs_add_le R.f.beta (aAbs / 2)
          rwa [abs_of_nonneg (by omega : 0 ≤ aAbs / 2)] at this
        have hdiv : |aAbs * m| ≤ |R.f.beta + aAbs / 2| + |(R.f.beta + aAbs / 2) % aAbs| := by
          have heq : aAbs * m = (R.f.beta + aAbs / 2) - (R.f.beta + aAbs / 2) % aAbs := by
            dsimp only [m]; linarith
          rw [heq]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos ha_pos, abs_of_nonneg hmod_lo] at hdiv
        omega
      have hq : |m| ≤ (|R.f.beta| + aAbs + aAbs) / aAbs :=
        Int.le_ediv_of_mul_le ha_pos (by rw [mul_comm]; exact h1)
      have hadd : (|R.f.beta| + aAbs + aAbs) / aAbs = (|R.f.beta| + aAbs) / aAbs + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl aAbs), Int.ediv_self (ne_of_gt ha_pos)]
      omega
    have : (1 : ℤ) ≤ (|R.f.beta| + aAbs) / aAbs :=
      Int.le_ediv_of_mul_le ha_pos (by linarith [abs_nonneg R.f.beta])
    simp only [abs_one, abs_zero]
    change max 1 (max |k| (max 0 1)) ≤ _
    omega
  · unfold SL2Step.maxAbs SL2Step.swap; dsimp only
    simp only [abs_zero, abs_neg, abs_one]
    have : 0 ≤ (|R.f.beta| + aAbs) / aAbs :=
      Int.ediv_nonneg (by linarith [abs_nonneg R.f.beta]) (le_of_lt ha_pos)
    omega

/-- Phase 2: once `|R.f.a| ≤ 2 * isqrtZ D` (and `R.f.a ≠ 0`), at most 2 unimodular steps reach `IsReduced`. -/
theorem exists_phase2_reduce {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D)
    (R : FormRep D) (ha_ne : R.f.a ≠ 0) (ha_le : |R.f.a| ≤ 2 * isqrtZ D + 1) :
    ∃ ts : List SL2Step, ts.length ≤ 2 ∧
      IsReduced D (R.applySteps ts).f ∧
      ∀ T ∈ ts, T.maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
  have hsD_pos : 1 ≤ isqrtZ D := isqrtZ_pos hD
  have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
  -- Step 1: shift `β` into `(isqrtZ D - |a|, isqrtZ D]`
  set aAbs := |R.f.a|
  set m := (isqrtZ D - R.f.beta) / aAbs
  set k := if 0 < R.f.a then m else -m
  set R1 := R.applyStep (SL2Step.shift k)
  have ha1 : R1.f.a = R.f.a := by
    unfold R1 FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
  have hb1 : R1.f.beta = R.f.beta + aAbs * m := by
    have hak : R.f.a * k = aAbs * m := by
      dsimp only [k, aAbs]
      by_cases hap : 0 < R.f.a
      · rw [if_pos hap, abs_of_pos hap]
      · rw [if_neg hap, abs_of_neg (by omega)]; ring
    unfold R1 FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; linarith
  have hrem := Int.mul_ediv_add_emod (isqrtZ D - R.f.beta) aAbs
  have hmod_lo := Int.emod_nonneg (isqrtZ D - R.f.beta) (ne_of_gt ha_pos)
  have hmod_hi := Int.emod_lt_of_pos (isqrtZ D - R.f.beta) ha_pos
  have hb1_le : R1.f.beta ≤ isqrtZ D := by dsimp only [m] at hb1; linarith
  have hb1_lo : isqrtZ D - aAbs < R1.f.beta := by dsimp only [m] at hb1; linarith
  have hk_bd : (SL2Step.shift k).maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
    unfold SL2Step.maxAbs SL2Step.shift; dsimp only; simp only [abs_one, abs_zero]
    have hk_abs : |k| = |m| := by dsimp only [k]; split_ifs <;> simp [abs_neg]
    have hm_le : |m| ≤ |R.f.beta| + isqrtZ D + 1 := by
      have h1 : aAbs * |m| ≤ |isqrtZ D - R.f.beta| + aAbs := by
        have heq : aAbs * m = (isqrtZ D - R.f.beta) - (isqrtZ D - R.f.beta) % aAbs := by
          dsimp only [m]; linarith
        have htri : |aAbs * m| ≤ |isqrtZ D - R.f.beta| + |(isqrtZ D - R.f.beta) % aAbs| := by
          rw [heq]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos ha_pos, abs_of_nonneg hmod_lo] at htri
        omega
      have htri2 : |isqrtZ D - R.f.beta| ≤ isqrtZ D + |R.f.beta| := by
        have := abs_sub (isqrtZ D) R.f.beta
        rwa [abs_of_pos (by omega : 0 < isqrtZ D)] at this
      have ha1_ge : 1 ≤ aAbs := by omega
      by_cases hm0 : |m| = 0
      · linarith [abs_nonneg R.f.beta]
      · have hmul : 1 * (|m| - 1) ≤ aAbs * (|m| - 1) :=
          mul_le_mul_of_nonneg_right ha1_ge (by have := abs_nonneg m; omega)
        linarith
    have hs_le_D : isqrtZ D ≤ D := by
      have := isqrtZ_sq_lt hD hns; nlinarith
    have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
    change max 1 (max |k| (max 0 1)) ≤ |R.f.beta| + 4 * D + 4
    omega
  -- If the form is reduced, the reduction stops here.
  by_cases hred1 : 0 < R1.f.beta ∧ aAbs ≤ isqrtZ D + R1.f.beta
  · refine ⟨[SL2Step.shift k], by simp, ?_, ?_⟩
    · simp only [FormRep.applySteps]
      exact ⟨R1.disc, hred1.1, hb1_le, by change isqrtZ D - R1.f.beta < |R1.f.a|; rw [ha1]; omega,
        by change |R1.f.a| ≤ isqrtZ D + R1.f.beta; rw [ha1]; exact hred1.2⟩
    · intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact hk_bd
  · -- Otherwise, `|R1.f.c| ≤ isqrtZ D`, so 1 `rhoStep` from `R1` lands in `IsReduced`.
    have ha_gt : isqrtZ D < aAbs := by
      by_contra hle
      have h1 : 0 < R1.f.beta := by omega
      have h2 : aAbs ≤ isqrtZ D + R1.f.beta := by omega
      exact hred1 ⟨h1, h2⟩
    -- Since `isqrtZ D - aAbs < R1.f.beta ≤ isqrtZ D` and `aAbs ≤ 2 * isqrtZ D`, we have `|R1.f.beta| < isqrtZ D` or `R1.f.beta = isqrtZ D`
    have hb1_sq_lt : R1.f.beta ^ 2 < D := by
      have hlo : -isqrtZ D ≤ R1.f.beta := by omega
      have hsq : R1.f.beta ^ 2 ≤ (isqrtZ D) ^ 2 := by nlinarith
      linarith [isqrtZ_sq_lt hD hns]
    have hc1_ne : R1.f.c ≠ 0 := by
      intro hc0; have := R1.disc; rw [hc0, mul_zero, sub_zero] at this; linarith
    have hac1_neg : R1.f.a * R1.f.c < 0 := by linarith [R1.disc]
    have hc1_le : |R1.f.c| ≤ isqrtZ D := by
      have hprod : aAbs * |R1.f.c| = D - R1.f.beta ^ 2 := by
        rw [show aAbs = |R.f.a| from rfl, ← ha1, ← abs_mul, abs_of_neg hac1_neg]; linarith [R1.disc]
      have hD_hi := lt_isqrtZ_succ_sq hD
      have h1 : (isqrtZ D + 1) * |R1.f.c| ≤ aAbs * |R1.f.c| :=
        mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)
      have h2 : D - R1.f.beta ^ 2 < (isqrtZ D + 1) ^ 2 := by nlinarith [sq_nonneg R1.f.beta]
      nlinarith
    -- Apply one more reduction step to R1.
    set R2 := R1.applyStep (SL2Step.rhoOf D R1.f)
    have ha2 : R2.f.a = R1.f.c := by
      unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf actForm; dsimp only; ring
    have hc1_pos : 0 < |R1.f.c| := abs_pos.mpr hc1_ne
    set k2 := (isqrtZ D + R1.f.beta) / |R1.f.c|
    have hcq2 : R1.f.c * rhoQ D R1.f = |R1.f.c| * k2 := by
      unfold rhoQ
      by_cases hcp : 0 < R1.f.c
      · dsimp only [k2]; rw [if_pos hcp, abs_of_pos hcp]
      · dsimp only [k2]; rw [if_neg hcp, abs_of_neg (by omega)]; ring
    have hb2 : R2.f.beta = |R1.f.c| * k2 - R1.f.beta := by
      unfold R2 FormRep.applyStep FormRep.act SL2Step.rhoOf actForm; dsimp only; linarith
    have hrem2 := Int.mul_ediv_add_emod (isqrtZ D + R1.f.beta) |R1.f.c|
    have hmod2_lo := Int.emod_nonneg (isqrtZ D + R1.f.beta) (ne_of_gt hc1_pos)
    have hmod2_hi := Int.emod_lt_of_pos (isqrtZ D + R1.f.beta) hc1_pos
    have hb2_le : R2.f.beta ≤ isqrtZ D := by dsimp only [k2] at hb2; linarith
    have hb2_lo : isqrtZ D - |R1.f.c| < R2.f.beta := by dsimp only [k2] at hb2; linarith
    have hb2_pos : 0 < R2.f.beta := by omega
    have hred2 : IsReduced D R2.f :=
      ⟨R2.disc, hb2_pos, hb2_le, by rw [ha2]; omega, by rw [ha2]; omega⟩
    have hrho_bd : (SL2Step.rhoOf D R1.f).maxAbs ≤ |R.f.beta| + 4 * D + 4 := by
      unfold SL2Step.maxAbs SL2Step.rhoOf; dsimp only; simp only [abs_zero, abs_neg, abs_one]
      have hq_abs : |rhoQ D R1.f| = |k2| := by
        unfold rhoQ; dsimp only [k2]; split_ifs <;> simp [abs_neg]
      have hk2_le : |k2| ≤ 2 * isqrtZ D := by
        have h1 : 0 ≤ isqrtZ D + R1.f.beta := by omega
        have hk2_nn : 0 ≤ k2 := Int.ediv_nonneg h1 (le_of_lt hc1_pos)
        rw [abs_of_nonneg hk2_nn]
        have h2 : |R1.f.c| * k2 ≤ 2 * isqrtZ D := by dsimp only [k2]; linarith
        have h3 : 1 ≤ |R1.f.c| := by omega
        nlinarith
      have hs_le_D : isqrtZ D ≤ D := by have := isqrtZ_sq_lt hD hns; nlinarith
      have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
      change max 0 (max 1 (max 1 |rhoQ D R1.f|)) ≤ |R.f.beta| + 4 * D + 4
      omega
    refine ⟨[SL2Step.shift k, SL2Step.rhoOf D R1.f], by simp, ?_, ?_⟩
    · simpa only [FormRep.applySteps] using hred2
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · exact hk_bd
      · exact hrho_bd

/-- Fast Euclidean reduction: any `R : FormRep D` with `R.f.a ≠ 0` reduces to a reduced
form in `≤ 2 * Nat.log 2 R.f.a.natAbs + 4` unimodular steps with all step entries
bounded by `|R.f.a| + |R.f.beta| + 4 * D + 6`. -/
theorem exists_fast_reduce {D : ℤ} (hD : 0 < D) (hns : ¬ IsSquare D) (R : FormRep D)
    (ha_ne : R.f.a ≠ 0) :
    ∃ ts : List SL2Step,
      ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
      IsReduced D (R.applySteps ts).f ∧
      ∀ T ∈ ts, T.maxAbs ≤ |R.f.a| + |R.f.beta| + 4 * D + 6 := by
  -- Strong induction on `R.f.a.natAbs`
  suffices haux : ∀ n : ℕ, ∀ R : FormRep D, R.f.a ≠ 0 → R.f.a.natAbs ≤ n →
      ∃ ts : List SL2Step,
        ts.length ≤ 2 * Nat.log 2 R.f.a.natAbs + 4 ∧
        IsReduced D (R.applySteps ts).f ∧
        ∀ T ∈ ts, T.maxAbs ≤ |R.f.a| + |R.f.beta| + 4 * D + 6 by
    exact haux R.f.a.natAbs R ha_ne (le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro R ha_ne hle
    by_cases hbig : 2 * isqrtZ D + 1 < |R.f.a|
    · have ⟨ha_half, hsteps_bd⟩ := euclidHalfSteps_abs_a_lt hD hns R hbig
      set R1 := R.applySteps (euclidHalfSteps R.f)
      have ha1_ne : R1.f.a ≠ 0 := by
        intro h0
        have := R1.disc; rw [h0, zero_mul, sub_zero] at this
        exact hns ⟨R1.f.beta, by rw [← sq, this]⟩
      have ha1_lt : R1.f.a.natAbs < R.f.a.natAbs := by
        have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
        have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
        have hpos : 0 < |R.f.a| := abs_pos.mpr ha_ne
        omega
      -- Bound `|R1.f.beta| ≤ |R.f.a|` so the recursive entry bound stays `≤ |R.f.a| + 4D + 6`.
      have hb1_le : |R1.f.beta| ≤ |R.f.a| / 2 := by
        -- After shift + swap, `R1.f.beta = -β'`, where `2 * |β'| ≤ |R.f.a|`.
        set aAbs := |R.f.a|
        set m := (R.f.beta + aAbs / 2) / aAbs
        set k := if 0 < R.f.a then -m else m
        have hswap_b : R1.f.beta = -(R.applyStep (SL2Step.shift k)).f.beta := by
          simp only [R1, euclidHalfSteps, FormRep.applySteps, FormRep.applyStep, FormRep.act,
            SL2Step.swap, SL2Step.shift, actForm]
          dsimp only [aAbs, m, k]; ring
        rw [hswap_b, abs_neg]
        have hshift_b : (R.applyStep (SL2Step.shift k)).f.beta = R.f.beta + R.f.a * k := by
          unfold FormRep.applyStep FormRep.act SL2Step.shift actForm; dsimp only; ring
        have hak : R.f.a * k = -(aAbs * m) := by
          dsimp only [k, aAbs]
          by_cases hap : 0 < R.f.a
          · rw [if_pos hap, abs_of_pos hap]; ring
          · rw [if_neg hap, abs_of_neg (by omega)]; ring
        have ha_pos : 0 < aAbs := abs_pos.mpr ha_ne
        have hrem := Int.mul_ediv_add_emod (R.f.beta + aAbs / 2) aAbs
        have hmod_lo := Int.emod_nonneg (R.f.beta + aAbs / 2) (ne_of_gt ha_pos)
        have hmod_hi := Int.emod_lt_of_pos (R.f.beta + aAbs / 2) ha_pos
        rw [hshift_b, hak]
        have hval : R.f.beta + -(aAbs * m) = (R.f.beta + aAbs / 2) % aAbs - aAbs / 2 := by
          dsimp only [m]; linarith
        rw [hval]
        exact abs_le.mpr ⟨by omega, by omega⟩
      obtain ⟨ts2, hlen2, hred2, hbd2⟩ := ih R1.f.a.natAbs (by omega) R1 ha1_ne (le_refl _)
      refine ⟨euclidHalfSteps R.f ++ ts2, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have hlen1 : (euclidHalfSteps R.f).length = 2 := rfl
        -- Halving the positive absolute leading coefficient decreases its binary logarithm by
        -- at least one.
        have hlog : Nat.log 2 R1.f.a.natAbs + 1 ≤ Nat.log 2 R.f.a.natAbs := by
          have h1 : (R1.f.a.natAbs : ℤ) = |R1.f.a| := Int.natCast_natAbs _
          have h2 : (R.f.a.natAbs : ℤ) = |R.f.a| := Int.natCast_natAbs _
          have h2le : 2 * R1.f.a.natAbs ≤ R.f.a.natAbs := by omega
          have h1pos : 0 < R1.f.a.natAbs := Int.natAbs_pos.mpr ha1_ne
          have hpow := Nat.pow_log_le_self 2 (ne_of_gt h1pos)
          have hpow2 : 2 ^ (Nat.log 2 R1.f.a.natAbs + 1) ≤ R.f.a.natAbs := by
            rw [pow_succ']; omega
          exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hpow2
        omega
      · rw [FormRep.applySteps_append]; exact hred2
      · intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · have hb := hsteps_bd T h1
          have ha_pos : 0 < |R.f.a| := abs_pos.mpr ha_ne
          have hdiv_le : (|R.f.beta| + |R.f.a|) / |R.f.a| ≤ |R.f.beta| + 1 := by
            rw [Int.add_ediv_of_dvd_right (dvd_refl |R.f.a|), Int.ediv_self (ne_of_gt ha_pos)]
            have : |R.f.beta| / |R.f.a| ≤ |R.f.beta| := Int.ediv_le_self |R.f.a| (abs_nonneg _)
            omega
          omega
        · have hb := hbd2 T h2
          have hbn : 0 ≤ |R.f.beta| := abs_nonneg _
          omega
    · obtain ⟨ts, hlen, hred, hbd⟩ := exists_phase2_reduce hD hns R ha_ne (by omega)
      refine ⟨ts, by omega, hred, ?_⟩
      intro T hT
      have := hbd T hT
      linarith [abs_nonneg R.f.a]

end Smale5
