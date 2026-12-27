/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.FactorBounds
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Heights of polynomial factors

Lagrange interpolation bounds univariate factors. Kronecker substitution gives a
bivariate bound, used to extract an irreducible factor through an integer zero or one
containing infinitely many integer zeros.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace Smale5

/-! ### 1. Elementary Univariate Factor Height Bound via Lagrange Interpolation -/

/-- Maximum absolute value of a coefficient of a univariate integer polynomial `p`. -/
def maxCoeff1 (p : ℤ[X]) : ℕ :=
  p.support.sup fun k => (p.coeff k).natAbs

lemma natAbs_coeff_le_maxCoeff1 (p : ℤ[X]) (k : ℕ) : (p.coeff k).natAbs ≤ maxCoeff1 p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun j => (p.coeff j).natAbs) hk
  · rw [mem_support_iff, not_not] at hk; simp [hk]

/-- Evaluation bound: for `0 ≤ n ≤ M`, `|q.eval n| ≤ (q.natDegree + 1) * (M + 1)^q.natDegree * maxCoeff1 q`. -/
lemma natAbs_eval_le (q : ℤ[X]) (n M : ℕ) (hn : n ≤ M) :
    (q.eval (n : ℤ)).natAbs ≤ (q.natDegree + 1) * (M + 1) ^ q.natDegree * maxCoeff1 q := by
  rw [Polynomial.eval_eq_sum_range]
  have htri : (∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (n : ℤ) ^ i).natAbs ≤
      ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i * (n : ℤ) ^ i).natAbs := by
    have hgen : ∀ (s : Finset ℕ) (g : ℕ → ℤ), (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
    exact hgen _ _
  refine le_trans htri ?_
  have hterm : ∀ i ∈ Finset.range (q.natDegree + 1),
      (q.coeff i * (n : ℤ) ^ i).natAbs ≤ (M + 1) ^ q.natDegree * maxCoeff1 q := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm]
    refine Nat.mul_le_mul ?_ (natAbs_coeff_le_maxCoeff1 q i)
    calc n ^ i ≤ (M + 1) ^ i := Nat.pow_le_pow_left (by omega) i
      _ ≤ (M + 1) ^ q.natDegree := Nat.pow_le_pow_right (by omega) (by omega)
  calc ∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i * (n : ℤ) ^ i).natAbs
      ≤ ∑ _i ∈ Finset.range (q.natDegree + 1), ((M + 1) ^ q.natDegree * maxCoeff1 q) :=
        Finset.sum_le_sum hterm
    _ = (q.natDegree + 1) * ((M + 1) ^ q.natDegree * maxCoeff1 q) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = (q.natDegree + 1) * (M + 1) ^ q.natDegree * maxCoeff1 q := by ring

/-- Coefficient bound for a product of linear factors `∏_{j ∈ s} (X - C (j : ℚ))`
when every `j ∈ s` satisfies `j ≤ M`: every coefficient has absolute value `≤ (M + 1) ^ s.card`. -/
private lemma coeff_prod_X_sub_le (s : Finset ℕ) (M : ℕ) (hs : ∀ j ∈ s, j ≤ M) (k : ℕ) :
    |(∏ j ∈ s, (X - C (j : ℚ))).coeff k| ≤ ((M + 1 : ℕ) : ℚ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> norm_num
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have haM : a ≤ M := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ j ∈ s, j ≤ M := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    set R := ∏ j ∈ s, (X - C (j : ℚ))
    rw [sub_mul, coeff_sub, coeff_C_mul]
    have h1 : |(X * R).coeff k| ≤ ((M + 1 : ℕ) : ℚ) ^ s.card := by
      cases k with
      | zero => simp; positivity
      | succ k => rw [coeff_X_mul]; exact ih hs' k
    have h2 : |(a : ℚ) * R.coeff k| ≤ (M : ℚ) * ((M + 1 : ℕ) : ℚ) ^ s.card := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a)]
      exact mul_le_mul (by exact_mod_cast haM) (ih hs' k) (abs_nonneg _) (Nat.cast_nonneg M)
    have htri := abs_sub ((X * R).coeff k) ((a : ℚ) * R.coeff k)
    have hcast : ((M + 1 : ℕ) : ℚ) ^ s.card * ((M + 1 : ℕ) : ℚ) =
        ((M + 1 : ℕ) : ℚ) ^ s.card + (M : ℚ) * ((M + 1 : ℕ) : ℚ) ^ s.card := by push_cast; ring
    linarith

/-- **Elementary Univariate Factor Height Bound**: if `p ∣ q` in `ℤ[X]` with `p ≠ 0`, `q ≠ 0`,
and `d = q.natDegree`, then every coefficient of `p` satisfies
`(p.coeff k).natAbs ≤ (d + 1) ^ 2 * (2 * d + 2) ^ (2 * d) * maxCoeff1 q`. -/
theorem univariate_factor_coeff_bound {p q : ℤ[X]} (hdvd : p ∣ q) (hp : p ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    (p.coeff k).natAbs ≤
      (q.natDegree + 1) ^ 2 * (2 * q.natDegree + 2) ^ (2 * q.natDegree) * maxCoeff1 q := by
  classical
  set d := q.natDegree
  set m := p.natDegree
  have hm_le : m ≤ d := Polynomial.natDegree_le_of_dvd hdvd hq
  -- Find `m + 1` distinct natural numbers in `{0, …, 2d}` where `q(n) ≠ 0`
  set S : Finset ℕ := (Finset.range (2 * d + 1)).filter (fun n => q.eval (n : ℤ) ≠ 0)
  have hS_card : d + 1 ≤ S.card := by
    set R : Finset ℕ := (Finset.range (2 * d + 1)).filter (fun n => q.eval (n : ℤ) = 0)
    have hR_le : R.card ≤ d := by
      have hinj : ∀ a ∈ R, ∀ b ∈ R, (a : ℤ) = (b : ℤ) → a = b := fun _ _ _ _ h => Int.ofNat.inj h
      have hcard_img : (R.image (fun n : ℕ => (n : ℤ))).card = R.card :=
        Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h
      have hsub : R.image (fun n : ℕ => (n : ℤ)) ⊆ q.roots.toFinset := by
        intro z hz
        rw [Finset.mem_image] at hz
        obtain ⟨n, hn, rfl⟩ := hz
        rw [Finset.mem_filter] at hn
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
        exact hn.2
      calc R.card = (R.image (fun n : ℕ => (n : ℤ))).card := hcard_img.symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ d := Polynomial.card_roots' q
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * d + 1))
      (p := fun n => q.eval (n : ℤ) = 0)
    rw [Finset.card_range] at hpart
    change R.card + S.card = 2 * d + 1 at hpart
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (le_trans (by omega : m + 1 ≤ d + 1) hS_card)
  -- Lagrange interpolation polynomial `L ∈ ℚ[X]` agreeing with `p.map ℚ` on `T`
  set pQ : ℚ[X] := p.map (Int.castRingHom ℚ)
  set denom : ℕ → ℚ := fun i => ∏ j ∈ T.erase i, ((i : ℚ) - (j : ℚ))
  set basis : ℕ → ℚ[X] := fun i => C ((denom i)⁻¹) * ∏ j ∈ T.erase i, (X - C (j : ℚ))
  set L : ℚ[X] := ∑ i ∈ T, C (((p.eval (i : ℤ) : ℤ) : ℚ)) * basis i
  have hdenom_ne : ∀ i ∈ T, denom i ≠ 0 := by
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    intro h0
    have hij : (i : ℚ) = (j : ℚ) := sub_eq_zero.mp h0
    exact hne (Nat.cast_injective hij).symm
  have hbasis_eval : ∀ i ∈ T, ∀ x ∈ T, (basis i).eval (x : ℚ) = if x = i then 1 else 0 := by
    intro i hi x hx
    unfold basis
    rw [eval_mul, eval_C, eval_prod]
    simp_rw [eval_sub, eval_X, eval_C]
    split_ifs with hxi
    · rw [hxi]; exact inv_mul_cancel₀ (hdenom_ne i hi)
    · have hmem : x ∈ T.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
      have hprod0 : ∏ j ∈ T.erase i, ((x : ℚ) - (j : ℚ)) = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      rw [hprod0, mul_zero]
  have hL_eval : ∀ x ∈ T, L.eval (x : ℚ) = pQ.eval (x : ℚ) := by
    intro x hx
    unfold L
    rw [eval_finset_sum]
    simp_rw [eval_mul, eval_C]
    rw [Finset.sum_eq_single x]
    · rw [hbasis_eval x hx x hx, if_pos rfl, mul_one]
      have hev : pQ.eval (x : ℚ) = ((p.eval (x : ℤ) : ℤ) : ℚ) := by
        unfold pQ
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        conv_rhs => rw [Polynomial.eval_eq_sum_range]
        simp [Int.coe_castRingHom]
      exact hev.symm
    · intro i hi hix; rw [hbasis_eval i hi x hx, if_neg (Ne.symm hix), mul_zero]
    · intro hnot; exact absurd hx hnot
  have hL_deg : L.natDegree ≤ m := by
    unfold L
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    unfold basis
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hsum : ∑ j ∈ T.erase i, (X - C (j : ℚ)).natDegree = (T.erase i).card := by
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum, Finset.card_erase_of_mem hi, hTcard]
    omega
  have hpQ_deg : pQ.natDegree = m := Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
  have hLpQ : L = pQ := by
    by_contra hne
    have hsub_ne : L - pQ ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L - pQ).natDegree ≤ m := le_trans (natDegree_sub_le _ _) (max_le hL_deg (by omega))
    have hsub_roots : T.image (fun n : ℕ => (n : ℚ)) ⊆ (L - pQ).roots.toFinset := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot, eval_sub, hL_eval x hx, sub_self]
    have hcard_img : (T.image (fun n : ℕ => (n : ℚ))).card = T.card :=
      Finset.card_image_of_injOn fun a _ b _ h => Nat.cast_injective h
    have hle : m + 1 ≤ m := calc
      m + 1 = T.card := hTcard.symm
      _ = (T.image (fun n : ℕ => (n : ℚ))).card := hcard_img.symm
      _ ≤ (L - pQ).roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ (L - pQ).roots.card := Multiset.toFinset_card_le _
      _ ≤ (L - pQ).natDegree := Polynomial.card_roots' _
      _ ≤ m := hsub_deg
    omega
  -- Transfer the coefficient bound from the interpolation polynomial.
  have hpQ_coeff : |pQ.coeff k| = ((p.coeff k).natAbs : ℚ) := by
    unfold pQ; rw [Polynomial.coeff_map, Int.coe_castRingHom, ← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  rw [← hLpQ] at hpQ_coeff
  have hbound_Q : |L.coeff k| ≤
      (((d + 1) ^ 2 * (2 * d + 2) ^ (2 * d) * maxCoeff1 q : ℕ) : ℚ) := by
    unfold L
    rw [Polynomial.finset_sum_coeff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ i ∈ T,
        |(C ((p.eval (i : ℤ) : ℤ) : ℚ) * basis i).coeff k| ≤
          ((d + 1 : ℕ) : ℚ) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) * (maxCoeff1 q : ℚ) := by
      intro i hi
      have hiS : i ∈ S := hTS hi
      rw [Finset.mem_filter, Finset.mem_range] at hiS
      have hi_le : i ≤ 2 * d := by omega
      have hqi_ne : q.eval (i : ℤ) ≠ 0 := hiS.2
      have hdvd_i : p.eval (i : ℤ) ∣ q.eval (i : ℤ) := by
        obtain ⟨r, hr⟩ := hdvd; exact ⟨r.eval (i : ℤ), by rw [hr, eval_mul]⟩
      have hpi_le_qi : (p.eval (i : ℤ)).natAbs ≤ (q.eval (i : ℤ)).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hqi_ne) (Int.natAbs_dvd_natAbs.mpr hdvd_i)
      have hqi_le := natAbs_eval_le q i (2 * d) hi_le
      have hpi_le : |((p.eval (i : ℤ) : ℤ) : ℚ)| ≤
          ((d + 1 : ℕ) : ℚ) * ((2 * d + 1 : ℕ) : ℚ) ^ d * (maxCoeff1 q : ℚ) := by
        have h1 : |((p.eval (i : ℤ) : ℤ) : ℚ)| = ((p.eval (i : ℤ)).natAbs : ℚ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
        rw [h1]; exact_mod_cast le_trans hpi_le_qi hqi_le
      have hdenom_ge1 : (1 : ℚ) ≤ |denom i| := by
        unfold denom
        rw [Finset.abs_prod]
        have hone : ∀ (u : Finset ℕ) (f : ℕ → ℚ), (∀ j ∈ u, 1 ≤ f j) → 1 ≤ ∏ j ∈ u, f j := by
          intro u f hf
          induction u using Finset.induction_on with
          | empty => simp
          | @insert a u ha ih =>
            rw [Finset.prod_insert ha]
            exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a u))
              (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
        apply hone
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        have h1 : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs (by omega)
        exact_mod_cast h1
      have hinv_le1 : |(denom i)⁻¹| ≤ 1 := by
        rw [abs_inv]
        exact inv_le_one_of_one_le₀ hdenom_ge1
      have hprod_le : |(∏ j ∈ T.erase i, (X - C (j : ℚ))).coeff k| ≤
          ((2 * d + 1 : ℕ) : ℚ) ^ m := by
        have hcard_e : (T.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hTcard]; omega
        rw [← hcard_e]
        refine coeff_prod_X_sub_le (T.erase i) (2 * d) ?_ k
        intro j hj
        have hjS := hTS (Finset.mem_of_mem_erase hj)
        rw [Finset.mem_filter, Finset.mem_range] at hjS; omega
      unfold basis
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, abs_mul, abs_mul]
      have hstep1 : |((p.eval (i : ℤ) : ℤ) : ℚ)| * (|(denom i)⁻¹| * |(∏ j ∈ T.erase i, (X - C (j : ℚ))).coeff k|) ≤
          |((p.eval (i : ℤ) : ℤ) : ℚ)| * (1 * ((2 * d + 1 : ℕ) : ℚ) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul hinv_le1 hprod_le (abs_nonneg _) (by positivity)
      rw [one_mul] at hstep1
      have hstep2 : |((p.eval (i : ℤ) : ℤ) : ℚ)| * ((2 * d + 1 : ℕ) : ℚ) ^ m ≤
          (((d + 1 : ℕ) : ℚ) * ((2 * d + 1 : ℕ) : ℚ) ^ d * (maxCoeff1 q : ℚ)) *
            ((2 * d + 1 : ℕ) : ℚ) ^ m :=
        mul_le_mul_of_nonneg_right hpi_le (by positivity)
      have hpow_le : ((2 * d + 1 : ℕ) : ℚ) ^ d * ((2 * d + 1 : ℕ) : ℚ) ^ m ≤
          ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) := by
        rw [← pow_add]
        calc ((2 * d + 1 : ℕ) : ℚ) ^ (d + m)
            ≤ ((2 * d + 1 : ℕ) : ℚ) ^ (2 * d) :=
              pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos (2 * d)) (by omega)
          _ ≤ ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2 * d + 1 ≤ 2 * d + 2 by omega)) _
      have hstep3 : (((d + 1 : ℕ) : ℚ) * ((2 * d + 1 : ℕ) : ℚ) ^ d * (maxCoeff1 q : ℚ)) *
            ((2 * d + 1 : ℕ) : ℚ) ^ m ≤
          ((d + 1 : ℕ) : ℚ) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) * (maxCoeff1 q : ℚ) := by
        have heq1 : (((d + 1 : ℕ) : ℚ) * ((2 * d + 1 : ℕ) : ℚ) ^ d * (maxCoeff1 q : ℚ)) *
            ((2 * d + 1 : ℕ) : ℚ) ^ m =
            (((d + 1 : ℕ) : ℚ) * (maxCoeff1 q : ℚ)) *
              (((2 * d + 1 : ℕ) : ℚ) ^ d * ((2 * d + 1 : ℕ) : ℚ) ^ m) := by ring
        have heq2 : ((d + 1 : ℕ) : ℚ) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) * (maxCoeff1 q : ℚ) =
            (((d + 1 : ℕ) : ℚ) * (maxCoeff1 q : ℚ)) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      exact le_trans hstep1 (le_trans hstep2 hstep3)
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, hTcard, nsmul_eq_mul] at hsum
    have hm1 : ((m + 1 : ℕ) : ℚ) ≤ ((d + 1 : ℕ) : ℚ) := by exact_mod_cast (show m + 1 ≤ d + 1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hm1
      (show (0 : ℚ) ≤ ((d + 1 : ℕ) : ℚ) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) * (maxCoeff1 q : ℚ) by positivity)
    have hrhs : ((d + 1 : ℕ) : ℚ) * (((d + 1 : ℕ) : ℚ) * ((2 * d + 2 : ℕ) : ℚ) ^ (2 * d) * (maxCoeff1 q : ℚ)) =
        (((d + 1) ^ 2 * (2 * d + 2) ^ (2 * d) * maxCoeff1 q : ℕ) : ℚ) := by push_cast; ring
    linarith
  rw [hpQ_coeff] at hbound_Q
  exact_mod_cast hbound_Q

/-! ### 2. Bivariate Factor Height Bound via Kronecker Substitution -/

/-- Maximum absolute value of a coefficient of a bivariate integer polynomial `f`. -/
def maxCoeff2 (f : IntBivPoly) : ℕ :=
  f.support.sup fun e => (f.coeff e).natAbs

lemma natAbs_coeff_le_maxCoeff2 (f : IntBivPoly) (e : Fin 2 →₀ ℕ) :
    (f.coeff e).natAbs ≤ maxCoeff2 f := by
  by_cases he : e ∈ f.support
  · exact Finset.le_sup (f := fun m => (f.coeff m).natAbs) he
  · rw [MvPolynomial.mem_support_iff, not_not] at he; simp [he]

/-- Kronecker substitution `ℤ[X, Y] →+* ℤ[X]` sending `X ↦ X` and `Y ↦ X ^ B`. -/
def kroneckerHom (B : ℕ) : IntBivPoly →+* ℤ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else Polynomial.X ^ B)

private lemma kroneckerHom_monomial (B : ℕ) (e : Fin 2 →₀ ℕ) (c : ℤ) :
    kroneckerHom B (MvPolynomial.monomial e c) = Polynomial.monomial (e 0 + e 1 * B) c := by
  unfold kroneckerHom
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rw [Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, ← pow_mul, mul_comm B (e 1), ← pow_add,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma kroneckerHom_coeff (B : ℕ) (f : IntBivPoly) (hB : f.totalDegree < B)
    (e : Fin 2 →₀ ℕ) (he : e 0 + e 1 < B) :
    (kroneckerHom B f).coeff (e 0 + e 1 * B) = f.coeff e := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff]
  simp_rw [kroneckerHom_monomial, Polynomial.coeff_monomial]
  by_cases hmem : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro m hm hne
      rw [if_neg]
      intro heq
      have hm_deg : m 0 + m 1 ≤ f.totalDegree := by
        have h1 : m.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
        exact h1
      have hm0 : m 0 < B := by omega
      have he0 : e 0 < B := by omega
      have h0 : m 0 = e 0 := by
        have hmod := congrArg (· % B) heq
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt he0] at hmod
        exact hmod
      have h1 : m 1 = e 1 := by
        have hBpos : 0 < B := by omega
        have hdiv := congrArg (· / B) heq
        simp only [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hm0, Nat.div_eq_of_lt he0,
          zero_add] at hdiv
        exact hdiv
      apply hne
      ext i; fin_cases i <;> assumption
    · intro hnot; exact absurd hmem hnot
  · rw [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hmem]
    apply Finset.sum_eq_zero
    intro m hm
    rw [if_neg]
    intro heq
    have hm_deg : m 0 + m 1 ≤ f.totalDegree := by
      have h1 : m.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
      exact h1
    have hm0 : m 0 < B := by omega
    have he0 : e 0 < B := by omega
    have h0 : m 0 = e 0 := by
      have hmod := congrArg (· % B) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt he0] at hmod
      exact hmod
    have h1 : m 1 = e 1 := by
      have hBpos : 0 < B := by omega
      have hdiv := congrArg (· / B) heq
      simp only [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hm0, Nat.div_eq_of_lt he0,
        zero_add] at hdiv
      exact hdiv
    have hme : m = e := by ext i; fin_cases i <;> assumption
    rw [hme, MvPolynomial.mem_support_iff] at hm
    exact hm hmem

private lemma kroneckerHom_natDegree_le (B : ℕ) (f : IntBivPoly) :
    (kroneckerHom B f).natDegree ≤ f.totalDegree * (B + 1) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [kroneckerHom_monomial]
  refine le_trans (Polynomial.natDegree_monomial_le _) ?_
  have hm_deg : m 0 + m 1 ≤ f.totalDegree := by
    have h1 : m.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
    exact h1
  have h1 : m 0 + m 1 * B ≤ (m 0 + m 1) * (B + 1) := by nlinarith
  exact le_trans h1 (Nat.mul_le_mul_right (B + 1) hm_deg)

private lemma kroneckerHom_maxCoeff1_le (B : ℕ) (f : IntBivPoly) (hB : f.totalDegree < B) :
    maxCoeff1 (kroneckerHom B f) ≤ maxCoeff2 f := by
  unfold maxCoeff1
  rw [Finset.sup_le_iff]
  intro k hk
  have hBpos : 0 < B := by omega
  set e : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![k % B, k / B]
  have he0 : e 0 = k % B := rfl
  have he1 : e 1 = k / B := rfl
  have hk_eq : e 0 + e 1 * B = k := by
    rw [he0, he1]; have h := Nat.div_add_mod k B; have hm : k / B * B = B * (k / B) := Nat.mul_comm _ _; omega
  by_cases hsum : e 0 + e 1 < B
  · rw [← hk_eq, kroneckerHom_coeff B f hB e hsum]
    exact natAbs_coeff_le_maxCoeff2 f e
  · have h0 : (kroneckerHom B f).coeff k = 0 := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum, Polynomial.finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      rw [kroneckerHom_monomial, Polynomial.coeff_monomial, if_neg]
      intro hmk
      have hm_deg : m 0 + m 1 ≤ f.totalDegree := by
        have h1 : m.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
        exact h1
      have hm0 : m 0 < B := by omega
      have h0' : m 0 = k % B := by
        have hmod := congrArg (· % B) hmk
        simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm0] at hmod; exact hmod
      have h1' : m 1 = k / B := by
        have hdiv := congrArg (· / B) hmk
        simp only [Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hm0, zero_add] at hdiv; exact hdiv
      omega
    rw [h0]; simp

private lemma kroneckerHom_ne_zero (B : ℕ) (f : IntBivPoly) (hB : f.totalDegree < B) (hf : f ≠ 0) :
    kroneckerHom B f ≠ 0 := by
  have hsup : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨e, he⟩ := hsup
  have he_deg : e 0 + e 1 ≤ f.totalDegree := by
    have h1 : e.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
    exact h1
  intro h0
  have hc := kroneckerHom_coeff B f hB e (by omega)
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp he) hc.symm

/-- For nonzero `g, f : IntBivPoly`, `g ∣ f → g.totalDegree ≤ f.totalDegree`. -/
lemma totalDegree_le_of_dvd {g f : IntBivPoly} (hdvd : g ∣ f) (hf : f ≠ 0) :
    g.totalDegree ≤ f.totalDegree := by
  obtain ⟨h, rfl⟩ := hdvd
  have hg : g ≠ 0 := left_ne_zero_of_mul hf
  have hh : h ≠ 0 := right_ne_zero_of_mul hf
  set φ : IntBivPoly →+* (IntBivPoly)[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)
  have hφ_mon : ∀ (e : Fin 2 →₀ ℕ) (c : ℤ),
      φ (MvPolynomial.monomial e c) = Polynomial.monomial (e 0 + e 1) (MvPolynomial.monomial e c) := by
    intro e c
    unfold φ
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [RingHom.comp_apply, mul_pow, ← map_pow]
    trans (Polynomial.C (MvPolynomial.C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) *
        Polynomial.X ^ (e 0 + e 1))
    · simp only [map_mul, pow_add]; ring
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
  have hφ_coeff : ∀ (p : IntBivPoly) (k : ℕ),
      (φ p).coeff k = ∑ e ∈ p.support.filter (fun m => m 0 + m 1 = k), MvPolynomial.monomial e (p.coeff e) := by
    intro p k
    conv_lhs => rw [p.as_sum]
    rw [map_sum, Polynomial.finset_sum_coeff]
    simp_rw [hφ_mon, Polynomial.coeff_monomial]
    rw [Finset.sum_filter]
  have hφ_deg : ∀ p : IntBivPoly, p ≠ 0 → (φ p).natDegree = p.totalDegree := by
    intro p hp
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hφ_coeff]
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.mem_filter] at he
      have hle : e 0 + e 1 ≤ p.totalDegree := by
        have h1 : e.sum (fun _ n => n) ≤ p.totalDegree := MvPolynomial.le_totalDegree he.1
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1; exact h1
      omega
    · have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
      have hex : ∃ e ∈ p.support, e 0 + e 1 = p.totalDegree := by
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup p.support hsup (fun m => m.sum fun _ n => n)
        refine ⟨e, he, ?_⟩
        rw [MvPolynomial.totalDegree, hmax, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      obtain ⟨e, he, hdeg_e⟩ := hex
      apply Polynomial.le_natDegree_of_ne_zero
      intro h0
      have hc := congrArg (fun q : IntBivPoly => q.coeff e) (hφ_coeff p p.totalDegree)
      rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
      rw [Finset.sum_eq_single e] at hc
      · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
        exact (MvPolynomial.mem_support_iff.mp he) hc.symm
      · intro m _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, hdeg_e⟩) hnot
  have hφ_ne : ∀ p : IntBivPoly, p ≠ 0 → φ p ≠ 0 := by
    intro p hp h0
    have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨e, he⟩ := hsup
    have hc := congrArg (fun q : IntBivPoly => q.coeff e) (hφ_coeff p (e 0 + e 1))
    rw [h0, Polynomial.coeff_zero, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single e] at hc
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc
      exact (MvPolynomial.mem_support_iff.mp he) hc.symm
    · intro m _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨he, (rfl : e 0 + e 1 = e 0 + e 1)⟩) hnot
  rw [← hφ_deg g hg, ← hφ_deg (g * h) hf, map_mul,
    Polynomial.natDegree_mul (hφ_ne g hg) (hφ_ne h hh)]
  omega

/-- **Bivariate factor height bound**: if `g ∣ f` in `ℤ[X, Y]` with `f ≠ 0`, `d = f.totalDegree`,
and `D = d * (d + 2)`, then every coefficient of `g` satisfies
`(g.coeff e).natAbs ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f`. -/
theorem bivariate_factor_coeff_bound {g f : IntBivPoly} (hdvd : g ∣ f) (hf : f ≠ 0)
    (e : Fin 2 →₀ ℕ) :
    let D := f.totalDegree * (f.totalDegree + 2)
    (g.coeff e).natAbs ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f := by
  intro D
  have hg : g ≠ 0 := by intro h0; rw [h0] at hdvd; exact hf (zero_dvd_iff.mp hdvd)
  have hdg : g.totalDegree ≤ f.totalDegree := totalDegree_le_of_dvd hdvd hf
  set B : ℕ := f.totalDegree + 1
  by_cases he : e ∈ g.support
  · have he_deg : e 0 + e 1 ≤ g.totalDegree := by
      have h1 : e.sum (fun _ k => k) ≤ g.totalDegree := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
      exact h1
    have hcoeff := kroneckerHom_coeff B g (by omega) e (by omega)
    rw [← hcoeff]
    have hdvdK : kroneckerHom B g ∣ kroneckerHom B f := map_dvd (kroneckerHom B) hdvd
    have hgK : kroneckerHom B g ≠ 0 := kroneckerHom_ne_zero B g (by omega) hg
    have hfK : kroneckerHom B f ≠ 0 := kroneckerHom_ne_zero B f (by omega) hf
    have huni := univariate_factor_coeff_bound hdvdK hgK hfK (e 0 + e 1 * B)
    have hdeg_fK : (kroneckerHom B f).natDegree ≤ D := kroneckerHom_natDegree_le B f
    have hmc_fK : maxCoeff1 (kroneckerHom B f) ≤ maxCoeff2 f :=
      kroneckerHom_maxCoeff1_le B f (by omega)
    calc ((kroneckerHom B g).coeff (e 0 + e 1 * B)).natAbs
        ≤ ((kroneckerHom B f).natDegree + 1) ^ 2 *
            (2 * (kroneckerHom B f).natDegree + 2) ^ (2 * (kroneckerHom B f).natDegree) *
            maxCoeff1 (kroneckerHom B f) := huni
      _ ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) ?_) hmc_fK
          calc (2 * (kroneckerHom B f).natDegree + 2) ^ (2 * (kroneckerHom B f).natDegree)
              ≤ (2 * D + 2) ^ (2 * (kroneckerHom B f).natDegree) :=
                Nat.pow_le_pow_left (by omega) _
            _ ≤ (2 * D + 2) ^ (2 * D) :=
                Nat.pow_le_pow_right (by omega) (by omega)
  · rw [MvPolynomial.mem_support_iff, not_not] at he; simp [he]

/-! ### 3. Irreducible Factor Extraction (`ℤ[X, Y]` → `ℚ[X, Y]`) -/

/-- Base-change of `f ∈ ℤ[X, Y]` to `ℚ[X, Y]`. -/
def toQ (f : IntBivPoly) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) f

/-- Regard a bivariate polynomial as a polynomial in X with coefficients in R[Y]. -/
def asTower (R : Type) [CommRing R] : MvPolynomial (Fin 2) R ≃ₐ[R] R[X][X] :=
  (MvPolynomial.finSuccEquiv R 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)))

def bivEquivZ : IntBivPoly ≃ₐ[ℤ] ℤ[X][X] := asTower ℤ

def bivEquivQ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] ℚ[X][X] := asTower ℚ

theorem tower_coeff {R : Type} [CommRing R] (p : MvPolynomial (Fin 2) R) (i j : ℕ) :
    ((asTower R p).coeff i).coeff j = p.coeff (monomialExp i j) := by
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  change (((MvPolynomial.finSuccEquiv R 1 p).map e.toRingHom).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv R (Fin 1)) _).coeff _ = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  congr 1
  ext k
  refine Fin.cases ?_ (fun u => ?_) k
  · simp [monomialExp]
  · rw [Finsupp.cons_succ, Subsingleton.elim u 0]
    simp [monomialExp, show (default : Fin 1) = 0 from rfl]

lemma bivEquivQ_toQ (f : IntBivPoly) :
    bivEquivQ (toQ f) = (bivEquivZ f).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
  ext i j
  unfold bivEquivQ bivEquivZ toQ
  rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
    tower_coeff, tower_coeff, MvPolynomial.coeff_map]

/-- If `g : IntBivPoly` is irreducible in `ℤ[X, Y]` and `1 ≤ g.totalDegree`, then `toQ g` is
irreducible in `ℚ[X, Y]`. -/
theorem irreducible_toQ_of_irreducible {g : IntBivPoly} (hirr : Irreducible g)
    (hdeg : 1 ≤ g.totalDegree) : Irreducible (toQ g) := by
  refine (MulEquiv.irreducible_iff bivEquivQ.toMulEquiv).mp ?_
  change Irreducible (bivEquivQ (toQ g))
  rw [bivEquivQ_toQ]
  have hirrZ : Irreducible (bivEquivZ g) := (MulEquiv.irreducible_iff bivEquivZ.toMulEquiv).mpr hirr
  by_cases hx : (bivEquivZ g).natDegree = 0
  · set p : ℤ[X] := (bivEquivZ g).coeff 0
    have hEq : bivEquivZ g = Polynomial.C p := Polynomial.eq_C_of_natDegree_eq_zero hx
    rw [hEq] at hirrZ ⊢
    rw [Polynomial.map_C, Polynomial.coe_mapRingHom]
    have hp_irr : Irreducible p := by
      refine ⟨fun hu => hirrZ.not_isUnit (hu.map Polynomial.C), fun a b hab => ?_⟩
      have h1 : Polynomial.C p = Polynomial.C a * Polynomial.C b := by rw [hab, map_mul]
      rcases hirrZ.isUnit_or_isUnit h1 with ha | hb
      · left; exact Polynomial.isUnit_C.mp ha
      · right; exact Polynomial.isUnit_C.mp hb
    have hp_deg : p.natDegree ≠ 0 := by
      intro hp0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
      have hgC : g = MvPolynomial.C (p.coeff 0) := by
        apply bivEquivZ.injective
        rw [hEq, hpC]; simpa using (bivEquivZ.commutes (p.coeff 0)).symm
      rw [hgC, MvPolynomial.totalDegree_C] at hdeg
      omega
    have hp_prim : p.IsPrimitive := hp_irr.isPrimitive hp_deg
    have hpQ_irr : Irreducible (p.map (Int.castRingHom ℚ)) :=
      (hp_prim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hp_irr
    refine ⟨fun hu => hpQ_irr.not_isUnit (Polynomial.isUnit_C.mp hu), fun a b hab => ?_⟩
    have hdeg_ab : (a * b).natDegree = 0 := by rw [← hab, Polynomial.natDegree_C]
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ Polynomial.C_ne_zero.mpr hpQ_irr.ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ Polynomial.C_ne_zero.mpr hpQ_irr.ne_zero)
    rw [Polynomial.natDegree_mul ha0 hb0] at hdeg_ab
    have ha_eq : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hb_eq : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    rw [ha_eq, hb_eq, ← map_mul] at hab
    have hcoeff := Polynomial.C_injective hab
    rcases hpQ_irr.isUnit_or_isUnit hcoeff with hu | hu
    · left; rw [ha_eq]; exact hu.map Polynomial.C
    · right; rw [hb_eq]; exact hu.map Polynomial.C
  · set G := bivEquivZ g
    have hmap_inj : Function.Injective (Polynomial.mapRingHom (Int.castRingHom ℚ)) :=
      Polynomial.map_injective _ Int.cast_injective
    have hGQ_deg : (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 : (G.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro A B hAB
      have hclear : ∀ P : ℚ[X][X], ∃ (c : ℤ) (P₀ : ℤ[X][X]), 0 < c ∧
          P₀.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) =
            Polynomial.C (Polynomial.C (c : ℚ)) * P := by
        intro P
        classical
        set dens : Finset ℕ := P.support.biUnion fun i => (P.coeff i).support.image fun j => ((P.coeff i).coeff j).den
        set c : ℤ := ((∏ d ∈ dens, d : ℕ) : ℤ)
        have hc_pos : 0 < c := by
          dsimp only [c]
          exact_mod_cast Finset.prod_pos fun d hd => by
            rw [Finset.mem_biUnion] at hd
            obtain ⟨i, _, hi⟩ := hd
            rw [Finset.mem_image] at hi
            obtain ⟨j, _, rfl⟩ := hi
            exact Rat.den_pos _
        have hdvd : ∀ i j, (((P.coeff i).coeff j).den : ℤ) ∣ c := by
          intro i j
          by_cases hi : i ∈ P.support
          · by_cases hj : j ∈ (P.coeff i).support
            · have hmem : ((P.coeff i).coeff j).den ∈ dens :=
                Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
              dsimp only [c]
              exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hmem)
            · rw [Polynomial.mem_support_iff, not_not] at hj; rw [hj]; exact one_dvd c
          · rw [Polynomial.mem_support_iff, not_not] at hi; rw [hi, Polynomial.coeff_zero]; exact one_dvd c
        have hrat_int : ∀ i j, ∃ z : ℤ, (z : ℚ) = (c : ℚ) * (P.coeff i).coeff j := by
          intro i j
          set q := (P.coeff i).coeff j
          obtain ⟨k, hk⟩ := hdvd i j
          refine ⟨k * q.num, ?_⟩
          have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos q).ne'
          have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
          have hkQ : (c : ℚ) = (q.den : ℚ) * (k : ℚ) := by exact_mod_cast hk
          calc ((k * q.num : ℤ) : ℚ)
              = (k : ℚ) * (q.num : ℚ) := by push_cast; rfl
            _ = ((q.den : ℚ) * (k : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by field_simp
            _ = (c : ℚ) * q := by rw [← hkQ, ← hq]
        choose z hz using hrat_int
        set P₀ : ℤ[X][X] := ∑ i ∈ P.support,
          Polynomial.monomial i (∑ j ∈ (P.coeff i).support, Polynomial.monomial j (z i j))
        refine ⟨c, P₀, hc_pos, ?_⟩
        ext i j
        rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
        dsimp only [P₀]
        rw [Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff]
        by_cases hi : i ∈ P.support
        · rw [Finset.sum_eq_single i]
          · rw [Polynomial.coeff_monomial, if_pos rfl, Polynomial.finset_sum_coeff]
            by_cases hj : j ∈ (P.coeff i).support
            · rw [Finset.sum_eq_single j]
              · rw [Polynomial.coeff_monomial, if_pos rfl]; exact hz i j
              · intro j' _ hne; rw [Polynomial.coeff_monomial, if_neg hne]
              · intro hnot; exact absurd hj hnot
            · rw [Polynomial.mem_support_iff, not_not] at hj
              rw [hj, mul_zero, map_sum]
              apply Finset.sum_eq_zero; intro j' hj'
              rw [Polynomial.coeff_monomial, if_neg (by intro h; subst h; exact (Polynomial.mem_support_iff.mp hj') hj), map_zero]
          · intro i' _ hne; rw [Polynomial.coeff_monomial, if_neg hne, Polynomial.coeff_zero]
          · intro hnot; exact absurd hi hnot
        · rw [Polynomial.mem_support_iff, not_not] at hi
          rw [hi, Polynomial.coeff_zero, mul_zero, map_sum]
          apply Finset.sum_eq_zero; intro i' hi'
          rw [Polynomial.coeff_monomial, if_neg (by intro h; subst h; exact (Polynomial.mem_support_iff.mp hi') hi),
            Polynomial.coeff_zero, map_zero]
      obtain ⟨cA, A₀, hcA, hA₀⟩ := hclear A
      obtain ⟨cB, B₀, hcB, hB₀⟩ := hclear B
      have hmulZ : Polynomial.C (Polynomial.C (cA * cB)) * G = A₀ * B₀ := by
        apply Polynomial.map_injective _ hmap_inj
        rw [Polynomial.map_mul, Polynomial.map_mul, hA₀, hB₀, hAB]
        rw [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
        simp only [Int.coe_castRingHom, Int.cast_mul, map_mul]
        ring
      have hG_prime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirrZ
      have hG_dvd : G ∣ A₀ * B₀ := ⟨Polynomial.C (Polynomial.C (cA * cB)), by rw [← hmulZ, mul_comm]⟩
      rcases hG_prime.dvd_or_dvd hG_dvd with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
      · have hQB : Polynomial.C (Polynomial.C (cA * cB)) = Q * B₀ := by
          have h1 : G * Polynomial.C (Polynomial.C (cA * cB)) = G * (Q * B₀) := by
            rw [mul_comm, hmulZ, hQ, mul_assoc]
          exact mul_left_cancel₀ hirrZ.ne_zero h1
        have hB_unit : IsUnit B := by
          have hB₀_map := congrArg (Polynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) hQB
          rw [Polynomial.map_mul, hB₀, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C] at hB₀_map
          simp only [Int.coe_castRingHom] at hB₀_map
          have hc_ne : ((cA * cB : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (ne_of_gt hcA) (ne_of_gt hcB)
          have hunitC : IsUnit (Polynomial.C (Polynomial.C ((cA * cB : ℤ) : ℚ))) :=
            ((isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C).map Polynomial.C
          rw [hB₀_map] at hunitC
          exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hunitC)
        exact Or.inr hB_unit
      · have hQA : Polynomial.C (Polynomial.C (cA * cB)) = A₀ * Q := by
          have h1 : G * Polynomial.C (Polynomial.C (cA * cB)) = G * (A₀ * Q) := by
            rw [mul_comm, hmulZ, hQ]; ring
          exact mul_left_cancel₀ hirrZ.ne_zero h1
        have hA_unit : IsUnit A := by
          have hA₀_map := congrArg (Polynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ))) hQA
          rw [Polynomial.map_mul, hA₀, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C] at hA₀_map
          simp only [Int.coe_castRingHom] at hA₀_map
          have hc_ne : ((cA * cB : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (ne_of_gt hcA) (ne_of_gt hcB)
          have hunitC : IsUnit (Polynomial.C (Polynomial.C ((cA * cB : ℤ) : ℚ))) :=
            ((isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C).map Polynomial.C
          rw [hA₀_map] at hunitC
          exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hunitC)
        exact Or.inl hA_unit

/-- Factor any nonzero `f : IntBivPoly` into a finite multiset of irreducible factors in `ℤ[X, Y]`. -/
private lemma exists_irred_factor_of_eval_zero {f : IntBivPoly} (hf : f ≠ 0) :
    ∃ S : Multiset IntBivPoly,
      (∀ g ∈ S, Irreducible g ∧ g ∣ f) ∧
      ∀ x y : ℤ, evalInt f x y = 0 → ∃ g ∈ S, 1 ≤ g.totalDegree ∧ evalInt g x y = 0 := by
  have hfZ : bivEquivZ f ≠ 0 := by intro h0; exact hf (bivEquivZ.injective (by rw [h0, map_zero]))
  obtain ⟨SZ, hSZirr, hassocZ⟩ := UniqueFactorizationMonoid.exists_prime_factors (bivEquivZ f) hfZ
  obtain ⟨uZ, huZ⟩ := hassocZ
  set S : Multiset IntBivPoly := SZ.map bivEquivZ.symm
  set u : IntBivPolyˣ := Units.map bivEquivZ.symm.toMonoidHom uZ
  have hu : S.prod * (u : IntBivPoly) = f := by
    have h1 := congrArg bivEquivZ.symm huZ
    rw [map_mul, map_multiset_prod, AlgEquiv.symm_apply_apply] at h1
    exact h1
  have hSirr : ∀ g ∈ S, Irreducible g := by
    intro g hg
    rw [Multiset.mem_map] at hg
    obtain ⟨gZ, hgZ, rfl⟩ := hg
    exact (MulEquiv.irreducible_iff bivEquivZ.symm.toMulEquiv).mpr (hSZirr gZ hgZ).irreducible
  refine ⟨S, fun g hg => ⟨hSirr g hg, ?_⟩, ?_⟩
  · have h1 : g ∣ S.prod := Multiset.dvd_prod hg
    rw [← hu]
    exact dvd_mul_of_dvd_left h1 (u : IntBivPoly)
  · intro x y hxy
    have hprod : evalInt (S.prod * (u : IntBivPoly)) x y = 0 := by rw [hu]; exact hxy
    unfold evalInt at hprod
    rw [map_mul] at hprod
    have hu_ne : MvPolynomial.eval ![x, y] (u : IntBivPoly) ≠ 0 := by
      have hu_unit : IsUnit (MvPolynomial.eval ![x, y] (u : IntBivPoly)) := u.isUnit.map _
      exact hu_unit.ne_zero
    have hSp : MvPolynomial.eval ![x, y] S.prod = 0 := (mul_eq_zero.mp hprod).resolve_right hu_ne
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hSp
    rw [Multiset.mem_map] at hSp
    obtain ⟨g, hgS, hgeval⟩ := hSp
    have hg_deg : 1 ≤ g.totalDegree := by
      by_contra h0
      have hdeg0 : g.totalDegree = 0 := by omega
      have hgC : g = MvPolynomial.C (g.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      rw [hgC, MvPolynomial.eval_C] at hgeval
      rw [hgC, hgeval, map_zero] at hgS
      exact (hSirr 0 hgS).ne_zero rfl
    exact ⟨g, hgS, hg_deg, hgeval⟩

/-- Every nonzero `f : IntBivPoly` with an integer zero has a divisor `g ∣ f` that is
irreducible over `ℚ`, has `1 ≤ g.totalDegree ≤ f.totalDegree`, has an integer zero,
and satisfies the bivariate factor height bound. -/
theorem exists_irred_factor_of_hasIntZero {f : IntBivPoly} (hf : f ≠ 0) (h0 : HasIntZero f) :
    ∃ g : IntBivPoly,
      g ∣ f ∧ Irreducible (toQ g) ∧ 1 ≤ g.totalDegree ∧ g.totalDegree ≤ f.totalDegree ∧
      HasIntZero g ∧
      ∀ e : Fin 2 →₀ ℕ,
        let D := f.totalDegree * (f.totalDegree + 2)
        (g.coeff e).natAbs ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f := by
  obtain ⟨S, hS, hzeros⟩ := exists_irred_factor_of_eval_zero hf
  obtain ⟨⟨x, y⟩, hxy⟩ := h0
  obtain ⟨g, hgS, hdeg, hgeval⟩ := hzeros x y hxy
  have ⟨hgirr, hgdvd⟩ := hS g hgS
  exact ⟨g, hgdvd, irreducible_toQ_of_irreducible hgirr hdeg, hdeg,
    totalDegree_le_of_dvd hgdvd hf, ⟨(x, y), hgeval⟩, bivariate_factor_coeff_bound hgdvd hf⟩

/-- Every nonzero `f : IntBivPoly` with infinitely many integer zeros has a divisor `g ∣ f`
that is irreducible over `ℚ`, has `1 ≤ g.totalDegree ≤ f.totalDegree`, has infinitely many
integer zeros, and satisfies the bivariate factor height bound. -/
theorem exists_irred_factor_of_infinite {f : IntBivPoly} (hf : f ≠ 0)
    (hinf : HasInfinitelyManyIntZeros f) :
    ∃ g : IntBivPoly,
      g ∣ f ∧ Irreducible (toQ g) ∧ 1 ≤ g.totalDegree ∧ g.totalDegree ≤ f.totalDegree ∧
      HasInfinitelyManyIntZeros g ∧
      ∀ e : Fin 2 →₀ ℕ,
        let D := f.totalDegree * (f.totalDegree + 2)
        (g.coeff e).natAbs ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f := by
  classical
  obtain ⟨S, hS, hzeros⟩ := exists_irred_factor_of_eval_zero hf
  set T : Finset IntBivPoly := S.toFinset.filter (fun g => 1 ≤ g.totalDegree)
  have hsub : IntZeros f ⊆ ⋃ g ∈ T, IntZeros g := by
    intro p hp
    obtain ⟨g, hgS, hdeg, hgeval⟩ := hzeros p.1 p.2 hp
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hgS, hdeg⟩) hgeval
  have hinfU : (⋃ g ∈ T, IntZeros g).Infinite := hinf.mono hsub
  have hex : ∃ g ∈ T, (IntZeros g).Infinite := by
    by_contra h
    push Not at h
    exact hinfU (T.finite_toSet.biUnion fun g hg => h g hg)
  obtain ⟨g, hgT, hginf⟩ := hex
  have hgS : g ∈ S := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hgT).1
  have hdeg : 1 ≤ g.totalDegree := (Finset.mem_filter.mp hgT).2
  have ⟨hgirr, hgdvd⟩ := hS g hgS
  exact ⟨g, hgdvd, irreducible_toQ_of_irreducible hgirr hdeg, hdeg,
    totalDegree_le_of_dvd hgdvd hf, hginf, bivariate_factor_coeff_bound hgdvd hf⟩

end Smale5
