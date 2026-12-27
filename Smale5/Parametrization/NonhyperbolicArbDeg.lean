/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.BirationalPoleInvariance

/-! # Canonical denominators in arbitrary degree

The reduction of the denominator applies to homogeneous forms of any positive degree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial

private abbrev QbarA := AlgebraicNumbers
private abbrev QbarFunA := RatFunc AlgebraicNumbers

/-! ### 1. Uniform Arbitrary-Degree Factor Height Bound and `C²` Bounds -/

/-- Uniform height bound for linear/quadratic denominator factors of a homogeneous binary form
of arbitrary degree `N ≥ 1` and max-coefficient `H_C`. -/
def denomFactorHeightBoundArb (N H_C : ℕ) : ℕ :=
  denomFactorHeightBound N ((N + 1) * H_C ^ 2 + 1)

lemma denomFactorHeightBound_mono {m₁ m₂ H₁ H₂ : ℕ} (hm : m₁ ≤ m₂) (hH : H₁ ≤ H₂) :
    denomFactorHeightBound m₁ H₁ ≤ denomFactorHeightBound m₂ H₂ := by
  unfold denomFactorHeightBound
  have h1 : (2 * m₁ + 1) ^ 2 ≤ (2 * m₂ + 1) ^ 2 := by nlinarith
  have h2 : (4 * m₁ + 2) ^ (4 * m₁) ≤ (4 * m₂ + 2) ^ (4 * m₂) := by
    calc (4 * m₁ + 2) ^ (4 * m₁)
        ≤ (4 * m₂ + 2) ^ (4 * m₁) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4 * m₂ + 2) ^ (4 * m₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (2 * m₁ + 1) ^ 2 * (4 * m₁ + 2) ^ (4 * m₁) ≤
      (2 * m₂ + 1) ^ 2 * (4 * m₂ + 2) ^ (4 * m₂) := Nat.mul_le_mul h1 h2
  have hH' : max 1 H₁ ≤ max 1 H₂ := max_le_max le_rfl hH
  exact Nat.mul_le_mul h3 hH'

lemma denomFactorHeightBound_le_arb {e N H_C : ℕ} (he : e ≤ N) :
    denomFactorHeightBound e H_C ≤ denomFactorHeightBoundArb N H_C := by
  apply denomFactorHeightBound_mono he
  rcases Nat.eq_zero_or_pos H_C with rfl | hpos
  · omega
  · have hsq : H_C ≤ H_C ^ 2 := by nlinarith
    have hmul : H_C ^ 2 ≤ (N + 1) * H_C ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma evalQbar_mul (P Q : IntBivPoly) (x y : QbarA) :
    evalQbar (P * Q) x y = evalQbar P x y * evalQbar Q x y := by
  unfold evalQbar toAlgClosure
  simp [map_mul]

private lemma projRoots_sq (C : IntBivPoly) :
    projRoots (C * C) = projRoots C := by
  ext pt
  cases pt with
  | none =>
    change evalQbar (C * C) 1 0 = 0 ↔ evalQbar C 1 0 = 0
    rw [evalQbar_mul, mul_self_eq_zero]
  | some t =>
    change evalQbar (C * C) t 1 = 0 ↔ evalQbar C t 1 = 0
    rw [evalQbar_mul, mul_self_eq_zero]

private lemma dehomog_mul (P Q : IntBivPoly) :
    dehomog (P * Q) = dehomog P * dehomog Q := by
  unfold dehomog
  exact MvPolynomial.eval₂_mul _ _

private lemma maxCoeff1_mul_le_deg {p q : ℤ[X]} {N H : ℕ}
    (hpdeg : p.natDegree ≤ N) (hpH : maxCoeff1 p ≤ H) (hqH : maxCoeff1 q ≤ H) :
    maxCoeff1 (p * q) ≤ (N + 1) * H ^ 2 := by
  unfold maxCoeff1
  refine Finset.sup_le fun k _ => ?_
  rw [Polynomial.coeff_mul]
  have htri : (∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2).natAbs ≤
      ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1 * q.coeff x.2).natAbs := by
    induction Finset.antidiagonal k using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hsub : ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1 * q.coeff x.2).natAbs ≤
      ∑ i ∈ Finset.range (N + 1), H ^ 2 := by
    have hfilt : ∑ x ∈ Finset.antidiagonal k, (p.coeff x.1 * q.coeff x.2).natAbs =
        ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ N),
          (p.coeff x.1 * q.coeff x.2).natAbs := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx hnot
      rw [Finset.mem_filter] at hnot
      have hgt : N < x.1 := by
        have hle : ¬ x.1 ≤ N := fun h => hnot ⟨hx, h⟩
        omega
      have h0 : p.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hpdeg hgt)
      simp [h0]
    rw [hfilt]
    calc ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ N), (p.coeff x.1 * q.coeff x.2).natAbs
        ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ N), H ^ 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Int.natAbs_mul, sq]
          exact Nat.mul_le_mul (le_trans (natAbs_coeff_le_maxCoeff1 p x.1) hpH)
            (le_trans (natAbs_coeff_le_maxCoeff1 q x.2) hqH)
      _ ≤ ∑ i ∈ Finset.range (N + 1), H ^ 2 := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul]
          refine Nat.mul_le_mul_right (H ^ 2) ?_
          have hinj : Set.InjOn Prod.fst (((Finset.antidiagonal k).filter (fun x => x.1 ≤ N) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at ha hb
            exact Prod.ext hab (by omega)
          have himg : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ N)).image Prod.fst ⊆
              Finset.range (N + 1) := by
            intro i hi
            rcases Finset.mem_image.mp hi with ⟨x, hx, rfl⟩
            rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr (by omega)
          calc ((Finset.antidiagonal k).filter (fun x => x.1 ≤ N)).card
              = (((Finset.antidiagonal k).filter (fun x => x.1 ≤ N)).image Prod.fst).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (N + 1)).card := Finset.card_le_card himg
            _ = N + 1 := Finset.card_range (N + 1)
  simpa [Finset.sum_const, Finset.card_range] using le_trans htri hsub

private lemma maxCoeff2_sq_le {C : IntBivPoly} {N H_C : ℕ}
    (hC : C.IsHomogeneous N) (hHC : maxCoeff2 C ≤ H_C) :
    maxCoeff2 (C * C) ≤ (N + 1) * H_C ^ 2 := by
  have hC2 : (C * C).IsHomogeneous (2 * N) := by
    have h := hC.mul hC
    rwa [show N + N = 2 * N by omega] at h
  have hrec := homogUniv_dehomog hC2
  rw [← hrec]
  refine le_trans (maxCoeff2_homogUniv_le (dehomog (C * C)) (2 * N)) ?_
  rw [dehomog_mul]
  exact maxCoeff1_mul_le_deg (dehomog_natDegree_le hC)
    (le_trans (maxCoeff1_dehomog_le hC) hHC)
    (le_trans (maxCoeff1_dehomog_le hC) hHC)

/-! ### 2. Parity of Irreducible Multiplicity in a Square and Square-Root Extraction -/

private lemma even_of_sq_eq_C_mul_irred_pow_mul {p q r : ℚ[X]} {c : ℚ} {k : ℕ}
    (hc : c ≠ 0) (hq : Irreducible q) (hndvd : ¬ q ∣ r)
    (heq : p ^ 2 = Polynomial.C c * q ^ k * r) :
    Even k := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    match k with
    | 0 => exact ⟨0, rfl⟩
    | 1 =>
      exfalso
      have hqp2 : q ∣ p ^ 2 := by
        rw [heq, pow_one]
        exact ⟨Polynomial.C c * r, by ring⟩
      have hqp : q ∣ p := hq.prime.dvd_of_dvd_pow hqp2
      rcases hqp with ⟨p', rfl⟩
      have hqne : q ≠ 0 := hq.ne_zero
      have hq2 : q * (q * p' ^ 2) = q * (Polynomial.C c * r) := by
        calc q * (q * p' ^ 2) = (q * p') ^ 2 := by ring
          _ = Polynomial.C c * q ^ 1 * r := heq
          _ = q * (Polynomial.C c * r) := by ring
      have hcancel : q * p' ^ 2 = Polynomial.C c * r := mul_left_cancel₀ hqne hq2
      have hqcr : q ∣ Polynomial.C c * r := ⟨p' ^ 2, hcancel.symm⟩
      rcases hq.prime.dvd_or_dvd hqcr with hqc | hqr
      · have hunit : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
        exact hq.not_isUnit (isUnit_of_dvd_unit hqc hunit)
      · exact hndvd hqr
    | k' + 2 =>
      have hqp2 : q ∣ p ^ 2 := by
        rw [heq, pow_succ, pow_succ]
        exact ⟨Polynomial.C c * q ^ k' * q * r, by ring⟩
      have hqp : q ∣ p := hq.prime.dvd_of_dvd_pow hqp2
      rcases hqp with ⟨p', rfl⟩
      have hq2ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne_zero
      have heq' : q ^ 2 * p' ^ 2 = q ^ 2 * (Polynomial.C c * q ^ k' * r) := by
        calc q ^ 2 * p' ^ 2 = (q * p') ^ 2 := by ring
          _ = Polynomial.C c * q ^ (k' + 2) * r := heq
          _ = q ^ 2 * (Polynomial.C c * q ^ k' * r) := by ring
      have hp' : p' ^ 2 = Polynomial.C c * q ^ k' * r := mul_left_cancel₀ hq2ne heq'
      have hk' : Even k' := ih k' (by omega) hp'
      rcases hk' with ⟨m, rfl⟩
      exact ⟨m + 1, by omega⟩

private lemma irreducible_quad_rat {α β γ : ℤ} (hα : α ≠ 0)
    (hnonsq : ¬ IsSquare (β ^ 2 - 4 * α * γ)) :
    Irreducible (Polynomial.C (α : ℚ) * X ^ 2 + Polynomial.C (β : ℚ) * X + Polynomial.C (γ : ℚ)) := by
  set q : ℚ[X] := Polynomial.C (α : ℚ) * X ^ 2 + Polynomial.C (β : ℚ) * X + Polynomial.C (γ : ℚ)
  have hαQ : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα
  have hdeg2 : q.natDegree = 2 := by
    dsimp only [q]; compute_degree!
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg2; omega
  have hno_root : ∀ r : ℚ, q.eval r ≠ 0 := by
    intro r hr
    have hcomp : (2 * (α : ℚ) * r + (β : ℚ)) ^ 2 = ((β ^ 2 - 4 * α * γ : ℤ) : ℚ) := by
      have hr' : (α : ℚ) * r ^ 2 + (β : ℚ) * r + (γ : ℚ) = 0 := by
        simpa [q] using hr
      push_cast
      linear_combination 4 * (α : ℚ) * hr'
    set u : ℚ := 2 * (α : ℚ) * r + (β : ℚ)
    have hden_pos : (0 : ℤ) < (u.den : ℤ) := by exact_mod_cast u.den_pos
    have hrat_eq : (u.num : ℚ) ^ 2 = ((β ^ 2 - 4 * α * γ : ℤ) : ℚ) * (u.den : ℚ) ^ 2 := by
      have hu : u = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
      rw [hu, div_pow] at hcomp
      have hd0 : (u.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr u.den_nz)
      exact (div_eq_iff hd0).mp hcomp
    have hint_eq : u.num ^ 2 = (β ^ 2 - 4 * α * γ) * (u.den : ℤ) ^ 2 := by exact_mod_cast hrat_eq
    have hdvd_sq : (u.den : ℤ) ^ 2 ∣ u.num ^ 2 := ⟨β ^ 2 - 4 * α * γ, by linarith⟩
    have hcop : IsCoprime u.num (u.den : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact u.reduced
    have hdvd1 : (u.den : ℤ) ^ 2 ∣ 1 := by
      have hcop2 : IsCoprime (u.num ^ 2) ((u.den : ℤ) ^ 2) := (hcop.pow_left).pow_right
      exact hcop2.symm.dvd_of_dvd_mul_left (by simpa using hdvd_sq)
    have hden1 : u.den = 1 := by
      have hle : u.den ^ 2 ∣ 1 := by exact_mod_cast hdvd1
      have heq1 : u.den ^ 2 = 1 := Nat.eq_one_of_dvd_one hle
      nlinarith [u.den_pos]
    rw [hden1] at hint_eq
    simp only [Nat.cast_one, one_pow, mul_one] at hint_eq
    exact hnonsq ⟨u.num, by linarith⟩
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, zero_mul])
    have hb0 : b ≠ 0 := fun h0 => hq_ne (by rw [hab, h0, mul_zero])
    have hdeg_add : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro h0; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro h0; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlne : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have ha_eq : a = Polynomial.C (a.coeff 1) * X + Polynomial.C (a.coeff 0) := by
          ext i
          rcases i with _ | _ | i
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i + 2)]
        have hroot_a : a.eval (-(a.coeff 0) / a.coeff 1) = 0 := by
          rw [ha_eq]; simp; field_simp [hlne]; ring
        have hroot_q : q.eval (-(a.coeff 0) / a.coeff 1) = 0 := by
          rw [hab, Polynomial.eval_mul, hroot_a, zero_mul]
        exact hno_root _ hroot_q

private lemma irreducible_linear_rat {α β : ℤ} (hα : α ≠ 0) :
    Irreducible (Polynomial.C (α : ℚ) * X + Polynomial.C (β : ℚ)) := by
  have hαQ : (α : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα
  have hdeg : (Polynomial.C (α : ℚ) * X + Polynomial.C (β : ℚ)).natDegree = 1 := by
    compute_degree!
  exact Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega),
      hdeg]; rfl)

private lemma not_dvd_linear_rat_of_det_ne_zero {α₁ β₁ α₂ β₂ : ℤ}
    (hα₁ : α₁ ≠ 0) (hdet : α₁ * β₂ - α₂ * β₁ ≠ 0) :
    ¬ (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ∣
      (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) := by
  intro ⟨r, hr⟩
  have hα₁Q : (α₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hα₁
  have hev := congrArg (Polynomial.eval (-(β₁ : ℚ) / (α₁ : ℚ))) hr
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hev
  have hzero : (α₁ : ℚ) * (-(β₁ : ℚ) / (α₁ : ℚ)) + (β₁ : ℚ) = 0 := by field_simp [hα₁Q]; ring
  rw [hzero, zero_mul] at hev
  have hdetQ : ((α₁ * β₂ - α₂ * β₁ : ℤ) : ℚ) = 0 := by
    push_cast
    have hmul := congrArg (fun z => (α₁ : ℚ) * z) hev
    simp only [mul_zero] at hmul
    have hsimp : (α₁ : ℚ) * ((α₂ : ℚ) * (-(β₁ : ℚ) / (α₁ : ℚ)) + (β₂ : ℚ)) =
        (α₁ : ℚ) * (β₂ : ℚ) - (α₂ : ℚ) * (β₁ : ℚ) := by field_simp [hα₁Q]; ring
    linarith
  exact hdet (Int.cast_injective (α := ℚ) (by simpa using hdetQ))

private lemma exists_int_eval_ne_zero_of_ne_zero {p : ℤ[X]} (hp : p ≠ 0) :
    ∃ u : ℤ, p.eval u ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : Set.Infinite {u : ℤ | p.eval u = 0} :=
    Set.infinite_univ.mono (fun u _ => h u)
  have hfin : ({u : ℤ | p.eval u = 0} : Set ℤ).Finite := by
    have hsub : {u : ℤ | p.eval u = 0} ⊆ (p.roots.toFinset : Set ℤ) := by
      intro u _
      simp [Polynomial.mem_roots hp, Polynomial.IsRoot, h u]
    exact (p.roots.toFinset.finite_toSet).subset hsub
  exact hinf hfin

private lemma int_isSquare_of_mul_sq_eq_sq {a b c : ℤ} (hb : b ≠ 0) (heq : a ^ 2 = c * b ^ 2) :
    ∃ c₁ : ℤ, c₁ ^ 2 = c := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_sq : q ^ 2 = (c : ℚ) := by
    dsimp only [q]
    rw [div_pow]
    have hbQ : (b : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hb)
    rw [div_eq_iff hbQ]
    exact_mod_cast heq
  have hrat_eq : (q.num : ℚ) ^ 2 = (c : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq, div_pow] at hq_sq
    have hd0 : (q.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr q.den_nz)
    exact (div_eq_iff hd0).mp hq_sq
  have hint_eq : q.num ^ 2 = c * (q.den : ℤ) ^ 2 := by exact_mod_cast hrat_eq
  have hdvd_sq : (q.den : ℤ) ^ 2 ∣ q.num ^ 2 := ⟨c, by linarith⟩
  have hcop : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact q.reduced
  have hdvd1 : (q.den : ℤ) ^ 2 ∣ 1 := by
    have hcop2 : IsCoprime (q.num ^ 2) ((q.den : ℤ) ^ 2) := (hcop.pow_left).pow_right
    exact hcop2.symm.dvd_of_dvd_mul_left (by simpa using hdvd_sq)
  have hden1 : q.den = 1 := by
    have hle : q.den ^ 2 ∣ 1 := by exact_mod_cast hdvd1
    have heq1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_one hle
    nlinarith [q.den_pos]
  rw [hden1] at hint_eq
  simp only [Nat.cast_one, one_pow, mul_one] at hint_eq
  exact ⟨q.num, hint_eq⟩

private lemma homog_sq_root_extract {C F : IntBivPoly} {N H_C : ℕ} {c₀ : ℤ}
    (hC : C.IsHomogeneous N) (hF : F.IsHomogeneous N) (hC0 : C ≠ 0) (hHC : maxCoeff2 C ≤ H_C)
    (hsq : ∀ u v : ℤ, (evalInt C u v) ^ 2 = c₀ * (evalInt F u v) ^ 2) :
    ∃ c₁ : ℤ, c₁ ≠ 0 ∧ c₁.natAbs ≤ H_C ∧
      ∀ u v : ℤ, evalInt C u v = c₁ * evalInt F u v := by
  have hpC : dehomog C ≠ 0 := dehomog_ne_zero hC hC0
  obtain ⟨u₀, hu₀⟩ := exists_int_eval_ne_zero_of_ne_zero hpC
  have hC_u0 : evalInt C u₀ 1 ≠ 0 := by
    rwa [evalInt_eq_sum_dehomog hC u₀ 1, show ∑ i ∈ Finset.range (N + 1), (dehomog C).coeff i * u₀ ^ i * 1 ^ (N - i) =
      (dehomog C).eval u₀ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dehomog_natDegree_le hC))]
      exact Finset.sum_congr rfl fun i _ => by simp]
  have hsq0 := hsq u₀ 1
  have hF_u0 : evalInt F u₀ 1 ≠ 0 := by
    intro h0; rw [h0] at hsq0; simp at hsq0; exact hC_u0 hsq0
  obtain ⟨c₁, hc₁_sq⟩ := int_isSquare_of_mul_sq_eq_sq hF_u0 hsq0
  have hF0 : F ≠ 0 := fun h0 => hF_u0 (by rw [h0]; simp [evalInt])
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hc₁_sq
    rw [← hc₁_sq, zero_mul] at hsq0; exact hC_u0 (by simpa using hsq0)
  let P₁ : IntBivPoly := C - MvPolynomial.C c₁ * F
  let P₂ : IntBivPoly := C + MvPolynomial.C c₁ * F
  have hCF_hom : (MvPolynomial.C c₁ * F).IsHomogeneous N := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c₁).mul hF
  have hP₁_hom : P₁.IsHomogeneous N := hC.sub hCF_hom
  have hP₂_hom : P₂.IsHomogeneous N := hC.add hCF_hom
  have hprod_zero : dehomog P₁ * dehomog P₂ = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := exists_int_eval_ne_zero_of_ne_zero hne
    apply hu
    rw [Polynomial.eval_mul]
    have hev1 : (dehomog P₁).eval u = evalInt C u 1 - c₁ * evalInt F u 1 := by
      have h1 : evalInt P₁ u 1 = (dehomog P₁).eval u := by
        rw [evalInt_eq_sum_dehomog hP₁_hom u 1,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dehomog_natDegree_le hP₁_hom))]
        exact Finset.sum_congr rfl fun i _ => by simp
      rw [← h1]; simp [P₁, evalInt]
    have hev2 : (dehomog P₂).eval u = evalInt C u 1 + c₁ * evalInt F u 1 := by
      have h2 : evalInt P₂ u 1 = (dehomog P₂).eval u := by
        rw [evalInt_eq_sum_dehomog hP₂_hom u 1,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dehomog_natDegree_le hP₂_hom))]
        exact Finset.sum_congr rfl fun i _ => by simp
      rw [← h2]; simp [P₂, evalInt]
    rw [hev1, hev2]
    have hu_sq := hsq u 1
    rw [← hc₁_sq] at hu_sq
    linear_combination hu_sq
  have hbound : ∀ c : ℤ, C = MvPolynomial.C c * F → c.natAbs ≤ H_C := by
    intro c hCF
    have hpF : dehomog F ≠ 0 := dehomog_ne_zero hF hF0
    have hex : ∃ i, (dehomog F).coeff i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hpF; ext i; exact hall i
    rcases hex with ⟨i, hi⟩
    have hdehom_eq : dehomog C = Polynomial.C c * dehomog F := by
      rw [hCF, dehomog_mul]; congr 1; exact MvPolynomial.eval₂_C Polynomial.C ![X, 1] c
    have hcoeff : (dehomog C).coeff i = c * (dehomog F).coeff i := by
      rw [hdehom_eq, Polynomial.coeff_C_mul]
    have h1 : 1 ≤ ((dehomog F).coeff i).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi)
    calc c.natAbs
        ≤ c.natAbs * ((dehomog F).coeff i).natAbs := Nat.le_mul_of_pos_right _ h1
      _ = ((dehomog C).coeff i).natAbs := by rw [← Int.natAbs_mul, ← hcoeff]
      _ ≤ maxCoeff1 (dehomog C) := natAbs_coeff_le_maxCoeff1 (dehomog C) i
      _ ≤ maxCoeff2 C := maxCoeff1_dehomog_le hC
      _ ≤ H_C := hHC
  rcases mul_eq_zero.mp hprod_zero with h1 | h2
  · have hP₁0 : P₁ = 0 := by
      rw [← homogUniv_dehomog hP₁_hom, h1]; simp [homogUniv]
    have hCF : C = MvPolynomial.C c₁ * F := sub_eq_zero.mp hP₁0
    exact ⟨c₁, hc₁_ne, hbound c₁ hCF, fun u v => by rw [hCF]; simp [evalInt]⟩
  · have hP₂0 : P₂ = 0 := by
      rw [← homogUniv_dehomog hP₂_hom, h2]; simp [homogUniv]
    have hCF : C = MvPolynomial.C (-c₁) * F := by
      have : C = -(MvPolynomial.C c₁ * F) := eq_neg_of_add_eq_zero_left hP₂0
      rw [this, map_neg, neg_mul]
    exact ⟨-c₁, neg_ne_zero.mpr hc₁_ne, hbound (-c₁) hCF, fun u v => by rw [hCF]; simp [evalInt]⟩

private lemma linForm_isHomogeneous (α β : ℤ) :
    (MvPolynomial.C α * varX + MvPolynomial.C β * varY).IsHomogeneous 1 := by
  have h1 : (MvPolynomial.C α * varX).IsHomogeneous 1 := by
    have h := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
    simpa [varX] using h
  have h2 : (MvPolynomial.C β * varY).IsHomogeneous 1 := by
    have h := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [varY] using h
  exact h1.add h2

private lemma evalInt_linForm (α β u v : ℤ) :
    evalInt (MvPolynomial.C α * varX + MvPolynomial.C β * varY) u v = α * u + β * v := by
  simp [evalInt, varX, varY]

private lemma evalInt_pow_eq (P : IntBivPoly) (k : ℕ) (u v : ℤ) :
    evalInt (P ^ k) u v = (evalInt P u v) ^ k := by
  simp [evalInt]

private lemma evalInt_mul_eq (P Q : IntBivPoly) (u v : ℤ) :
    evalInt (P * Q) u v = evalInt P u v * evalInt Q u v := by
  simp [evalInt]

private lemma dehomog_eq_of_evalInt_eq {C : IntBivPoly} {N : ℕ} {q : ℤ[X]}
    (hC : C.IsHomogeneous N) (hq : ∀ u : ℤ, evalInt C u 1 = q.eval u) :
    dehomog C = q := by
  by_contra hne
  have hsub : dehomog C - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨u, hu⟩ := exists_int_eval_ne_zero_of_ne_zero hsub
  apply hu
  rw [Polynomial.eval_sub, ← hq u, evalInt_eq_sum_dehomog hC u 1,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dehomog_natDegree_le hC))]
  have hsum : ∑ i ∈ Finset.range (N + 1), (dehomog C).coeff i * u ^ i * 1 ^ (N - i) =
      ∑ i ∈ Finset.range (N + 1), (dehomog C).coeff i * u ^ i :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hsum, sub_self]

/-! ### 3. Arbitrary-Degree 3-Branch Denominator Factorization (`N ≥ 1`) -/

/-- **Arbitrary-Degree Homogeneous Binary Form 3-Branch Factorization (`N ≥ 1`)**:
Every nonzero homogeneous binary form `C ∈ ℤ[u, v]` of arbitrary degree `N ≥ 1` with
`maxCoeff2 C ≤ H_C` and `projRoots C ⊆ {pt₁, pt₂}` factors over `ℤ` into one of the three
canonical forms, with `|c₀| ≤ H_C` and all linear/quadratic coefficients bounded by
`L = denomFactorHeightBoundArb N H_C`. Note that Branch 3 (inert quadratic) only occurs
when `N = 2 * e` is even. -/
theorem denom_factor_of_projRoots_subset_pair_arbDeg {C : IntBivPoly} {N H_C : ℕ}
    (hN : 1 ≤ N) (hC : C.IsHomogeneous N) (hC0 : C ≠ 0) (hHC : maxCoeff2 C ≤ H_C)
    {pt₁ pt₂ : Option QbarA} (hroots : projRoots C ⊆ {pt₁, pt₂}) :
    let L := denomFactorHeightBoundArb N H_C
    (∃ c₀ α β : ℤ, c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧ α.natAbs ≤ L ∧ β.natAbs ≤ L ∧
      (α ≠ 0 ∨ β ≠ 0) ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α * u + β * v) ^ N)) ∨
    (∃ (a b : ℕ) (c₀ α₁ β₁ α₂ β₂ : ℤ), 1 ≤ a ∧ 1 ≤ b ∧ a + b = N ∧
      c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧
      α₁.natAbs ≤ L ∧ β₁.natAbs ≤ L ∧ α₂.natAbs ≤ L ∧ β₂.natAbs ≤ L ∧
      α₁ * β₂ - α₂ * β₁ ≠ 0 ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b)) ∨
    (∃ (e : ℕ) (c₀ α β γ : ℤ), 1 ≤ e ∧ N = 2 * e ∧
      c₀ ≠ 0 ∧ c₀.natAbs ≤ H_C ∧ α ≠ 0 ∧
      α.natAbs ≤ L ∧ β.natAbs ≤ L ∧ γ.natAbs ≤ L ∧
      ¬ IsSquare (β ^ 2 - 4 * α * γ) ∧
      (∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ e)) := by
  intro L
  by_cases heven : Even N
  · rcases heven with ⟨e, rfl⟩
    have he1 : 1 ≤ e := by omega
    have h2e : e + e = 2 * e := by omega
    rw [h2e] at hC ⊢
    have hLmono : denomFactorHeightBound e H_C ≤ L :=
      denomFactorHeightBound_le_arb (by omega : e ≤ e + e)
    rcases denom_factor_of_projRoots_subset_pair he1 hC hC0 hHC hroots with
      ⟨c₀, α, β, hc₀, hc₀_le, hα_le, hβ_le, hαβ, hC_eval⟩ |
      ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, hC_eval⟩ |
      ⟨c₀, α, β, γ, hc₀, hc₀_le, hα_ne, hα_le, hβ_le, hγ_le, hnot_sq, hC_eval⟩
    · left
      exact ⟨c₀, α, β, hc₀, hc₀_le, le_trans hα_le hLmono, le_trans hβ_le hLmono, hαβ, hC_eval⟩
    · right; left
      exact ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le,
        le_trans hα₁_le hLmono, le_trans hβ₁_le hLmono,
        le_trans hα₂_le hLmono, le_trans hβ₂_le hLmono, hdet, hC_eval⟩
    · right; right
      exact ⟨e, c₀, α, β, γ, he1, rfl, hc₀, hc₀_le, hα_ne,
        le_trans hα_le hLmono, le_trans hβ_le hLmono, le_trans hγ_le hLmono, hnot_sq, hC_eval⟩
  · -- Odd `N`: apply `denom_factor_of_projRoots_subset_pair` to `C * C` (degree `2 * N`).
    have hC2_hom : (C * C).IsHomogeneous (2 * N) := by
      have h := hC.mul hC; rwa [show N + N = 2 * N by omega] at h
    have hC2_ne : C * C ≠ 0 := mul_ne_zero hC0 hC0
    have hC2_HC : maxCoeff2 (C * C) ≤ (N + 1) * H_C ^ 2 + 1 :=
      le_trans (maxCoeff2_sq_le hC hHC) (Nat.le_succ _)
    have hC2_roots : projRoots (C * C) ⊆ {pt₁, pt₂} := by
      rw [projRoots_sq]; exact hroots
    rcases denom_factor_of_projRoots_subset_pair hN hC2_hom hC2_ne hC2_HC hC2_roots with
      ⟨c₀, α, β, hc₀, _, hα_le, hβ_le, hαβ, hC2_eval⟩ |
      ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, _, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, hC2_eval⟩ |
      ⟨c₀, α, β, γ, hc₀, _, hα_ne, _, _, _, hnot_sq, hC2_eval⟩
    · -- Branch 1 for `C * C`: `C² = c₀ * (α u + β v) ^ (2 * N)`.
      left
      let F : IntBivPoly := (MvPolynomial.C α * varX + MvPolynomial.C β * varY) ^ N
      have hF_hom : F.IsHomogeneous N := by
        have h := (linForm_isHomogeneous α β).pow N
        simpa [F] using h
      have hsq : ∀ u v : ℤ, (evalInt C u v) ^ 2 = c₀ * (evalInt F u v) ^ 2 := by
        intro u v
        have h := hC2_eval u v
        rw [evalInt_mul_eq] at h
        rw [sq, h]
        dsimp only [F]
        rw [evalInt_pow_eq, evalInt_linForm, ← pow_mul, mul_comm N 2]
      obtain ⟨c₁, hc₁_ne, hc₁_le, hC_eq⟩ := homog_sq_root_extract hC hF_hom hC0 hHC hsq
      refine ⟨c₁, α, β, hc₁_ne, hc₁_le, hα_le, hβ_le, hαβ, fun u v => ?_⟩
      have h := hC_eq u v
      dsimp only [F] at h
      rwa [evalInt_pow_eq, evalInt_linForm] at h
    · -- Branch 2 for `C * C`: `C² = c₀ * L₁^a * L₂^b` with `a + b = 2 * N` and `det ≠ 0`.
      -- First prove `Even a` and `Even b`.
      have hdehom_C2 : dehomog (C * C) =
          Polynomial.C c₀ * (Polynomial.C α₁ * X + Polynomial.C β₁) ^ a *
            (Polynomial.C α₂ * X + Polynomial.C β₂) ^ b := by
        apply dehomog_eq_of_evalInt_eq hC2_hom
        intro u
        have h := hC2_eval u 1
        simpa [mul_one] using h
      have hrat_eq : ((dehomog C).map (Int.castRingHom ℚ)) ^ 2 =
          Polynomial.C (c₀ : ℚ) * (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ^ a *
            (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) ^ b := by
        have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdehom_C2
        rw [dehomog_mul, Polynomial.map_mul, ← sq] at h
        simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_X] using h
      have hEven_a_and_b : Even a ∧ Even b := by
        by_cases hα₁ : α₁ ≠ 0
        · have hirr1 := irreducible_linear_rat (β := β₁) hα₁
          have hndvd2 : ¬ (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ∣
              (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) :=
            not_dvd_linear_rat_of_det_ne_zero hα₁ hdet
          have hndvd_pow : ¬ (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ∣
              (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) ^ b := fun hd =>
            hndvd2 (hirr1.prime.dvd_of_dvd_pow hd)
          have ha_even : Even a :=
            even_of_sq_eq_C_mul_irred_pow_mul (Int.cast_ne_zero.mpr hc₀) hirr1 hndvd_pow hrat_eq
          rcases ha_even with ⟨a', rfl⟩
          exact ⟨⟨a', rfl⟩, ⟨N - a', by omega⟩⟩
        · push Not at hα₁
          have hα₂ : α₂ ≠ 0 := by
            intro h0; apply hdet; rw [hα₁, h0]; ring
          have hirr2 := irreducible_linear_rat (β := β₂) hα₂
          have hdet_swap : α₂ * β₁ - α₁ * β₂ ≠ 0 := fun h0 => hdet (by linarith)
          have hndvd1 : ¬ (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) ∣
              (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) :=
            not_dvd_linear_rat_of_det_ne_zero hα₂ hdet_swap
          have hndvd_pow : ¬ (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) ∣
              (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ^ a := fun hd =>
            hndvd1 (hirr2.prime.dvd_of_dvd_pow hd)
          have hrat_eq' : ((dehomog C).map (Int.castRingHom ℚ)) ^ 2 =
              Polynomial.C (c₀ : ℚ) * (Polynomial.C (α₂ : ℚ) * X + Polynomial.C (β₂ : ℚ)) ^ b *
                (Polynomial.C (α₁ : ℚ) * X + Polynomial.C (β₁ : ℚ)) ^ a := by
            rw [hrat_eq]; ring
          have hb_even : Even b :=
            even_of_sq_eq_C_mul_irred_pow_mul (Int.cast_ne_zero.mpr hc₀) hirr2 hndvd_pow hrat_eq'
          rcases hb_even with ⟨b', rfl⟩
          exact ⟨⟨N - b', by omega⟩, ⟨b', rfl⟩⟩
      rcases hEven_a_and_b with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
      have ha'_pos : 1 ≤ a' := by omega
      have hb'_pos : 1 ≤ b' := by omega
      have hab' : a' + b' = N := by omega
      right; left
      let F : IntBivPoly :=
        (MvPolynomial.C α₁ * varX + MvPolynomial.C β₁ * varY) ^ a' *
        (MvPolynomial.C α₂ * varX + MvPolynomial.C β₂ * varY) ^ b'
      have hF_hom : F.IsHomogeneous N := by
        have h1 : ((MvPolynomial.C α₁ * varX + MvPolynomial.C β₁ * varY) ^ a').IsHomogeneous a' := by
          simpa using (linForm_isHomogeneous α₁ β₁).pow a'
        have h2 : ((MvPolynomial.C α₂ * varX + MvPolynomial.C β₂ * varY) ^ b').IsHomogeneous b' := by
          simpa using (linForm_isHomogeneous α₂ β₂).pow b'
        have h := h1.mul h2
        rwa [hab'] at h
      have hsq : ∀ u v : ℤ, (evalInt C u v) ^ 2 = c₀ * (evalInt F u v) ^ 2 := by
        intro u v
        have h := hC2_eval u v
        rw [evalInt_mul_eq] at h
        rw [sq, h, ha', hb']
        dsimp only [F]
        rw [evalInt_mul_eq, evalInt_pow_eq, evalInt_pow_eq, evalInt_linForm, evalInt_linForm]
        ring
      obtain ⟨c₁, hc₁_ne, hc₁_le, hC_eq⟩ := homog_sq_root_extract hC hF_hom hC0 hHC hsq
      refine ⟨a', b', c₁, α₁, β₁, α₂, β₂, ha'_pos, hb'_pos, hab', hc₁_ne, hc₁_le,
        hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, fun u v => ?_⟩
      have h := hC_eq u v
      dsimp only [F] at h
      rw [evalInt_mul_eq, evalInt_pow_eq, evalInt_pow_eq, evalInt_linForm, evalInt_linForm] at h
      linarith
    · -- Branch 3 for `C * C`: `C² = c₀ * (α u² + β u v + γ v²)^N` with `N` odd is impossible.
      exfalso
      have hdehom_C2 : dehomog (C * C) =
          Polynomial.C c₀ * (Polynomial.C α * X ^ 2 + Polynomial.C β * X + Polynomial.C γ) ^ N := by
        apply dehomog_eq_of_evalInt_eq hC2_hom
        intro u
        have h := hC2_eval u 1
        simpa [mul_one, one_pow] using h
      have hrat_eq : ((dehomog C).map (Int.castRingHom ℚ)) ^ 2 =
          Polynomial.C (c₀ : ℚ) *
            (Polynomial.C (α : ℚ) * X ^ 2 + Polynomial.C (β : ℚ) * X + Polynomial.C (γ : ℚ)) ^ N * 1 := by
        have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) hdehom_C2
        rw [dehomog_mul, Polynomial.map_mul, ← sq] at h
        simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
          Polynomial.map_C, Polynomial.map_X, mul_one] using h
      have hirr := irreducible_quad_rat hα_ne hnot_sq
      have hndvd1 : ¬ (Polynomial.C (α : ℚ) * X ^ 2 + Polynomial.C (β : ℚ) * X + Polynomial.C (γ : ℚ)) ∣ 1 :=
        fun hd => hirr.not_isUnit (isUnit_of_dvd_one hd)
      exact heven (even_of_sq_eq_C_mul_irred_pow_mul (Int.cast_ne_zero.mpr hc₀) hirr hndvd1 hrat_eq)

/-! ### 4. Arbitrary-Degree Step 4 → Step 5 (`CanonicalParam g`) with Coprime Lifting -/

/-- Uniform bit-size bound for `canonicalParam_of_step4_placesAtInf_le_two_surj_arbDeg`. -/
def canonicalParamBitSizeBoundArb (N H : ℕ) : ℕ :=
  5 * H.size + (7 * N + 4) * (denomFactorHeightBoundArb N H).size + 44 * N + 34

private lemma canonicalParam_of_quadForm_ABC_arb {g A B C : IntBivPoly} {e : ℕ}
    (he : 1 ≤ e) (hA : A.IsHomogeneous (2 * e)) (hB : B.IsHomogeneous (2 * e))
    (hC : C.IsHomogeneous (2 * e))
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β γ : ℤ} (hc₀ : c₀ ≠ 0) (hα : α ≠ 0) (hnonsq : ¬ IsSquare (β ^ 2 - 4 * α * γ))
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α * u ^ 2 + β * u * v + γ * v ^ 2) ^ e)
    (hnoBase :
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) A) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0) ∨
      (quadEvenSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0 ∨
       quadOddSum (linSubst 1 (-β) 0 (2 * α) B) (2 * e) (β ^ 2 - 4 * α * γ) ≠ 0))
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2 ≠ 0 ∧
      α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2 ≠ 0 ∧
      (evalInt A u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt A u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e ∨
       evalInt B u₁ v₁ * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) ^ e ≠
         evalInt B u₂ v₂ * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) ^ e)) :
    let cp := canonicalParam_of_quadForm he hA hB hC hon hc₀ hα hnonsq hC_eq hnoBase hnonconst
    cp.A = linSubst 1 (-β) 0 (2 * α) A ∧
    cp.B = linSubst 1 (-β) 0 (2 * α) B ∧
    cp.C = linSubst 1 (-β) 0 (2 * α) C := by
  dsimp only [canonicalParam_of_quadForm]
  by_cases hD : β ^ 2 - 4 * α * γ < 0
  · simp only [hD, ↓reduceDIte, and_self]
  · simp only [hD, ↓reduceDIte, and_self]

/-- **Arbitrary-Degree Surjectivity-Preserving Step 4 → Step 5 (`CanonicalParam g`) Theorem**:
For any degree `N ≥ 1`, given base-point-free homogeneous binary forms `(A, B, C)` of degree `N`
on `g = 0` with `maxCoeff2 ≤ H`, nonconstant `(A/C, B/C)`, and at most `2` places at infinity,
constructs `p : CanonicalParam g` with explicit polynomial bit-size bound
`canonicalParamBitSizeBoundArb N H` and coprime preimage lifting on all integer evaluations
where `evalInt C u v ≠ 0`. -/
theorem canonicalParam_of_step4_placesAtInf_le_two_surj_arbDeg
    {g A B C : IntBivPoly} {N H : ℕ}
    (hN : 1 ≤ N)
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC0 : C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    (hcop : ∀ pt ∈ projRoots C, pt ∉ projRoots A ∨ pt ∉ projRoots B)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ, evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁))
    (hpoles :
      let x : QbarFunA := toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)
      let y : QbarFunA := toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)
      { v : CurvePlace QbarFunA | 1 < v.1 x ∨ 1 < v.1 y }.encard ≤ 2) :
    ∃ p : CanonicalParam g,
      p.bitSize ≤ canonicalParamBitSizeBoundArb N H ∧
      (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt p.C u' v' ≠ 0 ∧
          evalInt p.C u' v' ∣ evalInt p.A u' v' ∧
          evalInt p.C u' v' ∣ evalInt p.B u' v' ∧
          evalInt p.A u' v' / evalInt p.C u' v' = evalInt A u v / evalInt C u v ∧
          evalInt p.B u' v' / evalInt p.C u' v' = evalInt B u v / evalInt C u v) := by
  have hproj_le : (projRoots C).encard ≤ 2 :=
    le_trans (projRoots_encard_le_placesAtInf hA hB hC hC0 hcop) hpoles
  obtain ⟨pt₁, pt₂, hsub⟩ := exists_subset_pair_of_encard_le_two hproj_le
  have hfac := denom_factor_of_projRoots_subset_pair_arbDeg hN hC hC0 hCH hsub
  have eval_lin_ne : ∀ (P : IntBivPoly), P.IsHomogeneous N →
      ∀ (α β : ℤ), (α ≠ 0 ∨ β ≠ 0) →
      (if α = 0 then (none : Option QbarA) else some (-(β : QbarA) / (α : QbarA))) ∉ projRoots P →
      evalInt P β (-α) ≠ 0 := by
    intro P hP α β hαβ hnot h0
    apply hnot
    by_cases hα : α = 0
    · subst hα
      rw [ite_eq_left rfl]
      change evalQbar P 1 0 = 0
      have hβ : β ≠ 0 := hαβ.resolve_left (fun h => h rfl)
      have h1 : evalQbar P (β : QbarA) 0 = 0 := by
        simp only [neg_zero] at h0
        rw [show (0 : QbarA) = ((0 : ℤ) : QbarA) from Int.cast_zero.symm, evalQbar_int_eq, h0, Int.cast_zero]
      have h2 := evalQbar_smul_of_isHomogeneous hP (β : QbarA) 1 0
      simp only [mul_one, mul_zero] at h2
      rw [h1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero N (Int.cast_ne_zero.mpr hβ))
    · rw [ite_eq_right hα]
      change evalQbar P (-(β : QbarA) / (α : QbarA)) 1 = 0
      have h1 : evalQbar P (β : QbarA) (-(α : QbarA)) = 0 := by
        rw [show -(α : QbarA) = ((-α : ℤ) : QbarA) from (Int.cast_neg α).symm, evalQbar_int_eq, h0, Int.cast_zero]
      have h2 := evalQbar_smul_of_isHomogeneous hP (-(α : QbarA)) (-(β : QbarA) / (α : QbarA)) 1
      have hαQ : (α : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hα
      have hsimp : (-(α : QbarA)) * (-(β : QbarA) / (α : QbarA)) = (β : QbarA) := by field_simp [hαQ]
      rw [hsimp, mul_one, h1] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (pow_ne_zero N (neg_ne_zero.mpr hαQ))
  have eval_lin_neg_ne : ∀ (P : IntBivPoly), P.IsHomogeneous N →
      ∀ (α β : ℤ), (α ≠ 0 ∨ β ≠ 0) →
      (if α = 0 then (none : Option QbarA) else some (-(β : QbarA) / (α : QbarA))) ∉ projRoots P →
      evalInt P (-β) α ≠ 0 := by
    intro P hP α β hαβ hnot h0
    apply eval_lin_ne P hP α β hαβ hnot
    apply Int.cast_injective (α := QbarA)
    rw [← evalQbar_int_eq, show (β : QbarA) = (-1 : QbarA) * (-(β : QbarA)) by ring,
      show ((-α : ℤ) : QbarA) = (-1 : QbarA) * (α : QbarA) by push_cast; ring,
      evalQbar_smul_of_isHomogeneous hP (-1) (-(β : QbarA)) (α : QbarA)]
    have h2 : evalQbar P (-(β : QbarA)) (α : QbarA) = 0 := by
      rw [show -(β : QbarA) = ((-β : ℤ) : QbarA) from (Int.cast_neg β).symm, evalQbar_int_eq, h0, Int.cast_zero]
    rw [h2, mul_zero, Int.cast_zero]
  rcases hfac with
    ⟨c₀, α, β, hc₀, hc₀_le, hα_le, hβ_le, hαβ, hC_eval⟩ |
    ⟨a, b, c₀, α₁, β₁, α₂, β₂, ha, hb, hab, hc₀, hc₀_le, hα₁_le, hβ₁_le, hα₂_le, hβ₂_le, hdet, hC_eval⟩ |
    ⟨e, c₀, α, β, γ, he, hN_eq, hc₀, hc₀_le, hα_ne, hα_le, hβ_le, hγ_le, hnot_sq, hC_eval⟩
  · -- Branch 1: `C(u, v) = c₀ * (α u + β v) ^ N`
    let pt : Option QbarA := if α = 0 then none else some (-(β : QbarA) / (α : QbarA))
    have hpt_in : pt ∈ projRoots C := by
      by_cases hα : α = 0
      · subst hα
        simp only [pt, ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : N ≠ 0)] at h
        rw [show (1 : QbarA) = ((1 : ℤ) : QbarA) from Int.cast_one.symm,
          show (0 : QbarA) = ((0 : ℤ) : QbarA) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt, hα, ↓reduceIte]
        change evalQbar C (-(β : QbarA) / (α : QbarA)) 1 = 0
        have h1 : evalInt C β (-α) = 0 := by
          rw [hC_eval, show α * β + β * -α = 0 by ring, zero_pow (by omega : N ≠ 0), mul_zero]
        have h2 : evalQbar C (β : QbarA) (-(α : QbarA)) = 0 := by
          rw [show -(α : QbarA) = ((-α : ℤ) : QbarA) from (Int.cast_neg α).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α : QbarA)) (-(β : QbarA) / (α : QbarA)) 1
        have hsimp : (-(α : QbarA)) * (-(β : QbarA) / (α : QbarA)) = (β : QbarA) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero N (neg_ne_zero.mpr hαQ))
    have hAB_ne : evalInt A β (-α) ≠ 0 ∨ evalInt B β (-α) ≠ 0 := by
      rcases hcop pt hpt_in with hA_not | hB_not
      · exact Or.inl (eval_lin_ne A hA α β hαβ hA_not)
      · exact Or.inr (eval_lin_ne B hB α β hαβ hB_not)
    have hnonconst' : ∃ u₁ v₁ u₂ v₂ : ℤ, α * u₁ + β * v₁ ≠ 0 ∧ α * u₂ + β * v₂ ≠ 0 ∧
        (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ N ≠
           evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ N ∨
         evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ N ≠
           evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ N) := by
      rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hC1, hC2, hneq⟩
      rw [hC_eval u₁ v₁] at hC1 hneq
      rw [hC_eval u₂ v₂] at hC2 hneq
      refine ⟨u₁, v₁, u₂, v₂,
        fun h0 => hC1 (by rw [h0, zero_pow (by omega), mul_zero]),
        fun h0 => hC2 (by rw [h0, zero_pow (by omega), mul_zero]), ?_⟩
      rcases hneq with h1 | h2
      · left; intro heq; apply h1; linear_combination c₀ * heq
      · right; intro heq; apply h2; linear_combination c₀ * heq
    refine ⟨canonicalParam_of_singleLinearForm hN hA hB hC hon hc₀ hαβ hC_eval hAB_ne hnonconst', ?_, ?_⟩
    · have hbit := bitSize_canonicalParam_of_singleLinearForm hN hA hB hC hAH hBH hon
        hc₀ hc₀_le hα_le hβ_le hαβ hC_eval hAB_ne hnonconst'
      unfold canonicalParamBitSizeBoundArb
      have hml : 5 * N * (denomFactorHeightBoundArb N H).size ≤
          (7 * N + 4) * (denomFactorHeightBoundArb N H).size := by nlinarith
      omega
    · intro u v hCuv hdivA hdivB
      have hdet1 : β * β - α * -α ≠ 0 := by
        intro h0
        rcases hαβ with hα | hβ
        · have : 0 < α * α := mul_self_pos.mpr hα
          nlinarith [mul_self_nonneg β]
        · have : 0 < β * β := mul_self_pos.mpr hβ
          nlinarith [mul_self_nonneg α]
      exact coprime_preimage_of_linSubst hN hA hB hC hdet1 hCuv hdivA hdivB
  · -- Branch 2: `C(u, v) = c₀ * (α₁ u + β₁ v)^a * (α₂ u + β₂ v)^b`
    have hαβ₁ : α₁ ≠ 0 ∨ β₁ ≠ 0 := by
      by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    have hαβ₂ : α₂ ≠ 0 ∨ β₂ ≠ 0 := by
      by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
    let pt₁' : Option QbarA := if α₁ = 0 then none else some (-(β₁ : QbarA) / (α₁ : QbarA))
    let pt₂' : Option QbarA := if α₂ = 0 then none else some (-(β₂ : QbarA) / (α₂ : QbarA))
    have hpt₁_in : pt₁' ∈ projRoots C := by
      by_cases hα : α₁ = 0
      · subst hα
        simp only [pt₁', ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : a ≠ 0)] at h
        rw [show (1 : QbarA) = ((1 : ℤ) : QbarA) from Int.cast_one.symm,
          show (0 : QbarA) = ((0 : ℤ) : QbarA) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt₁', hα, ↓reduceIte]
        change evalQbar C (-(β₁ : QbarA) / (α₁ : QbarA)) 1 = 0
        have h1 : evalInt C β₁ (-α₁) = 0 := by
          rw [hC_eval, show α₁ * β₁ + β₁ * -α₁ = 0 by ring, zero_pow (by omega : a ≠ 0)]; ring
        have h2 : evalQbar C (β₁ : QbarA) (-(α₁ : QbarA)) = 0 := by
          rw [show -(α₁ : QbarA) = ((-α₁ : ℤ) : QbarA) from (Int.cast_neg α₁).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α₁ : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α₁ : QbarA)) (-(β₁ : QbarA) / (α₁ : QbarA)) 1
        have hsimp : (-(α₁ : QbarA)) * (-(β₁ : QbarA) / (α₁ : QbarA)) = (β₁ : QbarA) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero N (neg_ne_zero.mpr hαQ))
    have hpt₂_in : pt₂' ∈ projRoots C := by
      by_cases hα : α₂ = 0
      · subst hα
        simp only [pt₂', ↓reduceIte]
        change evalQbar C 1 0 = 0
        have h := hC_eval 1 0
        simp only [zero_mul, mul_zero, add_zero, zero_pow (by omega : b ≠ 0)] at h
        rw [show (1 : QbarA) = ((1 : ℤ) : QbarA) from Int.cast_one.symm,
          show (0 : QbarA) = ((0 : ℤ) : QbarA) from Int.cast_zero.symm,
          evalQbar_int_eq, h, Int.cast_zero]
      · simp only [pt₂', hα, ↓reduceIte]
        change evalQbar C (-(β₂ : QbarA) / (α₂ : QbarA)) 1 = 0
        have h1 : evalInt C β₂ (-α₂) = 0 := by
          rw [hC_eval, show α₂ * β₂ + β₂ * -α₂ = 0 by ring, zero_pow (by omega : b ≠ 0)]; ring
        have h2 : evalQbar C (β₂ : QbarA) (-(α₂ : QbarA)) = 0 := by
          rw [show -(α₂ : QbarA) = ((-α₂ : ℤ) : QbarA) from (Int.cast_neg α₂).symm, evalQbar_int_eq, h1, Int.cast_zero]
        have hαQ : (α₂ : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hα
        have h3 := evalQbar_smul_of_isHomogeneous hC (-(α₂ : QbarA)) (-(β₂ : QbarA) / (α₂ : QbarA)) 1
        have hsimp : (-(α₂ : QbarA)) * (-(β₂ : QbarA) / (α₂ : QbarA)) = (β₂ : QbarA) := by field_simp [hαQ]
        rw [hsimp, mul_one, h2] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero N (neg_ne_zero.mpr hαQ))
    have hAB₁ : evalInt A (-β₁) α₁ ≠ 0 ∨ evalInt B (-β₁) α₁ ≠ 0 := by
      rcases hcop pt₁' hpt₁_in with hA_not | hB_not
      · exact Or.inl (eval_lin_neg_ne A hA α₁ β₁ hαβ₁ hA_not)
      · exact Or.inr (eval_lin_neg_ne B hB α₁ β₁ hαβ₁ hB_not)
    have hAB₂ : evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0 := by
      rcases hcop pt₂' hpt₂_in with hA_not | hB_not
      · exact Or.inl (eval_lin_ne A hA α₂ β₂ hαβ₂ hA_not)
      · exact Or.inr (eval_lin_ne B hB α₂ β₂ hαβ₂ hB_not)
    refine ⟨canonicalParam_of_splitLinearForm hN ha hb hab hA hB hC hon hc₀ hdet hC_eval hAB₁ hAB₂, ?_, ?_⟩
    · have hbit := bitSize_canonicalParam_of_splitLinearForm hN ha hb hab hA hB hC hAH hBH hon
        hc₀ hc₀_le hα₁_le hβ₁_le hα₂_le hβ₂_le hdet hC_eval hAB₁ hAB₂
      unfold canonicalParamBitSizeBoundArb
      have hml : 6 * N * (denomFactorHeightBoundArb N H).size ≤
          (7 * N + 4) * (denomFactorHeightBoundArb N H).size := by nlinarith
      omega
    · intro u v hCuv hdivA hdivB
      have hdet2 : β₂ * α₁ - (-β₁) * (-α₂) ≠ 0 := by
        intro h0; apply hdet; linarith
      exact coprime_preimage_of_linSubst hN hA hB hC hdet2 hCuv hdivA hdivB
  · -- Branch 3: `N = 2 * e` is even. Apply `canonicalParam_of_step4_placesAtInf_le_two_surj`.
    subst hN_eq
    obtain ⟨p, hp_bit, hp_surj⟩ :=
      canonicalParam_of_step4_placesAtInf_le_two_surj he hA hB hC hC0 hAH hBH hCH hon hcop hnonconst hpoles
    refine ⟨p, ?_, hp_surj⟩
    have hLmono : denomFactorHeightBound e H ≤ denomFactorHeightBoundArb (2 * e) H :=
      denomFactorHeightBound_le_arb (by omega : e ≤ 2 * e)
    have hLsz : (denomFactorHeightBound e H).size ≤ (denomFactorHeightBoundArb (2 * e) H).size :=
      Nat.size_le_size hLmono
    unfold canonicalParamBitSizeBoundArb
    have hml : (13 * e + 4) * (denomFactorHeightBound e H).size ≤
        (7 * (2 * e) + 4) * (denomFactorHeightBoundArb (2 * e) H).size :=
      Nat.mul_le_mul (by omega) hLsz
    omega

/-! ### 5. Arbitrary-Degree Birational Parametrization → `CanonicalParam g` -/

/-- **Arbitrary-Degree Birational Parametrization → `CanonicalParam g` Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g ∈ ℤ[X, Y]` (`deg_X g ≥ 1`, `deg_Y g ≥ 1`,
`totalDegree ≤ d`) and **any** degree-`N` (`N ≥ 1`) homogeneous integer parametrization `(A, B, C)`
with `maxCoeff2 ≤ H`, `pullback3 (homogBiv g d) A B C = 0`, `dehomog C ≠ 0`, and birationality
`IntermediateField.adjoin ℚ̄ {A/C, B/C} = ⊤`, removes all common base points unconditionally
(yielding arbitrary degree `1 ≤ N' ≤ N`) and constructs `p : CanonicalParam g` with:
1. explicit polynomial bit-size bound `p.bitSize ≤ canonicalParamBitSizeBoundArb N' H'`, where
   `H' = (N + 1)^2 * (2 * N + 2)^(2 * N) * H`, and
2. coprime preimage lifting for every non-base-point integer evaluation of `(A, B, C)`. -/
theorem canonicalParam_of_birational_param
    {g A B C : IntBivPoly} {d N H : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree ≤ d)
    (hA : A.IsHomogeneous N) (hB : B.IsHomogeneous N) (hC : C.IsHomogeneous N)
    (hC_dehomog : dehomog C ≠ 0)
    (hAH : maxCoeff2 A ≤ H) (hBH : maxCoeff2 B ≤ H) (hCH : maxCoeff2 C ≤ H)
    (hpoly : pullback3 (homogBiv g d) A B C = 0)
    (hbirat : IntermediateField.adjoin QbarA
      ({toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)} : Set QbarFunA) = ⊤)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁)) :
    let H' := (N + 1) ^ 2 * (2 * N + 2) ^ (2 * N) * H
    ∃ (N' : ℕ) (p : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ N ∧
      p.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧ evalInt p.C u' v' ≠ 0 ∧
          evalInt p.C u' v' ∣ evalInt p.A u' v' ∧
          evalInt p.C u' v' ∣ evalInt p.B u' v' ∧
          evalInt p.A u' v' / evalInt p.C u' v' = evalInt A u v / evalInt C u v ∧
          evalInt p.B u' v' / evalInt p.C u' v' = evalInt B u v / evalInt C u v) := by
  have hC0 : C ≠ 0 := fun h0 => hC_dehomog (by rw [h0]; simp [dehomog])
  obtain ⟨N', G, A', B', C', hN'_pos, hN'_le, _, hG_ne, hA'_hom, hB'_hom, hC'_hom, hC'_ne,
    hA_eq, hB_eq, hC_eq, hA'_H, hB'_H, hC'_H, hcop', hrat_A, hrat_B, heval_compat, hnonconst'⟩ :=
    remove_basepoints_homog hA hB hC hC0 hAH hBH hCH hnonconst
  obtain ⟨_, hon'⟩ := onCurve_of_remove_basepoints hd hG_ne hA_eq hB_eq hC_eq hpoly
  have hon_rat : MvPolynomial.aeval
      ![toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C),
        toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)]
      (toAlgClosure g) = 0 :=
    aeval_toAlgClosure_eq_zero_of_pullback3 hd hC_dehomog hpoly
  have htrans := transcendental_or_of_adjoin_eq_top hbirat
  have hinf_orig : { v : CurvePlace QbarFunA |
      1 < v.1 (toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)) ∨
      1 < v.1 (toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)) }.encard ≤ 2 :=
    placesAtInf_le_two_of_birational_param hg hdegX hdegY hnh htrans hbirat hon_rat
  have hinf' : { v : CurvePlace QbarFunA |
      1 < v.1 (toRatFuncQbar (dehomog A') / toRatFuncQbar (dehomog C')) ∨
      1 < v.1 (toRatFuncQbar (dehomog B') / toRatFuncQbar (dehomog C')) }.encard ≤ 2 := by
    rw [hrat_A, hrat_B]; exact hinf_orig
  obtain ⟨p, hp_bit, hp_surj⟩ :=
    canonicalParam_of_step4_placesAtInf_le_two_surj_arbDeg hN'_pos hA'_hom hB'_hom hC'_hom hC'_ne
      hA'_H hB'_H hC'_H hon' hcop' hnonconst' hinf'
  refine ⟨N', p, hN'_pos, hN'_le, hp_bit, fun u v hCuv hdivA hdivB => ?_⟩
  obtain ⟨hC'uv, hiffA, hiffB, hqA, hqB⟩ := heval_compat u v hCuv
  obtain ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, hAp, hBp⟩ :=
    hp_surj u v hC'uv (hiffA.mp hdivA) (hiffB.mp hdivB)
  exact ⟨u', v', hcop_uv, hCp0, hdivAp, hdivBp, hAp.trans (hqA hdivA), hBp.trans (hqB hdivB)⟩

end Smale5
