/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.EffectiveAdjointBasis

/-! # Adjoint conditions at singular points

The local derivative conditions at singular points give an integer matrix with degree
and coefficient bounds.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix

/-! ### 1. Univariate Polynomial Product and Power Height Bounds -/

private lemma int_natAbs_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℤ) :
    (∑ j ∈ s, u j).natAbs ≤ ∑ j ∈ s, (u j).natAbs := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Coefficient height bound for a product of two univariate integer polynomials. -/
theorem coeff_mul_natAbs_le (p q : ℤ[X]) (dp Hp Hq : ℕ)
    (hdp : p.natDegree ≤ dp)
    (hHp : ∀ i, (p.coeff i).natAbs ≤ Hp)
    (hHq : ∀ i, (q.coeff i).natAbs ≤ Hq)
    (n : ℕ) :
    ((p * q).coeff n).natAbs ≤ (dp + 1) * Hp * Hq := by
  rw [Polynomial.coeff_mul]
  have h1 := int_natAbs_sum_le (Finset.antidiagonal n) (fun x => p.coeff x.1 * q.coeff x.2)
  refine le_trans h1 ?_
  have hsub :
      ∑ x ∈ Finset.antidiagonal n, (p.coeff x.1 * q.coeff x.2).natAbs =
      ∑ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 ≤ dp),
        (p.coeff x.1 * q.coeff x.2).natAbs := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    simp only [Finset.mem_filter, hx, true_and, not_le] at hnot
    have hgt : p.natDegree < x.1 := lt_of_le_of_lt hdp hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, Int.natAbs_zero]
  rw [hsub]
  have hterm : ∀ x ∈ (Finset.antidiagonal n).filter (fun x => x.1 ≤ dp),
      (p.coeff x.1 * q.coeff x.2).natAbs ≤ Hp * Hq := fun x _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hHp x.1) (hHq x.2)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, smul_eq_mul]
  have hcard : ((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp)).card ≤ dp + 1 := by
    have hinj : Set.InjOn Prod.fst
        (((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
      ext
      · exact hxy
      · omega
    have himg : ((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp)).image Prod.fst ⊆
        Finset.range (dp + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      simp only [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2)
    calc
      ((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp)).card
        = (((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp)).image Prod.fst).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (dp + 1)).card := Finset.card_le_card himg
      _ = dp + 1 := Finset.card_range (dp + 1)
  calc
    ((Finset.antidiagonal n).filter (fun x => x.1 ≤ dp)).card * (Hp * Hq)
      ≤ (dp + 1) * (Hp * Hq) := Nat.mul_le_mul_right _ hcard
    _ = (dp + 1) * Hp * Hq := by ring

/-- Degree bound for powers of a univariate integer polynomial. -/
theorem natDegree_pow_le_mul (g : ℤ[X]) (D n : ℕ) (hg : g.natDegree ≤ D) :
    (g ^ n).natDegree ≤ n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    calc
      g.natDegree + (g ^ n).natDegree ≤ D + n * D := Nat.add_le_add hg ih
      _ = (n + 1) * D := by ring

/-- Coefficient height bound for powers of a univariate integer polynomial. -/
theorem coeff_pow_natAbs_le (g : ℤ[X]) (D H_g n : ℕ)
    (hdeg : g.natDegree ≤ D)
    (hHg : ∀ i, (g.coeff i).natAbs ≤ H_g)
    (i : ℕ) :
    ((g ^ n).coeff i).natAbs ≤ ((D + 1) * max 1 H_g) ^ n := by
  induction n generalizing i with
  | zero =>
    simp only [pow_zero]
    by_cases hi : i = 0
    · subst hi; simp
    · simp [Polynomial.coeff_one, hi]
  | succ n ih =>
    rw [pow_succ']
    have hmul := coeff_mul_natAbs_le g (g ^ n) D (max 1 H_g) (((D + 1) * max 1 H_g) ^ n)
      hdeg (fun j => le_trans (hHg j) (le_max_right 1 H_g)) ih i
    calc
      ((g * g ^ n).coeff i).natAbs
        ≤ (D + 1) * max 1 H_g * ((D + 1) * max 1 H_g) ^ n := hmul
      _ = ((D + 1) * max 1 H_g) ^ (n + 1) := (pow_succ' _ n).symm

/-! ### 2. Scaled Monomial Partial-Derivative Polynomials -/

/-- Exact univariate polynomial representing
`lc_y ^ k * (∂_0^a ∂_1^b (X^{e₀} Y^{e₁} Z^{e₂}))(X, g_y(X)/lc_y, 1)` in `ℤ[X]`
for a degree-`k` ternary monomial `e : Fin 3 →₀ ℕ`. -/
noncomputable def scaledMonomDerivPoly (k : ℕ) (e : Fin 3 →₀ ℕ) (a b : ℕ)
    (g_y : ℤ[X]) (lc_y : ℤ) : ℤ[X] :=
  if a ≤ e 0 ∧ b ≤ e 1 then
    Polynomial.C (((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : ℤ) *
      lc_y ^ (k - (e 1 - b))) *
      Polynomial.X ^ (e 0 - a) * g_y ^ (e 1 - b)
  else
    0

/-- Degree bound for `scaledMonomDerivPoly`: at most `k * D` whenever `e ∈ ternMonoms k` and
`1 ≤ D`. -/
theorem natDegree_scaledMonomDerivPoly_le (k : ℕ) (e : Fin 3 →₀ ℕ) (he : e ∈ ternMonoms k)
    (a b D : ℕ) (hD : 1 ≤ D) (g_y : ℤ[X]) (hdeg_gy : g_y.natDegree ≤ D) (lc_y : ℤ) :
    (scaledMonomDerivPoly k e a b g_y lc_y).natDegree ≤ k * D := by
  unfold scaledMonomDerivPoly
  split_ifs with hab
  · have hsum : e 0 + e 1 + e 2 = k := by
      exact mem_ternMonoms_iff.mp he
    have h1 : (Polynomial.C (((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : ℤ) *
        lc_y ^ (k - (e 1 - b))) * Polynomial.X ^ (e 0 - a) * g_y ^ (e 1 - b)).natDegree ≤
        (e 0 - a) + (e 1 - b) * D := by
      refine le_trans Polynomial.natDegree_mul_le ?_
      refine Nat.add_le_add ?_ (natDegree_pow_le_mul g_y D (e 1 - b) hdeg_gy)
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
    have h2 : (e 0 - a) + (e 1 - b) * D ≤ (e 0 + e 1) * D := by
      have h3 : (e 0 - a) ≤ (e 0 - a) * D := Nat.le_mul_of_pos_right _ hD
      calc
        (e 0 - a) + (e 1 - b) * D
          ≤ (e 0 - a) * D + (e 1 - b) * D := Nat.add_le_add_right h3 _
        _ = ((e 0 - a) + (e 1 - b)) * D := by ring
        _ ≤ (e 0 + e 1) * D := Nat.mul_le_mul_right D (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _))
    have h3 : (e 0 + e 1) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
    exact le_trans h1 (le_trans h2 h3)
  · simp

private lemma descFactorial_le_pow (n r : ℕ) : Nat.descFactorial n r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) ih

/-- Coefficient height bound for `scaledMonomDerivPoly`. -/
theorem coeff_scaledMonomDerivPoly_natAbs_le (k : ℕ) (e : Fin 3 →₀ ℕ) (he : e ∈ ternMonoms k)
    (a b D H_gy : ℕ) (g_y : ℤ[X]) (hdeg_gy : g_y.natDegree ≤ D)
    (hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy)
    (lc_y : ℤ) (hlcy : lc_y.natAbs ≤ H_gy) (i : ℕ) :
    ((scaledMonomDerivPoly k e a b g_y lc_y).coeff i).natAbs ≤
      k ^ (a + b) * (max 1 H_gy) ^ k * ((D + 1) * max 1 H_gy) ^ k := by
  unfold scaledMonomDerivPoly
  split_ifs with hab
  · have hsum : e 0 + e 1 + e 2 = k := by
      exact mem_ternMonoms_iff.mp he
    have he0 : e 0 ≤ k := by omega
    have he1 : e 1 ≤ k := by omega
    have hsub1 : e 1 - b ≤ k := le_trans (Nat.sub_le _ _) he1
    have hsub2 : k - (e 1 - b) ≤ k := Nat.sub_le _ _
    set c : ℤ := ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : ℤ) *
      lc_y ^ (k - (e 1 - b))
    have hcoeff_eq :
        (Polynomial.C c * Polynomial.X ^ (e 0 - a) * g_y ^ (e 1 - b)).coeff i =
        if e 0 - a ≤ i then c * (g_y ^ (e 1 - b)).coeff (i - (e 0 - a)) else 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs <;> simp
    rw [hcoeff_eq]
    split_ifs with hi
    · rw [Int.natAbs_mul]
      have hc_le : c.natAbs ≤ k ^ (a + b) * (max 1 H_gy) ^ k := by
        dsimp only [c]
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
        have hdf : Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b ≤ k ^ (a + b) := by
          calc
            Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b
              ≤ (e 0) ^ a * (e 1) ^ b :=
                Nat.mul_le_mul (descFactorial_le_pow _ _) (descFactorial_le_pow _ _)
            _ ≤ k ^ a * k ^ b :=
                Nat.mul_le_mul (Nat.pow_le_pow_left he0 a) (Nat.pow_le_pow_left he1 b)
            _ = k ^ (a + b) := (pow_add k a b).symm
        have hlcpow : lc_y.natAbs ^ (k - (e 1 - b)) ≤ (max 1 H_gy) ^ k := by
          calc
            lc_y.natAbs ^ (k - (e 1 - b))
              ≤ (max 1 H_gy) ^ (k - (e 1 - b)) :=
                Nat.pow_le_pow_left (le_trans hlcy (le_max_right 1 H_gy)) _
            _ ≤ (max 1 H_gy) ^ k := Nat.pow_le_pow_right (le_max_left 1 H_gy) hsub2
        exact Nat.mul_le_mul hdf hlcpow
      have hgpow : ((g_y ^ (e 1 - b)).coeff (i - (e 0 - a))).natAbs ≤
          ((D + 1) * max 1 H_gy) ^ k := by
        have hbase : 1 ≤ (D + 1) * max 1 H_gy :=
          Nat.mul_pos (Nat.succ_pos D) (le_max_left 1 H_gy)
        exact le_trans (coeff_pow_natAbs_le g_y D H_gy (e 1 - b) hdeg_gy hHgy _)
          (Nat.pow_le_pow_right hbase hsub1)
      exact Nat.mul_le_mul hc_le hgpow
    · simp
  · simp

/-- Exact algebraic evaluation identity for `scaledMonomDerivPoly` at any point `(α, β)` over a
commutative ring `K` satisfying `lc_y * β = g_y(α)`. -/
theorem aeval_scaledMonomDerivPoly {K : Type*} [CommRing K]
    (k : ℕ) (e : Fin 3 →₀ ℕ) (he : e ∈ ternMonoms k) (a b : ℕ)
    (g_y : ℤ[X]) (lc_y : ℤ) (α β : K)
    (hchart : (lc_y : K) * β = Polynomial.aeval α g_y) :
    Polynomial.aeval α (scaledMonomDerivPoly k e a b g_y lc_y) =
      if a ≤ e 0 ∧ b ≤ e 1 then
        (lc_y : K) ^ k *
          ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : K) *
          α ^ (e 0 - a) * β ^ (e 1 - b)
      else 0 := by
  have hsum : e 0 + e 1 + e 2 = k := by
    exact mem_ternMonoms_iff.mp he
  have hsub1 : e 1 - b ≤ k := by omega
  unfold scaledMonomDerivPoly
  split_ifs with hab
  · rw [map_mul, map_mul, Polynomial.aeval_C, map_pow, map_pow, Polynomial.aeval_X]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    rw [← hchart, mul_pow]
    have hpow : (lc_y : K) ^ (k - (e 1 - b)) * (lc_y : K) ^ (e 1 - b) = (lc_y : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hsub1]
    calc
      ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : K) *
          (lc_y : K) ^ (k - (e 1 - b)) * α ^ (e 0 - a) * ((lc_y : K) ^ (e 1 - b) * β ^ (e 1 - b))
        = ((lc_y : K) ^ (k - (e 1 - b)) * (lc_y : K) ^ (e 1 - b)) *
            ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : K) *
            α ^ (e 0 - a) * β ^ (e 1 - b) := by ring
      _ = (lc_y : K) ^ k *
            ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : K) *
            α ^ (e 0 - a) * β ^ (e 1 - b) := by rw [hpow]
  · simp

/-- Scaled partial-derivative evaluation of a homogeneous degree-`k` integer ternary form `P` at
`(α, β, 1)` in any commutative ring `K`. -/
noncomputable def evalPartialDerivAtOne {K : Type*} [CommRing K]
    (k : ℕ) (P : IntTernPoly) (a b : ℕ) (α β : K) : K :=
  ∑ j : Fin (ternMonoms k).card,
    let e := (ternMonomEquiv k j).1
    if a ≤ e 0 ∧ b ≤ e 1 then
      (vecOfTernPoly k P j : K) *
        ((Nat.descFactorial (e 0) a * Nat.descFactorial (e 1) b : ℕ) : K) *
        α ^ (e 0 - a) * β ^ (e 1 - b)
    else 0

/-! ### 3. Algebraic-Point Adjoint Matrix Block via `pseudoRem_poly_bound` -/

/-- Explicit entry-height upper bound for `adjointDerivBlock`. -/
def adjointBlockBound (k a b D H_fx H_gy : ℕ) : ℕ :=
  (k * D + 1) * (k ^ (a + b) * (max 1 H_gy) ^ k * ((D + 1) * max 1 H_gy) ^ k) *
    (2 * max 1 H_fx) ^ (k * D)

/-- Explicit `D × (ternMonoms k).card` integer matrix encoding vanishing of the `(a, b)`-th
partial derivative at the algebraic chart `(f_x, g_y, lc_y)` via exact integer pseudo-remainder
reduction modulo `f_x`. -/
noncomputable def adjointDerivBlock (k a b : ℕ) (f_x g_y : ℤ[X]) (lc_y : ℤ)
    (H_fx H_gy : ℕ) (hD : 1 ≤ f_x.natDegree)
    (hHfx : ∀ i, (f_x.coeff i).natAbs ≤ H_fx)
    (hdeg_gy : g_y.natDegree ≤ f_x.natDegree)
    (hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy)
    (hlcy : lc_y.natAbs ≤ H_gy) :
    Matrix (Fin f_x.natDegree) (Fin (ternMonoms k).card) ℤ :=
  fun i j =>
    let e := (ternMonomEquiv k j).1
    let he := (ternMonomEquiv k j).2
    let H_mon := k ^ (a + b) * (max 1 H_gy) ^ k * ((f_x.natDegree + 1) * max 1 H_gy) ^ k
    let hpr := pseudoRem_poly_bound f_x (scaledMonomDerivPoly k e a b g_y lc_y)
      (k * f_x.natDegree) H_fx H_mon hD hHfx
      (natDegree_scaledMonomDerivPoly_le k e he a b f_x.natDegree hD g_y hdeg_gy lc_y)
      (coeff_scaledMonomDerivPoly_natAbs_le k e he a b f_x.natDegree H_gy g_y hdeg_gy hHgy lc_y hlcy)
    let r := Classical.choose (Classical.choose_spec hpr)
    r.coeff i.1

/-- Every entry of `adjointDerivBlock` has `natAbs ≤ adjointBlockBound k a b f_x.natDegree H_fx H_gy`. -/
theorem adjointDerivBlock_entry_bound (k a b : ℕ) (f_x g_y : ℤ[X]) (lc_y : ℤ)
    (H_fx H_gy : ℕ) (hD : 1 ≤ f_x.natDegree)
    (hHfx : ∀ i, (f_x.coeff i).natAbs ≤ H_fx)
    (hdeg_gy : g_y.natDegree ≤ f_x.natDegree)
    (hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy)
    (hlcy : lc_y.natAbs ≤ H_gy)
    (i : Fin f_x.natDegree) (j : Fin (ternMonoms k).card) :
    (adjointDerivBlock k a b f_x g_y lc_y H_fx H_gy hD hHfx hdeg_gy hHgy hlcy i j).natAbs ≤
      adjointBlockBound k a b f_x.natDegree H_fx H_gy := by
  unfold adjointDerivBlock adjointBlockBound
  set e := (ternMonomEquiv k j).1
  set he := (ternMonomEquiv k j).2
  set H_mon := k ^ (a + b) * (max 1 H_gy) ^ k * ((f_x.natDegree + 1) * max 1 H_gy) ^ k
  set hpr := pseudoRem_poly_bound f_x (scaledMonomDerivPoly k e a b g_y lc_y)
    (k * f_x.natDegree) H_fx H_mon hD hHfx
    (natDegree_scaledMonomDerivPoly_le k e he a b f_x.natDegree hD g_y hdeg_gy lc_y)
    (coeff_scaledMonomDerivPoly_natAbs_le k e he a b f_x.natDegree H_gy g_y hdeg_gy hHgy lc_y hlcy)
  exact (Classical.choose_spec (Classical.choose_spec hpr)).2.2 i.1

/-- Explicit polynomial bit-size bound for `adjointBlockBound`. -/
theorem size_le_of_adjointBlockBound (k a b D H_fx H_gy : ℕ) :
    (adjointBlockBound k a b D H_fx H_gy).size ≤
      (k * D + 1).size + (a + b) * k.size + 2 * k * (max 1 H_gy).size +
        k * (D + 1).size + (k * D) * ((max 1 H_fx).size + 2) + 6 := by
  unfold adjointBlockBound
  have h1 := nat_size_mul_le
    ((k * D + 1) * (k ^ (a + b) * (max 1 H_gy) ^ k * ((D + 1) * max 1 H_gy) ^ k))
    ((2 * max 1 H_fx) ^ (k * D))
  have h2 := nat_size_mul_le (k * D + 1)
    (k ^ (a + b) * (max 1 H_gy) ^ k * ((D + 1) * max 1 H_gy) ^ k)
  have h3 := nat_size_mul_le (k ^ (a + b) * (max 1 H_gy) ^ k) (((D + 1) * max 1 H_gy) ^ k)
  have h4 := nat_size_mul_le (k ^ (a + b)) ((max 1 H_gy) ^ k)
  have h5 := nat_size_pow_le k (a + b)
  have h6 := nat_size_pow_le (max 1 H_gy) k
  have h7 := nat_size_pow_le ((D + 1) * max 1 H_gy) k
  have h8 := nat_size_mul_le (D + 1) (max 1 H_gy)
  have h9 := nat_size_pow_le (2 * max 1 H_fx) (k * D)
  have h10 : (2 * max 1 H_fx).size ≤ (max 1 H_fx).size + 2 := by
    have := nat_size_mul_le 2 (max 1 H_fx)
    have h2sz : (2 : ℕ).size = 2 := by decide
    omega
  have h7' : (((D + 1) * max 1 H_gy) ^ k).size ≤ k * ((D + 1).size + (max 1 H_gy).size) + 1 := by
    have hmul : k * ((D + 1) * max 1 H_gy).size ≤ k * ((D + 1).size + (max 1 H_gy).size) :=
      Nat.mul_le_mul_left k h8
    omega
  have h9' : ((2 * max 1 H_fx) ^ (k * D)).size ≤ (k * D) * ((max 1 H_fx).size + 2) + 1 := by
    have hmul : (k * D) * (2 * max 1 H_fx).size ≤ (k * D) * ((max 1 H_fx).size + 2) :=
      Nat.mul_le_mul_left (k * D) h10
    omega
  have hdist : k * ((D + 1).size + (max 1 H_gy).size) = k * (D + 1).size + k * (max 1 H_gy).size :=
    Nat.mul_add k _ _
  have h2k : 2 * k * (max 1 H_gy).size = k * (max 1 H_gy).size + k * (max 1 H_gy).size := by ring
  omega

/-- **Exact Algebraic Soundness of `adjointDerivBlock`**:
If a degree-`k` integer form `P` satisfies `adjointDerivBlock ... *ᵥ vecOfTernPoly k P = 0`,
then at every algebraic point `(α, β)` in any integral domain `K` with `f_x(α) = 0`,
`lc_y * β = g_y(α)`, `f_x.leadingCoeff ≠ 0` in `K`, and `lc_y ≠ 0` in `K`, the `(a, b)`-th
partial derivative `evalPartialDerivAtOne k P a b α β` vanishes identically. -/
theorem evalPartialDerivAtOne_eq_zero_of_adjointDerivBlock_mulVec_eq_zero
    {K : Type*} [CommRing K] [IsDomain K]
    (k a b : ℕ) (f_x g_y : ℤ[X]) (lc_y : ℤ)
    (H_fx H_gy : ℕ) (hD : 1 ≤ f_x.natDegree)
    (hHfx : ∀ i, (f_x.coeff i).natAbs ≤ H_fx)
    (hdeg_gy : g_y.natDegree ≤ f_x.natDegree)
    (hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy)
    (hlcy : lc_y.natAbs ≤ H_gy)
    (α β : K) (hfx_zero : Polynomial.aeval α f_x = 0)
    (hchart : (lc_y : K) * β = Polynomial.aeval α g_y)
    (hlc_ne : (f_x.leadingCoeff : K) ≠ 0)
    (hlcy_ne : (lc_y : K) ≠ 0)
    (P : IntTernPoly)
    (hker : adjointDerivBlock k a b f_x g_y lc_y H_fx H_gy hD hHfx hdeg_gy hHgy hlcy *ᵥ
      vecOfTernPoly k P = 0) :
    evalPartialDerivAtOne k P a b α β = 0 := by
  -- For each monomial `j`, evaluate the pseudo-remainder identity at `α`.
  let rj : Fin (ternMonoms k).card → ℤ[X] := fun j =>
    let e := (ternMonomEquiv k j).1
    let he := (ternMonomEquiv k j).2
    let H_mon := k ^ (a + b) * (max 1 H_gy) ^ k * ((f_x.natDegree + 1) * max 1 H_gy) ^ k
    let hpr := pseudoRem_poly_bound f_x (scaledMonomDerivPoly k e a b g_y lc_y)
      (k * f_x.natDegree) H_fx H_mon hD hHfx
      (natDegree_scaledMonomDerivPoly_le k e he a b f_x.natDegree hD g_y hdeg_gy lc_y)
      (coeff_scaledMonomDerivPoly_natAbs_le k e he a b f_x.natDegree H_gy g_y hdeg_gy hHgy lc_y hlcy)
    Classical.choose (Classical.choose_spec hpr)
  have hrj_eval : ∀ j : Fin (ternMonoms k).card,
      (f_x.leadingCoeff : K) ^ (k * f_x.natDegree) *
        Polynomial.aeval α (scaledMonomDerivPoly k (ternMonomEquiv k j).1 a b g_y lc_y) =
      Polynomial.aeval α (rj j) := by
    intro j
    dsimp only [rj]
    set e := (ternMonomEquiv k j).1
    set he := (ternMonomEquiv k j).2
    set H_mon := k ^ (a + b) * (max 1 H_gy) ^ k * ((f_x.natDegree + 1) * max 1 H_gy) ^ k
    set hpr := pseudoRem_poly_bound f_x (scaledMonomDerivPoly k e a b g_y lc_y)
      (k * f_x.natDegree) H_fx H_mon hD hHfx
      (natDegree_scaledMonomDerivPoly_le k e he a b f_x.natDegree hD g_y hdeg_gy lc_y)
      (coeff_scaledMonomDerivPoly_natAbs_le k e he a b f_x.natDegree H_gy g_y hdeg_gy hHgy lc_y hlcy)
    have hspec := Classical.choose_spec (Classical.choose_spec hpr)
    have h1 := congrArg (Polynomial.aeval α) hspec.1
    rw [map_mul, Polynomial.aeval_C, map_add, map_mul, hfx_zero, mul_zero, zero_add] at h1
    simpa only [eq_intCast, Int.cast_pow] using h1
  have hrj_deg : ∀ j : Fin (ternMonoms k).card, ∀ i : ℕ,
      f_x.natDegree ≤ i → (rj j).coeff i = 0 := by
    intro j i hi
    dsimp only [rj]
    set e := (ternMonomEquiv k j).1
    set he := (ternMonomEquiv k j).2
    set H_mon := k ^ (a + b) * (max 1 H_gy) ^ k * ((f_x.natDegree + 1) * max 1 H_gy) ^ k
    set hpr := pseudoRem_poly_bound f_x (scaledMonomDerivPoly k e a b g_y lc_y)
      (k * f_x.natDegree) H_fx H_mon hD hHfx
      (natDegree_scaledMonomDerivPoly_le k e he a b f_x.natDegree hD g_y hdeg_gy lc_y)
      (coeff_scaledMonomDerivPoly_natAbs_le k e he a b f_x.natDegree H_gy g_y hdeg_gy hHgy lc_y hlcy)
    exact (Classical.choose_spec (Classical.choose_spec hpr)).2.1 i hi
  -- The combined remainder polynomial `R = ∑ j, C (vec P j) * rj j` is identically `0`.
  let R : ℤ[X] := ∑ j : Fin (ternMonoms k).card, Polynomial.C (vecOfTernPoly k P j) * rj j
  have hR_zero : R = 0 := by
    ext i
    dsimp only [R]
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    by_cases hi : i < f_x.natDegree
    · have hrow := congrFun hker ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      have heq : ∑ j : Fin (ternMonoms k).card,
          (Polynomial.C (vecOfTernPoly k P j) * rj j).coeff i =
          ∑ j : Fin (ternMonoms k).card,
            adjointDerivBlock k a b f_x g_y lc_y H_fx H_gy hD hHfx hdeg_gy hHgy hlcy ⟨i, hi⟩ j *
              vecOfTernPoly k P j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeff_C_mul]
        change vecOfTernPoly k P j * (rj j).coeff i = (rj j).coeff i * vecOfTernPoly k P j
        ring
      rw [heq, hrow]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul, hrj_deg j i (not_lt.mp hi), mul_zero]
  -- Evaluate `R` at `α`: `0 = lc^(k*D) * lc_y^k * evalPartialDerivAtOne k P a b α β`.
  have hprod_zero :
      (f_x.leadingCoeff : K) ^ (k * f_x.natDegree) * ((lc_y : K) ^ k *
        evalPartialDerivAtOne k P a b α β) = 0 := by
    have hRα : Polynomial.aeval α R = 0 := by rw [hR_zero, map_zero]
    rw [← hRα]
    dsimp only [R, evalPartialDerivAtOne]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Polynomial.aeval_C, eq_intCast, ← hrj_eval j,
      aeval_scaledMonomDerivPoly k (ternMonomEquiv k j).1 (ternMonomEquiv k j).2 a b g_y lc_y
        α β hchart]
    split_ifs <;> ring
  have hfactor_ne : (f_x.leadingCoeff : K) ^ (k * f_x.natDegree) * (lc_y : K) ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hlc_ne) (pow_ne_zero _ hlcy_ne)
  have hprod_zero' :
      ((f_x.leadingCoeff : K) ^ (k * f_x.natDegree) * (lc_y : K) ^ k) *
        evalPartialDerivAtOne k P a b α β = 0 := by
    calc
      ((f_x.leadingCoeff : K) ^ (k * f_x.natDegree) * (lc_y : K) ^ k) *
          evalPartialDerivAtOne k P a b α β
        = (f_x.leadingCoeff : K) ^ (k * f_x.natDegree) *
            ((lc_y : K) ^ k * evalPartialDerivAtOne k P a b α β) := by ring
      _ = 0 := hprod_zero
  exact (mul_eq_zero.mp hprod_zero').resolve_left hfactor_ne

/-! ### 4. The matrix of simultaneous adjoint conditions -/

/-- A single singular-point derivative vanishing constraint on degree-`k` ternary forms,
represented by an algebraic chart `(f_x, g_y, lc_y)` and derivative order `(a, b)`. -/
structure AdjointConstraint (D_max H_fx H_gy : ℕ) where
  a : ℕ
  b : ℕ
  f_x : ℤ[X]
  g_y : ℤ[X]
  lc_y : ℤ
  hD_pos : 1 ≤ f_x.natDegree
  hD_le : f_x.natDegree ≤ D_max
  hHfx : ∀ i, (f_x.coeff i).natAbs ≤ H_fx
  hdeg_gy : g_y.natDegree ≤ f_x.natDegree
  hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy
  hlcy : lc_y.natAbs ≤ H_gy

/-- Stack `T` `AdjointConstraint` blocks (padded with zero rows to uniform height `D_max`) into a
single `(T * D_max) × (ternMonoms k).card` integer matrix. -/
noncomputable def stackedAdjointMatrix (k T D_max H_fx H_gy : ℕ)
    (cs : Fin T → AdjointConstraint D_max H_fx H_gy) :
    Matrix (Fin (T * D_max)) (Fin (ternMonoms k).card) ℤ :=
  fun row j =>
    let q := row.1 / D_max
    let r := row.1 % D_max
    if hq : q < T then
      let c := cs ⟨q, hq⟩
      if hr : r < c.f_x.natDegree then
        adjointDerivBlock k c.a c.b c.f_x c.g_y c.lc_y H_fx H_gy
          c.hD_pos c.hHfx c.hdeg_gy c.hHgy c.hlcy ⟨r, hr⟩ j
      else 0
    else 0

/-- Uniform entry height bound for `stackedAdjointMatrix`. -/
theorem stackedAdjointMatrix_entry_bound (k T D_max H_fx H_gy r_max : ℕ)
    (cs : Fin T → AdjointConstraint D_max H_fx H_gy)
    (hr_max : ∀ t : Fin T, (cs t).a + (cs t).b ≤ r_max)
    (hk_pos : 1 ≤ k)
    (row : Fin (T * D_max)) (j : Fin (ternMonoms k).card) :
    (stackedAdjointMatrix k T D_max H_fx H_gy cs row j).natAbs ≤
      adjointBlockBound k r_max 0 D_max H_fx H_gy := by
  unfold stackedAdjointMatrix
  dsimp only
  split_ifs with hq hr
  · set c := cs ⟨row.1 / D_max, hq⟩
    have h1 := adjointDerivBlock_entry_bound k c.a c.b c.f_x c.g_y c.lc_y H_fx H_gy
      c.hD_pos c.hHfx c.hdeg_gy c.hHgy c.hlcy ⟨row.1 % D_max, hr⟩ j
    refine le_trans h1 ?_
    unfold adjointBlockBound
    have hD : c.f_x.natDegree ≤ D_max := c.hD_le
    have hab : c.a + c.b ≤ r_max + 0 := by
      simpa using hr_max ⟨row.1 / D_max, hq⟩
    have hbase_fx : 1 ≤ 2 * max 1 H_fx := by
      have := le_max_left 1 H_fx; omega
    have hp1 : k * c.f_x.natDegree + 1 ≤ k * D_max + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left k hD) 1
    have hp2 : k ^ (c.a + c.b) ≤ k ^ (r_max + 0) :=
      Nat.pow_le_pow_right hk_pos hab
    have hp3 : ((c.f_x.natDegree + 1) * max 1 H_gy) ^ k ≤ ((D_max + 1) * max 1 H_gy) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hD 1)) k
    have hp4 : (2 * max 1 H_fx) ^ (k * c.f_x.natDegree) ≤ (2 * max 1 H_fx) ^ (k * D_max) :=
      Nat.pow_le_pow_right hbase_fx (Nat.mul_le_mul_left k hD)
    exact Nat.mul_le_mul
      (Nat.mul_le_mul hp1 (Nat.mul_le_mul (Nat.mul_le_mul_right _ hp2) hp3)) hp4
  · simp
  · simp

/-- If `P` lies in the kernel of `stackedAdjointMatrix`, then `P` lies in the kernel of every
individual `adjointDerivBlock` for `t : Fin T`. -/
theorem adjointDerivBlock_mulVec_eq_zero_of_stacked (k T D_max H_fx H_gy : ℕ)
    (cs : Fin T → AdjointConstraint D_max H_fx H_gy)
    (P : IntTernPoly)
    (hker : stackedAdjointMatrix k T D_max H_fx H_gy cs *ᵥ vecOfTernPoly k P = 0)
    (t : Fin T) :
    let c := cs t
    adjointDerivBlock k c.a c.b c.f_x c.g_y c.lc_y H_fx H_gy
      c.hD_pos c.hHfx c.hdeg_gy c.hHgy c.hlcy *ᵥ vecOfTernPoly k P = 0 := by
  intro c
  ext i
  have hD_pos : 0 < D_max := lt_of_lt_of_le c.hD_pos c.hD_le
  have hi_lt : i.1 < D_max := lt_of_lt_of_le i.2 c.hD_le
  have hrow_lt : t.1 * D_max + i.1 < T * D_max := by
    have ht1 : t.1 + 1 ≤ T := t.2
    calc
      t.1 * D_max + i.1 < t.1 * D_max + D_max := Nat.add_lt_add_left hi_lt _
      _ = (t.1 + 1) * D_max := by ring
      _ ≤ T * D_max := Nat.mul_le_mul_right D_max ht1
  have hrow := congrFun hker ⟨t.1 * D_max + i.1, hrow_lt⟩
  have hdiv : (t.1 * D_max + i.1) / D_max = t.1 := by
    rw [Nat.mul_comm t.1 D_max, Nat.mul_add_div hD_pos, Nat.div_eq_of_lt hi_lt, add_zero]
  have hmod : (t.1 * D_max + i.1) % D_max = i.1 := by
    rw [Nat.mul_comm t.1 D_max, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_lt]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
  rw [← hrow]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold stackedAdjointMatrix
  dsimp only
  have hq : (t.1 * D_max + i.1) / D_max < T := by rw [hdiv]; exact t.2
  rw [dite_eq_left hq]
  have hfin : (⟨(t.1 * D_max + i.1) / D_max, hq⟩ : Fin T) = t := Fin.ext hdiv
  generalize (⟨(t.1 * D_max + i.1) / D_max, hq⟩ : Fin T) = t' at hfin ⊢
  subst hfin
  have hr : (t'.1 * D_max + i.1) % D_max < (cs t').f_x.natDegree := by rw [hmod]; exact i.2
  rw [dite_eq_left hr]
  congr 1
  exact Fin.ext hmod.symm

/-- **Adjoint matrix at the singular locus.**
Constructs `A_adj := stackedAdjointMatrix k T D_max H_fx H_gy cs` directly from the algebraic
singular-locus constraints `cs`, bounds its entries by `H_adj := adjointBlockBound k r_max 0 D_max H_fx H_gy`
with explicit polynomial bit-size in `(k, r_max, D_max, H_fx.size, H_gy.size)`, and chains into
`effective_step2_to_step4_pipeline` to produce the pulled-back degree-`2*m` parametrization forms
`(A, B, C)` on `g = 0`. -/
theorem effective_stacked_adjoint_to_step4_pipeline
    (g : IntBivPoly) (F : IntTernPoly) (d k m T D_max HF H_fx H_gy r_max : ℕ)
    (hk_pos : 1 ≤ k)
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hHF : maxCoeff3 F ≤ HF)
    (hFg : ∀ x y : ℤ, evalInt3 F x y 1 = evalInt g x y)
    (hdeg_Q : d ≤ 2 * k) (hdeg_inv : d ≤ k * m + 1)
    (cs : Fin T → AdjointConstraint D_max H_fx H_gy)
    (hr_max : ∀ t : Fin T, (cs t).a + (cs t).b ≤ r_max)
    (hker_adj : ∃ v : Fin 3 → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧
      ∀ i : Fin 3,
        (stackedAdjointMatrix k T D_max H_fx H_gy cs).map (Int.castRingHom ℚ) *ᵥ v i = 0)
    (hgeom : ∀ P : Fin 3 → IntTernPoly,
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) →
      (∀ i : Fin 3, (P i).IsHomogeneous k) →
      (∀ i : Fin 3, stackedAdjointMatrix k T D_max H_fx H_gy cs *ᵥ vecOfTernPoly k (P i) = 0) →
      ∃ (x₀ y₀ z₀ : ℤ) (q₀ : Fin 3 → ℚ),
        evalInt3 F x₀ y₀ z₀ = 0 ∧
        (evalInt3 (P 0) x₀ y₀ z₀, evalInt3 (P 1) x₀ y₀ z₀, evalInt3 (P 2) x₀ y₀ z₀) ≠ (0, 0, 0) ∧
        (∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
          q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
          let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
          MvPolynomial.C (q 0) * (fQ (P 0) * fQ (P 0)) +
          MvPolynomial.C (q 1) * (fQ (P 0) * fQ (P 1)) +
          MvPolynomial.C (q 2) * (fQ (P 1) * fQ (P 1)) +
          MvPolynomial.C (q 3) * (fQ (P 0) * fQ (P 2)) +
          MvPolynomial.C (q 4) * (fQ (P 1) * fQ (P 2)) +
          MvPolynomial.C (q 5) * (fQ (P 2) * fQ (P 2)) = fQ F * RQ) ∧
        (∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
          ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
          R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
          MvPolynomial.eval q₀ ψ₂Q ≠ 0 ∧
          MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₀Q * MvPolynomial.X 2 -
            MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₂Q * MvPolynomial.X 0 =
            F.map (Int.castRingHom ℚ) * R₀Q ∧
          MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₁Q * MvPolynomial.X 2 -
            MvPolynomial.aeval ![((P 0).map (Int.castRingHom ℚ)), ((P 1).map (Int.castRingHom ℚ)),
              ((P 2).map (Int.castRingHom ℚ))] ψ₂Q * MvPolynomial.X 1 =
            F.map (Int.castRingHom ℚ) * R₁Q)) :
    let H_adj : ℕ := adjointBlockBound k r_max 0 D_max H_fx H_gy
    let N_k : ℕ := (ternMonoms k).card
    let H_P : ℕ := N_k.factorial * (max 1 H_adj) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * H_P ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * H_P) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    H_adj.size ≤
      (k * D_max + 1).size + r_max * k.size + 2 * k * (max 1 H_gy).size +
        k * (D_max + 1).size + (k * D_max) * ((max 1 H_fx).size + 2) + 6 ∧
    ∃ (P : Fin 3 → IntTernPoly) (a b c d' e f : ℤ) (ψ₀ ψ₁ ψ₂ : IntTernPoly) (p : ℤ × ℤ × ℤ),
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) ∧
      (∀ i : Fin 3, (P i).IsHomogeneous k) ∧
      (∀ i : Fin 3, stackedAdjointMatrix k T D_max H_fx H_gy cs *ᵥ vecOfTernPoly k (P i) = 0) ∧
      (∀ i : Fin 3, maxCoeff3 (P i) ≤ H_P) ∧
      H_P.size ≤ N_k * (N_k.size + (max 1 H_adj).size + 2) + 2 ∧
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
      H_Q.size ≤ N_Q * (N_Q.size + max HF.size (2 * H_P.size + 2 * k + 6) + 3) + 1 ∧
      ψ₀.IsHomogeneous m ∧ ψ₁.IsHomogeneous m ∧ ψ₂.IsHomogeneous m ∧
      H_ψ.size ≤ N_ψ * (N_ψ.size + (max 1 H_mat_ψ).size + 2) + 2 ∧
      p ≠ (0, 0, 0) ∧
      ternaryQuad a b c d' e f p = 0 ∧
      tripleSup p ≤ (5 * H_Q + 1) ^ 2 ∧
      ((∀ x y z : ℤ, ternaryQuad a b c d' e f (x, y, z) = 0 →
          evalInt3 F (evalInt3 ψ₀ x y z) (evalInt3 ψ₁ x y z) (evalInt3 ψ₂ x y z) = 0) →
        let (w₁, w₂) := conicDirectionBasis p
        let (U, V, Wp) := conicProjectPoly a b c d' e f p w₁ w₂
        let A := pullback3 ψ₀ U V Wp
        let B := pullback3 ψ₁ U V Wp
        let C := pullback3 ψ₂ U V Wp
        A.IsHomogeneous (2 * m) ∧ B.IsHomogeneous (2 * m) ∧ C.IsHomogeneous (2 * m) ∧
        (∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
          evalInt C u v ∣ evalInt B u v →
          evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0) ∧
        (maxCoeff2 A).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 B).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5 ∧
        (maxCoeff2 C).size ≤ H_ψ.size + m * (3 * H_Q.size + 20) + 3 * m + 5) := by
  refine ⟨?_, ?_⟩
  · simpa only [add_zero] using size_le_of_adjointBlockBound k r_max 0 D_max H_fx H_gy
  · exact effective_step2_to_step4_pipeline g F d k m (T * D_max) HF
      (adjointBlockBound k r_max 0 D_max H_fx H_gy)
      hF_ne hF_hom hHF hFg hdeg_Q hdeg_inv
      (stackedAdjointMatrix k T D_max H_fx H_gy cs)
      (stackedAdjointMatrix_entry_bound k T D_max H_fx H_gy r_max cs hr_max hk_pos)
      hker_adj hgeom

end Smale5
