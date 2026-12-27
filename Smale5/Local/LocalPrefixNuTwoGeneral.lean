/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.LocalValuationExtension

/-! # Discriminant order two in arbitrary degree

Splitting the reduction and lifting its coprime factors gives local estimates in every
degree. These estimates also cover residue characteristic two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain
open NumberField

namespace Smale5

private abbrev QbarNu2Gen := AlgebraicClosure ℚ

/-! ### 1. Quadruple-Root Obstruction (`X^3 ∣ Δ`) for All `d ≥ 4` -/

/-- **Quadruple-Root Obstruction**:
For all `d ≥ 4` and any `G : Polynomial (Polynomial K)` with `X ∣ G.coeff 0`, `X ∣ G.coeff 1`,
`X ∣ G.coeff 2`, and `X ∣ G.coeff 3`, every entry in rows `0, 1, 2` of the Sylvester matrix of
`(G, G')` is divisible by `X`, hence `X^3 ∣ G.resultant G.derivative d (d - 1)`. -/
theorem X_cube_dvd_resultant_of_quad {K : Type*} [Field K]
    {d : ℕ} {G : Polynomial (Polynomial K)}
    (hd : 4 ≤ d)
    (h0 : (Polynomial.X : Polynomial K) ∣ G.coeff 0)
    (h1 : (Polynomial.X : Polynomial K) ∣ G.coeff 1)
    (h2 : (Polynomial.X : Polynomial K) ∣ G.coeff 2)
    (h3 : (Polynomial.X : Polynomial K) ∣ G.coeff 3) :
    (Polynomial.X : Polynomial K) ^ 3 ∣ G.resultant G.derivative d (d - 1) := by
  have hd0 : (Polynomial.X : Polynomial K) ∣ G.derivative.coeff 0 := by
    rw [Polynomial.coeff_derivative]; simpa using h1
  have hd1 : (Polynomial.X : Polynomial K) ∣ G.derivative.coeff 1 := by
    rw [Polynomial.coeff_derivative]; exact dvd_mul_of_dvd_left h2 _
  have hd2 : (Polynomial.X : Polynomial K) ∣ G.derivative.coeff 2 := by
    rw [Polynomial.coeff_derivative]; exact dvd_mul_of_dvd_left h3 _
  have hrow : ∀ (i : Fin (d + (d - 1))), i.val ≤ 2 →
      ∀ j : Fin (d + (d - 1)), (Polynomial.X : Polynomial K) ∣
        Polynomial.sylvester G G.derivative d (d - 1) i j := by
    intro i hi j
    simp only [Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Fin.addCases_left, Set.mem_Icc]
      split_ifs with hmem
      · have hdiff : i.val - j₁.val = 0 ∨ i.val - j₁.val = 1 ∨ i.val - j₁.val = 2 := by omega
        rcases hdiff with h | h | h <;> rw [h]
        · exact hd0
        · exact hd1
        · exact hd2
      · exact dvd_zero _
    · simp only [Fin.addCases_right, Set.mem_Icc]
      split_ifs with hmem
      · have hdiff : i.val - j₁.val = 0 ∨ i.val - j₁.val = 1 ∨ i.val - j₁.val = 2 := by omega
        rcases hdiff with h | h | h <;> rw [h]
        · exact h0
        · exact h1
        · exact h2
      · exact dvd_zero _
  change (Polynomial.X : Polynomial K) ^ 3 ∣ (Polynomial.sylvester G G.derivative d (d - 1)).det
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine dvd_mul_of_dvd_right ?_ _
  let r0 : Fin (d + (d - 1)) := ⟨0, by omega⟩
  let r1 : Fin (d + (d - 1)) := ⟨1, by omega⟩
  let r2 : Fin (d + (d - 1)) := ⟨2, by omega⟩
  have hr01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hr02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r0, r2] at this; omega
  have hr12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
  let S : Finset (Fin (d + (d - 1))) := {r0, r1, r2}
  have hS_dvd : (∏ i ∈ S, (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i) ∣
      ∏ i : Fin (d + (d - 1)), (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i :=
    Finset.prod_dvd_prod_of_subset S Finset.univ _ (Finset.subset_univ S)
  refine dvd_trans ?_ hS_dvd
  have hprodS : ∏ i ∈ S, (Polynomial.sylvester G G.derivative d (d - 1)).transpose (σ i) i =
      Polynomial.sylvester G G.derivative d (d - 1) r0 (σ r0) *
      Polynomial.sylvester G G.derivative d (d - 1) r1 (σ r1) *
      Polynomial.sylvester G G.derivative d (d - 1) r2 (σ r2) := by
    have h0_notin : r0 ∉ ({r1, r2} : Finset (Fin (d + (d - 1)))) := by simp [hr01, hr02]
    have h1_notin : r1 ∉ ({r2} : Finset (Fin (d + (d - 1)))) := by simp [hr12]
    change ∏ i ∈ insert r0 (insert r1 {r2}), _ = _
    rw [Finset.prod_insert h0_notin, Finset.prod_insert h1_notin, Finset.prod_singleton, mul_assoc]
    rfl
  rw [hprodS, show (Polynomial.X : Polynomial K) ^ 3 = Polynomial.X * Polynomial.X * Polynomial.X by ring]
  exact mul_dvd_mul (mul_dvd_mul (hrow r0 (by simp [r0]) (σ r0)) (hrow r1 (by simp [r1]) (σ r1)))
    (hrow r2 (by simp [r2]) (σ r2))

/-! ### 2. Field-Level Mod-`X^3` Hensel Lifting and Helper Identities -/

/-- **Field-Level Mod-`X^3` Hensel Lifting**:
Applying `hensel_lift_mod_X_pow` with the trivial valuation `1`, any coprime splitting
`G(0, Y) = F₀ * H₀` (`Res(F₀, H₀) ≠ 0`) lifts to `G ≡ F * H (mod X^3)` over `L[T][Y]`. -/
theorem field_hensel_lift_mod_X_cube {L : Type*} [Field L]
    {G : Polynomial (Polynomial L)} {F₀ H₀ : Polynomial L} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hGmon : G.Monic) (hGdeg : G.natDegree = m + n)
    (hF₀m : F₀.Monic) (hH₀m : H₀.Monic)
    (hF₀d : F₀.natDegree = m) (hH₀d : H₀.natDegree = n)
    (hsplit : G.map (Polynomial.evalRingHom 0) = F₀ * H₀)
    (hres : F₀.resultant H₀ m n ≠ 0) :
    ∃ F H : Polynomial (Polynomial L),
      F.Monic ∧ F.natDegree = m ∧
      H.Monic ∧ H.natDegree = n ∧
      F.map (Polynomial.evalRingHom 0) = F₀ ∧
      H.map (Polynomial.evalRingHom 0) = H₀ ∧
      ∀ j, (Polynomial.X : Polynomial L) ^ 3 ∣ G.coeff j - (F * H).coeff j := by
  classical
  let v1 : Valuation L (WithZero (Multiplicative ℤ)) := 1
  have hv1_le : ∀ x : L, v1 x ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero]; exact zero_le
    · rw [show v1 x = 1 from Valuation.one_apply_of_ne_zero hx]
  have hv1_res : v1 (F₀.resultant H₀ m n) = 1 := Valuation.one_apply_of_ne_zero hres
  obtain ⟨F, H, hFm, hFd, hHm, hHd, _, _, hF0, hH0, hcongr⟩ :=
    hensel_lift_mod_X_pow v1 hm hn hGmon hGdeg (fun _ _ => hv1_le _)
      hF₀m hH₀m hF₀d hH₀d (fun _ => hv1_le _) (fun _ => hv1_le _) hsplit hv1_res 3 (by omega)
  exact ⟨F, H, hFm, hFd, hHm, hHd, hF0, hH0, hcongr⟩

section SplitValuationHelpers

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

private lemma map_resultant_ringHom_gen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n : ℕ) :
    f (Polynomial.resultant p q m n) = Polynomial.resultant (p.map f) (q.map f) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, apply_ite f, map_zero, Polynomial.coeff_map]
  · simp only [Fin.addCases_right, apply_ite f, map_zero, Polynomial.coeff_map]

private lemma coeff_mul_one_gen (p q : Polynomial L) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]

private lemma coeff_mul_two_gen (p q : Polynomial L) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

private lemma pow_le_pow_of_le_one_gen {x : Γ₀} (hx : x ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc x ^ a * x ^ k ≤ x ^ a * 1 ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left' hx k) zero_le
    _ = x ^ a := by simp

private def liftUniIntGen (p : Polynomial L) (hp : ∀ j, w (p.coeff j) ≤ 1) : Polynomial w.integer :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ⟨p.coeff j, hp j⟩

private lemma map_liftUniIntGen (p : Polynomial L) (hp : ∀ j, w (p.coeff j) ≤ 1) :
    (liftUniIntGen w p hp).map w.integer.subtype = p := by
  ext j
  rw [Polynomial.coeff_map]
  simp only [liftUniIntGen, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ p.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    · intro i hi
      have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

private lemma val_resultant_le_val_deriv_eval_gen {F₀ : Polynomial L} {m : ℕ} {a : L}
    (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ m) (hFv : ∀ j, w (F₀.coeff j) ≤ 1)
    (ha : w a ≤ 1) (hroot : F₀.eval a = 0) :
    w (F₀.resultant F₀.derivative m (m - 1)) ≤ w (F₀.derivative.eval a) := by
  let Fi := liftUniIntGen w F₀ hFv
  have hinj : Function.Injective w.integer.subtype := Subtype.val_injective
  have hFi_deg : Fi.natDegree ≤ m := by
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj Fi
    rw [map_liftUniIntGen] at h1; omega
  have hDi_deg : Fi.derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le Fi) (by omega)
  obtain ⟨Ui, Vi, _, _, hbez⟩ :=
    sylvester_bezout_identity (by omega : 1 ≤ m + (m - 1)) hFi_deg hDi_deg
  have hbez_L := congrArg (Polynomial.map w.integer.subtype) hbez
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    ← Polynomial.derivative_map, map_liftUniIntGen, map_resultant_ringHom_gen,
    ← Polynomial.derivative_map, map_liftUniIntGen] at hbez_L
  have hev := congrArg (Polynomial.eval a) hbez_L
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hroot, mul_zero,
    zero_add] at hev
  rw [← hev, map_mul]
  have hV_val : w ((Vi.map w.integer.subtype).eval a) ≤ 1 := by
    rw [Polynomial.eval_eq_sum_range]
    refine val_finset_sum_le w _ _ fun j _ => ?_
    rw [map_mul, map_pow, Polynomial.coeff_map]
    calc w (Vi.coeff j : L) * w a ^ j ≤ 1 * 1 ^ j :=
          mul_le_mul' (Vi.coeff j).2 (pow_le_pow_left' ha j)
      _ = 1 := by simp
  calc w ((Vi.map w.integer.subtype).eval a) * w (F₀.derivative.eval a)
      ≤ 1 * w (F₀.derivative.eval a) := mul_le_mul_of_nonneg_right hV_val zero_le
    _ = w (F₀.derivative.eval a) := one_mul _

/-- Helper: `(X - C γ)^k` has `resultant` against `Q₀` equal to `(Q₀.eval γ)^k`. -/
private lemma resultant_X_sub_C_pow_left (γ : L) (k : ℕ) (Q₀ : Polynomial L) (n : ℕ)
    (hQ : Q₀.natDegree ≤ n) :
    ((Polynomial.X - Polynomial.C γ) ^ k).resultant Q₀ k n = (Q₀.eval γ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Polynomial.resultant_one_left]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hdeg1 : (Polynomial.X - Polynomial.C γ).natDegree = 1 := Polynomial.natDegree_X_sub_C γ
    have hdegk : ((Polynomial.X - Polynomial.C γ) ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow, hdeg1, mul_one]
    have hmul := Polynomial.resultant_mul_left ((Polynomial.X - Polynomial.C γ) ^ k)
      (Polynomial.X - Polynomial.C γ) Q₀ n hQ
    rw [hdegk, hdeg1] at hmul
    rw [hmul, ih, Polynomial.resultant_X_sub_C_left Q₀ n γ hQ]

/-- Helper: if `Q₀ = linProd S` has `y₀ ∈ S` and all elements of `S` are `w`-integral, and `γ` is
`w`-integral, then `w (Q₀.eval γ) ≤ w (y₀ - γ)`. -/
private lemma val_linProd_eval_le_of_mem {S : Multiset L} {y₀ γ : L}
    (hS : ∀ a ∈ S, w a ≤ 1) (hγ : w γ ≤ 1) (hy : y₀ ∈ S) :
    w ((linProd S).eval γ) ≤ w (y₀ - γ) := by
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [linProd_cons, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    map_mul, show γ - y₀ = -(y₀ - γ) by ring, Valuation.map_neg]
  have hS'_le : w ((linProd S').eval γ) ≤ 1 := by
    rw [linProd_eval]
    have hprod : ∀ T : Multiset L, (∀ a ∈ T, w a ≤ 1) → w ((T.map fun a => γ - a).prod) ≤ 1 := by
      intro T
      induction T using Multiset.induction_on with
      | empty => intro _; simp
      | cons a T ih =>
        intro hT
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
        have ha : w (γ - a) ≤ 1 :=
          le_trans (w.map_sub _ _) (max_le hγ (hT a (Multiset.mem_cons_self a T)))
        calc w (γ - a) * w ((T.map fun x => γ - x).prod)
            ≤ 1 * 1 := mul_le_mul' ha (ih fun x hx => hT x (Multiset.mem_cons_of_mem hx))
          _ = 1 := one_mul 1
    exact hprod S' (fun a ha => hS a (Multiset.mem_cons_of_mem ha))
  calc w (y₀ - γ) * w ((linProd S').eval γ)
      ≤ w (y₀ - γ) * 1 := mul_le_mul_of_nonneg_left hS'_le zero_le
    _ = w (y₀ - γ) := mul_one _

/-- Helper: adjust the second degree parameter of `resultant f g m _` for monic `f`. -/
private lemma resultant_monic_right_deg_gen {R : Type*} [CommRing R] {f g : R[X]} {m n₁ n₂ : ℕ}
    (hf : f.Monic) (hfm : f.natDegree = m) (h1 : g.natDegree ≤ n₁) (h2 : n₁ ≤ n₂) :
    f.resultant g m n₂ = f.resultant g m n₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Polynomial.resultant_add_right_deg f g m n₁ k h1]
  have hfc : f.coeff m = 1 := by rw [← hfm]; exact hf.leadingCoeff
  rw [hfc, one_pow, one_mul]

/-- Shift invariance of the discriminant `Res(f, f', d, d-1)` for a monic polynomial `f` of degree `d`. -/
private lemma resultant_comp_X_add_C_monic {R : Type*} [CommRing R] [IsDomain R]
    (c : R) (f : Polynomial R) (d : ℕ) (hfm : f.Monic) (hfd : f.natDegree = d) :
    (f.comp (Polynomial.X + Polynomial.C c)).resultant
      (f.comp (Polynomial.X + Polynomial.C c)).derivative d (d - 1) =
    f.resultant f.derivative d (d - 1) := by
  have hXc_mon : (Polynomial.X + Polynomial.C c : Polynomial R).Monic := Polynomial.monic_X_add_C c
  have hXc_deg : (Polynomial.X + Polynomial.C c : Polynomial R).natDegree = 1 :=
    Polynomial.natDegree_X_add_C c
  have hf₁m : (f.comp (Polynomial.X + Polynomial.C c)).Monic :=
    hfm.comp hXc_mon (by rw [hXc_deg]; decide)
  have hf₁d : (f.comp (Polynomial.X + Polynomial.C c)).natDegree = d := by
    rw [Polynomial.natDegree_comp, hfd, hXc_deg, mul_one]
  have hderiv : (f.comp (Polynomial.X + Polynomial.C c)).derivative =
      f.derivative.comp (Polynomial.X + Polynomial.C c) := by
    simp [Polynomial.derivative_comp]
  have hf₁_eq : f.comp (Polynomial.X + Polynomial.C c) = Polynomial.taylor c f := by
    simp [Polynomial.taylor_apply]
  have hD₁_eq : (f.comp (Polynomial.X + Polynomial.C c)).derivative =
      Polynomial.taylor c f.derivative := by
    simp [hderiv, Polynomial.taylor_apply]
  rw [resultant_monic_right_deg_gen hf₁m hf₁d (le_refl _)
    (by rw [← hf₁d]; exact Polynomial.natDegree_derivative_le _)]
  rw [resultant_monic_right_deg_gen hfm hfd (le_refl _)
    (by rw [← hfd]; exact Polynomial.natDegree_derivative_le _)]
  have hL : (f.comp (Polynomial.X + Polynomial.C c)).resultant
      (f.comp (Polynomial.X + Polynomial.C c)).derivative d
      (f.comp (Polynomial.X + Polynomial.C c)).derivative.natDegree =
      (f.comp (Polynomial.X + Polynomial.C c)).resultant
      (f.comp (Polynomial.X + Polynomial.C c)).derivative := by rw [← hf₁d]
  have hR : f.resultant f.derivative d f.derivative.natDegree =
      f.resultant f.derivative := by rw [← hfd]
  rw [hL, hR, hD₁_eq, hf₁_eq]
  exact Polynomial.resultant_taylor f f.derivative c

/-- Helper: shifting a bivariate polynomial `G` by `Y ↦ Y + γ` preserves monicity, degree,
`w`-integrality (when `w γ ≤ 1`), and discriminant resultant. -/

private lemma shift_biv_invariance {d : ℕ} {G : Polynomial (Polynomial L)} {γ : L}
    (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, w ((G.coeff j).coeff k) ≤ 1) (hγ : w γ ≤ 1) :
    let G₁ : Polynomial (Polynomial L) := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))
    G₁.Monic ∧ G₁.natDegree = d ∧
    (∀ j k, w ((G₁.coeff j).coeff k) ≤ 1) ∧
    G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) ∧
    G₁.map (Polynomial.evalRingHom 0) =
      (G.map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C γ) := by
  intro G₁
  have hlin_mon : (Polynomial.X + Polynomial.C (Polynomial.C γ) : Polynomial (Polynomial L)).Monic :=
    Polynomial.monic_X_add_C (Polynomial.C γ)
  have hlin_deg : (Polynomial.X + Polynomial.C (Polynomial.C γ) : Polynomial (Polynomial L)).natDegree = 1 :=
    Polynomial.natDegree_X_add_C (Polynomial.C γ)
  have hG₁_mon : G₁.Monic := hmon.comp hlin_mon (by rw [hlin_deg]; omega)
  have hG₁_deg : G₁.natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, hlin_deg, mul_one]
  have hG₁_v : ∀ j k, w ((G₁.coeff j).coeff k) ≤ 1 := by
    intro j k
    have hpow_v : ∀ m : ℕ, ∀ i r, w (((Polynomial.X + Polynomial.C (Polynomial.C γ) : Polynomial (Polynomial L)) ^ m).coeff i |>.coeff r) ≤ 1 := by
      intro m
      induction m with
      | zero =>
        intro i r
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> simp [zero_le]
        · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
      | succ m ih =>
        intro i r
        rw [pow_succ, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
        refine val_finset_sum_le w _ _ fun x _ => ?_
        have hlin_v : ∀ q t, w (((Polynomial.X + Polynomial.C (Polynomial.C γ) : Polynomial (Polynomial L)).coeff q).coeff t) ≤ 1 := by
          intro q t
          rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add]
          refine le_trans (w.map_add _ _) (max_le ?_ ?_)
          · split_ifs
            · rw [Polynomial.coeff_one]; split_ifs <;> simp [zero_le]
            · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
          · split_ifs
            · rw [Polynomial.coeff_C]; split_ifs
              · exact hγ
              · rw [map_zero]; exact zero_le
            · rw [Polynomial.coeff_zero, map_zero]; exact zero_le
        exact val_poly_mul_le_one w (ih x.1) (hlin_v x.2) r
    have hcomp : G₁ = ∑ m ∈ Finset.range (G.natDegree + 1),
        Polynomial.C (G.coeff m) * (Polynomial.X + Polynomial.C (Polynomial.C γ)) ^ m := by
      simp only [G₁, Polynomial.comp, Polynomial.eval₂_eq_sum_range]
    rw [hcomp, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine val_finset_sum_le w _ _ fun m _ => ?_
    rw [Polynomial.coeff_C_mul]
    exact val_poly_mul_le_one w (hG m) (hpow_v m j) k
  have hG₁_res : G₁.resultant G₁.derivative d (d - 1) = G.resultant G.derivative d (d - 1) :=
    resultant_comp_X_add_C_monic (Polynomial.C γ) G d hmon hdeg
  have hG₁_zero : G₁.map (Polynomial.evalRingHom 0) =
      (G.map (Polynomial.evalRingHom 0)).comp (Polynomial.X + Polynomial.C γ) := by
    change (G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))).map (Polynomial.evalRingHom 0) = _
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hCγ : (Polynomial.evalRingHom 0) (Polynomial.C γ) = γ := by
      change (Polynomial.C γ).eval 0 = γ; simp
    rw [hCγ]
  exact ⟨hG₁_mon, hG₁_deg, hG₁_v, hG₁_res, hG₁_zero⟩

/-- Helper: `linProd R` has nonzero discriminant whenever `R.Nodup`. -/
private lemma linProd_resultant_deriv_ne_zero_of_nodup {R : Multiset L}
    (hnd : R.Nodup) :
    (linProd R).resultant (linProd R).derivative R.card (R.card - 1) ≠ 0 := by
  induction R using Multiset.induction_on with
  | empty =>
    rw [linProd_zero, Multiset.card_zero]; simp
  | cons a R ih =>
    rw [Multiset.nodup_cons] at hnd
    obtain ⟨ha_not, hR_nd⟩ := hnd
    rw [linProd_cons, Multiset.card_cons]
    have hprod := resultant_mul_deriv (F := Polynomial.X - Polynomial.C a) (H := linProd R)
      (m := 1) (n := R.card) (le_refl 1) (Polynomial.monic_X_sub_C a) (linProd_monic R)
      (Polynomial.natDegree_X_sub_C a) (linProd_natDegree R)
    rw [add_comm 1 R.card] at hprod
    rw [hprod]
    have h1 : (Polynomial.X - Polynomial.C a).resultant (Polynomial.X - Polynomial.C a).derivative 1 0 = 1 := by
      have hd : (Polynomial.X - Polynomial.C a).derivative = 1 := by simp
      rw [hd]; simp
    have h2 : (Polynomial.X - Polynomial.C a).resultant (linProd R) 1 R.card = (linProd R).eval a :=
      Polynomial.resultant_X_sub_C_left (linProd R) R.card a (le_of_eq (linProd_natDegree R))
    have h2_ne : (linProd R).eval a ≠ 0 := by
      rw [linProd_eval]
      intro h0
      obtain ⟨b, hbR, hab⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact ha_not (by rwa [sub_eq_zero.mp hab])
    rw [h1, h2]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero) (ih hR_nd))
      (pow_ne_zero 2 h2_ne)

/-- Helper: if `linProd R` has `Res(linProd R, (linProd R)', R.card, R.card - 1) = 0`, then
there exists a repeated root `γ ∈ R` with `2 ≤ R.count γ`. -/
private lemma exists_repeated_root_of_resultant_zero [DecidableEq L] {R : Multiset L}
    (h0 : (linProd R).resultant (linProd R).derivative R.card (R.card - 1) = 0) :
    ∃ γ ∈ R, 2 ≤ R.count γ := by
  by_contra hall
  push Not at hall
  have hnd : R.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ R
    · have := hall a ha; omega
    · rw [Multiset.count_eq_zero.mpr ha]; omega
  exact linProd_resultant_deriv_ne_zero_of_nodup hnd h0

/-- Helper: `linProd (R.filter (· = γ)) = (X - C γ) ^ (R.count γ)`. -/
private lemma filter_eq_replicate_count {α : Type*} [DecidableEq α] (R : Multiset α) (γ : α)
    [DecidablePred (· = γ)] :
    R.filter (· = γ) = Multiset.replicate (R.count γ) γ := by
  ext x
  rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases h : x = γ
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma card_filter_eq_count {α : Type*} [DecidableEq α] (R : Multiset α) (γ : α)
    [DecidablePred (· = γ)] :
    (R.filter (· = γ)).card = R.count γ := by
  rw [filter_eq_replicate_count, Multiset.card_replicate]

private lemma linProd_filter_eq [DecidableEq L] (R : Multiset L) (γ : L) :
    linProd (R.filter (· = γ)) = (Polynomial.X - Polynomial.C γ) ^ (R.count γ) := by
  rw [filter_eq_replicate_count, linProd, Multiset.map_replicate, Multiset.prod_replicate]

/-- Helper: `linProd R = (X - C γ) ^ (R.count γ) * linProd (R.filter (· ≠ γ))`. -/
private lemma linProd_split_root [DecidableEq L] (R : Multiset L) (γ : L) :
    linProd R = (Polynomial.X - Polynomial.C γ) ^ (R.count γ) * linProd (R.filter (· ≠ γ)) := by
  have hR : R = R.filter (· = γ) + R.filter (· ≠ γ) := (Multiset.filter_add_not (· = γ) R).symm
  conv_lhs => rw [hR, linProd_add, linProd_filter_eq]

/-- Helper: `((X - C γ) ^ k).comp (X + C γ) = X ^ k`. -/
private lemma X_sub_C_pow_comp_add (γ : L) (k : ℕ) :
    ((Polynomial.X - Polynomial.C γ) ^ k).comp (Polynomial.X + Polynomial.C γ) =
      Polynomial.X ^ k := by
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  ring

/-- Helper: `(linProd S).comp (X + C γ) = linProd (S.map (· - γ))`. -/
private lemma linProd_comp_add (S : Multiset L) (γ : L) :
    (linProd S).comp (Polynomial.X + Polynomial.C γ) = linProd (S.map (· - γ)) := by
  induction S using Multiset.induction_on with
  | empty => simp [linProd]
  | cons a S ih =>
    rw [linProd_cons, Polynomial.mul_comp, ih, Multiset.map_cons, linProd_cons]
    congr 1
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
    ring

/-- Helper: `(F.resultant F.derivative 3 2).coeff 0 = 0`, `.coeff 1 = 0`, and
`.coeff 2 = 27 * ((F.coeff 0).coeff 1)^2` when `F` is monic of degree `3` with `F(0, Y) = Y^3`. -/
private lemma cubic_triple_root_disc_coeffs {F : Polynomial (Polynomial L)}
    (hFm : F.Monic) (hFd : F.natDegree = 3)
    (hF0 : F.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 3) :
    (F.resultant F.derivative 3 2).coeff 0 = 0 ∧
    (F.resultant F.derivative 3 2).coeff 1 = 0 ∧
    (F.resultant F.derivative 3 2).coeff 2 = 27 * ((F.coeff 0).coeff 1) ^ 2 := by
  have hF_eq : F = Polynomial.X ^ 3 + Polynomial.C (F.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (F.coeff 1) * Polynomial.X + Polynomial.C (F.coeff 0) := by
    ext j
    have hlc : F.coeff 3 = 1 := by rw [← hFd]; exact hFm.leadingCoeff
    rcases j with _ | _ | _ | _ | j'
    · simp
    · simp
    · simp
    · simp [hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j' + 4)]
      simp [Polynomial.coeff_X_pow]
  set A := F.coeff 2
  set B := F.coeff 1
  set C := F.coeff 0
  have hA0 : A.coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial L => p.coeff 2) hF0
    rw [Polynomial.coeff_map] at h
    change A.eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hB0 : B.coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial L => p.coeff 1) hF0
    rw [Polynomial.coeff_map] at h
    change B.eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hC0 : C.coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial L => p.coeff 0) hF0
    rw [Polynomial.coeff_map] at h
    change C.eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hΔ : F.resultant F.derivative 3 2 =
      4 * A ^ 3 * C - A ^ 2 * B ^ 2 - 18 * A * B * C + 4 * B ^ 3 + 27 * C ^ 2 := by
    have h := resultant_monic_cubic_deriv A B C
    dsimp only at h
    rwa [← hF_eq] at h
  -- Helper: if `p.coeff 0 = 0` and `q.coeff 0 = 0`, then `(p * q).coeff 0 = 0` and `(p * q).coeff 1 = 0`.
  have hmul2 : ∀ p q : Polynomial L, p.coeff 0 = 0 → q.coeff 0 = 0 →
      (p * q).coeff 0 = 0 ∧ (p * q).coeff 1 = 0 := fun p q hp hq =>
    ⟨by rw [Polynomial.mul_coeff_zero, hp, zero_mul], by rw [coeff_mul_one_gen, hp, hq]; ring⟩
  have hmul3 : ∀ p q r : Polynomial L, p.coeff 0 = 0 → q.coeff 0 = 0 → r.coeff 0 = 0 →
      (p * q * r).coeff 0 = 0 ∧ (p * q * r).coeff 1 = 0 ∧ (p * q * r).coeff 2 = 0 := by
    intro p q r hp hq hr
    have hpq := hmul2 p q hp hq
    exact ⟨by rw [Polynomial.mul_coeff_zero, hpq.1, zero_mul],
      by rw [coeff_mul_one_gen, hpq.1, hpq.2, hr]; ring,
      by rw [coeff_mul_two_gen, hpq.1, hpq.2, hr]; ring⟩
  have hA3C := hmul3 A (A * A) C hA0 (hmul2 A A hA0 hA0).1 hC0
  have hA2B2 := hmul3 A A (B * B) hA0 hA0 (hmul2 B B hB0 hB0).1
  have hABC := hmul3 A B C hA0 hB0 hC0
  have hB3 := hmul3 B B B hB0 hB0 hB0
  have hC2 := hmul2 C C hC0 hC0
  have hrew1 : (4 : Polynomial L) * A ^ 3 * C = Polynomial.C 4 * (A * (A * A) * C) := by
    rw [show (4 : Polynomial L) = Polynomial.C 4 from rfl]; ring
  have hrew2 : A ^ 2 * B ^ 2 = A * A * (B * B) := by ring
  have hrew3 : (18 : Polynomial L) * A * B * C = Polynomial.C 18 * (A * B * C) := by
    rw [show (18 : Polynomial L) = Polynomial.C 18 from rfl]; ring
  have hrew4 : (4 : Polynomial L) * B ^ 3 = Polynomial.C 4 * (B * B * B) := by
    rw [show (4 : Polynomial L) = Polynomial.C 4 from rfl]; ring
  have hrew5 : (27 : Polynomial L) * C ^ 2 = Polynomial.C 27 * (C * C) := by
    rw [show (27 : Polynomial L) = Polynomial.C 27 from rfl]; ring
  rw [hΔ, hrew1, hrew2, hrew3, hrew4, hrew5]
  refine ⟨?_, ?_, ?_⟩
  · simp [Polynomial.coeff_add, Polynomial.coeff_sub,
      hA3C.1, hA2B2.1, hABC.1, hB3.1, hC2.1]
  · simp [Polynomial.coeff_add, Polynomial.coeff_sub,
      hA3C.2.1, hA2B2.2.1, hABC.2.1, hB3.2.1, hC2.2]
  · have hC2_2 : (C * C).coeff 2 = C.coeff 1 ^ 2 := by rw [coeff_mul_two_gen, hC0]; ring
    simp [Polynomial.coeff_add, Polynomial.coeff_sub,
      hA3C.2.2, hA2B2.2.2, hABC.2.2, hB3.2.2, hC2_2]

/-- Helper: `(F.resultant F.derivative 2 1).coeff 0 = 0` and
`.coeff 1 = 4 * (F.coeff 0).coeff 1` when `F` is monic of degree `2` with `F(0, Y) = Y^2`. -/
private lemma quad_double_root_disc_coeffs {F : Polynomial (Polynomial L)}
    (hFm : F.Monic) (hFd : F.natDegree = 2)
    (hF0 : F.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 2) :
    (F.resultant F.derivative 2 1).coeff 0 = 0 ∧
    (F.resultant F.derivative 2 1).coeff 1 = 4 * (F.coeff 0).coeff 1 := by
  have hF_eq : F = Polynomial.X ^ 2 + Polynomial.C (F.coeff 1) * Polynomial.X +
      Polynomial.C (F.coeff 0) := by
    ext j
    have hlc : F.coeff 2 = 1 := by rw [← hFd]; exact hFm.leadingCoeff
    rcases j with _ | _ | _ | j'
    · simp
    · simp
    · simp [hlc]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j' + 3)]
      simp [Polynomial.coeff_X_pow]
  have hΔ : F.resultant F.derivative 2 1 = 4 * F.coeff 0 - (F.coeff 1) ^ 2 := by
    have h := resultant_monic_quadratic_deriv (F.coeff 1) (F.coeff 0)
    dsimp only at h
    rw [← hF_eq] at h
    rw [h]; ring
  have hC0 : (F.coeff 0).coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial L => p.coeff 0) hF0
    rw [Polynomial.coeff_map] at h
    change (F.coeff 0).eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  have hB0 : (F.coeff 1).coeff 0 = 0 := by
    have h := congrArg (fun p : Polynomial L => p.coeff 1) hF0
    rw [Polynomial.coeff_map] at h
    change (F.coeff 1).eval 0 = _ at h
    rw [← Polynomial.coeff_zero_eq_eval_zero] at h
    simpa [Polynomial.coeff_X_pow] using h
  rw [hΔ, show (4 : Polynomial L) * F.coeff 0 = Polynomial.C 4 * F.coeff 0 from rfl, sq]
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, hC0, hB0]; ring
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_mul_one_gen, hB0]; ring

/-! ### 3. Core Split-Field `ν = 2` Nonsingular Valuation Inequality (`w (δ_2) ≤ w (G'(0, y 0))`) -/

/-- **Core Split-Field `ν = 2` Nonsingular Valuation Inequality (All `d ≥ 1`)**:
Over any char-0 field `L` with valuation `w : Valuation L Γ₀`, if `G ∈ O_w[T][Y]` is monic of
degree `d ≥ 1` with `G(0, Y)` splitting completely over `L`, exact discriminant order `ν = 2`,
and `y₀ ∈ L` is a simple root of `G(0, Y)` (`G(0, y₀) = 0`, `G'(0, y₀) ≠ 0`), then:
`w ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ w ((G.map (evalRingHom 0)).derivative.eval y₀)`. -/
theorem local_nu_two_nonsingular_split_val_le [CharZero L]
    {d : ℕ} {G : Polynomial (Polynomial L)} {y₀ : L}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, w ((G.coeff j).coeff k) ≤ 1)
    (hsplits : (G.map (Polynomial.evalRingHom 0)).Splits)
    (hΔ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hy₀_root : (G.map (Polynomial.evalRingHom 0)).eval y₀ = 0)
    (hy₀_ns : (G.map (Polynomial.evalRingHom 0)).derivative.eval y₀ ≠ 0) :
    w ((G.resultant G.derivative d (d - 1)).coeff 2) ≤
      w ((G.map (Polynomial.evalRingHom 0)).derivative.eval y₀) := by
  classical
  set G0 : Polynomial L := G.map (Polynomial.evalRingHom 0)
  have hG0_mon : G0.Monic := hmon.map (Polynomial.evalRingHom 0)
  have hG0_deg : G0.natDegree = d := by
    have hlc : G.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    have hle : G0.natDegree ≤ d := by rw [← hdeg]; exact Polynomial.natDegree_map_le
    have hge : d ≤ G0.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hlc, map_one]; exact one_ne_zero
    omega
  have hG0_v : ∀ j, w (G0.coeff j) ≤ 1 := by
    intro j; rw [Polynomial.coeff_map]
    change w ((G.coeff j).eval 0) ≤ 1
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hG j 0
  set R : Multiset L := G0.roots
  have hR_card : R.card = d := by rw [← hG0_deg]; exact (hsplits.natDegree_eq_card_roots).symm
  have hG0_prod : G0 = linProd R := by
    have h := hsplits.eq_prod_roots
    rw [hG0_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hR_int : ∀ a ∈ R, w a ≤ 1 := fun a ha =>
    val_root_le_one_of_monic w hG0_mon hG0_v ((Polynomial.mem_roots hG0_mon.ne_zero).mp ha)
  have hy₀_mem : y₀ ∈ R := (Polynomial.mem_roots hG0_mon.ne_zero).mpr hy₀_root
  have hy₀_int : w y₀ ≤ 1 := hR_int y₀ hy₀_mem
  -- Every root `γ ∈ R` with `2 ≤ R.count γ` satisfies `γ ≠ y₀` and `R.count γ ≤ 3`.
  have hrep_ne_y0 : ∀ γ ∈ R, 2 ≤ R.count γ → γ ≠ y₀ := by
    intro γ _ hcnt heq
    subst heq
    apply hy₀_ns
    have hsp := linProd_split_root R γ
    rw [← hG0_prod] at hsp
    have hge2 : R.count γ = (R.count γ - 2) + 2 := by omega
    rw [hsp, hge2, pow_add, sq, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_mul]
    simp [Polynomial.eval_add, Polynomial.eval_mul]
  have hcount_le_three : ∀ γ ∈ R, R.count γ ≤ 3 := by
    intro γ hγ
    by_contra hgt
    push Not at hgt
    have hγ_int : w γ ≤ 1 := hR_int γ hγ
    obtain ⟨_, hG₁_deg, _, hG₁_res, hG₁_zero⟩ := shift_biv_invariance w hmon hdeg hG hγ_int
    set G₁ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))
    have hG₁_0 : G₁.map (Polynomial.evalRingHom 0) =
        Polynomial.X ^ (R.count γ) * linProd ((R.filter (· ≠ γ)).map (· - γ)) := by
      rw [hG₁_zero]; change G0.comp (Polynomial.X + Polynomial.C γ) = _; rw [hG0_prod, linProd_split_root R γ, Polynomial.mul_comp,
        X_sub_C_pow_comp_add, linProd_comp_add]
    have hdvd4 : ∀ j < 4, (Polynomial.X : Polynomial L) ∣ G₁.coeff j := by
      intro j hj
      rw [Polynomial.X_dvd_iff]
      have h := congrArg (fun p : Polynomial L => p.coeff j) hG₁_0
      rw [Polynomial.coeff_map] at h
      change (G₁.coeff j).eval 0 = _ at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      rw [h, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega : ¬ R.count γ ≤ j)]
    have hd4 : 4 ≤ d := by
      have := Multiset.count_le_card γ R
      omega
    have hX3 : (Polynomial.X : Polynomial L) ^ 3 ∣ G₁.resultant G₁.derivative d (d - 1) :=
      X_cube_dvd_resultant_of_quad hd4 (hdvd4 0 (by omega)) (hdvd4 1 (by omega))
        (hdvd4 2 (by omega)) (hdvd4 3 (by omega))
    rw [hG₁_res] at hX3
    exact hΔ₂ ((Polynomial.X_pow_dvd_iff.mp hX3) 2 (by omega))
  -- Reusable handler for a triple root `γ ∈ R` (`R.count γ = 3`).
  have htriple_case : ∀ γ ∈ R, R.count γ = 3 →
      w ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ w (G0.derivative.eval y₀) := by
    intro γ hγ hcnt3
    have hγ_int : w γ ≤ 1 := hR_int γ hγ
    have hγ_ne : γ ≠ y₀ := hrep_ne_y0 γ hγ (by omega)
    let S : Multiset L := R.filter (· ≠ γ)
    have hS_int : ∀ a ∈ S, w a ≤ 1 := fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
    have hy₀_S : y₀ ∈ S := Multiset.mem_filter.mpr ⟨hy₀_mem, hγ_ne.symm⟩
    have hS_card : S.card = d - 3 := by
      have hadd := congrArg Multiset.card (Multiset.filter_add_not (· = γ) R)
      rw [Multiset.card_add] at hadd
      have hfc : (R.filter (· = γ)).card = 3 := by rw [card_filter_eq_count]; exact hcnt3
      change (R.filter (· = γ)).card + S.card = R.card at hadd
      omega
    have hS_pos : 1 ≤ S.card := by
      have : 0 < S.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y₀, hy₀_S⟩
      omega
    have hd_eq : d = 3 + S.card := by omega
    -- Shift `G` by `Y ↦ Y + γ`.
    obtain ⟨hG₁m, hG₁d, hG₁v, hG₁res, hG₁zero⟩ := shift_biv_invariance w hmon hdeg hG hγ_int
    set G₁ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))
    let S_γ : Multiset L := S.map (· - γ)
    let Q₀ : Polynomial L := linProd S
    let Q₀_γ : Polynomial L := linProd S_γ
    have hQ₀_γ_eq : Q₀_γ = Q₀.comp (Polynomial.X + Polynomial.C γ) := (linProd_comp_add S γ).symm
    have hG₁_0 : G₁.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 3 * Q₀_γ := by
      rw [hG₁zero]; change G0.comp (Polynomial.X + Polynomial.C γ) = _; rw [hG0_prod, linProd_split_root R γ, hcnt3, Polynomial.mul_comp,
        X_sub_C_pow_comp_add, linProd_comp_add]
    have hQ₀_γ_0 : Q₀_γ.eval 0 = Q₀.eval γ := by
      rw [hQ₀_γ_eq, Polynomial.eval_comp]; simp
    have hQ₀_γ_ne : Q₀.eval γ ≠ 0 := by
      rw [linProd_eval]
      intro h0
      obtain ⟨a, haS, haeq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact (Multiset.mem_filter.mp haS).2 (sub_eq_zero.mp haeq).symm
    have hres_F0Q0 : (Polynomial.X ^ 3 : Polynomial L).resultant Q₀_γ 3 S.card = Q₀.eval γ ^ 3 := by
      have h0 : (Polynomial.X - Polynomial.C (0 : L) : Polynomial L) = Polynomial.X := by simp
      rw [← h0, resultant_X_sub_C_pow_left (0 : L) 3 Q₀_γ S.card
        (by rw [linProd_natDegree, Multiset.card_map]), hQ₀_γ_0]
    have hG₁d' : G₁.natDegree = 3 + S.card := by rw [hG₁d, hd_eq]
    obtain ⟨F, Q, hFm, hFd, hQm, hQd, hF0, hQ0, hcongr⟩ :=
      field_hensel_lift_mod_X_cube (by omega : 1 ≤ 3) hS_pos hG₁m hG₁d'
        (Polynomial.monic_X_pow 3) (linProd_monic S_γ)
        (Polynomial.natDegree_X_pow 3) (by rw [linProd_natDegree, Multiset.card_map])
        hG₁_0 (by rw [hres_F0Q0]; exact pow_ne_zero 3 hQ₀_γ_ne)
    -- Product discriminant mod `X^3` at `X^2`:
    have hprod_res := resultant_mul_deriv (by omega : 1 ≤ 3) hFm hQm hFd hQd
    have hΔ_congr := resultant_congr_mod_X_pow (m := 3 + S.card) (n := 3 + S.card - 1) (M := 3) hcongr
    have hΔ2_eq : (G₁.resultant G₁.derivative (3 + S.card) (3 + S.card - 1)).coeff 2 =
        (F.resultant F.derivative 3 2 *
          (Polynomial.C ((-1 : L) ^ (3 * S.card)) *
            Q.resultant Q.derivative S.card (S.card - 1) * F.resultant Q 3 S.card ^ 2)).coeff 2 := by
      have h1 : (G₁.resultant G₁.derivative (3 + S.card) (3 + S.card - 1)).coeff 2 =
          ((F * Q).resultant (F * Q).derivative (3 + S.card) (3 + S.card - 1)).coeff 2 :=
        sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp hΔ_congr) 2 (by omega))
      rw [h1, hprod_res]
      have hsub32 : (3 : ℕ) - 1 = 2 := by decide
      rw [hsub32]
      generalize F.resultant F.derivative 3 2 = p1
      generalize Q.resultant Q.derivative S.card (S.card - 1) = p2
      generalize F.resultant Q 3 S.card = p3
      apply congrArg (fun p : Polynomial L => p.coeff 2)
      simp only [map_pow, map_neg, map_one]; ring
    have hF_disc := cubic_triple_root_disc_coeffs hFm hFd hF0
    have hF_c0_0 : (F.coeff 0).coeff 0 = 0 := by
      have h := congrArg (fun p : Polynomial L => p.coeff 0) hF0
      rw [Polynomial.coeff_map] at h
      change (F.coeff 0).eval 0 = _ at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      simpa [Polynomial.coeff_X_pow] using h
    have hQ_c0_0 : (Q.coeff 0).coeff 0 = Q₀.eval γ := by
      have h := congrArg (fun p : Polynomial L => p.coeff 0) hQ0
      rw [Polynomial.coeff_map] at h
      change (Q.coeff 0).eval 0 = Q₀_γ.coeff 0 at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      rw [h, Polynomial.coeff_zero_eq_eval_zero, hQ₀_γ_0]
    have hFQ_c0_1 : (G₁.coeff 0).coeff 1 = (F.coeff 0).coeff 1 * Q₀.eval γ := by
      have hc0 : (G₁.coeff 0).coeff 1 = ((F * Q).coeff 0).coeff 1 :=
        sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp (hcongr 0)) 1 (by omega))
      rw [Polynomial.mul_coeff_zero, coeff_mul_one_gen, hF_c0_0,
        zero_mul, zero_add, hQ_c0_0] at hc0
      exact hc0
    have hΔQ_0 : (Q.resultant Q.derivative S.card (S.card - 1)).coeff 0 =
        Q₀.resultant Q₀.derivative S.card (S.card - 1) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom 0) (Q.resultant Q.derivative S.card (S.card - 1)) = _
      rw [map_resultant_ringHom_gen, ← Polynomial.derivative_map, hQ0]
      change Q₀_γ.resultant Q₀_γ.derivative S.card (S.card - 1) = _
      rw [hQ₀_γ_eq]
      exact resultant_comp_X_add_C_monic γ Q₀ S.card (linProd_monic S) (linProd_natDegree S)
    have hRF_0 : (F.resultant Q 3 S.card).coeff 0 = Q₀.eval γ ^ 3 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom 0) (F.resultant Q 3 S.card) = _
      rw [map_resultant_ringHom_gen, hF0, hQ0, hres_F0Q0]
    -- Extract the `X^2` coefficient cleanly since `ΔF` vanishes at `0` and `1`:
    have hcoeff2_mul : ∀ p q : Polynomial L, p.coeff 0 = 0 → p.coeff 1 = 0 →
        (p * q).coeff 2 = p.coeff 2 * q.coeff 0 := fun p q hp0 hp1 => by
      rw [coeff_mul_two_gen, hp0, hp1]; ring
    rw [hcoeff2_mul _ _ hF_disc.1 hF_disc.2.1, hF_disc.2.2] at hΔ2_eq
    have hRHS_0 : (Polynomial.C ((-1 : L) ^ (3 * S.card)) *
        Q.resultant Q.derivative S.card (S.card - 1) * F.resultant Q 3 S.card ^ 2).coeff 0 =
        (-1 : L) ^ (3 * S.card) * Q₀.resultant Q₀.derivative S.card (S.card - 1) *
          (Q₀.eval γ ^ 3) ^ 2 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
        hΔQ_0, sq, Polynomial.mul_coeff_zero, hRF_0, ← sq]
    rw [hRHS_0] at hΔ2_eq
    have hΔ2_clean : (G.resultant G.derivative d (d - 1)).coeff 2 =
        (-1 : L) ^ (3 * S.card) * 27 * ((G₁.coeff 0).coeff 1) ^ 2 *
          Q₀.eval γ ^ 4 * Q₀.resultant Q₀.derivative S.card (S.card - 1) := by
      rw [← hG₁res]
      have hrew_d : (G₁.resultant G₁.derivative d (d - 1)).coeff 2 =
          (G₁.resultant G₁.derivative (3 + S.card) (3 + S.card - 1)).coeff 2 := by
        rw [hd_eq]
      rw [hrew_d, hΔ2_eq, hFQ_c0_1]
      ring
    -- Valuation comparison against `G0'(y₀) = (y₀ - γ)^3 * Q₀'(y₀)`.
    have hG0'_eq : G0.derivative.eval y₀ = (y₀ - γ) ^ 3 * Q₀.derivative.eval y₀ := by
      have hG0_sp : G0 = (Polynomial.X - Polynomial.C γ) ^ 3 * Q₀ := by
        rw [hG0_prod, linProd_split_root R γ, hcnt3]
      have hQ₀_y0 : Q₀.eval y₀ = 0 := by
        rw [linProd_eval]
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S, sub_self _⟩)
      rw [hG0_sp, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hQ₀_y0, mul_zero, zero_add, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hQ₀_val : w (Q₀.eval γ) ≤ w (y₀ - γ) := val_linProd_eval_le_of_mem w hS_int hγ_int hy₀_S
    have hQ₀_val4 : w (Q₀.eval γ) ^ 4 ≤ w (y₀ - γ) ^ 3 := by
      have hle1 : w (y₀ - γ) ≤ 1 := le_trans (w.map_sub _ _) (max_le hy₀_int hγ_int)
      calc w (Q₀.eval γ) ^ 4 ≤ w (y₀ - γ) ^ 4 := pow_le_pow_left' hQ₀_val 4
        _ ≤ w (y₀ - γ) ^ 3 := pow_le_pow_of_le_one_gen hle1 (by omega)
    have hΔQ_val : w (Q₀.resultant Q₀.derivative S.card (S.card - 1)) ≤ w (Q₀.derivative.eval y₀) :=
      val_resultant_le_val_deriv_eval_gen w hS_pos (le_of_eq (linProd_natDegree S))
        (linProd_val_le_one w hS_int) hy₀_int
        (by rw [linProd_eval]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S, sub_self _⟩))
    rw [hΔ2_clean, hG0'_eq, map_mul, map_mul, map_mul, map_mul, map_pow, Valuation.map_neg,
      map_one, one_pow, one_mul, map_pow, map_pow, map_mul, map_pow]
    calc w (27 : L) * w ((G₁.coeff 0).coeff 1) ^ 2 * w (Q₀.eval γ) ^ 4 *
          w (Q₀.resultant Q₀.derivative S.card (S.card - 1))
        ≤ 1 * 1 ^ 2 * w (y₀ - γ) ^ 3 * w (Q₀.derivative.eval y₀) := by
          refine mul_le_mul' (mul_le_mul' (mul_le_mul' (val_natCast_le_one w 27)
            (pow_le_pow_left' (hG₁v 0 1) 2)) hQ₀_val4) hΔQ_val
      _ = w (y₀ - γ) ^ 3 * w (Q₀.derivative.eval y₀) := by simp
  -- Reusable handler for a double root `γ ∈ R` (`R.count γ = 2`) with `(G_γ.coeff 0).coeff 1 = 0`.
  have hdouble_zero_case : ∀ γ ∈ R, R.count γ = 2 →
      ((G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))).coeff 0).coeff 1 = 0 →
      w ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ w (G0.derivative.eval y₀) := by
    intro γ hγ hcnt2 hg01
    have hγ_int : w γ ≤ 1 := hR_int γ hγ
    have hγ_ne : γ ≠ y₀ := hrep_ne_y0 γ hγ (by omega)
    let S : Multiset L := R.filter (· ≠ γ)
    have hS_int : ∀ a ∈ S, w a ≤ 1 := fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
    have hy₀_S : y₀ ∈ S := Multiset.mem_filter.mpr ⟨hy₀_mem, hγ_ne.symm⟩
    have hS_card : S.card = d - 2 := by
      have hadd := congrArg Multiset.card (Multiset.filter_add_not (· = γ) R)
      rw [Multiset.card_add] at hadd
      have hfc : (R.filter (· = γ)).card = 2 := by rw [card_filter_eq_count]; exact hcnt2
      change (R.filter (· = γ)).card + S.card = R.card at hadd
      omega
    have hS_pos : 1 ≤ S.card := by
      have : 0 < S.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y₀, hy₀_S⟩
      omega
    have hd2 : 2 ≤ d := by omega
    obtain ⟨hG₁m, hG₁d, hG₁v, hG₁res, hG₁zero⟩ := shift_biv_invariance w hmon hdeg hG hγ_int
    set G₁ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ))
    let Q₀ : Polynomial L := linProd S
    let Q₀_γ : Polynomial L := linProd (S.map (· - γ))
    have hQ₀_γ_eq : Q₀_γ = Q₀.comp (Polynomial.X + Polynomial.C γ) := (linProd_comp_add S γ).symm
    have hG₁_0 : G₁.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 2 * Q₀_γ := by
      rw [hG₁zero]; change G0.comp (Polynomial.X + Polynomial.C γ) = _; rw [hG0_prod, linProd_split_root R γ, hcnt2, Polynomial.mul_comp,
        X_sub_C_pow_comp_add, linProd_comp_add]
    have hG₁_c00 : (G₁.coeff 0).coeff 0 = 0 := by
      have h := congrArg (fun p : Polynomial L => p.coeff 0) hG₁_0
      rw [Polynomial.coeff_map] at h
      change (G₁.coeff 0).eval 0 = _ at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      simpa [Polynomial.coeff_X_pow_mul'] using h
    have hG₁_c10 : (G₁.coeff 1).coeff 0 = 0 := by
      have h := congrArg (fun p : Polynomial L => p.coeff 1) hG₁_0
      rw [Polynomial.coeff_map] at h
      change (G₁.coeff 1).eval 0 = _ at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      simpa [Polynomial.coeff_X_pow_mul'] using h
    have hX2_c0 : (Polynomial.X : Polynomial L) ^ 2 ∣ G₁.coeff 0 := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      interval_cases k
      · exact hG₁_c00
      · exact hg01
    have hX1_c1 : (Polynomial.X : Polynomial L) ∣ G₁.coeff 1 := by
      rw [Polynomial.X_dvd_iff]; exact hG₁_c10
    have hQ₀_shift : (∑ j ∈ Finset.range (d - 2 + 1),
        Polynomial.monomial j ((G₁.coeff (j + 2)).coeff 0)) = Q₀_γ := by
      ext j
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j ≤ d - 2
      · rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_monomial, ↓reduceIte]
          have h := congrArg (fun p : Polynomial L => p.coeff (j + 2)) hG₁_0
          rw [Polynomial.coeff_map] at h
          change (G₁.coeff (j + 2)).eval 0 = _ at h
          rw [← Polynomial.coeff_zero_eq_eval_zero] at h
          rw [h, Polynomial.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ j + 2),
            show j + 2 - 2 = j by omega]
        · intro i _ hi; rw [Polynomial.coeff_monomial, ite_eq_right hi]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · have hdegQ : Q₀_γ.natDegree = d - 2 := by
            rw [linProd_natDegree, Multiset.card_map, hS_card]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q₀_γ.natDegree < j)).symm
        · intro i hi
          have hi_lt : i < d - 2 + 1 := Finset.mem_range.mp hi
          rw [Polynomial.coeff_monomial, ite_eq_right (by omega)]
    have hQ₀_γ_0 : (G₁.coeff 2).coeff 0 = Q₀.eval γ := by
      have h := congrArg (fun p : Polynomial L => p.coeff 2) hG₁_0
      rw [Polynomial.coeff_map] at h
      change (G₁.coeff 2).eval 0 = _ at h
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h
      rw [h, Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl 2), Nat.sub_self,
        Polynomial.coeff_zero_eq_eval_zero, hQ₀_γ_eq, Polynomial.eval_comp]
      simp
    have hQ₀_γ_ne : Q₀.eval γ ≠ 0 := by
      rw [linProd_eval]
      intro h0
      obtain ⟨a, haS, haeq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact (Multiset.mem_filter.mp haS).2 (sub_eq_zero.mp haeq).symm
    have hΔ2_f := resultant_coeff_two_of_double_root hd2 hG₁m hG₁d hX2_c0 hX1_c1
      (by rw [hQ₀_γ_0]; exact hQ₀_γ_ne)
    dsimp only at hΔ2_f
    have hsub_d : d - 2 + 1 = d - 1 := by omega
    rw [hsub_d] at hQ₀_shift
    rw [hG₁res, hQ₀_shift, hQ₀_γ_0] at hΔ2_f
    have hΔQ_eq : Q₀_γ.resultant Q₀_γ.derivative (d - 2) (d - 2 - 1) =
        Q₀.resultant Q₀.derivative S.card (S.card - 1) := by
      rw [hS_card, hQ₀_γ_eq]
      exact resultant_comp_X_add_C_monic γ Q₀ (d - 2) (linProd_monic S)
        (by rw [linProd_natDegree, hS_card])
    have hsub21 : d - 2 - 1 = d - 3 := by omega
    rw [hsub21] at hΔQ_eq
    rw [hΔQ_eq] at hΔ2_f
    -- Valuation comparison against `G0'(y₀) = (y₀ - γ)^2 * Q₀'(y₀)`.
    have hG0'_eq : G0.derivative.eval y₀ = (y₀ - γ) ^ 2 * Q₀.derivative.eval y₀ := by
      have hG0_sp : G0 = (Polynomial.X - Polynomial.C γ) ^ 2 * Q₀ := by
        rw [hG0_prod, linProd_split_root R γ, hcnt2]
      have hQ₀_y0 : Q₀.eval y₀ = 0 := by
        rw [linProd_eval]
        exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S, sub_self _⟩)
      rw [hG0_sp, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hQ₀_y0, mul_zero, zero_add, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hQ₀_val : w (Q₀.eval γ) ≤ w (y₀ - γ) := val_linProd_eval_le_of_mem w hS_int hγ_int hy₀_S
    have hΔQ_val : w (Q₀.resultant Q₀.derivative S.card (S.card - 1)) ≤ w (Q₀.derivative.eval y₀) :=
      val_resultant_le_val_deriv_eval_gen w hS_pos (le_of_eq (linProd_natDegree S))
        (linProd_val_le_one w hS_int) hy₀_int
        (by rw [linProd_eval]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S, sub_self _⟩))
    have hmid_le : w ((G₁.coeff 1).coeff 1 ^ 2 - 4 * Q₀.eval γ * (G₁.coeff 0).coeff 2) ≤ 1 := by
      refine le_trans (w.map_sub _ _) (max_le ?_ ?_)
      · rw [map_pow]; exact le_trans (pow_le_pow_left' (hG₁v 1 1) 2) (by simp)
      · rw [map_mul, map_mul, ← hQ₀_γ_0]
        calc w (4 : L) * w ((G₁.coeff 2).coeff 0) * w ((G₁.coeff 0).coeff 2)
            ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' (val_natCast_le_one w 4) (hG₁v 2 0)) (hG₁v 0 2)
          _ = 1 := by simp
    rw [hΔ2_f, hG0'_eq, Valuation.map_neg, map_mul, map_mul, map_pow, map_mul, map_pow]
    calc w (Q₀.eval γ) ^ 2 * w ((G₁.coeff 1).coeff 1 ^ 2 - 4 * Q₀.eval γ * (G₁.coeff 0).coeff 2) *
          w (Q₀.resultant Q₀.derivative S.card (S.card - 1))
        ≤ w (y₀ - γ) ^ 2 * 1 * w (Q₀.derivative.eval y₀) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hQ₀_val 2) hmid_le) hΔQ_val
      _ = w (y₀ - γ) ^ 2 * w (Q₀.derivative.eval y₀) := by rw [mul_one]
  -- Now find a repeated root `γ₁ ∈ R` from `Δ.coeff 0 = 0`.
  have hG0_res0 : (linProd R).resultant (linProd R).derivative R.card (R.card - 1) = 0 := by
    have h0 := hΔ₀
    rw [Polynomial.coeff_zero_eq_eval_zero] at h0
    change (Polynomial.evalRingHom 0) (G.resultant G.derivative d (d - 1)) = 0 at h0
    rw [map_resultant_ringHom_gen, ← Polynomial.derivative_map] at h0
    rwa [hR_card, ← hG0_prod]
  obtain ⟨γ₁, hγ₁_mem, hγ₁_ge2⟩ := exists_repeated_root_of_resultant_zero hG0_res0
  have hγ₁_le3 : R.count γ₁ ≤ 3 := hcount_le_three γ₁ hγ₁_mem
  by_cases hγ₁_3 : R.count γ₁ = 3
  · exact htriple_case γ₁ hγ₁_mem hγ₁_3
  · have hγ₁_2 : R.count γ₁ = 2 := by omega
    set G₁ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ₁))
    by_cases hg1_0 : (G₁.coeff 0).coeff 1 = 0
    · exact hdouble_zero_case γ₁ hγ₁_mem hγ₁_2 hg1_0
    · -- Subcase 2b: `R.count γ₁ = 2` and `(G₁.coeff 0).coeff 1 ≠ 0`.
      -- Then `Δ.coeff 1 = 0` forces `Q₀ = linProd (R.filter (· ≠ γ₁))` to have a second repeated root `γ₂`.
      have hγ₁_int : w γ₁ ≤ 1 := hR_int γ₁ hγ₁_mem
      have hγ₁_ne : γ₁ ≠ y₀ := hrep_ne_y0 γ₁ hγ₁_mem hγ₁_ge2
      let S₁ : Multiset L := R.filter (· ≠ γ₁)
      have hS₁_int : ∀ a ∈ S₁, w a ≤ 1 := fun a ha => hR_int a (Multiset.mem_filter.mp ha).1
      have hy₀_S₁ : y₀ ∈ S₁ := Multiset.mem_filter.mpr ⟨hy₀_mem, hγ₁_ne.symm⟩
      have hS₁_card : S₁.card = d - 2 := by
        have hadd := congrArg Multiset.card (Multiset.filter_add_not (· = γ₁) R)
        rw [Multiset.card_add] at hadd
        have hfc : (R.filter (· = γ₁)).card = 2 := by
          rw [card_filter_eq_count]; exact hγ₁_2
        change (R.filter (· = γ₁)).card + S₁.card = R.card at hadd
        omega
      have hS₁_pos : 1 ≤ S₁.card := by
        have : 0 < S₁.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y₀, hy₀_S₁⟩
        omega
      have hd_eq1 : d = 2 + S₁.card := by omega
      obtain ⟨hG₁m, hG₁d, hG₁v, hG₁res, hG₁zero⟩ := shift_biv_invariance w hmon hdeg hG hγ₁_int
      let Q₀ : Polynomial L := linProd S₁
      let Q₀_γ : Polynomial L := linProd (S₁.map (· - γ₁))
      have hQ₀_γ_eq : Q₀_γ = Q₀.comp (Polynomial.X + Polynomial.C γ₁) := (linProd_comp_add S₁ γ₁).symm
      have hG₁_0 : G₁.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 2 * Q₀_γ := by
        rw [hG₁zero]; change G0.comp (Polynomial.X + Polynomial.C γ₁) = _; rw [hG0_prod, linProd_split_root R γ₁, hγ₁_2, Polynomial.mul_comp,
          X_sub_C_pow_comp_add, linProd_comp_add]
      have hQ₀_γ_0 : Q₀_γ.eval 0 = Q₀.eval γ₁ := by
        rw [hQ₀_γ_eq, Polynomial.eval_comp]; simp
      have hQ₀_γ_ne : Q₀.eval γ₁ ≠ 0 := by
        rw [linProd_eval]
        intro h0
        obtain ⟨a, haS, haeq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
        exact (Multiset.mem_filter.mp haS).2 (sub_eq_zero.mp haeq).symm
      have hres_F1Q0 : (Polynomial.X ^ 2 : Polynomial L).resultant Q₀_γ 2 S₁.card = Q₀.eval γ₁ ^ 2 := by
        have h0 : (Polynomial.X - Polynomial.C (0 : L) : Polynomial L) = Polynomial.X := by simp
        rw [← h0, resultant_X_sub_C_pow_left (0 : L) 2 Q₀_γ S₁.card
          (by rw [linProd_natDegree, Multiset.card_map]), hQ₀_γ_0]
      have hG₁d' : G₁.natDegree = 2 + S₁.card := by rw [hG₁d, hd_eq1]
      obtain ⟨F₁, Q, hF₁m, hF₁d, hQm, hQd, hF₁0, hQ0, hcongr1⟩ :=
        field_hensel_lift_mod_X_cube (by omega : 1 ≤ 2) hS₁_pos hG₁m hG₁d'
          (Polynomial.monic_X_pow 2) (linProd_monic (S₁.map (· - γ₁)))
          (Polynomial.natDegree_X_pow 2) (by rw [linProd_natDegree, Multiset.card_map])
          hG₁_0 (by rw [hres_F1Q0]; exact pow_ne_zero 2 hQ₀_γ_ne)
      have hF₁_disc := quad_double_root_disc_coeffs hF₁m hF₁d hF₁0
      have hF₁_c0_0 : (F₁.coeff 0).coeff 0 = 0 := by
        have h := congrArg (fun p : Polynomial L => p.coeff 0) hF₁0
        rw [Polynomial.coeff_map] at h
        change (F₁.coeff 0).eval 0 = _ at h
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        simpa [Polynomial.coeff_X_pow] using h
      have hQ_c0_0 : (Q.coeff 0).coeff 0 = Q₀.eval γ₁ := by
        have h := congrArg (fun p : Polynomial L => p.coeff 0) hQ0
        rw [Polynomial.coeff_map] at h
        change (Q.coeff 0).eval 0 = Q₀_γ.coeff 0 at h
        rw [← Polynomial.coeff_zero_eq_eval_zero] at h
        rw [h, Polynomial.coeff_zero_eq_eval_zero, hQ₀_γ_0]
      have hF₁Q_c0_1 : (G₁.coeff 0).coeff 1 = (F₁.coeff 0).coeff 1 * Q₀.eval γ₁ := by
        have hc0 : (G₁.coeff 0).coeff 1 = ((F₁ * Q).coeff 0).coeff 1 := sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp (hcongr1 0)) 1 (by omega))
        rw [Polynomial.mul_coeff_zero, coeff_mul_one_gen, hF₁_c0_0,
          zero_mul, zero_add, hQ_c0_0] at hc0
        exact hc0
      have hF₁_c0_1_ne : (F₁.coeff 0).coeff 1 ≠ 0 := by
        intro h0; apply hg1_0; rw [hF₁Q_c0_1, h0, zero_mul]
      have hΔQ_0_eq : (Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 0 =
          Q₀.resultant Q₀.derivative S₁.card (S₁.card - 1) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        change (Polynomial.evalRingHom 0) (Q.resultant Q.derivative S₁.card (S₁.card - 1)) = _
        rw [map_resultant_ringHom_gen, ← Polynomial.derivative_map, hQ0]
        change Q₀_γ.resultant Q₀_γ.derivative S₁.card (S₁.card - 1) = _
        rw [hQ₀_γ_eq]
        exact resultant_comp_X_add_C_monic γ₁ Q₀ S₁.card (linProd_monic S₁) (linProd_natDegree S₁)
      have hRF₁_0 : (F₁.resultant Q 2 S₁.card).coeff 0 = Q₀.eval γ₁ ^ 2 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        change (Polynomial.evalRingHom 0) (F₁.resultant Q 2 S₁.card) = _
        rw [map_resultant_ringHom_gen, hF₁0, hQ0, hres_F1Q0]
      have hprod1 := resultant_mul_deriv (by omega : 1 ≤ 2) hF₁m hQm hF₁d hQd
      have hΔ_congr1 := resultant_congr_mod_X_pow (m := 2 + S₁.card) (n := 2 + S₁.card - 1) (M := 3) hcongr1
      have hsub21 : (2 : ℕ) - 1 = 1 := by decide
      -- From `Δ(G₁).coeff 1 = 0`, deduce `Δ(Q₀) = 0`.
      have hΔQ₀_zero : Q₀.resultant Q₀.derivative S₁.card (S₁.card - 1) = 0 := by
        have h1 : (G₁.resultant G₁.derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 1 = 0 := by
          rw [← hd_eq1, hG₁res]; exact hΔ₁
        have h1' : (G₁.resultant G₁.derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 1 =
            ((F₁ * Q).resultant (F₁ * Q).derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 1 :=
          sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp hΔ_congr1) 1 (by omega))
        rw [h1] at h1'; replace h1' := h1'.symm; rw [hprod1, hsub21] at h1'
        have hrew : (-1 : Polynomial L) ^ (2 * S₁.card) * F₁.resultant F₁.derivative 2 1 *
            Q.resultant Q.derivative S₁.card (S₁.card - 1) * F₁.resultant Q 2 S₁.card ^ 2 =
            F₁.resultant F₁.derivative 2 1 *
              (Polynomial.C ((-1 : L) ^ (2 * S₁.card)) *
                Q.resultant Q.derivative S₁.card (S₁.card - 1) * F₁.resultant Q 2 S₁.card ^ 2) := by
          simp only [map_pow, map_neg, map_one]; ring
        rw [hrew, coeff_mul_one_gen, hF₁_disc.1, zero_mul, zero_add, hF₁_disc.2,
          Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          hΔQ_0_eq, sq, Polynomial.mul_coeff_zero, hRF₁_0, ← sq] at h1'
        have hnz1 : (4 : L) * (F₁.coeff 0).coeff 1 ≠ 0 :=
          mul_ne_zero (by norm_num) hF₁_c0_1_ne
        have hnz2 : (-1 : L) ^ (2 * S₁.card) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hnz3 : (Q₀.eval γ₁ ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hQ₀_γ_ne)
        have hmid := (mul_eq_zero.mp h1').resolve_left hnz1
        have hmid2 := (mul_eq_zero.mp hmid).resolve_right hnz3
        exact (mul_eq_zero.mp hmid2).resolve_left hnz2
      -- Hence `S₁` has a repeated root `γ₂ ≠ γ₁`.
      obtain ⟨γ₂, hγ₂_S₁, hγ₂_ge2⟩ := exists_repeated_root_of_resultant_zero hΔQ₀_zero
      have hγ₂_mem : γ₂ ∈ R := (Multiset.mem_filter.mp hγ₂_S₁).1
      have hγ₂_ne_γ₁ : γ₂ ≠ γ₁ := (Multiset.mem_filter.mp hγ₂_S₁).2
      have hγ₂_cnt_eq : S₁.count γ₂ = R.count γ₂ := by
        rw [Multiset.count_filter, ite_eq_left hγ₂_ne_γ₁]
      have hγ₂_R_ge2 : 2 ≤ R.count γ₂ := by omega
      have hγ₂_R_le3 : R.count γ₂ ≤ 3 := hcount_le_three γ₂ hγ₂_mem
      by_cases hγ₂_3 : R.count γ₂ = 3
      · exact htriple_case γ₂ hγ₂_mem hγ₂_3
      · have hγ₂_2 : R.count γ₂ = 2 := by omega
        have hγ₂_S₁_2 : S₁.count γ₂ = 2 := by omega
        set G₂ := G.comp (Polynomial.X + Polynomial.C (Polynomial.C γ₂))
        by_cases hg2_0 : (G₂.coeff 0).coeff 1 = 0
        · exact hdouble_zero_case γ₂ hγ₂_mem hγ₂_2 hg2_0
        · -- Both `γ₁` and `γ₂` are double roots with nonzero `T^1` constant terms.
          have hγ₂_int : w γ₂ ≤ 1 := hR_int γ₂ hγ₂_mem
          have hγ₂_ne_y0 : γ₂ ≠ y₀ := hrep_ne_y0 γ₂ hγ₂_mem hγ₂_R_ge2
          let S₂ : Multiset L := S₁.filter (· ≠ γ₂)
          have hS₂_int : ∀ a ∈ S₂, w a ≤ 1 := fun a ha => hS₁_int a (Multiset.mem_filter.mp ha).1
          have hy₀_S₂ : y₀ ∈ S₂ := Multiset.mem_filter.mpr ⟨hy₀_S₁, hγ₂_ne_y0.symm⟩
          have hS₂_card : S₂.card = S₁.card - 2 := by
            have hadd := congrArg Multiset.card (Multiset.filter_add_not (· = γ₂) S₁)
            rw [Multiset.card_add] at hadd
            have hfc : (S₁.filter (· = γ₂)).card = 2 := by
              rw [card_filter_eq_count]; exact hγ₂_S₁_2
            change (S₁.filter (· = γ₂)).card + S₂.card = S₁.card at hadd
            omega
          have hS₂_pos : 1 ≤ S₂.card := by
            have : 0 < S₂.card := Multiset.card_pos_iff_exists_mem.mpr ⟨y₀, hy₀_S₂⟩
            omega
          have hS₁_eq : S₁.card = 2 + S₂.card := by omega
          let R₀ : Polynomial L := linProd S₂
          have hQ₀_split : Q₀ = (Polynomial.X - Polynomial.C γ₂) ^ 2 * R₀ := by
            change linProd S₁ = _
            rw [linProd_split_root S₁ γ₂, hγ₂_S₁_2]
          have hR₀_γ₂_ne : R₀.eval γ₂ ≠ 0 := by
            rw [linProd_eval]
            intro h0
            obtain ⟨a, haS, haeq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
            exact (Multiset.mem_filter.mp haS).2 (sub_eq_zero.mp haeq).symm
          -- Shift `Q` by `Y ↦ Y + (γ₂ - γ₁)` so its double root is at `0`, and Hensel-lift `Q_sh ≡ F₂ * R_p (mod X^3)`.
          let δγ : L := γ₂ - γ₁
          let Q_sh : Polynomial (Polynomial L) := Q.comp (Polynomial.X + Polynomial.C (Polynomial.C δγ))
          have hQ_sh_m : Q_sh.Monic :=
            hQm.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; omega)
          have hQ_sh_d : Q_sh.natDegree = 2 + S₂.card := by
            rw [Polynomial.natDegree_comp, hQd, Polynomial.natDegree_X_add_C, mul_one, hS₁_eq]
          have hQ_sh_res : Q_sh.resultant Q_sh.derivative S₁.card (S₁.card - 1) =
              Q.resultant Q.derivative S₁.card (S₁.card - 1) :=
            resultant_comp_X_add_C_monic (Polynomial.C δγ) Q S₁.card hQm hQd
          let R₀_γ₂ : Polynomial L := linProd (S₂.map (· - γ₂))
          have hR₀_γ₂_eq : R₀_γ₂ = R₀.comp (Polynomial.X + Polynomial.C γ₂) := (linProd_comp_add S₂ γ₂).symm
          have hQ_sh_0 : Q_sh.map (Polynomial.evalRingHom 0) = Polynomial.X ^ 2 * R₀_γ₂ := by
            change (Q.comp (Polynomial.X + Polynomial.C (Polynomial.C δγ))).map (Polynomial.evalRingHom 0) = _
            rw [Polynomial.map_comp, hQ0, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
            have hCδ : (Polynomial.evalRingHom 0) (Polynomial.C δγ) = δγ := by
              change (Polynomial.C δγ).eval 0 = δγ; simp
            rw [hCδ]; change Q₀_γ.comp (Polynomial.X + Polynomial.C δγ) = _; rw [hQ₀_γ_eq, Polynomial.comp_assoc]
            have hlin : (Polynomial.X + Polynomial.C γ₁).comp (Polynomial.X + Polynomial.C δγ) =
                Polynomial.X + Polynomial.C γ₂ := by
              rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
              simp only [δγ, map_sub]; ring
            rw [hlin, hQ₀_split, Polynomial.mul_comp, X_sub_C_pow_comp_add, hR₀_γ₂_eq]
          have hR₀_γ₂_0 : R₀_γ₂.eval 0 = R₀.eval γ₂ := by
            rw [hR₀_γ₂_eq, Polynomial.eval_comp]; simp
          have hres_F2R0 : (Polynomial.X ^ 2 : Polynomial L).resultant R₀_γ₂ 2 S₂.card = R₀.eval γ₂ ^ 2 := by
            have h0 : (Polynomial.X - Polynomial.C (0 : L) : Polynomial L) = Polynomial.X := by simp
            rw [← h0, resultant_X_sub_C_pow_left (0 : L) 2 R₀_γ₂ S₂.card
              (by rw [linProd_natDegree, Multiset.card_map]), hR₀_γ₂_0]
          obtain ⟨F₂, R_p, hF₂m, hF₂d, hRm, hRd, hF₂0, hR0, hcongr2⟩ :=
            field_hensel_lift_mod_X_cube (by omega : 1 ≤ 2) hS₂_pos hQ_sh_m hQ_sh_d
              (Polynomial.monic_X_pow 2) (linProd_monic (S₂.map (· - γ₂)))
              (Polynomial.natDegree_X_pow 2) (by rw [linProd_natDegree, Multiset.card_map])
              hQ_sh_0 (by rw [hres_F2R0]; exact pow_ne_zero 2 hR₀_γ₂_ne)
          -- Compute `Δ(Q).coeff 0 = 0` and `Δ(Q).coeff 1 = (-1)^(2*S₂.card) * (4 * (F₂.coeff 0).coeff 1) * Δ(R₀) * R₀(γ₂)^4`.
          have hF₂_disc := quad_double_root_disc_coeffs hF₂m hF₂d hF₂0
          have hprod2 := resultant_mul_deriv (by omega : 1 ≤ 2) hF₂m hRm hF₂d hRd
          have hΔ_congr2 := resultant_congr_mod_X_pow (m := 2 + S₂.card) (n := 2 + S₂.card - 1) (M := 3) hcongr2
          have hΔR_0 : (R_p.resultant R_p.derivative S₂.card (S₂.card - 1)).coeff 0 =
              R₀.resultant R₀.derivative S₂.card (S₂.card - 1) := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            change (Polynomial.evalRingHom 0) (R_p.resultant R_p.derivative S₂.card (S₂.card - 1)) = _
            rw [map_resultant_ringHom_gen, ← Polynomial.derivative_map, hR0]
            change R₀_γ₂.resultant R₀_γ₂.derivative S₂.card (S₂.card - 1) = _
            rw [hR₀_γ₂_eq]
            exact resultant_comp_X_add_C_monic γ₂ R₀ S₂.card (linProd_monic S₂) (linProd_natDegree S₂)
          have hRF₂_0 : (F₂.resultant R_p 2 S₂.card).coeff 0 = R₀.eval γ₂ ^ 2 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            change (Polynomial.evalRingHom 0) (F₂.resultant R_p 2 S₂.card) = _
            rw [map_resultant_ringHom_gen, hF₂0, hR0, hres_F2R0]
          have hΔQ_c1 : (Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 1 =
              (-1 : L) ^ (2 * S₂.card) * (4 * (F₂.coeff 0).coeff 1) *
                R₀.resultant R₀.derivative S₂.card (S₂.card - 1) * (R₀.eval γ₂ ^ 2) ^ 2 := by
            rw [← hQ_sh_res]
            have hrew_s : (Q_sh.resultant Q_sh.derivative S₁.card (S₁.card - 1)).coeff 1 =
                (Q_sh.resultant Q_sh.derivative (2 + S₂.card) (2 + S₂.card - 1)).coeff 1 := by
              rw [hS₁_eq]
            have hcongr2_1 : (Q_sh.resultant Q_sh.derivative (2 + S₂.card) (2 + S₂.card - 1)).coeff 1 =
                ((F₂ * R_p).resultant (F₂ * R_p).derivative (2 + S₂.card) (2 + S₂.card - 1)).coeff 1 :=
              sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp hΔ_congr2) 1 (by omega))
            rw [hrew_s, hcongr2_1, hprod2, hsub21]
            have hrew : (-1 : Polynomial L) ^ (2 * S₂.card) * F₂.resultant F₂.derivative 2 1 *
                R_p.resultant R_p.derivative S₂.card (S₂.card - 1) * F₂.resultant R_p 2 S₂.card ^ 2 =
                F₂.resultant F₂.derivative 2 1 *
                  (Polynomial.C ((-1 : L) ^ (2 * S₂.card)) *
                    R_p.resultant R_p.derivative S₂.card (S₂.card - 1) * F₂.resultant R_p 2 S₂.card ^ 2) := by
              simp only [map_pow, map_neg, map_one]; ring
            rw [hrew, coeff_mul_one_gen, hF₂_disc.1, zero_mul, zero_add, hF₂_disc.2,
              Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
              hΔR_0, sq, Polynomial.mul_coeff_zero, hRF₂_0, ← sq]
            ring
          -- Relate `(F₂.coeff 0).coeff 1` to `(G₂.coeff 0).coeff 1` by evaluating `G₁ ≡ F₁ * Q (mod X^3)` at `Y = δγ`:
          have hG₂_c0_1 : (G₂.coeff 0).coeff 1 =
              (γ₂ - γ₁) ^ 2 * (F₂.coeff 0).coeff 1 * R₀.eval γ₂ := by
            have hG₂_eq : G₂ = G₁.comp (Polynomial.X + Polynomial.C (Polynomial.C δγ)) := by
              simp only [G₂, G₁, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
                Polynomial.C_comp]
              congr 1
              have hCadd : Polynomial.C (Polynomial.C δγ : Polynomial L) +
                  Polynomial.C (Polynomial.C γ₁ : Polynomial L) =
                  Polynomial.C (Polynomial.C γ₂ : Polynomial L) := by
                rw [← map_add, ← map_add]
                congr 2; simp [δγ]
              rw [add_assoc, hCadd]
            have hG₂_c0_eval : G₂.coeff 0 = G₁.eval (Polynomial.C δγ) := by
              rw [hG₂_eq, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
              simp
            have hdiff_eval : (Polynomial.X : Polynomial L) ^ 3 ∣
                G₁.eval (Polynomial.C δγ) - (F₁ * Q).eval (Polynomial.C δγ) := by
              rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
              refine Finset.dvd_sum fun j _ => ?_
              rw [Polynomial.coeff_sub]
              exact dvd_mul_of_dvd_left (hcongr1 j) _
            have h1 : (G₁.eval (Polynomial.C δγ)).coeff 1 = ((F₁ * Q).eval (Polynomial.C δγ)).coeff 1 := sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp hdiff_eval) 1 (by omega))
            rw [← hG₂_c0_eval, Polynomial.eval_mul] at h1
            have hQ_eval_eq : Q.eval (Polynomial.C δγ) = Q_sh.coeff 0 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simp [Q_sh, Polynomial.eval_comp]
            have hQ_sh_c0_0 : (Q_sh.coeff 0).coeff 0 = 0 := by
              have h := congrArg (fun p : Polynomial L => p.coeff 0) hQ_sh_0
              rw [Polynomial.coeff_map] at h
              change (Q_sh.coeff 0).eval 0 = _ at h
              rw [← Polynomial.coeff_zero_eq_eval_zero] at h
              simpa [Polynomial.coeff_X_pow_mul'] using h
            have hQ_sh_c0_1 : (Q_sh.coeff 0).coeff 1 = (F₂.coeff 0).coeff 1 * R₀.eval γ₂ := by
              have hF₂_c0_0 : (F₂.coeff 0).coeff 0 = 0 := by
                have h := congrArg (fun p : Polynomial L => p.coeff 0) hF₂0
                rw [Polynomial.coeff_map] at h
                change (F₂.coeff 0).eval 0 = _ at h
                rw [← Polynomial.coeff_zero_eq_eval_zero] at h
                simpa [Polynomial.coeff_X_pow] using h
              have hR_c0_0 : (R_p.coeff 0).coeff 0 = R₀.eval γ₂ := by
                have h := congrArg (fun p : Polynomial L => p.coeff 0) hR0
                rw [Polynomial.coeff_map] at h
                change (R_p.coeff 0).eval 0 = R₀_γ₂.coeff 0 at h
                rw [← Polynomial.coeff_zero_eq_eval_zero] at h
                rw [h, Polynomial.coeff_zero_eq_eval_zero, hR₀_γ₂_0]
              have hc : (Q_sh.coeff 0).coeff 1 = ((F₂ * R_p).coeff 0).coeff 1 := sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp (hcongr2 0)) 1 (by omega))
              rw [Polynomial.mul_coeff_zero, coeff_mul_one_gen, hF₂_c0_0,
                zero_mul, zero_add, hR_c0_0] at hc
              exact hc
            have hF₁_eval_0 : (F₁.eval (Polynomial.C δγ)).coeff 0 = δγ ^ 2 := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              change (Polynomial.evalRingHom 0) (F₁.eval (Polynomial.C δγ)) = δγ ^ 2
              rw [← Polynomial.eval_map_apply, hF₁0]
              have hCδ : (Polynomial.evalRingHom 0) (Polynomial.C δγ) = δγ := by
                change (Polynomial.C δγ).eval 0 = δγ; simp
              rw [hCδ, Polynomial.eval_pow, Polynomial.eval_X]
            rw [h1, hQ_eval_eq, coeff_mul_one_gen, hQ_sh_c0_0, mul_zero, add_zero,
              hF₁_eval_0, hQ_sh_c0_1]
            simp only [δγ]; ring
          -- Extract `Δ(G).coeff 2` from `hprod1` at `X^2`.
          have hΔG_c2 : (G.resultant G.derivative d (d - 1)).coeff 2 =
              (-1 : L) ^ (2 * S₁.card) * (-1 : L) ^ (2 * S₂.card) * 16 *
                (G₁.coeff 0).coeff 1 * (G₂.coeff 0).coeff 1 *
                (γ₁ - γ₂) ^ 4 * R₀.eval γ₁ ^ 3 * R₀.eval γ₂ ^ 3 *
                R₀.resultant R₀.derivative S₂.card (S₂.card - 1) := by
            rw [← hG₁res]
            have hrew_d : (G₁.resultant G₁.derivative d (d - 1)).coeff 2 =
                (G₁.resultant G₁.derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 2 := by
              rw [hd_eq1]
            have hcongr1_2 : (G₁.resultant G₁.derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 2 =
                ((F₁ * Q).resultant (F₁ * Q).derivative (2 + S₁.card) (2 + S₁.card - 1)).coeff 2 :=
              sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact (Polynomial.X_pow_dvd_iff.mp hΔ_congr1) 2 (by omega))
            rw [hrew_d, hcongr1_2, hprod1, hsub21]
            have hrew : (-1 : Polynomial L) ^ (2 * S₁.card) * F₁.resultant F₁.derivative 2 1 *
                Q.resultant Q.derivative S₁.card (S₁.card - 1) * F₁.resultant Q 2 S₁.card ^ 2 =
                (F₁.resultant F₁.derivative 2 1 * Q.resultant Q.derivative S₁.card (S₁.card - 1)) *
                  (Polynomial.C ((-1 : L) ^ (2 * S₁.card)) * F₁.resultant Q 2 S₁.card ^ 2) := by
              simp only [map_pow, map_neg, map_one]; ring
            have hΔQ_c0 : (Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 0 = 0 := by
              rw [hΔQ_0_eq, hΔQ₀_zero]
            have hPQ_0 : (F₁.resultant F₁.derivative 2 1 *
                Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 0 = 0 := by
              rw [Polynomial.mul_coeff_zero, hF₁_disc.1, zero_mul]
            have hPQ_1 : (F₁.resultant F₁.derivative 2 1 *
                Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 1 = 0 := by
              rw [coeff_mul_one_gen, hF₁_disc.1, hΔQ_c0]; ring
            have hPQ_2 : (F₁.resultant F₁.derivative 2 1 *
                Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 2 =
                (4 * (F₁.coeff 0).coeff 1) *
                  (Q.resultant Q.derivative S₁.card (S₁.card - 1)).coeff 1 := by
              rw [coeff_mul_two_gen, hF₁_disc.1, hΔQ_c0, hF₁_disc.2]; ring
            have hRF₁_sq : (F₁.resultant Q 2 S₁.card ^ 2).coeff 0 = (Q₀.eval γ₁ ^ 2) ^ 2 := by
              rw [sq, Polynomial.mul_coeff_zero, hRF₁_0, ← sq]
            rw [hrew, coeff_mul_two_gen, hPQ_0, hPQ_1, zero_mul, zero_mul, zero_add, zero_add,
              hPQ_2, hΔQ_c1, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hRF₁_sq]
            have hQ₀_eval_γ₁ : Q₀.eval γ₁ = (γ₁ - γ₂) ^ 2 * R₀.eval γ₁ := by
              rw [hQ₀_split, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C]
            rw [hF₁Q_c0_1, hG₂_c0_1, hQ₀_eval_γ₁]
            ring
          -- Valuation comparison against `G0'(y₀) = (y₀ - γ₁)^2 * (y₀ - γ₂)^2 * R₀'(y₀)`.
          have hG0'_eq : G0.derivative.eval y₀ =
              (y₀ - γ₁) ^ 2 * (y₀ - γ₂) ^ 2 * R₀.derivative.eval y₀ := by
            have hG0_sp : G0 = (Polynomial.X - Polynomial.C γ₁) ^ 2 *
                ((Polynomial.X - Polynomial.C γ₂) ^ 2 * R₀) := by
              rw [hG0_prod, linProd_split_root R γ₁, hγ₁_2, ← hQ₀_split]
            have hR₀_y0 : R₀.eval y₀ = 0 := by
              rw [linProd_eval]
              exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S₂, sub_self _⟩)
            simp [hG0_sp, hR₀_y0]; ring
          obtain ⟨_, _, hG₂v, _, _⟩ := shift_biv_invariance w hmon hdeg hG hγ₂_int
          have hR₀_γ₁ : w (R₀.eval γ₁) ^ 3 ≤ w (y₀ - γ₁) ^ 2 := by
            have h1 := val_linProd_eval_le_of_mem w hS₂_int hγ₁_int hy₀_S₂
            have hle1 : w (y₀ - γ₁) ≤ 1 := le_trans (w.map_sub _ _) (max_le hy₀_int hγ₁_int)
            calc w (R₀.eval γ₁) ^ 3 ≤ w (y₀ - γ₁) ^ 3 := pow_le_pow_left' h1 3
              _ ≤ w (y₀ - γ₁) ^ 2 := pow_le_pow_of_le_one_gen hle1 (by omega)
          have hR₀_γ₂ : w (R₀.eval γ₂) ^ 3 ≤ w (y₀ - γ₂) ^ 2 := by
            have h1 := val_linProd_eval_le_of_mem w hS₂_int hγ₂_int hy₀_S₂
            have hle1 : w (y₀ - γ₂) ≤ 1 := le_trans (w.map_sub _ _) (max_le hy₀_int hγ₂_int)
            calc w (R₀.eval γ₂) ^ 3 ≤ w (y₀ - γ₂) ^ 3 := pow_le_pow_left' h1 3
              _ ≤ w (y₀ - γ₂) ^ 2 := pow_le_pow_of_le_one_gen hle1 (by omega)
          have hΔR_val : w (R₀.resultant R₀.derivative S₂.card (S₂.card - 1)) ≤ w (R₀.derivative.eval y₀) :=
            val_resultant_le_val_deriv_eval_gen w hS₂_pos (le_of_eq (linProd_natDegree S₂))
              (linProd_val_le_one w hS₂_int) hy₀_int
              (by rw [linProd_eval]; exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y₀, hy₀_S₂, sub_self _⟩))
          have hdiff_le : w (γ₁ - γ₂) ^ 4 ≤ 1 := by
            have h1 : w (γ₁ - γ₂) ≤ 1 := le_trans (w.map_sub _ _) (max_le hγ₁_int hγ₂_int)
            exact le_trans (pow_le_pow_left' h1 4) (by simp)
          rw [hΔG_c2, hG0'_eq]
          simp only [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
          calc w (16 : L) * w ((G₁.coeff 0).coeff 1) * w ((G₂.coeff 0).coeff 1) *
                w (γ₁ - γ₂) ^ 4 * w (R₀.eval γ₁) ^ 3 * w (R₀.eval γ₂) ^ 3 *
                w (R₀.resultant R₀.derivative S₂.card (S₂.card - 1))
              ≤ 1 * 1 * 1 * 1 * w (y₀ - γ₁) ^ 2 * w (y₀ - γ₂) ^ 2 * w (R₀.derivative.eval y₀) := by
                refine mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
                  (mul_le_mul' (val_natCast_le_one w 16) (hG₁v 0 1)) (hG₂v 0 1))
                  hdiff_le) hR₀_γ₁) hR₀_γ₂) hΔR_val
            _ = w (y₀ - γ₁) ^ 2 * w (y₀ - γ₂) ^ 2 * w (R₀.derivative.eval y₀) := by simp

end SplitValuationHelpers

/-! ### 4. `ν = 2` Local Bounds (All `d ≥ 1`, All Number Fields) -/

/-- **Complete Unconditional `ν = 2` Nonsingular Local Bound (All `d ≥ 1`, All `n : ℕ`)**:
For **every** number field `K`, **every** finite place `v : HeightOneSpectrum (𝓞 K)`, **every**
`d ≥ 1`, monic `v`-integral `G ∈ O_v[T][Y]` of degree `d` with exact discriminant order `ν = 2`,
formal root `y : ℕ → K`, and `G'(0, y 0) ≠ 0`:
`∀ n : ℕ, v.valuation K (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (2 * n) * y n) ≤ 1`. -/
theorem local_nu_two_nonsingular_all_d
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M))
    (hns : (G.derivative.eval (seqTrunc y 1)).coeff 0 ≠ 0) :
    ∀ n : ℕ,
      v.valuation K (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (2 * n) * y n) ≤ 1 := by
  let G0 : Polynomial K := G.map (Polynomial.evalRingHom 0)
  let L := G0.SplittingField
  have : FiniteDimensional K L := inferInstance
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  let _ : NumberField L := { to_finiteDimensional := inferInstance }
  obtain ⟨w, hw_le, _, _⟩ := exists_prime_over_numberField (K := K) (L := L) v
  let φ : K →+* L := algebraMap K L
  let G_L : Polynomial (Polynomial L) := mapBivPoly φ G
  let yL : ℕ → L := fun k => φ (y k)
  have hφ_inj : Function.Injective φ := φ.injective
  have hmap_inj : Function.Injective (Polynomial.mapRingHom φ) :=
    fun p q hpq => Polynomial.map_injective φ hφ_inj hpq
  have hGL_deg : G_L.natDegree = d := by
    have h1 : G_L.natDegree = G.natDegree := Polynomial.natDegree_map_eq_of_injective hmap_inj G
    rw [h1, hdeg]
  have hGL_mon : G_L.Monic := hmon.map (Polynomial.mapRingHom φ)
  have hGL_v : ∀ j k, w.valuation L ((G_L.coeff j).coeff k) ≤ 1 := by
    intro j k; rw [mapBivPoly_coeff]; exact (hw_le _).mpr (hG j k)
  have hGL_res : G_L.resultant G_L.derivative d (d - 1) =
      (G.resultant G.derivative d (d - 1)).map φ := by
    rw [mapBivPoly_derivative, mapBivPoly_resultant]
  have hGL_Δ₀ : (G_L.resultant G_L.derivative d (d - 1)).coeff 0 = 0 := by
    rw [hGL_res, Polynomial.coeff_map, hΔ₀, map_zero]
  have hGL_Δ₁ : (G_L.resultant G_L.derivative d (d - 1)).coeff 1 = 0 := by
    rw [hGL_res, Polynomial.coeff_map, hΔ₁, map_zero]
  have hGL_Δ₂ : (G_L.resultant G_L.derivative d (d - 1)).coeff 2 ≠ 0 := by
    rw [hGL_res, Polynomial.coeff_map]
    intro h0; exact hΔ₂ (hφ_inj (by rw [h0, map_zero]))
  have hGL_root : ∀ M, (Polynomial.X : Polynomial L) ^ M ∣ G_L.eval (seqTrunc yL M) := by
    intro M
    rw [← seqTrunc_map φ y M, mapBivPoly_eval]
    obtain ⟨q, hq⟩ := hroot M
    refine ⟨q.map φ, ?_⟩
    rw [hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  have hGL0_eq : G_L.map (Polynomial.evalRingHom 0) = G0.map φ := by
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    change (G_L.coeff j).eval 0 = φ ((G.coeff j).eval 0)
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, mapBivPoly_coeff]
  have hsplits : (G_L.map (Polynomial.evalRingHom 0)).Splits := by
    rw [hGL0_eq]; exact Polynomial.SplittingField.splits G0
  have hy0_root : (G_L.map (Polynomial.evalRingHom 0)).eval (yL 0) = 0 := by
    have h1 := (Polynomial.X_pow_dvd_iff.mp (hGL_root 1)) 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero] at h1
    change (Polynomial.evalRingHom 0) (G_L.eval (seqTrunc yL 1)) = 0 at h1
    rw [← Polynomial.eval_map_apply] at h1
    have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
      change (seqTrunc yL 1).eval 0 = yL 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
    rwa [hs1] at h1
  have hc0_eq : (G_L.derivative.eval (seqTrunc yL 1)).coeff 0 =
      (G_L.map (Polynomial.evalRingHom 0)).derivative.eval (yL 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0) (G_L.derivative.eval (seqTrunc yL 1)) = _
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map]
    have hs1 : (Polynomial.evalRingHom 0) (seqTrunc yL 1) = yL 0 := by
      change (seqTrunc yL 1).eval 0 = yL 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, seqTrunc_coeff, ite_eq_left (by omega)]
    rw [hs1]
  have hy0_ns : (G_L.map (Polynomial.evalRingHom 0)).derivative.eval (yL 0) ≠ 0 := by
    rw [← hc0_eq]
    have hmap_d : (G_L.derivative.eval (seqTrunc yL 1)).coeff 0 =
        φ ((G.derivative.eval (seqTrunc y 1)).coeff 0) := by
      rw [← seqTrunc_map φ y 1, mapBivPoly_derivative, mapBivPoly_eval, Polynomial.coeff_map]
    rw [hmap_d]
    intro h0; exact hns (hφ_inj (by rw [h0, map_zero]))
  have hval_le : w.valuation L ((G_L.resultant G_L.derivative d (d - 1)).coeff 2) ≤
      w.valuation L ((G_L.derivative.eval (seqTrunc yL 1)).coeff 0) := by
    rw [hc0_eq]
    exact local_nu_two_nonsingular_split_val_le (w.valuation L) hd hGL_mon hGL_deg hGL_v
      hsplits hGL_Δ₀ hGL_Δ₁ hGL_Δ₂ hy0_root hy0_ns
  intro n
  rw [← hw_le]
  have hbase := local_r_zero_all_n_bound (w.valuation L) hGL_mon hGL_deg hGL_v hGL_root n
  rw [map_mul, map_pow] at hbase
  have hL_bound : w.valuation L (((G_L.resultant G_L.derivative d (d - 1)).coeff 2) ^ (2 * n) * yL n) ≤ 1 := by
    rw [map_mul, map_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' hval_le (2 * n)) zero_le) hbase
  have hmap_lhs : φ (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (2 * n) * y n) =
      ((G_L.resultant G_L.derivative d (d - 1)).coeff 2) ^ (2 * n) * yL n := by
    rw [map_mul, map_pow, hGL_res, Polynomial.coeff_map]
  rwa [hmap_lhs]

/-- **Complete Unconditional `ν = 2` Local Prefix Bound (All `d ≥ 1`)**:
For **every** number field `K`, **every** finite place `v : HeightOneSpectrum (𝓞 K)`, **every**
`d ≥ 1`, monic `v`-integral `G ∈ O_v[T][Y]` of degree `d` with exact discriminant order `ν = 2`,
and formal root `y : ℕ → K` (singular **or** nonsingular):
`∀ n ≤ 2, v.valuation K (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) * y n) ≤ 1`. -/
theorem local_nu_two_all_d
    {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1)
    (hΔ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ n ≤ 2,
      v.valuation K (((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) * y n) ≤ 1 := by
  by_cases hd3 : d ≤ 3
  · exact local_nu_two_le_three (v.valuation K) hd hd3 hmon hdeg hG hΔ₀ hΔ₁ hΔ₂ hroot
  · push Not at hd3
    have hδ_le1 : v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) ≤ 1 :=
      val_resultant_le_one (v.valuation K) hG (val_deriv_biv_le_one (v.valuation K) hG) 2
    by_cases hsing : (G.derivative.eval (seqTrunc y 1)).coeff 0 = 0
    · obtain ⟨hy0, hy1, hy2⟩ := local_nu_two_singular_bound (v.valuation K) (by omega : 2 ≤ d)
        hmon hdeg hG hΔ₂ hroot hsing
      intro n hn
      rw [map_mul, map_pow]
      interval_cases n
      · calc v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) * v.valuation K (y 0)
            ≤ 1 ^ (d + 1) * 1 := mul_le_mul' (pow_le_pow_left' hδ_le1 (d + 1)) hy0
          _ = 1 := by simp
      · rw [map_mul] at hy1
        have hpow : v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) ≤
            v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) := by
          simpa [pow_one] using pow_le_pow_of_le_one_gen hδ_le1 (by omega : 1 ≤ d + 1)
        exact le_trans (mul_le_mul_of_nonneg_right hpow zero_le) hy1
      · simpa [map_mul, map_pow] using hy2 0
    · have hns := local_nu_two_nonsingular_all_d v hd hmon hdeg hG hΔ₀ hΔ₁ hΔ₂ hroot hsing
      intro n hn
      have hn_b := hns n
      rw [map_mul, map_pow] at hn_b ⊢
      have hpow : v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) ^ (d + 1) ≤
          v.valuation K ((G.resultant G.derivative d (d - 1)).coeff 2) ^ (2 * n) :=
        pow_le_pow_of_le_one_gen hδ_le1 (by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hpow zero_le) hn_b

/-! ### 5. Global Corollary Over `AlgebraicClosure ℚ` (`ν = 2`, All `d ≥ 1`) -/

/-- **Complete Unconditional Global `ν = 2` Initial-Prefix Bound (All `d ≥ 1`)**:
For **every** degree `d ≥ 1`, **every** monic algebraic-integer polynomial `Gt` of degree `d`
over `AlgebraicClosure ℚ` whose discriminant resultant `Δ` has exact order `ν = 2`
(`Δ.coeff 0 = 0`, `Δ.coeff 1 = 0`, `Δ.coeff 2 ≠ 0`), and any `D_R : ℕ` clearing `1 / Δ.coeff 2`,
every formal power series root `yt : ℕ → AlgebraicClosure ℚ` (singular **or** nonsingular)
satisfies `IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : AlgebraicClosure ℚ) * yt n)` for all `n ≤ 2`. -/
theorem monicInitialPrefix_nu_two_all_d
    {d D_R : ℕ} {Gt : Polynomial (Polynomial QbarNu2Gen)} {yt : ℕ → QbarNu2Gen}
    (hd : 1 ≤ d) (hmon : Gt.Monic) (hdeg : Gt.natDegree = d)
    (hint : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k))
    (hΔ₀ : (Gt.resultant Gt.derivative d (d - 1)).coeff 0 = 0)
    (hΔ₁ : (Gt.resultant Gt.derivative d (d - 1)).coeff 1 = 0)
    (hΔ₂ : (Gt.resultant Gt.derivative d (d - 1)).coeff 2 ≠ 0)
    (hinv : IsIntegral ℤ ((D_R : QbarNu2Gen) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2))
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarNu2Gen) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ n ≤ 2, IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : QbarNu2Gen) * yt n) := by
  classical
  let S_G : Finset QbarNu2Gen :=
    (Finset.range (Gt.natDegree + 1)).biUnion fun j =>
      (Finset.range ((Gt.coeff j).natDegree + 1)).image fun k => (Gt.coeff j).coeff k
  let S_y : Finset QbarNu2Gen := (Finset.range 3).image yt
  let S : Finset QbarNu2Gen := S_G ∪ S_y
  let K : IntermediateField ℚ QbarNu2Gen := IntermediateField.adjoin ℚ (S : Set QbarNu2Gen)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { to_finiteDimensional := hK_fin }
  have hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K := by
    intro j k
    by_cases hj : j ≤ Gt.natDegree
    · by_cases hk : k ≤ (Gt.coeff j).natDegree
      · refine IntermediateField.subset_adjoin ℚ (S : Set QbarNu2Gen) ?_
        rw [Finset.mem_coe]
        refine Finset.mem_union_left S_y ?_
        rw [Finset.mem_biUnion]
        refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
        exact K.zero_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j),
        Polynomial.coeff_zero]
      exact K.zero_mem
  have hy_pre : ∀ i ≤ 2, yt i ∈ K := by
    intro i hi
    refine IntermediateField.subset_adjoin ℚ (S : Set QbarNu2Gen) ?_
    rw [Finset.mem_coe]
    refine Finset.mem_union_right S_G ?_
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_all : ∀ m : ℕ, yt m ∈ K :=
    formal_root_mem_subfield_of_prefix K hd hdeg hG_mem hy_pre hΔ₂ hroot
  let G : Polynomial (Polynomial K) :=
    ∑ j ∈ Finset.range (Gt.natDegree + 1),
      Polynomial.monomial j
        (∑ k ∈ Finset.range ((Gt.coeff j).natDegree + 1),
          Polynomial.monomial k ⟨(Gt.coeff j).coeff k, hG_mem j k⟩)
  let y : ℕ → K := fun m => ⟨yt m, hy_all m⟩
  have hmapG : mapBivPoly K.val.toRingHom G = Gt := by
    ext j k
    rw [mapBivPoly_coeff]
    simp only [G, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ Gt.natDegree
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hk : k ≤ (Gt.coeff j).natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hr; simp [hr]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · rw [Finset.sum_eq_zero]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Gt.coeff j).natDegree < k)]
          · intro r hr
            have hr_lt : r < (Gt.coeff j).natDegree + 1 := Finset.mem_range.mp hr
            simp [show r ≠ k by omega]
      · intro i _ hi; simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    · rw [Finset.sum_eq_zero]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Gt.natDegree < j)]
      · intro i hi
        have hi_lt : i < Gt.natDegree + 1 := Finset.mem_range.mp hi
        simp [show i ≠ j by omega]
  have hmap_inj : Function.Injective (Polynomial.mapRingHom K.val.toRingHom) :=
    fun p q hpq => Polynomial.map_injective K.val.toRingHom K.val.injective hpq
  have hG_deg : G.natDegree = d := by
    have h1 : (mapBivPoly K.val.toRingHom G).natDegree = G.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G
    rw [hmapG, hdeg] at h1
    exact h1.symm
  have hG_mon : G.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg]
    apply hmap_inj
    have hlc : Gt.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    calc (Polynomial.mapRingHom K.val.toRingHom) (G.coeff d)
        = (mapBivPoly K.val.toRingHom G).coeff d := by simp [mapBivPoly]
      _ = Gt.coeff d := by rw [hmapG]
      _ = 1 := hlc
      _ = (Polynomial.mapRingHom K.val.toRingHom) 1 := by simp
  have hmap_res : (G.resultant G.derivative d (d - 1)).map K.val.toRingHom =
      Gt.resultant Gt.derivative d (d - 1) := by
    rw [← mapBivPoly_resultant, ← mapBivPoly_derivative, hmapG]
  have hG_Δ₀ : (G.resultant G.derivative d (d - 1)).coeff 0 = 0 := by
    apply K.val.injective
    change K.val.toRingHom ((G.resultant G.derivative d (d - 1)).coeff 0) = K.val.toRingHom 0
    rw [← Polynomial.coeff_map, hmap_res, hΔ₀, map_zero]
  have hG_Δ₁ : (G.resultant G.derivative d (d - 1)).coeff 1 = 0 := by
    apply K.val.injective
    change K.val.toRingHom ((G.resultant G.derivative d (d - 1)).coeff 1) = K.val.toRingHom 0
    rw [← Polynomial.coeff_map, hmap_res, hΔ₁, map_zero]
  have hG_Δ₂ : (G.resultant G.derivative d (d - 1)).coeff 2 ≠ 0 := by
    intro h0; apply hΔ₂; rw [← hmap_res, Polynomial.coeff_map, h0, map_zero]
  have hG_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M) := by
    intro M
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    apply K.val.injective
    change K.val.toRingHom ((G.eval (seqTrunc y M)).coeff k) = K.val.toRingHom 0
    rw [← Polynomial.coeff_map, ← mapBivPoly_eval, hmapG, seqTrunc_map]
    change (Gt.eval (seqTrunc yt M)).coeff k = K.val.toRingHom 0
    rw [(Polynomial.X_pow_dvd_iff.mp (hroot M)) k hk, map_zero]
  set δ_K : K := (G.resultant G.derivative d (d - 1)).coeff 2
  have hval_le_of_int : ∀ (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) {x : K},
      IsIntegral ℤ (K.val x) → v.valuation K x ≤ 1 := by
    intro v x hx
    have hxK : IsIntegral ℤ x := isIntegral_algebraMap_iff.mp hx
    exact v.valuation_le_one ⟨x, hxK⟩
  have hval_DR_le_δ : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K (D_R : K) ≤ v.valuation K δ_K := by
    intro v
    have hdiv_val : K.val ((D_R : K) / δ_K) =
        (D_R : QbarNu2Gen) / (Gt.resultant Gt.derivative d (d - 1)).coeff 2 := by
      rw [map_div₀, map_natCast, ← hmap_res, Polynomial.coeff_map]; rfl
    have hle1 : v.valuation K ((D_R : K) / δ_K) ≤ 1 :=
      hval_le_of_int v (by rw [hdiv_val]; exact hinv)
    have hδ_pos : v.valuation K δ_K ≠ 0 := (Valuation.ne_zero_iff _).mpr hG_Δ₂
    rw [map_div₀] at hle1
    have hmul := mul_le_mul_of_nonneg_right hle1 (zero_le (a := v.valuation K δ_K))
    rwa [div_mul_cancel₀ _ hδ_pos, one_mul] at hmul
  intro n hn
  have hval_all : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K (((D_R ^ (d + 1) : ℕ) : K) * y n) ≤ 1 := by
    intro v
    have hG_v : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1 := by
      intro j k
      refine hval_le_of_int v ?_
      have hcoeff : K.val ((G.coeff j).coeff k) = (Gt.coeff j).coeff k := by
        change K.val.toRingHom ((G.coeff j).coeff k) = (Gt.coeff j).coeff k
        rw [← mapBivPoly_coeff, hmapG]
      rw [hcoeff]
      exact hint j k
    have hloc := local_nu_two_all_d v hd hG_mon hG_deg hG_v hG_Δ₀ hG_Δ₁ hG_Δ₂ hG_root n hn
    rw [Nat.cast_pow, map_mul, map_pow]
    rw [map_mul, map_pow] at hloc
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left' (hval_DR_le_δ v) (d + 1)) zero_le) hloc
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K
    (((D_R ^ (d + 1) : ℕ) : K) * y n) hval_all
  have hr_int : IsIntegral ℤ (((D_R ^ (d + 1) : ℕ) : K) * y n) := by
    rw [← hr]; exact NumberField.RingOfIntegers.isIntegral_coe r
  simpa [y] using hr_int.map K.val

end Smale5
