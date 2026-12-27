/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.BezoutDivisibility
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! # Integer points on Pell conics

Multiplication by suitable Pell units preserves a residue class. Finite fibers then turn
the resulting orbit into infinitely many distinct integer points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### 1. Nonsquare helper and Pell unit congruence modulo `M` -/

/-- In `ℤ`, if `u² = D * v²` with `v ≠ 0`, then `D` is a square. -/
theorem isSquare_of_sq_eq_mul_sq {D u v : ℤ} (hv : v ≠ 0) (h : u ^ 2 = D * v ^ 2) :
    IsSquare D := by
  set g : ℕ := Int.gcd u v
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right u hv
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
  obtain ⟨u', hu'⟩ := Int.gcd_dvd_left (a := u) (b := v)
  obtain ⟨v', hv'⟩ := Int.gcd_dvd_right (a := u) (b := v)
  have hcop_nat : Nat.Coprime u'.natAbs v'.natAbs := by
    have hgcd : Int.gcd u' v' = 1 := by
      have h1 : Int.gcd ((g : ℤ) * u') ((g : ℤ) * v') = g * Int.gcd u' v' := by
        simpa [Int.natAbs_natCast] using Int.gcd_mul_left (g : ℤ) u' v'
      rw [← hu', ← hv'] at h1
      have h2 : g * 1 = g * Int.gcd u' v' := by simpa [g] using h1
      exact (Nat.mul_left_cancel hg_pos h2).symm
    simpa [Int.gcd] using hgcd
  have hcop : IsCoprime u' v' := by
    rcases Nat.isCoprime_iff_coprime.mpr hcop_nat with ⟨a, b, hab⟩
    rcases Int.natAbs_eq u' with hu_eq | hu_eq <;> rcases Int.natAbs_eq v' with hv_eq | hv_eq
    · exact ⟨a, b, by rw [hu_eq, hv_eq]; linarith⟩
    · exact ⟨a, -b, by rw [hu_eq, hv_eq]; linarith⟩
    · exact ⟨-a, b, by rw [hu_eq, hv_eq]; linarith⟩
    · exact ⟨-a, -b, by rw [hu_eq, hv_eq]; linarith⟩
  have hsq' : u' ^ 2 = D * v' ^ 2 := by
    have hmul : (g : ℤ) ^ 2 * u' ^ 2 = (g : ℤ) ^ 2 * (D * v' ^ 2) := by
      calc
        (g : ℤ) ^ 2 * u' ^ 2 = ((g : ℤ) * u') ^ 2 := by ring
        _ = u ^ 2 := by rw [← hu']
        _ = D * v ^ 2 := h
        _ = D * ((g : ℤ) * v') ^ 2 := by rw [hv']
        _ = (g : ℤ) ^ 2 * (D * v' ^ 2) := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hmul
  have hdvd : v' ∣ u' ^ 2 := ⟨D * v', by linarith [hsq']⟩
  have hcop2 : IsCoprime (u' ^ 2) v' := hcop.pow_left
  have hv1 : v' ∣ 1 := hcop2.symm.dvd_of_dvd_mul_left (by simpa using dvd_mul_of_dvd_right hdvd 1)
  have hv_sq : v' ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hv1) with rfl | rfl <;> norm_num
  rw [hv_sq, mul_one] at hsq'
  exact ⟨u', by rw [← hsq', sq]⟩

/-- Multiplication law for `pellOrbit` starting from `(1, 0)`:
`pellOrbit D r s 1 0 (m + n)` equals the product of `pellOrbit D r s 1 0 m` and `pellOrbit D r s 1 0 n`. -/
private theorem pellOrbit_one_zero_add (D r s : ℤ) (m n : ℕ) :
    pellOrbit D r s 1 0 (m + n) =
      ((pellOrbit D r s 1 0 m).1 * (pellOrbit D r s 1 0 n).1 +
        D * (pellOrbit D r s 1 0 m).2 * (pellOrbit D r s 1 0 n).2,
       (pellOrbit D r s 1 0 m).1 * (pellOrbit D r s 1 0 n).2 +
        (pellOrbit D r s 1 0 m).2 * (pellOrbit D r s 1 0 n).1) := by
  induction n with
  | zero =>
    simp [pellOrbit]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [pellOrbit, ih]
    ext <;> ring

/-- Positivity of `pellOrbit D r s 1 0 n` for `n ≥ 1` when `D > 0`, `r ≥ 1`, `s ≥ 1`. -/
private theorem pellOrbit_one_zero_pos (D r s : ℤ) (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∀ n : ℕ, 1 ≤ n → 1 ≤ (pellOrbit D r s 1 0 n).1 ∧ 1 ≤ (pellOrbit D r s 1 0 n).2 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [pellOrbit]
      exact ⟨hr, hs⟩
    | succ m =>
      obtain ⟨h1, h2⟩ := ih (Nat.succ_pos m)
      set p := pellOrbit D r s 1 0 (m + 1)
      change 1 ≤ r * p.1 + D * s * p.2 ∧ 1 ≤ s * p.1 + r * p.2
      have hDs : 1 ≤ D * s := by nlinarith
      constructor <;> nlinarith

/-- Pell unit congruence modulo `M` (Section 3):
given `D > 0`, a non-trivial Pell unit `(r, s)` with `r² - D s² = 1`, `r ≥ 1`, `s ≥ 1`,
and any modulus `M ≥ 1`, there exists a non-trivial Pell unit `(r', s')` with
`r' ≡ 1 (mod M)` and `s' ≡ 0 (mod M)`. -/
theorem exists_pellUnit_congr_one_mod (D r s : ℤ) (M : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hunit : r ^ 2 - D * s ^ 2 = 1) (hM : 1 ≤ M) :
    ∃ r' s' : ℤ,
      r' ^ 2 - D * s' ^ 2 = 1 ∧ 1 ≤ r' ∧ 1 ≤ s' ∧ (M : ℤ) ∣ (r' - 1) ∧ (M : ℤ) ∣ s' := by
  have : NeZero M := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)⟩
  set f : Fin (M * M + 1) → ZMod M × ZMod M :=
    fun i => ((pellOrbit D r s 1 0 i.val).1, (pellOrbit D r s 1 0 i.val).2)
  have hcard : Fintype.card (ZMod M × ZMod M) < Fintype.card (Fin (M * M + 1)) := by
    simp [ZMod.card]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hij (Fin.ext h.symm))
    exact this j i hij.symm hfeq.symm hgt
  set k : ℕ := j.val - i.val
  have hk_pos : 1 ≤ k := by omega
  have hj_eq : i.val + k = j.val := by omega
  set a := (pellOrbit D r s 1 0 i.val).1
  set b := (pellOrbit D r s 1 0 i.val).2
  set c := (pellOrbit D r s 1 0 j.val).1
  set d := (pellOrbit D r s 1 0 j.val).2
  set r' := (pellOrbit D r s 1 0 k).1
  set s' := (pellOrbit D r s 1 0 k).2
  have hab_norm : a ^ 2 - D * b ^ 2 = 1 :=
    pellOrbit_norm D r s 1 0 1 hunit (by ring) i.val
  have hr's'_norm : r' ^ 2 - D * s' ^ 2 = 1 :=
    pellOrbit_norm D r s 1 0 1 hunit (by ring) k
  have hr's'_pos : 1 ≤ r' ∧ 1 ≤ s' := pellOrbit_one_zero_pos D r s hD hr hs k hk_pos
  have hadd := pellOrbit_one_zero_add D r s i.val k
  rw [hj_eq] at hadd
  have hc_eq : c = a * r' + D * b * s' := congrArg Prod.fst hadd
  have hd_eq : d = a * s' + b * r' := congrArg Prod.snd hadd
  have hr'_expr : r' = a * c - D * b * d := Eq.symm <| by
    calc
      a * c - D * b * d = a * (a * r' + D * b * s') - D * b * (a * s' + b * r') := by
        rw [hc_eq, hd_eq]
      _ = (a ^ 2 - D * b ^ 2) * r' := by ring
      _ = 1 * r' := by rw [hab_norm]
      _ = r' := one_mul r'
  have hs'_expr : s' = a * d - b * c := Eq.symm <| by
    calc
      a * d - b * c = a * (a * s' + b * r') - b * (a * r' + D * b * s') := by
        rw [hc_eq, hd_eq]
      _ = (a ^ 2 - D * b ^ 2) * s' := by ring
      _ = 1 * s' := by rw [hab_norm]
      _ = s' := one_mul s'
  have hca : (c : ZMod M) = (a : ZMod M) := (Prod.mk.inj hfeq).1.symm
  have hdb : (d : ZMod M) = (b : ZMod M) := (Prod.mk.inj hfeq).2.symm
  have hr'_mod : ((r' - 1 : ℤ) : ZMod M) = 0 := by
    rw [hr'_expr]
    push_cast
    rw [hca, hdb]
    have hnormZ : ((a ^ 2 - D * b ^ 2 : ℤ) : ZMod M) = (1 : ZMod M) := by
      rw [hab_norm]; simp
    push_cast at hnormZ
    linear_combination hnormZ
  have hs'_mod : (s' : ZMod M) = 0 := by
    rw [hs'_expr]
    push_cast
    rw [hca, hdb]
    ring
  refine ⟨r', s', hr's'_norm, hr's'_pos.1, hr's'_pos.2, ?_, ?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r' - 1) M).mp hr'_mod
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd s' M).mp hs'_mod

/-! ### 2. Congruence-class Pell conic infinitude -/

/-- The congruence-class Pell conic polynomial `R(Z, W) = (M Z + a)² - D (M W + b)² - λ`. -/
noncomputable def pellCongrPoly (D lam M a b : ℤ) : IntBivPoly :=
  (MvPolynomial.C M * varX + MvPolynomial.C a) ^ 2 -
    MvPolynomial.C D * (MvPolynomial.C M * varY + MvPolynomial.C b) ^ 2 -
    MvPolynomial.C lam

theorem evalInt_pellCongrPoly (D lam M a b z w : ℤ) :
    evalInt (pellCongrPoly D lam M a b) z w =
      (M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam := by
  simp [pellCongrPoly, evalInt, varX, varY]

/-- Congruence-class Pell conic infinitude (Section 3):
if `D > 0`, `λ ≠ 0`, `M ≥ 1`, `(r, s)` is a non-trivial Pell unit for `D`, and `(z₀, w₀)` is an
integer zero of `R(Z, W) = (M Z + a)² - D (M W + b)² - λ`, then `R` has infinitely many integer zeros. -/
theorem pellCongruence_infinite (D r s lam a b z₀ w₀ : ℤ) (M : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hunit : r ^ 2 - D * s ^ 2 = 1)
    (hlam : lam ≠ 0) (hM : 1 ≤ M)
    (hzero : ((M : ℤ) * z₀ + a) ^ 2 - D * ((M : ℤ) * w₀ + b) ^ 2 = lam) :
    ({ p : ℤ × ℤ | ((M : ℤ) * p.1 + a) ^ 2 - D * ((M : ℤ) * p.2 + b) ^ 2 = lam }).Infinite := by
  obtain ⟨r', s', hu', hr', hs', hMr', hMs'⟩ :=
    exists_pellUnit_congr_one_mod D r s M hD hr hs hunit hM
  set u₀ : ℤ := (M : ℤ) * z₀ + a
  set v₀ : ℤ := (M : ℤ) * w₀ + b
  have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hM))
  -- Every orbit point `(u_n, v_n)` is congruent to `(u₀, v₀) ≡ (a, b) (mod M)`.
  have hcongr : ∀ n : ℕ,
      (M : ℤ) ∣ ((pellOrbit D r' s' u₀ v₀ n).1 - a) ∧
      (M : ℤ) ∣ ((pellOrbit D r' s' u₀ v₀ n).2 - b) := by
    intro n
    induction n with
    | zero =>
      simp only [pellOrbit, u₀, v₀]
      exact ⟨⟨z₀, by ring⟩, ⟨w₀, by ring⟩⟩
    | succ k ih =>
      rcases ih with ⟨⟨zk, hzk⟩, ⟨wk, hwk⟩⟩
      rcases hMr' with ⟨qr, hqr⟩
      rcases hMs' with ⟨qs, hqs⟩
      simp only [pellOrbit]
      have h1 : (pellOrbit D r' s' u₀ v₀ k).1 = (M : ℤ) * zk + a := by linarith
      have h2 : (pellOrbit D r' s' u₀ v₀ k).2 = (M : ℤ) * wk + b := by linarith
      have hr'_eq : r' = (M : ℤ) * qr + 1 := by linarith
      have hs'_eq : s' = (M : ℤ) * qs := by linarith
      constructor
      · refine ⟨qr * ((M : ℤ) * zk + a) + zk + D * qs * ((M : ℤ) * wk + b), ?_⟩
        rw [h1, h2, hr'_eq, hs'_eq]; ring
      · refine ⟨qs * ((M : ℤ) * zk + a) + qr * ((M : ℤ) * wk + b) + wk, ?_⟩
        rw [h1, h2, hr'_eq, hs'_eq]; ring
  -- Lift each orbit point to `(z_n, w_n) ∈ ℤ²`
  set lift : ℕ → ℤ × ℤ := fun n =>
    (((pellOrbit D r' s' u₀ v₀ n).1 - a) / (M : ℤ),
     ((pellOrbit D r' s' u₀ v₀ n).2 - b) / (M : ℤ))
  have hlift_spec : ∀ n : ℕ,
      (M : ℤ) * (lift n).1 + a = (pellOrbit D r' s' u₀ v₀ n).1 ∧
      (M : ℤ) * (lift n).2 + b = (pellOrbit D r' s' u₀ v₀ n).2 := by
    intro n
    rcases hcongr n with ⟨h1, h2⟩
    simp only [lift]
    constructor
    · rw [Int.mul_ediv_cancel' h1]; ring
    · rw [Int.mul_ediv_cancel' h2]; ring
  have hlift_inj : Function.Injective lift := by
    intro m n hmn
    have hinj := pellOrbit_injective D r' s' u₀ v₀ lam hD hr' hs' hlam hzero
    apply hinj
    ext
    · rw [← (hlift_spec m).1, ← (hlift_spec n).1, hmn]
    · rw [← (hlift_spec m).2, ← (hlift_spec n).2, hmn]
  have hsub : Set.range lift ⊆
      { p : ℤ × ℤ | ((M : ℤ) * p.1 + a) ^ 2 - D * ((M : ℤ) * p.2 + b) ^ 2 = lam } := by
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [(hlift_spec n).1, (hlift_spec n).2]
    exact pellOrbit_norm D r' s' u₀ v₀ lam hu' hzero n
  exact (Set.infinite_range_of_injective hlift_inj).mono hsub

/-! ### 3. Finite fibers on the Pell conic via pseudo-division remainder -/

/-- Finite fibers on the Pell conic (Section 3):
if `D > 0` is nonsquare, `λ ≠ 0`, `M ≥ 1`, and `P ∈ ℤ[Z, W]` satisfies the pseudo-division
congruence `scale * P(z, w) = A₀(w) + (M z + a) * A₁(w)` on `R(z, w) = 0` with `scale ≠ 0`
and `1 ≤ A₀.natDegree ∨ A₁ ≠ 0`, then for every `c : ℤ`, the fiber
`{(z, w) ∈ ℤ² | R(z, w) = 0 ∧ P(z, w) = c}` is finite. -/
theorem pellConic_finite_fiber_of_pseudoRem
    (P : IntBivPoly) (A₀ A₁ : Polynomial ℤ) (D lam M a b scale : ℤ)
    (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D) (hM_ne : M ≠ 0) (_hscale : scale ≠ 0)
    (hrem : ∀ z w : ℤ, (M * z + a) ^ 2 - D * (M * w + b) ^ 2 = lam →
      scale * evalInt P z w = A₀.eval w + (M * z + a) * A₁.eval w)
    (hnonconst : 1 ≤ A₀.natDegree ∨ A₁ ≠ 0) (c : ℤ) :
    ({ p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧
        evalInt P p.1 p.2 = c }).Finite := by
  set U : Polynomial ℤ := Polynomial.C (scale * c) - A₀
  set QW : Polynomial ℤ :=
    Polynomial.C D * (Polynomial.C M * Polynomial.X + Polynomial.C b) ^ 2 + Polynomial.C lam
  set G : Polynomial ℤ := U ^ 2 - QW * A₁ ^ 2
  have hG_ne : G ≠ 0 := by
    intro hG0
    have hEq : U ^ 2 = QW * A₁ ^ 2 := sub_eq_zero.mp hG0
    by_cases hA1 : A₁ = 0
    · rw [hA1] at hEq
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hEq
      have hU0 : U = 0 := eq_zero_of_pow_eq_zero hEq
      have hA0_eq : A₀ = Polynomial.C (scale * c) := (sub_eq_zero.mp hU0).symm
      have hdeg0 : A₀.natDegree = 0 := by rw [hA0_eq]; exact Polynomial.natDegree_C _
      rcases hnonconst with hdeg | hne
      · omega
      · exact hne hA1
    · -- Compute `QW.leadingCoeff = D * M^2` and take `leadingCoeff` of `U^2 = QW * A₁^2`.
      have hDM2 : D * M ^ 2 ≠ 0 := mul_ne_zero (ne_of_gt hD_pos) (pow_ne_zero 2 hM_ne)
      have hQW_expand : QW =
          Polynomial.C (D * M ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * D * M * b) * Polynomial.X +
          Polynomial.C (D * b ^ 2 + lam) := by
        simp only [QW, map_add, map_mul, map_pow, map_ofNat]
        ring
      have hQW_coeff2 : QW.coeff 2 = D * M ^ 2 := by
        rw [hQW_expand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      have hQW_deg_le : QW.natDegree ≤ 2 := by
        rw [hQW_expand]
        have h1 : (Polynomial.C (D * M ^ 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h2 : (Polynomial.C (2 * D * M * b) * Polynomial.X).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h3 : (Polynomial.C (D * b ^ 2 + lam)).natDegree ≤ 2 := by
          rw [Polynomial.natDegree_C]; exact Nat.zero_le 2
        exact le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)) h3)
      have hQW_deg : QW.natDegree = 2 :=
        le_antisymm hQW_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hQW_coeff2]; exact hDM2))
      have hQW_lc : QW.leadingCoeff = D * M ^ 2 := by
        rw [Polynomial.leadingCoeff, hQW_deg, hQW_coeff2]
      have hlc_eq : (U ^ 2).leadingCoeff = (QW * A₁ ^ 2).leadingCoeff :=
        congrArg Polynomial.leadingCoeff hEq
      rw [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow,
          hQW_lc] at hlc_eq
      have hv_ne : M * A₁.leadingCoeff ≠ 0 :=
        mul_ne_zero hM_ne (Polynomial.leadingCoeff_ne_zero.mpr hA1)
      have hsq : U.leadingCoeff ^ 2 = D * (M * A₁.leadingCoeff) ^ 2 := by
        calc
          U.leadingCoeff ^ 2 = D * M ^ 2 * A₁.leadingCoeff ^ 2 := hlc_eq
          _ = D * (M * A₁.leadingCoeff) ^ 2 := by ring
      exact hD_nsq (isSquare_of_sq_eq_mul_sq hv_ne hsq)
  -- Every `(z, w)` in the fiber has `G.eval w = 0`, hence finitely many `w`.
  have hW_fin : ({ w : ℤ | G.eval w = 0 }).Finite := by
    refine (G.roots.toFinset.finite_toSet).subset ?_
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hG_ne,
      Polynomial.IsRoot.def, hw]
  -- For each `w`, at most 2 values of `z` satisfy `(M * z + a)^2 = D * (M * w + b)^2 + lam`.
  have hZ_fin : ∀ w : ℤ,
      ({ z : ℤ | (M * z + a) ^ 2 - D * (M * w + b) ^ 2 = lam }).Finite := by
    intro w
    set Pz : Polynomial ℤ :=
      (Polynomial.C M * Polynomial.X + Polynomial.C a) ^ 2 -
        Polynomial.C (D * (M * w + b) ^ 2 + lam)
    have hPz_expand : Pz =
        Polynomial.C (M ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (2 * M * a) * Polynomial.X +
        Polynomial.C (a ^ 2 - (D * (M * w + b) ^ 2 + lam)) := by
      simp only [Pz, map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring
    have hPz_ne : Pz ≠ 0 := by
      intro h0
      have hc2 : Pz.coeff 2 = 0 := by rw [h0]; simp
      rw [hPz_expand, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc2
      simp at hc2
      exact hM_ne hc2
    refine (Pz.roots.toFinset.finite_toSet).subset ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPz_ne,
      Polynomial.IsRoot.def, Pz, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linarith
  -- Combine finite `w` and finite `z` per `w`.
  have hcov :
      { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧ evalInt P p.1 p.2 = c } ⊆
      ⋃ w ∈ { w : ℤ | G.eval w = 0 },
        (fun z => (z, w)) '' { z : ℤ | (M * z + a) ^ 2 - D * (M * w + b) ^ 2 = lam } := by
    rintro ⟨z, w⟩ ⟨hR, hPc⟩
    have hwG : G.eval w = 0 := by
      have hr := hrem z w hR
      rw [hPc] at hr
      have hU : U.eval w = (M * z + a) * A₁.eval w := by
        simp only [U, Polynomial.eval_sub, Polynomial.eval_C]
        linarith
      have hQW : QW.eval w = (M * z + a) ^ 2 := by
        simp only [QW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        linarith
      simp only [G, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hU, hQW]
      ring
    exact Set.mem_biUnion hwG ⟨z, hR, rfl⟩
  exact (hW_fin.biUnion fun w _ => (hZ_fin w).image _).subset hcov

/-- Full Section 3 Pell conic certificate soundness:
given `D > 0` nonsquare, `λ ≠ 0`, `M ≥ 1`, a Pell unit `(r, s)` for `D`, a base solution
`(z₀, w₀)` of `R(z₀, w₀) = 0`, and `P, Q ∈ ℤ[Z, W]` such that `R` divides `f(P, Q)` on integer
zeros of `R` and either `P` or `Q` has a non-constant pseudo-division remainder modulo `R`,
`f` has infinitely many integer zeros. -/
theorem pellConic_pseudoDiv_cert_sound (f P Q : IntBivPoly)
    (D r s lam a b z₀ w₀ scale : ℤ) (M : ℕ)
    (A₀ A₁ : Polynomial ℤ)
    (hD_pos : 0 < D) (hD_nsq : ¬ IsSquare D)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hunit : r ^ 2 - D * s ^ 2 = 1)
    (hlam : lam ≠ 0) (hM : 1 ≤ M) (hscale : scale ≠ 0)
    (hbase : ((M : ℤ) * z₀ + a) ^ 2 - D * ((M : ℤ) * w₀ + b) ^ 2 = lam)
    (hdiv : ∀ z w : ℤ, ((M : ℤ) * z + a) ^ 2 - D * ((M : ℤ) * w + b) ^ 2 = lam →
      evalInt f (evalInt P z w) (evalInt Q z w) = 0)
    (hnonconst : 1 ≤ A₀.natDegree ∨ A₁ ≠ 0)
    (hrem :
      (∀ z w : ℤ, ((M : ℤ) * z + a) ^ 2 - D * ((M : ℤ) * w + b) ^ 2 = lam →
        scale * evalInt P z w = A₀.eval w + ((M : ℤ) * z + a) * A₁.eval w) ∨
      (∀ z w : ℤ, ((M : ℤ) * z + a) ^ 2 - D * ((M : ℤ) * w + b) ^ 2 = lam →
        scale * evalInt Q z w = A₀.eval w + ((M : ℤ) * z + a) * A₁.eval w)) :
    HasInfinitelyManyIntZeros f := by
  unfold HasInfinitelyManyIntZeros
  set S : Set (ℤ × ℤ) :=
    { p : ℤ × ℤ | ((M : ℤ) * p.1 + a) ^ 2 - D * ((M : ℤ) * p.2 + b) ^ 2 = lam }
  set φ : ℤ × ℤ → ℤ × ℤ := fun p => (evalInt P p.1 p.2, evalInt Q p.1 p.2)
  have hSinf : S.Infinite := pellCongruence_infinite D r s lam a b z₀ w₀ M hD_pos hr hs hunit hlam hM hbase
  have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hM))
  have himg : φ '' S ⊆ IntZeros f := by
    rintro _ ⟨p, hp, rfl⟩
    exact hdiv p.1 p.2 hp
  refine Set.Infinite.mono himg ?_
  intro hfin
  have hSfin : S.Finite := by
    have hcov : S ⊆ ⋃ q ∈ φ '' S, (S ∩ φ ⁻¹' {q}) := by
      intro p hp
      exact Set.mem_biUnion (Set.mem_image_of_mem φ hp) ⟨hp, rfl⟩
    refine (hfin.biUnion fun q _ => ?_).subset hcov
    rcases hrem with hremP | hremQ
    · refine (pellConic_finite_fiber_of_pseudoRem P A₀ A₁ D lam (M : ℤ) a b scale
        hD_pos hD_nsq hM_ne hscale hremP hnonconst q.1).subset ?_
      rintro p ⟨hp, hq⟩
      exact ⟨hp, (Prod.mk.inj hq).1⟩
    · refine (pellConic_finite_fiber_of_pseudoRem Q A₀ A₁ D lam (M : ℤ) a b scale
        hD_pos hD_nsq hM_ne hscale hremQ hnonconst q.2).subset ?_
      rintro p ⟨hp, hq⟩
      exact ⟨hp, (Prod.mk.inj hq).2⟩
  exact hSinf hSfin

/-! ### 4. Bivariate `ℓ₁`-norm and composition bounds (Section 3, eq. (101)–(102)) -/

/-- Sum of absolute values of coefficients `‖f‖₁ = ∑_e |coeff e f|`. -/
noncomputable def l1Norm (f : IntBivPoly) : ℕ :=
  ∑ e ∈ f.support, (f.coeff e).natAbs

theorem l1Norm_zero : l1Norm 0 = 0 := by
  simp [l1Norm]

theorem l1Norm_C (c : ℤ) : l1Norm (MvPolynomial.C c) = c.natAbs := by
  by_cases hc : c = 0
  · simp [hc, l1Norm]
  · unfold l1Norm
    have hsupp : (MvPolynomial.C c : IntBivPoly).support = {0} := by
      ext e
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases he : e = 0
      · subst he; simp [hc]
      · have hne : (0 : Fin 2 →₀ ℕ) ≠ e := Ne.symm he
        simp [he, hne]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_C]
    simp

theorem l1Norm_add_le (f g : IntBivPoly) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  unfold l1Norm
  have hsub : (f + g).support ⊆ f.support ∪ g.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at he
    rw [Finset.mem_union, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    by_contra h
    push Not at h
    exact he (by rw [h.1, h.2, add_zero])
  calc
    ∑ e ∈ (f + g).support, ((f + g).coeff e).natAbs
      ≤ ∑ e ∈ f.support ∪ g.support, ((f + g).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ e ∈ f.support ∪ g.support, ((f.coeff e).natAbs + (g.coeff e).natAbs) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
        exact Int.natAbs_add_le _ _
    _ = (∑ e ∈ f.support ∪ g.support, (f.coeff e).natAbs) +
        (∑ e ∈ f.support ∪ g.support, (g.coeff e).natAbs) := Finset.sum_add_distrib
    _ = (∑ e ∈ f.support, (f.coeff e).natAbs) + (∑ e ∈ g.support, (g.coeff e).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left
            (fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he])).symm
        · exact (Finset.sum_subset Finset.subset_union_right
            (fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he])).symm

theorem l1Norm_monomial_mul_le (e : Fin 2 →₀ ℕ) (c : ℤ) (g : IntBivPoly) :
    l1Norm (MvPolynomial.monomial e c * g) ≤ c.natAbs * l1Norm g := by
  unfold l1Norm
  by_cases hc : c = 0
  · simp [hc]
  · have hsub : (MvPolynomial.monomial e c * g).support ⊆ g.support.image (fun d => e + d) := by
      intro s hs
      rw [MvPolynomial.mem_support_iff] at hs
      rw [Finset.mem_image]
      by_contra hnot
      push Not at hnot
      apply hs
      rw [MvPolynomial.mul_def]
      simp only [Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro d' hd'
      have hd_eq : e = d := by
        have hne0 : (MvPolynomial.monomial e c).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_monomial] at hne0
        by_contra hne
        exact hne0 (by simp [hne])
      rw [← hd_eq]
      have hne : e + d' ≠ s := hnot d' hd'
      simp [hne]
    calc
      ∑ s ∈ (MvPolynomial.monomial e c * g).support, ((MvPolynomial.monomial e c * g).coeff s).natAbs
        ≤ ∑ s ∈ g.support.image (fun d => e + d), ((MvPolynomial.monomial e c * g).coeff s).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ d ∈ g.support, ((MvPolynomial.monomial e c * g).coeff (e + d)).natAbs := by
          rw [Finset.sum_image (fun a _ b _ hab => add_left_cancel hab)]
      _ = ∑ d ∈ g.support, (c * g.coeff d).natAbs := by
          refine Finset.sum_congr rfl fun d _ => ?_
          congr 1
          rw [MvPolynomial.coeff_monomial_mul]
      _ = c.natAbs * ∑ d ∈ g.support, (g.coeff d).natAbs := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => Int.natAbs_mul c (g.coeff d)

theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (F : ι → IntBivPoly) :
    l1Norm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, l1Norm (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (l1Norm_add_le _ _) (Nat.add_le_add_left ih _)

/-- Submultiplicativity of `l1Norm`: `‖f * g‖₁ ≤ ‖f‖₁ * ‖g‖₁`. -/
theorem l1Norm_mul_le (f g : IntBivPoly) : l1Norm (f * g) ≤ l1Norm f * l1Norm g := by
  conv_lhs => rw [f.as_sum, Finset.sum_mul]
  calc
    l1Norm (∑ e ∈ f.support, MvPolynomial.monomial e (f.coeff e) * g)
      ≤ ∑ e ∈ f.support, l1Norm (MvPolynomial.monomial e (f.coeff e) * g) := l1Norm_sum_le _ _
    _ ≤ ∑ e ∈ f.support, (f.coeff e).natAbs * l1Norm g :=
        Finset.sum_le_sum fun e _ => l1Norm_monomial_mul_le e (f.coeff e) g
    _ = (∑ e ∈ f.support, (f.coeff e).natAbs) * l1Norm g := (Finset.sum_mul _ _ _).symm
    _ = l1Norm f * l1Norm g := rfl

theorem l1Norm_one : l1Norm 1 = 1 := by
  simpa using l1Norm_C 1

theorem l1Norm_pow_le (f : IntBivPoly) (n : ℕ) : l1Norm (f ^ n) ≤ (l1Norm f) ^ n := by
  induction n with
  | zero => simp [l1Norm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (l1Norm_mul_le _ _) (Nat.mul_le_mul_right _ ih)

/-- Composition `f(P, Q)` in `ℤ[Z, W]`. -/
noncomputable def composeBiv (f P Q : IntBivPoly) : IntBivPoly :=
  MvPolynomial.aeval ![P, Q] f

/-- Section 3 norm bound (eq. (102)):
`‖f(P, Q)‖₁ ≤ ‖f‖₁ * max(1, ‖P‖₁, ‖Q‖₁)^(deg f)`. -/
theorem l1Norm_compose_le (f P Q : IntBivPoly) :
    l1Norm (composeBiv f P Q) ≤
      l1Norm f * (max 1 (max (l1Norm P) (l1Norm Q))) ^ f.totalDegree := by
  set B : ℕ := max 1 (max (l1Norm P) (l1Norm Q))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBP : l1Norm P ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBQ : l1Norm Q ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  unfold composeBiv
  conv_lhs => rw [f.as_sum, map_sum]
  calc
    l1Norm (∑ e ∈ f.support, MvPolynomial.aeval ![P, Q] (MvPolynomial.monomial e (f.coeff e)))
      ≤ ∑ e ∈ f.support, l1Norm (MvPolynomial.aeval ![P, Q] (MvPolynomial.monomial e (f.coeff e))) :=
        l1Norm_sum_le _ _
    _ ≤ ∑ e ∈ f.support, (f.coeff e).natAbs * B ^ f.totalDegree := by
        refine Finset.sum_le_sum fun e he => ?_
        have hmon :
            MvPolynomial.aeval ![P, Q] (MvPolynomial.monomial e (f.coeff e)) =
              MvPolynomial.C (f.coeff e) * (P ^ e 0 * Q ^ e 1) := by
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
          simp
        rw [hmon]
        have hdeg : e 0 + e 1 ≤ f.totalDegree := by
          have := MvPolynomial.le_totalDegree he
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        calc
          l1Norm (MvPolynomial.C (f.coeff e) * (P ^ e 0 * Q ^ e 1))
            ≤ l1Norm (MvPolynomial.C (f.coeff e)) * l1Norm (P ^ e 0 * Q ^ e 1) := l1Norm_mul_le _ _
          _ ≤ (f.coeff e).natAbs * (l1Norm (P ^ e 0) * l1Norm (Q ^ e 1)) := by
              rw [l1Norm_C]
              exact Nat.mul_le_mul_left _ (l1Norm_mul_le _ _)
          _ ≤ (f.coeff e).natAbs * ((l1Norm P) ^ e 0 * (l1Norm Q) ^ e 1) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (l1Norm_pow_le P _) (l1Norm_pow_le Q _))
          _ ≤ (f.coeff e).natAbs * (B ^ e 0 * B ^ e 1) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hBP _) (Nat.pow_le_pow_left hBQ _))
          _ = (f.coeff e).natAbs * B ^ (e 0 + e 1) := by rw [← pow_add]
          _ ≤ (f.coeff e).natAbs * B ^ f.totalDegree :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 hdeg)
    _ = l1Norm f * B ^ f.totalDegree := (Finset.sum_mul _ _ _).symm

/-- Section 3 degree bound (eq. (101)):
`deg f(P, Q) ≤ deg f * max(1, deg P, deg Q)`. -/
theorem totalDegree_compose_le (f P Q : IntBivPoly) :
    (composeBiv f P Q).totalDegree ≤
      f.totalDegree * max 1 (max P.totalDegree Q.totalDegree) := by
  set K : ℕ := max 1 (max P.totalDegree Q.totalDegree)
  have hKP : P.totalDegree ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKQ : Q.totalDegree ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  unfold composeBiv
  conv_lhs => rw [f.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun e he => ?_
  have hmon :
      MvPolynomial.aeval ![P, Q] (MvPolynomial.monomial e (f.coeff e)) =
        MvPolynomial.C (f.coeff e) * (P ^ e 0 * Q ^ e 1) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
    simp
  rw [hmon]
  have hdeg : e 0 + e 1 ≤ f.totalDegree := by
    have := MvPolynomial.le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  calc
    (MvPolynomial.C (f.coeff e) * (P ^ e 0 * Q ^ e 1)).totalDegree
      ≤ (MvPolynomial.C (f.coeff e)).totalDegree + (P ^ e 0 * Q ^ e 1).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (P ^ e 0 * Q ^ e 1).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
    _ ≤ (P ^ e 0).totalDegree + (Q ^ e 1).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ e 0 * P.totalDegree + e 1 * Q.totalDegree :=
        Nat.add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)
    _ ≤ e 0 * K + e 1 * K :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hKP) (Nat.mul_le_mul_left _ hKQ)
    _ = (e 0 + e 1) * K := (Nat.add_mul _ _ _).symm
    _ ≤ f.totalDegree * K := Nat.mul_le_mul_right K hdeg

end Smale5
