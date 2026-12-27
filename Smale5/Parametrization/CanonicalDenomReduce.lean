/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ParamPolyBounds

/-! # Reduction of the denominator

A change of the two homogeneous parameters puts the denominator in the required form.
Bézout identities control its value at a primitive pair.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial

namespace Smale5

/-! ### 1. Homogeneous Polynomial Evaluation and Linear Substitutions -/

/-- Linear substitution `(U, V) ↦ (p U + q V, r U + s V)` on `ℤ[U, V]`. -/
def linSubst (p q r s : ℤ) (P : IntBivPoly) : IntBivPoly :=
  MvPolynomial.aeval
    ![MvPolynomial.C p * varX + MvPolynomial.C q * varY,
      MvPolynomial.C r * varX + MvPolynomial.C s * varY] P

theorem evalInt_linSubst (p q r s : ℤ) (P : IntBivPoly) (u v : ℤ) :
    evalInt (linSubst p q r s P) u v = evalInt P (p * u + q * v) (r * u + s * v) := by
  unfold evalInt linSubst
  have hhom :
      (MvPolynomial.eval ![u, v]).comp
        (MvPolynomial.aeval
          ![MvPolynomial.C p * varX + MvPolynomial.C q * varY,
            MvPolynomial.C r * varX + MvPolynomial.C s * varY]).toRingHom =
      MvPolynomial.eval ![p * u + q * v, r * u + s * v] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp [varX, varY]
  exact RingHom.congr_fun hhom P

theorem evalInt_homog_eq_sum {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m) (u v : ℤ) :
    evalInt P u v = ∑ i ∈ Finset.range (m + 1), coeffIJ P i (m - i) * u ^ i * v ^ (m - i) := by
  classical
  unfold evalInt
  rw [MvPolynomial.eval_eq']
  have hsub : P.support ⊆ (Finset.range (m + 1)).image (fun i => monomialExp i (m - i)) := by
    intro e he
    have hdeg := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finset.mem_image]
    refine ⟨e 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext k; fin_cases k
    · simp [monomialExp]
    · simp [monomialExp]; omega
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_two]
      simp [coeffIJ, monomialExp, mul_assoc]
    · intro i _ j _ hij
      have := congrArg (fun e : Fin 2 →₀ ℕ => e 0) hij
      simpa [monomialExp] using this
  · intro e _ he
    rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]

theorem evalInt_homog_scale {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m) (t u v : ℤ) :
    evalInt P (t * u) (t * v) = t ^ m * evalInt P u v := by
  rw [evalInt_homog_eq_sum hP, evalInt_homog_eq_sum hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_pow, mul_pow]
  have htm : t ^ i * t ^ (m - i) = t ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
  calc coeffIJ P i (m - i) * (t ^ i * u ^ i) * (t ^ (m - i) * v ^ (m - i))
      = (t ^ i * t ^ (m - i)) * (coeffIJ P i (m - i) * u ^ i * v ^ (m - i)) := by ring
    _ = t ^ m * (coeffIJ P i (m - i) * u ^ i * v ^ (m - i)) := by rw [htm]

theorem evalInt_homog_zero {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m) (hm : 1 ≤ m) :
    evalInt P 0 0 = 0 := by
  have h := evalInt_homog_scale hP 0 0 0
  have h0 : (0 : ℤ) ^ m = 0 := zero_pow (by omega)
  simpa [h0] using h

theorem isHomogeneous_linSubst {P : IntBivPoly} {m : ℕ} (hP : P.IsHomogeneous m)
    (p q r s : ℤ) : (linSubst p q r s P).IsHomogeneous m := by
  unfold linSubst
  have hL1 : (MvPolynomial.C p * varX + MvPolynomial.C q * varY).IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) p).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) q).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [varX, varY] using h1.add h2
  have hL2 : (MvPolynomial.C r * varX + MvPolynomial.C s * varY).IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) r).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) s).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [varX, varY] using h1.add h2
  have hφ : ∀ i : Fin 2,
      (![MvPolynomial.C p * varX + MvPolynomial.C q * varY,
         MvPolynomial.C r * varX + MvPolynomial.C s * varY] i).IsHomogeneous 1 := by
    intro i; fin_cases i
    · exact hL1
    · exact hL2
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hdeg : ∑ i : Fin 2, e i = m := by
    have hd := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
    simpa using hd
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  have hp0 := (hφ 0).pow (e 0)
  have hp1 := (hφ 1).pow (e 1)
  have hmul := (MvPolynomial.isHomogeneous_C (Fin 2) (P.coeff e)).mul (hp0.mul hp1)
  have hsum : 0 + (1 * e 0 + 1 * e 1) = m := by
    rw [Fin.sum_univ_two] at hdeg; omega
  rwa [hsum] at hmul

theorem totalDegree_linSubst_le (p q r s : ℤ) (P : IntBivPoly) :
    (linSubst p q r s P).totalDegree ≤ P.totalDegree := by
  unfold linSubst
  have h1 : (MvPolynomial.C p * varX + MvPolynomial.C q * varY).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varY]
  have h2 : (MvPolynomial.C r * varX + MvPolynomial.C s * varY).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varX]
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C]; simp [varY]
  have hc := totalDegree_compose_le P
    (MvPolynomial.C p * varX + MvPolynomial.C q * varY)
    (MvPolynomial.C r * varX + MvPolynomial.C s * varY)
  have hmax : max 1 (max (MvPolynomial.C p * varX + MvPolynomial.C q * varY).totalDegree
      (MvPolynomial.C r * varX + MvPolynomial.C s * varY).totalDegree) ≤ 1 :=
    max_le le_rfl (max_le h1 h2)
  exact le_trans hc (by simpa using Nat.mul_le_mul_left P.totalDegree hmax)

/-- Coefficient bound under linear substitution:
`l1Norm (linSubst p q r s P) ≤ l1Norm P * (max (|p|+|q|) (|r|+|s|) + 1) ^ P.totalDegree`. -/
theorem l1Norm_linSubst_le (p q r s : ℤ) (P : IntBivPoly) :
    l1Norm (linSubst p q r s P) ≤
      l1Norm P * (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree := by
  set L1 := MvPolynomial.C p * varX + MvPolynomial.C q * varY
  set L2 := MvPolynomial.C r * varX + MvPolynomial.C s * varY
  set B := p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1
  have hX1 : l1Norm varX = 1 := by
    unfold l1Norm varX; rw [MvPolynomial.support_X]; simp
  have hY1 : l1Norm varY = 1 := by
    unfold l1Norm varY; rw [MvPolynomial.support_X]; simp
  have hL1 : l1Norm L1 ≤ B := by
    calc l1Norm L1 ≤ l1Norm (MvPolynomial.C p * varX) + l1Norm (MvPolynomial.C q * varY) :=
          l1Norm_add_le _ _
      _ ≤ l1Norm (MvPolynomial.C p) * l1Norm varX + l1Norm (MvPolynomial.C q) * l1Norm varY :=
          Nat.add_le_add (l1Norm_mul_le _ _) (l1Norm_mul_le _ _)
      _ = p.natAbs * 1 + q.natAbs * 1 := by
          rw [l1Norm_C, l1Norm_C, hX1, hY1]
      _ ≤ B := by omega
  have hL2 : l1Norm L2 ≤ B := by
    calc l1Norm L2 ≤ l1Norm (MvPolynomial.C r * varX) + l1Norm (MvPolynomial.C s * varY) :=
          l1Norm_add_le _ _
      _ ≤ l1Norm (MvPolynomial.C r) * l1Norm varX + l1Norm (MvPolynomial.C s) * l1Norm varY :=
          Nat.add_le_add (l1Norm_mul_le _ _) (l1Norm_mul_le _ _)
      _ = r.natAbs * 1 + s.natAbs * 1 := by
          rw [l1Norm_C, l1Norm_C, hX1, hY1]
      _ ≤ B := by omega
  have hcomp := l1Norm_compose_le P L1 L2
  have hmax : max 1 (max (l1Norm L1) (l1Norm L2)) ≤ B :=
    max_le (by omega) (max_le hL1 hL2)
  exact le_trans hcomp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax _))

theorem maxCoeff2_linSubst_le (p q r s : ℤ) (P : IntBivPoly) :
    maxCoeff2 (linSubst p q r s P) ≤
      (P.totalDegree + 1) ^ 2 * maxCoeff2 P *
        (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree := by
  calc maxCoeff2 (linSubst p q r s P)
      ≤ l1Norm (linSubst p q r s P) := maxCoeff2_le_l1Norm _
    _ ≤ l1Norm P * (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree :=
        l1Norm_linSubst_le p q r s P
    _ ≤ ((P.totalDegree + 1) ^ 2 * maxCoeff2 P) *
          (p.natAbs + q.natAbs + r.natAbs + s.natAbs + 1) ^ P.totalDegree :=
        Nat.mul_le_mul_right _ (l1Norm_le_mul_maxCoeff2 P)

/-- **Coprime preimage preservation under invertible integer linear substitution**:
if `A, B, C` are homogeneous of degree `m ≥ 1`, `Δ = p * s - q * r ≠ 0`, and `(u, v)` yields
an integer point `(x, y) = (A(u,v)/C(u,v), B(u,v)/C(u,v))`, then there exists a **coprime** pair
`(u', v')` yielding the exact same integer point under `(linSubst A, linSubst B, linSubst C)`. -/
theorem coprime_preimage_of_linSubst {A B C : IntBivPoly} {m : ℕ}
    (hm : 1 ≤ m) (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    {p q r s : ℤ} (hdet : p * s - q * r ≠ 0)
    {u v : ℤ} (hC0 : evalInt C u v ≠ 0)
    (hdivA : evalInt C u v ∣ evalInt A u v) (hdivB : evalInt C u v ∣ evalInt B u v) :
    ∃ u' v' : ℤ, IsCoprime u' v' ∧
      evalInt (linSubst p q r s C) u' v' ≠ 0 ∧
      evalInt (linSubst p q r s C) u' v' ∣ evalInt (linSubst p q r s A) u' v' ∧
      evalInt (linSubst p q r s C) u' v' ∣ evalInt (linSubst p q r s B) u' v' ∧
      evalInt (linSubst p q r s A) u' v' / evalInt (linSubst p q r s C) u' v' =
        evalInt A u v / evalInt C u v ∧
      evalInt (linSubst p q r s B) u' v' / evalInt (linSubst p q r s C) u' v' =
        evalInt B u v / evalInt C u v := by
  set Δ : ℤ := p * s - q * r
  set u₁ : ℤ := s * u - q * v
  set v₁ : ℤ := -r * u + p * v
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨rfl, rfl⟩
    exact hC0 (evalInt_homog_zero hC hm)
  have hu₁v₁_ne : u₁ ≠ 0 ∨ v₁ ≠ 0 := by
    by_contra h
    push_neg at h
    rcases h with ⟨h1, h2⟩
    have hdu : Δ * u = 0 := by
      have : Δ * u = p * u₁ + q * v₁ := by simp only [Δ, u₁, v₁]; ring
      rw [this, h1, h2]; ring
    have hdv : Δ * v = 0 := by
      have : Δ * v = r * u₁ + s * v₁ := by simp only [Δ, u₁, v₁]; ring
      rw [this, h1, h2]; ring
    rcases huv_ne with hu | hv
    · exact (mul_ne_zero hdet hu) hdu
    · exact (mul_ne_zero hdet hv) hdv
  set d : ℕ := Int.gcd u₁ v₁
  have hd_pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have hgcd := Int.gcd_eq_zero_iff.mp hd0
    rcases hu₁v₁_ne with h | h
    · exact h hgcd.1
    · exact h hgcd.2
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  obtain ⟨u', hu'⟩ : (d : ℤ) ∣ u₁ := Int.gcd_dvd_left u₁ v₁
  obtain ⟨v', hv'⟩ : (d : ℤ) ∣ v₁ := Int.gcd_dvd_right u₁ v₁
  have hcop : IsCoprime u' v' := by
    have hgcd_eq : Int.gcd u' v' = 1 := by
      have hmul : Int.gcd ((d : ℤ) * u') ((d : ℤ) * v') = d * Int.gcd u' v' := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      rw [← hu', ← hv'] at hmul
      have : d * 1 = d * Int.gcd u' v' := by simpa [d] using hmul
      exact (Nat.mul_left_cancel hd_pos this).symm
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd_eq
  have hscale : ∀ {P : IntBivPoly}, P.IsHomogeneous m →
      (d : ℤ) ^ m * evalInt (linSubst p q r s P) u' v' = Δ ^ m * evalInt P u v := by
    intro P hP
    rw [evalInt_linSubst, ← evalInt_homog_scale hP (d : ℤ), ← evalInt_homog_scale hP Δ]
    congr 1
    · calc (d : ℤ) * (p * u' + q * v')
          = p * ((d : ℤ) * u') + q * ((d : ℤ) * v') := by ring
        _ = p * u₁ + q * v₁ := by rw [← hu', ← hv']
        _ = Δ * u := by simp only [Δ, u₁, v₁]; ring
    · calc (d : ℤ) * (r * u' + s * v')
          = r * ((d : ℤ) * u') + s * ((d : ℤ) * v') := by ring
        _ = r * u₁ + s * v₁ := by rw [← hu', ← hv']
        _ = Δ * v := by simp only [Δ, u₁, v₁]; ring
  have hdm : (d : ℤ) ^ m ≠ 0 := pow_ne_zero m hdZ
  have hΔm : Δ ^ m ≠ 0 := pow_ne_zero m hdet
  have hCs := hscale hC
  have hAs := hscale hA
  have hBs := hscale hB
  have hC'0 : evalInt (linSubst p q r s C) u' v' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hCs
    exact mul_ne_zero hΔm hC0 hCs.symm
  obtain ⟨qx, hqx⟩ := hdivA
  obtain ⟨qy, hqy⟩ := hdivB
  have hA'_eq : evalInt (linSubst p q r s A) u' v' = evalInt (linSubst p q r s C) u' v' * qx := by
    apply mul_left_cancel₀ hdm
    calc (d : ℤ) ^ m * evalInt (linSubst p q r s A) u' v'
        = Δ ^ m * evalInt A u v := hAs
      _ = Δ ^ m * (evalInt C u v * qx) := by rw [hqx]
      _ = (Δ ^ m * evalInt C u v) * qx := by ring
      _ = ((d : ℤ) ^ m * evalInt (linSubst p q r s C) u' v') * qx := by rw [hCs]
      _ = (d : ℤ) ^ m * (evalInt (linSubst p q r s C) u' v' * qx) := by ring
  have hB'_eq : evalInt (linSubst p q r s B) u' v' = evalInt (linSubst p q r s C) u' v' * qy := by
    apply mul_left_cancel₀ hdm
    calc (d : ℤ) ^ m * evalInt (linSubst p q r s B) u' v'
        = Δ ^ m * evalInt B u v := hBs
      _ = Δ ^ m * (evalInt C u v * qy) := by rw [hqy]
      _ = (Δ ^ m * evalInt C u v) * qy := by ring
      _ = ((d : ℤ) ^ m * evalInt (linSubst p q r s C) u' v') * qy := by rw [hCs]
      _ = (d : ℤ) ^ m * (evalInt (linSubst p q r s C) u' v' * qy) := by ring
  refine ⟨u', v', hcop, hC'0, ⟨qx, hA'_eq⟩, ⟨qy, hB'_eq⟩, ?_, ?_⟩
  · rw [hA'_eq, hqx, Int.mul_ediv_cancel_left _ hC'0, Int.mul_ediv_cancel_left _ hC0]
  · rw [hB'_eq, hqy, Int.mul_ediv_cancel_left _ hC'0, Int.mul_ediv_cancel_left _ hC0]

/-- Curve membership is preserved under any invertible linear substitution of a homogeneous
parametrization `(A, B, C)`. -/
theorem onCurve_of_linSubst {g A B C : IntBivPoly} {m : ℕ}
    (_hm : 1 ≤ m) (_hA : A.IsHomogeneous m) (_hB : B.IsHomogeneous m) (_hC : C.IsHomogeneous m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    (p q r s : ℤ) :
    ∀ u v : ℤ, evalInt (linSubst p q r s C) u v ≠ 0 →
      evalInt (linSubst p q r s C) u v ∣ evalInt (linSubst p q r s A) u v →
      evalInt (linSubst p q r s C) u v ∣ evalInt (linSubst p q r s B) u v →
      evalInt g (evalInt (linSubst p q r s A) u v / evalInt (linSubst p q r s C) u v)
        (evalInt (linSubst p q r s B) u v / evalInt (linSubst p q r s C) u v) = 0 := by
  intro u v hC0 hdivA hdivB
  simp only [evalInt_linSubst] at hC0 hdivA hdivB ⊢
  exact hon (p * u + q * v) (r * u + s * v) hC0 hdivA hdivB

/-! ### 2. Homogeneous Linear and Quadratic Bézout Divisibility -/

/-- If `A` is homogeneous of degree `m`, `IsCoprime u v`, and `v ∣ A(u, v)`, then `v ∣ A(1, 0)`. -/
theorem dvd_eval_one_zero_of_homog {A : IntBivPoly} {m : ℕ} (hA : A.IsHomogeneous m)
    {u v : ℤ} (hcop : IsCoprime u v) (hdiv : v ∣ evalInt A u v) :
    v ∣ evalInt A 1 0 := by
  have h10 : evalInt A 1 0 = coeffIJ A m 0 := by
    rw [evalInt_homog_eq_sum hA]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi hne
      have hlt : i < m := by
        have := Finset.mem_range.mp hi; omega
      have hpos : 0 < m - i := by omega
      simp [zero_pow (Nat.ne_of_gt hpos)]
    · intro hm_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
  have hcong : v ∣ evalInt A u v - coeffIJ A m 0 * u ^ m := by
    rw [evalInt_homog_eq_sum hA, Finset.sum_range_succ]
    have hEq :
        (∑ x ∈ Finset.range m, coeffIJ A x (m - x) * u ^ x * v ^ (m - x)) +
          coeffIJ A m (m - m) * u ^ m * v ^ (m - m) - coeffIJ A m 0 * u ^ m =
        ∑ x ∈ Finset.range m, coeffIJ A x (m - x) * u ^ x * v ^ (m - x) := by
      simp
    rw [hEq]
    refine Finset.dvd_sum fun i hi => ?_
    have hlt : i < m := Finset.mem_range.mp hi
    have hsub : m - i = (m - i - 1) + 1 := by omega
    rw [hsub, pow_succ]
    exact ⟨coeffIJ A i (m - i - 1 + 1) * u ^ i * v ^ (m - i - 1), by ring⟩
  have hdvdu : v ∣ coeffIJ A m 0 * u ^ m := by
    have hEq : coeffIJ A m 0 * u ^ m = evalInt A u v - (evalInt A u v - coeffIJ A m 0 * u ^ m) := by
      ring
    rw [hEq]
    exact dvd_sub hdiv hcong
  have hcop' : IsCoprime v (u ^ m) := hcop.symm.pow_right
  rw [h10]
  exact hcop'.dvd_of_dvd_mul_right hdvdu

/-- If `A` is homogeneous of degree `m`, `IsCoprime u v`, and `u ∣ A(u, v)`, then `u ∣ A(0, 1)`. -/
theorem dvd_eval_zero_one_of_homog {A : IntBivPoly} {m : ℕ} (hA : A.IsHomogeneous m)
    {u v : ℤ} (hcop : IsCoprime u v) (hdiv : u ∣ evalInt A u v) :
    u ∣ evalInt A 0 1 := by
  have h01 : evalInt A 0 1 = coeffIJ A 0 m := by
    rw [evalInt_homog_eq_sum hA]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hne
      simp [zero_pow hne]
    · intro h0_not; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0_not
  have hcong : u ∣ evalInt A u v - coeffIJ A 0 m * v ^ m := by
    rw [evalInt_homog_eq_sum hA, Finset.sum_range_succ']
    have hEq :
        (∑ k ∈ Finset.range m, coeffIJ A (k + 1) (m - (k + 1)) * u ^ (k + 1) * v ^ (m - (k + 1))) +
          coeffIJ A 0 (m - 0) * u ^ 0 * v ^ (m - 0) - coeffIJ A 0 m * v ^ m =
        ∑ k ∈ Finset.range m, coeffIJ A (k + 1) (m - (k + 1)) * u ^ (k + 1) * v ^ (m - (k + 1)) := by
      simp
    rw [hEq]
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    have : coeffIJ A (k + 1) (m - (k + 1)) * (u ^ k * u) * v ^ (m - (k + 1)) =
        u * (coeffIJ A (k + 1) (m - (k + 1)) * u ^ k * v ^ (m - (k + 1))) := by ring
    rw [this]
    exact dvd_mul_right u _
  have hdvdv : u ∣ coeffIJ A 0 m * v ^ m := by
    have hEq : coeffIJ A 0 m * v ^ m = evalInt A u v - (evalInt A u v - coeffIJ A 0 m * v ^ m) := by
      ring
    rw [hEq]
    exact dvd_sub hdiv hcong
  have hcop' : IsCoprime u (v ^ m) := hcop.pow_right
  rw [h01]
  exact hcop'.dvd_of_dvd_mul_right hdvdv

/-- Even-degree coefficient sum `p₀(A, m, D) = ∑_{2k ≤ m} a_{2k, m-2k} D^k`. -/
def quadEvenSum (A : IntBivPoly) (m : ℕ) (D : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), if i % 2 = 0 then coeffIJ A i (m - i) * D ^ (i / 2) else 0

/-- Odd-degree coefficient sum `p₁(A, m, D) = ∑_{2k+1 ≤ m} a_{2k+1, m-2k-1} D^k`. -/
def quadOddSum (A : IntBivPoly) (m : ℕ) (D : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), if i % 2 = 1 then coeffIJ A i (m - i) * D ^ (i / 2) else 0

/-- Explicit quadratic-norm Bézout bound `K = p₀² - D p₁²` for `A` modulo `U² - D V²`. -/
def quadNormK (A : IntBivPoly) (m : ℕ) (D : ℤ) : ℤ :=
  quadEvenSum A m D ^ 2 - D * quadOddSum A m D ^ 2

private lemma dvd_sub_pow_of_dvd_sub {lam a b : ℤ} (h : lam ∣ a - b) (k : ℕ) :
    lam ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right ih _)

/-- Reduction of a homogeneous polynomial `A` of degree `m ≥ 1` modulo `λ = u² - D v²`:
`λ ∣ A(u, v) - (p₀ v + p₁ u) v^{m-1}`. -/
theorem dvd_evalInt_sub_quadReduce {A : IntBivPoly} {m : ℕ} (hA : A.IsHomogeneous m) (hm : 1 ≤ m)
    (D u v : ℤ) :
    (u ^ 2 - D * v ^ 2) ∣
      evalInt A u v - (quadEvenSum A m D * v + quadOddSum A m D * u) * v ^ (m - 1) := by
  set lam : ℤ := u ^ 2 - D * v ^ 2
  have hbase : lam ∣ u ^ 2 - D * v ^ 2 := dvd_refl lam
  rw [evalInt_homog_eq_sum hA]
  have hsplit :
      (quadEvenSum A m D * v + quadOddSum A m D * u) * v ^ (m - 1) =
      ∑ i ∈ Finset.range (m + 1),
        (if i % 2 = 0 then coeffIJ A i (m - i) * D ^ (i / 2) * v ^ m
         else coeffIJ A i (m - i) * D ^ (i / 2) * u * v ^ (m - 1)) := by
    unfold quadEvenSum quadOddSum
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpar : i % 2 = 0
    · have h1 : ¬ (i % 2 = 1) := by omega
      rw [if_pos hpar, if_neg h1, if_pos hpar]
      have hm1 : 1 + (m - 1) = m := by omega
      calc (coeffIJ A i (m - i) * D ^ (i / 2) * v + 0 * u) * v ^ (m - 1)
          = coeffIJ A i (m - i) * D ^ (i / 2) * (v ^ 1 * v ^ (m - 1)) := by ring
        _ = coeffIJ A i (m - i) * D ^ (i / 2) * v ^ m := by rw [← pow_add, hm1]
    · have h1 : i % 2 = 1 := by omega
      rw [if_neg hpar, if_pos h1, if_neg hpar]
      ring
  rw [hsplit, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow := dvd_sub_pow_of_dvd_sub hbase (i / 2)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  by_cases hpar : i % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have h2 : 2 * (i / 2) = i := by omega
    rw [h2] at hpow
    have hEq :
        coeffIJ A i (m - i) * u ^ i * v ^ (m - i) - coeffIJ A i (m - i) * D ^ (i / 2) * v ^ m =
        coeffIJ A i (m - i) * v ^ (m - i) * (u ^ i - D ^ (i / 2) * v ^ i) := by
      have hvm : v ^ i * v ^ (m - i) = v ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
      calc coeffIJ A i (m - i) * u ^ i * v ^ (m - i) - coeffIJ A i (m - i) * D ^ (i / 2) * v ^ m
          = coeffIJ A i (m - i) * u ^ i * v ^ (m - i) -
              coeffIJ A i (m - i) * D ^ (i / 2) * (v ^ i * v ^ (m - i)) := by rw [hvm]
        _ = coeffIJ A i (m - i) * v ^ (m - i) * (u ^ i - D ^ (i / 2) * v ^ i) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_right hpow _
  · simp only [hpar, ↓reduceIte]
    have h2 : 2 * (i / 2) + 1 = i := by omega
    have h2le : 2 * (i / 2) ≤ m - 1 := by omega
    have hEq :
        coeffIJ A i (m - i) * u ^ i * v ^ (m - i) -
          coeffIJ A i (m - i) * D ^ (i / 2) * u * v ^ (m - 1) =
        coeffIJ A i (m - i) * u * v ^ (m - i) *
          (u ^ (2 * (i / 2)) - D ^ (i / 2) * v ^ (2 * (i / 2))) := by
      have hui : u ^ i = u * u ^ (2 * (i / 2)) := by
        conv_lhs => rw [← h2, pow_succ, mul_comm]
      have hvm : v ^ (2 * (i / 2)) * v ^ (m - i) = v ^ (m - 1) := by
        rw [← pow_add]
        congr 1; omega
      calc coeffIJ A i (m - i) * u ^ i * v ^ (m - i) -
              coeffIJ A i (m - i) * D ^ (i / 2) * u * v ^ (m - 1)
          = coeffIJ A i (m - i) * (u * u ^ (2 * (i / 2))) * v ^ (m - i) -
              coeffIJ A i (m - i) * D ^ (i / 2) * u * (v ^ (2 * (i / 2)) * v ^ (m - i)) := by
            rw [hui, hvm]
        _ = coeffIJ A i (m - i) * u * v ^ (m - i) *
              (u ^ (2 * (i / 2)) - D ^ (i / 2) * v ^ (2 * (i / 2))) := by ring
    rw [hEq]
    exact dvd_mul_of_dvd_right hpow _

/-- **Elementary quadratic-norm Bézout divisibility**:
if `A` is homogeneous of degree `m ≥ 1`, `IsCoprime u v`, and `(u² - D v²) ∣ A(u, v)`,
then `(u² - D v²) ∣ quadNormK A m D`. -/
theorem dvd_quadNormK_of_homog {A : IntBivPoly} {m : ℕ} (hA : A.IsHomogeneous m) (hm : 1 ≤ m)
    (D u v : ℤ) (hcop : IsCoprime u v) (hdiv : (u ^ 2 - D * v ^ 2) ∣ evalInt A u v) :
    (u ^ 2 - D * v ^ 2) ∣ quadNormK A m D := by
  set lam : ℤ := u ^ 2 - D * v ^ 2
  set p₀ : ℤ := quadEvenSum A m D
  set p₁ : ℤ := quadOddSum A m D
  have hred := dvd_evalInt_sub_quadReduce hA hm D u v
  have hdvd1 : lam ∣ (p₀ * v + p₁ * u) * v ^ (m - 1) := by
    have hEq : (p₀ * v + p₁ * u) * v ^ (m - 1) =
        evalInt A u v - (evalInt A u v - (p₀ * v + p₁ * u) * v ^ (m - 1)) := by ring
    rw [hEq]
    exact dvd_sub hdiv hred
  have hdvd2 : lam ∣ (p₀ ^ 2 - D * p₁ ^ 2) * v ^ (m + 1) := by
    have hEq :
        (p₀ ^ 2 - D * p₁ ^ 2) * v ^ (m + 1) =
        (p₀ * v - p₁ * u) * ((p₀ * v + p₁ * u) * v ^ (m - 1)) +
          p₁ ^ 2 * v ^ (m - 1) * lam := by
      have hm2 : v ^ (m + 1) = v ^ 2 * v ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hm2]
      simp only [lam]
      ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_right hdvd1 _) (dvd_mul_left lam _)
  have hcop_lam_v : IsCoprime lam v := by
    rcases hcop.pow_left (m := 2) with ⟨a, b, hab⟩
    refine ⟨a, b + a * D * v, ?_⟩
    simp only [lam]
    linear_combination hab
  have hcop_pow : IsCoprime lam (v ^ (m + 1)) := hcop_lam_v.pow_right
  exact hcop_pow.dvd_of_dvd_mul_right hdvd2

/-- If `D` is not a square in `ℤ` and `(p₀, p₁) ≠ (0, 0)`, then `quadNormK A m D ≠ 0`. -/
theorem quadNormK_ne_zero_of_nonsquare {A : IntBivPoly} {m : ℕ} {D : ℤ}
    (hnonsq : ¬ IsSquare D)
    (hne : quadEvenSum A m D ≠ 0 ∨ quadOddSum A m D ≠ 0) :
    quadNormK A m D ≠ 0 := by
  intro h0
  unfold quadNormK at h0
  set p₀ := quadEvenSum A m D
  set p₁ := quadOddSum A m D
  have heq : p₀ ^ 2 = D * p₁ ^ 2 := sub_eq_zero.mp h0
  by_cases hp1 : p₁ = 0
  · rw [hp1, zero_pow (by norm_num), mul_zero] at heq
    have hp0 : p₀ = 0 := sq_eq_zero_iff.mp heq
    rcases hne with h | h
    · exact h hp0
    · exact h hp1
  · have hdiv_sq : p₁ ^ 2 ∣ p₀ ^ 2 := ⟨D, by linarith⟩
    have hdiv : p₁ ∣ p₀ := by
      have hn : p₁.natAbs ^ 2 ∣ p₀.natAbs ^ 2 := by
        simpa [← Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdiv_sq
      have h1 : p₁.natAbs ∣ p₀.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hn
      exact Int.natAbs_dvd_natAbs.mp h1
    obtain ⟨q, hq⟩ := hdiv
    rw [hq] at heq
    have hD : D = q * q := by
      have : p₁ ^ 2 * (q * q) = p₁ ^ 2 * D := by linarith
      exact (mul_left_cancel₀ (pow_ne_zero 2 hp1) this).symm
    exact hnonsq ⟨q, hD⟩

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- Explicit magnitude bound for `quadEvenSum`, `quadOddSum`, and `quadNormK`. -/
theorem natAbs_quadEvenSum_le (A : IntBivPoly) (m : ℕ) (D : ℤ) :
    (quadEvenSum A m D).natAbs ≤ (m + 1) * maxCoeff2 A * (D.natAbs + 1) ^ m := by
  unfold quadEvenSum
  refine le_trans (natAbs_sum_le _ _) ?_
  calc ∑ i ∈ Finset.range (m + 1),
          (if i % 2 = 0 then coeffIJ A i (m - i) * D ^ (i / 2) else 0).natAbs
      ≤ ∑ _i ∈ Finset.range (m + 1), (maxCoeff2 A * (D.natAbs + 1) ^ m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_pow]
          have h1 : (coeffIJ A i (m - i)).natAbs ≤ maxCoeff2 A := natAbs_coeff_le_maxCoeff2 A _
          have h2 : D.natAbs ^ (i / 2) ≤ (D.natAbs + 1) ^ m := by
            have hi' : i / 2 ≤ m := by
              have := Finset.mem_range.mp hi; omega
            exact le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) hi')
          exact Nat.mul_le_mul h1 h2
        · simp
    _ = (m + 1) * (maxCoeff2 A * (D.natAbs + 1) ^ m) := by simp
    _ = (m + 1) * maxCoeff2 A * (D.natAbs + 1) ^ m := by ring

theorem natAbs_quadOddSum_le (A : IntBivPoly) (m : ℕ) (D : ℤ) :
    (quadOddSum A m D).natAbs ≤ (m + 1) * maxCoeff2 A * (D.natAbs + 1) ^ m := by
  unfold quadOddSum
  refine le_trans (natAbs_sum_le _ _) ?_
  calc ∑ i ∈ Finset.range (m + 1),
          (if i % 2 = 1 then coeffIJ A i (m - i) * D ^ (i / 2) else 0).natAbs
      ≤ ∑ _i ∈ Finset.range (m + 1), (maxCoeff2 A * (D.natAbs + 1) ^ m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_pow]
          have h1 : (coeffIJ A i (m - i)).natAbs ≤ maxCoeff2 A := natAbs_coeff_le_maxCoeff2 A _
          have h2 : D.natAbs ^ (i / 2) ≤ (D.natAbs + 1) ^ m := by
            have hi' : i / 2 ≤ m := by
              have := Finset.mem_range.mp hi; omega
            exact le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) hi')
          exact Nat.mul_le_mul h1 h2
        · simp
    _ = (m + 1) * (maxCoeff2 A * (D.natAbs + 1) ^ m) := by simp
    _ = (m + 1) * maxCoeff2 A * (D.natAbs + 1) ^ m := by ring

theorem natAbs_quadNormK_le (A : IntBivPoly) (m : ℕ) (D : ℤ) :
    (quadNormK A m D).natAbs ≤
      2 * (m + 1) ^ 2 * maxCoeff2 A ^ 2 * (D.natAbs + 1) ^ (2 * m + 1) := by
  unfold quadNormK
  set B := (m + 1) * maxCoeff2 A * (D.natAbs + 1) ^ m
  have h0 : (quadEvenSum A m D).natAbs ≤ B := natAbs_quadEvenSum_le A m D
  have h1 : (quadOddSum A m D).natAbs ≤ B := natAbs_quadOddSum_le A m D
  have hsub : (quadEvenSum A m D ^ 2 - D * quadOddSum A m D ^ 2).natAbs ≤
      (quadEvenSum A m D).natAbs ^ 2 + D.natAbs * (quadOddSum A m D).natAbs ^ 2 := by
    calc (quadEvenSum A m D ^ 2 - D * quadOddSum A m D ^ 2).natAbs
        ≤ (quadEvenSum A m D ^ 2).natAbs + (D * quadOddSum A m D ^ 2).natAbs :=
          Int.natAbs_sub_le _ _
      _ = (quadEvenSum A m D).natAbs ^ 2 + D.natAbs * (quadOddSum A m D).natAbs ^ 2 := by
          rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow]
  have hB2 : B ^ 2 = (m + 1) ^ 2 * maxCoeff2 A ^ 2 * (D.natAbs + 1) ^ (2 * m) := by
    simp only [B]; ring
  calc (quadEvenSum A m D ^ 2 - D * quadOddSum A m D ^ 2).natAbs
      ≤ (quadEvenSum A m D).natAbs ^ 2 + D.natAbs * (quadOddSum A m D).natAbs ^ 2 := hsub
    _ ≤ B ^ 2 + D.natAbs * B ^ 2 :=
        Nat.add_le_add (Nat.pow_le_pow_left h0 2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2))
    _ = (D.natAbs + 1) * B ^ 2 := by ring
    _ ≤ 2 * ((D.natAbs + 1) * B ^ 2) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * (m + 1) ^ 2 * maxCoeff2 A ^ 2 * (D.natAbs + 1) ^ (2 * m + 1) := by
        rw [hB2, pow_succ]; ring

/-! ### 3. Non-Constancy (`hnc`) for Cases (1) and (4) -/

/-- Univariate slice `t ↦ A(t, 1)` of a homogeneous polynomial `A` of degree `m`. -/
def homogUnivar (A : IntBivPoly) (m : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (coeffIJ A i (m - i) : ℚ) * Polynomial.X ^ i

lemma eval_homogUnivar {A : IntBivPoly} {m : ℕ} (hA : A.IsHomogeneous m) (u v : ℤ) (hv : v ≠ 0) :
    (homogUnivar A m).eval ((u : ℚ) / (v : ℚ)) * (v : ℚ) ^ m = (evalInt A u v : ℚ) := by
  have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  rw [evalInt_homog_eq_sum hA]
  unfold homogUnivar
  rw [Polynomial.eval_finset_sum, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    div_pow]
  have hvm : (v : ℚ) ^ m = (v : ℚ) ^ i * (v : ℚ) ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_of_le him]
  rw [hvm]
  field_simp [hvQ]

/-- **Case (1) Non-Constancy**: if `A, B` are homogeneous of degree `m` and `(A / V^m, B / V^m)`
is non-constant on `ℤ × (ℤ \ {0})`, then `(A(M t + u₀, v), B(M t + u₀, v))` is non-constant in `t`
for every `v ≠ 0, M ≠ 0, u₀`. -/
theorem singleLinear_hnc_of_nonconst {A B : IntBivPoly} {m : ℕ}
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * v₂ ^ m ≠ evalInt A u₂ v₂ * v₁ ^ m ∨
       evalInt B u₁ v₁ * v₂ ^ m ≠ evalInt B u₂ v₂ * v₁ ^ m)) :
    ∀ (v M u₀ : ℤ), v ≠ 0 → M ≠ 0 →
      ∃ t₁ t₂ : ℤ,
        evalInt A (M * t₁ + u₀) v ≠ evalInt A (M * t₂ + u₀) v ∨
        evalInt B (M * t₁ + u₀) v ≠ evalInt B (M * t₂ + u₀) v := by
  intro v M u₀ hv hM
  by_contra hconst
  push_neg at hconst
  have hconst_poly : ∀ {P : IntBivPoly}, P.IsHomogeneous m →
      (∀ t₁ t₂ : ℤ, evalInt P (M * t₁ + u₀) v = evalInt P (M * t₂ + u₀) v) →
      ∀ u₁ v₁ u₂ v₂ : ℤ, v₁ ≠ 0 → v₂ ≠ 0 →
        evalInt P u₁ v₁ * v₂ ^ m = evalInt P u₂ v₂ * v₁ ^ m := by
    intro P hP hPconst u₁ v₁ u₂ v₂ hv₁ hv₂
    set q : Polynomial ℚ := homogUnivar P m - Polynomial.C ((evalInt P u₀ v : ℚ) / (v : ℚ) ^ m)
    have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
    have hMQ : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
    have hq_zero_at : ∀ t : ℤ, q.eval (((M * t + u₀ : ℤ) : ℚ) / (v : ℚ)) = 0 := by
      intro t
      simp only [q, Polynomial.eval_sub, Polynomial.eval_C]
      have h1 := eval_homogUnivar hP (M * t + u₀) v hv
      have h2 := hPconst t 0
      simp only [mul_zero, zero_add] at h2
      rw [h2] at h1
      have h3 : (homogUnivar P m).eval (((M * t + u₀ : ℤ) : ℚ) / (v : ℚ)) =
          (evalInt P u₀ v : ℚ) / (v : ℚ) ^ m := by
        rw [eq_div_iff (pow_ne_zero m hvQ)]
        exact h1
      rw [h3, sub_self]
    have hq_eq_zero : q = 0 := by
      by_contra hq0
      have hfin : (Set.range (fun t : ℤ => ((M * t + u₀ : ℤ) : ℚ) / (v : ℚ))).Finite := by
        refine (q.roots.toFinset.finite_toSet).subset ?_
        rintro _ ⟨t, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
        exact hq_zero_at t
      have hinj : Function.Injective (fun t : ℤ => ((M * t + u₀ : ℤ) : ℚ) / (v : ℚ)) := by
        intro t₁ t₂ ht
        have h1 : ((M * t₁ + u₀ : ℤ) : ℚ) = ((M * t₂ + u₀ : ℤ) : ℚ) := by
          have := congrArg (· * (v : ℚ)) ht
          rwa [div_mul_cancel₀ _ hvQ, div_mul_cancel₀ _ hvQ] at this
        have h2 : M * t₁ + u₀ = M * t₂ + u₀ := Int.cast_injective h1
        exact mul_left_cancel₀ hM (by linarith)
      exact Set.infinite_range_of_injective hinj hfin
    have hP_eval : ∀ w z : ℤ, z ≠ 0 →
        (evalInt P w z : ℚ) = ((evalInt P u₀ v : ℚ) / (v : ℚ) ^ m) * (z : ℚ) ^ m := by
      intro w z hz
      have h1 := eval_homogUnivar hP w z hz
      have h2 : (homogUnivar P m).eval ((w : ℚ) / (z : ℚ)) = (evalInt P u₀ v : ℚ) / (v : ℚ) ^ m := by
        have := congrArg (Polynomial.eval ((w : ℚ) / (z : ℚ))) hq_eq_zero
        simp only [q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero] at this
        exact this
      rw [← h1, h2]
    have hQ : ((evalInt P u₁ v₁ * v₂ ^ m : ℤ) : ℚ) = ((evalInt P u₂ v₂ * v₁ ^ m : ℤ) : ℚ) := by
      push_cast
      rw [hP_eval u₁ v₁ hv₁, hP_eval u₂ v₂ hv₂]
      ring
    exact Int.cast_injective hQ
  rcases hnonconst with ⟨u₁, v₁, u₂, v₂, hv₁, hv₂, hne⟩
  rcases hne with hneA | hneB
  · exact hneA (hconst_poly hA (fun t₁ t₂ => (hconst t₁ t₂).1) u₁ v₁ u₂ v₂ hv₁ hv₂)
  · exact hneB (hconst_poly hB (fun t₁ t₂ => (hconst t₁ t₂).2) u₁ v₁ u₂ v₂ hv₁ hv₂)

/-- **Case (4) Non-Constancy**: if `A, B` are homogeneous of degree `2 * e` (`1 ≤ e`),
`D > 0` is non-square, and `(A / (U² - D V²)^e, B / (U² - D V²)^e)` is non-constant on
`{(u, v) ∈ ℤ² | u² - D v² ≠ 0}`, then `(A, B)` is non-constant on every infinite Pell
congruence orbit `(M z + a)² - D (M w + b)² = lam ≠ 0`. -/
theorem realQuad_hnc_of_nonconst {A B : IntBivPoly} {e : ℕ} {D : ℤ}
    (hA : A.IsHomogeneous (2 * e)) (hB : B.IsHomogeneous (2 * e))
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      u₁ ^ 2 - D * v₁ ^ 2 ≠ 0 ∧ u₂ ^ 2 - D * v₂ ^ 2 ≠ 0 ∧
      (evalInt A u₁ v₁ * (u₂ ^ 2 - D * v₂ ^ 2) ^ e ≠ evalInt A u₂ v₂ * (u₁ ^ 2 - D * v₁ ^ 2) ^ e ∨
       evalInt B u₁ v₁ * (u₂ ^ 2 - D * v₂ ^ 2) ^ e ≠ evalInt B u₂ v₂ * (u₁ ^ 2 - D * v₁ ^ 2) ^ e)) :
    ∀ (M a b lam : ℤ), M ≠ 0 → lam ≠ 0 →
      ({ p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam }).Infinite →
      ∃ z₁ w₁ z₂ w₂ : ℤ,
        (M * z₁ + a) ^ 2 - D * (M * w₁ + b) ^ 2 = lam ∧
        (M * z₂ + a) ^ 2 - D * (M * w₂ + b) ^ 2 = lam ∧
        (evalInt A (M * z₁ + a) (M * w₁ + b) ≠ evalInt A (M * z₂ + a) (M * w₂ + b) ∨
         evalInt B (M * z₁ + a) (M * w₁ + b) ≠ evalInt B (M * z₂ + a) (M * w₂ + b)) := by
  intro M a b lam hM hlam hinf
  by_contra hconst
  push_neg at hconst
  -- Pick a base point `(z₀, w₀)` in the infinite orbit
  obtain ⟨⟨z₀, w₀⟩, hbase⟩ := hinf.nonempty
  set u₀ := M * z₀ + a
  set v₀ := M * w₀ + b
  have hbase_eq : u₀ ^ 2 - D * v₀ ^ 2 = lam := hbase
  -- Helper: the set of ratios `(M z + a) / (M w + b)` on an infinite Pell orbit is infinite
  have hratios_inf :
      (Set.image (fun p : ℤ × ℤ => ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ))
        { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧ M * p.2 + b ≠ 0 }).Infinite := by
    set S := { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam }
    set S0 := { p : ℤ × ℤ | p ∈ S ∧ M * p.2 + b = 0 }
    set S1 := { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧ M * p.2 + b ≠ 0 }
    have hS0_fin : S0.Finite := by
      -- On S0, `M*p.2 + b = 0` determines `p.2` uniquely, and `(M*p.1 + a)^2 = lam` has ≤ 2 solutions
      refine ((Set.finite_Icc (-(lam.natAbs + a.natAbs : ℤ)) (lam.natAbs + a.natAbs : ℤ)).prod
        (Set.finite_Icc (-(b.natAbs : ℤ)) (b.natAbs : ℤ))).subset ?_
      rintro ⟨z, w⟩ ⟨hsol, hw0⟩
      have hu_sq : (M * z + a) ^ 2 = lam := by
        have hsol' : (M * z + a) ^ 2 - D * (M * w + b) ^ 2 = lam := hsol
        rw [hw0] at hsol'
        linarith
      have hu_le : (M * z + a).natAbs ≤ lam.natAbs := by
        have h1 : (M * z + a).natAbs ^ 2 = lam.natAbs := by
          rw [← Int.natAbs_pow, hu_sq]
        exact le_trans (Nat.le_self_pow (by norm_num) _) (le_of_eq h1)
      have hMz_le : (M * z).natAbs ≤ lam.natAbs + a.natAbs := by
        have : M * z = (M * z + a) - a := by ring
        rw [this]
        exact le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add_right hu_le _)
      have hz_le : z.natAbs ≤ lam.natAbs + a.natAbs := by
        rw [Int.natAbs_mul] at hMz_le
        have hMpos : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hM
        exact le_trans (Nat.le_mul_of_pos_left _ hMpos) hMz_le
      have hw_le : w.natAbs ≤ b.natAbs := by
        have hMw : M * w = -b := by linarith
        have h1 : M.natAbs * w.natAbs = b.natAbs := by
          rw [← Int.natAbs_mul, hMw, Int.natAbs_neg]
        have hMpos : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hM
        exact le_trans (Nat.le_mul_of_pos_left _ hMpos) (le_of_eq h1)
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hS1_inf : S1.Infinite := by
      have hsub : S ⊆ S0 ∪ S1 := by
        intro p hp
        by_cases hw : M * p.2 + b = 0
        · exact Or.inl ⟨hp, hw⟩
        · exact Or.inr ⟨hp, hw⟩
      intro hfin
      exact hinf ((hS0_fin.union hfin).subset hsub)
    -- Each fiber of the ratio map on S1 has ≤ 2 points (hence finite)
    intro himg_fin
    have hfib_fin : ∀ r : ℚ, ({ p ∈ S1 | ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ) = r }).Finite := by
      intro r
      -- If `u/v = r` and `u^2 - D v^2 = lam`, then `(r^2 - D) v^2 = lam` determines `v^2`, so `v` has ≤ 2 values
      by_cases hrD : r ^ 2 - (D : ℚ) = 0
      · -- Then `u^2 - D v^2 = (r^2 - D) v^2 = 0 ≠ lam`, so fiber is empty.
        have hemp : { p ∈ S1 | ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ) = r } = ∅ := by
          ext ⟨z, w⟩
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨hsol, hw0⟩ hr
          have hvQ : ((M * w + b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw0
          have huQ : ((M * z + a : ℤ) : ℚ) = r * ((M * w + b : ℤ) : ℚ) := (div_eq_iff hvQ).mp hr
          have hlamQ : (lam : ℚ) = 0 := by
            have h1 : ((M * z + a : ℤ) : ℚ) ^ 2 - (D : ℚ) * ((M * w + b : ℤ) : ℚ) ^ 2 = (lam : ℚ) := by
              exact_mod_cast hsol
            rw [huQ] at h1
            linear_combination -h1 + ((M * w + b : ℤ) : ℚ) ^ 2 * hrD
          exact hlam (Int.cast_eq_zero.mp hlamQ)
        rw [hemp]; exact Set.finite_empty
      · -- `v^2 = lam / (r^2 - D)` has at most 2 values in `ℚ`, so `(z, w)` has at most 2 values.
        set c : ℚ := (lam : ℚ) / (r ^ 2 - (D : ℚ))
        have hsub : ∀ p ∈ { p ∈ S1 | ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ) = r },
            ((M * p.2 + b : ℤ) : ℚ) ^ 2 = c := by
          rintro ⟨z, w⟩ ⟨⟨hsol, hw0⟩, hr⟩
          have hvQ : ((M * w + b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw0
          have huQ : ((M * z + a : ℤ) : ℚ) = r * ((M * w + b : ℤ) : ℚ) := (div_eq_iff hvQ).mp hr
          have h1 : (r ^ 2 - (D : ℚ)) * ((M * w + b : ℤ) : ℚ) ^ 2 = (lam : ℚ) := by
            have h2 : ((M * z + a : ℤ) : ℚ) ^ 2 - (D : ℚ) * ((M * w + b : ℤ) : ℚ) ^ 2 = (lam : ℚ) := by
              exact_mod_cast hsol
            rw [huQ] at h2; linear_combination h2
          exact eq_div_of_mul_eq hrD (by linarith)
        -- Map `p ↦ ((M * p.2 + b : ℤ) : ℚ)` is injective on the fiber and lands in roots of `X^2 - c`
        let f : ℤ × ℤ → ℚ := fun p => ((M * p.2 + b : ℤ) : ℚ)
        have hf_img : (f '' { p ∈ S1 | ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ) = r }).Finite := by
          refine ((Polynomial.X ^ 2 - Polynomial.C c : Polynomial ℚ).roots.toFinset.finite_toSet).subset ?_
          rintro _ ⟨p, hp, rfl⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
          · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C]
            rw [hsub p hp, sub_self]
          · intro h0
            have := congrArg (fun P : Polynomial ℚ => P.coeff 2) h0
            simp [Polynomial.coeff_C] at this
        refine hf_img.of_finite_image ?_
        rintro ⟨z₁, w₁⟩ ⟨⟨_, hw1⟩, hr1⟩ ⟨z₂, w₂⟩ ⟨⟨_, hw2⟩, hr2⟩ hf_eq
        have hw_eq : M * w₁ + b = M * w₂ + b := Int.cast_injective hf_eq
        have hw : w₁ = w₂ := mul_left_cancel₀ hM (by linarith)
        have hvQ : ((M * w₁ + b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw1
        have hu1 : ((M * z₁ + a : ℤ) : ℚ) = r * ((M * w₁ + b : ℤ) : ℚ) := (div_eq_iff hvQ).mp hr1
        have hu2 : ((M * z₂ + a : ℤ) : ℚ) = r * ((M * w₁ + b : ℤ) : ℚ) := by
          rw [hw]; exact (div_eq_iff (by rwa [← hw])).mp hr2
        have hu_eq : M * z₁ + a = M * z₂ + a := Int.cast_injective (hu1.trans hu2.symm)
        have hz : z₁ = z₂ := mul_left_cancel₀ hM (by linarith)
        exact Prod.ext hz hw
    have hS1_fin : S1.Finite := by
      have hU : S1 = ⋃ r ∈ (fun p : ℤ × ℤ => ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ)) '' S1,
          { p ∈ S1 | ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ) = r } := by
        ext p; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
        constructor
        · intro hp; exact ⟨_, ⟨p, hp, rfl⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      rw [hU]
      exact himg_fin.biUnion fun r _ => hfib_fin r
    exact hS1_inf hS1_fin
  -- Now show any homogeneous `P` of degree `2 * e` constant on the orbit is proportional to `(U² - D V²)^e`
  have hconst_poly : ∀ {P : IntBivPoly}, P.IsHomogeneous (2 * e) →
      (∀ z₁ w₁ z₂ w₂ : ℤ,
        (M * z₁ + a) ^ 2 - D * (M * w₁ + b) ^ 2 = lam →
        (M * z₂ + a) ^ 2 - D * (M * w₂ + b) ^ 2 = lam →
        evalInt P (M * z₁ + a) (M * w₁ + b) = evalInt P (M * z₂ + a) (M * w₂ + b)) →
      ∀ u₁ v₁ u₂ v₂ : ℤ,
        u₁ ^ 2 - D * v₁ ^ 2 ≠ 0 → u₂ ^ 2 - D * v₂ ^ 2 ≠ 0 →
        evalInt P u₁ v₁ * (u₂ ^ 2 - D * v₂ ^ 2) ^ e = evalInt P u₂ v₂ * (u₁ ^ 2 - D * v₁ ^ 2) ^ e := by
    intro P hP hPconst u₁ v₁ u₂ v₂ h1ne h2ne
    set α : ℤ := evalInt P u₀ v₀
    set q : Polynomial ℚ :=
      Polynomial.C ((lam : ℚ) ^ e) * homogUnivar P (2 * e) -
      Polynomial.C (α : ℚ) * (Polynomial.X ^ 2 - Polynomial.C (D : ℚ)) ^ e
    have hq_zero_at : ∀ r ∈
        (fun p : ℤ × ℤ => ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ)) ''
          { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧ M * p.2 + b ≠ 0 },
        q.eval r = 0 := by
      rintro _ ⟨⟨z, w⟩, ⟨hsol, hw0⟩, rfl⟩
      set u := M * z + a
      set v := M * w + b
      have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw0
      have hPu : evalInt P u v = α := hPconst z w z₀ w₀ hsol hbase
      have h1 := eval_homogUnivar hP u v hw0
      have h2 : ((u : ℚ) / (v : ℚ)) ^ 2 - (D : ℚ) = (lam : ℚ) / (v : ℚ) ^ 2 := by
        have hsolQ : (u : ℚ) ^ 2 - (D : ℚ) * (v : ℚ) ^ 2 = (lam : ℚ) := by exact_mod_cast hsol
        field_simp [hvQ]
        linarith
      simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [h2]
      have h3 : (homogUnivar P (2 * e)).eval ((u : ℚ) / (v : ℚ)) = (α : ℚ) / (v : ℚ) ^ (2 * e) := by
        rw [eq_div_iff (pow_ne_zero (2 * e) hvQ), h1, hPu]
      rw [h3, div_pow, ← pow_mul]
      ring
    have hq_eq_zero : q = 0 := by
      by_contra hq0
      have hfin : ((fun p : ℤ × ℤ => ((M * p.1 + a : ℤ) : ℚ) / ((M * p.2 + b : ℤ) : ℚ)) ''
          { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam ∧ M * p.2 + b ≠ 0 }).Finite := by
        refine (q.roots.toFinset.finite_toSet).subset ?_
        intro r hr
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot]
        exact hq_zero_at r hr
      exact hratios_inf hfin
    -- Now `lam^e * P(u, v) = α * (u^2 - D v^2)^e` for all `u, v : ℤ`.
    have hP_id : ∀ u v : ℤ, lam ^ e * evalInt P u v = α * (u ^ 2 - D * v ^ 2) ^ e := by
      intro u v
      by_cases hv : v = 0
      · -- At `v = 0`, compare leading coefficient `coeff (2 * e)` of `q = 0`
        subst hv
        have hcoeff := congrArg (fun R : Polynomial ℚ => R.coeff (2 * e)) hq_eq_zero
        have hPu0 : evalInt P u 0 = coeffIJ P (2 * e) 0 * u ^ (2 * e) := by
          rw [evalInt_homog_eq_sum hP, Finset.sum_eq_single (2 * e)]
          · simp
          · intro i hi hne
            have hlt : i < 2 * e := by
              have := Finset.mem_range.mp hi; omega
            simp [zero_pow (by omega : 2 * e - i ≠ 0)]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        have hc1 : (homogUnivar P (2 * e)).coeff (2 * e) = (coeffIJ P (2 * e) 0 : ℚ) := by
          unfold homogUnivar
          rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single (2 * e)]
          · simp
          · intro i _ hne
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
        have hc2 : ((Polynomial.X ^ 2 - Polynomial.C (D : ℚ) : Polynomial ℚ) ^ e).coeff (2 * e) = 1 := by
          have hmon : (Polynomial.X ^ 2 - Polynomial.C (D : ℚ) : Polynomial ℚ).Monic := by
            refine Polynomial.monic_X_pow_sub ?_
            exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
          have hdeg : (Polynomial.X ^ 2 - Polynomial.C (D : ℚ) : Polynomial ℚ).natDegree = 2 := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow 2
            · simp
          have hmone : ((Polynomial.X ^ 2 - Polynomial.C (D : ℚ) : Polynomial ℚ) ^ e).Monic :=
            hmon.pow e
          have hdege : ((Polynomial.X ^ 2 - Polynomial.C (D : ℚ) : Polynomial ℚ) ^ e).natDegree = 2 * e := by
            rw [hmon.natDegree_pow, hdeg]; ring
          rw [← hdege, ← Polynomial.leadingCoeff, hmone.leadingCoeff]
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
          hc1, hc2, mul_one, sub_eq_zero] at hcoeff
        have hcoefZ : lam ^ e * coeffIJ P (2 * e) 0 = α := Int.cast_injective (by exact_mod_cast hcoeff)
        rw [hPu0]
        calc lam ^ e * (coeffIJ P (2 * e) 0 * u ^ (2 * e))
            = (lam ^ e * coeffIJ P (2 * e) 0) * u ^ (2 * e) := by ring
          _ = α * (u ^ 2) ^ e := by rw [hcoefZ, ← pow_mul]
          _ = α * (u ^ 2 - D * 0 ^ 2) ^ e := by ring
      · have hvQ : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
        have hev := congrArg (Polynomial.eval ((u : ℚ) / (v : ℚ))) hq_eq_zero
        simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, sub_eq_zero] at hev
        have h1 := eval_homogUnivar hP u v hv
        have hQ : ((lam ^ e * evalInt P u v : ℤ) : ℚ) = ((α * (u ^ 2 - D * v ^ 2) ^ e : ℤ) : ℚ) := by
          push_cast
          rw [← h1]
          have hmul := congrArg (· * (v : ℚ) ^ (2 * e)) hev
          have h2 : (((u : ℚ) / (v : ℚ)) ^ 2 - (D : ℚ)) ^ e * (v : ℚ) ^ (2 * e) =
              ((u : ℚ) ^ 2 - (D : ℚ) * (v : ℚ) ^ 2) ^ e := by
            rw [show (v : ℚ) ^ (2 * e) = ((v : ℚ) ^ 2) ^ e by rw [← pow_mul]]
            rw [← mul_pow]
            congr 1
            field_simp [hvQ]
          calc (lam : ℚ) ^ e * ((homogUnivar P (2 * e)).eval ((u : ℚ) / (v : ℚ)) * (v : ℚ) ^ (2 * e))
              = (lam : ℚ) ^ e * (homogUnivar P (2 * e)).eval ((u : ℚ) / (v : ℚ)) * (v : ℚ) ^ (2 * e) := by ring
            _ = (α : ℚ) * (((u : ℚ) / (v : ℚ)) ^ 2 - (D : ℚ)) ^ e * (v : ℚ) ^ (2 * e) := hmul
            _ = (α : ℚ) * ((((u : ℚ) / (v : ℚ)) ^ 2 - (D : ℚ)) ^ e * (v : ℚ) ^ (2 * e)) := by ring
            _ = (α : ℚ) * ((u : ℚ) ^ 2 - (D : ℚ) * (v : ℚ) ^ 2) ^ e := by rw [h2]
        exact Int.cast_injective hQ
    apply mul_left_cancel₀ (pow_ne_zero e hlam)
    calc lam ^ e * (evalInt P u₁ v₁ * (u₂ ^ 2 - D * v₂ ^ 2) ^ e)
        = (lam ^ e * evalInt P u₁ v₁) * (u₂ ^ 2 - D * v₂ ^ 2) ^ e := by ring
      _ = (α * (u₁ ^ 2 - D * v₁ ^ 2) ^ e) * (u₂ ^ 2 - D * v₂ ^ 2) ^ e := by rw [hP_id u₁ v₁]
      _ = (α * (u₂ ^ 2 - D * v₂ ^ 2) ^ e) * (u₁ ^ 2 - D * v₁ ^ 2) ^ e := by ring
      _ = (lam ^ e * evalInt P u₂ v₂) * (u₁ ^ 2 - D * v₁ ^ 2) ^ e := by rw [← hP_id u₂ v₂]
      _ = lam ^ e * (evalInt P u₂ v₂ * (u₁ ^ 2 - D * v₁ ^ 2) ^ e) := by ring
  rcases hnonconst with ⟨u₁, v₁, u₂, v₂, h1ne, h2ne, hne⟩
  rcases hne with hneA | hneB
  · exact hneA (hconst_poly hA (fun z₁ w₁ z₂ w₂ h1 h2 => (hconst z₁ w₁ z₂ w₂ h1 h2).1) u₁ v₁ u₂ v₂ h1ne h2ne)
  · exact hneB (hconst_poly hB (fun z₁ w₁ z₂ w₂ h1 h2 => (hconst z₁ w₁ z₂ w₂ h1 h2).2) u₁ v₁ u₂ v₂ h1ne h2ne)

/-! ### 4. The Four Canonicalization Constructors (Lemma 4 Final Paragraph) -/

/-- **Lemma 4, Case (1) (`C = c₀ (α U + β V)^m`)**:
The linear substitution `(U, V) ↦ (β U + α V, -α U + β V)` produces a `CanonicalParam g` with
denominator `c · V^m`, preserving all covered integer points via coprime preimages. -/
def canonicalParam_of_singleLinearForm {g A B C : IntBivPoly} {m : ℕ}
    (hm : 1 ≤ m) (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β : ℤ} (hc₀ : c₀ ≠ 0) (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α * u + β * v) ^ m)
    (hnoBase : evalInt A β (-α) ≠ 0 ∨ evalInt B β (-α) ≠ 0)
    (hnonconst : ∃ u₁ v₁ u₂ v₂ : ℤ,
      α * u₁ + β * v₁ ≠ 0 ∧ α * u₂ + β * v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * (α * u₂ + β * v₂) ^ m ≠ evalInt A u₂ v₂ * (α * u₁ + β * v₁) ^ m ∨
       evalInt B u₁ v₁ * (α * u₂ + β * v₂) ^ m ≠ evalInt B u₂ v₂ * (α * u₁ + β * v₁) ^ m)) :
    CanonicalParam g := by
  let A' := linSubst β α (-α) β A
  let B' := linSubst β α (-α) β B
  let C' := linSubst β α (-α) β C
  have hA' : A'.IsHomogeneous m := isHomogeneous_linSubst hA β α (-α) β
  have hB' : B'.IsHomogeneous m := isHomogeneous_linSubst hB β α (-α) β
  have hC' : C'.IsHomogeneous m := isHomogeneous_linSubst hC β α (-α) β
  have hdet_pos : 0 < α ^ 2 + β ^ 2 := by
    rcases hαβ with h | h
    · have : 0 < α ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg β]
    · have : 0 < β ^ 2 := sq_pos_of_ne_zero h; nlinarith [sq_nonneg α]
  have hdet : β * β - α * (-α) ≠ 0 := by linarith
  have hC'_eval : ∀ u v : ℤ, evalInt C' u v = (c₀ * (α ^ 2 + β ^ 2) ^ m) * v ^ m := by
    intro u v
    rw [evalInt_linSubst, hC_eq]
    have : α * (β * u + α * v) + β * (-α * u + β * v) = (α ^ 2 + β ^ 2) * v := by ring
    rw [this, mul_pow]
    ring
  have hc' : c₀ * (α ^ 2 + β ^ 2) ^ m ≠ 0 :=
    mul_ne_zero hc₀ (pow_ne_zero m (ne_of_gt hdet_pos))
  let K : ℤ := if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0
  have hA'10 : evalInt A' 1 0 = evalInt A β (-α) := by
    simp [A', evalInt_linSubst]
  have hB'10 : evalInt B' 1 0 = evalInt B β (-α) := by
    simp [B', evalInt_linSubst]
  have hK : K ≠ 0 := by
    dsimp only [K]
    split_ifs with h
    · exact h
    · rw [hA'10] at h
      rw [hB'10]
      exact hnoBase.resolve_left h
  have hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C' u v ∣ evalInt A' u v →
      evalInt C' u v ∣ evalInt B' u v → v ∣ K := by
    intro u v hcop hdivA hdivB
    have hvC : v ∣ evalInt C' u v := by
      rw [hC'_eval]
      have hm1 : v ^ m = v ^ (m - 1) * v := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [hm1]
      exact ⟨c₀ * (α ^ 2 + β ^ 2) ^ m * v ^ (m - 1), by ring⟩
    dsimp only [K]
    split_ifs with h
    · exact dvd_eval_one_zero_of_homog hA' hcop (dvd_trans hvC hdivA)
    · exact dvd_eval_one_zero_of_homog hB' hcop (dvd_trans hvC hdivB)
  have hnc' : ∃ u₁' v₁' u₂' v₂' : ℤ, v₁' ≠ 0 ∧ v₂' ≠ 0 ∧
      (evalInt A' u₁' v₁' * v₂' ^ m ≠ evalInt A' u₂' v₂' * v₁' ^ m ∨
       evalInt B' u₁' v₁' * v₂' ^ m ≠ evalInt B' u₂' v₂' * v₁' ^ m) := by
    rcases hnonconst with ⟨u₁, v₁, u₂, v₂, h1, h2, hne⟩
    refine ⟨β * u₁ - α * v₁, α * u₁ + β * v₁, β * u₂ - α * v₂, α * u₂ + β * v₂, h1, h2, ?_⟩
    have hA1 : evalInt A' (β * u₁ - α * v₁) (α * u₁ + β * v₁) = (α ^ 2 + β ^ 2) ^ m * evalInt A u₁ v₁ := by
      rw [evalInt_linSubst, ← evalInt_homog_scale hA (α ^ 2 + β ^ 2)]
      congr 1 <;> ring
    have hA2 : evalInt A' (β * u₂ - α * v₂) (α * u₂ + β * v₂) = (α ^ 2 + β ^ 2) ^ m * evalInt A u₂ v₂ := by
      rw [evalInt_linSubst, ← evalInt_homog_scale hA (α ^ 2 + β ^ 2)]
      congr 1 <;> ring
    have hB1 : evalInt B' (β * u₁ - α * v₁) (α * u₁ + β * v₁) = (α ^ 2 + β ^ 2) ^ m * evalInt B u₁ v₁ := by
      rw [evalInt_linSubst, ← evalInt_homog_scale hB (α ^ 2 + β ^ 2)]
      congr 1 <;> ring
    have hB2 : evalInt B' (β * u₂ - α * v₂) (α * u₂ + β * v₂) = (α ^ 2 + β ^ 2) ^ m * evalInt B u₂ v₂ := by
      rw [evalInt_linSubst, ← evalInt_homog_scale hB (α ^ 2 + β ^ 2)]
      congr 1 <;> ring
    have hdm : (α ^ 2 + β ^ 2) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hdet_pos)
    rcases hne with hneA | hneB
    · left
      rw [hA1, hA2]
      intro heq
      apply hneA
      apply mul_left_cancel₀ hdm
      linarith
    · right
      rw [hB1, hB2]
      intro heq
      apply hneB
      apply mul_left_cancel₀ hdm
      linarith
  exact
    { m := m
      hm := hm
      A := A'
      B := B'
      C := C'
      hA_deg := hA'.totalDegree_le
      hB_deg := hB'.totalDegree_le
      hC_deg := hC'.totalDegree_le
      hon := onCurve_of_linSubst hm hA hB hC hon β α (-α) β
      denom := .singleLinear (c₀ * (α ^ 2 + β ^ 2) ^ m) K hc' hK hC'_eval hbez
        (singleLinear_hnc_of_nonconst hA' hB' hnc') }

/-- **Lemma 4, Case (2) (`C = c₀ (α₁ U + β₁ V)^a (α₂ U + β₂ V)^b`)**:
The adjugate substitution `(U, V) ↦ (β₂ U - β₁ V, -α₂ U + α₁ V)` produces a `CanonicalParam g`
with denominator `c · U^a · V^b`. -/
def canonicalParam_of_splitLinearForm {g A B C : IntBivPoly} {m a b : ℕ}
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
    (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (hC : C.IsHomogeneous m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α₁ β₁ α₂ β₂ : ℤ} (hc₀ : c₀ ≠ 0) (hΔ : α₁ * β₂ - α₂ * β₁ ≠ 0)
    (hC_eq : ∀ u v : ℤ, evalInt C u v = c₀ * (α₁ * u + β₁ * v) ^ a * (α₂ * u + β₂ * v) ^ b)
    (hnoBase1 : evalInt A (-β₁) α₁ ≠ 0 ∨ evalInt B (-β₁) α₁ ≠ 0)
    (hnoBase2 : evalInt A β₂ (-α₂) ≠ 0 ∨ evalInt B β₂ (-α₂) ≠ 0) :
    CanonicalParam g := by
  let A' := linSubst β₂ (-β₁) (-α₂) α₁ A
  let B' := linSubst β₂ (-β₁) (-α₂) α₁ B
  let C' := linSubst β₂ (-β₁) (-α₂) α₁ C
  have hA' : A'.IsHomogeneous m := isHomogeneous_linSubst hA β₂ (-β₁) (-α₂) α₁
  have hB' : B'.IsHomogeneous m := isHomogeneous_linSubst hB β₂ (-β₁) (-α₂) α₁
  have hC' : C'.IsHomogeneous m := isHomogeneous_linSubst hC β₂ (-β₁) (-α₂) α₁
  set Δ : ℤ := α₁ * β₂ - α₂ * β₁
  have hC'_eval : ∀ u v : ℤ, evalInt C' u v = (c₀ * Δ ^ m) * u ^ a * v ^ b := by
    intro u v
    rw [evalInt_linSubst, hC_eq]
    have h1 : α₁ * (β₂ * u + -β₁ * v) + β₁ * (-α₂ * u + α₁ * v) = Δ * u := by simp only [Δ]; ring
    have h2 : α₂ * (β₂ * u + -β₁ * v) + β₂ * (-α₂ * u + α₁ * v) = Δ * v := by simp only [Δ]; ring
    rw [h1, h2, mul_pow, mul_pow, ← hab, pow_add]
    ring
  have hc' : c₀ * Δ ^ m ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero m hΔ)
  let Ku : ℤ := if evalInt A' 0 1 ≠ 0 then evalInt A' 0 1 else evalInt B' 0 1
  let Kv : ℤ := if evalInt A' 1 0 ≠ 0 then evalInt A' 1 0 else evalInt B' 1 0
  have hA'01 : evalInt A' 0 1 = evalInt A (-β₁) α₁ := by simp [A', evalInt_linSubst]
  have hB'01 : evalInt B' 0 1 = evalInt B (-β₁) α₁ := by simp [B', evalInt_linSubst]
  have hA'10 : evalInt A' 1 0 = evalInt A β₂ (-α₂) := by simp [A', evalInt_linSubst]
  have hB'10 : evalInt B' 1 0 = evalInt B β₂ (-α₂) := by simp [B', evalInt_linSubst]
  have hKu : Ku ≠ 0 := by
    dsimp only [Ku]; split_ifs with h
    · exact h
    · rw [hA'01] at h; rw [hB'01]; exact hnoBase1.resolve_left h
  have hKv : Kv ≠ 0 := by
    dsimp only [Kv]; split_ifs with h
    · exact h
    · rw [hA'10] at h; rw [hB'10]; exact hnoBase2.resolve_left h
  have hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C' u v ∣ evalInt A' u v →
      evalInt C' u v ∣ evalInt B' u v → u ∣ Ku ∧ v ∣ Kv := by
    intro u v hcop hdivA hdivB
    have huC : u ∣ evalInt C' u v := by
      rw [hC'_eval]
      have ha1 : a = (a - 1) + 1 := by omega
      rw [ha1, pow_succ]
      exact ⟨c₀ * Δ ^ m * u ^ (a - 1) * v ^ b, by ring⟩
    have hvC : v ∣ evalInt C' u v := by
      rw [hC'_eval]
      have hb1 : b = (b - 1) + 1 := by omega
      rw [hb1, pow_succ]
      exact ⟨c₀ * Δ ^ m * u ^ a * v ^ (b - 1), by ring⟩
    constructor
    · dsimp only [Ku]; split_ifs
      · exact dvd_eval_zero_one_of_homog hA' hcop (dvd_trans huC hdivA)
      · exact dvd_eval_zero_one_of_homog hB' hcop (dvd_trans huC hdivB)
    · dsimp only [Kv]; split_ifs
      · exact dvd_eval_one_zero_of_homog hA' hcop (dvd_trans hvC hdivA)
      · exact dvd_eval_one_zero_of_homog hB' hcop (dvd_trans hvC hdivB)
  exact
    { m := m
      hm := hm
      A := A'
      B := B'
      C := C'
      hA_deg := hA'.totalDegree_le
      hB_deg := hB'.totalDegree_le
      hC_deg := hC'.totalDegree_le
      hon := onCurve_of_linSubst hm hA hB hC hon β₂ (-β₁) (-α₂) α₁
      denom := .splitLinear (c₀ * Δ ^ m) Ku Kv a b hc' hKu hKv ha hb hab hC'_eval hbez }

/-- **Lemma 4, Cases (3) & (4) (`C = c₀ (α U² + β U V + γ V²)^e`)**:
The linear substitution `(U, V) ↦ (U - β V, 2 α V)` sends `α U² + β U V + γ V²` to
`α (U² - D V²)` with `D = β² - 4 α γ`, producing `CanonicalDenom.imagQuad` (if `D < 0`)
or `CanonicalDenom.realQuad` (if `0 < D` and `¬ IsSquare D`). -/
def canonicalParam_of_quadForm {g A B C : IntBivPoly} {e : ℕ}
    (he : 1 ≤ e)
    (hA : A.IsHomogeneous (2 * e)) (hB : B.IsHomogeneous (2 * e)) (hC : C.IsHomogeneous (2 * e))
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c₀ α β γ : ℤ} (hc₀ : c₀ ≠ 0) (hα : α ≠ 0)
    (hnonsq : ¬ IsSquare (β ^ 2 - 4 * α * γ))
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
    CanonicalParam g := by
  let A' := linSubst 1 (-β) 0 (2 * α) A
  let B' := linSubst 1 (-β) 0 (2 * α) B
  let C' := linSubst 1 (-β) 0 (2 * α) C
  set D : ℤ := β ^ 2 - 4 * α * γ
  have hm : 1 ≤ 2 * e := by omega
  have hA' : A'.IsHomogeneous (2 * e) := isHomogeneous_linSubst hA 1 (-β) 0 (2 * α)
  have hB' : B'.IsHomogeneous (2 * e) := isHomogeneous_linSubst hB 1 (-β) 0 (2 * α)
  have hC' : C'.IsHomogeneous (2 * e) := isHomogeneous_linSubst hC 1 (-β) 0 (2 * α)
  have hC'_eval : ∀ u v : ℤ, evalInt C' u v = (c₀ * α ^ e) * (u ^ 2 - D * v ^ 2) ^ e := by
    intro u v
    rw [evalInt_linSubst, hC_eq]
    have hq : α * (1 * u + -β * v) ^ 2 + β * (1 * u + -β * v) * (0 * u + 2 * α * v) +
        γ * (0 * u + 2 * α * v) ^ 2 = α * (u ^ 2 - D * v ^ 2) := by
      simp only [D]; ring
    rw [hq, mul_pow]
    ring
  have hc' : c₀ * α ^ e ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero e hα)
  let K : ℤ := if quadNormK A' (2 * e) D ≠ 0 then quadNormK A' (2 * e) D else quadNormK B' (2 * e) D
  have hK : K ≠ 0 := by
    dsimp only [K]; split_ifs with h
    · exact h
    · rcases hnoBase with hA_ne | hB_ne
      · exact absurd (quadNormK_ne_zero_of_nonsquare hnonsq hA_ne) h
      · exact quadNormK_ne_zero_of_nonsquare hnonsq hB_ne
  have hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C' u v ∣ evalInt A' u v →
      evalInt C' u v ∣ evalInt B' u v → (u ^ 2 - D * v ^ 2) ∣ K := by
    intro u v hcop hdivA hdivB
    have hlamC : (u ^ 2 - D * v ^ 2) ∣ evalInt C' u v := by
      rw [hC'_eval]
      have he1 : (u ^ 2 - D * v ^ 2) ^ e = (u ^ 2 - D * v ^ 2) ^ (e - 1) * (u ^ 2 - D * v ^ 2) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
      rw [he1]
      exact ⟨c₀ * α ^ e * (u ^ 2 - D * v ^ 2) ^ (e - 1), by ring⟩
    dsimp only [K]; split_ifs
    · exact dvd_quadNormK_of_homog hA' hm D u v hcop (dvd_trans hlamC hdivA)
    · exact dvd_quadNormK_of_homog hB' hm D u v hcop (dvd_trans hlamC hdivB)
  have hD_ne0 : D ≠ 0 := fun h0 => hnonsq ⟨0, by simp [h0]⟩
  by_cases hD_neg : D < 0
  · exact
      { m := 2 * e
        hm := hm
        A := A'
        B := B'
        C := C'
        hA_deg := hA'.totalDegree_le
        hB_deg := hB'.totalDegree_le
        hC_deg := hC'.totalDegree_le
        hon := onCurve_of_linSubst hm hA hB hC hon 1 (-β) 0 (2 * α)
        denom := .imagQuad (c₀ * α ^ e) D K e hc' hD_neg hK he hC'_eval hbez }
  · have hD_pos : 0 < D := lt_of_le_of_ne (not_lt.mp hD_neg) hD_ne0.symm
    have hnc' : ∃ u₁' v₁' u₂' v₂' : ℤ,
        u₁' ^ 2 - D * v₁' ^ 2 ≠ 0 ∧ u₂' ^ 2 - D * v₂' ^ 2 ≠ 0 ∧
        (evalInt A' u₁' v₁' * (u₂' ^ 2 - D * v₂' ^ 2) ^ e ≠
           evalInt A' u₂' v₂' * (u₁' ^ 2 - D * v₁' ^ 2) ^ e ∨
         evalInt B' u₁' v₁' * (u₂' ^ 2 - D * v₂' ^ 2) ^ e ≠
           evalInt B' u₂' v₂' * (u₁' ^ 2 - D * v₁' ^ 2) ^ e) := by
      rcases hnonconst with ⟨u₁, v₁, u₂, v₂, h1, h2, hne⟩
      refine ⟨2 * α * u₁ + β * v₁, v₁, 2 * α * u₂ + β * v₂, v₂, ?_, ?_, ?_⟩
      · have hq1 : (2 * α * u₁ + β * v₁) ^ 2 - D * v₁ ^ 2 =
            4 * α * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) := by simp only [D]; ring
        rw [hq1]; exact mul_ne_zero (mul_ne_zero (by norm_num) hα) h1
      · have hq2 : (2 * α * u₂ + β * v₂) ^ 2 - D * v₂ ^ 2 =
            4 * α * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) := by simp only [D]; ring
        rw [hq2]; exact mul_ne_zero (mul_ne_zero (by norm_num) hα) h2
      · have hq1 : (2 * α * u₁ + β * v₁) ^ 2 - D * v₁ ^ 2 =
            4 * α * (α * u₁ ^ 2 + β * u₁ * v₁ + γ * v₁ ^ 2) := by simp only [D]; ring
        have hq2 : (2 * α * u₂ + β * v₂) ^ 2 - D * v₂ ^ 2 =
            4 * α * (α * u₂ ^ 2 + β * u₂ * v₂ + γ * v₂ ^ 2) := by simp only [D]; ring
        have hA1 : evalInt A' (2 * α * u₁ + β * v₁) v₁ = (2 * α) ^ (2 * e) * evalInt A u₁ v₁ := by
          rw [evalInt_linSubst, ← evalInt_homog_scale hA (2 * α)]
          congr 1 <;> ring
        have hA2 : evalInt A' (2 * α * u₂ + β * v₂) v₂ = (2 * α) ^ (2 * e) * evalInt A u₂ v₂ := by
          rw [evalInt_linSubst, ← evalInt_homog_scale hA (2 * α)]
          congr 1 <;> ring
        have hB1 : evalInt B' (2 * α * u₁ + β * v₁) v₁ = (2 * α) ^ (2 * e) * evalInt B u₁ v₁ := by
          rw [evalInt_linSubst, ← evalInt_homog_scale hB (2 * α)]
          congr 1 <;> ring
        have hB2 : evalInt B' (2 * α * u₂ + β * v₂) v₂ = (2 * α) ^ (2 * e) * evalInt B u₂ v₂ := by
          rw [evalInt_linSubst, ← evalInt_homog_scale hB (2 * α)]
          congr 1 <;> ring
        have hscale_ne : (2 * α) ^ (2 * e) * (4 * α) ^ e ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hα))
            (pow_ne_zero _ (mul_ne_zero (by norm_num) hα))
        rcases hne with hneA | hneB
        · left
          simp only [hA1, hA2, hq1, hq2, mul_pow]
          intro heq
          apply hneA
          apply mul_left_cancel₀ hscale_ne
          linear_combination heq
        · right
          simp only [hB1, hB2, hq1, hq2, mul_pow]
          intro heq
          apply hneB
          apply mul_left_cancel₀ hscale_ne
          linear_combination heq
    exact
      { m := 2 * e
        hm := hm
        A := A'
        B := B'
        C := C'
        hA_deg := hA'.totalDegree_le
        hB_deg := hB'.totalDegree_le
        hC_deg := hC'.totalDegree_le
        hon := onCurve_of_linSubst hm hA hB hC hon 1 (-β) 0 (2 * α)
        denom := .realQuad (c₀ * α ^ e) D K e hc' hD_pos hnonsq hK he hC'_eval hbez
          (realQuad_hnc_of_nonconst hA' hB' hnc') }

end Smale5
