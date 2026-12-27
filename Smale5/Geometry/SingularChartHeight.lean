/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.SingularAdjointSystem

/-! # Heights of singularity charts

Elimination bounds the coordinates of the charts used to impose adjoint conditions at
singular points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open Polynomial Matrix

/-! ### 0. Local `Nat.size` helper for factorials -/

private lemma nat_factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma nat_size_factorial_le (n : ℕ) : n.factorial.size ≤ n * n.size + 1 := by
  exact le_trans (Nat.size_le_size (nat_factorial_le_pow n)) (nat_size_pow_le n n)

/-! ### 1. Bivariate `ℤ[X][X]` Representation and `Y`-Derivative Height Bounds -/

/-- Ring homomorphism `ℤ[X, Y] →+* ℤ[X][Y]` viewing `X` as the inner variable and `Y` as the
outer polynomial variable. -/
noncomputable def bivToPolyYHom : IntBivPoly →+* ℤ[X][X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)

lemma bivToPolyYHom_monomial (e : Fin 2 →₀ ℕ) (c : ℤ) :
    bivToPolyYHom (MvPolynomial.monomial e c) =
      Polynomial.monomial (e 1) (Polynomial.monomial (e 0) c) := by
  unfold bivToPolyYHom
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, RingHom.comp_apply,
    ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.C_mul_monomial, Polynomial.C_mul_X_pow_eq_monomial]

private lemma bivToPolyYHom_coeff_coeff (g : IntBivPoly) (i j : ℕ) :
    ((bivToPolyYHom g).coeff j).coeff i =
      g.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [bivToPolyYHom_monomial, Polynomial.coeff_monomial]
  let e₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j]
  have he₀0 : e₀ 0 = i := rfl
  have he₀1 : e₀ 1 = j := rfl
  by_cases hmem : e₀ ∈ g.support
  · rw [Finset.sum_eq_single e₀]
    · simp only [he₀0, he₀1, ↓reduceIte, Polynomial.coeff_monomial]; rfl
    · intro m _ hne
      by_cases hm1 : m 1 = j
      · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
        have hm0 : m 0 ≠ i := by
          intro h0
          apply hne
          ext k
          fin_cases k
          · exact h0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        rw [ite_eq_right hm0]
      · rw [ite_eq_right hm1, Polynomial.coeff_zero]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : g.coeff e₀ = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hm1 : m 1 = j
    · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
      by_cases hm0 : m 0 = i
      · exfalso
        have hmeq : m = e₀ := by
          ext k
          fin_cases k
          · exact hm0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        exact hmem (hmeq ▸ hm)
      · rw [ite_eq_right hm0]
    · rw [ite_eq_right hm1, Polynomial.coeff_zero]

private lemma bivToPolyYHom_coeff_eq_zero_of_gt (g : IntBivPoly) (d j : ℕ)
    (hdeg : g.totalDegree ≤ d) (hj : d < j) :
    (bivToPolyYHom g).coeff j = 0 := by
  ext i
  rw [bivToPolyYHom_coeff_coeff, Polynomial.coeff_zero]
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ g.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have htd := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
  change i + j ≤ g.totalDegree at htd
  omega

theorem natDegree_bivToPolyYHom_le (g : IntBivPoly) (d : ℕ) (hdeg : g.totalDegree ≤ d) :
    (bivToPolyYHom g).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact bivToPolyYHom_coeff_eq_zero_of_gt g d j hdeg hj

theorem natDegree_bivToPolyYHom_coeff_le (g : IntBivPoly) (d j : ℕ) (hdeg : g.totalDegree ≤ d) :
    ((bivToPolyYHom g).coeff j).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [bivToPolyYHom_coeff_coeff]
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ g.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have htd := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at htd
  change i + j ≤ g.totalDegree at htd
  omega

theorem maxCoeff1_bivToPolyYHom_coeff_le (g : IntBivPoly) (HF j : ℕ) (hHF : maxCoeff2 g ≤ HF) :
    maxCoeff1 ((bivToPolyYHom g).coeff j) ≤ HF := by
  unfold maxCoeff1
  refine Finset.sup_le fun i _ => ?_
  rw [bivToPolyYHom_coeff_coeff]
  exact le_trans (natAbs_coeff_le_maxCoeff2 g _) hHF

theorem natDegree_deriv_bivToPolyYHom_le (g : IntBivPoly) (d : ℕ) (hdeg : g.totalDegree ≤ d) :
    (Polynomial.derivative (bivToPolyYHom g)).natDegree ≤ d - 1 := by
  exact le_trans (Polynomial.natDegree_derivative_le _)
    (Nat.sub_le_sub_right (natDegree_bivToPolyYHom_le g d hdeg) 1)

theorem natDegree_deriv_bivToPolyYHom_coeff_le (g : IntBivPoly) (d j : ℕ)
    (hdeg : g.totalDegree ≤ d) :
    ((Polynomial.derivative (bivToPolyYHom g)).coeff j).natDegree ≤ d := by
  rw [Polynomial.coeff_derivative]
  have h1 : ((bivToPolyYHom g).coeff (j + 1) * ((j : ℤ[X]) + 1)).natDegree ≤
      ((bivToPolyYHom g).coeff (j + 1)).natDegree + ((j : ℤ[X]) + 1).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : ((j : ℤ[X]) + 1).natDegree = 0 := by
    have hcast : ((j : ℤ[X]) + 1) = Polynomial.C ((j : ℤ) + 1) := by simp
    rw [hcast, Polynomial.natDegree_C]
  rw [h2, add_zero] at h1
  exact le_trans h1 (natDegree_bivToPolyYHom_coeff_le g d (j + 1) hdeg)

theorem maxCoeff1_deriv_bivToPolyYHom_coeff_le (g : IntBivPoly) (d HF j : ℕ)
    (hdeg : g.totalDegree ≤ d) (hHF : maxCoeff2 g ≤ HF) :
    maxCoeff1 ((Polynomial.derivative (bivToPolyYHom g)).coeff j) ≤ d * HF := by
  rw [Polynomial.coeff_derivative]
  by_cases hj : j + 1 ≤ d
  · unfold maxCoeff1
    refine Finset.sup_le fun i _ => ?_
    have hcast : ((j : ℤ[X]) + 1) = Polynomial.C ((j : ℤ) + 1) := by simp
    rw [hcast, Polynomial.coeff_mul_C, Int.natAbs_mul]
    have h1 : (((bivToPolyYHom g).coeff (j + 1)).coeff i).natAbs ≤ HF := by
      rw [bivToPolyYHom_coeff_coeff]
      exact le_trans (natAbs_coeff_le_maxCoeff2 g _) hHF
    have h2 : ((j : ℤ) + 1).natAbs = j + 1 := by omega
    rw [h2, mul_comm]
    exact Nat.mul_le_mul hj h1
  · have hzero : (bivToPolyYHom g).coeff (j + 1) = 0 :=
      bivToPolyYHom_coeff_eq_zero_of_gt g d (j + 1) hdeg (by omega)
    rw [hzero, zero_mul]
    simp [maxCoeff1]

/-- Evaluation compatibility between `bivToPolyYHom g` and `MvPolynomial.aeval ![α, β] g`
over any commutative ring `K`. -/
theorem eval_map_bivToPolyYHom {K : Type*} [CommRing K] (g : IntBivPoly) (α β : K) :
    ((bivToPolyYHom g).map (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom).eval β =
      MvPolynomial.aeval ![α, β] g := by
  let lhs : IntBivPoly →+* K :=
    (Polynomial.evalRingHom β).comp
      ((Polynomial.mapRingHom (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom).comp bivToPolyYHom)
  let rhs : IntBivPoly →+* K := (MvPolynomial.aeval ![α, β]).toRingHom
  change lhs g = rhs g
  have hEq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, rhs, bivToPolyYHom]
    · intro i
      fin_cases i
      · simp [lhs, rhs, bivToPolyYHom]
      · simp [lhs, rhs, bivToPolyYHom]
  exact congrArg (fun f => f g) hEq

/-! ### 2. Singular-Locus Elimination Resultant and Factor Height Bounds -/

/-- The `Y`-elimination resultant `Res_Y(g, ∂_Y g) ∈ ℤ[X]` at degrees `(d, d - 1)`. -/
noncomputable def singularResultantX (g : IntBivPoly) (d : ℕ) : ℤ[X] :=
  Polynomial.resultant (bivToPolyYHom g) (Polynomial.derivative (bivToPolyYHom g)) d (d - 1)

/-- Degree bound for `singularResultantX g d` and any of its nonzero factors. -/
def singularChartDegBound (d : ℕ) : ℕ :=
  (d + (d - 1)) * d

/-- Coefficient height bound for `singularResultantX g d`. -/
def singularResultantHeightBound (d HF : ℕ) : ℕ :=
  (d + (d - 1)).factorial * (d + 1) ^ (d + (d - 1)) * ((d * HF) ^ d * HF ^ (d - 1))

/-- Coefficient height bound for any nonzero factor `f_x ∣ singularResultantX g d`. -/
def singularChartHeightBound (d HF : ℕ) : ℕ :=
  (singularChartDegBound d + 1) ^ 2 *
    (2 * singularChartDegBound d + 2) ^ (2 * singularChartDegBound d) *
    singularResultantHeightBound d HF

theorem natDegree_singularResultantX_le (g : IntBivPoly) (d : ℕ) (hdeg : g.totalDegree ≤ d) :
    (singularResultantX g d).natDegree ≤ singularChartDegBound d := by
  unfold singularResultantX singularChartDegBound
  exact natDegree_bivResultant_le _ _ d (d - 1) d
    (fun k => natDegree_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => natDegree_deriv_bivToPolyYHom_coeff_le g d k hdeg)

theorem maxCoeff1_singularResultantX_le (g : IntBivPoly) (d HF : ℕ)
    (hdeg : g.totalDegree ≤ d) (hHF : maxCoeff2 g ≤ HF) :
    maxCoeff1 (singularResultantX g d) ≤ singularResultantHeightBound d HF := by
  unfold singularResultantX singularResultantHeightBound
  exact maxCoeff1_bivResultant_le _ _ d (d - 1) d HF (d * HF)
    (fun k => natDegree_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => natDegree_deriv_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => maxCoeff1_bivToPolyYHom_coeff_le g HF k hHF)
    (fun k => maxCoeff1_deriv_bivToPolyYHom_coeff_le g d HF k hdeg hHF)

theorem singularChart_factor_deg_le (g : IntBivPoly) (d : ℕ)
    (hdeg : g.totalDegree ≤ d) {f_x : ℤ[X]}
    (hdvd : f_x ∣ singularResultantX g d) (hR : singularResultantX g d ≠ 0) :
    f_x.natDegree ≤ singularChartDegBound d := by
  exact le_trans (Polynomial.natDegree_le_of_dvd hdvd hR)
    (natDegree_singularResultantX_le g d hdeg)

theorem singularChart_factor_coeff_le (g : IntBivPoly) (d HF : ℕ)
    (hdeg : g.totalDegree ≤ d) (hHF : maxCoeff2 g ≤ HF)
    {f_x : ℤ[X]} (hdvd : f_x ∣ singularResultantX g d)
    (hf : f_x ≠ 0) (hR : singularResultantX g d ≠ 0) (i : ℕ) :
    (f_x.coeff i).natAbs ≤ singularChartHeightBound d HF := by
  unfold singularChartHeightBound singularChartDegBound singularResultantHeightBound
  exact bivResultant_factor_coeff_bound _ _ d (d - 1) d HF (d * HF)
    (fun k => natDegree_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => natDegree_deriv_bivToPolyYHom_coeff_le g d k hdeg)
    (fun k => maxCoeff1_bivToPolyYHom_coeff_le g HF k hHF)
    (fun k => maxCoeff1_deriv_bivToPolyYHom_coeff_le g d HF k hdeg hHF)
    hdvd hf hR i

/-- **Exact Elimination Soundness for `singularResultantX`**:
Over any commutative ring `K`, if `(α, β)` is a `Y`-critical point of `g` (i.e., `g(α, β) = 0`
and `(∂_Y g)(α, β) = 0`), then `singularResultantX g d` vanishes at `α`. -/
theorem singularResultantX_aeval_eq_zero {K : Type*} [CommRing K]
    (g : IntBivPoly) (d : ℕ) (hd : 1 ≤ d) (hdeg : g.totalDegree ≤ d)
    (α β : K)
    (hg : MvPolynomial.aeval ![α, β] g = 0)
    (hgy : (Polynomial.derivative ((bivToPolyYHom g).map
      (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom)).eval β = 0) :
    Polynomial.aeval α (singularResultantX g d) = 0 := by
  let φ : ℤ[X] →+* K[X] := Polynomial.mapRingHom (Int.castRingHom K)
  let F_K : K[X][X] := (bivToPolyYHom g).map φ
  let G_K : K[X][X] := (Polynomial.derivative (bivToPolyYHom g)).map φ
  have hmap_res : (singularResultantX g d).map (Int.castRingHom K) =
      Polynomial.resultant F_K G_K d (d - 1) := by
    change φ (singularResultantX g d) = Polynomial.resultant F_K G_K d (d - 1)
    unfold singularResultantX
    rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    simp only [Polynomial.sylvester, Matrix.of_apply, F_K, G_K]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Fin.addCases_left, apply_ite φ, map_zero, Polynomial.coeff_map]
    · simp only [Fin.addCases_right, apply_ite φ, map_zero, Polynomial.coeff_map]
  have hF_deg : F_K.natDegree ≤ d :=
    le_trans Polynomial.natDegree_map_le (natDegree_bivToPolyYHom_le g d hdeg)
  have hG_deg : G_K.natDegree ≤ d - 1 :=
    le_trans Polynomial.natDegree_map_le (natDegree_deriv_bivToPolyYHom_le g d hdeg)
  have hcomp : (Polynomial.evalRingHom α).comp φ = (Polynomial.aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom := by
    apply Polynomial.ringHom_ext'
    · ext; simp [φ]
    · simp [φ]
  have hF_eval : (F_K.map (Polynomial.evalRingHom α)).eval β = 0 := by
    dsimp only [F_K]
    rw [Polynomial.map_map, hcomp, eval_map_bivToPolyYHom]
    exact hg
  have hG_eval : (G_K.map (Polynomial.evalRingHom α)).eval β = 0 := by
    dsimp only [G_K]
    rw [Polynomial.map_map, hcomp, ← Polynomial.derivative_map]
    exact hgy
  have hres_eval : (Polynomial.resultant F_K G_K d (d - 1)).eval α = 0 :=
    bivResultant_eval_eq_zero_of_common_root F_K G_K d (d - 1) hF_deg hG_deg
      (Or.inl (by omega)) α β hF_eval hG_eval
  have haeval_eq : Polynomial.aeval α (singularResultantX g d) =
      ((singularResultantX g d).map (Int.castRingHom K)).eval α := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rfl
  rw [haeval_eq, hmap_res, hres_eval]

/-- Explicit polynomial bit-size bound for `singularChartHeightBound d HF` purely in terms of
`d` and `HF.size`. -/
theorem size_le_of_singularChartHeightBound (d HF : ℕ) :
    let D_s := singularChartDegBound d
    let m := d + (d - 1)
    (singularChartHeightBound d HF).size ≤
      2 * (D_s + 1).size + (2 * D_s) * (2 * D_s + 2).size +
        m * m.size + m * (d + 1).size + d * d.size + m * HF.size + 6 := by
  intro D_s m
  change ((D_s + 1) ^ 2 * (2 * D_s + 2) ^ (2 * D_s) *
    (m.factorial * (d + 1) ^ m * ((d * HF) ^ d * HF ^ (d - 1)))).size ≤ _
  have h1 := nat_size_mul_le
    ((D_s + 1) ^ 2 * (2 * D_s + 2) ^ (2 * D_s))
    (m.factorial * (d + 1) ^ m * ((d * HF) ^ d * HF ^ (d - 1)))
  have h2 := nat_size_mul_le ((D_s + 1) ^ 2) ((2 * D_s + 2) ^ (2 * D_s))
  have h3 := nat_size_pow_le (D_s + 1) 2
  have h4 := nat_size_pow_le (2 * D_s + 2) (2 * D_s)
  have h5 := nat_size_mul_le (m.factorial * (d + 1) ^ m) ((d * HF) ^ d * HF ^ (d - 1))
  have h6 := nat_size_mul_le m.factorial ((d + 1) ^ m)
  have h7 := nat_size_factorial_le m
  have h8 := nat_size_pow_le (d + 1) m
  have h9 := nat_size_mul_le ((d * HF) ^ d) (HF ^ (d - 1))
  have h10 := nat_size_pow_le (d * HF) d
  have h11 := nat_size_mul_le d HF
  have h12 := nat_size_pow_le HF (d - 1)
  have h10' : ((d * HF) ^ d).size ≤ d * (d.size + HF.size) + 1 := by
    have := Nat.mul_le_mul_left d h11
    omega
  have hdist1 : d * (d.size + HF.size) = d * d.size + d * HF.size := Nat.mul_add d _ _
  have hdist2 : d * HF.size + (d - 1) * HF.size = m * HF.size := by
    change d * HF.size + (d - 1) * HF.size = (d + (d - 1)) * HF.size
    rw [Nat.add_mul]
  omega

/-! ### 3. Effective Integer `y`-Chart Extraction via Cramer's Kernel Bound -/

/-- Height bound for an integer `y`-chart `(lc_y, g_y)` extracted from a degree-`≤ D` linear
system of entry height `≤ H_M`. -/
def singularYChartHeightBound (D H_M : ℕ) : ℕ :=
  (D + 1).factorial * (max 1 H_M) ^ (D + 1)

/-- Explicit polynomial bit-size bound for `singularYChartHeightBound D H_M`. -/
theorem size_le_of_singularYChartHeightBound (D H_M : ℕ) :
    (singularYChartHeightBound D H_M).size ≤
      (D + 1) * (D + 1).size + (D + 1) * (max 1 H_M).size + 2 := by
  unfold singularYChartHeightBound
  have h1 := nat_size_mul_le (D + 1).factorial ((max 1 H_M) ^ (D + 1))
  have h2 := nat_size_factorial_le (D + 1)
  have h3 := nat_size_pow_le (max 1 H_M) (D + 1)
  omega

/-- **Effective Integer `y`-Chart Extraction**:
Given an integer matrix `A : Matrix (Fin M) (Fin (D + 1)) ℤ` with entry height `≤ H_M` (encoding
the linear relations on `(lc_y, g_y.coeff 0, ..., g_y.coeff (D - 1))`), if `A` admits a rational
kernel vector `v` with nonzero leading denominator `v 0 ≠ 0`, then there exists an **integer**
chart `(lc_y, g_y)` in the kernel of `A` with `lc_y ≠ 0`, `g_y.natDegree ≤ D`, and both
`lc_y.natAbs` and all `(g_y.coeff i).natAbs` bounded by `singularYChartHeightBound D H_M`. -/
theorem effective_y_chart_from_linear_system {M D : ℕ}
    (A : Matrix (Fin M) (Fin (D + 1)) ℤ) (H_M : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H_M)
    (hker : ∃ v : Fin (D + 1) → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 ∧ v 0 ≠ 0) :
    ∃ (lc_y : ℤ) (g_y : ℤ[X]) (t : Fin (D + 1) → ℤ),
      A *ᵥ t = 0 ∧
      t 0 = lc_y ∧
      (∀ i : Fin D, g_y.coeff i.1 = t i.succ) ∧
      lc_y ≠ 0 ∧
      g_y.natDegree ≤ D ∧
      lc_y.natAbs ≤ singularYChartHeightBound D H_M ∧
      (∀ i : ℕ, (g_y.coeff i).natAbs ≤ singularYChartHeightBound D H_M) := by
  let c : Fin (D + 1) → ℚ := Pi.single 0 1
  have hker' : ∃ v : Fin (D + 1) → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 ∧ dotProduct c v ≠ 0 := by
    rcases hker with ⟨v, hAv, hv0⟩
    refine ⟨v, hAv, ?_⟩
    have hdot : dotProduct c v = v 0 := by
      dsimp only [c]
      rw [single_dotProduct, one_mul]
    rw [hdot]
    exact hv0
  obtain ⟨t, hAt, hct, ht_bound⟩ := cramer_int_kernel_avoiding_functional A H_M hA c hker'
  let lc_y : ℤ := t 0
  let g_y : ℤ[X] := ∑ i : Fin D, Polynomial.monomial i.1 (t i.succ)
  have hlc_ne : lc_y ≠ 0 := by
    have hdot : dotProduct c (fun j => (t j : ℚ)) = (t 0 : ℚ) := by
      dsimp only [c]
      rw [single_dotProduct, one_mul]
    rw [hdot] at hct
    exact_mod_cast hct
  have hgy_coeff : ∀ k : ℕ, g_y.coeff k = if hk : k < D then t ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0 := by
    intro k
    dsimp only [g_y]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hk : k < D
    · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin D)]
      · simp [Fin.succ]
      · intro i _ hne
        rw [ite_eq_right]
        intro heq
        exact hne (Fin.ext heq)
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right]
      intro heq
      exact hk (heq ▸ i.2)
  have hgy_deg : g_y.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hgy_coeff k, dite_eq_right (by omega)]
  refine ⟨lc_y, g_y, t, hAt, rfl, ?_, hlc_ne, hgy_deg, ?_, ?_⟩
  · intro i
    rw [hgy_coeff i.1, dite_eq_left i.2]
    rfl
  · exact ht_bound 0
  · intro i
    rw [hgy_coeff i]
    split_ifs with hi
    · exact ht_bound ⟨i + 1, Nat.succ_lt_succ hi⟩
    · simp

/-! ### 4. Adjoint estimates in terms of degree and height -/

/-- Package a singular-locus constraint whose `x`-minimal polynomial divides `singularResultantX g d`
into an `AdjointConstraint (singularChartDegBound d) (singularChartHeightBound d HF) H_gy`. -/
def mkSingularAdjointConstraint (g : IntBivPoly) (d HF H_gy : ℕ)
    (hdeg : g.totalDegree ≤ d) (hHF : maxCoeff2 g ≤ HF)
    (hR : singularResultantX g d ≠ 0)
    (a b : ℕ) (f_x g_y : ℤ[X]) (lc_y : ℤ)
    (hdvd : f_x ∣ singularResultantX g d)
    (hD_pos : 1 ≤ f_x.natDegree)
    (hdeg_gy : g_y.natDegree ≤ f_x.natDegree)
    (hHgy : ∀ i, (g_y.coeff i).natAbs ≤ H_gy)
    (hlcy : lc_y.natAbs ≤ H_gy) :
    AdjointConstraint (singularChartDegBound d) (singularChartHeightBound d HF) H_gy where
  a := a
  b := b
  f_x := f_x
  g_y := g_y
  lc_y := lc_y
  hD_pos := hD_pos
  hD_le := singularChart_factor_deg_le g d hdeg hdvd hR
  hHfx := singularChart_factor_coeff_le g d HF hdeg hHF hdvd
    (by intro h0; rw [h0, Polynomial.natDegree_zero] at hD_pos; omega) hR
  hdeg_gy := hdeg_gy
  hHgy := hHgy
  hlcy := hlcy

/-- **`(d, HF)`-Grounded Singular-Chart Adjoint → Step 2 → Step 3 → Step 3b → Step 4
Pipeline**:
Takes singular-locus constraints whose `x`-polynomials divide `singularResultantX g d` (so
`D_max = singularChartDegBound d` and `H_fx = singularChartHeightBound d HF` are completely
determined by `(d, HF)`), binds their polynomial bit-sizes, and chains directly into
`effective_stacked_adjoint_to_step4_pipeline` to produce the pulled-back degree-`2 * m`
parametrization forms `(A, B, C)` on `g = 0` with explicit polynomial bit-size bounds. -/
theorem effective_singular_chart_to_step4_pipeline
    (g : IntBivPoly) (F : IntTernPoly) (d k m T HF H_gy r_max : ℕ)
    (hk_pos : 1 ≤ k)
    (hF_ne : F ≠ 0) (hF_hom : F.IsHomogeneous d) (hHF : maxCoeff3 F ≤ HF)
    (hFg : ∀ x y : ℤ, evalInt3 F x y 1 = evalInt g x y)
    (hdeg_Q : d ≤ 2 * k) (hdeg_inv : d ≤ k * m + 1)
    (cs : Fin T → AdjointConstraint (singularChartDegBound d) (singularChartHeightBound d HF) H_gy)
    (hr_max : ∀ t : Fin T, (cs t).a + (cs t).b ≤ r_max)
    (hker_adj : ∃ v : Fin 3 → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧
      ∀ i : Fin 3,
        (stackedAdjointMatrix k T (singularChartDegBound d) (singularChartHeightBound d HF) H_gy cs).map
          (Int.castRingHom ℚ) *ᵥ v i = 0)
    (hgeom : ∀ P : Fin 3 → IntTernPoly,
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) →
      (∀ i : Fin 3, (P i).IsHomogeneous k) →
      (∀ i : Fin 3,
        stackedAdjointMatrix k T (singularChartDegBound d) (singularChartHeightBound d HF) H_gy cs *ᵥ
          vecOfTernPoly k (P i) = 0) →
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
    let D_s : ℕ := singularChartDegBound d
    let H_fx : ℕ := singularChartHeightBound d HF
    let H_adj : ℕ := adjointBlockBound k r_max 0 D_s H_fx H_gy
    let N_k : ℕ := (ternMonoms k).card
    let H_P : ℕ := N_k.factorial * (max 1 H_adj) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * H_P ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * H_P) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    H_fx.size ≤
      2 * (D_s + 1).size + (2 * D_s) * (2 * D_s + 2).size +
        (d + (d - 1)) * (d + (d - 1)).size + (d + (d - 1)) * (d + 1).size +
        d * d.size + (d + (d - 1)) * HF.size + 6 ∧
    H_adj.size ≤
      (k * D_s + 1).size + r_max * k.size + 2 * k * (max 1 H_gy).size +
        k * (D_s + 1).size + (k * D_s) * ((max 1 H_fx).size + 2) + 6 ∧
    ∃ (P : Fin 3 → IntTernPoly) (a b c d' e f : ℤ) (ψ₀ ψ₁ ψ₂ : IntTernPoly) (p : ℤ × ℤ × ℤ),
      LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) ∧
      (∀ i : Fin 3, (P i).IsHomogeneous k) ∧
      (∀ i : Fin 3, stackedAdjointMatrix k T D_s H_fx H_gy cs *ᵥ vecOfTernPoly k (P i) = 0) ∧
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
  refine ⟨size_le_of_singularChartHeightBound d HF, ?_⟩
  exact effective_stacked_adjoint_to_step4_pipeline g F d k m T
    (singularChartDegBound d) HF (singularChartHeightBound d HF) H_gy r_max
    hk_pos hF_ne hF_hom hHF hFg hdeg_Q hdeg_inv cs hr_max hker_adj hgeom

end Smale5
