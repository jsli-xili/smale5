import Smale5.Local.LocalBranchReparam
import Smale5.Arithmetic.PrimitiveElementHeight
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Archimedean estimates for local branches

The estimates bound the absolute values of coefficients in the formal expansions used by
the adjoint construction.
-/

noncomputable section

namespace Smale5

open Polynomial

/-! ### 1. Cauchy root bounds and complex Sylvester resultant bounds -/

/-- **Cauchy's Root Bound over `ℂ`**:
Every root `z : ℂ` of a monic polynomial `p : ℂ[X]` of degree `d` whose non-leading coefficients
satisfy `‖p.coeff i‖ ≤ M` (`0 ≤ M`) satisfies `‖z‖ ≤ 1 + M`. -/
theorem cauchy_root_bound_complex {p : ℂ[X]} {M : ℝ} (hM : 0 ≤ M)
    (hmon : p.Monic) (hcoeff : ∀ i < p.natDegree, ‖p.coeff i‖ ≤ M)
    {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + M := by
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith
  · push Not at hz1
    have hpos : 0 < ‖z‖ - 1 := by linarith
    have hpow_eq : z ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) := by
      have hev : p.eval z = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i :=
        Polynomial.eval_eq_sum_range z
      rw [Finset.sum_range_succ, hmon.coeff_natDegree, one_mul] at hev
      rw [hz] at hev
      exact eq_neg_of_add_eq_zero_right hev.symm
    have hnorm_pow : ‖z‖ ^ p.natDegree ≤ M * ∑ i ∈ Finset.range p.natDegree, ‖z‖ ^ i := by
      rw [← norm_pow, hpow_eq, norm_neg]
      calc ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖
          ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ i := by
            apply Finset.sum_congr rfl; intro i _; rw [norm_mul, norm_pow]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, M * ‖z‖ ^ i := by
            apply Finset.sum_le_sum; intro i hi
            exact mul_le_mul_of_nonneg_right (hcoeff i (Finset.mem_range.mp hi))
              (pow_nonneg (norm_nonneg z) i)
        _ = M * ∑ i ∈ Finset.range p.natDegree, ‖z‖ ^ i := by rw [← Finset.mul_sum]
    have hgeom : (∑ i ∈ Finset.range p.natDegree, ‖z‖ ^ i) * (‖z‖ - 1) = ‖z‖ ^ p.natDegree - 1 :=
      geom_sum_mul ‖z‖ p.natDegree
    have hmul : ‖z‖ ^ p.natDegree * (‖z‖ - 1) ≤ M * (‖z‖ ^ p.natDegree - 1) := by
      calc ‖z‖ ^ p.natDegree * (‖z‖ - 1)
          ≤ (M * ∑ i ∈ Finset.range p.natDegree, ‖z‖ ^ i) * (‖z‖ - 1) :=
            mul_le_mul_of_nonneg_right hnorm_pow (le_of_lt hpos)
        _ = M * ((∑ i ∈ Finset.range p.natDegree, ‖z‖ ^ i) * (‖z‖ - 1)) := by ring
        _ = M * (‖z‖ ^ p.natDegree - 1) := by rw [hgeom]
    have hmul2 : ‖z‖ ^ p.natDegree * (‖z‖ - 1) ≤ M * ‖z‖ ^ p.natDegree := by nlinarith
    have hpow_pos : 0 < ‖z‖ ^ p.natDegree := pow_pos (by linarith) _
    have hle : ‖z‖ - 1 ≤ M := by nlinarith
    linarith

/-- **Cauchy's Lower Bound on Nonzero Roots over `ℂ`**:
If `R = X ^ ν * R*` with `R*.eval 0 = r₀ ≠ 0` and `∀ k, ‖R*.coeff k‖ ≤ M_R` (`0 ≤ M_R`),
then for every `s : ℂ` with `0 < ‖s‖ < ‖r₀‖ / (‖r₀‖ + M_R)`, we have `R.eval s ≠ 0`. -/
theorem cauchy_nonzero_root_lower_bound_complex {R Rstar : ℂ[X]} {ν : ℕ} {M_R : ℝ}
    (hM_R : 0 ≤ M_R) (hfac : R = Polynomial.X ^ ν * Rstar)
    (hr0 : Rstar.eval 0 ≠ 0) (hcoeff : ∀ k, ‖Rstar.coeff k‖ ≤ M_R)
    {s : ℂ} (hs_pos : 0 < ‖s‖) (hs_lt : ‖s‖ < ‖Rstar.eval 0‖ / (‖Rstar.eval 0‖ + M_R)) :
    R.eval s ≠ 0 := by
  have hr0_pos : 0 < ‖Rstar.eval 0‖ := norm_pos_iff.mpr hr0
  have hden_pos : 0 < ‖Rstar.eval 0‖ + M_R := by linarith
  have hs_lt1 : ‖s‖ < 1 := by
    have : ‖Rstar.eval 0‖ / (‖Rstar.eval 0‖ + M_R) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    exact lt_of_lt_of_le hs_lt this
  have h1s_pos : 0 < 1 - ‖s‖ := by linarith
  have hRstar_ne : Rstar.eval s ≠ 0 := by
    intro h0
    have hev : Rstar.eval s = ∑ k ∈ Finset.range (Rstar.natDegree + 1), Rstar.coeff k * s ^ k :=
      Polynomial.eval_eq_sum_range s
    rw [Finset.sum_range_succ', pow_zero, mul_one, ← eval_zero_eq_coeff_zero] at hev
    have hEq : Rstar.eval 0 = -(∑ k ∈ Finset.range Rstar.natDegree, Rstar.coeff (k + 1) * s ^ (k + 1)) := by
      rw [h0] at hev; exact eq_neg_of_add_eq_zero_right hev.symm
    have hbound : ‖Rstar.eval 0‖ ≤ M_R * (‖s‖ / (1 - ‖s‖)) := by
      rw [hEq, norm_neg]
      calc ‖∑ k ∈ Finset.range Rstar.natDegree, Rstar.coeff (k + 1) * s ^ (k + 1)‖
          ≤ ∑ k ∈ Finset.range Rstar.natDegree, ‖Rstar.coeff (k + 1) * s ^ (k + 1)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range Rstar.natDegree, ‖Rstar.coeff (k + 1)‖ * ‖s‖ ^ (k + 1) := by
            apply Finset.sum_congr rfl; intro k _; rw [norm_mul, norm_pow]
        _ ≤ ∑ k ∈ Finset.range Rstar.natDegree, M_R * (‖s‖ * ‖s‖ ^ k) := by
            apply Finset.sum_le_sum; intro k _
            rw [pow_succ']
            exact mul_le_mul_of_nonneg_right (hcoeff (k + 1)) (by positivity)
        _ = M_R * ‖s‖ * ∑ k ∈ Finset.range Rstar.natDegree, ‖s‖ ^ k := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ M_R * ‖s‖ * (1 / (1 - ‖s‖)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hgeom : (∑ k ∈ Finset.range Rstar.natDegree, ‖s‖ ^ k) * (1 - ‖s‖) = 1 - ‖s‖ ^ Rstar.natDegree := by
              have h1 := geom_sum_mul ‖s‖ Rstar.natDegree
              linarith
            rw [le_div_iff₀ h1s_pos, hgeom]
            have : 0 ≤ ‖s‖ ^ Rstar.natDegree := pow_nonneg (norm_nonneg s) _
            linarith
        _ = M_R * (‖s‖ / (1 - ‖s‖)) := by ring
    have hstrict : M_R * (‖s‖ / (1 - ‖s‖)) < ‖Rstar.eval 0‖ := by
      rw [lt_div_iff₀ hden_pos] at hs_lt
      rw [mul_div_assoc', div_lt_iff₀ h1s_pos]
      nlinarith
    linarith
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  exact mul_ne_zero (pow_ne_zero ν (norm_pos_iff.mp hs_pos)) hRstar_ne

lemma complexPolyL1Norm_zero : complexPolyL1Norm 0 = 0 := by
  simp [complexPolyL1Norm]

lemma complexPolyL1Norm_neg (p : ℂ[X]) : complexPolyL1Norm (-p) = complexPolyL1Norm p := by
  unfold complexPolyL1Norm
  rw [Polynomial.natDegree_neg]
  apply Finset.sum_congr rfl; intro k _; simp

lemma complexPolyL1Norm_add_le (p q : ℂ[X]) :
    complexPolyL1Norm (p + q) ≤ complexPolyL1Norm p + complexPolyL1Norm q := by
  let N := max p.natDegree q.natDegree + 1
  have hN_p : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hN_q : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hN_pq : (p + q).natDegree < N :=
    Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)
  rw [complexPolyL1Norm_eq_sum_range hN_pq, complexPolyL1Norm_eq_sum_range hN_p,
    complexPolyL1Norm_eq_sum_range hN_q, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro k _
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

lemma complexPolyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    complexPolyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, complexPolyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexPolyL1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (complexPolyL1Norm_add_le _ _) (add_le_add_right ih _)

/-- `complexPolyL1Norm` is submultiplicative: `‖p * q‖₁ ≤ ‖p‖₁ * ‖q‖₁`. -/
lemma complexPolyL1Norm_mul_le (p q : ℂ[X]) :
    complexPolyL1Norm (p * q) ≤ complexPolyL1Norm p * complexPolyL1Norm q := by
  let Np := p.natDegree + 1
  let Nq := q.natDegree + 1
  have hNpq : (p * q).natDegree < p.natDegree + q.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_mul_le
  rw [complexPolyL1Norm_eq_sum_range hNpq,
    complexPolyL1Norm_eq_sum_range (Nat.lt_succ_self p.natDegree),
    complexPolyL1Norm_eq_sum_range (Nat.lt_succ_self q.natDegree)]
  calc ∑ k ∈ Finset.range (p.natDegree + q.natDegree + 1), ‖(p * q).coeff k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + q.natDegree + 1),
          ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
        apply Finset.sum_le_sum; intro k _
        rw [Polynomial.coeff_mul]
        calc ‖∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2‖
            ≤ ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1 * q.coeff x.2‖ := norm_sum_le _ _
          _ = ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
              apply Finset.sum_congr rfl; intro x _; rw [norm_mul]
    _ = ∑ y ∈ (Finset.range (p.natDegree + q.natDegree + 1)).sigma (fun k => Finset.antidiagonal k),
          ‖p.coeff y.2.1‖ * ‖q.coeff y.2.2‖ := by
        rw [Finset.sum_sigma]
    _ ≤ ∑ x ∈ Finset.range Np ×ˢ Finset.range Nq, ‖p.coeff x.1‖ * ‖q.coeff x.2‖ := by
        let S := (Finset.range (p.natDegree + q.natDegree + 1)).sigma (fun k => Finset.antidiagonal k)
        let S' := S.filter (fun y => y.2 ∈ Finset.range Np ×ˢ Finset.range Nq)
        have hfilt : ∑ y ∈ S, ‖p.coeff y.2.1‖ * ‖q.coeff y.2.2‖ =
            ∑ y ∈ S', ‖p.coeff y.2.1‖ * ‖q.coeff y.2.2‖ := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro y hy hy'
          rw [Finset.mem_filter] at hy'
          have hnot : ¬ (y.2 ∈ Finset.range Np ×ˢ Finset.range Nq) := fun h => hy' ⟨hy, h⟩
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
          by_cases h1 : p.natDegree < y.2.1
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
          · have h2 : q.natDegree < y.2.2 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt h2]
        rw [hfilt]
        have hinj : Set.InjOn (fun y : (k : ℕ) × (ℕ × ℕ) => y.2) (S' : Set _) := by
          intro y₁ hy₁ y₂ hy₂ heq
          have hm₁ := Finset.mem_sigma.mp (Finset.mem_filter.mp hy₁).1
          have hm₂ := Finset.mem_sigma.mp (Finset.mem_filter.mp hy₂).1
          have hk₁ := Finset.mem_antidiagonal.mp hm₁.2
          have hk₂ := Finset.mem_antidiagonal.mp hm₂.2
          cases y₁ with | mk k₁ x₁ =>
          cases y₂ with | mk k₂ x₂ =>
          dsimp only at heq hk₁ hk₂
          subst heq
          have : k₁ = k₂ := by omega
          subst this; rfl
        have himg := Finset.sum_image (f := fun x : ℕ × ℕ => ‖p.coeff x.1‖ * ‖q.coeff x.2‖) hinj
        rw [← himg]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hy).2
        · intro x _ _; positivity
    _ = (∑ i ∈ Finset.range Np, ‖p.coeff i‖) * (∑ j ∈ Finset.range Nq, ‖q.coeff j‖) := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; exact (Finset.mul_sum (Finset.range Nq) (fun j => ‖q.coeff j‖) ‖p.coeff i‖).symm

lemma complexPolyL1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    complexPolyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, complexPolyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexPolyL1Norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (complexPolyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (complexPolyL1Norm_nonneg _))

/-- **Sylvester Resultant Coefficient & Degree Bound over `ℂ[s][Y]`**:
If `G : Polynomial (Polynomial ℂ)` has `Y`-degree `≤ d` (`1 ≤ d`), `s`-degree `≤ D_s` on every
coefficient, and `∀ i l, ‖(G.coeff i).coeff l‖ ≤ H` (`0 ≤ H`), then the Sylvester resultant
`R = G.resultant G.derivative d (d - 1) : ℂ[X]` satisfies:
1. `R.natDegree ≤ (2 * d - 1) * D_s`, and
2. `∀ k, ‖R.coeff k‖ ≤ (2 * d - 1).factorial * ((D_s + 1) * d * H) ^ (2 * d - 1)`. -/
theorem complex_resultant_coeff_bound {d D_s : ℕ} (hd : 1 ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (G : Polynomial (Polynomial ℂ))
    (hdeg_s : ∀ i, (G.coeff i).natDegree ≤ D_s)
    (hcoeff : ∀ i l, ‖(G.coeff i).coeff l‖ ≤ H) :
    let R : ℂ[X] := G.resultant G.derivative d (d - 1)
    R.natDegree ≤ (2 * d - 1) * D_s ∧
    ∀ k, ‖R.coeff k‖ ≤ ((2 * d - 1).factorial : ℝ) * (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1) := by
  intro R
  have hdim : d + (d - 1) = 2 * d - 1 := by omega
  set M := Polynomial.sylvester G G.derivative d (d - 1)
  have hM_deg : ∀ i j, (M i j).natDegree ≤ D_s := by
    intro i j
    unfold M Polynomial.sylvester
    dsimp only [Matrix.of_apply]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      rw [Fin.addCases_left]
      split_ifs with h1
      · rw [Polynomial.coeff_derivative]
        refine le_trans Polynomial.natDegree_mul_le ?_
        have hnat : ((↑(i.1 - j₁.1) + 1 : ℂ[X])).natDegree = 0 := by
          have : (↑(i.1 - j₁.1) + 1 : ℂ[X]) = Polynomial.C (((i.1 - j₁.1 + 1 : ℕ) : ℂ)) := by
            simp
          rw [this, Polynomial.natDegree_C]
        rw [hnat, add_zero]; exact hdeg_s _
      · simp
    · intro j₁
      rw [Fin.addCases_right]
      split_ifs with h1
      · exact hdeg_s _
      · simp
  have hM_L1 : ∀ i j, complexPolyL1Norm (M i j) ≤ ((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H := by
    intro i j
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hD_pos : (0 : ℝ) ≤ ((D_s + 1 : ℕ) : ℝ) := by positivity
    unfold M Polynomial.sylvester
    dsimp only [Matrix.of_apply]
    refine Fin.addCases ?_ ?_ j
    · intro j₁
      rw [Fin.addCases_left]
      split_ifs with h1
      · rw [Polynomial.coeff_derivative]
        set k := i.1 - j₁.1
        have hk_le_d : k + 1 ≤ d := by
          have h1' : j₁.1 ≤ i.1 ∧ i.1 ≤ j₁.1 + (d - 1) := h1
          omega
        have hcast : (G.coeff (k + 1) * (↑k + 1 : ℂ[X])) =
            Polynomial.C (((k + 1 : ℕ) : ℂ)) * G.coeff (k + 1) := by
          rw [mul_comm]; congr 1; simp
        rw [hcast]
        have hlt : (Polynomial.C (((k + 1 : ℕ) : ℂ)) * G.coeff (k + 1)).natDegree < D_s + 1 :=
          Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg_s _))
        rw [complexPolyL1Norm_eq_sum_range hlt]
        calc ∑ l ∈ Finset.range (D_s + 1), ‖(Polynomial.C (((k + 1 : ℕ) : ℂ)) * G.coeff (k + 1)).coeff l‖
            = ∑ l ∈ Finset.range (D_s + 1), ((k + 1 : ℕ) : ℝ) * ‖(G.coeff (k + 1)).coeff l‖ := by
              apply Finset.sum_congr rfl; intro l _
              rw [Polynomial.coeff_C_mul, norm_mul, Complex.norm_natCast]
          _ ≤ ∑ _l ∈ Finset.range (D_s + 1), (d : ℝ) * H := by
              apply Finset.sum_le_sum; intro l _
              have hk_r : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le_d
              exact mul_le_mul hk_r (hcoeff _ l) (norm_nonneg _) (by positivity)
          _ = ((D_s + 1 : ℕ) : ℝ) * ((d : ℝ) * H) := by simp
          _ = ((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H := by ring
      · rw [complexPolyL1Norm_zero]; positivity
    · intro j₁
      rw [Fin.addCases_right]
      split_ifs with h1
      · have hlt : (G.coeff (i.1 - j₁.1)).natDegree < D_s + 1 := Nat.lt_succ_of_le (hdeg_s _)
        rw [complexPolyL1Norm_eq_sum_range hlt]
        calc ∑ l ∈ Finset.range (D_s + 1), ‖(G.coeff (i.1 - j₁.1)).coeff l‖
            ≤ ∑ _l ∈ Finset.range (D_s + 1), H := Finset.sum_le_sum (fun l _ => hcoeff _ l)
          _ = ((D_s + 1 : ℕ) : ℝ) * H := by simp
          _ ≤ ((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H := by
              have hDH : 0 ≤ ((D_s + 1 : ℕ) : ℝ) * H := mul_nonneg hD_pos hH
              nlinarith
      · rw [complexPolyL1Norm_zero]; positivity
  have hR_eq : R = M.det := rfl
  constructor
  · rw [hR_eq, Matrix.det_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin (d + (d - 1)), M (σ i) i).natDegree =
        (∏ i : Fin (d + (d - 1)), M (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp [Polynomial.natDegree_neg]
    rw [hsign]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    calc ∑ i : Fin (d + (d - 1)), (M (σ i) i).natDegree
        ≤ ∑ _i : Fin (d + (d - 1)), D_s := Finset.sum_le_sum (fun i _ => hM_deg (σ i) i)
      _ = (d + (d - 1)) * D_s := by simp
      _ = (2 * d - 1) * D_s := by rw [hdim]
  · intro k
    refine le_trans (coeff_norm_le_complexPolyL1Norm R k) ?_
    rw [hR_eq, Matrix.det_apply]
    refine le_trans (complexPolyL1Norm_sum_le _ _) ?_
    calc ∑ σ : Equiv.Perm (Fin (d + (d - 1))),
            complexPolyL1Norm ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + (d - 1)), M (σ i) i)
        ≤ ∑ _σ : Equiv.Perm (Fin (d + (d - 1))),
            (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1) := by
          apply Finset.sum_le_sum; intro σ _
          have hsign_norm : complexPolyL1Norm ((Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i) =
              complexPolyL1Norm (∏ i, M (σ i) i) := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
            · rw [h1]; simp
            · rw [hm1]; simp [complexPolyL1Norm_neg]
          rw [hsign_norm]
          refine le_trans (complexPolyL1Norm_prod_le _ _) ?_
          calc ∏ i : Fin (d + (d - 1)), complexPolyL1Norm (M (σ i) i)
              ≤ ∏ _i : Fin (d + (d - 1)), (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) :=
                by
                  refine Finset.induction_on (Finset.univ : Finset (Fin (d + (d - 1)))) ?_ ?_
                  · simp
                  · intro a s ha ih
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hM_L1 (σ a) a) ih
                      (Finset.prod_nonneg (fun i _ => complexPolyL1Norm_nonneg _))
                      (by positivity)
            _ = (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (d + (d - 1)) := by simp
            _ = (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1) := by rw [hdim]
      _ = (Fintype.card (Equiv.Perm (Fin (d + (d - 1)))) : ℝ) *
            (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1) := by simp
      _ = ((2 * d - 1).factorial : ℝ) *
            (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1) := by
          rw [Fintype.card_perm, Fintype.card_fin, hdim]


/-! ### 2. Hensel simple-root convergence and general positive radius of convergence -/

section HenselConvergence

open Polynomial

/-- Elementary convolution bound for `1 / (k + 1)^2`. -/
lemma inv_sq_conv_sum_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n,
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 2) ≤
      8 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have htele : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
    intro m hm
    have hle : ∀ k ∈ Finset.Ico 1 m,
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
          1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff]
      gcongr
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    calc ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ico 1 m, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hle
      _ = 1 - 1 / (m : ℝ) := by
          clear hle
          induction m, hm using Nat.le_induction with
          | base => simp
          | succ r hr ih =>
            rw [Finset.sum_Ico_succ_top hr, ih]
            push_cast; ring
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
          linarith
  have hpoint : ∀ k ∈ Finset.Ico 1 n,
      (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 2) ≤
      (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
        ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have h_either : n + 1 ≤ 2 * (k + 1) ∨ n + 1 ≤ 2 * (n - k + 1) := by omega
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hnk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rcases h_either with h1 | h2
    · have h1r : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hinv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hk_pos hn_pos]; linarith
      calc (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 2)
          = ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) * ((1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) := by
            ring
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * ((1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 by positivity]
    · have h2r : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n - k + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n - k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hinv : (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ hnk_pos hn_pos]; linarith
      calc (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 2)
          = ((1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
            ring
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hinv (by positivity)
        _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr; linarith [show (0 : ℝ) ≤ 1 / ((n - k + 1 : ℕ) : ℝ) ^ 2 by positivity]
  have hrev : ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2 =
      ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk; refine ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; rfl
  calc ∑ k ∈ Finset.Ico 1 n,
          (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((n - k + 1 : ℕ) : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Ico 1 n, (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hpoint
    _ = (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          ((∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) +
           (∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (4 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          (2 * ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hrev]; ring
    _ ≤ (4 / ((n + 1 : ℕ) : ℝ) ^ 2) * (2 * 1) := by
        gcongr; exact htele n (by omega)
    _ = 8 / ((n + 1 : ℕ) : ℝ) ^ 2 := by ring

/-- Power-series convolution bound for powers `P ^ j` when `P.coeff 0 = 0` and
`‖P.coeff k‖ ≤ ε * B ^ k / (k + 1)^2` for `1 ≤ k ≤ n`. -/
lemma poly_pow_inv_sq_coeff_bound {P : ℂ[X]} {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hP0 : P.coeff 0 = 0) {n : ℕ}
    (hP : ∀ k, 1 ≤ k → k ≤ n → ‖P.coeff k‖ ≤ ε * B ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) :
    ∀ j, 1 ≤ j →
      (P ^ j).coeff 0 = 0 ∧
      ∀ m, 1 ≤ m → m ≤ n →
        ‖(P ^ j).coeff m‖ ≤ (8 : ℝ) ^ (j - 1) * ε ^ j * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨by simpa using hP0, fun m hm1 hmn => ?_⟩
    simpa using hP m hm1 hmn
  | succ r hr ih =>
    have h0 : (P ^ (r + 1)).coeff 0 = 0 := by
      rw [pow_succ, Polynomial.mul_coeff_zero, ih.1, zero_mul]
    refine ⟨h0, fun m hm1 hmn => ?_⟩
    rw [pow_succ, Polynomial.coeff_mul]
    by_cases hm2 : m = 1
    · subst hm2
      have hsum0 : ∑ x ∈ Finset.antidiagonal 1, (P ^ r).coeff x.1 * P.coeff x.2 = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hadd : x.1 + x.2 = 1 := Finset.mem_antidiagonal.mp hx
        rcases (show x.1 = 0 ∨ x.2 = 0 by omega) with h1 | h2
        · rw [h1, ih.1, zero_mul]
        · rw [h2, hP0, mul_zero]
      rw [hsum0, norm_zero]; positivity
    · have hm_ge2 : 2 ≤ m := by omega
      have hsum_eq : ∑ x ∈ Finset.antidiagonal m, (P ^ r).coeff x.1 * P.coeff x.2 =
          ∑ k ∈ Finset.Ico 1 m, (P ^ r).coeff k * P.coeff (m - k) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (P ^ r).coeff a * P.coeff b) m]
        rw [Finset.sum_range_succ, Nat.sub_self, hP0, mul_zero, add_zero]
        have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hrange, Finset.sum_insert (by simp), ih.1, zero_mul, zero_add]
      rw [hsum_eq]
      calc ‖∑ k ∈ Finset.Ico 1 m, (P ^ r).coeff k * P.coeff (m - k)‖
          ≤ ∑ k ∈ Finset.Ico 1 m, ‖(P ^ r).coeff k * P.coeff (m - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Ico 1 m,
              ((8 : ℝ) ^ (r - 1) * ε ^ r * B ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
              (ε * B ^ (m - k) / ((m - k + 1 : ℕ) : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro k hk
            rw [norm_mul]
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hkm : k < m := (Finset.mem_Ico.mp hk).2
            exact mul_le_mul (ih.2 k hk1 (by omega)) (hP (m - k) (by omega) (by omega))
              (norm_nonneg _) (by positivity)
        _ = ((8 : ℝ) ^ (r - 1) * ε ^ (r + 1) * B ^ m) *
              ∑ k ∈ Finset.Ico 1 m,
                (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((m - k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k hk
            have hkm : k ≤ m := le_of_lt (Finset.mem_Ico.mp hk).2
            have hBpow : B ^ k * B ^ (m - k) = B ^ m := by
              rw [← pow_add, Nat.add_sub_of_le hkm]
            calc ((8 : ℝ) ^ (r - 1) * ε ^ r * B ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
                    (ε * B ^ (m - k) / ((m - k + 1 : ℕ) : ℝ) ^ 2)
                = ((8 : ℝ) ^ (r - 1) * (ε ^ r * ε) * (B ^ k * B ^ (m - k))) *
                    ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((m - k + 1 : ℕ) : ℝ) ^ 2)) := by ring
              _ = ((8 : ℝ) ^ (r - 1) * ε ^ (r + 1) * B ^ m) *
                    ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * ((m - k + 1 : ℕ) : ℝ) ^ 2)) := by
                  rw [hBpow, ← pow_succ ε r]
        _ ≤ ((8 : ℝ) ^ (r - 1) * ε ^ (r + 1) * B ^ m) * (8 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
            gcongr; exact inv_sq_conv_sum_le m hm_ge2
        _ = (8 : ℝ) ^ r * ε ^ (r + 1) * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 := by
            have h8 : (8 : ℝ) ^ (r - 1) * 8 = (8 : ℝ) ^ r := by
              rw [← pow_succ, Nat.sub_add_cancel hr]
            calc ((8 : ℝ) ^ (r - 1) * ε ^ (r + 1) * B ^ m) * (8 / ((m + 1 : ℕ) : ℝ) ^ 2)
                = ((8 : ℝ) ^ (r - 1) * 8) * ε ^ (r + 1) * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
              _ = (8 : ℝ) ^ r * ε ^ (r + 1) * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 := by rw [h8]

/-- Linear perturbation of `H.eval` at a power series with zero constant term:
if `P.coeff 0 = 0` and `n ≥ 1`, then `(H.eval (P + C u * X^n)).coeff n = (H.eval P).coeff n + (H.coeff 1).coeff 0 * u`,
and for `k < n`, `(H.eval (P + C u * X^n)).coeff k = (H.eval P).coeff k`. -/
lemma poly_eval_add_C_X_pow_coeff {H : Polynomial (Polynomial ℂ)} {P : ℂ[X]}
    (hP0 : P.coeff 0 = 0) {n : ℕ} (hn : 1 ≤ n) (u : ℂ) :
    (H.eval (P + Polynomial.C u * Polynomial.X ^ n)).coeff n =
      (H.eval P).coeff n + (H.coeff 1).coeff 0 * u ∧
    ∀ k < n, (H.eval (P + Polynomial.C u * Polynomial.X ^ n)).coeff k = (H.eval P).coeff k := by
  have hX_dvd_P : Polynomial.X ∣ P := by
    rw [Polynomial.X_dvd_iff]; exact hP0
  have hpow_diff : ∀ j, 2 ≤ j →
      Polynomial.X ^ (n + 1) ∣ (P + Polynomial.C u * Polynomial.X ^ n) ^ j - P ^ j := by
    intro j hj
    rw [add_pow]
    have hsplit : ∑ m ∈ Finset.range (j + 1),
        P ^ m * (Polynomial.C u * Polynomial.X ^ n) ^ (j - m) * ((j.choose m : ℕ) : ℂ[X]) - P ^ j =
        ∑ m ∈ Finset.range j,
          P ^ m * (Polynomial.C u * Polynomial.X ^ n) ^ (j - m) * ((j.choose m : ℕ) : ℂ[X]) := by
      rw [Finset.sum_range_succ]; simp
    rw [hsplit]
    refine Finset.dvd_sum fun m hm => ?_
    have hmj : m < j := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      have hj2 : 2 ≤ j := hj
      have h2n : n + 1 ≤ n * j := by nlinarith
      rw [pow_zero, one_mul, mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X h2n) _) _
    · have hm1 : 1 ≤ m := by omega
      have hjm1 : 1 ≤ j - m := by omega
      have hPm : Polynomial.X ∣ P ^ m := dvd_trans hX_dvd_P (dvd_pow_self P (by omega))
      have hXn : Polynomial.X ^ n ∣ (Polynomial.C u * Polynomial.X ^ n) ^ (j - m) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by nlinarith)) _
      have hmul : Polynomial.X ^ (n + 1) ∣ P ^ m * (Polynomial.C u * Polynomial.X ^ n) ^ (j - m) := by
        rw [pow_succ, mul_comm (Polynomial.X ^ n)]
        exact mul_dvd_mul hPm hXn
      exact dvd_mul_of_dvd_left hmul _
  have hdiff_eval :
      Polynomial.X ^ (n + 1) ∣
        H.eval (P + Polynomial.C u * Polynomial.X ^ n) -
        (H.eval P + H.coeff 1 * (Polynomial.C u * Polynomial.X ^ n)) := by
    have hev1 : H.eval (P + Polynomial.C u * Polynomial.X ^ n) =
        ∑ j ∈ Finset.range (H.natDegree + 2),
          H.coeff j * (P + Polynomial.C u * Polynomial.X ^ n) ^ j :=
      Polynomial.eval_eq_sum_range' (p := H) (by omega) _
    have hev2 : H.eval P =
        ∑ j ∈ Finset.range (H.natDegree + 2), H.coeff j * P ^ j :=
      Polynomial.eval_eq_sum_range' (p := H) (by omega) _
    rw [hev1, hev2]
    have hsub : (∑ j ∈ Finset.range (H.natDegree + 2),
          H.coeff j * (P + Polynomial.C u * Polynomial.X ^ n) ^ j) -
        ((∑ j ∈ Finset.range (H.natDegree + 2), H.coeff j * P ^ j) +
          H.coeff 1 * (Polynomial.C u * Polynomial.X ^ n)) =
        ∑ j ∈ Finset.Ico 2 (H.natDegree + 2),
          H.coeff j * ((P + Polynomial.C u * Polynomial.X ^ n) ^ j - P ^ j) := by
      have hsplit : ∀ f : ℕ → ℂ[X],
          ∑ j ∈ Finset.range (H.natDegree + 2), f j =
          f 0 + f 1 + ∑ j ∈ Finset.Ico 2 (H.natDegree + 2), f j := by
        intro f
        have h1 : Finset.range (H.natDegree + 2) =
            insert 0 (insert 1 (Finset.Ico 2 (H.natDegree + 2))) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
      rw [hsplit, hsplit]
      simp only [pow_zero, pow_one, mul_one]
      have : ∑ j ∈ Finset.Ico 2 (H.natDegree + 2),
          H.coeff j * ((P + Polynomial.C u * Polynomial.X ^ n) ^ j - P ^ j) =
        (∑ j ∈ Finset.Ico 2 (H.natDegree + 2),
          H.coeff j * (P + Polynomial.C u * Polynomial.X ^ n) ^ j) -
        (∑ j ∈ Finset.Ico 2 (H.natDegree + 2), H.coeff j * P ^ j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this]; ring
    rw [hsub]
    refine Finset.dvd_sum fun j hj => ?_
    exact dvd_mul_of_dvd_right (hpow_diff j (Finset.mem_Ico.mp hj).1) _
  have hcoeff_eq : ∀ k ≤ n,
      (H.eval (P + Polynomial.C u * Polynomial.X ^ n)).coeff k =
      (H.eval P).coeff k + (H.coeff 1 * (Polynomial.C u * Polynomial.X ^ n)).coeff k := by
    intro k hk
    have h0 := (X_pow_dvd_iff_coeff_eq_zero.mp hdiff_eval) k (by omega)
    rw [Polynomial.coeff_sub, Polynomial.coeff_add] at h0
    exact eq_of_sub_eq_zero h0
  constructor
  · rw [hcoeff_eq n (le_refl n), mul_comm (Polynomial.C u), ← mul_assoc,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', if_pos (le_refl n), Nat.sub_self]
  · intro k hk
    rw [hcoeff_eq k (le_of_lt hk), mul_comm (Polynomial.C u), ← mul_assoc,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow', if_neg (not_le.mpr hk),
        zero_mul, add_zero]

/-- Explicit recursive Hensel truncated polynomial root at a simple root `(0, 0)` of `H(s, v) = 0`. -/
noncomputable def henselSimplePoly (H : Polynomial (Polynomial ℂ)) : ℕ → ℂ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let P := henselSimplePoly H (n + 1)
    P + Polynomial.C (-((H.eval P).coeff (n + 1)) / ((H.coeff 1).coeff 0)) * Polynomial.X ^ (n + 1)

lemma henselSimplePoly_coeff_ge (H : Polynomial (Polynomial ℂ)) :
    ∀ N k, N ≤ k → (henselSimplePoly H N).coeff k = 0 := by
  intro N
  induction N with
  | zero => intro k _; simp [henselSimplePoly]
  | succ m ih =>
    cases m with
    | zero => intro k _; simp [henselSimplePoly]
    | succ r =>
      intro k hk
      simp only [henselSimplePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
      rw [ih k (by omega), zero_add, ite_eq_right_iff]
      intro heq; omega

lemma henselSimplePoly_coeff_stable (H : Polynomial (Polynomial ℂ)) :
    ∀ N k, k < N → (henselSimplePoly H (N + 1)).coeff k = (henselSimplePoly H N).coeff k := by
  intro N k hk
  cases N with
  | zero => omega
  | succ m =>
    simp only [henselSimplePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right_iff.mpr (by omega), add_zero]

/-- Explicit recursive Hensel power-series root at a simple root `(0, 0)` of `H(s, v) = 0`. -/
noncomputable def henselSimpleCoeff (H : Polynomial (Polynomial ℂ)) (n : ℕ) : ℂ :=
  (henselSimplePoly H (n + 1)).coeff n

lemma henselSimpleCoeff_zero (H : Polynomial (Polynomial ℂ)) :
    henselSimpleCoeff H 0 = 0 := by
  simp [henselSimpleCoeff, henselSimplePoly]

lemma seqTrunc_henselSimpleCoeff (H : Polynomial (Polynomial ℂ)) (N : ℕ) :
    seqTrunc (henselSimpleCoeff H) N = henselSimplePoly H N := by
  induction N with
  | zero =>
    ext k; simp [seqTrunc_coeff, henselSimplePoly]
  | succ m ih =>
    ext k
    simp only [seqTrunc_coeff]
    by_cases hkm : k < m
    · rw [ite_eq_left_iff.mpr (fun _ => by omega)]
      rw [henselSimplePoly_coeff_stable H m k hkm]
      have := congr_arg (fun p => p.coeff k) ih
      simpa [seqTrunc_coeff, hkm] using this
    · by_cases hkeq : k = m
      · subst hkeq
        rw [ite_eq_left_iff.mpr (fun _ => by omega)]
        rfl
      · rw [ite_eq_right_iff.mpr (by omega), henselSimplePoly_coeff_ge H (m + 1) k (by omega)]

lemma henselSimpleCoeff_succ (H : Polynomial (Polynomial ℂ)) (n : ℕ) :
    henselSimpleCoeff H (n + 1) =
      -((H.eval (seqTrunc (henselSimpleCoeff H) (n + 1))).coeff (n + 1)) /
        ((H.coeff 1).coeff 0) := by
  rw [seqTrunc_henselSimpleCoeff]
  simp only [henselSimpleCoeff, henselSimplePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    ite_true]
  rw [henselSimplePoly_coeff_ge H (n + 1) (n + 1) (le_refl _), zero_add]

/-- **Simple-root formal series existence, uniqueness, and geometric coefficient bound**:
If `(H.coeff 0).coeff 0 = 0` and `(H.coeff 1).coeff 0 ≠ 0`, then `b = henselSimpleCoeff H`
satisfies `b 0 = 0`, `∀ M, X ^ M ∣ H.eval (seqTrunc b M)`, is unique among such sequences,
and obeys an explicit geometric bound `∃ ε > 0, ∃ B ≥ 1, ∀ n ≥ 1, ‖b n‖ ≤ ε * B^n / (n + 1)^2`. -/
theorem hensel_simple_root_convergent (H : Polynomial (Polynomial ℂ))
    (h00 : (H.coeff 0).coeff 0 = 0) (hc : (H.coeff 1).coeff 0 ≠ 0) :
    let b := henselSimpleCoeff H
    b 0 = 0 ∧
    (∀ M, Polynomial.X ^ M ∣ H.eval (seqTrunc b M)) ∧
    (∀ b' : ℕ → ℂ, b' 0 = 0 → (∀ M, Polynomial.X ^ M ∣ H.eval (seqTrunc b' M)) → b' = b) ∧
    ∃ (ε B : ℝ), 0 < ε ∧ 1 ≤ B ∧
      ∀ n, 1 ≤ n → ‖b n‖ ≤ ε * B ^ n / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  intro b
  have hb0 : b 0 = 0 := henselSimpleCoeff_zero H
  have hmod : ∀ M, Polynomial.X ^ M ∣ H.eval (seqTrunc b M) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [X_pow_dvd_iff_coeff_eq_zero]
      have hseq : seqTrunc b (m + 1) =
          seqTrunc b m + Polynomial.C (b m) * Polynomial.X ^ m := by
        ext k; simp only [seqTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> first | omega | simp_all
      cases m with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        have hst : seqTrunc b 1 = 0 := by
          ext j; simp only [seqTrunc_coeff, Polynomial.coeff_zero]
          split_ifs with h1
          · have : j = 0 := by omega
            subst this; exact hb0
          · rfl
        rw [hst, eval_zero_eq_coeff_zero]; exact h00
      | succ r =>
        have hP0 : (seqTrunc b (r + 1)).coeff 0 = 0 := by
          rw [seqTrunc_coeff, if_pos (by omega)]; exact hb0
        have hlin := poly_eval_add_C_X_pow_coeff (H := H) hP0 (by omega : 1 ≤ r + 1) (b (r + 1))
        intro k hk
        rw [hseq]
        by_cases hkr : k < r + 1
        · rw [hlin.2 k hkr]
          exact X_pow_dvd_iff_coeff_eq_zero.mp ih k hkr
        · have hkeq : k = r + 1 := by omega
          subst hkeq
          rw [hlin.1]
          have hb_eq : b (r + 1) =
              -((H.eval (seqTrunc b (r + 1))).coeff (r + 1)) / ((H.coeff 1).coeff 0) :=
            henselSimpleCoeff_succ H r
          rw [hb_eq]
          field_simp [hc]; ring
  have huniq : ∀ b' : ℕ → ℂ, b' 0 = 0 →
      (∀ M, Polynomial.X ^ M ∣ H.eval (seqTrunc b' M)) → b' = b := by
    intro b' hb'0 hmod'
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => rw [hb'0, hb0]
      | succ r =>
        have hPeq : seqTrunc b' (r + 1) = seqTrunc b (r + 1) := by
          ext k; simp only [seqTrunc_coeff]
          split_ifs with h1
          · exact ih k h1
          · rfl
        have hP0 : (seqTrunc b (r + 1)).coeff 0 = 0 := by
          rw [seqTrunc_coeff, if_pos (by omega)]; exact hb0
        have hseq' : seqTrunc b' (r + 2) =
            seqTrunc b (r + 1) + Polynomial.C (b' (r + 1)) * Polynomial.X ^ (r + 1) := by
          rw [← hPeq]
          ext k; simp only [seqTrunc_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
          split_ifs <;> first | omega | simp_all
        have h0 := X_pow_dvd_iff_coeff_eq_zero.mp (hmod' (r + 2)) (r + 1) (by omega)
        rw [hseq', (poly_eval_add_C_X_pow_coeff (H := H) hP0 (by omega) (b' (r + 1))).1] at h0
        have hb_eq := henselSimpleCoeff_succ H r
        have hcalc : (H.coeff 1).coeff 0 * b' (r + 1) = -(H.eval (seqTrunc b (r + 1))).coeff (r + 1) :=
          eq_neg_of_add_eq_zero_right h0
        calc b' (r + 1)
            = ((H.coeff 1).coeff 0 * b' (r + 1)) / (H.coeff 1).coeff 0 := by field_simp [hc]
          _ = -((H.eval (seqTrunc b (r + 1))).coeff (r + 1)) / (H.coeff 1).coeff 0 := by rw [hcalc]
          _ = b (r + 1) := hb_eq.symm
  -- Geometric bound via Cauchy majorant `‖b n‖ ≤ ε * B^n / (n + 1)^2`
  set D_y := H.natDegree
  set D_s := (Finset.range (D_y + 1)).sup (fun j => (H.coeff j).natDegree)
  have hdeg_s : ∀ j, (H.coeff j).natDegree ≤ D_s := by
    intro j
    by_cases hj : j ≤ D_y
    · exact Finset.le_sup (f := fun j => (H.coeff j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le (by assumption)))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  obtain ⟨M_H, hM_H_def⟩ : ∃ M_H : ℝ,
      M_H = 1 + ∑ j ∈ Finset.range (D_y + 1), ∑ l ∈ Finset.range (D_s + 1), ‖(H.coeff j).coeff l‖ := ⟨_, rfl⟩
  have hM_H_ge1 : 1 ≤ M_H := by
    rw [hM_H_def]
    have : 0 ≤ ∑ j ∈ Finset.range (D_y + 1), ∑ l ∈ Finset.range (D_s + 1), ‖(H.coeff j).coeff l‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    linarith
  have hcoeff_H : ∀ j l, ‖(H.coeff j).coeff l‖ ≤ M_H := by
    rw [hM_H_def]
    intro j l
    by_cases hj : j ≤ D_y
    · by_cases hl : l ≤ D_s
      · have h1 : ‖(H.coeff j).coeff l‖ ≤
            ∑ l' ∈ Finset.range (D_s + 1), ‖(H.coeff j).coeff l'‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (by assumption)))
        have h2 : ∑ l' ∈ Finset.range (D_s + 1), ‖(H.coeff j).coeff l'‖ ≤
            ∑ j' ∈ Finset.range (D_y + 1), ∑ l' ∈ Finset.range (D_s + 1), ‖(H.coeff j').coeff l'‖ :=
          Finset.single_le_sum (f := fun j' => ∑ l' ∈ Finset.range (D_s + 1), ‖(H.coeff j').coeff l'‖)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        linarith
      · have hlt : (H.coeff j).natDegree < l := lt_of_le_of_lt (hdeg_s j) (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, norm_zero]; linarith
    · have hlt : H.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero, norm_zero]; linarith
  set cinv : ℝ := ‖(H.coeff 1).coeff 0‖⁻¹
  have hcinv_pos : 0 < cinv := inv_pos.mpr (norm_pos_iff.mpr hc)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 1 / (32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1)) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hε_eq : 32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1) * ε = 1 := by
    rw [hε_def]; field_simp
  have h8ε_le : 8 * ε ≤ 1 := by
    have hD1 : (1 : ℝ) ≤ ((D_y + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_y
    have hdenom : 8 ≤ 32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1) := by
      have hc1 : (1 : ℝ) ≤ cinv + 1 := by linarith
      calc (8 : ℝ) ≤ 32 * 1 * 1 * 1 := by norm_num
        _ ≤ 32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1) := by gcongr
    rw [hε_def, show 8 * (1 / (32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1))) =
      8 / (32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1)) by ring]
    rw [div_le_one (by positivity)]; exact hdenom
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ,
      B = max 1 (4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H / ε) := ⟨_, rfl⟩
  have hB_ge1 : 1 ≤ B := by rw [hB_def]; exact le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hB_big : 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H / ε ≤ B := by
    rw [hB_def]; exact le_max_right _ _
  have hbound : ∀ n, 1 ≤ n → ‖b n‖ ≤ ε * B ^ n / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1
      cases n with
      | zero => omega
      | succ r =>
        set m := r + 1
        have hm1 : 1 ≤ m := by omega
        set P := seqTrunc b m
        have hP0 : P.coeff 0 = 0 := by rw [seqTrunc_coeff, if_pos (by omega)]; exact hb0
        have hP_le : ∀ k, 1 ≤ k → k ≤ m → ‖P.coeff k‖ ≤ ε * B ^ k / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          intro k hk1 hkm
          rw [seqTrunc_coeff]
          split_ifs with h1
          · exact ih k h1 hk1
          · rw [norm_zero]; positivity
        have hb_eq : b m = -((H.eval P).coeff m) / ((H.coeff 1).coeff 0) :=
          henselSimpleCoeff_succ H r
        have hnorm_b : ‖b m‖ = cinv * ‖(H.eval P).coeff m‖ := by
          rw [hb_eq, norm_div, norm_neg, div_eq_inv_mul]
        rw [hnorm_b]
        have hev : (H.eval P).coeff m =
            ∑ j ∈ Finset.range (D_y + 1), (H.coeff j * P ^ j).coeff m := by
          rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
        rw [hev]
        have h_term_nn : 0 ≤ ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 :=
          div_nonneg (mul_nonneg (le_of_lt hε_pos) (pow_nonneg (le_of_lt hB_pos) m)) (sq_nonneg _)
        have hDy_pos : (0 : ℝ) < ((D_y + 1 : ℕ) : ℝ) := by positivity
        have hDs_pos : (0 : ℝ) < ((D_s + 1 : ℕ) : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        -- Bound each `j`-term in `Finset.range (D_y + 1)`
        have hj_bound : ∀ j ∈ Finset.range (D_y + 1),
            cinv * ‖(H.coeff j * P ^ j).coeff m‖ ≤
              (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ) := by
          intro j _

          have hB_mul : 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H ≤ ε * B := by
            exact (div_le_iff₀ hε_pos).mp hB_big |> fun h => by linarith
          by_cases hj0 : j = 0
          · subst hj0
            rw [pow_zero, mul_one]
            by_cases hmD : m ≤ D_s
            · have hm_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((D_s + 1 : ℕ) : ℝ) ^ 3 := by
                have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((D_s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmD
                have h2 : (1 : ℝ) ≤ ((D_s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_s
                calc ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((D_s + 1 : ℕ) : ℝ) ^ 2 := by gcongr
                  _ = ((D_s + 1 : ℕ) : ℝ) ^ 2 * 1 := (mul_one _).symm
                  _ ≤ ((D_s + 1 : ℕ) : ℝ) ^ 2 * ((D_s + 1 : ℕ) : ℝ) := by gcongr
                  _ = ((D_s + 1 : ℕ) : ℝ) ^ 3 := by ring
              have hBm : B ≤ B ^ m := by
                calc B = B ^ 1 := (pow_one B).symm
                  _ ≤ B ^ m := pow_le_pow_right₀ hB_ge1 hm1
              have h1 : cinv * ‖(H.coeff 0).coeff m‖ ≤ (cinv + 1) * M_H := by
                have := hcoeff_H 0 m
                have hc_le : cinv ≤ cinv + 1 := by linarith
                exact mul_le_mul hc_le this (norm_nonneg _) (by positivity)
              have hkey : cinv * ‖(H.coeff 0).coeff m‖ * ((D_y + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ε * B ^ m := by
                calc cinv * ‖(H.coeff 0).coeff m‖ * ((D_y + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2
                    ≤ (cinv + 1) * M_H * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 := by
                      refine mul_le_mul
                        (mul_le_mul_of_nonneg_right h1 (le_of_lt hDy_pos))
                        hm_le (sq_nonneg _)
                        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hDy_pos))
                  _ ≤ 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H := by
                      have : (0 : ℝ) ≤ (cinv + 1) * M_H * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 :=
                        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hDy_pos))
                          (pow_nonneg (le_of_lt hDs_pos) 3)
                      linarith
                  _ ≤ ε * B := hB_mul
                  _ ≤ ε * B ^ m := mul_le_mul_of_nonneg_left hBm (le_of_lt hε_pos)
              rw [le_div_iff₀ hDy_pos, le_div_iff₀ (sq_pos_of_pos hm1_pos)]
              exact hkey
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_s 0) (by omega)),
                  norm_zero, mul_zero]
              positivity
          · have hj1 : 1 ≤ j := by omega
            have hPj := poly_pow_inv_sq_coeff_bound (le_of_lt hε_pos) (le_of_lt hB_pos) hP0 hP_le j hj1
            rw [Polynomial.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (H.coeff j).coeff a * (P ^ j).coeff b) m]
            -- Split off `i = 0` from `1 ≤ i ≤ m`
            have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero]
            -- Bound `i = 0` term and `i ≥ 1` sum separately
            have h_i0 : cinv * ‖(H.coeff j).coeff 0 * (P ^ j).coeff m‖ ≤
                (1 / 2) * ((ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ)) := by
              by_cases hj1eq : j = 1
              · subst hj1eq
                rw [pow_one, seqTrunc_coeff, if_neg (lt_irrefl m), mul_zero, norm_zero, mul_zero]
                positivity
              · have hj2 : 2 ≤ j := by omega
                rw [norm_mul]
                have h8ε_pow : (8 : ℝ) ^ (j - 1) * ε ^ (j - 1) ≤ 8 * ε := by
                  have : (8 : ℝ) ^ (j - 1) * ε ^ (j - 1) = (8 * ε) ^ (j - 1) := by rw [mul_pow]
                  rw [this]
                  calc (8 * ε) ^ (j - 1) ≤ (8 * ε) ^ 1 :=
                        pow_le_pow_of_le_one (by positivity) h8ε_le (by omega)
                    _ = 8 * ε := pow_one _
                have h8ε_small : cinv * M_H * (8 * ε) ≤ 1 / (2 * ((D_y + 1 : ℕ) : ℝ)) := by

                  have hle1 : cinv * M_H * (8 * ε) * (2 * ((D_y + 1 : ℕ) : ℝ)) ≤
                      32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1) * ε := by
                    calc cinv * M_H * (8 * ε) * (2 * ((D_y + 1 : ℕ) : ℝ))
                        = 16 * ((D_y + 1 : ℕ) : ℝ) * M_H * cinv * ε := by ring
                      _ ≤ 32 * ((D_y + 1 : ℕ) : ℝ) * M_H * (cinv + 1) * ε := by
                          gcongr; norm_num; linarith
                  rw [le_div_iff₀ (by positivity)]
                  linarith
                calc cinv * (‖(H.coeff j).coeff 0‖ * ‖(P ^ j).coeff m‖)
                    ≤ cinv * (M_H * ((8 : ℝ) ^ (j - 1) * ε ^ j * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2)) := by
                      gcongr
                      · exact hcoeff_H j 0
                      · exact hPj.2 m hm1 (le_refl m)
                  _ = (cinv * M_H * ((8 : ℝ) ^ (j - 1) * ε ^ (j - 1))) *
                        (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := by
                      have hεj : ε ^ j = ε ^ (j - 1) * ε := by
                        rw [← pow_succ, Nat.sub_add_cancel hj1]
                      rw [hεj]; ring
                  _ ≤ (cinv * M_H * (8 * ε)) * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h8ε_pow (mul_nonneg (le_of_lt hcinv_pos) (by linarith)))
                        h_term_nn
                  _ ≤ (1 / (2 * ((D_y + 1 : ℕ) : ℝ))) * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_right h8ε_small h_term_nn
                  _ = (1 / 2) * ((ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ)) := by
                      ring
            have h_ige1 : cinv * ‖∑ i ∈ Finset.Ico 1 (m + 1), (H.coeff j).coeff i * (P ^ j).coeff (m - i)‖ ≤
                (1 / 2) * ((ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ)) := by
              have hterm : ∀ i ∈ Finset.Ico 1 (m + 1),
                  ‖(H.coeff j).coeff i * (P ^ j).coeff (m - i)‖ ≤
                  if i ≤ D_s then
                    M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B
                  else 0 := by
                intro i hi
                have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
                have him : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
                split_ifs with hiD
                · by_cases him_eq : i = m
                  · subst him_eq
                    rw [Nat.sub_self, hPj.1, mul_zero, norm_zero]
                    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) h_term_nn)
                      (le_of_lt hB_pos)
                  · have hmi1 : 1 ≤ m - i := by omega
                    have hmi_le : m - i ≤ m := by omega
                    rw [norm_mul]
                    have h8ε_pow : (8 : ℝ) ^ (j - 1) * ε ^ (j - 1) ≤ 1 := by
                      rw [← mul_pow]
                      exact pow_le_one₀ (by positivity) h8ε_le
                    have hBi : B ^ (m - i) ≤ B ^ m / B := by
                      rw [le_div_iff₀ hB_pos, ← pow_succ]
                      exact pow_le_pow_right₀ hB_ge1 (by omega)
                    have hsq_le : ((m + 1 : ℕ) : ℝ) ≤ ((D_s + 1 : ℕ) : ℝ) * ((m - i + 1 : ℕ) : ℝ) := by
                      have hnat : m + 1 ≤ (D_s + 1) * (m - i + 1) := by
                        have h1 : m + 1 ≤ (i + 1) * (m - i + 1) := by
                          have heq : i + (m - i) = m := Nat.add_sub_of_le him
                          nlinarith
                        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hiD))
                      exact_mod_cast hnat
                    have hinv_le : (1 : ℝ) / ((m - i + 1 : ℕ) : ℝ) ^ 2 ≤
                        ((D_s + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
                      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
                      calc ((m + 1 : ℕ) : ℝ) ^ 2
                          ≤ (((D_s + 1 : ℕ) : ℝ) * ((m - i + 1 : ℕ) : ℝ)) ^ 2 := by gcongr
                        _ = ((D_s + 1 : ℕ) : ℝ) ^ 2 * ((m - i + 1 : ℕ) : ℝ) ^ 2 := by ring
                    calc ‖(H.coeff j).coeff i‖ * ‖(P ^ j).coeff (m - i)‖
                        ≤ M_H * ((8 : ℝ) ^ (j - 1) * ε ^ j * B ^ (m - i) / ((m - i + 1 : ℕ) : ℝ) ^ 2) := by
                          gcongr
                          · exact hcoeff_H j i
                          · exact hPj.2 (m - i) hmi1 hmi_le
                      _ = M_H * ((8 : ℝ) ^ (j - 1) * ε ^ (j - 1)) * (ε * B ^ (m - i)) *
                            (1 / ((m - i + 1 : ℕ) : ℝ) ^ 2) := by
                          have hεj : ε ^ j = ε ^ (j - 1) * ε := by
                            rw [← pow_succ, Nat.sub_add_cancel hj1]
                          rw [hεj]; ring
                      _ ≤ M_H * 1 * (ε * (B ^ m / B)) *
                            (((D_s + 1 : ℕ) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
                          refine mul_le_mul
                            (mul_le_mul
                              (mul_le_mul_of_nonneg_left h8ε_pow (by linarith))
                              (mul_le_mul_of_nonneg_left hBi (le_of_lt hε_pos))
                              (mul_nonneg (le_of_lt hε_pos) (pow_nonneg (le_of_lt hB_pos) _))
                              (by linarith))
                            hinv_le
                            (div_nonneg zero_le_one (sq_nonneg _))
                            (mul_nonneg (by linarith) (mul_nonneg (le_of_lt hε_pos)
                              (div_nonneg (pow_nonneg (le_of_lt hB_pos) _) (le_of_lt hB_pos))))
                      _ = M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B := by
                          ring
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg_s j) (by omega)),
                      zero_mul, norm_zero]
              have hsum_le : ‖∑ i ∈ Finset.Ico 1 (m + 1), (H.coeff j).coeff i * (P ^ j).coeff (m - i)‖ ≤
                  ((D_s + 1 : ℕ) : ℝ) *
                    (M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B) := by
                calc ‖∑ i ∈ Finset.Ico 1 (m + 1), (H.coeff j).coeff i * (P ^ j).coeff (m - i)‖
                    ≤ ∑ i ∈ Finset.Ico 1 (m + 1), ‖(H.coeff j).coeff i * (P ^ j).coeff (m - i)‖ :=
                      norm_sum_le _ _
                  _ ≤ ∑ i ∈ Finset.Ico 1 (m + 1),
                        if i ≤ D_s then
                          M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B
                        else 0 := Finset.sum_le_sum hterm
                  _ ≤ ∑ _i ∈ Finset.range (D_s + 1),
                        (M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B) := by
                      rw [← Finset.sum_filter]
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) h_term_nn)
                          (le_of_lt hB_pos))
                      intro i hi
                      have := (Finset.mem_filter.mp hi).2
                      exact Finset.mem_range.mpr (by omega)
                  _ = ((D_s + 1 : ℕ) : ℝ) *
                        (M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B) := by
                      simp
              have hcoef : cinv * ((D_s + 1 : ℕ) : ℝ) * M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 / B ≤
                  1 / (2 * ((D_y + 1 : ℕ) : ℝ)) := by
                have hε_le1 : ε ≤ 1 := by linarith
                have hkey : cinv * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H * (2 * ((D_y + 1 : ℕ) : ℝ)) ≤ B := by
                  have h4 : 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H ≤ B := by
                    calc 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H
                        ≤ ε * B := hB_mul
                      _ ≤ 1 * B := by gcongr
                      _ = B := one_mul B
                  calc cinv * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H * (2 * ((D_y + 1 : ℕ) : ℝ))
                      = 2 * cinv * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H := by ring
                    _ ≤ 4 * (cinv + 1) * ((D_y + 1 : ℕ) : ℝ) * ((D_s + 1 : ℕ) : ℝ) ^ 3 * M_H := by
                        gcongr; norm_num; linarith
                    _ ≤ B := h4
                rw [div_le_div_iff₀ hB_pos (by positivity)]
                linarith
              calc cinv * ‖∑ i ∈ Finset.Ico 1 (m + 1), (H.coeff j).coeff i * (P ^ j).coeff (m - i)‖
                  ≤ cinv * (((D_s + 1 : ℕ) : ℝ) *
                      (M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / B)) := by
                    gcongr
                _ = (cinv * ((D_s + 1 : ℕ) : ℝ) * M_H * ((D_s + 1 : ℕ) : ℝ) ^ 2 / B) *
                      (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
                _ ≤ (1 / (2 * ((D_y + 1 : ℕ) : ℝ))) * (ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_right hcoef h_term_nn
                _ = (1 / 2) * ((ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ)) := by
                    ring
            have htri := norm_add_le ((H.coeff j).coeff 0 * (P ^ j).coeff m)
              (∑ i ∈ Finset.Ico 1 (m + 1), (H.coeff j).coeff i * (P ^ j).coeff (m - i))
            nlinarith
        calc cinv * ‖∑ j ∈ Finset.range (D_y + 1), (H.coeff j * P ^ j).coeff m‖
            ≤ cinv * ∑ j ∈ Finset.range (D_y + 1), ‖(H.coeff j * P ^ j).coeff m‖ := by
              gcongr; exact norm_sum_le _ _
          _ = ∑ j ∈ Finset.range (D_y + 1), cinv * ‖(H.coeff j * P ^ j).coeff m‖ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _j ∈ Finset.range (D_y + 1),
                ((ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2) / ((D_y + 1 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hj_bound
          _ = ε * B ^ m / ((m + 1 : ℕ) : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_div_cancel₀ _ (ne_of_gt hDy_pos)]
  exact ⟨hb0, hmod, huniq, ε, B, hε_pos, hB_ge1, hbound⟩

end HenselConvergence

/-- **Polynomial division by `X ^ k` on coefficients** (`shiftDivX k p`):
extracts the quotient `(p / X^k)` via `p.coeff (i + k)`. -/
noncomputable def polyDivXPow {K : Type*} [Semiring K] (k : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff (i + k)) * Polynomial.X ^ i

lemma polyDivXPow_coeff {K : Type*} [Semiring K] (k : ℕ) (p : K[X]) (i : ℕ) :
    (polyDivXPow k p).coeff i = p.coeff (i + k) := by
  unfold polyDivXPow
  rw [Polynomial.finsetSum_coeff]
  by_cases hi : i < p.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hbi]
    · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
  · have hsum0 : ∑ b ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff (b + k)) * Polynomial.X ^ b).coeff i = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hbi]
    rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma X_pow_mul_polyDivXPow {K : Type*} [CommRing K] {k : ℕ} {p : K[X]}
    (hdvd : Polynomial.X ^ k ∣ p) :
    Polynomial.X ^ k * polyDivXPow k p = p := by
  ext n
  rw [mul_comm, Polynomial.coeff_mul_X_pow']
  by_cases hkn : k ≤ n
  · simp [hkn, polyDivXPow_coeff, Nat.sub_add_cancel hkn]
  · simp [hkn]
    exact (X_pow_dvd_iff_coeff_eq_zero.mp hdvd n (by omega)).symm

/-- **Taylor expansion of a polynomial `G : K[X][X]` at `p + t * Y`**:
`G.comp (C p + C t * X)` satisfies `(G.comp (C p + C t * X)).eval v = G.eval (p + t * v)`,
and its `j`-th coefficient is divisible by `t ^ j` (with `j = 0` equal to `G.eval p`
and `j = 1` equal to `t * G.derivative.eval p`). -/
lemma poly_comp_linear_coeffs {K : Type*} [CommRing K] (G : Polynomial (Polynomial K))
    (p t : K[X]) :
    let H := G.comp (Polynomial.C p + Polynomial.C t * Polynomial.X)
    (∀ v : K[X], H.eval v = G.eval (p + t * v)) ∧
    H.coeff 0 = G.eval p ∧
    H.coeff 1 = t * G.derivative.eval p ∧
    ∀ j, t ^ j ∣ H.coeff j := by
  intro H
  have hev : ∀ v : K[X], H.eval v = G.eval (p + t * v) := by
    intro v; simp [H, Polynomial.eval_comp]
  have hH0 : H.coeff 0 = G.eval p := by
    rw [← eval_zero_eq_coeff_zero, hev 0, mul_zero, add_zero]
  have hH1 : H.coeff 1 = t * G.derivative.eval p := by
    have hderiv : H.derivative = Polynomial.C t * G.derivative.comp (Polynomial.C p + Polynomial.C t * Polynomial.X) := by
      dsimp only [H]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C,
          zero_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_X, mul_one, mul_comm]
    have h1 : H.coeff 1 = (H.derivative).eval 0 := by
      rw [eval_zero_eq_coeff_zero, Polynomial.coeff_derivative]; simp
    rw [h1, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
    simp
  have hHdvd : ∀ j, t ^ j ∣ H.coeff j := by
    intro j
    have hH_sum : H = ∑ k ∈ Finset.range (G.natDegree + 1),
        Polynomial.C (G.coeff k) * (Polynomial.C p + Polynomial.C t * Polynomial.X) ^ k := by
      dsimp only [H]
      conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
      rw [finsetSum_comp]
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hH_sum, Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun k _ => ?_
    rw [Polynomial.coeff_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    rw [add_pow, Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m _ => ?_
    have hterm : Polynomial.C p ^ m * (Polynomial.C t * Polynomial.X) ^ (k - m) *
        ((k.choose m : ℕ) : Polynomial (Polynomial K)) =
        Polynomial.C (p ^ m * t ^ (k - m) * ((k.choose m : ℕ) : K[X])) * Polynomial.X ^ (k - m) := by
      rw [← Polynomial.C_pow, mul_pow, ← Polynomial.C_pow,
          ← Polynomial.C_eq_natCast, Polynomial.C_mul, Polynomial.C_mul,
          ← Polynomial.C_eq_natCast]
      rw [← mul_assoc (Polynomial.C (p ^ m)),
          mul_assoc (Polynomial.C (p ^ m) * Polynomial.C (t ^ (k - m))),
          mul_comm (Polynomial.X ^ (k - m)), ← mul_assoc]
    rw [hterm, Polynomial.coeff_C_mul_X_pow]
    by_cases hkm : j = k - m
    · simp only [hkm, ↓reduceIte]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
    · simp only [hkm, ↓reduceIte]
      exact dvd_zero _
  exact ⟨hev, hH0, hH1, hHdvd⟩

/-- **General Positive Radius of Convergence for Formal Branches**:
If `G : ℂ[X][X]` has `Y`-degree `d ≥ 1` (`G.natDegree ≤ d`), nonzero `Y`-discriminant
`R := G.resultant G.derivative d (d - 1) ≠ 0`, and `a : ℕ → ℂ` is a formal power-series root
(`∀ M, X^M ∣ G.eval (seqTrunc a M)`), then `a` has a positive radius of convergence:
`∃ r₀ > 0, ∃ C > 0, ∀ n, ‖a n‖ * r₀ ^ n ≤ C`. -/
theorem hensel_general_positive_radius {d : ℕ} (hd : 1 ≤ d)
    (G : Polynomial (Polynomial ℂ)) (hdeg : G.natDegree ≤ d)
    (hR : G.resultant G.derivative d (d - 1) ≠ 0)
    (a : ℕ → ℂ) (hroot : ∀ M, Polynomial.X ^ M ∣ G.eval (seqTrunc a M)) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ n, ‖a n‖ * r₀ ^ n ≤ C := by
  set R : ℂ[X] := G.resultant G.derivative d (d - 1)
  have hdeg' : G.derivative.natDegree ≤ d - 1 := by
    by_cases hG0 : G.natDegree = 0
    · rw [Polynomial.derivative_eq_zero.mpr hG0]; simp
    · exact le_trans (Polynomial.natDegree_derivative_le G) (by omega)
  obtain ⟨P, Q, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G G.derivative hdeg hdeg' (Or.inl (by omega))
  -- Find minimal `ν₀` with `R.coeff ν₀ ≠ 0`
  have hR_ex : ∃ k, R.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (Polynomial.ext (fun k => by simpa using h k))
  let ν₀ := Nat.find hR_ex
  have hR_ν₀ : R.coeff ν₀ ≠ 0 := Nat.find_spec hR_ex
  -- `G.derivative.eval (seqTrunc a (ν₀ + 1))` cannot be divisible by `X ^ (ν₀ + 1)`
  have hGd_ne : ∃ k ≤ ν₀, (G.derivative.eval (seqTrunc a (ν₀ + 1))).coeff k ≠ 0 := by
    by_contra h
    push Not at h
    have hdvd_Gd : Polynomial.X ^ (ν₀ + 1) ∣ G.derivative.eval (seqTrunc a (ν₀ + 1)) := by
      rw [X_pow_dvd_iff_coeff_eq_zero]
      intro k hk; exact h k (by omega)
    have hev_bez : G.eval (seqTrunc a (ν₀ + 1)) * P.eval (seqTrunc a (ν₀ + 1)) +
        G.derivative.eval (seqTrunc a (ν₀ + 1)) * Q.eval (seqTrunc a (ν₀ + 1)) = R := by
      have := congr_arg (Polynomial.eval (seqTrunc a (ν₀ + 1))) hbez
      simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using this
    have hdvd_R : Polynomial.X ^ (ν₀ + 1) ∣ R := by
      rw [← hev_bez]
      exact dvd_add (dvd_mul_of_dvd_left (hroot (ν₀ + 1)) _) (dvd_mul_of_dvd_left hdvd_Gd _)
    exact hR_ν₀ (X_pow_dvd_iff_coeff_eq_zero.mp hdvd_R ν₀ (by omega))
  have hGd_ex : ∃ k, (G.derivative.eval (seqTrunc a (ν₀ + 1))).coeff k ≠ 0 := by
    obtain ⟨k, _, hk⟩ := hGd_ne; exact ⟨k, hk⟩
  let ν := Nat.find hGd_ex
  have hν_spec : (G.derivative.eval (seqTrunc a (ν₀ + 1))).coeff ν ≠ 0 := Nat.find_spec hGd_ex
  have hν_le : ν ≤ ν₀ := by
    obtain ⟨k, hk_le, hk⟩ := hGd_ne
    exact le_trans (Nat.find_min' hGd_ex hk) hk_le
  have hν_min : ∀ k < ν, (G.derivative.eval (seqTrunc a (ν₀ + 1))).coeff k = 0 := by
    intro k hk; by_contra h; exact Nat.find_min hGd_ex hk h
  -- Truncate through degree N = 2ν + 1 and shift the remaining tail so that its constant term
  -- is zero.
  set N := 2 * ν + 1
  set p_full := seqTrunc a (N + 1)
  have hp_Gd_agree : ∀ k ≤ ν,
      (G.derivative.eval p_full).coeff k = (G.derivative.eval (seqTrunc a (ν₀ + 1))).coeff k := by
    intro k hk
    have hdiff_p : Polynomial.X ^ (ν + 1) ∣ p_full - seqTrunc a (ν₀ + 1) := by
      rw [X_pow_dvd_iff_coeff_eq_zero]
      intro j hj
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
          ite_eq_left_iff.mpr (fun _ => by omega), ite_eq_left_iff.mpr (fun _ => by omega), sub_self]
    have hdiff_ev : Polynomial.X ^ (ν + 1) ∣ G.derivative.eval p_full - G.derivative.eval (seqTrunc a (ν₀ + 1)) := by
      have := Polynomial.sub_dvd_eval_sub p_full (seqTrunc a (ν₀ + 1)) G.derivative
      exact dvd_trans hdiff_p this
    exact eq_of_sub_eq_zero (by simpa [Polynomial.coeff_sub] using X_pow_dvd_iff_coeff_eq_zero.mp hdiff_ev k (by omega))
  have hGd_p_dvd : Polynomial.X ^ ν ∣ G.derivative.eval p_full := by
    rw [X_pow_dvd_iff_coeff_eq_zero]
    intro k hk; rw [hp_Gd_agree k (by omega)]; exact hν_min k hk
  have hGd_p_ne : (G.derivative.eval p_full).coeff ν ≠ 0 := by
    rw [hp_Gd_agree ν (le_refl ν)]; exact hν_spec
  -- Define shifted polynomial `H_raw = G.comp (C p_full + C (X^N) * X)`
  set H_raw := G.comp (Polynomial.C p_full + Polynomial.C (Polynomial.X ^ N) * Polynomial.X)
  have hH_raw := poly_comp_linear_coeffs G p_full (Polynomial.X ^ N)
  -- Define `b' k := if k = 0 then 0 else a (N + k)`
  let b' : ℕ → ℂ := fun k => if k = 0 then 0 else a (N + k)
  have hb'0 : b' 0 = 0 := rfl
  have hseq_shift : ∀ M, 1 ≤ M → p_full + Polynomial.X ^ N * seqTrunc b' M = seqTrunc a (N + M) := by
    intro M hM
    ext k
    simp only [Polynomial.coeff_add, mul_comm (Polynomial.X ^ N), Polynomial.coeff_mul_X_pow',
      seqTrunc_coeff, p_full]
    by_cases hkN : k < N
    · have h1 : k < N + 1 := by omega
      have h2 : ¬ N ≤ k := by omega
      have h3 : k < N + M := by omega
      simp [h1, h2, h3]
    · by_cases hkNeq : k = N
      · subst hkNeq
        have h1 : N < N + 1 := by omega
        have h2 : N < N + M := by omega
        simp [h1, h2, hb'0, hM]
      · have h1 : ¬ k < N + 1 := by omega
        have h2 : N ≤ k := by omega
        have h3 : k - N ≠ 0 := by omega
        by_cases hkM : k < N + M
        · have h4 : k - N < M := by omega
          simp [h1, h2, h3, hkM, h4, b', Nat.add_sub_of_le h2]
        · have h4 : ¬ k - N < M := by omega
          simp [h1, h2, hkM, h4]
  -- Every coefficient `H_raw.coeff j` is divisible by `X ^ (3 * ν + 1)`.
  have hH_raw_dvd_coeff : ∀ j, Polynomial.X ^ (3 * ν + 1) ∣ H_raw.coeff j := by
    intro j
    cases j with
    | zero =>
      -- `H_raw.coeff 0 = G.eval p_full`, and `X^(3ν+2) ∣ G.eval (p_full + X^N * seqTrunc b' (ν + 2))`
      rw [hH_raw.2.1]
      have hroot_big := hroot (N + (ν + 2))
      rw [← hseq_shift (ν + 2) (by omega), ← hH_raw.1] at hroot_big
      have hX_dvd_b' : Polynomial.X ∣ seqTrunc b' (ν + 2) := by
        rw [Polynomial.X_dvd_iff, seqTrunc_coeff, ite_eq_left_iff.mpr (fun _ => by omega)]; exact hb'0
      -- `H_raw.eval (seqTrunc b' (ν+2)) - H_raw.coeff 0` is divisible by `X^(3*ν + 2)`.
      have htail_dvd : Polynomial.X ^ (3 * ν + 2) ∣
          H_raw.eval (seqTrunc b' (ν + 2)) - H_raw.coeff 0 := by
        rw [Polynomial.eval_eq_sum_range' (p := H_raw) (by omega : H_raw.natDegree < H_raw.natDegree + 1)]
        have hsplit : (∑ j ∈ Finset.range (H_raw.natDegree + 1),
            H_raw.coeff j * (seqTrunc b' (ν + 2)) ^ j) - H_raw.coeff 0 =
            ∑ j ∈ Finset.Ico 1 (H_raw.natDegree + 1),
              H_raw.coeff j * (seqTrunc b' (ν + 2)) ^ j := by
          have hr : Finset.range (H_raw.natDegree + 1) = insert 0 (Finset.Ico 1 (H_raw.natDegree + 1)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hr, Finset.sum_insert (by simp), pow_zero, mul_one, add_sub_cancel_left]
        rw [hsplit]
        refine Finset.dvd_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        by_cases hk1eq : k = 1
        · subst hk1eq
          rw [pow_one, hH_raw.2.2.1]
          have h1 : Polynomial.X ^ (3 * ν + 1) ∣ Polynomial.X ^ N * G.derivative.eval p_full := by
            rw [show 3 * ν + 1 = N + ν by omega, pow_add]
            exact mul_dvd_mul_left _ hGd_p_dvd
          rw [show 3 * ν + 2 = (3 * ν + 1) + 1 by omega, pow_succ]
          exact mul_dvd_mul h1 hX_dvd_b'
        · have hk2 : 2 ≤ k := by omega
          have h1 : Polynomial.X ^ (N * k) ∣ H_raw.coeff k := by
            rw [pow_mul]; exact hH_raw.2.2.2 k
          have hle : 3 * ν + 2 ≤ N * k := by dsimp only [N]; nlinarith
          exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow Polynomial.X hle) h1) _
      have hroot_32 : Polynomial.X ^ (3 * ν + 2) ∣ H_raw.eval (seqTrunc b' (ν + 2)) :=
        dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hroot_big
      have h0_32 : Polynomial.X ^ (3 * ν + 2) ∣ H_raw.coeff 0 := by
        have := dvd_sub hroot_32 htail_dvd
        simpa using this
      rw [← hH_raw.2.1]
      exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) h0_32
    | succ r =>
      cases r with
      | zero =>
        rw [hH_raw.2.2.1, show 3 * ν + 1 = N + ν by omega, pow_add]
        exact mul_dvd_mul_left _ hGd_p_dvd
      | succ s =>
        have h1 : Polynomial.X ^ (N * (s + 2)) ∣ H_raw.coeff (s + 2) := by
          rw [pow_mul]; exact hH_raw.2.2.2 (s + 2)
        have hle : 3 * ν + 1 ≤ N * (s + 2) := by dsimp only [N]; nlinarith
        exact dvd_trans (pow_dvd_pow Polynomial.X hle) h1
  -- Define `H := ∑ j ∈ range (H_raw.natDegree + 1), C (polyDivXPow (3 * ν + 1) (H_raw.coeff j)) * X^j`
  let H : Polynomial (Polynomial ℂ) :=
    ∑ j ∈ Finset.range (H_raw.natDegree + 1),
      Polynomial.C (polyDivXPow (3 * ν + 1) (H_raw.coeff j)) * Polynomial.X ^ j
  have hH_coeff : ∀ j, H.coeff j = polyDivXPow (3 * ν + 1) (H_raw.coeff j) := by
    intro j
    dsimp only [H]
    rw [Polynomial.finsetSum_coeff]
    by_cases hj : j < H_raw.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hkj]
      · intro hnj; exact absurd (Finset.mem_range.mpr hj) hnj
    · have hsum0 : ∑ k ∈ Finset.range (H_raw.natDegree + 1),
          (Polynomial.C (polyDivXPow (3 * ν + 1) (H_raw.coeff k)) * Polynomial.X ^ k).coeff j = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
        simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hkj]
      rw [hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ext m; simp [polyDivXPow_coeff]
  have hH_mul : ∀ v : ℂ[X], Polynomial.X ^ (3 * ν + 1) * H.eval v = H_raw.eval v := by
    intro v
    have hevH : H.eval v = ∑ j ∈ Finset.range (H_raw.natDegree + 1), H.coeff j * v ^ j := by
      dsimp only [H]
      rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro j _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hH_coeff j]
    rw [hevH, Finset.mul_sum,
        Polynomial.eval_eq_sum_range' (p := H_raw) (Nat.lt_succ_self H_raw.natDegree)]
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_assoc, hH_coeff j, X_pow_mul_polyDivXPow (hH_raw_dvd_coeff j)]
  -- Verify simple-root hypotheses for `H`: `(H.coeff 0).coeff 0 = 0` and `(H.coeff 1).coeff 0 ≠ 0`
  have hH00 : (H.coeff 0).coeff 0 = 0 := by
    rw [hH_coeff 0, polyDivXPow_coeff, zero_add]
    have hroot_big := hroot (N + (ν + 2))
    rw [← hseq_shift (ν + 2) (by omega), ← hH_raw.1, ← hH_mul] at hroot_big
    have h1 : Polynomial.X ^ (3 * ν + 2) ∣ H_raw.coeff 0 := by
      -- Already shown above: `H_raw.coeff 0` is divisible by `X^(3*ν + 2)`
      have hroot_32 : Polynomial.X ^ (3 * ν + 2) ∣ Polynomial.X ^ (3 * ν + 1) * H.eval (seqTrunc b' (ν + 2)) :=
        dvd_trans (pow_dvd_pow Polynomial.X (by omega)) hroot_big
      rw [hH_mul] at hroot_32
      have hX_dvd_b' : Polynomial.X ∣ seqTrunc b' (ν + 2) := by
        rw [Polynomial.X_dvd_iff, seqTrunc_coeff, ite_eq_left_iff.mpr (fun _ => by omega)]; exact hb'0
      have htail_dvd : Polynomial.X ^ (3 * ν + 2) ∣ H_raw.eval (seqTrunc b' (ν + 2)) - H_raw.coeff 0 := by
        rw [Polynomial.eval_eq_sum_range' (p := H_raw) (Nat.lt_succ_self H_raw.natDegree)]
        have hsplit : (∑ j ∈ Finset.range (H_raw.natDegree + 1),
            H_raw.coeff j * (seqTrunc b' (ν + 2)) ^ j) - H_raw.coeff 0 =
            ∑ j ∈ Finset.Ico 1 (H_raw.natDegree + 1),
              H_raw.coeff j * (seqTrunc b' (ν + 2)) ^ j := by
          have hr : Finset.range (H_raw.natDegree + 1) = insert 0 (Finset.Ico 1 (H_raw.natDegree + 1)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hr, Finset.sum_insert (by simp), pow_zero, mul_one, add_sub_cancel_left]
        rw [hsplit]
        refine Finset.dvd_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        rw [show 3 * ν + 2 = (3 * ν + 1) + 1 by omega, pow_succ]
        exact mul_dvd_mul (hH_raw_dvd_coeff k) (dvd_trans hX_dvd_b' (dvd_pow_self _ (by omega)))
      have := dvd_sub hroot_32 htail_dvd
      simpa using this
    exact X_pow_dvd_iff_coeff_eq_zero.mp h1 (3 * ν + 1) (by omega)
  have hH10 : (H.coeff 1).coeff 0 ≠ 0 := by
    rw [hH_coeff 1, polyDivXPow_coeff, zero_add, hH_raw.2.2.1,
        mul_comm (Polynomial.X ^ N), Polynomial.coeff_mul_X_pow',
        ite_eq_left_iff.mpr (fun _ => by omega), show 3 * ν + 1 - N = ν by omega]
    exact hGd_p_ne
  -- `b'` is a formal root of `H`.
  have hb'_root : ∀ M, Polynomial.X ^ M ∣ H.eval (seqTrunc b' M) := by
    intro M
    cases M with
    | zero => simp
    | succ m =>
      have hbig : Polynomial.X ^ ((3 * ν + 1) + (m + 1)) ∣
          Polynomial.X ^ (3 * ν + 1) * H.eval (seqTrunc b' (m + 1 + ν)) := by
        rw [hH_mul, hH_raw.1, hseq_shift (m + 1 + ν) (by omega)]
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega)) (hroot (N + (m + 1 + ν)))
      rw [pow_add] at hbig
      have hX_ne : (Polynomial.X : ℂ[X]) ^ (3 * ν + 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
      have hH_big : Polynomial.X ^ (m + 1) ∣ H.eval (seqTrunc b' (m + 1 + ν)) :=
        (mul_dvd_mul_iff_left hX_ne).mp hbig
      have hdiff_b : Polynomial.X ^ (m + 1) ∣ seqTrunc b' (m + 1 + ν) - seqTrunc b' (m + 1) := by
        rw [X_pow_dvd_iff_coeff_eq_zero]
        intro k hk
        have hk' : k < m + 1 + ν := by omega
        simp [Polynomial.coeff_sub, seqTrunc_coeff, hk, hk']
      have hdiff_H : Polynomial.X ^ (m + 1) ∣
          H.eval (seqTrunc b' (m + 1 + ν)) - H.eval (seqTrunc b' (m + 1)) :=
        dvd_trans hdiff_b (Polynomial.sub_dvd_eval_sub _ _ H)
      have := dvd_sub hH_big hdiff_H
      simpa using this
  -- Apply `hensel_simple_root_convergent` to `H`
  obtain ⟨_, _, huniq, ε, B, hε_pos, hB_ge1, hbound⟩ := hensel_simple_root_convergent H hH00 hH10
  have hb'_eq : b' = henselSimpleCoeff H := huniq b' hb'0 hb'_root
  have hB_pos : 0 < B := by linarith
  refine ⟨1 / B, 1 + ε * B ^ N + ∑ k ∈ Finset.range (N + 1), ‖a k‖ * (1 / B) ^ k, by positivity, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖a k‖ * (1 / B) ^ k :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have : 0 ≤ ε * B ^ N := by positivity
    linarith
  · intro n
    by_cases hn : n ≤ N
    · have hle : ‖a n‖ * (1 / B) ^ n ≤ ∑ k ∈ Finset.range (N + 1), ‖a k‖ * (1 / B) ^ k :=
        Finset.single_le_sum (f := fun k => ‖a k‖ * (1 / B) ^ k)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      have : 0 ≤ ε * B ^ N := by positivity
      linarith
    · have hgt : N < n := by omega
      have hsub1 : 1 ≤ n - N := by omega
      have ha_eq : a n = b' (n - N) := by
        dsimp only [b']
        rw [ite_eq_right_iff.mpr (by omega), Nat.add_sub_of_le (by omega)]
      rw [ha_eq, hb'_eq]
      have hb_le : ‖henselSimpleCoeff H (n - N)‖ ≤ ε * B ^ (n - N) := by
        have h1 := hbound (n - N) hsub1
        have hsq : (1 : ℝ) ≤ ((n - N + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((n - N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n - N)
          nlinarith
        exact le_trans h1 (div_le_self (by positivity) hsq)
      have hpow : B ^ (n - N) * (1 / B) ^ n = (1 / B) ^ N := by
        have hBne : B ≠ 0 := ne_of_gt hB_pos
        calc B ^ (n - N) * (1 / B) ^ n
            = B ^ (n - N) * ((1 / B) ^ (n - N) * (1 / B) ^ N) := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
          _ = (B * (1 / B)) ^ (n - N) * (1 / B) ^ N := by rw [← mul_assoc, ← mul_pow]
          _ = (1 / B) ^ N := by rw [mul_one_div_cancel hBne, one_pow, one_mul]
      have hmul : ‖henselSimpleCoeff H (n - N)‖ * (1 / B) ^ n ≤ ε * B ^ N := by
        calc ‖henselSimpleCoeff H (n - N)‖ * (1 / B) ^ n
            ≤ (ε * B ^ (n - N)) * (1 / B) ^ n := by gcongr
          _ = ε * (B ^ (n - N) * (1 / B) ^ n) := by ring
          _ = ε * (1 / B) ^ N := by rw [hpow]
          _ ≤ ε * B ^ N := by
              have hinv_le : 1 / B ≤ B := by
                rw [div_le_iff₀ hB_pos]; nlinarith
              gcongr
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖a k‖ * (1 / B) ^ k :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith

/-! ### 3. Power-series differentiation and elementary discrete Fourier coefficient bound -/

section DiscreteFourier

open Polynomial

/-- Geometric series bound for a power series `∑' n, a n * z^n` on `‖z‖ ≤ r < R`. -/
lemma summable_norm_pow_of_geom {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hbound : ∀ n, ‖a n‖ * R ^ n ≤ C) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n => ‖a n * z ^ n‖) := by
  have hq_nn : 0 ≤ ‖z‖ / R := div_nonneg (norm_nonneg z) (le_of_lt hR)
  have hq_lt : ‖z‖ / R < 1 := (div_lt_one hR).mpr hz
  have hgeom : Summable (fun n : ℕ => C * (‖z‖ / R) ^ n) :=
    (summable_geometric_of_lt_one hq_nn hq_lt).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, norm_pow, div_pow]
  have hRpow : 0 < R ^ n := pow_pos hR n
  calc ‖a n‖ * ‖z‖ ^ n = (‖a n‖ * R ^ n) * (‖z‖ ^ n / R ^ n) := by
        field_simp [ne_of_gt hRpow]
    _ ≤ C * (‖z‖ ^ n / R ^ n) := mul_le_mul_of_nonneg_right (hbound n) (by positivity)

/-- Derivative series summability on `‖z‖ < R`. -/
lemma summable_norm_deriv_pow_of_geom {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hbound : ∀ n, ‖a n‖ * R ^ n ≤ C) {z : ℂ} (hz : ‖z‖ < R) :
    Summable (fun n => ‖(((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n‖) := by
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hq_lt : ‖z‖ / r < 1 := (div_lt_one hr_pos).mpr hzr
  have hq2_lt : r / R < 1 := (div_lt_one hR).mpr hrR
  -- For r < R, the differentiated geometric series gives a summable majorant.
  have hsum : Summable (fun n : ℕ => (C / R) * (((n + 1 : ℕ) : ℝ) * (r / R) ^ n)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) * (r / R) ^ n) := by
      have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r / R)
        (by rw [Real.norm_of_nonneg (by positivity)]; exact hq2_lt)
      simpa using this
    have h2 : Summable (fun n : ℕ => (r / R) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hq2_lt
    have h12 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r / R) ^ n) := by
      convert h1.add h2 using 1
      ext n; push_cast; ring
    exact h12.mul_left (C / R)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, div_pow]
  have hRpow : 0 < R ^ (n + 1) := pow_pos hR (n + 1)
  have hle_z : ‖z‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg z) (le_of_lt hzr) n
  calc ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * ‖z‖ ^ n
      ≤ ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * r ^ n := by gcongr
    _ = ((‖a (n + 1)‖ * R ^ (n + 1)) / R) * (((n + 1 : ℕ) : ℝ) * (r ^ n / R ^ n)) := by
        rw [pow_succ]; field_simp [ne_of_gt hR, ne_of_gt (pow_pos hR n)]
    _ ≤ (C / R) * (((n + 1 : ℕ) : ℝ) * (r ^ n / R ^ n)) := by
        gcongr; exact hbound (n + 1)

/-- **Power-series differentiation on an open disk**:
If `∀ n, ‖a n‖ * R^n ≤ C` (`0 < R`), then `f(z) = ∑' n, a n * z^n` has complex derivative
`f'(z) = ∑' n, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z^n` at every `‖z‖ < R`, and `f'` is continuous on `{z | ‖z‖ < R}`. -/
theorem hasDerivAt_tsum_pow {a : ℕ → ℂ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hbound : ∀ n, ‖a n‖ * R ^ n ≤ C) :
    (∀ z : ℂ, ‖z‖ < R →
      HasDerivAt (fun w => ∑' n, a n * w ^ n)
        (∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n) z) ∧
    ContinuousOn (fun w => ∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * w ^ n) {z : ℂ | ‖z‖ < R} := by
  -- Helper: algebraic bound `‖((z + h)^n - z^n) - n * z^(n-1) * h‖ ≤ ‖h‖^2 * n * (n - 1) * ρ^(n - 2)`
  -- whenever `‖z‖ ≤ ρ` and `‖z + h‖ ≤ ρ`.
  have hpow_quad : ∀ (n : ℕ) (z h : ℂ) {ρ : ℝ}, ‖z‖ ≤ ρ → ‖z + h‖ ≤ ρ →
      ‖(z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h‖ ≤
        ‖h‖ ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2) := by
    intro n z h ρ hz hzh
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg z) hz
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ k =>
        -- `(z + h)^(k+2) - z^(k+2) - (k+2)*z^(k+1)*h = h * ∑_{j < k+2} ((z+h)^j * z^(k+1-j) - z^(k+1))`
        -- and `(z+h)^j - z^j = h * ∑_{i < j} (z+h)^i * z^(j-1-i)`
        have hdiff1 : (z + h) ^ (k + 2) - z ^ (k + 2) =
            h * ∑ j ∈ Finset.range (k + 2), (z + h) ^ j * z ^ (k + 1 - j) := by
          have := geom_sum₂_mul (z + h) z (k + 2)
          rw [add_sub_cancel_left] at this
          rw [mul_comm, ← this]; simp
        have hdiff2 : (z + h) ^ (k + 2) - z ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * z ^ (k + 1) * h =
            h * ∑ j ∈ Finset.range (k + 2), ((z + h) ^ j - z ^ j) * z ^ (k + 1 - j) := by
          rw [hdiff1]
          have hsum_z : ∑ j ∈ Finset.range (k + 2), z ^ j * z ^ (k + 1 - j) =
              ((k + 2 : ℕ) : ℂ) * z ^ (k + 1) := by
            have : ∀ j ∈ Finset.range (k + 2), z ^ j * z ^ (k + 1 - j) = z ^ (k + 1) := by
              intro j hj; rw [← pow_add, Nat.add_sub_of_le (by have := Finset.mem_range.mp hj; omega)]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsub : ∑ j ∈ Finset.range (k + 2), ((z + h) ^ j - z ^ j) * z ^ (k + 1 - j) =
              (∑ j ∈ Finset.range (k + 2), (z + h) ^ j * z ^ (k + 1 - j)) -
              (∑ j ∈ Finset.range (k + 2), z ^ j * z ^ (k + 1 - j)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
          rw [hsub, hsum_z]; ring
        change ‖(z + h) ^ (k + 2) - z ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * z ^ (k + 1) * h‖ ≤
          ‖h‖ ^ 2 * (((k + 2 : ℕ) : ℝ) * (((k + 2 - 1 : ℕ) : ℝ))) * ρ ^ (k + 2 - 2)
        rw [hdiff2, norm_mul]
        have hterm : ∀ j ∈ Finset.range (k + 2),
            ‖((z + h) ^ j - z ^ j) * z ^ (k + 1 - j)‖ ≤ ‖h‖ * (j : ℝ) * ρ ^ k := by
          intro j hj
          have hj_lt : j < k + 2 := Finset.mem_range.mp hj
          cases j with
          | zero => simp
          | succ j' =>
            have hdj : (z + h) ^ (j' + 1) - z ^ (j' + 1) =
                h * ∑ i ∈ Finset.range (j' + 1), (z + h) ^ i * z ^ (j' - i) := by
              have := geom_sum₂_mul (z + h) z (j' + 1)
              rw [add_sub_cancel_left] at this
              rw [mul_comm, ← this]; simp
            rw [hdj, norm_mul, norm_mul]
            have hsum_le : ‖∑ i ∈ Finset.range (j' + 1), (z + h) ^ i * z ^ (j' - i)‖ ≤
                ((j' + 1 : ℕ) : ℝ) * ρ ^ j' := by
              calc ‖∑ i ∈ Finset.range (j' + 1), (z + h) ^ i * z ^ (j' - i)‖
                  ≤ ∑ i ∈ Finset.range (j' + 1), ‖(z + h) ^ i * z ^ (j' - i)‖ := norm_sum_le _ _
                _ ≤ ∑ _i ∈ Finset.range (j' + 1), ρ ^ j' := by
                    apply Finset.sum_le_sum; intro i hi
                    have hi_le : i ≤ j' := by have := Finset.mem_range.mp hi; omega
                    rw [norm_mul, norm_pow, norm_pow]
                    calc ‖z + h‖ ^ i * ‖z‖ ^ (j' - i)
                        ≤ ρ ^ i * ρ ^ (j' - i) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzh _)
                          (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
                      _ = ρ ^ j' := by rw [← pow_add, Nat.add_sub_of_le hi_le]
                _ = ((j' + 1 : ℕ) : ℝ) * ρ ^ j' := by simp
            have hzpow : ‖z ^ (k + 1 - (j' + 1))‖ ≤ ρ ^ (k - j') := by
              rw [norm_pow, show k + 1 - (j' + 1) = k - j' by omega]
              exact pow_le_pow_left₀ (norm_nonneg _) hz _
            calc ‖h‖ * ‖∑ i ∈ Finset.range (j' + 1), (z + h) ^ i * z ^ (j' - i)‖ * ‖z ^ (k + 1 - (j' + 1))‖
                ≤ ‖h‖ * (((j' + 1 : ℕ) : ℝ) * ρ ^ j') * ρ ^ (k - j') := by gcongr
              _ = ‖h‖ * ((j' + 1 : ℕ) : ℝ) * (ρ ^ j' * ρ ^ (k - j')) := by ring
              _ = ‖h‖ * ((j' + 1 : ℕ) : ℝ) * ρ ^ k := by
                  rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc ‖h‖ * ‖∑ j ∈ Finset.range (k + 2), ((z + h) ^ j - z ^ j) * z ^ (k + 1 - j)‖
            ≤ ‖h‖ * ∑ j ∈ Finset.range (k + 2), ‖((z + h) ^ j - z ^ j) * z ^ (k + 1 - j)‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ ‖h‖ * ∑ j ∈ Finset.range (k + 2), (‖h‖ * (j : ℝ) * ρ ^ k) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)
          _ ≤ ‖h‖ * ∑ _j ∈ Finset.range (k + 2), (‖h‖ * ((k + 1 : ℕ) : ℝ) * ρ ^ k) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg _)
              have hjl : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
              gcongr
          _ = ‖h‖ ^ 2 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ρ ^ k := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ = ‖h‖ ^ 2 * (((k + 2 : ℕ) : ℝ) * (((k + 2 - 1 : ℕ) : ℝ))) * ρ ^ (k + 2 - 2) := by
              simp
  constructor
  · intro z hz
    obtain ⟨ρ, hzρ, hρR⟩ := exists_between hz
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z) hzρ
    set δ := ρ - ‖z‖
    have hδ_pos : 0 < δ := by linarith
    -- Summability of the quadratic majorant `∑' n, ‖a n‖ * n * (n - 1) * ρ^(n - 2)`
    have hsum_quad : Summable (fun n : ℕ => ‖a n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)) := by
      have hq_lt : ρ / R < 1 := (div_lt_one hR).mpr hρR
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (ρ / R) ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 (r := ρ / R)
          (by rw [Real.norm_of_nonneg (by positivity)]; exact hq_lt)
      have hmajor : Summable (fun n : ℕ => (C / ρ ^ 2) * ((n : ℝ) ^ 2 * (ρ / R) ^ n)) :=
        h1.mul_left (C / ρ ^ 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hmajor
      cases n with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp; positivity
        | succ k =>
          have hnm1 : ((k + 2 - 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show k + 2 - 1 ≤ k + 2 by omega)
          have hRpow : 0 < R ^ (k + 2) := pow_pos hR (k + 2)
          rw [div_pow, show k + 2 - 2 = k by omega]
          calc ‖a (k + 2)‖ * (((k + 2 : ℕ) : ℝ) * ((k + 2 - 1 : ℕ) : ℝ)) * ρ ^ k
              ≤ ‖a (k + 2)‖ * (((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * ρ ^ k := by gcongr
            _ = (‖a (k + 2)‖ * R ^ (k + 2) / ρ ^ 2) *
                  (((k + 2 : ℕ) : ℝ) ^ 2 * (ρ ^ (k + 2) / R ^ (k + 2))) := by
                rw [pow_add ρ k 2]; field_simp [ne_of_gt hρ_pos, ne_of_gt hRpow]
            _ ≤ (C / ρ ^ 2) * (((k + 2 : ℕ) : ℝ) ^ 2 * (ρ ^ (k + 2) / R ^ (k + 2))) := by
                gcongr; exact hbound (k + 2)
    set M := ∑' n : ℕ, ‖a n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)
    have hM_nn : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_iff_exists_mem]
    set η := min δ (ε / (M + 1))
    have hη_pos : 0 < η := lt_min hδ_pos (div_pos hε (by linarith))
    refine ⟨Metric.ball 0 η ∩ {0}ᶜ,
      Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hη_pos)) self_mem_nhdsWithin, ?_⟩
    intro h ⟨hh_ball, hh_ne⟩
    have hh_lt : ‖h‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hh_ball
    have hh_ne0 : h ≠ 0 := by simpa using hh_ne
    have hzh : ‖z + h‖ ≤ ρ := by
      have : ‖h‖ < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
      calc ‖z + h‖ ≤ ‖z‖ + ‖h‖ := norm_add_le z h
        _ ≤ ρ := by linarith
    have hzh_lt : ‖z + h‖ < R := lt_of_le_of_lt hzh hρR
    have hs1 : Summable (fun n => a n * (z + h) ^ n) :=
      (summable_norm_pow_of_geom hR hC hbound hzh_lt).of_norm
    have hs2 : Summable (fun n => a n * z ^ n) :=
      (summable_norm_pow_of_geom hR hC hbound hz).of_norm
    have hs3 : Summable (fun n => (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n) :=
      (summable_norm_deriv_pow_of_geom hR hC hbound hz).of_norm
    have hs3' : Summable (fun n => a n * ((n : ℂ) * z ^ (n - 1))) := by
      have h1 : Summable (fun n => a (n + 1) * (((n + 1 : ℕ) : ℂ) * z ^ n)) := by
        convert hs3 using 1; ext n; ring
      exact (summable_nat_add_iff 1).mp (by simpa using h1)
    have hs3_shift : (∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n) =
        ∑' n, a n * ((n : ℂ) * z ^ (n - 1)) := by
      rw [hs3'.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      congr 1; ext n; ring
    have hdiff_tsum :
        h⁻¹ • ((∑' n, a n * (z + h) ^ n) - (∑' n, a n * z ^ n)) -
          (∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n) =
        h⁻¹ * ∑' n, a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h) := by
      rw [hs3_shift, smul_eq_mul, ← hs1.tsum_sub hs2,
          show h⁻¹ * (∑' n, (a n * (z + h) ^ n - a n * z ^ n)) -
              (∑' n, a n * ((n : ℂ) * z ^ (n - 1))) =
            h⁻¹ * ((∑' n, (a n * (z + h) ^ n - a n * z ^ n)) -
              (∑' n, a n * ((n : ℂ) * z ^ (n - 1)) * h)) by
            rw [tsum_mul_right, mul_sub, mul_comm _ h, ← mul_assoc, inv_mul_cancel₀ hh_ne0, one_mul]]
      congr 1
      rw [← (hs1.sub hs2).tsum_sub (hs3'.mul_right h)]
      congr 1; ext n; ring
    rw [dist_eq_norm, hdiff_tsum, norm_mul, norm_inv]
    have hnorm_sum : ‖∑' n, a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖ ≤
        ‖h‖ ^ 2 * M := by
      have hterm_le : ∀ n, ‖a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖ ≤
          ‖h‖ ^ 2 * (‖a n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)) := by
        intro n
        rw [norm_mul]
        calc ‖a n‖ * ‖(z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h‖
            ≤ ‖a n‖ * (‖h‖ ^ 2 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)) :=
              mul_le_mul_of_nonneg_left (hpow_quad n z h (le_of_lt hzρ) hzh) (norm_nonneg _)
          _ = ‖h‖ ^ 2 * (‖a n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)) := by ring
      have hsummable_lhs : Summable (fun n => ‖a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hsum_quad.mul_left _)
      calc ‖∑' n, a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖
          ≤ ∑' n, ‖a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖ :=
            norm_tsum_le_tsum_norm hsummable_lhs
        _ ≤ ∑' n, ‖h‖ ^ 2 * (‖a n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ρ ^ (n - 2)) :=
            Summable.tsum_le_tsum hterm_le hsummable_lhs (hsum_quad.mul_left _)
        _ = ‖h‖ ^ 2 * M := tsum_mul_left
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne0
    calc ‖h‖⁻¹ * ‖∑' n, a n * ((z + h) ^ n - z ^ n - (n : ℂ) * z ^ (n - 1) * h)‖
        ≤ ‖h‖⁻¹ * (‖h‖ ^ 2 * M) := mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
      _ = ‖h‖ * M := by field_simp [ne_of_gt hh_pos]
      _ ≤ ‖h‖ * (M + 1) := by nlinarith
      _ < η * (M + 1) := by gcongr
      _ ≤ (ε / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  · -- Continuity of `f'` on `{z | ‖z‖ < R}` by uniform convergence on each smaller closed ball `‖w‖ ≤ ρ < R`
    intro z hz
    have hz_lt : ‖z‖ < R := hz
    obtain ⟨ρ, hzρ, hρR⟩ := exists_between hz_lt
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg z) hzρ
    -- Direct continuity at `z` via finite partial sum + tail bound on `closedBall 0 ρ`
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let c : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * a (n + 1)
    have hsum_ρ : Summable (fun n => ‖c n‖ * ρ ^ n) := by
      have h := summable_norm_deriv_pow_of_geom hR hC hbound (z := (ρ : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]; exact hρR)
      convert h using 1; ext n
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
          norm_mul]
    have htail_tend : Filter.Tendsto (fun N => ∑' n, ‖c (n + N)‖ * ρ ^ (n + N)) Filter.atTop (nhds 0) := by
      have hdiff : ∀ N, ∑' n, ‖c (n + N)‖ * ρ ^ (n + N) =
          (∑' n, ‖c n‖ * ρ ^ n) - ∑ n ∈ Finset.range N, ‖c n‖ * ρ ^ n := by
        intro N
        have hsplit := (hsum_ρ.sum_add_tsum_nat_add N).symm
        linarith
      simp_rw [hdiff]
      simpa using (tendsto_const_nhds (x := ∑' n, ‖c n‖ * ρ ^ n)).sub hsum_ρ.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend (ε / 4) (by positivity))
    have htail_small : ∑' n, ‖c (n + N)‖ * ρ ^ (n + N) < ε / 4 := by
      have := hN N (le_refl N)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at this
      exact this
    have hpoly_cont : Continuous (fun w : ℂ => ∑ n ∈ Finset.range N, c n * w ^ n) :=
      continuous_finset_sum _ (fun n _ => continuous_const.mul (continuous_pow n))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hpoly_cont.continuousAt (ε / 2) (by positivity)
    refine ⟨min δ₁ (ρ - ‖z‖), lt_min hδ₁_pos (by linarith), fun w hw => ?_⟩
    have hw_ρ : ‖w‖ ≤ ρ := by
      have hw_dist : ‖w - z‖ < ρ - ‖z‖ := by
        simpa [dist_eq_norm] using lt_of_lt_of_le hw (min_le_right _ _)
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ρ := by linarith
    have hw_R : ‖w‖ < R := lt_of_le_of_lt hw_ρ hρR
    have hsw : Summable (fun n => c n * w ^ n) :=
      (summable_norm_deriv_pow_of_geom hR hC hbound hw_R).of_norm
    have hsz : Summable (fun n => c n * z ^ n) :=
      (summable_norm_deriv_pow_of_geom hR hC hbound hz_lt).of_norm
    have htail_le : ∀ u : ℂ, ‖u‖ ≤ ρ → Summable (fun n => c n * u ^ n) →
        ‖∑' n, c (n + N) * u ^ (n + N)‖ ≤ ∑' n, ‖c (n + N)‖ * ρ ^ (n + N) := by
      intro u hu _
      have hsu : Summable (fun n => ‖c (n + N) * u ^ (n + N)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          ((summable_nat_add_iff N).mpr hsum_ρ)
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)
      calc ‖∑' n, c (n + N) * u ^ (n + N)‖
          ≤ ∑' n, ‖c (n + N) * u ^ (n + N)‖ := norm_tsum_le_tsum_norm hsu
        _ ≤ ∑' n, ‖c (n + N)‖ * ρ ^ (n + N) := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsu ((summable_nat_add_iff N).mpr hsum_ρ)
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (norm_nonneg _)
    have hsplit_w := hsw.sum_add_tsum_nat_add N
    have hsplit_z := hsz.sum_add_tsum_nat_add N
    rw [dist_eq_norm, ← hsplit_w, ← hsplit_z]
    have hrew : (∑ i ∈ Finset.range N, c i * w ^ i + ∑' i, c (i + N) * w ^ (i + N)) -
        (∑ i ∈ Finset.range N, c i * z ^ i + ∑' i, c (i + N) * z ^ (i + N)) =
        (∑ i ∈ Finset.range N, c i * w ^ i - ∑ i ∈ Finset.range N, c i * z ^ i) +
        (∑' i, c (i + N) * w ^ (i + N) - ∑' i, c (i + N) * z ^ (i + N)) := by ring
    rw [hrew]
    have hpoly_d : ‖∑ i ∈ Finset.range N, c i * w ^ i - ∑ i ∈ Finset.range N, c i * z ^ i‖ < ε / 2 := by
      simpa [dist_eq_norm] using hδ₁ (lt_of_lt_of_le hw (min_le_left _ _))
    have htw := htail_le w hw_ρ hsw
    have htz := htail_le z (le_of_lt hzρ) hsz
    have htri1 := norm_add_le (∑ i ∈ Finset.range N, c i * w ^ i - ∑ i ∈ Finset.range N, c i * z ^ i)
      (∑' i, c (i + N) * w ^ (i + N) - ∑' i, c (i + N) * z ^ (i + N))
    have htri2 := norm_sub_le (∑' i, c (i + N) * w ^ (i + N)) (∑' i, c (i + N) * z ^ (i + N))
    linarith

/-- If a power series `a` satisfies `∀ M, X^M ∣ G.eval (seqTrunc a M)` and converges on `‖z‖ < R`,
then `(G.map (evalRingHom z)).eval (∑' n, a n * z^n) = 0` for all `‖z‖ < R`. -/
theorem eval_tsum_eq_zero_of_formal_root {G : Polynomial (Polynomial ℂ)} {a : ℕ → ℂ}
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hbound : ∀ n, ‖a n‖ * R ^ n ≤ C)
    (hroot : ∀ M, Polynomial.X ^ M ∣ G.eval (seqTrunc a M))
    {z : ℂ} (hz : ‖z‖ < R) :
    (G.map (Polynomial.evalRingHom z)).eval (∑' n, a n * z ^ n) = 0 := by
  have hs : Summable (fun n => a n * z ^ n) :=
    (summable_norm_pow_of_geom hR hC hbound hz).of_norm
  set w := ∑' n, a n * z ^ n
  -- `seqTrunc a M` evaluated at `z` is `∑ n ∈ range M, a n * z^n`, which tends to `w`.
  have htend_seq : Filter.Tendsto (fun M => (seqTrunc a M).eval z) Filter.atTop (nhds w) := by
    have hsum_eq : ∀ M, (seqTrunc a M).eval z = ∑ n ∈ Finset.range M, a n * z ^ n := by
      intro M
      rw [Polynomial.eval_eq_sum_range' (p := seqTrunc a M)
            (show (seqTrunc a M).natDegree < M + 1 by
              refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
              rw [seqTrunc_coeff, ite_eq_right_iff.mpr (by omega)])]
      rw [Finset.sum_range_succ, seqTrunc_coeff]; simp only [lt_self_iff_false, ↓reduceIte, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro n hn
      simp [seqTrunc_coeff, Finset.mem_range.mp hn]
    simpa [hsum_eq] using hs.hasSum.tendsto_sum_nat
  -- Therefore `(G.eval (seqTrunc a M)).eval z = (G.map (evalRingHom z)).eval ((seqTrunc a M).eval z)`
  -- tends to `(G.map (evalRingHom z)).eval w`.
  have htend_eval : Filter.Tendsto (fun M => (G.eval (seqTrunc a M)).eval z) Filter.atTop
      (nhds ((G.map (Polynomial.evalRingHom z)).eval w)) := by
    have hcomp : ∀ M, (G.eval (seqTrunc a M)).eval z =
        (G.map (Polynomial.evalRingHom z)).eval ((seqTrunc a M).eval z) := by
      intro M
      rw [← Polynomial.coe_evalRingHom, Polynomial.eval_map]; exact Polynomial.hom_eval₂ G (RingHom.id ℂ[X]) (Polynomial.evalRingHom z) (seqTrunc a M)
    simp_rw [hcomp]
    have hcont_p : Continuous (fun u : ℂ => (G.map (Polynomial.evalRingHom z)).eval u) := by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_pow _))
    exact hcont_p.continuousAt.tendsto.comp htend_seq
  -- Divisibility by X^M gives a vanishing estimate on every smaller disk.
  obtain ⟨r, hzr, hrR⟩ := exists_between hz
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hq_nn : 0 ≤ ‖z‖ / r := by positivity
  have hq_lt : ‖z‖ / r < 1 := (div_lt_one hr_pos).mpr hzr
  -- The first M coefficients vanish. Bound the tail by the weighted norm at r times the M-th
  -- power of the radius ratio.
  have hs_r : Summable (fun n => ‖a n * (r : ℂ) ^ n‖) :=
    summable_norm_pow_of_geom hR hC hbound (z := (r : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]; exact hrR)
  set S_a := ∑' n, ‖a n‖ * r ^ n
  have hs_r' : Summable (fun n => ‖a n‖ * r ^ n) := by
    convert hs_r using 1; ext n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
  have hSa_nn : 0 ≤ S_a := tsum_nonneg (fun _ => by positivity)
  let wNorm (p : ℂ[X]) : ℝ := ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * r ^ k
  have hwNorm_eq : ∀ (p : ℂ[X]) (N : ℕ), p.natDegree < N →
      wNorm p = ∑ k ∈ Finset.range N, ‖p.coeff k‖ * r ^ k := by
    intro p N hN
    dsimp only [wNorm]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]
  have hwNorm_nonneg : ∀ p, 0 ≤ wNorm p := fun _ => Finset.sum_nonneg (fun _ _ => by positivity)
  have hwNorm_add : ∀ p q, wNorm (p + q) ≤ wNorm p + wNorm q := by
    intro p q
    set N := max p.natDegree q.natDegree + 1
    rw [hwNorm_eq (p + q) N (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
        hwNorm_eq p N (by omega), hwNorm_eq q N (by omega), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro k _
    rw [Polynomial.coeff_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  have hwNorm_mul : ∀ p q, wNorm (p * q) ≤ wNorm p * wNorm q := by
    intro p q
    set Np := p.natDegree + 1
    set Nq := q.natDegree + 1
    have hlt : (p * q).natDegree < Np + Nq :=
      lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [hwNorm_eq (p * q) (Np + Nq) hlt]
    calc ∑ k ∈ Finset.range (Np + Nq), ‖(p * q).coeff k‖ * r ^ k
        ≤ ∑ k ∈ Finset.range (Np + Nq),
            ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * r ^ x.1 * (‖q.coeff x.2‖ * r ^ x.2) := by
          apply Finset.sum_le_sum; intro k _
          rw [Polynomial.coeff_mul]
          calc ‖∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2‖ * r ^ k
              ≤ (∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1 * q.coeff x.2‖) * r ^ k :=
                mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
            _ = ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * r ^ x.1 * (‖q.coeff x.2‖ * r ^ x.2) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro x hx
                rw [norm_mul, ← (Finset.mem_antidiagonal.mp hx), pow_add]; ring
      _ ≤ ∑ x ∈ Finset.range Np ×ˢ Finset.range Nq,
            ‖p.coeff x.1‖ * r ^ x.1 * (‖q.coeff x.2‖ * r ^ x.2) := by
          -- Every term outside `range Np ×ˢ range Nq` is 0
          have hsub : ∀ k ∈ Finset.range (Np + Nq),
              ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * r ^ x.1 * (‖q.coeff x.2‖ * r ^ x.2) =
              ∑ x ∈ (Finset.range Np ×ˢ Finset.range Nq).filter (fun x => x.1 + x.2 = k),
                ‖p.coeff x.1‖ * r ^ x.1 * (‖q.coeff x.2‖ * r ^ x.2) := by
            intro k _
            refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
            · intro x hx; exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
            · intro x hx
              rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, Finset.mem_range] at hx
              have hnot : ¬ (x.1 < Np ∧ x.2 < Nq) := fun h => hx.2 ⟨h, hx.1⟩
              rcases not_and_or.mp hnot with h1 | h2
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul, zero_mul]
              · have hq_lt : q.natDegree < x.2 := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hq_lt, norm_zero, zero_mul, mul_zero]
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨_, _, hx'⟩ := hx
            exact (Finset.mem_filter.mp hx').1
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro x hx₁ hx₂
            exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      _ = wNorm p * wNorm q := by
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          exact (Finset.mul_sum (Finset.range Nq) (fun j => ‖q.coeff j‖ * r ^ j) (‖p.coeff i‖ * r ^ i)).symm
  have hwNorm_pow : ∀ p j, wNorm (p ^ j) ≤ (wNorm p) ^ j := by
    intro p j
    induction j with
    | zero =>
      simp only [pow_zero]
      dsimp only [wNorm]; simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (hwNorm_mul _ _) (mul_le_mul_of_nonneg_right ih (hwNorm_nonneg p))
  have hwNorm_seq : ∀ M, wNorm (seqTrunc a M) ≤ S_a := by
    intro M
    have hlt : (seqTrunc a M).natDegree < M + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
      rw [seqTrunc_coeff, ite_eq_right_iff.mpr (by omega)]
    rw [hwNorm_eq _ (M + 1) hlt, Finset.sum_range_succ, seqTrunc_coeff]; simp only [lt_self_iff_false, ↓reduceIte, norm_zero, zero_mul, add_zero]
    calc ∑ k ∈ Finset.range M, ‖(seqTrunc a M).coeff k‖ * r ^ k
        = ∑ k ∈ Finset.range M, ‖a k‖ * r ^ k := by
          apply Finset.sum_congr rfl; intro k hk
          simp [seqTrunc_coeff, Finset.mem_range.mp hk]
      _ ≤ ∑' k, ‖a k‖ * r ^ k := hs_r'.sum_le_tsum (Finset.range M) (fun _ _ => by positivity)
  set K_G := ∑ j ∈ Finset.range (G.natDegree + 1), wNorm (G.coeff j) * S_a ^ j
  have hwNorm_Geval : ∀ M, wNorm (G.eval (seqTrunc a M)) ≤ K_G := by
    intro M
    rw [Polynomial.eval_eq_sum_range]
    have hsum_w : ∀ (s : Finset ℕ) (f : ℕ → ℂ[X]), wNorm (∑ j ∈ s, f j) ≤ ∑ j ∈ s, wNorm (f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [wNorm]
      | insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact le_trans (hwNorm_add _ _) (add_le_add (le_refl _) ih)
    refine le_trans (hsum_w _ _) ?_
    apply Finset.sum_le_sum; intro j _
    calc wNorm (G.coeff j * (seqTrunc a M) ^ j)
        ≤ wNorm (G.coeff j) * wNorm ((seqTrunc a M) ^ j) := hwNorm_mul _ _
      _ ≤ wNorm (G.coeff j) * (wNorm (seqTrunc a M)) ^ j :=
          mul_le_mul_of_nonneg_left (hwNorm_pow _ _) (hwNorm_nonneg _)
      _ ≤ wNorm (G.coeff j) * S_a ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hwNorm_nonneg _) (hwNorm_seq M) j) (hwNorm_nonneg _)
  have heval_le : ∀ M, ‖(G.eval (seqTrunc a M)).eval z‖ ≤ K_G * (‖z‖ / r) ^ M := by
    intro M
    set Q := G.eval (seqTrunc a M)
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), (‖Q.coeff k‖ * r ^ k) * (‖z‖ / r) ^ M := by
          apply Finset.sum_le_sum; intro k _
          by_cases hkM : k < M
          · rw [X_pow_dvd_iff_coeff_eq_zero.mp (hroot M) k hkM, zero_mul, norm_zero]; positivity
          · have hMk : M ≤ k := by omega
            rw [norm_mul, norm_pow]
            have hpow_le : (‖z‖ / r) ^ k ≤ (‖z‖ / r) ^ M :=
              pow_le_pow_of_le_one hq_nn (le_of_lt hq_lt) hMk
            calc ‖Q.coeff k‖ * ‖z‖ ^ k
                = (‖Q.coeff k‖ * r ^ k) * (‖z‖ / r) ^ k := by
                  rw [div_pow]; field_simp [ne_of_gt (pow_pos hr_pos k)]
              _ ≤ (‖Q.coeff k‖ * r ^ k) * (‖z‖ / r) ^ M :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = wNorm Q * (‖z‖ / r) ^ M := (Finset.sum_mul _ _ _).symm
      _ ≤ K_G * (‖z‖ / r) ^ M := mul_le_mul_of_nonneg_right (hwNorm_Geval M) (by positivity)
  have htend_zero : Filter.Tendsto (fun M => (G.eval (seqTrunc a M)).eval z) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Filter.Tendsto (fun M => K_G * (‖z‖ / r) ^ M) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul K_G
    exact squeeze_zero (fun _ => norm_nonneg _) heval_le h0
  exact tendsto_nhds_unique htend_eval htend_zero

/-- **Mean-Value Bound for `ℝ → ℂ` Functions** (elementary, via `Re` and `Im`):
If `∀ t ∈ [a, b], HasDerivAt f (f' t) t` and `‖f' t‖ ≤ M`, then `‖f b - f a‖ ≤ 2 * M * (b - a)`. -/
lemma real_mvt_complex_bound {f f' : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ M) :
    ‖f b - f a‖ ≤ 2 * M * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hre_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => (f x).re) (f' t).re t := fun t ht =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t (Set.Ioo_subset_Icc_self ht))
    have him_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => (f x).im) (f' t).im t := fun t ht =>
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t (Set.Ioo_subset_Icc_self ht))
    have hcont : ContinuousOn f (Set.Icc a b) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hre_eq⟩ := exists_hasDerivAt_eq_slope (fun x => (f x).re) (fun x => (f' x).re)
      hlt (Complex.continuous_re.comp_continuousOn hcont) hre_deriv
    obtain ⟨c₂, hc₂, him_eq⟩ := exists_hasDerivAt_eq_slope (fun x => (f x).im) (fun x => (f' x).im)
      hlt (Complex.continuous_im.comp_continuousOn hcont) him_deriv
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hre_abs : |(f b - f a).re| ≤ M * (b - a) := by
      rw [Complex.sub_re]
      have h1 : (f b).re - (f a).re = (f' c₁).re * (b - a) := by
        rw [hre_eq, div_mul_cancel₀ _ (ne_of_gt hba_pos)]
      rw [h1, abs_mul, abs_of_pos hba_pos]
      exact mul_le_mul_of_nonneg_right
        (le_trans (Complex.abs_re_le_norm _) (hbound c₁ (Set.Ioo_subset_Icc_self hc₁)))
        (le_of_lt hba_pos)
    have him_abs : |(f b - f a).im| ≤ M * (b - a) := by
      rw [Complex.sub_im]
      have h1 : (f b).im - (f a).im = (f' c₂).im * (b - a) := by
        rw [him_eq, div_mul_cancel₀ _ (ne_of_gt hba_pos)]
      rw [h1, abs_mul, abs_of_pos hba_pos]
      exact mul_le_mul_of_nonneg_right
        (le_trans (Complex.abs_im_le_norm _) (hbound c₂ (Set.Ioo_subset_Icc_self hc₂)))
        (le_of_lt hba_pos)
    have hnorm_le : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := by
      intro z
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |z.re| + |z.im| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [hnorm_le (f b - f a)]

/-- Root-of-unity orthogonality: for `Q ≥ 1` and `m : ℤ`,
`∑ k ∈ Finset.range Q, exp (2πi * m * k / Q)` equals `Q` if `(Q : ℤ) ∣ m` and `0` otherwise. -/
lemma sum_roots_of_unity_int {Q : ℕ} (hQ : 1 ≤ Q) (m : ℤ) :
    ∑ k ∈ Finset.range Q, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (Q : ℂ)) =
      if (Q : ℤ) ∣ m then (Q : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ))
  have hpow : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (Q : ℂ)) = ω ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  have hωQ : ω ^ Q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
    have harg : (Q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hQne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
      have harg : 2 * Real.pi * Complex.I * (((Q : ℤ) * t : ℤ) : ℂ) / (Q : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hQne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω1]
  · have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (m : ℂ) = ((Q : ℤ) * t : ℤ) := by
        have h1' : (m : ℂ) * (2 * Real.pi * Complex.I) =
            ((t : ℂ) * (Q : ℂ)) * (2 * Real.pi * Complex.I) := by
          calc (m : ℂ) * (2 * Real.pi * Complex.I)
              = (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) * (Q : ℂ) := by
                field_simp [hQne]
            _ = ((t : ℂ) * (2 * Real.pi * Complex.I)) * (Q : ℂ) := by rw [ht]
            _ = ((t : ℂ) * (Q : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        have h2 := mul_right_cancel₀ h2piI h1'
        push_cast; rw [h2]; ring
      have hmint : m = (Q : ℤ) * t := Int.cast_injective hmul
      exact hdvd ⟨t, hmint⟩
    have hgeom := geom_sum_mul ω Q
    rw [hωQ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne1)


private lemma hasDerivAt_inv_complex {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : Filter.Tendsto (fun t : ℂ => -((z + t) * z)⁻¹) (nhdsWithin 0 {0}ᶜ) (nhds (-(z ^ 2)⁻¹)) := by
    have hcont : ContinuousAt (fun t : ℂ => -((z + t) * z)⁻¹) 0 := by
      refine ContinuousAt.neg (ContinuousAt.inv₀ ?_ (by simp [hz]))
      exact (continuousAt_const.add continuousAt_id).mul continuousAt_const
    simpa [pow_two] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  have hne : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, z + t ≠ 0 ∧ t ≠ 0 := by
    have h1' : ∀ᶠ t : ℂ in nhds 0, z + t ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hz)
    exact (h1'.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hne] with t ⟨hzt, ht⟩
  rw [smul_eq_mul]
  field_simp [hz, hzt, ht]; ring

private lemma hasDerivAt_pow_complex {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) :
    ∀ j : ℕ, HasDerivAt (fun w => (f w) ^ j) ((j : ℂ) * (f z) ^ (j - 1) * f') z
  | 0 => by simpa using hasDerivAt_const z (1 : ℂ)
  | j + 1 => by
      have ih := hasDerivAt_pow_complex hf j
      have hmul := ih.mul hf
      convert hmul using 1
      · funext w; simp [pow_succ]
      · cases j with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring

private lemma hasDerivAt_exp_complex (z : ℂ) : HasDerivAt Complex.exp (Complex.exp z) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := ‖Complex.exp z‖ + 1
  have hM : 0 < M := by positivity
  let δ := min 1 (ε / M)
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hM)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin] with t ht ht0
  have ht_ne : t ≠ 0 := ht0
  have ht_lt : ‖t‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have ht_le1 : ‖t‖ ≤ 1 := le_of_lt (lt_of_lt_of_le ht_lt (min_le_left _ _))
  have ht_lt_eps : ‖t‖ < ε / M := lt_of_lt_of_le ht_lt (min_le_right _ _)
  rw [dist_eq_norm, smul_eq_mul]
  have hrewrite : t⁻¹ * (Complex.exp (z + t) - Complex.exp z) - Complex.exp z =
      t⁻¹ * (Complex.exp z * (Complex.exp t - 1 - t)) := by
    rw [Complex.exp_add]; field_simp [ht_ne]
  rw [hrewrite, norm_mul, norm_inv, norm_mul]
  have hquad := Complex.norm_exp_sub_one_sub_id_le ht_le1
  have h1 : ‖t‖⁻¹ * (‖Complex.exp z‖ * ‖Complex.exp t - 1 - t‖) ≤ ‖Complex.exp z‖ * ‖t‖ := by
    calc ‖t‖⁻¹ * (‖Complex.exp z‖ * ‖Complex.exp t - 1 - t‖)
        ≤ ‖t‖⁻¹ * (‖Complex.exp z‖ * ‖t‖ ^ 2) := by gcongr
      _ = ‖Complex.exp z‖ * ‖t‖ := by
          have hnt : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht_ne
          field_simp [hnt]
  have h2 : ‖Complex.exp z‖ * ‖t‖ < M * (ε / M) := by
    have hlt1 : ‖Complex.exp z‖ < M := by dsimp only [M]; linarith
    have hnn : 0 ≤ ‖t‖ := norm_nonneg t
    have hle : ‖Complex.exp z‖ * ‖t‖ ≤ M * ‖t‖ := mul_le_mul_of_nonneg_right (le_of_lt hlt1) hnn
    exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_left ht_lt_eps hM)
  rw [mul_div_cancel₀ _ (ne_of_gt hM)] at h2
  exact lt_of_le_of_lt h1 h2

/-- **Elementary Discrete Fourier Coefficient Bound across an Annulus**:
If `F` has continuous complex derivative `F'` on the closed annulus `r₁ ≤ ‖z‖ ≤ r₂` (`0 < r₁ < r₂`),
agrees with the absolutely convergent power series `∑' n, a n * z^n` on `‖z‖ = r₁`, and satisfies
`‖F z‖ ≤ M` on `‖z‖ = r₂`, then `∀ j, ‖a j‖ * r₂ ^ j ≤ M`. -/
theorem discrete_fourier_coeff_bound {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hM : 0 ≤ M)
    {F F' : ℂ → ℂ} {a : ℕ → ℂ}
    (hderiv : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → HasDerivAt F (F' z) z)
    (hcont' : ContinuousOn F' {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hbound₂ : ∀ z : ℂ, ‖z‖ = r₂ → ‖F z‖ ≤ M)
    (hsum₁ : Summable (fun n => ‖a n‖ * r₁ ^ n))
    (hagree₁ : ∀ z : ℂ, ‖z‖ = r₁ → F z = ∑' n, a n * z ^ n) :
    ∀ j : ℕ, ‖a j‖ * r₂ ^ j ≤ M := by
  intro j
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Define `g(z) = F(z) * z⁻¹ ^ j` and its derivative `g'(z)` on the annulus `A`.
  let A : Set ℂ := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
  let g : ℂ → ℂ := fun z => F z * z⁻¹ ^ j
  let g' : ℂ → ℂ := fun z => F' z * z⁻¹ ^ j - (j : ℂ) * F z * z⁻¹ ^ (j + 1)
  have hg_deriv : ∀ z ∈ A, HasDerivAt g (g' z) z := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₁ hz.1)
    have hF : HasDerivAt F (F' z) z := hderiv z hz.1 hz.2
    have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv_complex hz_ne
    have hpow : HasDerivAt (fun w : ℂ => w⁻¹ ^ j)
        ((j : ℂ) * (z⁻¹) ^ (j - 1) * (-(z ^ 2)⁻¹)) z := hasDerivAt_pow_complex hinv j
    have hmul := hF.mul hpow
    convert hmul using 1
    dsimp only [g']
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hz_ne]; ring
  have hF_cont : ContinuousOn F A := fun z hz => (hderiv z hz.1 hz.2).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' A := by
    have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹) A := fun z hz =>
      continuousAt_inv₀ (norm_pos_iff.mp (lt_of_lt_of_le hr₁ hz.1)) |>.continuousWithinAt
    exact (hcont'.mul (hinv_cont.pow j)).sub
      ((continuousOn_const.mul hF_cont).mul (hinv_cont.pow (j + 1)))
  -- Polar coordinates `φ(r, θ) = r * exp(I * θ)` on the compact rectangle `K = [r₁, r₂] × [0, 2π]`
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  let h : ℝ → ℝ → ℂ := fun r θ => g (φ (r, θ))
  let hθ : ℝ × ℝ → ℂ := fun p => g' (φ p) * (Complex.I * φ p)
  have hφ_norm : ∀ r θ : ℝ, 0 ≤ r → ‖φ (r, θ)‖ = r := by
    intro r θ hr
    dsimp only [φ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  let K : Set (ℝ × ℝ) := Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hφ_cont : Continuous φ :=
    (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hφ_maps : Set.MapsTo φ K A := by
    intro p hp
    have hr_nn : 0 ≤ p.1 := le_trans (le_of_lt hr₁) hp.1.1
    exact ⟨by rw [hφ_norm p.1 p.2 hr_nn]; exact hp.1.1,
           by rw [hφ_norm p.1 p.2 hr_nn]; exact hp.1.2⟩
  have hhθ_cont : ContinuousOn hθ K :=
    (hg'_cont.comp hφ_cont.continuousOn hφ_maps).mul (continuousOn_const.mul hφ_cont.continuousOn)
  have hhθ_unif : UniformContinuousOn hθ K :=
    hK_compact.uniformContinuousOn_of_continuous hhθ_cont
  -- Pick `ε₁ > 0` so that `4 * (r₂ - r₁) * ε₁ / r₁ * r₂ ^ j ≤ ε / 2`
  obtain ⟨ε₁, hε₁_def⟩ : ∃ ε₁ : ℝ, ε₁ = ε / (8 * (r₂ - r₁) / r₁ * r₂ ^ j + 1) := ⟨_, rfl⟩
  have hε₁_pos : 0 < ε₁ := by
    rw [hε₁_def]
    have : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
    positivity
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp hhθ_unif ε₁ hε₁_pos
  -- Tail of `∑' n, ‖a n‖ * r₁ ^ n` tends to 0, so pick `Q > j` large enough
  have htail_tend : Filter.Tendsto (fun N => ∑' n, ‖a (n + N)‖ * r₁ ^ (n + N)) Filter.atTop (nhds 0) := by
    have hdiff : ∀ N, ∑' n, ‖a (n + N)‖ * r₁ ^ (n + N) =
        (∑' n, ‖a n‖ * r₁ ^ n) - ∑ n ∈ Finset.range N, ‖a n‖ * r₁ ^ n := by
      intro N; linarith [(hsum₁.sum_add_tsum_nat_add N).symm]
    simp_rw [hdiff]
    simpa using (tendsto_const_nhds (x := ∑' n, ‖a n‖ * r₁ ^ n)).sub hsum₁.hasSum.tendsto_sum_nat
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail_tend (ε * r₁ ^ j / (2 * r₂ ^ j)) (by positivity)
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt (2 * Real.pi / δ_u)
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = max (max (j + 1) N₀) (Q₁ + 1) := ⟨_, rfl⟩
  have hQ_ge1 : 1 ≤ Q := by omega
  have hQ_gt_j : j < Q := by omega
  have hQ_ge_N₀ : N₀ ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hstep_lt : 2 * Real.pi / (Q : ℝ) < δ_u := by
    have hQ_gt : 2 * Real.pi / δ_u < (Q : ℝ) := lt_of_lt_of_le hQ₁ (by exact_mod_cast (show Q₁ ≤ Q by omega))
    rw [div_lt_iff₀ hQ_pos]
    have := (div_lt_iff₀ hδ_u_pos).mp hQ_gt
    linarith
  -- Define the `Q`-point discrete Fourier average `I_Q(r) = (1 / Q) * ∑_{k < Q} h r (2π k / Q)`
  let θ_pt : ℕ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (Q : ℝ)
  let IQ : ℝ → ℂ := fun r => ((Q : ℂ))⁻¹ * ∑ k ∈ Finset.range Q, h r (θ_pt k)
  let IQ' : ℝ → ℂ := fun r =>
    ((Q : ℂ))⁻¹ * ∑ k ∈ Finset.range Q, g' (φ (r, θ_pt k)) * Complex.exp (Complex.I * (θ_pt k : ℂ))
  -- Derivative of `IQ` on `[r₁, r₂]`
  have hIQ_deriv : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt IQ (IQ' r) r := by
    intro r hr
    have hterm : ∀ k ∈ Finset.range Q,
        HasDerivAt (fun x : ℝ => h x (θ_pt k))
          (g' (φ (r, θ_pt k)) * Complex.exp (Complex.I * (θ_pt k : ℂ))) r := by
      intro k _
      have hφ_mem : φ (r, θ_pt k) ∈ A := by
        have hr_nn : 0 ≤ r := le_trans (le_of_lt hr₁) hr.1
        exact ⟨by rw [hφ_norm r (θ_pt k) hr_nn]; exact hr.1,
               by rw [hφ_norm r (θ_pt k) hr_nn]; exact hr.2⟩
      have hφ_r : HasDerivAt (fun x : ℝ => φ (x, θ_pt k))
          (Complex.exp (Complex.I * (θ_pt k : ℂ))) r := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
        simpa [φ] using h1.mul_const (Complex.exp (Complex.I * (θ_pt k : ℂ)))
      convert (hg_deriv _ hφ_mem).scomp r hφ_r using 1
      · rfl
      · rw [smul_eq_mul, mul_comm]
    exact (HasDerivAt.fun_sum hterm).const_mul ((Q : ℂ))⁻¹
  -- Bound `‖IQ' r‖ ≤ 2 * ε₁ / r₁` for all `r ∈ [r₁, r₂]` via telescoping on `θ`.
  have hIQ'_bound : ∀ r ∈ Set.Icc r₁ r₂, ‖IQ' r‖ ≤ 2 * ε₁ / r₁ := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hIr_ne : Complex.I * (r : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ne_of_gt hr_pos)
    have hIQ'_eq : IQ' r = (Complex.I * (r : ℂ))⁻¹ * (((Q : ℂ))⁻¹ * ∑ k ∈ Finset.range Q, hθ (r, θ_pt k)) := by
      dsimp only [IQ', hθ, φ]
      rw [← mul_assoc, mul_comm (Complex.I * (r : ℂ))⁻¹, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
      field_simp [hIr_ne, hr_ne]
    rw [hIQ'_eq, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    -- Telescoping bound on `‖(1 / Q) * ∑_{k < Q} hθ (r, θ_pt k)‖ ≤ 2 * ε₁`
    have htele_step : ∀ k ∈ Finset.range Q,
        ‖(h r (θ_pt (k + 1)) - h r (θ_pt k)) - ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * hθ (r, θ_pt k)‖ ≤
          2 * ε₁ * (2 * Real.pi / (Q : ℝ)) := by
      intro k hk
      have hk_lt : k < Q := Finset.mem_range.mp hk
      have hθ_le : θ_pt k ≤ θ_pt (k + 1) := by
        dsimp only [θ_pt]; gcongr; exact_mod_cast Nat.le_succ k
      have hθ_diff : θ_pt (k + 1) - θ_pt k = 2 * Real.pi / (Q : ℝ) := by
        dsimp only [θ_pt]; push_cast; ring
      have hsub_deriv : ∀ t ∈ Set.Icc (θ_pt k) (θ_pt (k + 1)),
          HasDerivAt (fun x : ℝ => h r x - (x : ℂ) * hθ (r, θ_pt k))
            (hθ (r, t) - hθ (r, θ_pt k)) t := by
        intro t ht
        have hφ_mem : φ (r, t) ∈ A :=
          ⟨by rw [hφ_norm r t (le_of_lt hr_pos)]; exact hr.1,
           by rw [hφ_norm r t (le_of_lt hr_pos)]; exact hr.2⟩
        have hφ_t : HasDerivAt (fun x : ℝ => φ (r, x)) (Complex.I * φ (r, t)) t := by
          have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
          have h2 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
              (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t := by
            convert (hasDerivAt_exp_complex (Complex.I * (t : ℂ))).scomp t h1 using 1
            · rfl
            · rw [smul_eq_mul, mul_comm]
          have h3 := h2.const_mul (r : ℂ)
          convert h3 using 1; dsimp only [φ]; ring
        have hh_t : HasDerivAt (fun x : ℝ => h r x) (hθ (r, t)) t := by
          convert (hg_deriv _ hφ_mem).scomp t hφ_t using 1
          · rfl
          · dsimp only [hθ]; rw [smul_eq_mul, mul_comm]
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * hθ (r, θ_pt k)) (hθ (r, θ_pt k)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (hθ (r, θ_pt k))
        exact hh_t.sub hlin
      have hsub_bound : ∀ t ∈ Set.Icc (θ_pt k) (θ_pt (k + 1)), ‖hθ (r, t) - hθ (r, θ_pt k)‖ ≤ ε₁ := by
        intro t ht
        have ht_mem : (r, t) ∈ K := by
          refine ⟨hr, ?_, ?_⟩
          · exact le_trans (by dsimp only [θ_pt]; positivity) ht.1
          · refine le_trans ht.2 ?_
            dsimp only [θ_pt]
            rw [div_le_iff₀ hQ_pos]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hk_lt
            nlinarith [Real.pi_pos]
        have htk_mem : (r, θ_pt k) ∈ K := by
          refine ⟨hr, by dsimp only [θ_pt]; positivity, ?_⟩
          dsimp only [θ_pt]
          rw [div_le_iff₀ hQ_pos]
          have hkle : (k : ℝ) ≤ (Q : ℝ) := by exact_mod_cast le_of_lt hk_lt
          nlinarith [Real.pi_pos]
        have hdist_lt : dist (r, t) (r, θ_pt k) < δ_u := by
          rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact lt_of_le_of_lt (by linarith [ht.2, hθ_diff]) hstep_lt
        exact le_of_lt (by simpa [dist_eq_norm] using hδ_u (r, t) ht_mem (r, θ_pt k) htk_mem hdist_lt)
      have hmvt := real_mvt_complex_bound hθ_le (le_of_lt hε₁_pos) hsub_deriv hsub_bound
      rw [hθ_diff] at hmvt
      have hrew : (h r (θ_pt (k + 1)) - (θ_pt (k + 1) : ℂ) * hθ (r, θ_pt k)) -
          (h r (θ_pt k) - (θ_pt k : ℂ) * hθ (r, θ_pt k)) =
          (h r (θ_pt (k + 1)) - h r (θ_pt k)) - ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * hθ (r, θ_pt k) := by
        rw [← hθ_diff]; push_cast; ring
      rwa [hrew] at hmvt
    have htele_zero : ∑ k ∈ Finset.range Q, (h r (θ_pt (k + 1)) - h r (θ_pt k)) = 0 := by
      rw [Finset.sum_range_sub (fun k => h r (θ_pt k)) Q]
      have hQ_eq : θ_pt Q = 2 * Real.pi := by dsimp only [θ_pt]; field_simp [ne_of_gt hQ_pos]
      have h0_eq : θ_pt 0 = 0 := by dsimp only [θ_pt]; simp
      have hper : φ (r, 2 * Real.pi) = φ (r, 0) := by
        dsimp only [φ]
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm Complex.I,
            show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_two_pi_mul_I]
      dsimp only [h]; rw [hQ_eq, h0_eq, hper, sub_self]
    have hsum_hθ : ‖((Q : ℂ))⁻¹ * ∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖ ≤ 2 * ε₁ := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hstep_pos : 0 < 2 * Real.pi / (Q : ℝ) := div_pos h2pi_pos hQ_pos
      have hneg : -(((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range Q, hθ (r, θ_pt k)) =
          ∑ k ∈ Finset.range Q,
            ((h r (θ_pt (k + 1)) - h r (θ_pt k)) - ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * hθ (r, θ_pt k)) := by
        rw [Finset.sum_sub_distrib, htele_zero, zero_sub, ← Finset.mul_sum]
      have hnorm_mul : (2 * Real.pi / (Q : ℝ)) * ‖∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖ ≤
          (Q : ℝ) * (2 * ε₁ * (2 * Real.pi / (Q : ℝ))) := by
        calc (2 * Real.pi / (Q : ℝ)) * ‖∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖
            = ‖-(((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * ∑ k ∈ Finset.range Q, hθ (r, θ_pt k))‖ := by
              rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hstep_pos)]
          _ = ‖∑ k ∈ Finset.range Q,
                ((h r (θ_pt (k + 1)) - h r (θ_pt k)) - ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * hθ (r, θ_pt k))‖ := by
              rw [hneg]
          _ ≤ ∑ k ∈ Finset.range Q,
                ‖(h r (θ_pt (k + 1)) - h r (θ_pt k)) - ((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * hθ (r, θ_pt k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range Q, (2 * ε₁ * (2 * Real.pi / (Q : ℝ))) :=
              Finset.sum_le_sum htele_step
          _ = (Q : ℝ) * (2 * ε₁ * (2 * Real.pi / (Q : ℝ))) := by simp
      have hnorm_sum : ‖∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖ ≤ (Q : ℝ) * (2 * ε₁) := by
        have h1 : (2 * Real.pi / (Q : ℝ)) * ‖∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖ ≤
            (2 * Real.pi / (Q : ℝ)) * ((Q : ℝ) * (2 * ε₁)) := by linarith
        exact le_of_mul_le_mul_left h1 hstep_pos
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hQ_pos]
      exact hnorm_sum
    calc r⁻¹ * ‖((Q : ℂ))⁻¹ * ∑ k ∈ Finset.range Q, hθ (r, θ_pt k)‖
        ≤ r₁⁻¹ * (2 * ε₁) := mul_le_mul (inv_anti₀ hr₁ hr.1) hsum_hθ (norm_nonneg _) (by positivity)
      _ = 2 * ε₁ / r₁ := by ring
  -- Apply MVT to `IQ` on `[r₁, r₂]`
  have hIQ_diff : ‖IQ r₂ - IQ r₁‖ ≤ ε / (2 * r₂ ^ j) := by
    have hmvt := real_mvt_complex_bound (le_of_lt hr₁₂) (by positivity) hIQ_deriv hIQ'_bound
    refine le_trans hmvt ?_
    rw [show 2 * (2 * ε₁ / r₁) * (r₂ - r₁) = (4 * (r₂ - r₁) / r₁) * ε₁ by ring]
    rw [le_div_iff₀ (by positivity)]
    rw [hε₁_def]
    have hden_pos : 0 < 8 * (r₂ - r₁) / r₁ * r₂ ^ j + 1 := by
      have : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂; positivity
    rw [show 4 * (r₂ - r₁) / r₁ * (ε / (8 * (r₂ - r₁) / r₁ * r₂ ^ j + 1)) * (2 * r₂ ^ j) =
        ε * ((8 * (r₂ - r₁) / r₁ * r₂ ^ j) / (8 * (r₂ - r₁) / r₁ * r₂ ^ j + 1)) by ring]
    have hfrac_le : (8 * (r₂ - r₁) / r₁ * r₂ ^ j) / (8 * (r₂ - r₁) / r₁ * r₂ ^ j + 1) ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    nlinarith
  -- Bound `‖IQ r₂‖ ≤ M * r₂⁻¹ ^ j`
  have hIQ₂ : ‖IQ r₂‖ ≤ M * r₂⁻¹ ^ j := by
    dsimp only [IQ]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Q : ℝ)⁻¹ * ‖∑ k ∈ Finset.range Q, h r₂ (θ_pt k)‖
        ≤ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, ‖h r₂ (θ_pt k)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Q : ℝ)⁻¹ * ∑ _k ∈ Finset.range Q, (M * r₂⁻¹ ^ j) := by
          gcongr with k _
          dsimp only [h, g]
          rw [norm_mul, norm_pow, norm_inv, hφ_norm r₂ (θ_pt k) (le_of_lt hr₂)]
          exact mul_le_mul_of_nonneg_right (hbound₂ _ (hφ_norm r₂ (θ_pt k) (le_of_lt hr₂))) (by positivity)
      _ = M * r₂⁻¹ ^ j := by simp [inv_mul_cancel_left₀ (ne_of_gt hQ_pos)]
  -- Compute `IQ r₁ - a j` using root-of-unity orthogonality.
  have hIQ₁ : ‖IQ r₁ - a j‖ ≤ ε / (2 * r₂ ^ j) := by
    -- Rewrite `IQ r₁` by swapping finite sum over `k < Q` and `tsum` over `n`
    have hsum_k : ∀ k ∈ Finset.range Q,
        Summable (fun n => a n * (φ (r₁, θ_pt k)) ^ n * (φ (r₁, θ_pt k))⁻¹ ^ j) := by
      intro k _
      refine Summable.of_norm ?_
      have hnorm_eq : ∀ n, ‖a n * (φ (r₁, θ_pt k)) ^ n * (φ (r₁, θ_pt k))⁻¹ ^ j‖ =
          (‖a n‖ * r₁ ^ n) * r₁⁻¹ ^ j := by
        intro n
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hφ_norm r₁ (θ_pt k) (le_of_lt hr₁)]
      simp_rw [hnorm_eq]
      exact hsum₁.mul_right (r₁⁻¹ ^ j)
    have hIQ₁_tsum : IQ r₁ =
        ∑' n : ℕ, a n * ((r₁ : ℂ) ^ n * (r₁ : ℂ)⁻¹ ^ j) *
          if (Q : ℤ) ∣ ((n : ℤ) - (j : ℤ)) then (1 : ℂ) else 0 := by
      have hterm_eq : ∀ k ∈ Finset.range Q,
          h r₁ (θ_pt k) = ∑' n : ℕ, a n * (φ (r₁, θ_pt k)) ^ n * (φ (r₁, θ_pt k))⁻¹ ^ j := by
        intro k _
        dsimp only [h, g]
        rw [hagree₁ _ (hφ_norm r₁ (θ_pt k) (le_of_lt hr₁)), ← tsum_mul_right]
      dsimp only [IQ]
      rw [Finset.sum_congr rfl hterm_eq, ← Summable.tsum_finsetSum hsum_k, ← tsum_mul_left]
      congr 1; ext n
      have hcoeff_k : ∀ k ∈ Finset.range Q,
          a n * (φ (r₁, θ_pt k)) ^ n * (φ (r₁, θ_pt k))⁻¹ ^ j =
          a n * ((r₁ : ℂ) ^ n * (r₁ : ℂ)⁻¹ ^ j) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (j : ℤ) : ℤ) : ℂ) * (k : ℂ) / (Q : ℂ)) := by
        intro k _
        dsimp only [φ, θ_pt]
        rw [mul_pow, mul_inv, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        have hexp : Complex.exp ((n : ℂ) * (Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ))) *
            Complex.exp ((j : ℂ) * -(Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ))) =
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (j : ℤ) : ℤ) : ℂ) * (k : ℂ) / (Q : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc a n * ((r₁ : ℂ) ^ n * Complex.exp ((n : ℂ) * (Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ)))) *
                ((r₁ : ℂ)⁻¹ ^ j * Complex.exp ((j : ℂ) * -(Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ))))
            = a n * ((r₁ : ℂ) ^ n * (r₁ : ℂ)⁻¹ ^ j) *
                (Complex.exp ((n : ℂ) * (Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ))) *
                 Complex.exp ((j : ℂ) * -(Complex.I * (2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ)))) := by ring
          _ = a n * ((r₁ : ℂ) ^ n * (r₁ : ℂ)⁻¹ ^ j) *
                Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (j : ℤ) : ℤ) : ℂ) * (k : ℂ) / (Q : ℂ)) := by
              rw [hexp]
      rw [Finset.sum_congr rfl hcoeff_k, ← Finset.mul_sum,
          sum_roots_of_unity_int hQ_ge1 ((n : ℤ) - (j : ℤ))]
      split_ifs with hdvd
      · have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
        field_simp [hQne]
      · simp
    -- Split the `tsum` at `Q`: the first `Q` terms sum to `a j` (only `n = j` has `Q ∣ n - j`),
    -- and the tail `n ≥ Q` is bounded by `r₁⁻¹ ^ j * ∑' n, ‖a (n + Q)‖ * r₁ ^ (n + Q)`.
    let u : ℕ → ℂ := fun n =>
      a n * ((r₁ : ℂ) ^ n * (r₁ : ℂ)⁻¹ ^ j) *
        if (Q : ℤ) ∣ ((n : ℤ) - (j : ℤ)) then (1 : ℂ) else 0
    have hsu_norm : Summable (fun n => ‖u n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hsum₁.mul_right (r₁⁻¹ ^ j))
      dsimp only [u]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁)]
      split_ifs
      · simp [mul_assoc]
      · simp; positivity
    have hhead : ∑ n ∈ Finset.range Q, u n = a j := by
      rw [Finset.sum_eq_single j]
      · dsimp only [u]
        have hr₁_ne : (r₁ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr₁
        simp only [sub_self, dvd_zero, ↓reduceIte, mul_one]
        rw [← mul_pow, mul_inv_cancel₀ hr₁_ne, one_pow, mul_one]
      · intro n hn hnj
        have hnQ : n < Q := Finset.mem_range.mp hn
        dsimp only [u]
        have hnotdvd : ¬ ((Q : ℤ) ∣ (n : ℤ) - (j : ℤ)) := by
          intro ⟨t, ht⟩
          have h1 : -((Q : ℤ)) < (n : ℤ) - (j : ℤ) := by omega
          have h2 : (n : ℤ) - (j : ℤ) < (Q : ℤ) := by omega
          have ht0 : t = 0 := by nlinarith
          subst ht0; omega
        simp [hnotdvd]
      · intro hj_not; exact absurd (Finset.mem_range.mpr hQ_gt_j) hj_not
    have hdiff_eq : IQ r₁ - a j = ∑' n, u (n + Q) := by
      rw [hIQ₁_tsum, ← hsu_norm.of_norm.sum_add_tsum_nat_add Q, hhead, add_sub_cancel_left]
    rw [hdiff_eq]
    have hsu_tail : Summable (fun n => ‖u (n + Q)‖) := (summable_nat_add_iff Q).mpr hsu_norm
    have hsum₁_tail : Summable (fun n => (‖a (n + Q)‖ * r₁ ^ (n + Q)) * r₁⁻¹ ^ j) :=
      ((summable_nat_add_iff Q).mpr hsum₁).mul_right (r₁⁻¹ ^ j)
    have htail_le : ‖∑' n, u (n + Q)‖ ≤ (∑' n, ‖a (n + Q)‖ * r₁ ^ (n + Q)) * r₁⁻¹ ^ j := by
      calc ‖∑' n, u (n + Q)‖
          ≤ ∑' n, ‖u (n + Q)‖ := norm_tsum_le_tsum_norm hsu_tail
        _ ≤ ∑' n, (‖a (n + Q)‖ * r₁ ^ (n + Q)) * r₁⁻¹ ^ j := by
            refine Summable.tsum_le_tsum (fun n => ?_) hsu_tail hsum₁_tail
            dsimp only [u]
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
                Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁)]
            split_ifs
            · simp [mul_assoc]
            · simp; positivity
        _ = (∑' n, ‖a (n + Q)‖ * r₁ ^ (n + Q)) * r₁⁻¹ ^ j := tsum_mul_right
    have htail_small : ∑' n, ‖a (n + Q)‖ * r₁ ^ (n + Q) < ε * r₁ ^ j / (2 * r₂ ^ j) := by
      have := hN₀ Q hQ_ge_N₀
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at this
      exact this
    calc ‖∑' n, u (n + Q)‖
        ≤ (∑' n, ‖a (n + Q)‖ * r₁ ^ (n + Q)) * r₁⁻¹ ^ j := htail_le
      _ ≤ (ε * r₁ ^ j / (2 * r₂ ^ j)) * r₁⁻¹ ^ j :=
          mul_le_mul_of_nonneg_right (le_of_lt htail_small) (by positivity)
      _ = ε / (2 * r₂ ^ j) := by
          rw [inv_pow]; field_simp [ne_of_gt (pow_pos hr₁ j), ne_of_gt (pow_pos hr₂ j)]
  -- Combine `hIQ₁`, `hIQ_diff`, `hIQ₂`
  have ha_le : ‖a j‖ ≤ M * r₂⁻¹ ^ j + ε / r₂ ^ j := by
    have h1 : a j = IQ r₂ - (IQ r₂ - IQ r₁) - (IQ r₁ - a j) := by ring
    have htri : ‖a j‖ ≤ ‖IQ r₂‖ + ‖IQ r₂ - IQ r₁‖ + ‖IQ r₁ - a j‖ := by
      have h2 := norm_sub_le (IQ r₂ - (IQ r₂ - IQ r₁)) (IQ r₁ - a j)
      have h3 := norm_sub_le (IQ r₂) (IQ r₂ - IQ r₁)
      have h4 : ‖a j‖ = ‖IQ r₂ - (IQ r₂ - IQ r₁) - (IQ r₁ - a j)‖ := congrArg norm h1
      linarith
    have hhalf : ε / (2 * r₂ ^ j) + ε / (2 * r₂ ^ j) = ε / r₂ ^ j := by ring
    linarith
  calc ‖a j‖ * r₂ ^ j
      ≤ (M * r₂⁻¹ ^ j + ε / r₂ ^ j) * r₂ ^ j := mul_le_mul_of_nonneg_right ha_le (by positivity)
    _ = M + ε := by rw [inv_pow]; field_simp [ne_of_gt (pow_pos hr₂ j)]

end DiscreteFourier

/-!
### Section 3c: Global Analytic Continuation and Cauchy Bound (`complex_branch_archimedean_bound`)
-/

section GlobalContinuation

/-- Root modulus bound for `G(z, w) = 0` at `‖z‖ ≤ 1` when `G` is monic in `Y`. -/
lemma eval_root_bound_at {d D_s : ℕ} (hd : 1 ≤ d) {H : ℝ} (hH : 0 ≤ H)
    (G : Polynomial (Polynomial ℂ)) (hdeg : G.natDegree ≤ d) (hmon : G.coeff d = 1)
    (hDs : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hH_bound : ∀ j k, ‖(G.coeff j).coeff k‖ ≤ H)
    {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : (G.map (Polynomial.evalRingHom z)).eval w = 0) :
    ‖w‖ ≤ 1 + ((D_s + 1 : ℕ) : ℝ) * H := by
  set p : ℂ[X] := G.map (Polynomial.evalRingHom z)
  have hp_deg : p.natDegree = d := by
    apply le_antisymm
    · exact le_trans Polynomial.natDegree_map_le hdeg
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hmon, map_one]
      exact one_ne_zero
  have hp_mon : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, Polynomial.coeff_map, hmon, map_one]
  have hp_coeff : ∀ j, ‖p.coeff j‖ ≤ ((D_s + 1 : ℕ) : ℝ) * H := by
    intro j
    rw [Polynomial.coeff_map]
    change ‖(G.coeff j).eval z‖ ≤ _
    rw [Polynomial.eval_eq_sum_range' (p := G.coeff j) (Nat.lt_succ_of_le (hDs j))]
    calc ‖∑ k ∈ Finset.range (D_s + 1), (G.coeff j).coeff k * z ^ k‖
        ≤ ∑ k ∈ Finset.range (D_s + 1), ‖(G.coeff j).coeff k * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (D_s + 1), H := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_pow]
          have hzk : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
          calc ‖(G.coeff j).coeff k‖ * ‖z‖ ^ k
              ≤ H * 1 := mul_le_mul (hH_bound j k) hzk (by positivity) hH
            _ = H := mul_one H
      _ = ((D_s + 1 : ℕ) : ℝ) * H := by simp
  exact cauchy_root_bound_complex (p := p) (M := ((D_s + 1 : ℕ) : ℝ) * H)
    (by positivity) hp_mon (fun i _ => hp_coeff i) hw

/-- If the `Y`-resultant `R = Res_Y(G, G_Y)` does not vanish at `z` and `G(z, w) = 0`,
then `G_Y(z, w) ≠ 0`. -/
lemma deriv_eval_ne_zero_of_resultant_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (G : Polynomial (Polynomial ℂ)) (hdeg : G.natDegree ≤ d)
    {z w : ℂ} (hRz : (G.resultant G.derivative d (d - 1)).eval z ≠ 0)
    (hw : (G.map (Polynomial.evalRingHom z)).eval w = 0) :
    ((G.map (Polynomial.evalRingHom z)).derivative).eval w ≠ 0 := by
  have hdeg' : G.derivative.natDegree ≤ d - 1 := by
    by_cases hG0 : G.natDegree = 0
    · rw [Polynomial.derivative_eq_zero.mpr hG0]; simp
    · exact le_trans (Polynomial.natDegree_derivative_le G) (by omega)
  obtain ⟨P, Q, _, _, hbez⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G G.derivative hdeg hdeg' (Or.inl (by omega))
  intro hderiv0
  have hmap := congr_arg (Polynomial.map (Polynomial.evalRingHom z)) hbez
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
  have hev := congr_arg (Polynomial.eval w) hmap
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hev
  have hd_eq : G.derivative.map (Polynomial.evalRingHom z) =
      (G.map (Polynomial.evalRingHom z)).derivative := (Polynomial.derivative_map G _).symm
  rw [hd_eq, hw, hderiv0, zero_mul, zero_mul, add_zero] at hev
  exact hRz hev.symm

/-- Local analytic implicit function around a simple root `(z₀, w₀)` of `G(z, w) = 0`. -/
lemma simple_root_branch_at (G : Polynomial (Polynomial ℂ)) (z₀ w₀ : ℂ)
    (hw : (G.map (Polynomial.evalRingHom z₀)).eval w₀ = 0)
    (hderiv : ((G.map (Polynomial.evalRingHom z₀)).derivative).eval w₀ ≠ 0) :
    ∃ (δ : ℝ) (g g' : ℂ → ℂ),
      0 < δ ∧
      g z₀ = w₀ ∧
      (∀ z ∈ Metric.ball z₀ δ, HasDerivAt g (g' z) z) ∧
      ContinuousOn g' (Metric.ball z₀ δ) ∧
      (∀ z ∈ Metric.ball z₀ δ, (G.map (Polynomial.evalRingHom z)).eval (g z) = 0) := by
  let shiftS : ℂ[X] →+* ℂ[X] :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C z₀ + Polynomial.X)
  have hshift_eval : ∀ t : ℂ, (Polynomial.evalRingHom t).comp shiftS = Polynomial.evalRingHom (z₀ + t) := by
    intro t
    apply Polynomial.ringHom_ext
    · intro c; simp [shiftS]
    · simp [shiftS]
  let G₁ : Polynomial (Polynomial ℂ) := G.map shiftS
  let H : Polynomial (Polynomial ℂ) := G₁.comp (Polynomial.C (Polynomial.C w₀) + Polynomial.X)
  have hH_map : ∀ t : ℂ,
      H.map (Polynomial.evalRingHom t) =
        (G.map (Polynomial.evalRingHom (z₀ + t))).comp (Polynomial.C w₀ + Polynomial.X) := by
    intro t
    dsimp only [H, G₁]
    rw [Polynomial.map_comp, Polynomial.map_map, hshift_eval t]
    simp
  have h00 : (H.coeff 0).coeff 0 = 0 := by
    have h1 : (H.coeff 0).coeff 0 = (H.map (Polynomial.evalRingHom 0)).eval 0 := by
      rw [eval_zero_eq_coeff_zero, Polynomial.coeff_map]
      change (H.coeff 0).coeff 0 = (H.coeff 0).eval 0
      rw [eval_zero_eq_coeff_zero]
    rw [h1, hH_map 0, add_zero, Polynomial.eval_comp]
    simp [hw]
  have hc : (H.coeff 1).coeff 0 ≠ 0 := by
    have h1 : (H.coeff 1).coeff 0 = ((H.map (Polynomial.evalRingHom 0)).derivative).eval 0 := by
      rw [eval_zero_eq_coeff_zero, Polynomial.coeff_derivative, Polynomial.coeff_map]
      change (H.coeff 1).coeff 0 = (H.coeff 1).eval 0 * ((0 : ℕ) + 1 : ℂ)
      rw [eval_zero_eq_coeff_zero]; simp
    rw [h1, hH_map 0, add_zero, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_C, Polynomial.derivative_X, zero_add, one_mul, Polynomial.eval_comp]
    simpa [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, add_zero] using hderiv
  obtain ⟨hb0, hmod, _, ε, B, hε, hB, hb_bound⟩ := hensel_simple_root_convergent H h00 hc
  let b := henselSimpleCoeff H
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let R : ℝ := B⁻¹
  have hR_pos : 0 < R := inv_pos.mpr hB_pos
  have hb_geom : ∀ n, ‖b n‖ * R ^ n ≤ ε := by
    intro n
    cases n with
    | zero =>
      dsimp only [b]
      rw [hb0]; simp [le_of_lt hε]
    | succ m =>
      have h1 := hb_bound (m + 1) (by omega)
      have hsq : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1 + 1)
        nlinarith
      have hdiv : ε * B ^ (m + 1) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ε * B ^ (m + 1) :=
        div_le_self (by positivity) hsq
      have hle : ‖b (m + 1)‖ ≤ ε * B ^ (m + 1) := le_trans h1 hdiv
      calc ‖b (m + 1)‖ * R ^ (m + 1)
          ≤ (ε * B ^ (m + 1)) * B⁻¹ ^ (m + 1) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hB_pos), one_pow, mul_one]
  obtain ⟨hderiv_tsum, hcont_tsum⟩ := hasDerivAt_tsum_pow hR_pos (le_of_lt hε) hb_geom
  let δ : ℝ := R / 2
  have hδ_pos : 0 < δ := by positivity
  let g : ℂ → ℂ := fun z => w₀ + ∑' n, b n * (z - z₀) ^ n
  let g' : ℂ → ℂ := fun z => ∑' n, (((n + 1 : ℕ) : ℂ) * b (n + 1)) * (z - z₀) ^ n
  refine ⟨δ, g, g', hδ_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [g]
    have hts : ∑' n, b n * (z₀ - z₀) ^ n = 0 := by
      rw [sub_self]
      have hzero : ∀ n, b n * (0 : ℂ) ^ n = 0 := by
        intro n; cases n with
        | zero => simp [b, hb0]
        | succ m => simp
      simp [hzero]
    rw [hts, add_zero]
  · intro z hz
    have hzn : ‖z - z₀‖ < R := by
      have : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      dsimp only [δ] at this; linarith
    have h1 := hderiv_tsum (z - z₀) hzn
    have h2 : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hcomp := h1.comp z h2
    have hadd := hcomp.const_add w₀
    simpa [g, g', Function.comp_def, mul_one] using hadd
  · have hsub : ContinuousOn (fun z : ℂ => z - z₀) (Metric.ball z₀ δ) :=
      (continuous_id.sub continuous_const).continuousOn
    have hmaps : Set.MapsTo (fun z : ℂ => z - z₀) (Metric.ball z₀ δ) {w : ℂ | ‖w‖ < R} := by
      intro z hz
      have : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact lt_trans this (by dsimp only [δ]; linarith)
    exact hcont_tsum.comp hsub hmaps
  · intro z hz
    have hzn : ‖z - z₀‖ < R := by
      have : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      dsimp only [δ] at this; linarith
    have hzero := eval_tsum_eq_zero_of_formal_root hR_pos (le_of_lt hε) hb_geom hmod hzn
    rw [hH_map (z - z₀), add_sub_cancel, Polynomial.eval_comp] at hzero
    simpa [g] using hzero

/-- Divided difference `Q(z, w₁, w₂)` such that `G(z, w₂) - G(z, w₁) = (w₂ - w₁) * Q(z, w₁, w₂)`. -/
private noncomputable def polyDivDiff (G : Polynomial (Polynomial ℂ)) (z w₁ w₂ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    (G.coeff j).eval z * ∑ k ∈ Finset.range j, w₂ ^ k * w₁ ^ (j - 1 - k)

private lemma polyDivDiff_spec (G : Polynomial (Polynomial ℂ)) (z w₁ w₂ : ℂ) :
    (G.map (Polynomial.evalRingHom z)).eval w₂ - (G.map (Polynomial.evalRingHom z)).eval w₁ =
      (w₂ - w₁) * polyDivDiff G z w₁ w₂ := by
  have hpow : ∀ j : ℕ, w₂ ^ j - w₁ ^ j = (w₂ - w₁) * ∑ k ∈ Finset.range j, w₂ ^ k * w₁ ^ (j - 1 - k) := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hsub : m + 1 - 1 - m = 0 := by omega
      rw [hsub, pow_zero, mul_one, mul_add]
      have hterm : ∑ k ∈ Finset.range m, w₂ ^ k * w₁ ^ (m + 1 - 1 - k) =
          w₁ * ∑ k ∈ Finset.range m, w₂ ^ k * w₁ ^ (m - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hexp : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hterm]
      have hmul : (w₂ - w₁) * (w₁ * ∑ k ∈ Finset.range m, w₂ ^ k * w₁ ^ (m - 1 - k)) =
          w₁ * (w₂ ^ m - w₁ ^ m) := by
        calc (w₂ - w₁) * (w₁ * ∑ k ∈ Finset.range m, w₂ ^ k * w₁ ^ (m - 1 - k))
            = w₁ * ((w₂ - w₁) * ∑ k ∈ Finset.range m, w₂ ^ k * w₁ ^ (m - 1 - k)) := by ring
          _ = w₁ * (w₂ ^ m - w₁ ^ m) := by rw [← ih]
      rw [hmul]; ring
  set p := G.map (Polynomial.evalRingHom z)
  have hdeg_p : p.natDegree < G.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (p := p) hdeg_p,
      Polynomial.eval_eq_sum_range' (p := p) hdeg_p,
      ← Finset.sum_sub_distrib]
  dsimp only [polyDivDiff]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj : p.coeff j = (G.coeff j).eval z := Polynomial.coeff_map _ _
  rw [hcj, ← mul_sub, hpow j]; ring

private lemma polyDivDiff_diag (G : Polynomial (Polynomial ℂ)) (z w : ℂ) :
    polyDivDiff G z w w = ((G.map (Polynomial.evalRingHom z)).derivative).eval w := by
  set p := G.map (Polynomial.evalRingHom z)
  have hdeg_p : p.natDegree < G.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  have hd_eq : p.derivative.eval w =
      ∑ j ∈ Finset.range (G.natDegree + 1), p.coeff j * (j : ℂ) * w ^ (j - 1) := by
    have hdeg_d : p.derivative.natDegree < G.natDegree + 1 :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le p) (lt_of_le_of_lt (Nat.sub_le _ _) hdeg_p)
    rw [Polynomial.eval_eq_sum_range' (p := p.derivative) hdeg_d, Finset.sum_range_succ]
    have hlast : p.derivative.coeff G.natDegree = 0 := by
      rw [Polynomial.coeff_derivative]
      have h0 : p.coeff (G.natDegree + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_p
      rw [h0, zero_mul]
    rw [hlast, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_derivative]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [hd_eq]
  dsimp only [polyDivDiff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj : p.coeff j = (G.coeff j).eval z := Polynomial.coeff_map _ _
  rw [hcj, mul_assoc]
  congr 1
  cases j with
  | zero => simp
  | succ m =>
    have hsum : ∑ k ∈ Finset.range (m + 1), w ^ k * w ^ (m + 1 - 1 - k) =
        ∑ _k ∈ Finset.range (m + 1), w ^ m := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add]
      congr 1; omega
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; simp

private lemma continuous_poly_eval_complex (q : ℂ[X]) : Continuous (fun z : ℂ => q.eval z) := by
  have heq : (fun z : ℂ => q.eval z) = fun z => ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * z ^ k := by
    ext z; exact Polynomial.eval_eq_sum_range z
  rw [heq]
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)

private lemma continuous_polyDivDiff (G : Polynomial (Polynomial ℂ)) :
    Continuous (fun p : ℂ × ℂ × ℂ => polyDivDiff G p.1 p.2.1 p.2.2) := by
  unfold polyDivDiff
  refine continuous_finsetSum _ fun j _ => ?_
  refine Continuous.mul ?_ ?_
  · exact (continuous_poly_eval_complex (G.coeff j)).comp continuous_fst
  · refine continuous_finsetSum _ fun k _ => ?_
    exact (continuous_snd.snd.pow k).mul (continuous_snd.fst.pow (j - 1 - k))

/-- Uniqueness of continuous simple-root branches on an open connected set. -/
lemma local_branches_unique_clopen (G : Polynomial (Polynomial ℂ))
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (hr₁ : ∀ z ∈ U, (G.map (Polynomial.evalRingHom z)).eval (f₁ z) = 0)
    (hr₂ : ∀ z ∈ U, (G.map (Polynomial.evalRingHom z)).eval (f₂ z) = 0)
    (hd₁ : ∀ z ∈ U, ((G.map (Polynomial.evalRingHom z)).derivative).eval (f₁ z) ≠ 0)
    {z_pt : ℂ} (hz_pt : z_pt ∈ U) (heq_pt : f₁ z_pt = f₂ z_pt) :
    ∀ z ∈ U, f₁ z = f₂ z := by
  let S_eq : Set ℂ := {z ∈ U | f₁ z = f₂ z}
  let S_ne : Set ℂ := {z ∈ U | f₁ z ≠ f₂ z}
  have hS_ne_open : IsOpen S_ne := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, hne⟩
    have hcont_diff : ContinuousAt (fun w => f₂ w - f₁ w) z :=
      (hf₂.continuousAt (hU_open.mem_nhds hzU)).sub (hf₁.continuousAt (hU_open.mem_nhds hzU))
    have hne' : f₂ z - f₁ z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hmem : {w | f₂ w - f₁ w ≠ 0} ∈ nhds z :=
      hcont_diff.preimage_mem_nhds (isOpen_ne.mem_nhds hne')
    have hmemU : U ∩ {w | f₂ w - f₁ w ≠ 0} ∈ nhds z :=
      Filter.inter_mem (hU_open.mem_nhds hzU) hmem
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmemU
    refine ⟨r, hr_pos, fun w hw => ?_⟩
    obtain ⟨hwU, hwne⟩ := hr_sub hw
    exact ⟨hwU, fun h => hwne (sub_eq_zero.mpr h.symm)⟩
  have hS_eq_open : IsOpen S_eq := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzU, heq⟩
    have hcont_Q : ContinuousAt (fun w => polyDivDiff G w (f₁ w) (f₂ w)) z := by
      have htrip : ContinuousAt (fun w => (w, (f₁ w, f₂ w))) z :=
        continuousAt_id.prodMk
          ((hf₁.continuousAt (hU_open.mem_nhds hzU)).prodMk
            (hf₂.continuousAt (hU_open.mem_nhds hzU)))
      exact (continuous_polyDivDiff G).continuousAt.comp htrip
    have hQz_ne : polyDivDiff G z (f₁ z) (f₂ z) ≠ 0 := by
      rw [← heq, polyDivDiff_diag]
      exact hd₁ z hzU
    have hmem : {w | polyDivDiff G w (f₁ w) (f₂ w) ≠ 0} ∈ nhds z :=
      hcont_Q.preimage_mem_nhds (isOpen_ne.mem_nhds hQz_ne)
    have hmemU : U ∩ {w | polyDivDiff G w (f₁ w) (f₂ w) ≠ 0} ∈ nhds z :=
      Filter.inter_mem (hU_open.mem_nhds hzU) hmem
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmemU
    refine ⟨r, hr_pos, fun w hw => ?_⟩
    obtain ⟨hwU, hwQ⟩ := hr_sub hw
    refine ⟨hwU, ?_⟩
    have hspec := polyDivDiff_spec G w (f₁ w) (f₂ w)
    rw [hr₂ w hwU, hr₁ w hwU, sub_self] at hspec
    have hsub0 : f₂ w - f₁ w = 0 := (mul_eq_zero.mp hspec.symm).resolve_right hwQ
    exact (sub_eq_zero.mp hsub0).symm
  intro z hzU
  by_contra hne
  have hsub : U ⊆ S_eq ∪ S_ne := fun w hw => by
    by_cases h : f₁ w = f₂ w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr ⟨hw, h⟩
  have h1 : (U ∩ S_eq).Nonempty := ⟨z_pt, hz_pt, hz_pt, heq_pt⟩
  have h2 : (U ∩ S_ne).Nonempty := ⟨z, hzU, hzU, hne⟩
  obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ := hU_conn S_eq S_ne hS_eq_open hS_ne_open hsub h1 h2
  exact hwne hweq

set_option maxHeartbeats 800000 in
/-- **Global Analytic Continuation and Cauchy Coefficient Bound for Algebraic Power Series**:
If `G ∈ ℂ[s][Y]` is monic in `Y` of degree `d ≥ 1`, has `s`-degree `≤ D_s` and coefficient norms `≤ H`,
has nonzero `Y`-discriminant `R = Res_Y(G, G_Y)` with no zeros on the punctured disk `0 < ‖z‖ < ρ`
(`0 < ρ ≤ 1`), and `a : ℕ → ℂ` is a formal power-series root of `G`, then for every `j : ℕ`:
`‖a j‖ * ρ ^ j ≤ 1 + (D_s + 1) * H`. -/
theorem complex_branch_archimedean_bound {d D_s : ℕ} (hd : 1 ≤ d) {H ρ : ℝ}
    (hH : 0 ≤ H) (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ 1)
    (G : Polynomial (Polynomial ℂ)) (hdeg : G.natDegree ≤ d) (hmon : G.coeff d = 1)
    (hDs : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hH_bound : ∀ j k, ‖(G.coeff j).coeff k‖ ≤ H)
    (hR_ne : G.resultant G.derivative d (d - 1) ≠ 0)
    (hR_nozero : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → (G.resultant G.derivative d (d - 1)).eval z ≠ 0)
    (a : ℕ → ℂ) (hroot : ∀ M, Polynomial.X ^ M ∣ G.eval (seqTrunc a M)) :
    ∀ j : ℕ, ‖a j‖ * ρ ^ j ≤ 1 + ((D_s + 1 : ℕ) : ℝ) * H := by
  set M_root : ℝ := 1 + ((D_s + 1 : ℕ) : ℝ) * H
  have hM_pos : 0 < M_root := by dsimp only [M_root]; positivity
  set S_rad : Set ℝ := {r : ℝ | 0 ≤ r ∧ r ≤ ρ ∧ ∃ C > 0, ∀ n, ‖a n‖ * r ^ n ≤ C}
  -- Nonempty & positive element via `hensel_general_positive_radius`
  obtain ⟨r₀, C₀, hr₀_pos, hC₀_pos, hr₀_bound⟩ :=
    hensel_general_positive_radius hd G hdeg hR_ne a hroot
  have hmin_mem : min r₀ ρ ∈ S_rad := by
    refine ⟨le_of_lt (lt_min hr₀_pos hρ_pos), min_le_right _ _, C₀, hC₀_pos, fun n => ?_⟩
    calc ‖a n‖ * (min r₀ ρ) ^ n
        ≤ ‖a n‖ * r₀ ^ n := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt (lt_min hr₀_pos hρ_pos)) (min_le_left _ _) n) (norm_nonneg _)
      _ ≤ C₀ := hr₀_bound n
  have hS_ne : S_rad.Nonempty := ⟨min r₀ ρ, hmin_mem⟩
  have hS_bdd : BddAbove S_rad := ⟨ρ, fun _ hr => hr.2.1⟩
  obtain ⟨r_max, hr_max_eq⟩ : ∃ r : ℝ, r = sSup S_rad := ⟨_, rfl⟩
  have hr_max_pos : 0 < r_max := by
    rw [hr_max_eq]; exact lt_of_lt_of_le (lt_min hr₀_pos hρ_pos) (le_csSup hS_bdd hmin_mem)
  have hr_max_le : r_max ≤ ρ := by
    rw [hr_max_eq]; exact csSup_le hS_ne (fun _ hr => hr.2.1)
  -- Helper: for any `0 < r < r_max`, `∀ j, ‖a j‖ * r^j ≤ M_root`.
  have hbound_lt : ∀ r : ℝ, 0 < r → r < r_max → ∀ j : ℕ, ‖a j‖ * r ^ j ≤ M_root := by
    intro r hr_pos hr_lt
    obtain ⟨r', hr'_mem, hr_lt_r'⟩ := exists_lt_of_lt_csSup hS_ne (hr_max_eq ▸ hr_lt)
    obtain ⟨_, hr'_le_ρ, C', hC'_pos, hr'_bound⟩ := hr'_mem
    have hr'_pos : 0 < r' := lt_trans hr_pos hr_lt_r'
    obtain ⟨hderiv, hcont⟩ := hasDerivAt_tsum_pow hr'_pos (le_of_lt hC'_pos) hr'_bound
    let f : ℂ → ℂ := fun z => ∑' n, a n * z ^ n
    let f' : ℂ → ℂ := fun z => ∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n
    have hsum_half : Summable (fun n => ‖a n‖ * (r / 2) ^ n) := by
      have h := summable_norm_pow_of_geom hr'_pos (le_of_lt hC'_pos) hr'_bound
        (z := ((r / 2 : ℝ) : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
      convert h using 1; ext n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine discrete_fourier_coeff_bound (r₁ := r / 2) (r₂ := r) (M := M_root)
      (by positivity) (by linarith) (le_of_lt hM_pos) (F := f) (F' := f') ?_ ?_ ?_ hsum_half ?_
    · intro z _ hzr
      exact hderiv z (lt_of_le_of_lt hzr hr_lt_r')
    · exact hcont.mono (fun z hz => lt_of_le_of_lt hz.2 hr_lt_r')
    · intro z hz
      have hzr' : ‖z‖ < r' := by rw [hz]; exact hr_lt_r'
      have hzero := eval_tsum_eq_zero_of_formal_root hr'_pos (le_of_lt hC'_pos) hr'_bound hroot hzr'
      have hz1 : ‖z‖ ≤ 1 := by rw [hz]; linarith
      exact eval_root_bound_at hd hH G hdeg hmon hDs hH_bound hz1 hzero
    · intro z _; rfl
  -- Taking `r ↑ r_max` yields `∀ j, ‖a j‖ * r_max^j ≤ M_root`.
  have hbound_rmax : ∀ j : ℕ, ‖a j‖ * r_max ^ j ≤ M_root := by
    intro j
    have htend : Filter.Tendsto (fun k : ℕ => ‖a j‖ * ((1 - 1 / ((k + 2 : ℕ) : ℝ)) * r_max) ^ j)
        Filter.atTop (nhds (‖a j‖ * r_max ^ j)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 - 1 / ((k + 2 : ℕ) : ℝ)) * r_max)
          Filter.atTop (nhds ((1 - 0) * r_max)) := by
        refine ((tendsto_const_nhds (x := (1 : ℝ))).sub ?_).mul_const r_max
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine hcomp.congr fun k => ?_
        dsimp only [Function.comp_apply]; push_cast; ring
      rw [sub_zero, one_mul] at h1
      exact (h1.pow j).const_mul ‖a j‖
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun k => ?_)
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hk_gt1 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
    have hfrac_pos : 0 < 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one hk_pos]; exact hk_gt1
    have hfrac_lt1 : 1 - 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
      have : 0 < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
      linarith
    exact hbound_lt _ (mul_pos hfrac_pos hr_max_pos)
      (by nlinarith) j
  -- Prove `r_max = ρ` by contradiction.
  suffices hr_eq : r_max = ρ by
    rw [← hr_eq]; exact hbound_rmax
  by_contra hne
  have hr_lt_ρ : r_max < ρ := lt_of_le_of_ne hr_max_le hne
  -- Analytic function `f` on `Metric.ball 0 r_max`
  obtain ⟨hf_deriv, hf_cont⟩ := hasDerivAt_tsum_pow hr_max_pos (le_of_lt hM_pos) hbound_rmax
  let f : ℂ → ℂ := fun z => ∑' n, a n * z ^ n
  let f' : ℂ → ℂ := fun z => ∑' n, (((n + 1 : ℕ) : ℂ) * a (n + 1)) * z ^ n
  have hf_cont_ball : ContinuousOn f (Metric.ball (0 : ℂ) r_max) := by
    intro z hz
    have hzn : ‖z‖ < r_max := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact (hf_deriv z hzn).continuousAt.continuousWithinAt
  have hf_root : ∀ z ∈ Metric.ball (0 : ℂ) r_max, (G.map (Polynomial.evalRingHom z)).eval (f z) = 0 := by
    intro z hz
    have hzn : ‖z‖ < r_max := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact eval_tsum_eq_zero_of_formal_root hr_max_pos (le_of_lt hM_pos) hbound_rmax hroot hzn
  -- Step 1: For every `z₀` on the sphere `‖z₀‖ = r_max`, build a local extension `(δ, g, g')`
  -- agreeing with `f` on `Metric.ball z₀ δ ∩ Metric.ball 0 r_max`.
  have hlocal : ∀ z₀ ∈ Metric.sphere (0 : ℂ) r_max,
      ∃ (δ : ℝ) (g g' : ℂ → ℂ),
        0 < δ ∧ δ ≤ r_max / 2 ∧ δ ≤ ρ - r_max ∧
        (∀ z ∈ Metric.ball z₀ δ, HasDerivAt g (g' z) z) ∧
        ContinuousOn g' (Metric.ball z₀ δ) ∧
        (∀ z ∈ Metric.ball z₀ δ, (G.map (Polynomial.evalRingHom z)).eval (g z) = 0) ∧
        (∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max, g z = f z) := by
    intro z₀ hz₀
    have hz₀_norm : ‖z₀‖ = r_max := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀
    let u : ℕ → ℂ := fun k => ((1 - 1 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) * z₀
    have hu_norm : ∀ k, ‖u k‖ < r_max := by
      intro k
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk_gt1 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 2)
      have hfrac_pos : 0 < 1 - 1 / ((k + 2 : ℕ) : ℝ) := by
        rw [sub_pos, div_lt_one hk_pos]; exact hk_gt1
      have hfrac_lt1 : 1 - 1 / ((k + 2 : ℕ) : ℝ) < 1 := by
        have : 0 < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
        linarith
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hfrac_pos), hz₀_norm]
      nlinarith
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds z₀) := by
      have h1 : Filter.Tendsto (fun k : ℕ => ((1 - 1 / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ))
          Filter.atTop (nhds ((1 : ℝ) : ℂ)) := by
        have hcomp : Filter.Tendsto (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h0.congr fun k => ?_
          dsimp only [Function.comp_apply]; push_cast; ring
        have hr : Filter.Tendsto (fun k : ℕ => 1 - 1 / ((k + 2 : ℕ) : ℝ))
            Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcomp
        rw [sub_zero] at hr
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa [u] using h1.mul_const z₀
    have hfu_mem : ∀ k, f (u k) ∈ Metric.closedBall (0 : ℂ) M_root := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      have hzero := eval_tsum_eq_zero_of_formal_root hr_max_pos (le_of_lt hM_pos) hbound_rmax hroot (hu_norm k)
      have hu1 : ‖u k‖ ≤ 1 := le_of_lt (lt_of_lt_of_le (hu_norm k) (le_trans hr_max_le hρ_le1))
      exact eval_root_bound_at hd hH G hdeg hmon hDs hH_bound hu1 hzero
    obtain ⟨w₀, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) M_root).tendsto_subseq hfu_mem
    have huφ_tend : Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds z₀) :=
      hu_tend.comp hφ_mono.tendsto_atTop
    have hw₀ : (G.map (Polynomial.evalRingHom z₀)).eval w₀ = 0 := by
      have hcont_G : Continuous (fun p : ℂ × ℂ => (G.map (Polynomial.evalRingHom p.1)).eval p.2) := by
        have heq : ∀ p : ℂ × ℂ, (G.map (Polynomial.evalRingHom p.1)).eval p.2 =
            ∑ j ∈ Finset.range (G.natDegree + 1), (G.coeff j).eval p.1 * p.2 ^ j := by
          intro p
          rw [Polynomial.eval_eq_sum_range' (p := G.map (Polynomial.evalRingHom p.1))
                (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Polynomial.coeff_map]; rfl
        simp_rw [heq]
        refine continuous_finsetSum _ fun j _ =>
          ((continuous_poly_eval_complex (G.coeff j)).comp continuous_fst).mul (continuous_snd.pow j)
      have htend0 : Filter.Tendsto
          (fun k => (G.map (Polynomial.evalRingHom (u (φ k)))).eval (f (u (φ k))))
          Filter.atTop (nhds ((G.map (Polynomial.evalRingHom z₀)).eval w₀)) :=
        hcont_G.continuousAt.tendsto.comp (huφ_tend.prodMk_nhds hφ_tend)
      have hconst0 : (fun k => (G.map (Polynomial.evalRingHom (u (φ k)))).eval (f (u (φ k)))) = fun _ => 0 := by
        ext k
        exact eval_tsum_eq_zero_of_formal_root hr_max_pos (le_of_lt hM_pos) hbound_rmax hroot (hu_norm (φ k))
      rw [hconst0] at htend0
      exact tendsto_nhds_unique htend0 tendsto_const_nhds
    have hRz₀ : (G.resultant G.derivative d (d - 1)).eval z₀ ≠ 0 :=
      hR_nozero z₀ (by rw [hz₀_norm]; exact hr_max_pos) (by rw [hz₀_norm]; exact hr_lt_ρ)
    have hderiv₀ : ((G.map (Polynomial.evalRingHom z₀)).derivative).eval w₀ ≠ 0 :=
      deriv_eval_ne_zero_of_resultant_ne_zero hd G hdeg hRz₀ hw₀
    obtain ⟨δ₀, g, g', hδ₀_pos, hgz₀, hg_deriv, hg'_cont, hg_root⟩ :=
      simple_root_branch_at G z₀ w₀ hw₀ hderiv₀
    let δ : ℝ := min δ₀ (min (r_max / 2) (ρ - r_max))
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min (by positivity) (by linarith))
    have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    have hδ_le_half : δ ≤ r_max / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_gap : δ ≤ ρ - r_max := le_trans (min_le_right _ _) (min_le_right _ _)
    have hball_sub : Metric.ball z₀ δ ⊆ Metric.ball z₀ δ₀ := Metric.ball_subset_ball hδ_le_δ₀
    -- Find a point `u (φ k)` in `Metric.ball z₀ δ ∩ Metric.ball 0 r_max` where `g` and `f` agree.
    have hg_cont_at : ContinuousAt g z₀ := (hg_deriv z₀ (Metric.mem_ball_self hδ₀_pos)).continuousAt
    have hgφ_tend : Filter.Tendsto (fun k => g (u (φ k))) Filter.atTop (nhds w₀) := by
      rw [← hgz₀]; exact hg_cont_at.tendsto.comp huφ_tend
    have hQφ_tend : Filter.Tendsto (fun k => polyDivDiff G (u (φ k)) (g (u (φ k))) (f (u (φ k))))
        Filter.atTop (nhds (polyDivDiff G z₀ w₀ w₀)) :=
      (continuous_polyDivDiff G).continuousAt.tendsto.comp
        (huφ_tend.prodMk_nhds (hgφ_tend.prodMk_nhds hφ_tend))
    have hQz₀_ne : polyDivDiff G z₀ w₀ w₀ ≠ 0 := by rw [polyDivDiff_diag]; exact hderiv₀
    have hev_ball : ∀ᶠ k in Filter.atTop, u (φ k) ∈ Metric.ball z₀ δ :=
      huφ_tend (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have hev_Q : ∀ᶠ k in Filter.atTop, polyDivDiff G (u (φ k)) (g (u (φ k))) (f (u (φ k))) ≠ 0 :=
      hQφ_tend (isOpen_ne.mem_nhds hQz₀_ne)
    obtain ⟨k₀, hk₀_ball, hk₀_Q⟩ := (hev_ball.and hev_Q).exists
    set z_pt := u (φ k₀)
    have hz_pt_in : z_pt ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max :=
      ⟨hk₀_ball, by simpa [Metric.mem_ball, dist_zero_right] using hu_norm (φ k₀)⟩
    have hgf_pt : g z_pt = f z_pt := by
      have hspec := polyDivDiff_spec G z_pt (g z_pt) (f z_pt)
      rw [hf_root z_pt hz_pt_in.2, hg_root z_pt (hball_sub hz_pt_in.1), sub_self] at hspec
      have hsub0 := (mul_eq_zero.mp hspec.symm).resolve_right hk₀_Q
      exact (sub_eq_zero.mp hsub0).symm
    -- By `local_branches_unique_clopen` on the convex open set `ball z₀ δ ∩ ball 0 r_max`, `g = f` there.
    have hU_open : IsOpen (Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hU_conn : IsPreconnected (Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max) :=
      ((convex_ball z₀ δ).inter (convex_ball (0 : ℂ) r_max)).isPreconnected
    have hg_cont_U : ContinuousOn g (Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max) := fun z hz =>
      (hg_deriv z (hball_sub hz.1)).continuousAt.continuousWithinAt
    have hg_deriv_ne : ∀ z ∈ Metric.ball z₀ δ ∩ Metric.ball (0 : ℂ) r_max,
        ((G.map (Polynomial.evalRingHom z)).derivative).eval (g z) ≠ 0 := by
      intro z hz
      have hdz : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
      have hzn_pos : 0 < ‖z‖ := by
        have htri : ‖z₀‖ - ‖z‖ ≤ ‖z₀ - z‖ := norm_sub_norm_le z₀ z
        rw [norm_sub_rev, hz₀_norm] at htri
        linarith
      have hzn_lt : ‖z‖ < ρ := by
        have htri : ‖z‖ - ‖z₀‖ ≤ ‖z - z₀‖ := norm_sub_norm_le z z₀
        rw [hz₀_norm] at htri
        linarith
      exact deriv_eval_ne_zero_of_resultant_ne_zero hd G hdeg
        (hR_nozero z hzn_pos hzn_lt) (hg_root z (hball_sub hz.1))
    have hgf_eq := local_branches_unique_clopen G hU_open hU_conn hg_cont_U
      (hf_cont_ball.mono Set.inter_subset_right)
      (fun z hz => hg_root z (hball_sub hz.1))
      (fun z hz => hf_root z hz.2)
      hg_deriv_ne hz_pt_in hgf_pt
    exact ⟨δ, g, g', hδ_pos, hδ_le_half, hδ_le_gap,
      fun z hz => hg_deriv z (hball_sub hz),
      hg'_cont.mono hball_sub,
      fun z hz => hg_root z (hball_sub hz),
      hgf_eq⟩
  -- Step 2: Choose `(δ, g, g')` for each `z₀ ∈ sphere 0 r_max` and extract a finite subcover `T`.
  classical
  choose δ_fn g_fn g'_fn hδ_pos hδ_half hδ_gap hg_deriv hg'_cont hg_root hgf_eq using hlocal
  -- Define totalized functions on all `ℂ` via `dite` so `elim_nhds_subcover` has a clean type
  let rad : ℂ → ℝ := fun z₀ =>
    if h : z₀ ∈ Metric.sphere (0 : ℂ) r_max then δ_fn z₀ h else 1
  have hrad_pos : ∀ z₀, 0 < rad z₀ := fun z₀ => by
    dsimp only [rad]; split_ifs with h
    · exact hδ_pos z₀ h
    · exact one_pos
  obtain ⟨T, hT_sub, hT_cov⟩ :=
    (isCompact_sphere (0 : ℂ) r_max).elim_nhds_subcover
      (fun z₀ => Metric.ball z₀ (rad z₀ / 2))
      (fun z₀ _ => Metric.ball_mem_nhds z₀ (half_pos (hrad_pos z₀)))
  have hT_ne : T.Nonempty := by
    have hpt : (r_max : ℂ) ∈ Metric.sphere (0 : ℂ) r_max := by
      simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hr_max_pos]
    have hmem := hT_cov hpt
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨z₀, hz₀T, _⟩ := hmem
    exact ⟨z₀, hz₀T⟩
  let δ_min : ℝ := T.inf' hT_ne (fun z₀ => rad z₀ / 2)
  have hδ_min_pos : 0 < δ_min := by
    dsimp only [δ_min]
    rw [Finset.lt_inf'_iff]
    intro z₀ _
    exact half_pos (hrad_pos z₀)
  have hδ_min_le : ∀ z₀ ∈ T, δ_min ≤ rad z₀ / 2 := fun z₀ hz₀ => Finset.inf'_le _ hz₀
  have hδ_min_le_quarter : δ_min ≤ r_max / 4 := by
    obtain ⟨z₀, hz₀T⟩ := hT_ne
    have h1 := hδ_min_le z₀ hz₀T
    have hz₀S : z₀ ∈ Metric.sphere (0 : ℂ) r_max := hT_sub z₀ hz₀T
    have hrad_eq : rad z₀ = δ_fn z₀ hz₀S := dif_pos hz₀S
    have h2 := hδ_half z₀ hz₀S
    linarith
  let r_new : ℝ := min (r_max + δ_min / 8) ((r_max + ρ) / 2)
  let r_open : ℝ := r_max + δ_min / 4
  have hr_new_gt : r_max < r_new := lt_min (by linarith) (by linarith)
  have hr_new_lt_open : r_new < r_open := lt_of_le_of_lt (min_le_left _ _) (by dsimp only [r_open]; linarith)
  have hr_new_lt_ρ : r_new < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 3: Compatibility of local branches `g_fn` on pairwise overlaps inside `ball 0 r_open`.
  have hoverlap : ∀ (z₁ : ℂ) (hz₁ : z₁ ∈ T) (z₂ : ℂ) (hz₂ : z₂ ∈ T) (z : ℂ),
      z ∈ Metric.ball z₁ (3 * rad z₁ / 4) →
      z ∈ Metric.ball z₂ (3 * rad z₂ / 4) →
      ‖z‖ < r_open →
      g_fn z₁ (hT_sub z₁ hz₁) z = g_fn z₂ (hT_sub z₂ hz₂) z := by
    intro z₁ hz₁ z₂ hz₂ z hz_b1 hz_b2 hz_open
    have hS1 := hT_sub z₁ hz₁
    have hS2 := hT_sub z₂ hz₂
    have hrad1 : rad z₁ = δ_fn z₁ hS1 := dif_pos hS1
    have hrad2 : rad z₂ = δ_fn z₂ hS2 := dif_pos hS2
    have h1_ball : z ∈ Metric.ball z₁ (δ_fn z₁ hS1) := by
      have h := Metric.mem_ball.mp hz_b1
      rw [Metric.mem_ball, hrad1] at *
      have := hδ_pos z₁ hS1; linarith
    have h2_ball : z ∈ Metric.ball z₂ (δ_fn z₂ hS2) := by
      have h := Metric.mem_ball.mp hz_b2
      rw [Metric.mem_ball, hrad2] at *
      have := hδ_pos z₂ hS2; linarith
    by_cases hlt : ‖z‖ < r_max
    · have hzD : z ∈ Metric.ball (0 : ℂ) r_max := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      rw [hgf_eq z₁ hS1 z ⟨h1_ball, hzD⟩, hgf_eq z₂ hS2 z ⟨h2_ball, hzD⟩]
    · push Not at hlt
      -- Radial pullback `z'` inside `ball 0 r_max ∩ ball z₁ δ₁ ∩ ball z₂ δ₂`
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr_max_pos hlt
      let z' : ℂ := (((r_max - δ_min / 8) / ‖z‖ : ℝ) : ℂ) * z
      have hr_pull_pos : 0 < r_max - δ_min / 8 := by linarith
      have hz'_norm : ‖z'‖ = r_max - δ_min / 8 := by
        dsimp only [z']
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (le_of_lt hr_pull_pos) (le_of_lt hz_pos)),
            div_mul_cancel₀ _ (ne_of_gt hz_pos)]
      have hz'_in_D : z' ∈ Metric.ball (0 : ℂ) r_max := by
        rw [Metric.mem_ball, dist_zero_right, hz'_norm]; linarith
      have hzz'_dist : ‖z' - z‖ < 3 * δ_min / 8 := by
        have hfac : z' - z = ((((r_max - δ_min / 8) / ‖z‖ - 1 : ℝ) : ℂ)) * z := by
          dsimp only [z']; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_real]
        have hneg : (r_max - δ_min / 8) / ‖z‖ - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hz_pos]; linarith
        rw [Real.norm_of_nonpos hneg, neg_sub]
        have heq : (1 - (r_max - δ_min / 8) / ‖z‖) * ‖z‖ = ‖z‖ - (r_max - δ_min / 8) := by
          field_simp [ne_of_gt hz_pos]
        rw [heq]; dsimp only [r_open] at hz_open; linarith
      have hz'_b1 : z' ∈ Metric.ball z₁ (δ_fn z₁ hS1) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖z' - z₁‖ ≤ ‖z' - z‖ + ‖z - z₁‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z' - z) (z - z₁)
        have h1 : ‖z - z₁‖ < 3 * rad z₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b1
        have h2 := hδ_min_le z₁ hz₁
        rw [hrad1] at h1 h2
        linarith
      have hz'_b2 : z' ∈ Metric.ball z₂ (δ_fn z₂ hS2) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖z' - z₂‖ ≤ ‖z' - z‖ + ‖z - z₂‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z' - z) (z - z₂)
        have h1 : ‖z - z₂‖ < 3 * rad z₂ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_b2
        have h2 := hδ_min_le z₂ hz₂
        rw [hrad2] at h1 h2
        linarith
      have heq_z' : g_fn z₁ hS1 z' = g_fn z₂ hS2 z' := by
        rw [hgf_eq z₁ hS1 z' ⟨hz'_b1, hz'_in_D⟩, hgf_eq z₂ hS2 z' ⟨hz'_b2, hz'_in_D⟩]
      have hV_open : IsOpen (Metric.ball z₁ (δ_fn z₁ hS1) ∩ Metric.ball z₂ (δ_fn z₂ hS2)) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hV_conn : IsPreconnected (Metric.ball z₁ (δ_fn z₁ hS1) ∩ Metric.ball z₂ (δ_fn z₂ hS2)) :=
        ((convex_ball z₁ (δ_fn z₁ hS1)).inter (convex_ball z₂ (δ_fn z₂ hS2))).isPreconnected
      have hg1_cont : ContinuousOn (g_fn z₁ hS1) (Metric.ball z₁ (δ_fn z₁ hS1) ∩ Metric.ball z₂ (δ_fn z₂ hS2)) :=
        fun w hw => (hg_deriv z₁ hS1 w hw.1).continuousAt.continuousWithinAt
      have hg2_cont : ContinuousOn (g_fn z₂ hS2) (Metric.ball z₁ (δ_fn z₁ hS1) ∩ Metric.ball z₂ (δ_fn z₂ hS2)) :=
        fun w hw => (hg_deriv z₂ hS2 w hw.2).continuousAt.continuousWithinAt
      have hg1_dne : ∀ w ∈ Metric.ball z₁ (δ_fn z₁ hS1) ∩ Metric.ball z₂ (δ_fn z₂ hS2),
          ((G.map (Polynomial.evalRingHom w)).derivative).eval (g_fn z₁ hS1 w) ≠ 0 := by
        intro w hw
        have hdw : ‖w - z₁‖ < δ_fn z₁ hS1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
        have hz1_norm : ‖z₁‖ = r_max := by simpa [Metric.mem_sphere, dist_zero_right] using hS1
        have hwn_pos : 0 < ‖w‖ := by
          have htri : ‖z₁‖ - ‖w‖ ≤ ‖z₁ - w‖ := norm_sub_norm_le z₁ w
          rw [norm_sub_rev, hz1_norm] at htri
          have := hδ_half z₁ hS1; linarith
        have hwn_lt : ‖w‖ < ρ := by
          have htri : ‖w‖ - ‖z₁‖ ≤ ‖w - z₁‖ := norm_sub_norm_le w z₁
          rw [hz1_norm] at htri
          have := hδ_gap z₁ hS1; linarith
        exact deriv_eval_ne_zero_of_resultant_ne_zero hd G hdeg
          (hR_nozero w hwn_pos hwn_lt) (hg_root z₁ hS1 w hw.1)
      exact local_branches_unique_clopen G hV_open hV_conn hg1_cont hg2_cont
        (fun w hw => hg_root z₁ hS1 w hw.1) (fun w hw => hg_root z₂ hS2 w hw.2)
        hg1_dne ⟨hz'_b1, hz'_b2⟩ heq_z' z ⟨h1_ball, h2_ball⟩
  -- Step 4: Every point `z` with `r_max ≤ ‖z‖ < r_open` lies in `ball z₀ (3 * rad z₀ / 4)` for some `z₀ ∈ T`.
  have hcov_ann : ∀ z : ℂ, r_max ≤ ‖z‖ → ‖z‖ < r_open →
      ∃ z₀ ∈ T, z ∈ Metric.ball z₀ (3 * rad z₀ / 4) := by
    intro z hge hlt
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr_max_pos hge
    let z_rad : ℂ := ((r_max / ‖z‖ : ℝ) : ℂ) * z
    have hz_rad_S : z_rad ∈ Metric.sphere (0 : ℂ) r_max := by
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [z_rad]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (le_of_lt hr_max_pos) (le_of_lt hz_pos)),
          div_mul_cancel₀ _ (ne_of_gt hz_pos)]
    have hmem := hT_cov hz_rad_S
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨z₀, hz₀T, hz_rad_b⟩ := hmem
    refine ⟨z₀, hz₀T, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖z_rad - z₀‖ < rad z₀ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_rad_b
    have h2 : ‖z - z_rad‖ < δ_min / 4 := by
      have hfac : z - z_rad = (((1 - r_max / ‖z‖ : ℝ) : ℂ)) * z := by
        dsimp only [z_rad]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real]
      have hnn : 0 ≤ 1 - r_max / ‖z‖ := by rw [sub_nonneg, div_le_one hz_pos]; exact hge
      rw [Real.norm_of_nonneg hnn]
      have heq : (1 - r_max / ‖z‖) * ‖z‖ = ‖z‖ - r_max := by field_simp [ne_of_gt hz_pos]
      rw [heq]; dsimp only [r_open] at hlt; linarith
    have h3 := hδ_min_le z₀ hz₀T
    have htri : ‖z - z₀‖ ≤ ‖z - z_rad‖ + ‖z_rad - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - z_rad) (z_rad - z₀)
    linarith
  -- Step 5: Patch `f` and `{g_fn z₀ | z₀ ∈ T}` into global `F, F'` on `ball 0 r_open`.
  let F : ℂ → ℂ := fun z =>
    if ‖z‖ < r_max then f z
    else if h : ∃ z₀ ∈ T, z ∈ Metric.ball z₀ (3 * rad z₀ / 4) then
      g_fn h.choose (hT_sub h.choose h.choose_spec.1) z
    else 0
  let F' : ℂ → ℂ := fun z =>
    if ‖z‖ < r_max then f' z
    else if h : ∃ z₀ ∈ T, z ∈ Metric.ball z₀ (3 * rad z₀ / 4) then
      g'_fn h.choose (hT_sub h.choose h.choose_spec.1) z
    else 0
  have hF_agree_ball : ∀ (z₀ : ℂ) (hz₀ : z₀ ∈ T) (u : ℂ),
      u ∈ Metric.ball z₀ (3 * rad z₀ / 4) → ‖u‖ < r_open →
      F u = g_fn z₀ (hT_sub z₀ hz₀) u := by
    intro z₀ hz₀ u hu_b hu_open
    have hS0 := hT_sub z₀ hz₀
    have hrad0 : rad z₀ = δ_fn z₀ hS0 := dif_pos hS0
    have hu_b' : u ∈ Metric.ball z₀ (δ_fn z₀ hS0) := by
      have h := Metric.mem_ball.mp hu_b
      rw [Metric.mem_ball, hrad0] at *; have := hδ_pos z₀ hS0; linarith
    dsimp only [F]
    split_ifs with hlt hex
    · have huD : u ∈ Metric.ball (0 : ℂ) r_max := by simpa [Metric.mem_ball, dist_zero_right] using hlt
      exact (hgf_eq z₀ hS0 u ⟨hu_b', huD⟩).symm
    · exact hoverlap hex.choose hex.choose_spec.1 z₀ hz₀ u hex.choose_spec.2 hu_b hu_open
    · exact absurd ⟨z₀, hz₀, hu_b⟩ hex
  have hF_deriv : ∀ z : ℂ, r_max / 2 ≤ ‖z‖ → ‖z‖ ≤ r_new → HasDerivAt F (F' z) z := by
    intro z _ hzr
    by_cases hlt : ‖z‖ < r_max
    · have hev : F =ᶠ[nhds z] f := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := r_max)).mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt)] with u hu
        have hun : ‖u‖ < r_max := by simpa [Metric.mem_ball, dist_zero_right] using hu
        simp only [F, hun, ↓reduceIte]
      have hF'z : F' z = f' z := by simp only [F', hlt, ↓reduceIte]
      rw [hF'z]
      exact (hf_deriv z hlt).congr_of_eventuallyEq hev
    · push Not at hlt
      have hz_open : ‖z‖ < r_open := lt_of_le_of_lt hzr hr_new_lt_open
      obtain ⟨z₀, hz₀T, hz_b⟩ := hcov_ann z hlt hz_open
      have hS0 := hT_sub z₀ hz₀T
      have hrad0 : rad z₀ = δ_fn z₀ hS0 := dif_pos hS0
      have hU_mem : Metric.ball z₀ (3 * rad z₀ / 4) ∩ Metric.ball (0 : ℂ) r_open ∈ nhds z :=
        (Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
          ⟨hz_b, by simpa [Metric.mem_ball, dist_zero_right] using hz_open⟩
      have hev : F =ᶠ[nhds z] g_fn z₀ hS0 := by
        filter_upwards [hU_mem] with u hu
        exact hF_agree_ball z₀ hz₀T u hu.1 (by simpa [Metric.mem_ball, dist_zero_right] using hu.2)
      have hz_b' : z ∈ Metric.ball z₀ (δ_fn z₀ hS0) := by
        have h := Metric.mem_ball.mp hz_b
        rw [Metric.mem_ball, hrad0] at *; have := hδ_pos z₀ hS0; linarith
      have hd1 : HasDerivAt F (g'_fn z₀ hS0 z) z := (hg_deriv z₀ hS0 z hz_b').congr_of_eventuallyEq hev
      -- Show `F' z = g'_fn z₀ hS0 z` using uniqueness of derivatives on the overlap
      have hF'z_eq : F' z = g'_fn z₀ hS0 z := by
        have hnotlt : ¬ ‖z‖ < r_max := not_lt.mpr hlt
        have hex : ∃ z₁ ∈ T, z ∈ Metric.ball z₁ (3 * rad z₁ / 4) := ⟨z₀, hz₀T, hz_b⟩
        have hF'z : F' z = g'_fn hex.choose (hT_sub hex.choose hex.choose_spec.1) z := by
          dsimp only [F']; rw [if_neg hnotlt]; exact dif_pos hex
        rw [hF'z]
        set z₁ := hex.choose
        have hz₁T : z₁ ∈ T := hex.choose_spec.1
        have hz_b1 : z ∈ Metric.ball z₁ (3 * rad z₁ / 4) := hex.choose_spec.2
        have hS1 := hT_sub z₁ hz₁T
        have hrad1 : rad z₁ = δ_fn z₁ hS1 := dif_pos hS1
        have hV_mem : Metric.ball z₁ (3 * rad z₁ / 4) ∩ Metric.ball (0 : ℂ) r_open ∈ nhds z :=
          (Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
            ⟨hz_b1, by simpa [Metric.mem_ball, dist_zero_right] using hz_open⟩
        have hev1 : F =ᶠ[nhds z] g_fn z₁ hS1 := by
          filter_upwards [hV_mem] with u hu
          exact hF_agree_ball z₁ hz₁T u hu.1 (by simpa [Metric.mem_ball, dist_zero_right] using hu.2)
        have hz_b1' : z ∈ Metric.ball z₁ (δ_fn z₁ hS1) := by
          have h := Metric.mem_ball.mp hz_b1
          rw [Metric.mem_ball, hrad1] at *; have := hδ_pos z₁ hS1; linarith
        have hd2 : HasDerivAt F (g'_fn z₁ hS1 z) z := (hg_deriv z₁ hS1 z hz_b1').congr_of_eventuallyEq hev1
        exact hd2.unique hd1
      rw [hF'z_eq]
      exact hd1
  -- Show `F'` agrees with `g'_fn z₀ hS0` on `ball z₀ (3 * rad z₀ / 4) ∩ ball 0 r_open`
  have hF'_cont : ContinuousOn F' {z : ℂ | r_max / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r_new} := by
    intro z ⟨_, hzr⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hlt : ‖z‖ < r_max
    · have hev : F' =ᶠ[nhds z] f' := by
        filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := r_max)).mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt)] with u hu
        have hun : ‖u‖ < r_max := by simpa [Metric.mem_ball, dist_zero_right] using hu
        simp only [F', hun, ↓reduceIte]
      have hset_eq : {w : ℂ | ‖w‖ < r_max} = Metric.ball (0 : ℂ) r_max := by
        ext w; simp [Metric.mem_ball, dist_zero_right]
      have hcf' : ContinuousAt f' z :=
        (hset_eq ▸ hf_cont).continuousAt ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := r_max)).mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
      exact hcf'.congr hev.symm
    · push Not at hlt
      have hz_open : ‖z‖ < r_open := lt_of_le_of_lt hzr hr_new_lt_open
      obtain ⟨z₀, hz₀T, hz_b⟩ := hcov_ann z hlt hz_open
      have hS0 := hT_sub z₀ hz₀T
      have hrad0 : rad z₀ = δ_fn z₀ hS0 := dif_pos hS0
      have hU_open : IsOpen (Metric.ball z₀ (3 * rad z₀ / 4) ∩ Metric.ball (0 : ℂ) r_open) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have hU_mem : Metric.ball z₀ (3 * rad z₀ / 4) ∩ Metric.ball (0 : ℂ) r_open ∈ nhds z :=
        hU_open.mem_nhds ⟨hz_b, by simpa [Metric.mem_ball, dist_zero_right] using hz_open⟩
      have hev' : F' =ᶠ[nhds z] g'_fn z₀ hS0 := by
        filter_upwards [hU_mem] with u hu
        have hu_open : ‖u‖ < r_open := by simpa [Metric.mem_ball, dist_zero_right] using hu.2
        have hu_b' : u ∈ Metric.ball z₀ (δ_fn z₀ hS0) := by
          have h := Metric.mem_ball.mp hu.1
          rw [Metric.mem_ball, hrad0] at *; have := hδ_pos z₀ hS0; linarith
        have hevF_u : F =ᶠ[nhds u] g_fn z₀ hS0 := by
          filter_upwards [hU_open.mem_nhds hu] with v hv
          exact hF_agree_ball z₀ hz₀T v hv.1 (by simpa [Metric.mem_ball, dist_zero_right] using hv.2)
        have hd_g0 : HasDerivAt F (g'_fn z₀ hS0 u) u :=
          (hg_deriv z₀ hS0 u hu_b').congr_of_eventuallyEq hevF_u
        by_cases hult : ‖u‖ < r_max
        · have hevF_f : F =ᶠ[nhds u] f := by
            filter_upwards [(Metric.isOpen_ball (x := (0 : ℂ)) (ε := r_max)).mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hult)] with v hv
            have hvn : ‖v‖ < r_max := by simpa [Metric.mem_ball, dist_zero_right] using hv
            simp only [F, hvn, ↓reduceIte]
          have hd_f : HasDerivAt F (f' u) u := (hf_deriv u hult).congr_of_eventuallyEq hevF_f
          have hF'u : F' u = f' u := by simp only [F', hult, ↓reduceIte]
          rw [hF'u]
          exact hd_f.unique hd_g0
        · have hex : ∃ z₁ ∈ T, u ∈ Metric.ball z₁ (3 * rad z₁ / 4) := ⟨z₀, hz₀T, hu.1⟩
          have hF'u : F' u = g'_fn hex.choose (hT_sub hex.choose hex.choose_spec.1) u := by
            dsimp only [F']; rw [if_neg hult]; exact dif_pos hex
          rw [hF'u]
          set z₁ := hex.choose
          have hz₁T : z₁ ∈ T := hex.choose_spec.1
          have hS1 := hT_sub z₁ hz₁T
          have hrad1 : rad z₁ = δ_fn z₁ hS1 := dif_pos hS1
          have hu_b1' : u ∈ Metric.ball z₁ (δ_fn z₁ hS1) := by
            have h := Metric.mem_ball.mp hex.choose_spec.2
            rw [Metric.mem_ball, hrad1] at *; have := hδ_pos z₁ hS1; linarith
          have hevF_1 : F =ᶠ[nhds u] g_fn z₁ hS1 := by
            filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
              ⟨hex.choose_spec.2, hu.2⟩] with v hv
            exact hF_agree_ball z₁ hz₁T v hv.1 (by simpa [Metric.mem_ball, dist_zero_right] using hv.2)
          have hd_1 : HasDerivAt F (g'_fn z₁ hS1 u) u :=
            (hg_deriv z₁ hS1 u hu_b1').congr_of_eventuallyEq hevF_1
          exact hd_1.unique hd_g0
      have hz_b' : z ∈ Metric.ball z₀ (δ_fn z₀ hS0) := by
        have h := Metric.mem_ball.mp hz_b
        rw [Metric.mem_ball, hrad0] at *; have := hδ_pos z₀ hS0; linarith
      have hcg' : ContinuousAt (g'_fn z₀ hS0) z :=
        (hg'_cont z₀ hS0).continuousAt (Metric.isOpen_ball.mem_nhds hz_b')
      exact hcg'.congr hev'.symm
  -- Step 6: Apply `discrete_fourier_coeff_bound` on `[r_max / 2, r_new]`.
  have hsum_half : Summable (fun n => ‖a n‖ * (r_max / 2) ^ n) := by
    have h := summable_norm_pow_of_geom hr_max_pos (le_of_lt hM_pos) hbound_rmax
      (z := ((r_max / 2 : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
    convert h using 1; ext n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbound_rnew : ∀ j : ℕ, ‖a j‖ * r_new ^ j ≤ M_root := by
    refine discrete_fourier_coeff_bound (r₁ := r_max / 2) (r₂ := r_new) (M := M_root)
      (by positivity) (by linarith) (le_of_lt hM_pos) (F := F) (F' := F') hF_deriv hF'_cont ?_ hsum_half ?_
    · intro z hz
      have hz_open : ‖z‖ < r_open := by rw [hz]; exact hr_new_lt_open
      have hz_ge : r_max ≤ ‖z‖ := by rw [hz]; exact le_of_lt hr_new_gt
      obtain ⟨z₀, hz₀T, hz_b⟩ := hcov_ann z hz_ge hz_open
      have hS0 := hT_sub z₀ hz₀T
      have hrad0 : rad z₀ = δ_fn z₀ hS0 := dif_pos hS0
      have hz_b' : z ∈ Metric.ball z₀ (δ_fn z₀ hS0) := by
        have h := Metric.mem_ball.mp hz_b
        rw [Metric.mem_ball, hrad0] at *; have := hδ_pos z₀ hS0; linarith
      rw [hF_agree_ball z₀ hz₀T z hz_b hz_open]
      have hz1 : ‖z‖ ≤ 1 := by rw [hz]; linarith
      exact eval_root_bound_at hd hH G hdeg hmon hDs hH_bound hz1 (hg_root z₀ hS0 z hz_b')
    · intro z hz
      have hlt : ‖z‖ < r_max := by rw [hz]; linarith
      simp only [F, hlt, ↓reduceIte, f]
  -- Contradiction: `r_new ∈ S_rad` but `r_new > r_max = sSup S_rad`.
  have hr_new_mem : r_new ∈ S_rad :=
    ⟨by linarith, le_of_lt hr_new_lt_ρ, M_root, hM_pos, hbound_rnew⟩
  have hr_new_le : r_new ≤ r_max := by rw [hr_max_eq]; exact le_csSup hS_bdd hr_new_mem
  linarith

end GlobalContinuation

/-!
### Section 4: Explicit Polynomial-Bit-Size Archimedean Bound and Integer `Y`-Discriminant
-/

section ExplicitArchimedeanBound

/-- **Explicit Archimedean Bound for Constant-Leading-Coefficient Algebraic Power Series**:
Combines `complex_resultant_coeff_bound`, `cauchy_nonzero_root_lower_bound_complex`, and
`complex_branch_archimedean_bound` into a single explicit exponential-in-`n` (polynomial-bit-size)
bound on the power-series coefficients `a n`.

Given `G ∈ ℂ[s][Y]` with `Y`-degree `≤ d` (`d ≥ 1`), constant leading coefficient `G.coeff d = C c`
with `1 ≤ ‖c‖`, `s`-degree `≤ D_s`, coefficient norms `≤ H` (`1 ≤ H`), nonzero `Y`-discriminant
`R := G.resultant G.derivative d (d - 1) ≠ 0`, and a lower bound `0 < c_low ≤ ‖R.coeff ν‖` on the
lowest nonzero coefficient of `R` (e.g., `c_low = 1` when `R` has integer coefficients), every
formal power-series root `a : ℕ → ℂ` of `G` obeys:
`‖a n‖ ≤ (1 + (D_s + 1) * H) * (1 + M_R / c_low) ^ n`,
where `M_R = (2 * d - 1)! * (d * (D_s + 1) * H) ^ (2 * d - 1)`. -/
theorem complex_branch_archimedean_bound_explicit {d D_s : ℕ} (hd : 1 ≤ d)
    {H c_low : ℝ} (hH : 1 ≤ H) (hc_low_pos : 0 < c_low)
    (G : Polynomial (Polynomial ℂ)) (hdeg : G.natDegree ≤ d)
    {c : ℂ} (hc_norm : 1 ≤ ‖c‖) (hlc : G.coeff d = Polynomial.C c)
    (hDs : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hH_bound : ∀ j k, ‖(G.coeff j).coeff k‖ ≤ H)
    {ν : ℕ} (hR_lowest : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hR_below : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hR_low_bound : c_low ≤ ‖(G.resultant G.derivative d (d - 1)).coeff ν‖)
    (a : ℕ → ℂ) (hroot : ∀ M, Polynomial.X ^ M ∣ G.eval (seqTrunc a M)) :
    let M_R : ℝ := ((2 * d - 1).factorial : ℝ) *
      (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * H) ^ (2 * d - 1)
    ∀ n : ℕ, ‖a n‖ ≤ (1 + ((D_s + 1 : ℕ) : ℝ) * H) * (1 + M_R / c_low) ^ n := by
  intro M_R
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hH_nn : 0 ≤ H := by linarith
  -- Normalize `G` to monic `G_mon = C (C c⁻¹) * G`
  set G_mon : Polynomial (Polynomial ℂ) := Polynomial.C (Polynomial.C c⁻¹) * G
  have hG_mon_coeff : ∀ j, G_mon.coeff j = Polynomial.C c⁻¹ * G.coeff j := by
    intro j; simp [G_mon, Polynomial.coeff_C_mul]
  have hG_mon_deg : G_mon.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hG_mon_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
  have hG_mon_monic : G_mon.coeff d = 1 := by
    rw [hG_mon_coeff, hlc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]
  have hG_mon_Ds : ∀ j, (G_mon.coeff j).natDegree ≤ D_s := by
    intro j; rw [hG_mon_coeff]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hDs j)
  have hG_mon_H : ∀ j k, ‖(G_mon.coeff j).coeff k‖ ≤ H := by
    intro j k
    rw [hG_mon_coeff, Polynomial.coeff_C_mul, norm_mul, norm_inv]
    have hinv : ‖c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc_norm
    calc ‖c‖⁻¹ * ‖(G.coeff j).coeff k‖
        ≤ 1 * H := mul_le_mul hinv (hH_bound j k) (norm_nonneg _) zero_le_one
      _ = H := one_mul H
  have hG_mon_root : ∀ M, Polynomial.X ^ M ∣ G_mon.eval (seqTrunc a M) := by
    intro M
    dsimp only [G_mon]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact dvd_mul_of_dvd_right (hroot M) _
  -- Relate `R := G.resultant G.derivative d (d - 1)` and `R_mon := G_mon.resultant G_mon.derivative d (d - 1)`
  set R : ℂ[X] := G.resultant G.derivative d (d - 1)
  set R_mon : ℂ[X] := G_mon.resultant G_mon.derivative d (d - 1)
  have hR_ne : R ≠ 0 := fun h0 => hR_lowest (by rw [h0, Polynomial.coeff_zero])
  have hG_mon_deriv : G_mon.derivative = Polynomial.C (Polynomial.C c⁻¹) * G.derivative := by
    dsimp only [G_mon]; rw [Polynomial.derivative_C_mul]
  -- Scaling the equation scales both blocks of the Sylvester matrix.
  have hR_mon_eq : R_mon = Polynomial.C (c⁻¹ ^ (2 * d - 1)) * R := by
    dsimp only [R_mon, R, Polynomial.resultant]
    rw [hG_mon_deriv]
    -- Every entry has the same scaling factor, so its contribution to the determinant is the
    -- corresponding power.
    have hsylv : Polynomial.sylvester G_mon (Polynomial.C (Polynomial.C c⁻¹) * G.derivative) d (d - 1) =
        Polynomial.C c⁻¹ • Polynomial.sylvester G G.derivative d (d - 1) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.sylvester, Matrix.of_apply]
      refine Fin.addCases ?_ ?_ j
      · intro j₁
        simp only [Fin.addCases_left]
        split_ifs <;> simp [Polynomial.coeff_C_mul]
      · intro j₁
        simp only [Fin.addCases_right]
        split_ifs <;> simp [hG_mon_coeff]
    rw [hsylv, Matrix.det_smul, Fintype.card_fin]
    congr 1
    have hcard : d + (d - 1) = 2 * d - 1 := by omega
    rw [← Polynomial.C_pow, hcard]
  have hR_mon_ne : R_mon ≠ 0 := by
    rw [hR_mon_eq]
    refine mul_ne_zero ?_ hR_ne
    rw [ne_eq, Polynomial.C_eq_zero]
    exact pow_ne_zero _ (inv_ne_zero hc_ne)
  -- Factor `R = X^ν * Rstar` and apply `cauchy_nonzero_root_lower_bound_complex`
  let Rstar : ℂ[X] := polyDivXPow ν R
  have hR_factor : R = Polynomial.X ^ ν * Rstar := by
    ext k
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hk
    · rw [polyDivXPow_coeff]; congr 1; omega
    · exact hR_below k (not_le.mp hk)
  have hRstar0 : Rstar.coeff 0 ≠ 0 := by
    rw [polyDivXPow_coeff, zero_add]; exact hR_lowest
  have hR_coeff_bound : ∀ k, ‖R.coeff k‖ ≤ M_R :=
    (complex_resultant_coeff_bound hd hH_nn G hDs hH_bound).2
  have hRstar_bound : ∀ k, ‖Rstar.coeff k‖ ≤ M_R := fun k => by
    rw [polyDivXPow_coeff]; exact hR_coeff_bound (k + ν)
  have hM_R_nn : 0 ≤ M_R := by dsimp only [M_R]; positivity
  -- Radius `ρ := (1 + M_R / c_low)⁻¹`
  let ρ : ℝ := (1 + M_R / c_low)⁻¹
  have hdenom_pos : 0 < 1 + M_R / c_low := by positivity
  have hρ_pos : 0 < ρ := inv_pos.mpr hdenom_pos
  have hρ_le1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [div_nonneg hM_R_nn (le_of_lt hc_low_pos)])
  have hR_mon_nozero : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → R_mon.eval z ≠ 0 := by
    intro z hz_pos hz_lt hRz_mon
    have hRz : R.eval z = 0 := by
      rw [hR_mon_eq, Polynomial.eval_mul, Polynomial.eval_C] at hRz_mon
      exact (mul_eq_zero.mp hRz_mon).resolve_left (pow_ne_zero _ (inv_ne_zero hc_ne))
    have hRstar_ev0 : Rstar.eval 0 ≠ 0 := by rw [eval_zero_eq_coeff_zero]; exact hRstar0
    have hRstar0_ge : c_low ≤ ‖Rstar.eval 0‖ := by
      rw [eval_zero_eq_coeff_zero, polyDivXPow_coeff, zero_add]; exact hR_low_bound
    have hR0_pos : 0 < ‖Rstar.eval 0‖ := lt_of_lt_of_le hc_low_pos hRstar0_ge
    have hρ_le : ρ ≤ ‖Rstar.eval 0‖ / (‖Rstar.eval 0‖ + M_R) := by
      have h1 : ρ = c_low / (c_low + M_R) := by
        dsimp only [ρ]; field_simp [ne_of_gt hc_low_pos]
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact cauchy_nonzero_root_lower_bound_complex hM_R_nn hR_factor hRstar_ev0 hRstar_bound
      hz_pos (lt_of_lt_of_le hz_lt hρ_le) hRz
  have hcb := complex_branch_archimedean_bound hd hH_nn hρ_pos hρ_le1
    G_mon hG_mon_deg hG_mon_monic hG_mon_Ds hG_mon_H hR_mon_ne hR_mon_nozero a hG_mon_root
  intro n
  have h1 := hcb n
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hdenom_pos) n)
  calc ‖a n‖ = ‖a n‖ * ρ ^ n * (1 + M_R / c_low) ^ n := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hdenom_pos), one_pow, mul_one]
    _ ≤ (1 + ((D_s + 1 : ℕ) : ℝ) * H) * (1 + M_R / c_low) ^ n := h2

end ExplicitArchimedeanBound

end Smale5
