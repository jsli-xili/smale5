import Smale5.Parametrization.ShearFullDegree
import Smale5.Geometry.EulerTraceAdjunction
import Smale5.Local.LocalBranchReparam
import Smale5.Geometry.BranchArchimedeanBound
import Smale5.Arithmetic.PrimitiveElementHeight
import Smale5.Geometry.AlgLinearSystemToInt
import Smale5.Parametrization.InfinityDivisorParam
import Smale5.Parametrization.DegLeTwoParam

/-! # Linear constraints from local branches

Local branch conditions give the linear equations used to construct a parametrization of
polynomial size.
-/

namespace Smale5

open scoped BigOperators Classical
open Polynomial

private abbrev QbarS := AlgebraicNumbers
private abbrev QbarFunS := RatFunc AlgebraicNumbers

/-!
## Section 1: Isolated Non-Archimedean Hypothesis (`BranchCommonDenomHyp`)
-/

/-- **Effective Eisenstein Denominator Hypothesis for Algebraic Power Series**:
There exist absolute constants `C_eis, e_eis : ℕ` such that for any polynomial
`G : Polynomial (Polynomial ℚ̄)` of `Y`-degree `d ≥ 1` and `s`-degree `≤ D_s` whose
leading coefficient in `Y` is a constant nonzero integer `c_Y`, whose coefficients become
algebraic integers after scaling by `L ≥ 1` and have all complex conjugate norms `≤ H` (`1 ≤ H`),
whose `Y`-resultant `R = G.resultant G.derivative d (d - 1)` has a nonzero `ν`-th coefficient
with integer denominator `L_R ≥ 1` (`IsIntegral ℤ (L_R * R.coeff ν)`), and any formal power-series
root `y : ℕ → ℚ̄` (`∀ M, X^M ∣ G.eval (seqTrunc y M)`):
for every truncation order `N : ℕ`, there is a positive integer common denominator `D_den ≥ 1`
of polynomial bit-size in `(d, D_s, N, L.size, L_R.size, H.size)` such that
`D_den * y n` is an algebraic integer for all `n ≤ N`. -/
def BranchCommonDenomHyp : Prop :=
  ∃ C_eis e_eis : ℕ,
    ∀ (d D_s L L_R m_R H ν N : ℕ) (c_Y : ℤ)
      (G : Polynomial (Polynomial QbarS)) (y : ℕ → QbarS),
      1 ≤ d → 1 ≤ L → 1 ≤ L_R → 1 ≤ m_R → 1 ≤ H → c_Y ≠ 0 →
      G.natDegree = d →
      G.coeff d = Polynomial.C (c_Y : QbarS) →
      (∀ j, (G.coeff j).natDegree ≤ D_s) →
      (∀ j k, IsIntegral ℤ ((L : QbarS) * (G.coeff j).coeff k)) →
      (∀ (σ : QbarS →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H : ℝ)) →
      (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) →
      IsIntegral ℤ ((L_R : QbarS) * (G.resultant G.derivative d (d - 1)).coeff ν) →
      Module.finrank ℚ
        (IntermediateField.adjoin ℚ
          ({(L_R : QbarS) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarS)) ≤ m_R →
      (∀ M, (Polynomial.X : Polynomial QbarS) ^ M ∣ G.eval (seqTrunc y M)) →
      ∃ D_den : ℕ, 1 ≤ D_den ∧
        D_den.size ≤ C_eis * (d + D_s + m_R + N + L.size + L_R.size + H.size + 1) ^ e_eis ∧
        ∀ n ≤ N, IsIntegral ℤ ((D_den : QbarS) * y n)

/-!
## Section 2: `PGL₂(ℚ̄)` Automorphisms, Homogenized Möbius Action, and Galois Invariance
-/

section MobiusAndGalois

/-- Homogenized Möbius transform of degree `k`:
`mobiusHomog k p₁ p₀ q₁ q₀ f = ∑_{i=0}^k f_i (p₁ X + p₀)^i (q₁ X + q₀)^{k - i}`. -/
noncomputable def mobiusHomog (k : ℕ) (p₁ p₀ q₁ q₀ : QbarS) (f : Polynomial QbarS) :
    Polynomial QbarS :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C (f.coeff i) *
      (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i *
      (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ^ (k - i)

lemma mobiusHomog_natDegree_le (k : ℕ) (p₁ p₀ q₁ q₀ : QbarS) (f : Polynomial QbarS) :
    (mobiusHomog k p₁ p₀ q₁ q₀ f).natDegree ≤ k := by
  unfold mobiusHomog
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlin1 : (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hlin2 : (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀).natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hmul : (Polynomial.C (f.coeff i) * (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i *
        (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ^ (k - i)).natDegree ≤
      (Polynomial.C (f.coeff i) * (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i).natDegree +
        ((Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ^ (k - i)).natDegree :=
    Polynomial.natDegree_mul_le
  have hcmul : (Polynomial.C (f.coeff i) * (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i).natDegree ≤
      ((Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i).natDegree :=
    Polynomial.natDegree_C_mul_le _ _
  calc (Polynomial.C (f.coeff i) * (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i *
          (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ^ (k - i)).natDegree
      ≤ ((Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) ^ i).natDegree +
          ((Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) ^ (k - i)).natDegree :=
        le_trans hmul (Nat.add_le_add_right hcmul _)
    _ ≤ i * (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀).natDegree +
          (k - i) * (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀).natDegree :=
        Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ i * 1 + (k - i) * 1 :=
        Nat.add_le_add (Nat.mul_le_mul_left i hlin1) (Nat.mul_le_mul_left (k - i) hlin2)
    _ = k := by omega

lemma mobiusHomog_add (k : ℕ) (p₁ p₀ q₁ q₀ : QbarS) (f g : Polynomial QbarS) :
    mobiusHomog k p₁ p₀ q₁ q₀ (f + g) =
      mobiusHomog k p₁ p₀ q₁ q₀ f + mobiusHomog k p₁ p₀ q₁ q₀ g := by
  unfold mobiusHomog
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_add, map_add]
  ring

lemma mobiusHomog_C_mul (k : ℕ) (p₁ p₀ q₁ q₀ c : QbarS) (f : Polynomial QbarS) :
    mobiusHomog k p₁ p₀ q₁ q₀ (Polynomial.C c * f) =
      Polynomial.C c * mobiusHomog k p₁ p₀ q₁ q₀ f := by
  unfold mobiusHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul, map_mul]
  ring

lemma mobiusHomog_zero (k : ℕ) (p₁ p₀ q₁ q₀ : QbarS) :
    mobiusHomog k p₁ p₀ q₁ q₀ 0 = 0 := by
  unfold mobiusHomog; simp

lemma mobiusHomog_one (p₁ p₀ q₁ q₀ : QbarS) :
    mobiusHomog 0 p₁ p₀ q₁ q₀ 1 = 1 := by
  unfold mobiusHomog; simp

lemma mobiusHomog_mul {a b : ℕ} (p₁ p₀ q₁ q₀ : QbarS) {f g : Polynomial QbarS}
    (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    mobiusHomog (a + b) p₁ p₀ q₁ q₀ (f * g) =
      mobiusHomog a p₁ p₀ q₁ q₀ f * mobiusHomog b p₁ p₀ q₁ q₀ g := by
  unfold mobiusHomog
  set L₁ : Polynomial QbarS := Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
  set L₂ : Polynomial QbarS := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hprod :
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (Polynomial.C (f.coeff i) * L₁ ^ i * L₂ ^ (a - i)) *
          (Polynomial.C (g.coeff j) * L₁ ^ j * L₂ ^ (b - j)) =
      ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
        Polynomial.C (f.coeff p.1 * g.coeff p.2) * L₁ ^ (p.1 + p.2) * L₂ ^ (a + b - (p.1 + p.2)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : a - i + (b - j) = a + b - (i + j) := by omega
    rw [map_mul, pow_add, ← hexp, pow_add]
    ring
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (a + b + 1))
    (g := fun p : ℕ × ℕ => p.1 + p.2)
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  have hfib :
      ∑ p ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun p => p.1 + p.2 = n),
        Polynomial.C (f.coeff p.1 * g.coeff p.2) * L₁ ^ (p.1 + p.2) * L₂ ^ (a + b - (p.1 + p.2)) =
      ∑ p ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter (fun p => p.1 + p.2 = n),
        Polynomial.C (f.coeff p.1 * g.coeff p.2) * L₁ ^ n * L₂ ^ (a + b - n) :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hfib]
  symm
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
  · exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  · have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    have hout : a < p.1 ∨ b < p.2 := by
      by_contra h
      push_neg at h
      exact hnot ⟨by omega, by omega⟩ hsum
    rcases hout with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1), zero_mul, map_zero,
        zero_mul, zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg h2), mul_zero, map_zero,
        zero_mul, zero_mul]

lemma mobiusHomog_pow {a : ℕ} (n : ℕ) (p₁ p₀ q₁ q₀ : QbarS) {f : Polynomial QbarS}
    (hf : f.natDegree ≤ a) :
    mobiusHomog (n * a) p₁ p₀ q₁ q₀ (f ^ n) = (mobiusHomog a p₁ p₀ q₁ q₀ f) ^ n := by
  induction n with
  | zero => simp [mobiusHomog_one]
  | succ k ih =>
    have hpow_deg : (f ^ k).natDegree ≤ k * a :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hf)
    have hadd : (k + 1) * a = k * a + a := by ring
    rw [hadd, pow_succ, pow_succ, mobiusHomog_mul p₁ p₀ q₁ q₀ hpow_deg hf, ih]

lemma mobiusHomog_aeval_homog {m r : ℕ} (p₁ p₀ q₁ q₀ : QbarS)
    {A B C : Polynomial QbarS}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) (hC : C.natDegree ≤ m)
    {P : MvPolynomial (Fin 3) QbarS} (hP : P.IsHomogeneous r) :
    MvPolynomial.aeval
      ![mobiusHomog m p₁ p₀ q₁ q₀ A, mobiusHomog m p₁ p₀ q₁ q₀ B, mobiusHomog m p₁ p₀ q₁ q₀ C] P =
    mobiusHomog (r * m) p₁ p₀ q₁ q₀ (MvPolynomial.aeval ![A, B, C] P) := by
  have hsum : ∀ s : Finset (Fin 3 →₀ ℕ),
      (∀ e ∈ s, P.coeff e ≠ 0) →
      ∑ e ∈ s, MvPolynomial.aeval
          ![mobiusHomog m p₁ p₀ q₁ q₀ A, mobiusHomog m p₁ p₀ q₁ q₀ B, mobiusHomog m p₁ p₀ q₁ q₀ C]
          (MvPolynomial.monomial e (P.coeff e)) =
      mobiusHomog (r * m) p₁ p₀ q₁ q₀
        (∑ e ∈ s, MvPolynomial.aeval ![A, B, C]
          (MvPolynomial.monomial e (P.coeff e))) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [mobiusHomog_zero]
    | cons e s' he ih =>
      rw [Finset.sum_cons, Finset.sum_cons, mobiusHomog_add, ← ih (fun x hx => hs x (Finset.mem_cons_of_mem hx))]
      congr 1
      have hdeg_e : e 0 + e 1 + e 2 = r := by
        have := hP (hs e (Finset.mem_cons_self e s'))
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_three] at this
        simpa using this
      simp only [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      change Polynomial.C (P.coeff e) *
          (mobiusHomog m p₁ p₀ q₁ q₀ A ^ e 0 * mobiusHomog m p₁ p₀ q₁ q₀ B ^ e 1 *
            mobiusHomog m p₁ p₀ q₁ q₀ C ^ e 2) =
        mobiusHomog (r * m) p₁ p₀ q₁ q₀
          (Polynomial.C (P.coeff e) * (A ^ e 0 * B ^ e 1 * C ^ e 2))
      rw [mobiusHomog_C_mul]
      congr 1
      have h0 : (A ^ e 0).natDegree ≤ e 0 * m :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hA)
      have h1 : (B ^ e 1).natDegree ≤ e 1 * m :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hB)
      have h2 : (C ^ e 2).natDegree ≤ e 2 * m :=
        le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hC)
      have h01 : (A ^ e 0 * B ^ e 1).natDegree ≤ e 0 * m + e 1 * m :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h0 h1)
      have hrm : r * m = (e 0 * m + e 1 * m) + e 2 * m := by
        rw [← hdeg_e]; ring
      rw [hrm, mobiusHomog_mul p₁ p₀ q₁ q₀ h01 h2, mobiusHomog_mul p₁ p₀ q₁ q₀ h0 h1,
        mobiusHomog_pow (e 0) p₁ p₀ q₁ q₀ hA,
        mobiusHomog_pow (e 1) p₁ p₀ q₁ q₀ hB,
        mobiusHomog_pow (e 2) p₁ p₀ q₁ q₀ hC]
  have h := hsum P.support (fun e he => MvPolynomial.mem_support_iff.mp he)
  rw [← map_sum, ← map_sum] at h
  have hPsum : ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) = P := P.as_sum.symm
  rw [hPsum] at h
  exact h

/-- Wronskian equivariance under the homogenized Möbius transform:
`W₁(μ_m A, μ_m C) = (p₁ q₀ - p₀ q₁) * μ_{2m - 2}(W₁(A, C))`. -/
lemma mobiusHomog_wronskian {m : ℕ} (hm : 1 ≤ m) (p₁ p₀ q₁ q₀ : QbarS)
    {A C : Polynomial QbarS} (hA : A.natDegree ≤ m) (hC : C.natDegree ≤ m) :
    mobiusHomog m p₁ p₀ q₁ q₀ C * Polynomial.derivative (mobiusHomog m p₁ p₀ q₁ q₀ A) -
      mobiusHomog m p₁ p₀ q₁ q₀ A * Polynomial.derivative (mobiusHomog m p₁ p₀ q₁ q₀ C) =
    Polynomial.C (p₁ * q₀ - p₀ * q₁) *
      mobiusHomog (2 * m - 2) p₁ p₀ q₁ q₀ (C * Polynomial.derivative A - A * Polynomial.derivative C) := by
  set L₁ : Polynomial QbarS := Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
  set L₂ : Polynomial QbarS := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  have hL₁_der : Polynomial.derivative L₁ = Polynomial.C p₁ := by
    simp [L₁]
  have hL₂_der : Polynomial.derivative L₂ = Polynomial.C q₁ := by
    simp [L₂]
  have hdet : Polynomial.C p₁ * L₂ - Polynomial.C q₁ * L₁ = Polynomial.C (p₁ * q₀ - p₀ * q₁) := by
    dsimp only [L₁, L₂]
    rw [map_sub, map_mul, map_mul]
    ring
  have hder_mob : ∀ f : Polynomial QbarS,
      Polynomial.derivative (mobiusHomog m p₁ p₀ q₁ q₀ f) =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (f.coeff i) *
          (Polynomial.C (i : QbarS) * Polynomial.C p₁ * L₁ ^ (i - 1) * L₂ ^ (m - i) +
           Polynomial.C ((m - i : ℕ) : QbarS) * Polynomial.C q₁ * L₁ ^ i * L₂ ^ (m - i - 1)) := by
    intro f
    unfold mobiusHomog
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Polynomial.derivative (Polynomial.C (f.coeff i) * L₁ ^ i * L₂ ^ (m - i)) = _
    rw [mul_assoc, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_pow, hL₁_der, hL₂_der]
    simp only [Polynomial.C_eq_natCast]
    ring
  have hterm : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (m + 1),
      (Polynomial.C (C.coeff j) * L₁ ^ j * L₂ ^ (m - j)) *
        (Polynomial.C (A.coeff i) *
          (Polynomial.C (i : QbarS) * Polynomial.C p₁ * L₁ ^ (i - 1) * L₂ ^ (m - i) +
           Polynomial.C ((m - i : ℕ) : QbarS) * Polynomial.C q₁ * L₁ ^ i * L₂ ^ (m - i - 1))) -
      (Polynomial.C (A.coeff i) * L₁ ^ i * L₂ ^ (m - i)) *
        (Polynomial.C (C.coeff j) *
          (Polynomial.C (j : QbarS) * Polynomial.C p₁ * L₁ ^ (j - 1) * L₂ ^ (m - j) +
           Polynomial.C ((m - j : ℕ) : QbarS) * Polynomial.C q₁ * L₁ ^ j * L₂ ^ (m - j - 1))) =
      if i = j then 0
      else Polynomial.C (p₁ * q₀ - p₀ * q₁) *
        Polynomial.C (C.coeff j * A.coeff i * ((i : QbarS) - (j : QbarS))) *
        L₁ ^ (i + j - 1) * L₂ ^ (2 * m - 2 - (i + j - 1)) := by
    intro i hi j hj
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    split_ifs with hij
    · subst hij; ring
    · have hij_pos : 1 ≤ i + j := by omega
      have hij_ub : i + j ≤ 2 * m - 1 := by omega
      have hp1 : Polynomial.C (i : QbarS) * L₁ ^ j * L₁ ^ (i - 1) =
          Polynomial.C (i : QbarS) * L₁ ^ (i + j - 1) := by
        rcases i with _ | i'
        · simp
        · rw [mul_assoc, ← pow_add]; congr 2; try omega
      have hp2 : Polynomial.C (j : QbarS) * L₁ ^ i * L₁ ^ (j - 1) =
          Polynomial.C (j : QbarS) * L₁ ^ (i + j - 1) := by
        rcases j with _ | j'
        · simp
        · rw [mul_assoc, ← pow_add]; congr 2; try omega
      have hq1 : Polynomial.C ((m - i : ℕ) : QbarS) * L₂ ^ (m - j) * L₂ ^ (m - i - 1) =
          Polynomial.C ((m - i : ℕ) : QbarS) * L₂ ^ (2 * m - 2 - (i + j - 1)) := by
        by_cases him : i = m
        · subst him; simp
        · rw [mul_assoc, ← pow_add]; congr 2; omega
      have hq2 : Polynomial.C ((m - j : ℕ) : QbarS) * L₂ ^ (m - i) * L₂ ^ (m - j - 1) =
          Polynomial.C ((m - j : ℕ) : QbarS) * L₂ ^ (2 * m - 2 - (i + j - 1)) := by
        by_cases hjm : j = m
        · subst hjm; simp
        · rw [mul_assoc, ← pow_add]; congr 2; omega
      have hL₁_split : L₁ ^ (i + j) = L₁ ^ (i + j - 1) * L₁ := by
        conv_lhs => rw [show i + j = (i + j - 1) + 1 by omega, pow_succ]
      have hL₂_split : L₂ ^ (m - j + (m - i)) = L₂ ^ (2 * m - 2 - (i + j - 1)) * L₂ := by
        rw [show m - j + (m - i) = (2 * m - 2 - (i + j - 1)) + 1 by omega, pow_succ]
      have hsub_cast : ((m - i : ℕ) : QbarS) - ((m - j : ℕ) : QbarS) = -((i : QbarS) - (j : QbarS)) := by
        rw [Nat.cast_sub hi', Nat.cast_sub hj']; ring
      have h1 :
          (Polynomial.C (C.coeff j) * L₁ ^ j * L₂ ^ (m - j)) *
            (Polynomial.C (A.coeff i) *
              (Polynomial.C (i : QbarS) * Polynomial.C p₁ * L₁ ^ (i - 1) * L₂ ^ (m - i) +
               Polynomial.C ((m - i : ℕ) : QbarS) * Polynomial.C q₁ * L₁ ^ i * L₂ ^ (m - i - 1))) -
          (Polynomial.C (A.coeff i) * L₁ ^ i * L₂ ^ (m - i)) *
            (Polynomial.C (C.coeff j) *
              (Polynomial.C (j : QbarS) * Polynomial.C p₁ * L₁ ^ (j - 1) * L₂ ^ (m - j) +
               Polynomial.C ((m - j : ℕ) : QbarS) * Polynomial.C q₁ * L₁ ^ j * L₂ ^ (m - j - 1))) =
          Polynomial.C (C.coeff j) * Polynomial.C (A.coeff i) *
            (Polynomial.C p₁ * (Polynomial.C (i : QbarS) * L₁ ^ j * L₁ ^ (i - 1) -
                Polynomial.C (j : QbarS) * L₁ ^ i * L₁ ^ (j - 1)) * (L₂ ^ (m - j) * L₂ ^ (m - i)) +
             Polynomial.C q₁ * (L₁ ^ j * L₁ ^ i) *
               (Polynomial.C ((m - i : ℕ) : QbarS) * L₂ ^ (m - j) * L₂ ^ (m - i - 1) -
                Polynomial.C ((m - j : ℕ) : QbarS) * L₂ ^ (m - i) * L₂ ^ (m - j - 1))) := by
        ring
      rw [h1, hp1, hp2, hq1, hq2, ← pow_add, ← pow_add, add_comm j i, hL₁_split, hL₂_split]
      have h2 :
          Polynomial.C (C.coeff j) * Polynomial.C (A.coeff i) *
            (Polynomial.C p₁ * (Polynomial.C (i : QbarS) * L₁ ^ (i + j - 1) -
                Polynomial.C (j : QbarS) * L₁ ^ (i + j - 1)) * (L₂ ^ (2 * m - 2 - (i + j - 1)) * L₂) +
             Polynomial.C q₁ * (L₁ ^ (i + j - 1) * L₁) *
               (Polynomial.C ((m - i : ℕ) : QbarS) * L₂ ^ (2 * m - 2 - (i + j - 1)) -
                Polynomial.C ((m - j : ℕ) : QbarS) * L₂ ^ (2 * m - 2 - (i + j - 1)))) =
          Polynomial.C (C.coeff j) * Polynomial.C (A.coeff i) *
            L₁ ^ (i + j - 1) * L₂ ^ (2 * m - 2 - (i + j - 1)) *
            ((Polynomial.C (i : QbarS) - Polynomial.C (j : QbarS)) * (Polynomial.C p₁ * L₂) +
             (Polynomial.C ((m - i : ℕ) : QbarS) - Polynomial.C ((m - j : ℕ) : QbarS)) *
               (Polynomial.C q₁ * L₁)) := by
        ring
      rw [h2, ← map_sub, ← map_sub, hsub_cast, map_neg]
      rw [show Polynomial.C ((i : QbarS) - (j : QbarS)) * (Polynomial.C p₁ * L₂) +
            -Polynomial.C ((i : QbarS) - (j : QbarS)) * (Polynomial.C q₁ * L₁) =
          Polynomial.C ((i : QbarS) - (j : QbarS)) * (Polynomial.C p₁ * L₂ - Polynomial.C q₁ * L₁) by ring]
      rw [hdet, map_mul, map_mul]
      ring
  -- Assemble LHS as double sum over `(i, j)`
  have hlhs :
      mobiusHomog m p₁ p₀ q₁ q₀ C * Polynomial.derivative (mobiusHomog m p₁ p₀ q₁ q₀ A) -
        mobiusHomog m p₁ p₀ q₁ q₀ A * Polynomial.derivative (mobiusHomog m p₁ p₀ q₁ q₀ C) =
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
        if p.1 = p.2 then 0
        else Polynomial.C (p₁ * q₀ - p₀ * q₁) *
          Polynomial.C (C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS))) *
          L₁ ^ (p.1 + p.2 - 1) * L₂ ^ (2 * m - 2 - (p.1 + p.2 - 1)) := by
    rw [hder_mob A, hder_mob C]
    conv_lhs => unfold mobiusHomog
    change (∑ j ∈ Finset.range (m + 1), Polynomial.C (C.coeff j) * L₁ ^ j * L₂ ^ (m - j)) * _ -
      (∑ i ∈ Finset.range (m + 1), Polynomial.C (A.coeff i) * L₁ ^ i * L₂ ^ (m - i)) * _ = _
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range (m + 1))]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
  rw [hlhs]
  -- Group by `n = p.1 + p.2 - 1` using `sum_fiberwise_of_maps_to` on `p.1 ≠ p.2`
  have hfilt :
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
        (if p.1 = p.2 then (0 : Polynomial QbarS)
        else Polynomial.C (p₁ * q₀ - p₀ * q₁) *
          Polynomial.C (C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS))) *
          L₁ ^ (p.1 + p.2 - 1) * L₂ ^ (2 * m - 2 - (p.1 + p.2 - 1))) =
      ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 ≠ p.2),
        Polynomial.C (p₁ * q₀ - p₀ * q₁) *
          Polynomial.C (C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS))) *
          L₁ ^ (p.1 + p.2 - 1) * L₂ ^ (2 * m - 2 - (p.1 + p.2 - 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp_all
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * m - 2 + 1))
    (g := fun p : ℕ × ℕ => p.1 + p.2 - 1)
    (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact Finset.mem_range.mpr (by omega))]
  unfold mobiusHomog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  -- Express `(C * A' - A * C').coeff n` as sum over `antidiagonal (n + 1)`
  have hcoeff_W :
      (C * Polynomial.derivative A - A * Polynomial.derivative C).coeff n =
      ∑ p ∈ Finset.antidiagonal (n + 1), C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS)) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal n, C.coeff x.1 * (Polynomial.derivative A).coeff x.2 =
        ∑ p ∈ Finset.antidiagonal (n + 1), C.coeff p.2 * A.coeff p.1 * (p.1 : QbarS) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [Nat.cast_zero, mul_zero, zero_add]
      refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
      · intro x; simp [Finset.mem_antidiagonal, add_comm]
      · intro x _; dsimp [Equiv.prodComm]; rw [Polynomial.coeff_derivative]; push_cast; ring
    have h2 : ∑ x ∈ Finset.antidiagonal n, A.coeff x.1 * (Polynomial.derivative C).coeff x.2 =
        ∑ p ∈ Finset.antidiagonal (n + 1), C.coeff p.2 * A.coeff p.1 * (p.2 : QbarS) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Polynomial.coeff_derivative]; push_cast; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hcoeff_W, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]
  have hfib :
      ∑ p ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => p.1 + p.2 - 1 = n),
        Polynomial.C (p₁ * q₀ - p₀ * q₁) *
          Polynomial.C (C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS))) *
          L₁ ^ (p.1 + p.2 - 1) * L₂ ^ (2 * m - 2 - (p.1 + p.2 - 1)) =
      ∑ p ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => p.1 + p.2 - 1 = n),
        Polynomial.C (p₁ * q₀ - p₀ * q₁) *
          Polynomial.C (C.coeff p.2 * A.coeff p.1 * ((p.1 : QbarS) - (p.2 : QbarS))) *
          L₁ ^ n * L₂ ^ (2 * m - 2 - n) :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [hfib]
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_antidiagonal.mpr (by omega)
  · have hsum : p.1 + p.2 = n + 1 := Finset.mem_antidiagonal.mp hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    by_cases heq : p.1 = p.2
    · rw [heq, sub_self, mul_zero, map_zero, mul_zero, zero_mul, zero_mul]
    · have hout : m < p.1 ∨ m < p.2 := by
        by_contra h
        push_neg at h
        exact hnot ⟨⟨by omega, by omega⟩, heq⟩ (by omega)
      rcases hout with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA h1), mul_zero, zero_mul,
          map_zero, mul_zero, zero_mul, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hC h2), zero_mul, zero_mul,
          map_zero, mul_zero, zero_mul, zero_mul]

/-- Every `ℚ̄`-algebra automorphism of `RatFunc ℚ̄` is a Möbius transformation
`X ↦ (p₁ X + p₀) / (q₁ X + q₀)` with `p₁ q₀ - p₀ q₁ ≠ 0`. -/
theorem ratFunc_algEquiv_eq_mobius (e : QbarFunS ≃ₐ[QbarS] QbarFunS) :
    ∃ p₁ p₀ q₁ q₀ : QbarS,
      p₁ * q₀ - p₀ * q₁ ≠ 0 ∧
      (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀ : Polynomial QbarS) ≠ 0 ∧
      e (algebraMap (Polynomial QbarS) QbarFunS Polynomial.X) =
        algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) /
        algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀) := by
  set tX : QbarFunS := algebraMap (Polynomial QbarS) QbarFunS Polynomial.X
  set u : QbarFunS := e tX
  have hX_tr : Transcendental QbarS tX := by
    intro ⟨f, hf_ne, hfev⟩
    apply hf_ne
    apply RatFunc.algebraMap_injective QbarS
    rw [map_zero]
    have hcomp : (Polynomial.aeval tX : Polynomial QbarS →ₐ[QbarS] QbarFunS) =
        IsScalarTower.toAlgHom QbarS (Polynomial QbarS) QbarFunS := by
      apply Polynomial.algHom_ext
      simp [tX]
    have hfev' : algebraMap (Polynomial QbarS) QbarFunS f = 0 := by
      have h := AlgHom.congr_fun hcomp f
      simpa using h.symm.trans hfev
    exact hfev'
  have hu_tr : Transcendental QbarS u := by
    intro ⟨f, hf_ne, hfev⟩
    apply hX_tr
    refine ⟨f, hf_ne, ?_⟩
    apply e.injective
    rw [map_zero, ← hfev]
    exact (Polynomial.aeval_algHom_apply e.toAlgHom tX f).symm
  have hu_top : IntermediateField.adjoin QbarS ({u} : Set QbarFunS) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    -- Write `e.symm z` as `a(X) / b(X)` and apply `e`
    obtain ⟨a, b, hb_ne, hsymm⟩ := IsFractionRing.div_surjective (A := Polynomial QbarS) (e.symm z)
    have hzeq : z = e (algebraMap (Polynomial QbarS) QbarFunS a) /
        e (algebraMap (Polynomial QbarS) QbarFunS b) := by
      rw [← map_div₀, hsymm, AlgEquiv.apply_symm_apply]
    have hmem_aeval : ∀ f : Polynomial QbarS,
        Polynomial.aeval u f ∈ IntermediateField.adjoin QbarS ({u} : Set QbarFunS) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact mul_mem (algebraMap_mem _ c)
          (pow_mem (IntermediateField.subset_adjoin QbarS ({u} : Set QbarFunS) (Set.mem_singleton u)) n)
    have hmem_poly : ∀ f : Polynomial QbarS,
        e (algebraMap (Polynomial QbarS) QbarFunS f) ∈
          IntermediateField.adjoin QbarS ({u} : Set QbarFunS) := by
      intro f
      have hf_eq : e (algebraMap (Polynomial QbarS) QbarFunS f) = Polynomial.aeval u f := by
        have h1 : algebraMap (Polynomial QbarS) QbarFunS f = Polynomial.aeval tX f := by
          have hcomp : (Polynomial.aeval tX : Polynomial QbarS →ₐ[QbarS] QbarFunS) =
              IsScalarTower.toAlgHom QbarS (Polynomial QbarS) QbarFunS := by
            apply Polynomial.algHom_ext; simp [tX]
          exact (AlgHom.congr_fun hcomp f).symm
        rw [h1]
        exact (Polynomial.aeval_algHom_apply e.toAlgHom tX f).symm
      rw [hf_eq]
      exact hmem_aeval f
    rw [hzeq]
    exact div_mem (hmem_poly a) (hmem_poly b)
  -- Express `u = p / q` in lowest terms
  obtain ⟨p, q, hq_ne, hcop, hu_eq⟩ := exists_coprime_rep_ratFunc u
  let eTop : (IntermediateField.adjoin QbarS ({u} : Set QbarFunS)) ≃ₗ[IntermediateField.adjoin QbarS ({u} : Set QbarFunS)] QbarFunS :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, by rw [hu_top]; trivial⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin : Module.finrank (IntermediateField.adjoin QbarS ({u} : Set QbarFunS)) QbarFunS = 1 := by
    rw [← LinearEquiv.finrank_eq eTop, Module.finrank_self]
  have hmax : max p.natDegree q.natDegree ≤ 1 := by
    haveI : Module.Finite (IntermediateField.adjoin QbarS ({algebraMap (Polynomial QbarS) QbarFunS p / algebraMap (Polynomial QbarS) QbarFunS q} : Set QbarFunS)) QbarFunS := by
      rw [← hu_eq]
      exact Module.Finite.equiv eTop
    have hle := max_natDegree_le_finrank_of_isCoprime hq_ne hcop (hu_eq ▸ hu_tr)
    rw [← hu_eq] at hle
    change max p.natDegree q.natDegree ≤ Module.finrank (IntermediateField.adjoin QbarS ({u} : Set QbarFunS)) QbarFunS at hle
    rw [hfin] at hle
    exact hle
  have hp_deg : p.natDegree ≤ 1 := le_trans (le_max_left _ _) hmax
  have hq_deg : q.natDegree ≤ 1 := le_trans (le_max_right _ _) hmax
  have hp_eq : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2)]
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2)]
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  refine ⟨p.coeff 1, p.coeff 0, q.coeff 1, q.coeff 0, ?_, hq_eq ▸ hq_ne, by rw [← hp_eq, ← hq_eq]; exact hu_eq⟩
  intro hdet0
  -- If `p₁ q₀ - p₀ q₁ = 0`, then `p` and `q` are proportional, contradicting transcendence of `u`
  have hprop : Polynomial.C (q.coeff 1) * p = Polynomial.C (p.coeff 1) * q ∧
      Polynomial.C (q.coeff 0) * p = Polynomial.C (p.coeff 0) * q := by
    have hrel : p.coeff 1 * q.coeff 0 = p.coeff 0 * q.coeff 1 := sub_eq_zero.mp hdet0
    constructor
    · rw [hp_eq, hq_eq]; ext n; match n with
      | 0 => simp [Polynomial.coeff_C_mul]; linear_combination -hrel
      | 1 => simp [Polynomial.coeff_C_mul]; ring
      | n + 2 => simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    · rw [hp_eq, hq_eq]; ext n; match n with
      | 0 => simp [Polynomial.coeff_C_mul]; ring
      | 1 => simp [Polynomial.coeff_C_mul]; linear_combination hrel
      | n + 2 => simp [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  by_cases hq1 : q.coeff 1 ≠ 0
  · apply hu_tr
    refine ⟨Polynomial.X - Polynomial.C (p.coeff 1 / q.coeff 1), Polynomial.X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero,
      hu_eq]
    have hq_rf : algebraMap (Polynomial QbarS) QbarFunS q ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hq_ne
    have hq1_rf : algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 1)) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr (Polynomial.C_ne_zero.mpr hq1)
    rw [div_eq_iff hq_rf]
    apply mul_left_cancel₀ hq1_rf
    rw [← map_mul, hprop.1, map_mul]
    have hmul : algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 1)) *
        ((p.coeff 1 / q.coeff 1) • (1 : QbarFunS)) =
        algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (p.coeff 1)) := by
      rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply QbarS (Polynomial QbarS) QbarFunS]
      change algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 1)) *
          algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (p.coeff 1 / q.coeff 1)) = _
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hq1]
    rw [← mul_assoc, hmul]
  · push_neg at hq1
    have hq0 : q.coeff 0 ≠ 0 := by
      intro h0; apply hq_ne; rw [hq_eq, hq1, h0]; simp
    apply hu_tr
    refine ⟨Polynomial.X - Polynomial.C (p.coeff 0 / q.coeff 0), Polynomial.X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero,
      hu_eq]
    have hq_rf : algebraMap (Polynomial QbarS) QbarFunS q ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hq_ne
    have hq0_rf : algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 0)) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr (Polynomial.C_ne_zero.mpr hq0)
    rw [div_eq_iff hq_rf]
    apply mul_left_cancel₀ hq0_rf
    rw [← map_mul, hprop.2, map_mul]
    have hmul : algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 0)) *
        ((p.coeff 0 / q.coeff 0) • (1 : QbarFunS)) =
        algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (p.coeff 0)) := by
      rw [Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply QbarS (Polynomial QbarS) QbarFunS]
      change algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (q.coeff 0)) *
          algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (p.coeff 0 / q.coeff 0)) = _
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hq0]
    rw [← mul_assoc, hmul]

/-- Evaluation of `mobiusHomog` in `RatFunc ℚ̄`:
`e(f) = mobiusHomog k p₁ p₀ q₁ q₀ f / (q₁ X + q₀)^k` whenever `f.natDegree ≤ k`. -/
lemma ratFunc_algEquiv_mobius_eval (e : QbarFunS ≃ₐ[QbarS] QbarFunS)
    {p₁ p₀ q₁ q₀ : QbarS}
    (hL₂_ne : (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀ : Polynomial QbarS) ≠ 0)
    (heX : e (algebraMap (Polynomial QbarS) QbarFunS Polynomial.X) =
      algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀) /
      algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀))
    {k : ℕ} {f : Polynomial QbarS} (hf : f.natDegree ≤ k) :
    e (algebraMap (Polynomial QbarS) QbarFunS f) =
      algebraMap (Polynomial QbarS) QbarFunS (mobiusHomog k p₁ p₀ q₁ q₀ f) /
      (algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀)) ^ k := by
  set L₁ : Polynomial QbarS := Polynomial.C p₁ * Polynomial.X + Polynomial.C p₀
  set L₂ : Polynomial QbarS := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  have hL₂_rf : algebraMap (Polynomial QbarS) QbarFunS L₂ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hL₂_ne
  rw [eq_div_iff (pow_ne_zero k hL₂_rf)]
  have hf_sum : f = ∑ i ∈ Finset.range (k + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' (n := k + 1) f (Nat.lt_succ_of_le hf)
  conv_lhs => rw [hf_sum]
  rw [map_sum, map_sum, Finset.sum_mul]
  unfold mobiusHomog
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
  have hC : e (algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (f.coeff i))) =
      algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C (f.coeff i)) := by
    change e (algebraMap (Polynomial QbarS) QbarFunS (algebraMap QbarS (Polynomial QbarS) (f.coeff i))) = _
    rw [← IsScalarTower.algebraMap_apply QbarS (Polynomial QbarS) QbarFunS]
    exact e.commutes (f.coeff i)
  have hX : e (algebraMap (Polynomial QbarS) QbarFunS Polynomial.X) =
      algebraMap (Polynomial QbarS) QbarFunS L₁ / algebraMap (Polynomial QbarS) QbarFunS L₂ :=
    heX
  rw [hC, hX, div_pow]
  have hk_split : k = i + (k - i) := (Nat.add_sub_of_le hi_le).symm
  conv_lhs => rw [hk_split, pow_add]
  field_simp [hL₂_rf]
  ring

/-- Canonical infinity divisor of exact degree `2 * d - 4` (for `d ≥ 3` and
`1 ≤ C.roots.toFinset.card ≤ 2`):
- If `C` has 1 distinct root `α`, `(X - α)^(2 d - 4)`.
- If `C` has 2 distinct roots `α₁, α₂` of multiplicities `e₁, e₂`, `(X - α₁)^(2 e₁ - 2) * (X - α₂)^(2 e₂ - 2)`. -/
noncomputable def canonInfDivisor (C : Polynomial QbarS) : Polynomial QbarS :=
  if C.roots.toFinset.card = 1 then
    ∏ r ∈ C.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (2 * C.rootMultiplicity r - 4)
  else
    ∏ r ∈ C.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (2 * C.rootMultiplicity r - 2)

lemma canonInfDivisor_ne_zero (C : Polynomial QbarS) : canonInfDivisor C ≠ 0 := by
  unfold canonInfDivisor
  split_ifs <;>
    exact Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)

lemma canonInfDivisor_natDegree {C : Polynomial QbarS} {d : ℕ} (hd3 : 3 ≤ d)
    (hC_deg : C.natDegree = d) (hcard_le : C.roots.toFinset.card ≤ 2) :
    (canonInfDivisor C).natDegree = 2 * d - 4 := by
  have hC_ne : C ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC_deg; omega
  have hsplit : C.Splits := IsAlgClosed.splits C
  have hsum_mult : ∑ r ∈ C.roots.toFinset, C.rootMultiplicity r = d := by
    have hcard : C.roots.card = d := by rw [← hsplit.natDegree_eq_card_roots, hC_deg]
    rw [← hcard, ← Multiset.toFinset_sum_count_eq C.roots]
    exact Finset.sum_congr rfl fun r _ => (Polynomial.count_roots C).symm
  have hge1 : ∀ r ∈ C.roots.toFinset, 1 ≤ C.rootMultiplicity r := fun r hr => by
    rw [← Polynomial.count_roots C]
    exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hr)
  have hcard_pos : 1 ≤ C.roots.toFinset.card := by
    by_contra h0
    have hemp : C.roots.toFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.sum_empty] at hsum_mult; omega
  unfold canonInfDivisor
  split_ifs with h1
  · rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => (Polynomial.monic_X_sub_C r).pow _)]
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
    rw [hr₀, Finset.sum_singleton] at hsum_mult ⊢
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hsum_mult]
  · have hcard2 : C.roots.toFinset.card = 2 := by omega
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => (Polynomial.monic_X_sub_C r).pow _)]
    have hsum : ∑ r ∈ C.roots.toFinset,
        ((Polynomial.X - Polynomial.C r) ^ (2 * C.rootMultiplicity r - 2)).natDegree =
        ∑ r ∈ C.roots.toFinset, (2 * C.rootMultiplicity r - 2) :=
      Finset.sum_congr rfl fun r _ => by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hsum]
    have hsum2 : ∑ r ∈ C.roots.toFinset, (2 * C.rootMultiplicity r - 2) + 4 = 2 * d := by
      have h4 : (4 : ℕ) = ∑ _r ∈ C.roots.toFinset, 2 := by
        rw [Finset.sum_const, hcard2]; rfl
      rw [h4, ← Finset.sum_add_distrib, ← hsum_mult, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have := hge1 r hr; omega
    omega

lemma canonInfDivisor_eval_ne_zero {C : Polynomial QbarS} {t₀ : QbarS} (hCt₀ : C.eval t₀ ≠ 0) :
    (canonInfDivisor C).eval t₀ ≠ 0 := by
  have hC_ne : C ≠ 0 := fun h0 => hCt₀ (by simp [h0])
  unfold canonInfDivisor
  split_ifs <;> {
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq => ?_)
    subst hEq
    exact hCt₀ (Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hC_ne).mp (Multiset.mem_toFinset.mp hr)))
  }

lemma rootMultiplicity_map_algEquiv (σ : QbarS ≃ₐ[ℚ] QbarS) (f : Polynomial QbarS) (a : QbarS) :
    (f.map σ.toRingHom).rootMultiplicity (σ a) = f.rootMultiplicity a := by
  by_cases hf : f = 0
  · simp [hf]
  · have hfσ : f.map σ.toRingHom ≠ 0 :=
      fun h0 => hf (Polynomial.map_injective σ.toRingHom σ.injective (by rw [Polynomial.map_zero]; exact h0))
    have hiff : ∀ n : ℕ, (Polynomial.X - Polynomial.C (σ a)) ^ n ∣ f.map σ.toRingHom ↔
        (Polynomial.X - Polynomial.C a) ^ n ∣ f := fun n => by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q.map σ.symm.toRingHom, ?_⟩
        have h1 := congrArg (Polynomial.map σ.symm.toRingHom) hq
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_map] at h1
        have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id QbarS := by
          ext x; exact σ.symm_apply_apply x
        rw [hcomp, Polynomial.map_id] at h1
        simpa using h1
      · rintro ⟨q, hq⟩
        refine ⟨q.map σ.toRingHom, ?_⟩
        have h1 := congrArg (Polynomial.map σ.toRingHom) hq
        simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C] using h1
    apply le_antisymm
    · rw [Polynomial.le_rootMultiplicity_iff hf]
      exact (hiff _).mp (Polynomial.pow_rootMultiplicity_dvd _ _)
    · rw [Polynomial.le_rootMultiplicity_iff hfσ]
      exact (hiff _).mpr (Polynomial.pow_rootMultiplicity_dvd _ _)

lemma roots_map_algEquiv (σ : QbarS ≃ₐ[ℚ] QbarS) (f : Polynomial QbarS) :
    (f.map σ.toRingHom).roots = f.roots.map σ := by
  refine Multiset.ext.mpr fun y => ?_
  obtain ⟨a, rfl⟩ := σ.surjective y
  rw [Multiset.count_map_eq_count' σ _ σ.injective, Polynomial.count_roots, Polynomial.count_roots,
    rootMultiplicity_map_algEquiv]

lemma canonInfDivisor_map (σ : QbarS ≃ₐ[ℚ] QbarS) (C : Polynomial QbarS) :
    (canonInfDivisor C).map σ.toRingHom = canonInfDivisor (C.map σ.toRingHom) := by
  classical
  have htoFin : (C.map σ.toRingHom).roots.toFinset = C.roots.toFinset.image σ := by
    rw [roots_map_algEquiv, Multiset.toFinset_map]
  have hcard : (C.map σ.toRingHom).roots.toFinset.card = C.roots.toFinset.card := by
    rw [htoFin, Finset.card_image_of_injective _ σ.injective]
  unfold canonInfDivisor
  rw [hcard]
  split_ifs <;> {
    rw [Polynomial.map_prod, htoFin, Finset.prod_image (fun a _ b _ h => σ.injective h)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      rootMultiplicity_map_algEquiv]
    rfl
  }

/-- Under a Möbius transform `C' = C λ * mobiusHomog d p₁ p₀ q₁ q₀ C` preserving degree `d ≥ 3`,
`mobiusHomog (2 * d - 4) (canonInfDivisor C)` is a nonzero scalar multiple of `canonInfDivisor C'`. -/
lemma mobiusHomog_canonInfDivisor_associated {d : ℕ} (hd3 : 3 ≤ d)
    {p₁ p₀ q₁ q₀ lam : QbarS} (hdet : p₁ * q₀ - p₀ * q₁ ≠ 0) (hlam : lam ≠ 0)
    {C C' : Polynomial QbarS}
    (hC_deg : C.natDegree = d) (hC'_deg : C'.natDegree = d)
    (hcard_le : C.roots.toFinset.card ≤ 2)
    (hC'_eq : C' = Polynomial.C lam * mobiusHomog d p₁ p₀ q₁ q₀ C) :
    ∃ c_scale : QbarS, c_scale ≠ 0 ∧
      mobiusHomog (2 * d - 4) p₁ p₀ q₁ q₀ (canonInfDivisor C) =
        Polynomial.C c_scale * canonInfDivisor C' := by
  classical
  have hC_ne : C ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC_deg; omega
  have hC'_ne : C' ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC'_deg; omega
  have hsplit : C.Splits := IsAlgClosed.splits C
  -- Factor `C = C lc * ∏_{r ∈ S} (X - C r)^(mult r C)`
  set S : Finset QbarS := C.roots.toFinset
  have hC_prod : C = Polynomial.C C.leadingCoeff *
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ C.rootMultiplicity r := by
    have h1 := hsplit.eq_prod_roots
    -- `Multiset.prod (C.roots.map f) = ∏ r ∈ C.roots.toFinset, (f r)^(count r C.roots)`
    have hmult : ∀ (m : Multiset QbarS) (f : QbarS → Polynomial QbarS),
        (m.map f).prod = ∏ r ∈ m.toFinset, f r ^ Multiset.count r m := by
      intro m f
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ m.toFinset
        · rw [Finset.insert_eq_of_mem ha]
          rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha]
          rw [← mul_assoc, ← pow_succ', Multiset.count_cons_self]
          congr 1
          refine Finset.prod_congr rfl fun x hx => ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_add, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun x hx => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hne]
    conv_lhs => rw [h1]
    rw [hmult C.roots (fun r => Polynomial.X - Polynomial.C r)]
    congr 1
    exact Finset.prod_congr rfl fun r _ => by rw [Polynomial.count_roots C]
  have hsum_mult : ∑ r ∈ S, C.rootMultiplicity r = d := by
    have hcard : C.roots.card = d := by rw [← hsplit.natDegree_eq_card_roots, hC_deg]
    rw [← hcard, ← Multiset.toFinset_sum_count_eq C.roots]
    exact Finset.sum_congr rfl fun r _ => (Polynomial.count_roots C).symm
  have hge1 : ∀ r ∈ S, 1 ≤ C.rootMultiplicity r := fun r hr => by
    rw [← Polynomial.count_roots C]
    exact Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hr)
  -- Helper: `mobiusHomog` of a product of powers of linear factors
  have hmob_prod : ∀ (T : Finset QbarS) (e : QbarS → ℕ),
      mobiusHomog (∑ r ∈ T, e r) p₁ p₀ q₁ q₀
        (∏ r ∈ T, (Polynomial.X - Polynomial.C r) ^ e r) =
      ∏ r ∈ T, (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r)) ^ e r := by
    intro T e
    induction T using Finset.cons_induction with
    | empty => simp [mobiusHomog_one]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, Finset.prod_cons]
      have hdeg1 : ((Polynomial.X - Polynomial.C a) ^ e a).natDegree ≤ e a := by
        calc ((Polynomial.X - Polynomial.C a) ^ e a).natDegree
            ≤ e a * (Polynomial.X - Polynomial.C a).natDegree := Polynomial.natDegree_pow_le
          _ = e a := by rw [Polynomial.natDegree_X_sub_C, mul_one]
      have hdeg2 : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ e r).natDegree ≤ ∑ r ∈ s, e r := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => (Polynomial.monic_X_sub_C r).pow _)]
        exact Finset.sum_le_sum fun r _ => by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [mobiusHomog_mul p₁ p₀ q₁ q₀ hdeg1 hdeg2, ih]
      congr 1
      have h1 : (Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by simp
      simpa using mobiusHomog_pow (e a) p₁ p₀ q₁ q₀ h1
  -- Compute `mobiusHomog 1 (X - C r)`
  have hmob_lin : ∀ r : QbarS,
      mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r) =
        Polynomial.C (p₁ - r * q₁) * Polynomial.X + Polynomial.C (p₀ - r * q₀) := by
    intro r
    unfold mobiusHomog
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_X_one,
      Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, zero_sub, sub_zero,
      map_sub, map_neg, map_mul, map_one]
    ring
  -- Express `C'` as `C (lam * lc) * ∏_{r ∈ S} (mobiusHomog 1 (X - C r))^(mult r C)`
  have hC'_prod : C' = Polynomial.C (lam * C.leadingCoeff) *
      ∏ r ∈ S, (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r)) ^ C.rootMultiplicity r := by
    rw [hC'_eq]
    conv_lhs => rw [hC_prod]
    rw [mobiusHomog_C_mul, ← mul_assoc, ← map_mul]
    congr 1
    rw [← hsum_mult, hmob_prod]
  -- Every `r ∈ S` has `p₁ - r * q₁ ≠ 0` (else `deg C' < d`)
  have hlead_ne : ∀ r ∈ S, p₁ - r * q₁ ≠ 0 := by
    intro r hr h0
    have hdeg_r : (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r)).natDegree = 0 := by
      rw [hmob_lin r, h0, map_zero, zero_mul, zero_add, Polynomial.natDegree_C]
    have hdeg_le : C'.natDegree ≤ ∑ x ∈ S,
        C.rootMultiplicity x * (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C x)).natDegree := by
      rw [hC'_prod]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le S _) ?_
      exact Finset.sum_le_sum fun x _ => Polynomial.natDegree_pow_le
    have hlt : ∑ x ∈ S,
        C.rootMultiplicity x * (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C x)).natDegree <
        ∑ x ∈ S, C.rootMultiplicity x := by
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨r, hr, ?_⟩
      · have hle1 : (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C x)).natDegree ≤ 1 :=
          mobiusHomog_natDegree_le 1 p₁ p₀ q₁ q₀ _
        calc C.rootMultiplicity x * _ ≤ C.rootMultiplicity x * 1 := Nat.mul_le_mul_left _ hle1
          _ = C.rootMultiplicity x := mul_one _
      · rw [hdeg_r, mul_zero]; exact hge1 r hr
    omega
  -- Define `φ r = -(p₀ - r * q₀) / (p₁ - r * q₁)`
  let φ : QbarS → QbarS := fun r => -(p₀ - r * q₀) / (p₁ - r * q₁)
  have hlin_factor : ∀ r ∈ S,
      mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r) =
        Polynomial.C (p₁ - r * q₁) * (Polynomial.X - Polynomial.C (φ r)) := by
    intro r hr
    rw [hmob_lin r, mul_sub, ← map_mul]
    have hcancel : (p₁ - r * q₁) * φ r = -(p₀ - r * q₀) := by
      dsimp only [φ]; exact mul_div_cancel₀ _ (hlead_ne r hr)
    rw [hcancel, map_neg, sub_neg_eq_add]
  -- `φ` is injective on `S`
  have hφ_inj : Set.InjOn φ S := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have h1 := hlead_ne r₁ hr₁
    have h2 := hlead_ne r₂ hr₂
    dsimp only [φ] at hEq
    rw [div_eq_div_iff h1 h2] at hEq
    have h3 : (r₁ - r₂) * (p₁ * q₀ - p₀ * q₁) = 0 := by linear_combination hEq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hdet)
  -- Express `C'` as `C c₀ * ∏_{r ∈ S} (X - C (φ r))^(mult r C)`
  have hC'_factor : C' = Polynomial.C (lam * C.leadingCoeff * ∏ r ∈ S, (p₁ - r * q₁) ^ C.rootMultiplicity r) *
      ∏ r ∈ S, (Polynomial.X - Polynomial.C (φ r)) ^ C.rootMultiplicity r := by
    rw [hC'_prod]
    have hprod_eq : ∏ r ∈ S, (mobiusHomog 1 p₁ p₀ q₁ q₀ (Polynomial.X - Polynomial.C r)) ^ C.rootMultiplicity r =
        Polynomial.C (∏ r ∈ S, (p₁ - r * q₁) ^ C.rootMultiplicity r) *
        ∏ r ∈ S, (Polynomial.X - Polynomial.C (φ r)) ^ C.rootMultiplicity r := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [hlin_factor r hr, mul_pow, map_pow]
    rw [hprod_eq, ← mul_assoc, ← map_mul]
  have hc₀_ne : lam * C.leadingCoeff * ∏ r ∈ S, (p₁ - r * q₁) ^ C.rootMultiplicity r ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hlam (Polynomial.leadingCoeff_ne_zero.mpr hC_ne)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun r hr => pow_ne_zero _ (hlead_ne r hr)
  -- Match `C'.roots.toFinset = S.image φ` and `C'.rootMultiplicity (φ r) = C.rootMultiplicity r`
  have hC'_roots_toFin : C'.roots.toFinset = S.image φ := by
    ext y
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hC'_ne, Polynomial.IsRoot.def,
      Finset.mem_image]
    rw [hC'_factor, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
      or_iff_right hc₀_ne, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨r, hr, hpow0⟩
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpow0
      exact ⟨r, hr, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm⟩
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, hr, ?_⟩
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (by have := hge1 r hr; omega)]
  have hC'_mult : ∀ r ∈ S, C'.rootMultiplicity (φ r) = C.rootMultiplicity r := by
    intro r hr
    rw [hC'_factor, Polynomial.rootMultiplicity_mul (hC'_factor ▸ hC'_ne), Polynomial.rootMultiplicity_C, zero_add]
    rw [← Finset.mul_prod_erase S _ hr]
    have hprod_ne : (∏ x ∈ S.erase r, (Polynomial.X - Polynomial.C (φ x)) ^ C.rootMultiplicity x).eval (φ r) ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq => ?_)
      exact (Finset.ne_of_mem_erase hx) (hφ_inj (Finset.mem_of_mem_erase hx) hr hEq.symm)
    have hmul_ne : ((Polynomial.X - Polynomial.C (φ r)) ^ C.rootMultiplicity r) *
        (∏ x ∈ S.erase r, (Polynomial.X - Polynomial.C (φ x)) ^ C.rootMultiplicity x) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (Finset.prod_ne_zero_iff.mpr fun x _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    rw [Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero hprod_ne, add_zero]
  -- Now compare `mobiusHomog (2 * d - 4) (canonInfDivisor C)` and `canonInfDivisor C'`
  have hcard_eq : C'.roots.toFinset.card = S.card := by
    rw [hC'_roots_toFin, Finset.card_image_of_injOn hφ_inj]
  have hdeg_inf : (canonInfDivisor C).natDegree = 2 * d - 4 :=
    canonInfDivisor_natDegree hd3 hC_deg hcard_le
  unfold canonInfDivisor
  rw [hcard_eq]
  split_ifs with h1
  · have h1' : S.card = 1 := h1
    have hsum_e : ∑ r ∈ S, (2 * C.rootMultiplicity r - 4) = 2 * d - 4 := by
      obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1'
      rw [hr₀, Finset.sum_singleton] at hsum_mult ⊢
      rw [hsum_mult]
    refine ⟨∏ r ∈ S, (p₁ - r * q₁) ^ (2 * C.rootMultiplicity r - 4),
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hlead_ne r hr)), ?_⟩
    rw [← hsum_e, hmob_prod, hC'_roots_toFin, Finset.prod_image hφ_inj, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [hlin_factor r hr, mul_pow, map_pow, hC'_mult r hr]
  · have hcard_pos : 1 ≤ S.card := by
      by_contra h0
      have hemp : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum_mult; omega
    have h1' : S.card ≠ 1 := h1
    have hcard_le' : S.card ≤ 2 := hcard_le
    have hcard2 : S.card = 2 := by omega
    have hsum_e : ∑ r ∈ S, (2 * C.rootMultiplicity r - 2) = 2 * d - 4 := by
      have h4 : (4 : ℕ) = ∑ _r ∈ S, 2 := by rw [Finset.sum_const, hcard2]; rfl
      have hsum2 : ∑ r ∈ S, (2 * C.rootMultiplicity r - 2) + 4 = 2 * d := by
        rw [h4, ← Finset.sum_add_distrib, ← hsum_mult, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => by have := hge1 r hr; omega
      omega
    refine ⟨∏ r ∈ S, (p₁ - r * q₁) ^ (2 * C.rootMultiplicity r - 2),
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hlead_ne r hr)), ?_⟩
    rw [← hsum_e, hmob_prod, hC'_roots_toFin, Finset.prod_image hφ_inj, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [hlin_factor r hr, mul_pow, map_pow, hC'_mult r hr]

/-- **Galois Invariance of the Full Adjoint Subspace `V_{d-1}(D_cond * canonInfDivisor C)`**:
For any `d ≥ 3` with `g` absolutely irreducible, `g.totalDegree = d`, `g.coeff (single 1 d) ≠ 0`,
exact-degree basepoint-free birational parametrization `(A, B, C)` with `C.natDegree = d` and
`C.roots.toFinset.card ≤ 2`, Euler-trace conductor `D_cond` (`F₁(A, B, C) = D_cond * W₁` and
`D_cond.natDegree = (d - 1) * (d - 2)`), and any `σ ∈ Gal(ℚ̄/ℚ)`:
if `P ∈ ℚ̄[X, Y, Z]` is homogeneous of degree `d - 1` and `D_cond * canonInfDivisor C ∣ P(A, B, C)`,
then `D_cond * canonInfDivisor C ∣ (P.map σ)(A, B, C)`. -/
theorem galois_invariant_adjoint_subspace
    {g : IntBivPoly} {d : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (htd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    {A B C D_cond : Polynomial QbarS}
    (hA_deg : A.natDegree ≤ d) (hB_deg : B.natDegree ≤ d) (hC_deg : C.natDegree = d)
    (hbp : ∀ t : QbarS, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hcard_le : C.roots.toFinset.card ≤ 2)
    (htr : Transcendental QbarS
      (algebraMap (Polynomial QbarS) QbarFunS A / algebraMap (Polynomial QbarS) QbarFunS C))
    (hadj : IntermediateField.adjoin QbarS
      ({algebraMap (Polynomial QbarS) QbarFunS A / algebraMap (Polynomial QbarS) QbarFunS C,
        algebraMap (Polynomial QbarS) QbarFunS B / algebraMap (Polynomial QbarS) QbarFunS C} :
        Set QbarFunS) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarS) QbarFunS A / algebraMap (Polynomial QbarS) QbarFunS C,
        algebraMap (Polynomial QbarS) QbarFunS B / algebraMap (Polynomial QbarS) QbarFunS C]
      (toAlgClosure g) = 0)
    (hD_ne : D_cond ≠ 0)
    (hD_deg : D_cond.natDegree = (d - 1) * (d - 2))
    (hF1_eq : MvPolynomial.aeval ![A, B, C]
      (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarS))) =
      D_cond * (C * Polynomial.derivative A - A * Polynomial.derivative C))
    (σ : QbarS ≃ₐ[ℚ] QbarS)
    {P : MvPolynomial (Fin 3) QbarS} (hP_hom : P.IsHomogeneous (d - 1))
    (hP_dvd : D_cond * canonInfDivisor C ∣ MvPolynomial.aeval ![A, B, C] P) :
    D_cond * canonInfDivisor C ∣ MvPolynomial.aeval ![A, B, C] (P.map σ.toRingHom) := by
  -- Apply `τ := σ.symm` to `(A, B, C)`, producing a second birational parametrization `(Aτ, Bτ, Cτ)`
  set τ : QbarS ≃ₐ[ℚ] QbarS := σ.symm
  set Aτ : Polynomial QbarS := A.map τ.toRingHom
  set Bτ : Polynomial QbarS := B.map τ.toRingHom
  set Cτ : Polynomial QbarS := C.map τ.toRingHom
  set Dτ : Polynomial QbarS := D_cond.map τ.toRingHom
  have hC_ne : C ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC_deg; omega
  have hAτ_deg : Aτ.natDegree ≤ d := by
    rw [Polynomial.natDegree_map_eq_of_injective τ.injective]; exact hA_deg
  have hBτ_deg : Bτ.natDegree ≤ d := by
    rw [Polynomial.natDegree_map_eq_of_injective τ.injective]; exact hB_deg
  have hCτ_deg : Cτ.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective τ.injective]; exact hC_deg
  have hCτ_ne : Cτ ≠ 0 :=
    fun h0 => hC_ne (Polynomial.map_injective τ.toRingHom τ.injective (by rw [Polynomial.map_zero]; exact h0))
  -- Lift `τ` to a ring automorphism `τFun : QbarFunS ≃+* QbarFunS`
  let τPoly : Polynomial QbarS ≃+* Polynomial QbarS := Polynomial.mapEquiv τ.toRingEquiv
  have hτPoly_nzd : (nonZeroDivisors (Polynomial QbarS)).map τPoly.toMonoidHom =
      nonZeroDivisors (Polynomial QbarS) := by
    ext f
    simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact (map_ne_zero_iff τPoly τPoly.injective).mpr hg
    · intro hf
      refine ⟨τPoly.symm f, ?_, τPoly.apply_symm_apply f⟩
      exact (map_ne_zero_iff τPoly.symm τPoly.symm.injective).mpr hf
  let τFun : QbarFunS ≃+* QbarFunS :=
    IsLocalization.ringEquivOfRingEquiv QbarFunS QbarFunS τPoly hτPoly_nzd
  have hτFun_poly : ∀ f : Polynomial QbarS,
      τFun (algebraMap (Polynomial QbarS) QbarFunS f) =
        algebraMap (Polynomial QbarS) QbarFunS (f.map τ.toRingHom) := fun f => by
    have h := IsLocalization.ringEquivOfRingEquiv_eq (S := QbarFunS) (Q := QbarFunS) hτPoly_nzd f
    simpa [τFun, τPoly] using h
  have hτFun_qbar : ∀ c : QbarS,
      τFun (algebraMap QbarS QbarFunS c) = algebraMap QbarS QbarFunS (τ c) := fun c => by
    rw [IsScalarTower.algebraMap_apply QbarS (Polynomial QbarS) QbarFunS]
    change τFun (algebraMap (Polynomial QbarS) QbarFunS (Polynomial.C c)) = _
    rw [hτFun_poly, Polynomial.map_C]
    exact (IsScalarTower.algebraMap_apply QbarS (Polynomial QbarS) QbarFunS (τ c)).symm
  set x : QbarFunS := algebraMap (Polynomial QbarS) QbarFunS A / algebraMap (Polynomial QbarS) QbarFunS C
  set y : QbarFunS := algebraMap (Polynomial QbarS) QbarFunS B / algebraMap (Polynomial QbarS) QbarFunS C
  set xτ : QbarFunS := algebraMap (Polynomial QbarS) QbarFunS Aτ / algebraMap (Polynomial QbarS) QbarFunS Cτ
  set yτ : QbarFunS := algebraMap (Polynomial QbarS) QbarFunS Bτ / algebraMap (Polynomial QbarS) QbarFunS Cτ
  have hxτ_eq : τFun x = xτ := by
    dsimp only [x, xτ, Aτ, Cτ]; rw [map_div₀, hτFun_poly, hτFun_poly]
  have hyτ_eq : τFun y = yτ := by
    dsimp only [y, yτ, Bτ, Cτ]; rw [map_div₀, hτFun_poly, hτFun_poly]
  -- Transfer transcendence, `adjoin = ⊤`, and `g(xτ, yτ) = 0` via `τFun`
  have htrτ : Transcendental QbarS xτ := by
    intro ⟨f, hf_ne, hfev⟩
    apply htr
    refine ⟨f.map τ.symm.toRingHom,
      fun h0 => hf_ne (Polynomial.map_injective τ.symm.toRingHom τ.symm.injective (by rw [Polynomial.map_zero]; exact h0)), ?_⟩
    apply τFun.injective
    rw [map_zero, ← hfev, ← hxτ_eq]
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    change τFun.toRingHom (Polynomial.eval₂ _ x f) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    ext c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hτFun_qbar]
    exact congrArg (algebraMap QbarS QbarFunS) (τ.apply_symm_apply c)
  have hadjτ : IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let K_pre : IntermediateField QbarS QbarFunS :=
      { carrier := {w | τFun w ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)}
        add_mem' := fun {a b} ha hb => by
          show τFun (a + b) ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [map_add]; exact add_mem ha hb
        zero_mem' := by
          show τFun 0 ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [map_zero]; exact zero_mem _
        mul_mem' := fun {a b} ha hb => by
          show τFun (a * b) ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [map_mul]; exact mul_mem ha hb
        one_mem' := by
          show τFun 1 ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [map_one]; exact one_mem _
        inv_mem' := fun a ha => by
          show τFun a⁻¹ ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [map_inv₀]; exact inv_mem ha
        algebraMap_mem' := fun c => by
          show τFun (algebraMap QbarS QbarFunS c) ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
          rw [hτFun_qbar]; exact algebraMap_mem _ (τ c) }
    have hle : IntermediateField.adjoin QbarS ({x, y} : Set QbarFunS) ≤ K_pre := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · show τFun x ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
        rw [hxτ_eq]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
      · show τFun y ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS)
        rw [hyτ_eq]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hmem : τFun.symm z ∈ K_pre := hle (by rw [hadj]; trivial)
    have hmem' : τFun (τFun.symm z) ∈ IntermediateField.adjoin QbarS ({xτ, yτ} : Set QbarFunS) := hmem
    simpa using hmem'
  have honτ : MvPolynomial.aeval ![xτ, yτ] (toAlgClosure g) = 0 := by
    have h1 := congrArg τFun hon
    rw [map_zero] at h1
    rw [← h1, ← hxτ_eq, ← hyτ_eq]
    unfold toAlgClosure
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map]
    symm
    change τFun.toRingHom (MvPolynomial.eval₂ _ _ g) = _
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · ext i; fin_cases i <;> simp
  -- By `algEquiv_of_birational_param`, there exists `e : QbarFunS ≃ₐ[QbarS] QbarFunS` sending `x ↦ xτ, y ↦ yτ`
  obtain ⟨e, hex, hey⟩ := algEquiv_of_birational_param hg hdegX hdegY
    (Or.inl htr) hadj hon (Or.inl htrτ) hadjτ honτ
  obtain ⟨p₁, p₀, q₁, q₀, hdet, hL₂_ne, heX⟩ := ratFunc_algEquiv_eq_mobius e
  -- Compare `(Aτ, Bτ, Cτ)` with `(μ_d A, μ_d B, μ_d C)`
  set Am : Polynomial QbarS := mobiusHomog d p₁ p₀ q₁ q₀ A
  set Bm : Polynomial QbarS := mobiusHomog d p₁ p₀ q₁ q₀ B
  set Cm : Polynomial QbarS := mobiusHomog d p₁ p₀ q₁ q₀ C
  set L₂ : Polynomial QbarS := Polynomial.C q₁ * Polynomial.X + Polynomial.C q₀
  have hL₂_rf : algebraMap (Polynomial QbarS) QbarFunS L₂ ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hL₂_ne
  have hCm_ne : Cm ≠ 0 := by
    intro h0
    have heC := ratFunc_algEquiv_mobius_eval e hL₂_ne heX (le_of_eq hC_deg)
    change e (algebraMap (Polynomial QbarS) QbarFunS C) = algebraMap _ _ Cm / _ at heC
    rw [h0, map_zero, zero_div] at heC
    have hC_rf : algebraMap (Polynomial QbarS) QbarFunS C ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hC_ne
    exact hC_rf (e.injective (heC.trans (map_zero e).symm))
  have hAmC : Am * Cτ = Aτ * Cm := by
    apply RatFunc.algebraMap_injective QbarS
    rw [map_mul, map_mul]
    have h1 : algebraMap (Polynomial QbarS) QbarFunS Am / algebraMap (Polynomial QbarS) QbarFunS Cm = xτ := by
      rw [← hex]
      dsimp only [x]
      rw [map_div₀, ratFunc_algEquiv_mobius_eval e hL₂_ne heX hA_deg,
        ratFunc_algEquiv_mobius_eval e hL₂_ne heX (le_of_eq hC_deg)]
      change _ = (algebraMap (Polynomial QbarS) QbarFunS Am / algebraMap (Polynomial QbarS) QbarFunS L₂ ^ d) /
        (algebraMap (Polynomial QbarS) QbarFunS Cm / algebraMap (Polynomial QbarS) QbarFunS L₂ ^ d)
      field_simp [hL₂_rf]
    have hCm_rf : algebraMap (Polynomial QbarS) QbarFunS Cm ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hCm_ne
    have hCτ_rf : algebraMap (Polynomial QbarS) QbarFunS Cτ ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hCτ_ne
    dsimp only [xτ] at h1
    rw [div_eq_div_iff hCm_rf hCτ_rf] at h1
    exact h1
  have hBmC : Bm * Cτ = Bτ * Cm := by
    apply RatFunc.algebraMap_injective QbarS
    rw [map_mul, map_mul]
    have h1 : algebraMap (Polynomial QbarS) QbarFunS Bm / algebraMap (Polynomial QbarS) QbarFunS Cm = yτ := by
      rw [← hey]
      dsimp only [y]
      rw [map_div₀, ratFunc_algEquiv_mobius_eval e hL₂_ne heX hB_deg,
        ratFunc_algEquiv_mobius_eval e hL₂_ne heX (le_of_eq hC_deg)]
      change _ = (algebraMap (Polynomial QbarS) QbarFunS Bm / algebraMap (Polynomial QbarS) QbarFunS L₂ ^ d) /
        (algebraMap (Polynomial QbarS) QbarFunS Cm / algebraMap (Polynomial QbarS) QbarFunS L₂ ^ d)
      field_simp [hL₂_rf]
    have hCm_rf : algebraMap (Polynomial QbarS) QbarFunS Cm ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hCm_ne
    have hCτ_rf : algebraMap (Polynomial QbarS) QbarFunS Cτ ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hCτ_ne
    dsimp only [yτ] at h1
    rw [div_eq_div_iff hCm_rf hCτ_rf] at h1
    exact h1
  -- Since `IsCoprime A C`, we have `IsCoprime Aτ Cτ`, hence `Cτ ∣ Cm`; since `deg Cm ≤ d = deg Cτ`, `Cτ = C lam * Cm`.
  have hcopAC : IsCoprime A C := isCoprime_A_C_of_full_Y_deg htd hYd hC_ne hbp hon
  have hcopAτCτ : IsCoprime Aτ Cτ := hcopAC.map (Polynomial.mapRingHom τ.toRingHom)
  have hCτ_dvd_Cm : Cτ ∣ Cm := hcopAτCτ.symm.dvd_of_dvd_mul_left ⟨Am, by rw [← hAmC, mul_comm]⟩
  obtain ⟨u_sc, hu_sc⟩ := hCτ_dvd_Cm
  have hu_ne : u_sc ≠ 0 := fun h0 => hCm_ne (by rw [hu_sc, h0, mul_zero])
  have hu_deg : u_sc.natDegree = 0 := by
    have h1 : Cm.natDegree ≤ d := mobiusHomog_natDegree_le d p₁ p₀ q₁ q₀ C
    rw [hu_sc, Polynomial.natDegree_mul hCτ_ne hu_ne, hCτ_deg] at h1
    omega
  set lam_inv : QbarS := u_sc.coeff 0
  have hu_eq : u_sc = Polynomial.C lam_inv := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
  have hlam_inv_ne : lam_inv ≠ 0 := fun h0 => hu_ne (by rw [hu_eq, h0, map_zero])
  set lam : QbarS := lam_inv⁻¹
  have hlam_ne : lam ≠ 0 := inv_ne_zero hlam_inv_ne
  have hCτ_eq : Cτ = Polynomial.C lam * Cm := by
    rw [hu_sc, hu_eq, mul_comm Cτ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam_inv_ne, map_one, one_mul]
  have hAτ_eq : Aτ = Polynomial.C lam * Am := by
    have h1 : (Polynomial.C lam * Am) * Cτ = Aτ * Cτ := by
      calc (Polynomial.C lam * Am) * Cτ = Polynomial.C lam * (Am * Cτ) := by ring
        _ = Polynomial.C lam * (Aτ * Cm) := by rw [hAmC]
        _ = Aτ * (Polynomial.C lam * Cm) := by ring
        _ = Aτ * Cτ := by rw [← hCτ_eq]
    exact (mul_right_cancel₀ hCτ_ne h1).symm
  have hBτ_eq : Bτ = Polynomial.C lam * Bm := by
    have h1 : (Polynomial.C lam * Bm) * Cτ = Bτ * Cτ := by
      calc (Polynomial.C lam * Bm) * Cτ = Polynomial.C lam * (Bm * Cτ) := by ring
        _ = Polynomial.C lam * (Bτ * Cm) := by rw [hBmC]
        _ = Bτ * (Polynomial.C lam * Cm) := by ring
        _ = Bτ * Cτ := by rw [← hCτ_eq]
    exact (mul_right_cancel₀ hCτ_ne h1).symm
  -- Relate `Dτ` and `mobiusHomog ((d-1)*(d-2)) D_cond` via `F₁` and `W₁`
  set F : MvPolynomial (Fin 3) QbarS := (homogBiv g d).map (Int.castRingHom QbarS)
  have hF1_hom : (MvPolynomial.pderiv 1 F).IsHomogeneous (d - 1) := by
    have hmap : MvPolynomial.pderiv 1 F =
        (homogBiv (MvPolynomial.pderiv 1 g) (d - 1)).map (Int.castRingHom QbarS) := by
      dsimp only [F]; rw [MvPolynomial.pderiv_map, pderiv_one_homogBiv (by omega : g.totalDegree ≤ d)]
    rw [hmap]
    have hdeg_p1 : (MvPolynomial.pderiv 1 g).totalDegree ≤ d - 1 := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro e he
      have hne' : (MvPolynomial.pderiv 1 g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [MvPolynomial.coeff_pderiv] at hne'
      have he1 : e + Finsupp.single 1 1 ∈ g.support := by
        rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, zero_mul] at hne'; exact hne' rfl
      have htot := MvPolynomial.le_totalDegree he1
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at htot
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp at htot; omega
    exact (isHomogeneous_homogBiv hdeg_p1).map (Int.castRingHom QbarS)
  -- Apply `τ` to `hF1_eq`
  have hF1τ : MvPolynomial.aeval ![Aτ, Bτ, Cτ] (MvPolynomial.pderiv 1 F) =
      Dτ * (Cτ * Polynomial.derivative Aτ - Aτ * Polynomial.derivative Cτ) := by
    have h1 := congrArg (Polynomial.map τ.toRingHom) hF1_eq
    have hmap_aeval : ∀ Q : MvPolynomial (Fin 3) QbarS,
        (MvPolynomial.aeval ![A, B, C] Q).map τ.toRingHom =
          MvPolynomial.aeval ![Aτ, Bτ, Cτ] (Q.map τ.toRingHom) := fun Q => by
      have hcomp : (Polynomial.mapRingHom τ.toRingHom).comp
          (MvPolynomial.aeval ![A, B, C] : MvPolynomial (Fin 3) QbarS →ₐ[QbarS] Polynomial QbarS).toRingHom =
          (MvPolynomial.aeval ![Aτ, Bτ, Cτ] : MvPolynomial (Fin 3) QbarS →ₐ[QbarS] Polynomial QbarS).toRingHom.comp
          (MvPolynomial.map τ.toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [Polynomial.mapRingHom]
        · intro i; fin_cases i <;> simp [Aτ, Bτ, Cτ]
      exact RingHom.congr_fun hcomp Q
    have hF1_fix : (MvPolynomial.pderiv 1 F).map τ.toRingHom = MvPolynomial.pderiv 1 F := by
      dsimp only [F]
      rw [MvPolynomial.pderiv_map, MvPolynomial.map_map]
      congr 1; exact congrArg MvPolynomial.map (RingHom.ext_int _ _)
    rw [hmap_aeval, hF1_fix, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_mul, ← Polynomial.derivative_map, ← Polynomial.derivative_map] at h1
    exact h1
  -- Compute LHS of `hF1τ` via `mobiusHomog_aeval_homog` and homogeneity
  have hW1_deg : (C * Polynomial.derivative A - A * Polynomial.derivative C).natDegree ≤ 2 * d - 2 := by
    have h1 : (C * Polynomial.derivative A - A * Polynomial.derivative C).coeff (2 * d - 1) = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
      have ha_only : ∀ p ∈ Finset.antidiagonal (2 * d - 1),
          C.coeff p.1 * (Polynomial.derivative A).coeff p.2 =
          if p = (d, d - 1) then C.coeff d * ((d : QbarS) * A.coeff d) else 0 := by
        intro p hp
        have hsum := Finset.mem_antidiagonal.mp hp
        split_ifs with heq
        · subst heq; rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega,
            Nat.cast_sub (by omega : 1 ≤ d)]; ring
        · by_cases h1 : d < p.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C.natDegree < p.1), zero_mul]
          · have h2 : d < p.2 + 1 := by
              by_contra hle
              exact heq (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg h2), zero_mul, mul_zero]
      have hc_only : ∀ p ∈ Finset.antidiagonal (2 * d - 1),
          A.coeff p.1 * (Polynomial.derivative C).coeff p.2 =
          if p = (d, d - 1) then A.coeff d * ((d : QbarS) * C.coeff d) else 0 := by
        intro p hp
        have hsum := Finset.mem_antidiagonal.mp hp
        split_ifs with heq
        · subst heq; rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega,
            Nat.cast_sub (by omega : 1 ≤ d)]; ring
        · by_cases h1 : d < p.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA_deg h1), zero_mul]
          · have h2 : d < p.2 + 1 := by
              by_contra hle
              exact heq (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C.natDegree < p.2 + 1), zero_mul, mul_zero]
      rw [Finset.sum_congr rfl ha_only, Finset.sum_congr rfl hc_only]
      have hmem : (d, d - 1) ∈ Finset.antidiagonal (2 * d - 1) := Finset.mem_antidiagonal.mpr (by omega)
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]; ring
    have hle : (C * Polynomial.derivative A - A * Polynomial.derivative C).natDegree ≤ 2 * d - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hda : (Polynomial.derivative A).natDegree ≤ d - 1 :=
          le_trans (Polynomial.natDegree_derivative_le A) (Nat.sub_le_sub_right hA_deg 1)
        omega
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have hdc : (Polynomial.derivative C).natDegree ≤ d - 1 :=
          le_trans (Polynomial.natDegree_derivative_le C) (by omega)
        omega
    by_contra hgt
    push_neg at hgt
    have heq_deg : (C * Polynomial.derivative A - A * Polynomial.derivative C).natDegree = 2 * d - 1 := by omega
    have hne : (C * Polynomial.derivative A - A * Polynomial.derivative C) ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at heq_deg; omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq_deg]; exact h1)
  have hW1_ne : C * Polynomial.derivative A - A * Polynomial.derivative C ≠ 0 := by
    intro h0
    have hdvd' : C ∣ Polynomial.derivative C :=
      hcopAC.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative A, (sub_eq_zero.mp h0).symm⟩
    have hder_ne : Polynomial.derivative C ≠ 0 := fun hdz => by
      have := (Polynomial.derivative_eq_zero (p := C)).mp hdz; omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd' hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : C.natDegree ≠ 0)
    omega
  have hmob_W1_ne : mobiusHomog (2 * d - 2) p₁ p₀ q₁ q₀
      (C * Polynomial.derivative A - A * Polynomial.derivative C) ≠ 0 := by
    intro h0
    have heW := ratFunc_algEquiv_mobius_eval e hL₂_ne heX hW1_deg
    rw [h0, map_zero, zero_div] at heW
    have hW1_rf : algebraMap (Polynomial QbarS) QbarFunS
        (C * Polynomial.derivative A - A * Polynomial.derivative C) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarS)).mpr hW1_ne
    exact hW1_rf (e.injective (heW.trans (map_zero e).symm))
  have hW1τ_eq : Cτ * Polynomial.derivative Aτ - Aτ * Polynomial.derivative Cτ =
      Polynomial.C (lam ^ 2 * (p₁ * q₀ - p₀ * q₁)) *
        mobiusHomog (2 * d - 2) p₁ p₀ q₁ q₀ (C * Polynomial.derivative A - A * Polynomial.derivative C) := by
    rw [hAτ_eq, hCτ_eq, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
    have h1 : (Polynomial.C lam * Cm) * (Polynomial.C lam * Polynomial.derivative Am) -
        (Polynomial.C lam * Am) * (Polynomial.C lam * Polynomial.derivative Cm) =
        Polynomial.C (lam ^ 2) * (Cm * Polynomial.derivative Am - Am * Polynomial.derivative Cm) := by
      rw [map_pow]; ring
    rw [h1, mobiusHomog_wronskian (by omega : 1 ≤ d) p₁ p₀ q₁ q₀ hA_deg (le_of_eq hC_deg),
      ← mul_assoc, ← map_mul]
  have hF1τ_mob : MvPolynomial.aeval ![Aτ, Bτ, Cτ] (MvPolynomial.pderiv 1 F) =
      Polynomial.C (lam ^ (d - 1)) *
        mobiusHomog ((d - 1) * d) p₁ p₀ q₁ q₀ (D_cond * (C * Polynomial.derivative A - A * Polynomial.derivative C)) := by
    rw [hAτ_eq, hBτ_eq, hCτ_eq]
    have hscale := aeval_fin3_scale hF1_hom (Polynomial.C lam) Am Bm Cm
    rw [hscale, map_pow, mobiusHomog_aeval_homog p₁ p₀ q₁ q₀ hA_deg hB_deg (le_of_eq hC_deg) hF1_hom, hF1_eq]
  have hdeg_split : (d - 1) * d = (d - 1) * (d - 2) + (2 * d - 2) := by
    have : (d - 1) * (d - 2) + 2 * (d - 1) = (d - 1) * d := by
      rw [mul_comm 2 (d - 1), ← mul_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
    omega
  rw [hdeg_split, mobiusHomog_mul p₁ p₀ q₁ q₀ (le_of_eq hD_deg) hW1_deg] at hF1τ_mob
  -- Cancel `mobiusHomog (2*d-2) W₁ ≠ 0` to get `Dτ = C c₁ * mobiusHomog ((d-1)*(d-2)) D_cond`
  have hDτ_mob : Dτ * Polynomial.C (lam ^ 2 * (p₁ * q₀ - p₀ * q₁)) =
      Polynomial.C (lam ^ (d - 1)) * mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond := by
    apply mul_right_cancel₀ hmob_W1_ne
    calc Dτ * Polynomial.C (lam ^ 2 * (p₁ * q₀ - p₀ * q₁)) *
            mobiusHomog (2 * d - 2) p₁ p₀ q₁ q₀ (C * Polynomial.derivative A - A * Polynomial.derivative C)
        = Dτ * (Cτ * Polynomial.derivative Aτ - Aτ * Polynomial.derivative Cτ) := by
          rw [hW1τ_eq]; ring
      _ = MvPolynomial.aeval ![Aτ, Bτ, Cτ] (MvPolynomial.pderiv 1 F) := hF1τ.symm
      _ = Polynomial.C (lam ^ (d - 1)) *
            (mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond *
              mobiusHomog (2 * d - 2) p₁ p₀ q₁ q₀ (C * Polynomial.derivative A - A * Polynomial.derivative C)) := hF1τ_mob
      _ = (Polynomial.C (lam ^ (d - 1)) * mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond) *
            mobiusHomog (2 * d - 2) p₁ p₀ q₁ q₀ (C * Polynomial.derivative A - A * Polynomial.derivative C) := by ring
  have hDτ_dvd_mob : Dτ ∣ mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond := by
    refine ⟨Polynomial.C ((lam ^ (d - 1))⁻¹ * (lam ^ 2 * (p₁ * q₀ - p₀ * q₁))), ?_⟩
    have hlam_pow_ne : lam ^ (d - 1) ≠ 0 := pow_ne_zero _ hlam_ne
    calc mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond
        = Polynomial.C ((lam ^ (d - 1))⁻¹) *
            (Polynomial.C (lam ^ (d - 1)) * mobiusHomog ((d - 1) * (d - 2)) p₁ p₀ q₁ q₀ D_cond) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam_pow_ne, map_one, one_mul]
      _ = Polynomial.C ((lam ^ (d - 1))⁻¹) * (Dτ * Polynomial.C (lam ^ 2 * (p₁ * q₀ - p₀ * q₁))) := by
          rw [hDτ_mob]
      _ = Dτ * (Polynomial.C ((lam ^ (d - 1))⁻¹) * Polynomial.C (lam ^ 2 * (p₁ * q₀ - p₀ * q₁))) := by
          ring
      _ = Dτ * Polynomial.C ((lam ^ (d - 1))⁻¹ * (lam ^ 2 * (p₁ * q₀ - p₀ * q₁))) := by
          rw [← map_mul]
  -- Also `canonInfDivisor Cτ ∣ mobiusHomog (2 * d - 4) (canonInfDivisor C)`
  obtain ⟨c_inf, _, hc_inf⟩ := mobiusHomog_canonInfDivisor_associated hd3 hdet hlam_ne hC_deg hCτ_deg hcard_le hCτ_eq
  have hinfτ_dvd_mob : canonInfDivisor Cτ ∣ mobiusHomog (2 * d - 4) p₁ p₀ q₁ q₀ (canonInfDivisor C) := by
    rw [hc_inf]; exact dvd_mul_left _ _
  -- Now transfer `D_cond * canonInfDivisor C ∣ P(A, B, C)` to `Dτ * canonInfDivisor Cτ ∣ P(Aτ, Bτ, Cτ)`
  obtain ⟨Q, hQ⟩ := hP_dvd
  have hP_deg : (MvPolynomial.aeval ![A, B, C] P).natDegree ≤ (d - 1) * d :=
    natDegree_aeval_homog_le' hP_hom hA_deg hB_deg (le_of_eq hC_deg)
  have hDinf_deg : (canonInfDivisor C).natDegree = 2 * d - 4 :=
    canonInfDivisor_natDegree hd3 hC_deg hcard_le
  have hQ_deg : Q.natDegree ≤ 2 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hmul_deg := Polynomial.natDegree_mul (mul_ne_zero hD_ne (canonInfDivisor_ne_zero C)) hQ0
      rw [← hQ, Polynomial.natDegree_mul hD_ne (canonInfDivisor_ne_zero C), hD_deg, hDinf_deg] at hmul_deg
      have harith : (d - 1) * (d - 2) + (2 * d - 4) + 2 = (d - 1) * d := by
        have h1 : (d - 1) * (d - 2) + 2 * (d - 1) = (d - 1) * d := by
          rw [mul_comm 2 (d - 1), ← mul_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
        omega
      omega
  have hPτ_eq : MvPolynomial.aeval ![Aτ, Bτ, Cτ] P =
      Polynomial.C (lam ^ (d - 1)) * mobiusHomog ((d - 1) * d) p₁ p₀ q₁ q₀ (MvPolynomial.aeval ![A, B, C] P) := by
    rw [hAτ_eq, hBτ_eq, hCτ_eq, aeval_fin3_scale hP_hom (Polynomial.C lam) Am Bm Cm, map_pow,
      mobiusHomog_aeval_homog p₁ p₀ q₁ q₀ hA_deg hB_deg (le_of_eq hC_deg) hP_hom]
  have hfull_split : (d - 1) * d = ((d - 1) * (d - 2) + (2 * d - 4)) + 2 := by
    have h1 : (d - 1) * (d - 2) + 2 * (d - 1) = (d - 1) * d := by
      rw [mul_comm 2 (d - 1), ← mul_add, Nat.sub_add_cancel (by omega : 2 ≤ d)]
    omega
  have hDfull_deg : (D_cond * canonInfDivisor C).natDegree ≤ (d - 1) * (d - 2) + (2 * d - 4) := by
    rw [Polynomial.natDegree_mul hD_ne (canonInfDivisor_ne_zero C), hD_deg, hDinf_deg]
  have hPτ_dvd : Dτ * canonInfDivisor Cτ ∣ MvPolynomial.aeval ![Aτ, Bτ, Cτ] P := by
    rw [hPτ_eq, hQ, hfull_split, mobiusHomog_mul p₁ p₀ q₁ q₀ hDfull_deg hQ_deg,
      mobiusHomog_mul p₁ p₀ q₁ q₀ (le_of_eq hD_deg) (le_of_eq hDinf_deg)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (mul_dvd_mul hDτ_dvd_mob hinfτ_dvd_mob) _) _
  -- Finally apply `σ` (`= τ.symm`) to `hPτ_dvd`.
  obtain ⟨R, hR⟩ := hPτ_dvd
  refine ⟨R.map σ.toRingHom, ?_⟩
  have h1 := congrArg (Polynomial.map σ.toRingHom) hR
  have hmap_aeval_σ :
      (MvPolynomial.aeval ![Aτ, Bτ, Cτ] P).map σ.toRingHom =
        MvPolynomial.aeval ![A, B, C] (P.map σ.toRingHom) := by
    have hcomp : (Polynomial.mapRingHom σ.toRingHom).comp
        (MvPolynomial.aeval ![Aτ, Bτ, Cτ] : MvPolynomial (Fin 3) QbarS →ₐ[QbarS] Polynomial QbarS).toRingHom =
        (MvPolynomial.aeval ![A, B, C] : MvPolynomial (Fin 3) QbarS →ₐ[QbarS] Polynomial QbarS).toRingHom.comp
        (MvPolynomial.map σ.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Polynomial.mapRingHom]
      · intro i
        have hcomp_id' : ((σ : QbarS →+* QbarS).comp (τ : QbarS →+* QbarS)) = RingHom.id QbarS := by
          ext x; exact σ.apply_symm_apply x
        fin_cases i <;> {
          dsimp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.coe_toRingHom,
            Polynomial.coe_mapRingHom, Aτ, Bτ, Cτ]
          rw [MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.aeval_X]
          dsimp
          rw [Polynomial.map_map, hcomp_id', Polynomial.map_id]
        }
    exact RingHom.congr_fun hcomp P
  rw [hmap_aeval_σ, Polynomial.map_mul, Polynomial.map_mul] at h1
  have hcomp_id : σ.toRingHom.comp τ.toRingHom = RingHom.id QbarS := by
    ext x; exact σ.apply_symm_apply x
  have hDσ : Dτ.map σ.toRingHom = D_cond := by
    dsimp only [Dτ]; rw [Polynomial.map_map, hcomp_id, Polynomial.map_id]
  have hCσ : Cτ.map σ.toRingHom = C := by
    dsimp only [Cτ]; rw [Polynomial.map_map, hcomp_id, Polynomial.map_id]
  rw [hDσ, canonInfDivisor_map σ Cτ, hCσ] at h1
  exact h1

end MobiusAndGalois

end Smale5
