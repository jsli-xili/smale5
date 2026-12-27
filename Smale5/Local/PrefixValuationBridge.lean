/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Local.BranchInitialPrefix
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # From local valuations to integral coefficients

Bounds at individual finite places give algebraic integrality after multiplication by a
common denominator.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Polynomial
open IsDedekindDomain

namespace Smale5

private abbrev QbarVal := AlgebraicClosure ℚ

/-! ### 1. Local Single-Prime Valuation Hypothesis -/

/-- **Local Single-Prime Initial-Prefix Valuation Hypothesis**:
Over any number field `K` and any finite place `v : HeightOneSpectrum (NumberField.RingOfIntegers K)`,
for a monic bivariate polynomial `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` whose discriminant
resultant `Δ = Res_Y(G, G')` has `T`-order `ν` and leading coefficient `δ_ν = Δ.coeff ν ≠ 0`,
and any formal power series root `y : ℕ → K` of `G`, the `v`-valuation of `y n` (`n ≤ ν`) is
bounded by a polynomial-in-`(d, ν)` power of `(v(δ_ν * d!))⁻¹`. -/
def LocalPrefixValuationHyp : Prop :=
  ∃ C e : ℕ,
    ∀ (K : Type) [Field K] [NumberField K]
      (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
      (d ν : ℕ) (G : Polynomial (Polynomial K)) (y : ℕ → K),
      1 ≤ d →
      G.Monic → G.natDegree = d →
      (∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1) →
      (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) →
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) →
      ∀ n ≤ ν,
        v.valuation K
          (((G.resultant G.derivative d (d - 1)).coeff ν * (d.factorial : K)) ^
            (C * (d + ν + 1) ^ e) * y n) ≤ 1

/-! ### 2. Polynomial Taylor Expansion and Subfield Descent of Formal Roots -/

/-- Exact quadratic Taylor identity `P(a + b) = P(a) + P'(a) * b + b^2 * Q` over any
commutative ring. -/
lemma poly_eval_add_taylor {R : Type*} [CommRing R] (P : R[X]) (a b : R) :
    ∃ Q : R, P.eval (a + b) = P.eval a + P.derivative.eval a * b + b ^ 2 * Q := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Qp, hp⟩ := ihp
    obtain ⟨Qq, hq⟩ := ihq
    refine ⟨Qp + Qq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n c =>
    have hpow : ∀ m : ℕ, ∃ Qm : R, (a + b) ^ m = a ^ m + (m : R) * a ^ (m - 1) * b + b ^ 2 * Qm := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨Qm, hm⟩ := ih
        rcases m with _ | m
        · exact ⟨0, by simp⟩
        · refine ⟨(a + b) * Qm + (m + 1 : R) * a ^ m, ?_⟩
          rw [pow_succ', hm]
          push_cast
          ring
    obtain ⟨Qn, hn⟩ := hpow n
    refine ⟨c * Qn, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    rw [hn]
    ring

/-- Polynomial-in-`T` ring hom induced by a ring hom `f : R →+* S` applied twice:
`R[T][Y] →+* S[T][Y]`. -/
def mapBivPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial S) :=
  Polynomial.mapRingHom (Polynomial.mapRingHom f)

lemma mapBivPoly_coeff {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (G : Polynomial (Polynomial R)) (j k : ℕ) :
    ((mapBivPoly f G).coeff j).coeff k = f ((G.coeff j).coeff k) := by
  simp [mapBivPoly]

lemma mapBivPoly_derivative {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (G : Polynomial (Polynomial R)) :
    (mapBivPoly f G).derivative = mapBivPoly f G.derivative := by
  simp [mapBivPoly, Polynomial.derivative_map]

lemma mapBivPoly_eval {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (G : Polynomial (Polynomial R)) (p : Polynomial R) :
    (mapBivPoly f G).eval (p.map f) = (G.eval p).map f := by
  change (G.map (Polynomial.mapRingHom f)).eval ((Polynomial.mapRingHom f) p) =
    (Polynomial.mapRingHom f) (G.eval p)
  exact Polynomial.eval_map_apply (f := Polynomial.mapRingHom f) (p := G) (x := p)

lemma mapBivPoly_resultant {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (G H : Polynomial (Polynomial R)) (m n : ℕ) :
    (mapBivPoly f G).resultant (mapBivPoly f H) m n =
      (G.resultant H m n).map f := by
  change (G.map (Polynomial.mapRingHom f)).resultant (H.map (Polynomial.mapRingHom f)) m n =
    (Polynomial.mapRingHom f) (G.resultant H m n)
  exact Polynomial.resultant_map_map (φ := Polynomial.mapRingHom f) (f := G) (g := H) (m := m) (n := n)

lemma seqTrunc_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (y : ℕ → R) (M : ℕ) :
    (seqTrunc y M).map f = seqTrunc (fun n => f (y n)) M := by
  ext k
  rw [Polynomial.coeff_map, seqTrunc_coeff, seqTrunc_coeff]
  split_ifs <;> simp

/-- Every coefficient of `Gt.eval p` lies in any subring `S` containing all coefficients
of `Gt` and `p`. -/
private lemma eval_biv_coeff_mem_subring {R : Type*} [CommRing R] (S : Subring R)
    {Gt : Polynomial (Polynomial R)} {p : Polynomial R}
    (hG : ∀ j k, (Gt.coeff j).coeff k ∈ S) (hp : ∀ k, p.coeff k ∈ S) (r : ℕ) :
    (Gt.eval p).coeff r ∈ S := by
  have hpow : ∀ j k, (p ^ j).coeff k ∈ S := by
    intro j
    induction j with
    | zero =>
      intro k
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    | succ j ih =>
      intro k
      rw [pow_succ', Polynomial.coeff_mul]
      exact S.sum_mem fun x _ => S.mul_mem (hp x.1) (ih x.2)
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine S.sum_mem fun j _ => ?_
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hG j x.1) (hpow j x.2)

/-- Every coefficient of `Gt.derivative` lies in any subring `S` containing all coefficients
of `Gt`. -/
private lemma deriv_biv_coeff_mem_subring {R : Type*} [CommRing R] (S : Subring R)
    {Gt : Polynomial (Polynomial R)} (hG : ∀ j k, (Gt.coeff j).coeff k ∈ S) (j k : ℕ) :
    (Gt.derivative.coeff j).coeff k ∈ S := by
  rw [Polynomial.coeff_derivative,
    show ((j : Polynomial R) + 1) = ((j + 1 : ℕ) : Polynomial R) by push_cast; rfl,
    Polynomial.coeff_mul_natCast]
  exact S.mul_mem (hG (j + 1) k) (natCast_mem S (j + 1))

/-- **Subfield Descent of Formal Power Series Roots**:
If `K` is a subfield of `QbarVal` containing all coefficients of `Gt` and the initial prefix
`yt 0, …, yt ν`, and `ord_T(Res_Y(Gt, Gt')) = ν`, then **every** coefficient `yt m` (`m : ℕ`)
belongs to `K`. -/
theorem formal_root_mem_subfield_of_prefix
    (K : IntermediateField ℚ QbarVal)
    {d ν : ℕ} {Gt : Polynomial (Polynomial QbarVal)} {yt : ℕ → QbarVal}
    (hd : 1 ≤ d) (hdeg : Gt.natDegree = d)
    (hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K)
    (hy_pre : ∀ i ≤ ν, yt i ∈ K)
    (hΔ_ne : (Gt.resultant Gt.derivative d (d - 1)).coeff ν ≠ 0)
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarVal) ^ M ∣ Gt.eval (seqTrunc yt M)) :
    ∀ m : ℕ, yt m ∈ K := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ ν
    · exact hy_pre m hm
    · push Not at hm
      -- Let `y_prev = seqTrunc yt m`; all its coefficients lie in `K`.
      set y_prev : Polynomial QbarVal := seqTrunc yt m
      have hy_prev_mem : ∀ k, y_prev.coeff k ∈ K.toSubring := by
        intro k
        rw [seqTrunc_coeff]
        split_ifs with hk
        · exact ih k hk
        · exact K.toSubring.zero_mem
      -- By the Sylvester Bézout identity, `Gt.derivative.eval y_prev` cannot vanish mod `X^(ν+1)`.
      have hderiv_deg : Gt.derivative.natDegree ≤ d - 1 := by
        rw [← hdeg]; exact Polynomial.natDegree_derivative_le Gt
      obtain ⟨U, V, _, _, hbez⟩ := sylvester_bezout_identity
        (f := Gt) (g := Gt.derivative) (m := d) (n := d - 1)
        (by omega) (le_of_eq hdeg) hderiv_deg
      have hev_bez : (U.eval y_prev) * (Gt.eval y_prev) +
          (V.eval y_prev) * (Gt.derivative.eval y_prev) =
          Gt.resultant Gt.derivative d (d - 1) := by
        have h := congrArg (fun P => P.eval y_prev) hbez
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
      have hnot_all_zero : ∃ r ≤ ν, (Gt.derivative.eval y_prev).coeff r ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdvd_deriv : (Polynomial.X : Polynomial QbarVal) ^ (ν + 1) ∣
            Gt.derivative.eval y_prev := by
          rw [Polynomial.X_pow_dvd_iff]
          intro k hk
          exact hall k (by omega)
        have hdvd_Gt : (Polynomial.X : Polynomial QbarVal) ^ (ν + 1) ∣ Gt.eval y_prev :=
          dvd_trans (pow_dvd_pow Polynomial.X (by omega)) (hroot m)
        have hdvd_Δ : (Polynomial.X : Polynomial QbarVal) ^ (ν + 1) ∣
            Gt.resultant Gt.derivative d (d - 1) := by
          rw [← hev_bez]
          exact dvd_add (dvd_mul_of_dvd_right hdvd_Gt _) (dvd_mul_of_dvd_right hdvd_deriv _)
        exact hΔ_ne ((Polynomial.X_pow_dvd_iff.mp hdvd_Δ) ν (Nat.lt_succ_self ν))
      -- Choose the least `r ≤ ν` with `(Gt.derivative.eval y_prev).coeff r ≠ 0`.
      classical
      let r : ℕ := Nat.find hnot_all_zero
      have hr_spec : r ≤ ν ∧ (Gt.derivative.eval y_prev).coeff r ≠ 0 := Nat.find_spec hnot_all_zero
      have hr_min : ∀ k < r, (Gt.derivative.eval y_prev).coeff k = 0 := by
        intro k hk
        have hnot := Nat.find_min hnot_all_zero hk
        push Not at hnot
        exact hnot (by omega)
      -- Expand `Gt.eval (seqTrunc yt (m + r + 1))` around `y_prev`.
      set y_ext : Polynomial QbarVal := seqTrunc yt (m + r + 1)
      set δ : Polynomial QbarVal := y_ext - y_prev
      have hδ_eq : y_ext = y_prev + δ := by ring
      have hδ_X_dvd : (Polynomial.X : Polynomial QbarVal) ^ m ∣ δ := by
        rw [Polynomial.X_pow_dvd_iff]
        intro k hk
        simp only [δ, y_ext, y_prev, Polynomial.coeff_sub, seqTrunc_coeff]
        have hk2 : k < m + r + 1 := by omega
        simp [hk, hk2]
      obtain ⟨w, hw⟩ := hδ_X_dvd
      have hw0 : w.coeff 0 = yt m := by
        have h := congrArg (fun p : Polynomial QbarVal => p.coeff m) hw
        rw [Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl m), Nat.sub_self] at h
        simp only [δ, y_ext, y_prev, Polynomial.coeff_sub, seqTrunc_coeff,
          lt_self_iff_false, ↓reduceIte, sub_zero] at h
        have hm2 : m < m + r + 1 := by omega
        simp only [hm2, ↓reduceIte] at h
        exact h.symm
      obtain ⟨Q, hQ⟩ := poly_eval_add_taylor Gt y_prev δ
      -- Extract the `T^(m + r)` coefficient of `Gt.eval y_ext = 0 mod X^(m + r + 1)`.
      have hLHS_zero : (Gt.eval y_ext).coeff (m + r) = 0 :=
        (Polynomial.X_pow_dvd_iff.mp (hroot (m + r + 1))) (m + r) (Nat.lt_succ_self _)
      rw [hδ_eq, hQ, Polynomial.coeff_add, Polynomial.coeff_add] at hLHS_zero
      -- The quadratic term `δ^2 * Q` vanishes at `m + r` since `m + r < 2 * m`.
      have hquad_zero : (δ ^ 2 * Q).coeff (m + r) = 0 := by
        have hdvd : (Polynomial.X : Polynomial QbarVal) ^ (2 * m) ∣ δ ^ 2 * Q := by
          rw [hw, mul_pow, ← pow_mul, mul_comm m 2]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        exact (Polynomial.X_pow_dvd_iff.mp hdvd) (m + r) (by omega)
      -- The linear term `(Gt.derivative.eval y_prev) * δ` has `(m + r)`-coeff `a_r * yt m`.
      have hlin_eq : ((Gt.derivative.eval y_prev) * δ).coeff (m + r) =
          (Gt.derivative.eval y_prev).coeff r * yt m := by
        rw [hw, ← mul_assoc, mul_comm (Gt.derivative.eval y_prev) (Polynomial.X ^ m),
          mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_right m r)]
        have hsub : m + r - m = r := Nat.add_sub_cancel_left m r
        rw [hsub, Polynomial.coeff_mul]
        rw [Finset.sum_eq_single (r, 0)]
        · rw [hw0]
        · intro x hx hne
          have hxsum := Finset.mem_antidiagonal.mp hx
          have hx1 : x.1 < r := by
            by_contra hge
            push Not at hge
            have h1 : x.1 = r := by omega
            have h2 : x.2 = 0 := by omega
            exact hne (Prod.ext h1 h2)
          rw [hr_min x.1 hx1, zero_mul]
        · intro hnot
          exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero r)))
      rw [hquad_zero, add_zero, hlin_eq] at hLHS_zero
      -- Solve for `yt m = -(Gt.eval y_prev).coeff (m + r) / (Gt.derivative.eval y_prev).coeff r`.
      have hyt_eq : yt m =
          -((Gt.eval y_prev).coeff (m + r)) / (Gt.derivative.eval y_prev).coeff r := by
        have h1 : (Gt.derivative.eval y_prev).coeff r * yt m =
            -((Gt.eval y_prev).coeff (m + r)) := eq_neg_of_add_eq_zero_right hLHS_zero
        exact eq_div_of_mul_eq hr_spec.2 (by rw [mul_comm]; exact h1)
      rw [hyt_eq]
      have hnum_mem : (Gt.eval y_prev).coeff (m + r) ∈ K :=
        eval_biv_coeff_mem_subring K.toSubring hG_mem hy_prev_mem (m + r)
      have hden_mem : (Gt.derivative.eval y_prev).coeff r ∈ K :=
        eval_biv_coeff_mem_subring K.toSubring
          (deriv_biv_coeff_mem_subring K.toSubring hG_mem) hy_prev_mem r
      exact K.div_mem (K.neg_mem hnum_mem) hden_mem

/-! ### 3. Bit-Size Bounds for `((D_R * d!) ^ E).size` -/

private lemma nat_size_pow_le_bridge (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp [Nat.size]
  | succ k ih =>
    rw [pow_succ']
    calc (a * a ^ k).size
        ≤ a.size + (a ^ k).size := nat_size_mul_le a (a ^ k)
      _ ≤ a.size + (k * a.size + 1) := by omega
      _ = (k + 1) * a.size + 1 := by ring

private lemma nat_size_factorial_le (d : ℕ) : (d.factorial).size ≤ d * d + 1 := by
  induction d with
  | zero => simp [Nat.size]
  | succ d ih =>
    rw [Nat.factorial_succ]
    have h1 : (d + 1).size ≤ d + 1 := nat_size_le_self (d + 1)
    calc ((d + 1) * d.factorial).size
        ≤ (d + 1).size + (d.factorial).size := nat_size_mul_le (d + 1) d.factorial
      _ ≤ (d + 1) + (d * d + 1) := by omega
      _ ≤ (d + 1) * (d + 1) + 1 := by nlinarith

/-! ### 4. Number Field Extraction and Local-to-Global Reduction -/

/-- Lift a bivariate polynomial over `QbarVal` whose coefficients all lie in an intermediate
field `K` to a bivariate polynomial over `K`. -/
private def liftBivPoly (K : IntermediateField ℚ QbarVal)
    (Gt : Polynomial (Polynomial QbarVal))
    (hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K) : Polynomial (Polynomial K) :=
  ∑ j ∈ Finset.range (Gt.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((Gt.coeff j).natDegree + 1),
        Polynomial.monomial k ⟨(Gt.coeff j).coeff k, hG_mem j k⟩)

private lemma mapBivPoly_liftBivPoly (K : IntermediateField ℚ QbarVal)
    (Gt : Polynomial (Polynomial QbarVal))
    (hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K) :
    mapBivPoly K.val.toRingHom (liftBivPoly K Gt hG_mem) = Gt := by
  ext j k
  rw [mapBivPoly_coeff]
  simp only [liftBivPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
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

/-- If `x : K` has `algebraMap K QbarVal x` integral over `ℤ`, then `x` is integral over `ℤ`
in `K`, hence lies in `NumberField.RingOfIntegers K` and has `v.valuation K x ≤ 1` at every
finite place `v`. -/
private lemma valuation_le_one_of_isIntegral_val
    {K : IntermediateField ℚ QbarVal} [NumberField K]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    {x : K} (hx : IsIntegral ℤ (K.val x)) :
    v.valuation K x ≤ 1 := by
  have hxK : IsIntegral ℤ x := isIntegral_algebraMap_iff.mp hx
  set r : NumberField.RingOfIntegers K := ⟨x, hxK⟩
  have hxr : (r : K) = x := rfl
  rw [← hxr]
  exact v.valuation_le_one r

/-- **Local-to-Global Reduction (`LocalPrefixValuationHyp → MonicInitialPrefixHyp`)**:
Extracts a number field `K ⊆ AlgebraicClosure ℚ` containing all coefficients of `Gt` and
`yt`, applies `LocalPrefixValuationHyp` at every finite place `v` of `𝓞 K`, and concludes
global algebraic integrality of `((D_R * d!) ^ E : QbarVal) * yt n` via
`HeightOneSpectrum.mem_integers_of_valuation_le_one`. -/
theorem monicInitialPrefixHyp_of_local_valuation (hloc : LocalPrefixValuationHyp) :
    MonicInitialPrefixHyp := by
  obtain ⟨C, e, hL⟩ := hloc
  refine ⟨2 * C + 3, e + 3, ?_⟩
  intro d ν D_R Gt yt hd hDR hmon hdeg hint hΔ_ne hΔ_lt hinv hroot
  classical
  -- 1. Build the finite generating set `S` of coefficients of `Gt` and `yt 0, …, yt ν`.
  let S_G : Finset QbarVal :=
    (Finset.range (Gt.natDegree + 1)).biUnion fun j =>
      (Finset.range ((Gt.coeff j).natDegree + 1)).image fun k => (Gt.coeff j).coeff k
  let S_y : Finset QbarVal := (Finset.range (ν + 1)).image yt
  let S : Finset QbarVal := S_G ∪ S_y
  let K : IntermediateField ℚ QbarVal := IntermediateField.adjoin ℚ (S : Set QbarVal)
  have hK_fin : FiniteDimensional ℚ K := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField K := { to_finiteDimensional := hK_fin }
  -- 2. Verify all coefficients of `Gt` and all `yt m` belong to `K`.
  have hG_mem : ∀ j k, (Gt.coeff j).coeff k ∈ K := by
    intro j k
    by_cases hj : j ≤ Gt.natDegree
    · by_cases hk : k ≤ (Gt.coeff j).natDegree
      · refine IntermediateField.subset_adjoin ℚ (S : Set QbarVal) ?_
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
  have hy_pre : ∀ i ≤ ν, yt i ∈ K := by
    intro i hi
    refine IntermediateField.subset_adjoin ℚ (S : Set QbarVal) ?_
    rw [Finset.mem_coe]
    refine Finset.mem_union_right S_G ?_
    rw [Finset.mem_image]
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_all : ∀ m : ℕ, yt m ∈ K :=
    formal_root_mem_subfield_of_prefix K hd hdeg hG_mem hy_pre hΔ_ne hroot
  -- 3. Lift `Gt` and `yt` to `G : Polynomial (Polynomial K)` and `y : ℕ → K`.
  let G : Polynomial (Polynomial K) := liftBivPoly K Gt hG_mem
  let y : ℕ → K := fun m => ⟨yt m, hy_all m⟩
  have hmapG : mapBivPoly K.val.toRingHom G = Gt := mapBivPoly_liftBivPoly K Gt hG_mem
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
  have hG_Δ_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 := by
    intro h0
    apply hΔ_ne
    rw [← hmap_res, Polynomial.coeff_map, h0, map_zero]
  have hG_Δ_lt : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0 := by
    intro k hk
    apply K.val.injective
    change K.val.toRingHom ((G.resultant G.derivative d (d - 1)).coeff k) = K.val.toRingHom 0
    rw [map_zero, ← Polynomial.coeff_map, hmap_res]
    exact hΔ_lt k hk
  have hG_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M) := by
    intro M
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    apply K.val.injective
    change K.val.toRingHom ((G.eval (seqTrunc y M)).coeff k) = K.val.toRingHom 0
    rw [map_zero, ← Polynomial.coeff_map, ← mapBivPoly_eval, hmapG, seqTrunc_map]
    exact (Polynomial.X_pow_dvd_iff.mp (hroot M)) k hk
  -- 4. Apply `LocalPrefixValuationHyp` at every finite place `v` of `𝓞 K`.
  set E : ℕ := C * (d + ν + 1) ^ e
  set δ_K : K := (G.resultant G.derivative d (d - 1)).coeff ν
  have hval_DR_le_δ : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K (D_R : K) ≤ v.valuation K δ_K := by
    intro v
    have hdiv_val : K.val ((D_R : K) / δ_K) =
        (D_R : QbarVal) / (Gt.resultant Gt.derivative d (d - 1)).coeff ν := by
      rw [map_div₀, map_natCast, ← hmap_res, Polynomial.coeff_map]
      rfl
    have hle1 : v.valuation K ((D_R : K) / δ_K) ≤ 1 :=
      valuation_le_one_of_isIntegral_val v (by rw [hdiv_val]; exact hinv)
    have hδ_pos : v.valuation K δ_K ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact hG_Δ_ne
    rw [map_div₀] at hle1
    have hmul := mul_le_mul_of_nonneg_right hle1 (zero_le (a := v.valuation K δ_K))
    rwa [div_mul_cancel₀ _ hδ_pos, one_mul] at hmul
  -- 5. Assemble the global denominator `D_μ = (D_R * d!) ^ E`.
  set D_μ : ℕ := (D_R * d.factorial) ^ E
  refine ⟨D_μ, ?_, ?_, ?_⟩
  · exact Nat.one_le_pow E _ (Nat.mul_pos (by omega) (Nat.factorial_pos d))
  · -- Polynomial bit-size bound on `D_μ = (D_R * d!) ^ E`.
    set B : ℕ := d + ν + D_R.size + 1
    have hB1 : 1 ≤ B := by omega
    have hfact_sz : (d.factorial).size ≤ d * d + 1 := nat_size_factorial_le d
    have hbase_sz : (D_R * d.factorial).size ≤ B ^ 2 + B := by
      have h1 : (D_R * d.factorial).size ≤ D_R.size + (d.factorial).size :=
        nat_size_mul_le D_R d.factorial
      have h2 : d * d ≤ B ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : D_R.size + 1 ≤ B := by omega
      omega
    have hE_le : E ≤ C * B ^ e :=
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : d + ν + 1 ≤ B) e)
    have hpow_sz : D_μ.size ≤ E * (D_R * d.factorial).size + 1 :=
      nat_size_pow_le_bridge (D_R * d.factorial) E
    have hmul_le : E * (D_R * d.factorial).size ≤ C * B ^ e * (2 * B ^ 2) := by
      have hB_le_sq : B ≤ B ^ 2 := by nlinarith
      exact Nat.mul_le_mul hE_le (by omega)
    have hB_pow_ge : 1 ≤ B ^ (e + 3) := Nat.one_le_pow _ _ hB1
    have hB_e2_le : B ^ (e + 2) ≤ B ^ (e + 3) := Nat.pow_le_pow_right hB1 (by omega)
    have halg : C * B ^ e * (2 * B ^ 2) = 2 * C * B ^ (e + 2) := by ring
    have h1 : 2 * C * B ^ (e + 2) ≤ 2 * C * B ^ (e + 3) := Nat.mul_le_mul_left (2 * C) hB_e2_le
    nlinarith
  · -- Global integrality via `HeightOneSpectrum.mem_integers_of_valuation_le_one`.
    intro n hn
    have hval_all : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
        v.valuation K ((D_μ : K) * y n) ≤ 1 := by
      intro v
      have hG_v : ∀ j k, v.valuation K ((G.coeff j).coeff k) ≤ 1 := by
        intro j k
        refine valuation_le_one_of_isIntegral_val v ?_
        have hcoeff : K.val ((G.coeff j).coeff k) = (Gt.coeff j).coeff k := by
          change K.val.toRingHom ((G.coeff j).coeff k) = (Gt.coeff j).coeff k
          rw [← mapBivPoly_coeff, hmapG]
        rw [hcoeff]
        exact hint j k
      have hloc_v := hL K v d ν G y hd hG_mon hG_deg hG_v hG_Δ_ne hG_Δ_lt hG_root n hn
      have hDμ_cast : (D_μ : K) = ((D_R : K) * (d.factorial : K)) ^ E := by
        simp [D_μ]
      rw [hDμ_cast, map_mul, map_pow, map_mul]
      rw [map_mul, map_pow, map_mul] at hloc_v
      have hle_base : v.valuation K (D_R : K) * v.valuation K (d.factorial : K) ≤
          v.valuation K δ_K * v.valuation K (d.factorial : K) :=
        mul_le_mul_of_nonneg_right (hval_DR_le_δ v) zero_le
      have hle_pow : (v.valuation K (D_R : K) * v.valuation K (d.factorial : K)) ^ E ≤
          (v.valuation K δ_K * v.valuation K (d.factorial : K)) ^ E :=
        pow_le_pow_left' hle_base E
      exact le_trans (mul_le_mul_of_nonneg_right hle_pow zero_le) hloc_v
    have hmem := HeightOneSpectrum.mem_integers_of_valuation_le_one K ((D_μ : K) * y n) hval_all
    obtain ⟨r, hr⟩ := hmem
    have hr_int : IsIntegral ℤ ((D_μ : K) * y n) := by
      rw [← hr]
      exact NumberField.RingOfIntegers.isIntegral_coe r
    have hmap_int : IsIntegral ℤ (K.val ((D_μ : K) * y n)) := hr_int.map K.val
    simpa [y] using hmap_int

end Smale5
