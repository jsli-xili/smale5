/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Smale5.DenseEncoding
import Smale5.Arithmetic.BezoutDivisibility
import Smale5.SiegelBridge
import Smale5.Complexity.Theorem12

/-! # Statements and complexity reductions

These propositions fix the meanings of Theorems 1 and 2 and Corollary 3. The reductions
derive the complexity bounds from certificate bounds. Smale5.MainTheorems supplies the
mathematical inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### Statements of the decision problems -/

/-- **Theorem 1 (Infinitude in NP / Finitude in coNP)**:
Deciding whether a densely encoded `f ∈ ℤ[X, Y]` has infinitely many integer zeros belongs to `NP`,
and deciding whether it has finitely many integer zeros belongs to `coNP` (on valid encodings). -/
def Theorem1Statement : Prop :=
  InNP InfinitudeLang ∧
  InCoNP (fun x => ∀ f : IntBivPoly, decodeDense x = some f → HasFinitelyManyIntZeros f)

/-- **Theorem 2 (Nonhyperbolic feasibility in promise-NP)**:
Under the promise that `f ∈ ℤ[X, Y]` is absolutely irreducible and nonhyperbolic (`2g - 2 + r ≤ 0`),
deciding whether `f(x, y) = 0` has an integer solution belongs to `promise-NP`. -/
def Theorem2Statement : Prop :=
  InPromiseNP NonhyperbolicPromise FeasibilityLang

/-- **Corollary 3 (General feasibility in NP and deterministic `2^{poly(s(f))}` time)**:
For an arbitrary densely encoded `f ∈ ℤ[X, Y]`, deciding integer feasibility belongs to `NP`
and admits a deterministic `2^{poly(s(f))}` bit-time algorithm. -/
def Corollary3Statement : Prop :=
  InNP FeasibilityLang ∧ InExpTime FeasibilityLang

/-- **Conditional Corollary 3**: reduction from `QuantitativeSiegelHyp` (Alpöge–Anonymous–Claude's
`EffectiveMordellSharp.AllDegrees.Siegel` specialized to `K = ℚ, S = ∅`) to `Corollary3Statement`. -/
def ConditionalCorollary3Statement : Prop :=
  QuantitativeSiegelHyp → Corollary3Statement

/-! ### Foundation theorems -/

/-- Canonical dense encoding round-trip and linear equivalence with `denseSize f`. -/
theorem dense_encoding_faithful (f : IntBivPoly) :
    decodeDense (encodeDense f) = some f ∧
    denseSize f ≤ (encodeDense f).length ∧
    (encodeDense f).length ≤ 5 * denseSize f + 2 :=
  ⟨decodeDense_encodeDense f,
   denseSize_le_encodeDense_length f,
   encodeDense_length_le_denseSize f⟩

/-- Section 3 homogeneous Bézout / Sylvester divisibility: `λ ∣ K`. -/
theorem section3_bezout_divisibility
    (A L S₁ T₁ S₂ T₂ : IntBivPoly) (K lam u v : ℤ) (m : ℕ)
    (hcop : IsCoprime u v)
    (h1 : S₁ * A + T₁ * L = MvPolynomial.C K * varX ^ (m + 1))
    (h2 : S₂ * A + T₂ * L = MvPolynomial.C K * varY ^ (m + 1))
    (hL : evalInt L u v = lam)
    (hdivA : lam ∣ evalInt A u v) :
    lam ∣ K :=
  dvd_of_homog_bezout A L S₁ T₁ S₂ T₂ K lam u v m hcop h1 h2 hL hdivA

/-- Section 3 congruence lifting in `ℤ[Z, W]`. -/
theorem section3_congruence_lifting (A : IntBivPoly) {M a b : ℤ}
    (h0 : M ∣ evalInt A a b) :
    MvPolynomial.C M ∣
      MvPolynomial.aeval ![MvPolynomial.C M * varX + MvPolynomial.C a,
        MvPolynomial.C M * varY + MvPolynomial.C b] A :=
  congruence_lifting_poly A h0

/-- Section 3 affine-line certificate soundness. -/
theorem section3_affine_line_sound (f : IntBivPoly) (P Q : Polynomial ℤ)
    (hnonconst : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree)
    (hzero : ∀ t : ℤ, evalInt f (P.eval t) (Q.eval t) = 0) :
    HasInfinitelyManyIntZeros f :=
  affineLine_cert_implies_infinite f P Q hnonconst hzero

/-- Section 3 Pell conic certificate soundness. -/
theorem section3_pell_conic_sound (f P Q : IntBivPoly)
    (D r s u₀ v₀ lam : ℤ)
    (hD : 0 < D) (hr : 1 ≤ r) (hs : 1 ≤ s) (hlam : lam ≠ 0)
    (hunit : r ^ 2 - D * s ^ 2 = 1) (hbase : u₀ ^ 2 - D * v₀ ^ 2 = lam)
    (hzero : ∀ u v : ℤ, u ^ 2 - D * v ^ 2 = lam →
      evalInt f (evalInt P u v) (evalInt Q u v) = 0)
    (hfiber : ∀ x y : ℤ,
      ({ p : ℤ × ℤ | p.1 ^ 2 - D * p.2 ^ 2 = lam ∧
        evalInt P p.1 p.2 = x ∧ evalInt Q p.1 p.2 = y }).Finite) :
    HasInfinitelyManyIntZeros f :=
  pellConic_cert_implies_infinite f P Q D r s u₀ v₀ lam hD hr hs hlam hunit hbase hzero hfiber

/-- Bridge from `QuantitativeSiegelHyp` to the paper's `logHeight` and bit-length bounds. -/
theorem siegel_height_and_bit_length_bridge (hSiegel : QuantitativeSiegelHyp)
    (f : IntBivPoly) (H : ℝ) (hhyp : IsHyperbolic f)
    (hcoeff : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (f.coeff e) ≤ H)
    (x y : ℤ) (hzero : evalInt f x y = 0) :
    logHeight x y ≤ Real.log 3 + (f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1) ∧
    x.natAbs.size ≤ Nat.ceil (((f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) + 1 ∧
    y.natAbs.size ≤ Nat.ceil (((f.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) + 1 := by
  rcases hSiegel f H hhyp hcoeff x y hzero with ⟨hx, hy⟩
  exact ⟨logHeight_le_of_intAbsLogHeight_le hx hy,
         natAbs_size_le_of_intAbsLogHeight_le hx,
         natAbs_size_le_of_intAbsLogHeight_le hy⟩

/-! ### Main Complexity Theorems (Theorems 1–2 and Corollary 3) -/

/-- **Theorem 1** (see `Smale5.Complexity.Theorem12`):
Under `NonhyperbolicParamHyp`, infinitude of integer zeros is in `NP` and finitude on valid
dense encodings is in `coNP`. -/
theorem theorem1_of_paramHyp (hParam : NonhyperbolicParamHyp) : Theorem1Statement :=
  ⟨theorem1_infinitude_inNP_of_paramHyp hParam,
   theorem1_finitude_valid_inCoNP_of_paramHyp hParam⟩

/-- **Theorem 2** (see `Smale5.Complexity.Theorem12`):
Under `NonhyperbolicParamHyp`, feasibility on nonhyperbolic absolutely irreducible plane curves
is in `promise-NP`. -/
theorem theorem2_of_paramHyp (hParam : NonhyperbolicParamHyp) : Theorem2Statement :=
  theorem2_nonhyperbolic_inPromiseNP_of_paramHyp hParam

/-- Helper: bit-length bound for an integer zero on a hyperbolic irreducible factor `g ∣ f`
from `QuantitativeSiegelHyp`. -/
private lemma hyperbolic_factor_zero_size_le (hSiegel : QuantitativeSiegelHyp)
    {g f : IntBivPoly} (hdvd : g ∣ f) (hf0 : f ≠ 0) (hgd_le : g.totalDegree ≤ f.totalDegree)
    (hhyp : IsHyperbolic g) {a b : ℤ} (h0 : evalInt g a b = 0) :
    let N := (encodeDense f).length + 1
    a.natAbs.size ≤ 19 * N ^ (2 ^ 420 + 4) ∧
    b.natAbs.size ≤ 19 * N ^ (2 ^ 420 + 4) := by
  intro N
  have hN1 : 1 ≤ N := by omega
  have hmg_sz : (maxCoeff2 g).size ≤ 16 * N ^ 4 := factor_maxCoeff2_size_le hdvd hf0
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  set H : ℝ := (16 * N ^ 4 : ℕ) * Real.log 2
  have hcoeff : ∀ e : Fin 2 →₀ ℕ, intAbsLogHeight (g.coeff e) ≤ H := by
    intro e
    unfold intAbsLogHeight
    have hlt : maxCoeff2 g < 2 ^ (16 * N ^ 4) := Nat.size_le.mp hmg_sz
    have hle_nat : (g.coeff e).natAbs ≤ 2 ^ (16 * N ^ 4) :=
      le_trans (natAbs_coeff_le_maxCoeff2 g e) (le_of_lt hlt)
    have hpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (16 * N ^ 4)) := by
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hmax_le : max (1 : ℝ) ((g.coeff e).natAbs : ℝ) ≤ (2 : ℝ) ^ (16 * N ^ 4) := by
      refine max_le hpow_ge1 ?_
      exact_mod_cast hle_nat
    have hpos_m : (0 : ℝ) < max (1 : ℝ) ((g.coeff e).natAbs : ℝ) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc Real.log (max 1 ((g.coeff e).natAbs : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (16 * N ^ 4)) := Real.log_le_log hpos_m hmax_le
      _ = ((16 * N ^ 4 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (16 * N ^ 4)
  rcases hSiegel g H hhyp hcoeff a b h0 with ⟨ha, hb⟩
  have hbound :
      Nat.ceil (((g.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) + 1 ≤
        19 * N ^ (2 ^ 420 + 4) := by
    have hgdN : (g.totalDegree : ℝ) ≤ (N : ℝ) := by
      have : f.totalDegree ≤ (encodeDense f).length := Smale5.Machine.totalDegree_le_encodeDense_length f
      exact_mod_cast (show g.totalDegree ≤ N by omega)
    have hpow_le : (g.totalDegree : ℝ) ^ (2 ^ 420) ≤ (N : ℝ) ^ (2 ^ 420) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hgdN _
    have hinv_le : (1 : ℝ) / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2_pos]
      linarith
    have hH_div : (H + 1) / Real.log 2 ≤ (18 * N ^ 4 : ℕ) := by
      have h1 : (H + 1) / Real.log 2 = ((16 * N ^ 4 : ℕ) : ℝ) + 1 / Real.log 2 := by
        rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
      rw [h1]
      have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := by
        exact_mod_cast Nat.one_le_pow 4 N hN1
      push_cast
      linarith
    have hprod_le :
        ((g.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2 ≤
          ((18 * N ^ (2 ^ 420 + 4) : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      have hH_nonneg : (0 : ℝ) ≤ (H + 1) / Real.log 2 := by
        have hH0 : (0 : ℝ) ≤ H := by positivity
        positivity
      calc (g.totalDegree : ℝ) ^ (2 ^ 420) * ((H + 1) / Real.log 2)
          ≤ (N : ℝ) ^ (2 ^ 420) * ((18 * N ^ 4 : ℕ) : ℝ) :=
            mul_le_mul hpow_le hH_div hH_nonneg (by positivity)
        _ = ((18 * N ^ (2 ^ 420 + 4) : ℕ) : ℝ) := by
            push_cast
            rw [pow_add]
            ring
    have hceil : Nat.ceil (((g.totalDegree : ℝ) ^ (2 ^ 420) * (H + 1)) / Real.log 2) ≤
        18 * N ^ (2 ^ 420 + 4) := Nat.ceil_le.mpr hprod_le
    have hNpow : 1 ≤ N ^ (2 ^ 420 + 4) := Nat.one_le_pow _ _ hN1
    omega
  exact ⟨le_trans (natAbs_size_le_of_intAbsLogHeight_le ha) hbound,
         le_trans (natAbs_size_le_of_intAbsLogHeight_le hb) hbound⟩

/-- Uniform polynomial-size witness completeness for `feasibilityVerifyBits` on all densely encoded
bivariate polynomials under `NonhyperbolicParamHyp` and `QuantitativeSiegelHyp`. -/
theorem feasibility_witness_completeness_of_paramHyp_and_siegel
    (hParam : NonhyperbolicParamHyp) (hSiegel : QuantitativeSiegelHyp) :
    ∃ Cw Dw : ℕ, ∀ x : List Bool, FeasibilityLang x →
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧
        Smale5.Machine.feasibilityVerifyBits x w = true := by
  obtain ⟨Cp, Dp, hP⟩ := hParam
  set Cw : ℕ := 100000000 * (Cp * 101 ^ Dp + 4) ^ 10
  set Dw : ℕ := max (60 * Dp + 10) (2 ^ 420 + 4)
  refine ⟨Cw, Dw, ?_⟩
  intro x ⟨f, hdec, hzero⟩
  have hx_eq : x = encodeDense f := encodeDense_eq_of_decodeDense hdec
  rw [hx_eq]
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hpow_ge : ∀ a b : ℕ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
  have hC_ge : 100000000 ≤ Cw :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hDw1 : 60 * Dp + 10 ≤ Dw := le_max_left _ _
  have hDw2 : 2 ^ 420 + 4 ≤ Dw := le_max_right _ _
  by_cases hf0 : f = 0
  · subst hf0
    have h00 : evalInt 0 0 0 = 0 := by simp [evalInt]
    refine ⟨false :: Smale5.Machine.encodePointWitness 0 0 0, ?_,
      Smale5.Machine.pointVerifyBits_encodePointWitness 0 0 0 h00⟩
    have hpt : (Smale5.Machine.encodePointWitness 0 0 0).length ≤
        4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + (0 : ℤ).natAbs.size + 20 :=
      Smale5.Machine.encodePointWitness_length_le 0 0 0
    have h0s : (0 : ℤ).natAbs.size = 0 := by decide
    have hN3 : N ^ 3 ≤ N ^ Dw := hpow_ge 3 Dw (by omega)
    have h1_p : 1 ≤ N ^ Dw := Nat.one_le_pow _ _ hN1
    simp only [List.length_cons]
    have hbig : 4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + (0 : ℤ).natAbs.size + 21 ≤ 100 * N ^ Dw := by
      omega
    exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
  · obtain ⟨g, hdvd, hirr, hgdeg, hgd_le, hgz, _⟩ := exists_irred_factor_of_hasIntZero hf0 hzero
    have hgne : g ≠ 0 := by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hgdeg; omega
    have hmg_sz : (maxCoeff2 g).size ≤ 16 * N ^ 4 := factor_maxCoeff2_size_le hdvd hf0
    obtain ⟨⟨a, b⟩, hab⟩ := hgz
    by_cases hdx : g.degreeOf 0 = 0
    · obtain ⟨hb_le, hline⟩ := exists_horizontal_line_of_degreeOf_zero g hgne hdx hab
      have h0b : evalInt f 0 b = 0 := evalInt_eq_zero_of_dvd hdvd (hline 0)
      refine ⟨false :: Smale5.Machine.encodePointWitness f 0 b, ?_,
        Smale5.Machine.pointVerifyBits_encodePointWitness f 0 b h0b⟩
      have hb_sz : b.natAbs.size ≤ 20 * N ^ 4 := by
        refine le_trans (Nat.size_le_size hb_le) (le_trans (nat_size_mul_le _ _) ?_)
        have hd_sz : (g.totalDegree + 1).size ≤ N :=
          le_trans (nat_size_le_self _) (by have := Smale5.Machine.totalDegree_le_encodeDense_length f; omega)
        have hN_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
        omega
      have hpt : (Smale5.Machine.encodePointWitness f 0 b).length ≤
          4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 20 :=
        Smale5.Machine.encodePointWitness_length_le f 0 b
      have h0s : (0 : ℤ).natAbs.size = 0 := by decide
      have hN4 : N ^ 4 ≤ N ^ Dw := hpow_ge 4 Dw (by omega)
      have hN3 : N ^ 3 ≤ N ^ Dw := hpow_ge 3 Dw (by omega)
      have h1_p : 1 ≤ N ^ Dw := Nat.one_le_pow _ _ hN1
      simp only [List.length_cons]
      have hbig : 4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 21 ≤ 100 * N ^ Dw := by
        omega
      exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
    · by_cases hdy : g.degreeOf 1 = 0
      · obtain ⟨ha_le, hline⟩ := exists_vertical_line_of_degreeOf_zero g hgne hdy hab
        have ha0 : evalInt f a 0 = 0 := evalInt_eq_zero_of_dvd hdvd (hline 0)
        refine ⟨false :: Smale5.Machine.encodePointWitness f a 0, ?_,
          Smale5.Machine.pointVerifyBits_encodePointWitness f a 0 ha0⟩
        have ha_sz : a.natAbs.size ≤ 20 * N ^ 4 := by
          refine le_trans (Nat.size_le_size ha_le) (le_trans (nat_size_mul_le _ _) ?_)
          have hd_sz : (g.totalDegree + 1).size ≤ N :=
            le_trans (nat_size_le_self _) (by have := Smale5.Machine.totalDegree_le_encodeDense_length f; omega)
          have hN_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
          omega
        have hpt : (Smale5.Machine.encodePointWitness f a 0).length ≤
            4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 20 :=
          Smale5.Machine.encodePointWitness_length_le f a 0
        have h0s : (0 : ℤ).natAbs.size = 0 := by decide
        have hN4 : N ^ 4 ≤ N ^ Dw := hpow_ge 4 Dw (by omega)
        have hN3 : N ^ 3 ≤ N ^ Dw := hpow_ge 3 Dw (by omega)
        have h1_p : 1 ≤ N ^ Dw := Nat.one_le_pow _ _ hN1
        simp only [List.length_cons]
        have hbig : 4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 21 ≤ 100 * N ^ Dw := by
          omega
        exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
      · have hdx1 : 1 ≤ g.degreeOf 0 := Nat.pos_of_ne_zero hdx
        have hdy1 : 1 ≤ g.degreeOf 1 := Nat.pos_of_ne_zero hdy
        by_cases hns : IsNonsingularIntZero g a b
        · have habs : IsAbsIrreducible g := by
            have hnsQ := (isNonsingularIntZero_iff_toQ g a b).mp hns
            have h0Q : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) = 0 := by
              have hmap : (Int.castRingHom ℚ) (evalInt g a b) =
                  MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (toQ g) := by
                unfold evalInt toQ
                rw [MvPolynomial.eval_map]
                have h := MvPolynomial.hom_eval₂ g (RingHom.id ℤ) (Int.castRingHom ℚ) ![a, b]
                have hvec : (fun i => (Int.castRingHom ℚ) (![a, b] i)) = ![(a : ℚ), (b : ℚ)] := by
                  ext i; fin_cases i <;> rfl
                rw [hvec] at h
                exact h
              rw [← hmap, hnsQ.1, map_zero]
            exact isAbsIrreducible_of_nonsingular_rat_point g hirr (a : ℚ) (b : ℚ) h0Q hnsQ.2
          obtain ⟨hdich, _, hcanon⟩ := hP g habs hdx1 hdy1
          rcases hdich with hnonhyp | hhyp
          · obtain ⟨cp, hcp_sz, hcover⟩ := hcanon hnonhyp ⟨a, b, hns⟩
            obtain ⟨u₀, v₀, hcop, hC0, hdivA, hdivB, _, _⟩ := hcover a b hns
            obtain ⟨w, hw_len, hw_acc⟩ :=
              feasibility_witness_poly_of_canonicalParam hdvd cp hcop hC0 hdivA hdivB
            refine ⟨w, ?_, hw_acc⟩
            have hLg_le : (encodeDense g).length + 1 ≤ 101 * N ^ 6 := by
              have h : (encodeDense g).length ≤ 100 * N ^ 6 := encodeDense_factor_length_le hdvd hf0
              have h1 : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
              omega
            have hS : cp.bitSize ≤ Cp * (101 * N ^ 6) ^ Dp :=
              le_trans hcp_sz (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hLg_le Dp))
            have hpoly := canonicalWitnessLengthBound_poly_of_factor hS
            exact le_trans hw_len (le_trans hpoly (Nat.mul_le_mul_left Cw (hpow_ge _ Dw hDw1)))
          · obtain ⟨ha_sz, hb_sz⟩ :=
              hyperbolic_factor_zero_size_le hSiegel hdvd hf0 hgd_le hhyp hab
            have hfab : evalInt f a b = 0 := evalInt_eq_zero_of_dvd hdvd hab
            refine ⟨false :: Smale5.Machine.encodePointWitness f a b, ?_,
              Smale5.Machine.pointVerifyBits_encodePointWitness f a b hfab⟩
            have ha_sz' : a.natAbs.size ≤ 19 * N ^ (2 ^ 420 + 4) := ha_sz
            have hb_sz' : b.natAbs.size ≤ 19 * N ^ (2 ^ 420 + 4) := hb_sz
            have hpt : (Smale5.Machine.encodePointWitness f a b).length ≤
                4 * N ^ 3 + 2 * a.natAbs.size + b.natAbs.size + 20 :=
              Smale5.Machine.encodePointWitness_length_le f a b
            have hN_hyp : N ^ (2 ^ 420 + 4) ≤ N ^ Dw := hpow_ge _ Dw hDw2
            have hN3 : N ^ 3 ≤ N ^ Dw := hpow_ge 3 Dw (by omega)
            have h1_p : 1 ≤ N ^ Dw := Nat.one_le_pow _ _ hN1
            simp only [List.length_cons]
            have hbig : 4 * N ^ 3 + 2 * a.natAbs.size + b.natAbs.size + 21 ≤ 100 * N ^ Dw := by
              omega
            exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
        · have hp0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 := by
            by_contra hne
            exact hns ((isNonsingularIntZero_iff_toQ g a b).mpr ⟨hab, Or.inl hne⟩)
          obtain ⟨x₀, y₀, hf0', hx_sz, hy_sz⟩ :=
            singular_zero_size_bound hdvd hf0 hirr hdx1 hab hp0
          refine ⟨false :: Smale5.Machine.encodePointWitness f x₀ y₀, ?_,
            Smale5.Machine.pointVerifyBits_encodePointWitness f x₀ y₀ hf0'⟩
          have hx_sz' : x₀.natAbs.size ≤ 2000 * N ^ 6 := hx_sz
          have hy_sz' : y₀.natAbs.size ≤ 200 * N ^ 5 := hy_sz
          have hpt : (Smale5.Machine.encodePointWitness f x₀ y₀).length ≤
              4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 20 :=
            Smale5.Machine.encodePointWitness_length_le f x₀ y₀
          have hN6 : N ^ 6 ≤ N ^ Dw := hpow_ge 6 Dw (by omega)
          have hN5 : N ^ 5 ≤ N ^ Dw := hpow_ge 5 Dw (by omega)
          have hN3 : N ^ 3 ≤ N ^ Dw := hpow_ge 3 Dw (by omega)
          have h1_p : 1 ≤ N ^ Dw := Nat.one_le_pow _ _ hN1
          simp only [List.length_cons]
          have hbig : 4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 21 ≤ 10000 * N ^ Dw := by
            omega
          exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))

/-- **Corollary 3 (Conditional on `NonhyperbolicParamHyp` and `QuantitativeSiegelHyp`)**:
General integer feasibility for densely encoded `f ∈ ℤ[X, Y]` lies in `NP` and in deterministic
`2^{poly(s(f))}` bit-time (`InExpTime`). -/
theorem corollary3_of_paramHyp_and_siegel
    (hParam : NonhyperbolicParamHyp) : ConditionalCorollary3Statement := by
  intro hSiegel
  obtain ⟨Cw, Dw, hcomp⟩ := feasibility_witness_completeness_of_paramHyp_and_siegel hParam hSiegel
  exact ⟨Smale5.Machine.inNP_feasibility_of_witness_completeness Cw Dw hcomp,
         Smale5.Machine.inExpTime_feasibility_of_witness_completeness Cw Dw hcomp⟩

end Smale5
