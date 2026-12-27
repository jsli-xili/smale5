/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Lift
import Smale5.Parametrization.Clause3Assembly

/-! # A conductor avoiding the chosen smooth rational point
Rational-point form of the degree and conductor argument in Clause3Assembly.
Only the finite lift and the nonsingularity check use the given point.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

open scoped Classical
private abbrev QbarC := AlgebraicNumbers
private abbrev QbarFunC := RatFunc AlgebraicNumbers
private lemma mobiusHomog_eval_eq (k : ℕ) (p₁ p₀ q₁ q₀ : QbarC) (f : Polynomial QbarC)
    (t : QbarC) :
    (mobiusHomog k p₁ p₀ q₁ q₀ f).eval t =
      ∑ i ∈ Finset.range (k + 1),
        f.coeff i * (p₁ * t + p₀) ^ i * (q₁ * t + q₀) ^ (k - i) := by
  unfold mobiusHomog
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]

private lemma mobiusHomog_eval_of_denom_ne_zero {k : ℕ} {p₁ p₀ q₁ q₀ : QbarC}
    {f : Polynomial QbarC} (hf : f.natDegree ≤ k) {t : QbarC} (hq : q₁ * t + q₀ ≠ 0) :
    (mobiusHomog k p₁ p₀ q₁ q₀ f).eval t =
      (q₁ * t + q₀) ^ k * f.eval ((p₁ * t + p₀) / (q₁ * t + q₀)) := by
  rw [mobiusHomog_eval_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (q₁ * t + q₀) ^ k = (q₁ * t + q₀) ^ i * (q₁ * t + q₀) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [div_pow, hsplit]
  have hcancel : (q₁ * t + q₀) ^ i * ((p₁ * t + p₀) ^ i / (q₁ * t + q₀) ^ i) = (p₁ * t + p₀) ^ i :=
    mul_div_cancel₀ _ (pow_ne_zero i hq)
  calc f.coeff i * (p₁ * t + p₀) ^ i * (q₁ * t + q₀) ^ (k - i)
      = f.coeff i * ((q₁ * t + q₀) ^ i * ((p₁ * t + p₀) ^ i / (q₁ * t + q₀) ^ i)) * (q₁ * t + q₀) ^ (k - i) := by rw [hcancel]
    _ = (q₁ * t + q₀) ^ i * (q₁ * t + q₀) ^ (k - i) * (f.coeff i * ((p₁ * t + p₀) ^ i / (q₁ * t + q₀) ^ i)) := by ring

private lemma mobiusHomog_coeff_top_c110 {k : ℕ} (c : QbarC) {f : Polynomial QbarC}
    (hf : f.natDegree ≤ k) :
    (mobiusHomog k c 1 1 0 f).coeff k = f.eval c := by
  unfold mobiusHomog
  rw [Polynomial.finsetSum_coeff, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.C_1, Polynomial.C_0, one_mul, add_zero]
  rw [mul_assoc, Polynomial.coeff_C_mul]
  have h1 : ((Polynomial.C c * Polynomial.X + 1) ^ i * Polynomial.X ^ (k - i)).coeff k = c ^ i := by
    rw [mul_comm, Polynomial.coeff_X_pow_mul']
    have hsub : k - (k - i) = i := by omega
    rw [ite_eq_left (by omega : k - i ≤ k), hsub]
    -- Extract the coefficient of `X^i` in `(C c * X + 1)^i` via binomial expansion
    rw [add_pow, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_pow,
        ← Polynomial.C_pow, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    · intro j hj hne
      have hj_lt : j < i := by have := Finset.mem_range.mp hj; omega
      simp only [one_pow, mul_one, mul_pow, ← Polynomial.C_pow]
      rw [mul_assoc, ← Polynomial.C_eq_natCast, mul_comm (Polynomial.X ^ j), ← mul_assoc,
        ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self i)))
  rw [h1]

private lemma mobiusHomog_natDegree_eq_c110 {k : ℕ} (c : QbarC) {f : Polynomial QbarC}
    (hf : f.natDegree ≤ k) (hfc : f.eval c ≠ 0) :
    (mobiusHomog k c 1 1 0 f).natDegree = k := by
  apply le_antisymm (mobiusHomog_natDegree_le k c 1 1 0 f)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [mobiusHomog_coeff_top_c110 c hf]
  exact hfc

set_option maxHeartbeats 1000000 in
theorem rational_conductor
    {g : IntBivPoly} {d : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (htd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (hnh : IsNonhyperbolic g)
    {x₀ y₀ : ℚ} (hns : SmoothRat g x₀ y₀) :
    let F : MvPolynomial (Fin 3) QbarC := (homogBiv g d).map (Int.castRingHom QbarC)
    ∃ (A B C D_cond : Polynomial QbarC) (t₀ : QbarC),
      A.natDegree ≤ d ∧ B.natDegree ≤ d ∧ C.natDegree = d ∧
      C ≠ 0 ∧ D_cond ≠ 0 ∧
      C.roots.toFinset.card ≤ 2 ∧
      (∀ t : QbarC, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      Transcendental QbarC
        (algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C) ∧
      IntermediateField.adjoin QbarC
        ({algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C,
          algebraMap (Polynomial QbarC) QbarFunC B / algebraMap (Polynomial QbarC) QbarFunC C} :
          Set QbarFunC) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C,
          algebraMap (Polynomial QbarC) QbarFunC B / algebraMap (Polynomial QbarC) QbarFunC C]
        (toAlgClosure g) = 0 ∧
      MvPolynomial.aeval ![A, B, C] F = 0 ∧
      C.eval t₀ ≠ 0 ∧
      A.eval t₀ / C.eval t₀ = (x₀ : QbarC) ∧
      B.eval t₀ / C.eval t₀ = (y₀ : QbarC) ∧
      D_cond.eval t₀ ≠ 0 ∧
      (canonInfDivisor C).eval t₀ ≠ 0 ∧
      D_cond.natDegree = (d - 1) * (d - 2) ∧
      (canonInfDivisor C).natDegree = 2 * d - 4 ∧
      MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) =
        D_cond * (C * Polynomial.derivative A - A * Polynomial.derivative C) ∧
      (∀ i : Fin 3, D_cond ∣ MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F)) := by
  intro F
  obtain ⟨m, A₀, B₀, C₀, t₀0, hm_pos, hm_le_d, hA0_deg, hB0_deg, hC0_deg,
    hC0_ne, hbp0, htr0, hadj0, hon0, hC0_t0, hx0, hy0⟩ :=
    smooth_rat_lift hg hdegX hdegY hnh hns
  obtain ⟨hm_eq, _, _, _, _⟩ :=
    param_deg_eq_totalDegree_of_full_Y_deg hg htd hYd hm_pos (by omega) hA0_deg hC0_deg htr0 hadj0 hon0
  subst hm_eq
  -- `W₁₀ := C₀ * A₀' - A₀ * C₀'` and `F₁₀ := F₁(A₀, B₀, C₀)` are nonzero
  obtain ⟨D_cond0, hD0_ne, _, hF1_0, _, _⟩ :=
    exists_conductor_divisor_with_adjunction hg htd (by omega) hYd hm_pos le_rfl
      hA0_deg hB0_deg hC0_deg hbp0 htr0 hadj0 hon0
  set W₁₀ : Polynomial QbarC := C₀ * Polynomial.derivative A₀ - A₀ * Polynomial.derivative C₀
  set F₁₀ : Polynomial QbarC := MvPolynomial.aeval ![A₀, B₀, C₀] (MvPolynomial.pderiv 1 F)
  have hcop0 : IsCoprime A₀ C₀ := isCoprime_A_C_of_full_Y_deg htd hYd hC0_ne hbp0 hon0
  have hW₁₀_ne : W₁₀ ≠ 0 := by
    intro h0
    have hdvd' : C₀ ∣ Polynomial.derivative C₀ :=
      hcop0.symm.dvd_of_dvd_mul_left ⟨Polynomial.derivative A₀, (sub_eq_zero.mp h0).symm⟩
    have hder_ne : Polynomial.derivative C₀ ≠ 0 := fun hdz => by
      have := (Polynomial.derivative_eq_zero (p := C₀)).mp hdz; omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd' hder_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : C₀.natDegree ≠ 0)
    omega
  have hF₁₀_ne : F₁₀ ≠ 0 := by
    rw [show F₁₀ = D_cond0 * W₁₀ from hF1_0]
    exact mul_ne_zero hD0_ne hW₁₀_ne
  -- Pick a shift `c ∈ QbarC` avoiding `t₀0` and all roots of `C₀ * W₁₀ * F₁₀`
  set badPoly : Polynomial QbarC := (Polynomial.X - Polynomial.C t₀0) * C₀ * W₁₀ * F₁₀
  have hbad_ne : badPoly ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero t₀0) hC0_ne) hW₁₀_ne) hF₁₀_ne
  have hex_c : ∃ c : QbarC, badPoly.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (badPoly.roots.toFinset : Set QbarC).Infinite := by
      refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : QbarC))) ?_
        (Set.infinite_range_of_injective Nat.cast_injective)
      rintro _ ⟨n, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hbad_ne,
        Polynomial.IsRoot.def]
      exact hall (n : QbarC)
    exact hinf (Finset.finite_toSet _)
  obtain ⟨c, hc_bad⟩ := hex_c
  simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_ne_zero_iff] at hc_bad
  have hc_ne_t0 : c ≠ t₀0 := sub_ne_zero.mp hc_bad.1.1.1
  have hC0_c : C₀.eval c ≠ 0 := hc_bad.1.1.2
  have hW₁₀_c : W₁₀.eval c ≠ 0 := hc_bad.1.2
  have hF₁₀_c : F₁₀.eval c ≠ 0 := hc_bad.2
  -- Define the Möbius-shifted parametrization `(A, B, C) := mobiusHomog m c 1 1 0 (A₀, B₀, C₀)`
  set A : Polynomial QbarC := mobiusHomog m c 1 1 0 A₀
  set B : Polynomial QbarC := mobiusHomog m c 1 1 0 B₀
  set C : Polynomial QbarC := mobiusHomog m c 1 1 0 C₀
  have hA_deg : A.natDegree ≤ m := mobiusHomog_natDegree_le m c 1 1 0 A₀
  have hB_deg : B.natDegree ≤ m := mobiusHomog_natDegree_le m c 1 1 0 B₀
  have hC_deg : C.natDegree = m := mobiusHomog_natDegree_eq_c110 c hC0_deg.le hC0_c
  have hC_ne : C ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC_deg; omega
  -- Basepoint-freeness of `(A, B, C)`
  have hbp : ∀ t : QbarC, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0) := by
    intro t ⟨hAt, hBt, hCt⟩
    by_cases ht0 : t = 0
    · subst ht0
      have hC0_0 : C.eval 0 = C₀.coeff m := by
        rw [mobiusHomog_eval_eq]
        rw [Finset.sum_eq_single m]
        · simp
        · intro i hi hne
          have hi_lt : i < m := by have := Finset.mem_range.mp hi; omega
          simp [zero_pow (by omega : m - i ≠ 0)]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      rw [hC0_0] at hCt
      exact Polynomial.leadingCoeff_ne_zero.mpr hC0_ne (by rwa [Polynomial.leadingCoeff, hC0_deg])
    · have hq : (1 : QbarC) * t + 0 ≠ 0 := by simpa using ht0
      rw [mobiusHomog_eval_of_denom_ne_zero hA0_deg hq] at hAt
      rw [mobiusHomog_eval_of_denom_ne_zero hB0_deg hq] at hBt
      rw [mobiusHomog_eval_of_denom_ne_zero hC0_deg.le hq] at hCt
      have hp_ne : ((1 : QbarC) * t + 0) ^ m ≠ 0 := pow_ne_zero m hq
      exact hbp0 ((c * t + 1) / ((1 : QbarC) * t + 0))
        ⟨(mul_eq_zero.mp hAt).resolve_left hp_ne,
         (mul_eq_zero.mp hBt).resolve_left hp_ne,
         (mul_eq_zero.mp hCt).resolve_left hp_ne⟩
  -- Rational function equivalence `ψ : QbarFunC ≃ₐ[QbarC] QbarFunC` sending `X ↦ c + 1/X`
  set toRat := algebraMap (Polynomial QbarC) QbarFunC
  set Xrat : QbarFunC := toRat Polynomial.X
  have hX_ne_rat : Xrat ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial QbarC) QbarFunC
      (h0.trans (map_zero toRat).symm))
  have hmob_rat : ∀ f : Polynomial QbarC, f.natDegree ≤ m →
      toRat (mobiusHomog m c 1 1 0 f) =
        Xrat ^ m * Polynomial.aeval (algebraMap QbarC QbarFunC c + Xrat⁻¹) f := by
    intro f hf
    unfold mobiusHomog
    rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.C_0, one_mul, add_zero, map_mul, map_pow, map_add, map_one]
    have hC_rat : ∀ a : QbarC, toRat (Polynomial.C a) = algebraMap QbarC QbarFunC a := fun a => rfl
    rw [hC_rat, hC_rat]
    have hsplit : Xrat ^ m = Xrat ^ i * Xrat ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    have hlin : algebraMap QbarC QbarFunC c * Xrat + 1 =
        Xrat * (algebraMap QbarC QbarFunC c + Xrat⁻¹) := by
      field_simp [hX_ne_rat]
    rw [hlin, mul_pow, hsplit, Algebra.smul_def]; ring
  set u : QbarFunC := algebraMap QbarC QbarFunC c + Xrat⁻¹
  have hX_tr : Transcendental QbarC Xrat := by
    rintro ⟨p, hp, hpeval⟩
    have h1 : Polynomial.aeval Xrat p = toRat p := by
      conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
      rw [Polynomial.aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow]; rfl
    rw [h1] at hpeval
    exact hp (IsFractionRing.injective (Polynomial QbarC) QbarFunC (hpeval.trans (map_zero toRat).symm))
  have hu_tr : Transcendental QbarC u := by
    intro halg
    have hinv_alg : IsAlgebraic QbarC (Xrat⁻¹) := by
      have hsub : Xrat⁻¹ = u - algebraMap QbarC QbarFunC c := by ring
      rw [hsub]
      exact halg.sub (isAlgebraic_algebraMap c)
    have hX_alg : IsAlgebraic QbarC Xrat := by
      rw [← inv_inv Xrat]
      exact hinv_alg.inv
    exact hX_tr hX_alg
  have haeval_inj : Function.Injective (Polynomial.aeval u : Polynomial QbarC →ₐ[QbarC] QbarFunC) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp_ne
    exact hu_tr ⟨p, hp_ne, hp⟩
  let ψHom : QbarFunC →ₐ[QbarC] QbarFunC :=
    IsFractionRing.liftAlgHom (g := (Polynomial.aeval u : Polynomial QbarC →ₐ[QbarC] QbarFunC)) haeval_inj
  have hψ_poly : ∀ p : Polynomial QbarC, ψHom (toRat p) = Polynomial.aeval u p := fun p => by
    exact IsLocalization.lift_eq _ p
  have hψ_AC : ψHom (toRat A₀ / toRat C₀) = toRat A / toRat C := by
    rw [map_div₀, hψ_poly, hψ_poly, hmob_rat A₀ hA0_deg, hmob_rat C₀ hC0_deg.le]
    have hXm_ne : Xrat ^ m ≠ 0 := pow_ne_zero m hX_ne_rat
    rw [mul_div_mul_left _ _ hXm_ne]
  have hψ_BC : ψHom (toRat B₀ / toRat C₀) = toRat B / toRat C := by
    rw [map_div₀, hψ_poly, hψ_poly, hmob_rat B₀ hB0_deg, hmob_rat C₀ hC0_deg.le]
    have hXm_ne : Xrat ^ m ≠ 0 := pow_ne_zero m hX_ne_rat
    rw [mul_div_mul_left _ _ hXm_ne]
  have hψ_surj : Function.Surjective ψHom := by
    have hX_mem : Xrat ∈ ψHom.range := by
      have hu_mem : u ∈ ψHom.range := ⟨Xrat, by
        have := hψ_poly Polynomial.X; simpa using this⟩
      have hsub_mem : u - algebraMap QbarC QbarFunC c ∈ ψHom.range :=
        ψHom.range.sub_mem hu_mem (ψHom.range.algebraMap_mem c)
      have hinv_eq : (u - algebraMap QbarC QbarFunC c)⁻¹ = Xrat := by
        simp [u]
      rw [← hinv_eq]
      obtain ⟨y, hy⟩ := hsub_mem
      refine ⟨y⁻¹, ?_⟩
      rw [map_inv₀, hy]
    intro z
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial QbarC) z
    have hpoly_mem : ∀ r : Polynomial QbarC, toRat r ∈ ψHom.range := fun r => by
      rw [Polynomial.as_sum_range_C_mul_X_pow r, map_sum]
      refine ψHom.range.sum_mem fun i _ => ?_
      rw [map_mul, map_pow]
      exact ψHom.range.mul_mem (ψHom.range.algebraMap_mem _) (pow_mem hX_mem i)
    obtain ⟨a, ha⟩ := hpoly_mem p
    obtain ⟨b, hb⟩ := hpoly_mem q
    refine ⟨a / b, ?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) ha hb
  let ψ : QbarFunC ≃ₐ[QbarC] QbarFunC := AlgEquiv.ofBijective ψHom ⟨ψHom.injective, hψ_surj⟩
  have htr : Transcendental QbarC (toRat A / toRat C) := by
    rw [← hψ_AC]
    intro ⟨p, hp, hpeval⟩
    apply htr0
    refine ⟨p, hp, ?_⟩
    apply ψ.injective
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact hpeval
  have hadj : IntermediateField.adjoin QbarC ({toRat A / toRat C, toRat B / toRat C} : Set QbarFunC) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz0 : ψ.symm z ∈ IntermediateField.adjoin QbarC
        ({toRat A₀ / toRat C₀, toRat B₀ / toRat C₀} : Set QbarFunC) := by
      rw [hadj0]; trivial
    set S_new : IntermediateField QbarC QbarFunC :=
      IntermediateField.adjoin QbarC ({toRat A / toRat C, toRat B / toRat C} : Set QbarFunC)
    let E : IntermediateField QbarC QbarFunC :=
      { carrier := { w : QbarFunC | ψ w ∈ S_new }
        add_mem' := fun ha hb => by change ψ _ ∈ S_new; rw [map_add]; exact S_new.add_mem ha hb
        mul_mem' := fun ha hb => by change ψ _ ∈ S_new; rw [map_mul]; exact S_new.mul_mem ha hb
        zero_mem' := by change ψ 0 ∈ S_new; rw [map_zero]; exact S_new.zero_mem
        one_mem' := by change ψ 1 ∈ S_new; rw [map_one]; exact S_new.one_mem
        inv_mem' := fun {a} ha => by change ψ a⁻¹ ∈ S_new; rw [map_inv₀]; exact S_new.inv_mem ha
        algebraMap_mem' := fun r => by change ψ _ ∈ S_new; rw [AlgEquiv.commutes]; exact S_new.algebraMap_mem r }
    have hsub : IntermediateField.adjoin QbarC
        ({toRat A₀ / toRat C₀, toRat B₀ / toRat C₀} : Set QbarFunC) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · rw [hx]
        change ψ (toRat A₀ / toRat C₀) ∈ S_new
        rw [show ψ (toRat A₀ / toRat C₀) = toRat A / toRat C from hψ_AC]
        exact IntermediateField.subset_adjoin QbarC _ (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.mp hx]
        change ψ (toRat B₀ / toRat C₀) ∈ S_new
        rw [show ψ (toRat B₀ / toRat C₀) = toRat B / toRat C from hψ_BC]
        exact IntermediateField.subset_adjoin QbarC _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmap : ψ (ψ.symm z) ∈ S_new := hsub hz0
    simpa [S_new] using hmap
  have hon : MvPolynomial.aeval ![toRat A / toRat C, toRat B / toRat C] (toAlgClosure g) = 0 := by
    have hc : ψHom.comp (MvPolynomial.aeval ![toRat A₀ / toRat C₀, toRat B₀ / toRat C₀]) =
        MvPolynomial.aeval ![toRat A / toRat C, toRat B / toRat C] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [hψ_AC]
      · simp [hψ_BC]
    have h1 := congrArg (fun f : MvPolynomial (Fin 2) QbarC →ₐ[QbarC] QbarFunC => f (toAlgClosure g)) hc
    simp only [AlgHom.comp_apply, hon0, map_zero] at h1
    exact h1.symm
  -- `C.roots.toFinset.card ≤ 2`
  have hcard_le : C.roots.toFinset.card ≤ 2 := by
    have hinf := placesAtInf_le_two_of_birational_param hg hdegX hdegY hnh (Or.inl htr) hadj hon
    exact roots_toFinset_card_le_two_of_placesAtInf_le_two hC_ne hbp hinf
  -- Apply `exists_conductor_divisor_with_adjunction` to `(A, B, C)`
  obtain ⟨D_cond, hD_ne, hF₀, hF₁, hF₂, _⟩ :=
    exists_conductor_divisor_with_adjunction hg htd (by omega) hYd hm_pos le_rfl
      hA_deg hB_deg hC_deg hbp htr hadj hon
  -- Exact degrees of `W₁`, `F₁(A,B,C)`, and `D_cond`
  set W₁ : Polynomial QbarC := C * Polynomial.derivative A - A * Polynomial.derivative C
  have hW₁_mob : W₁ = Polynomial.C (c * 0 - 1 * 1) * mobiusHomog (2 * m - 2) c 1 1 0 W₁₀ := by
    have h := mobiusHomog_wronskian hm_pos c 1 1 0 hA0_deg hC0_deg.le
    simpa [W₁, W₁₀, A, C] using h
  have hW₁₀_deg : W₁₀.natDegree ≤ 2 * m - 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul]
    by_cases hn_gt : 2 * m - 1 < n
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self]
      · intro x hx
        have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 > m
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA0_deg h1), zero_mul]
        · rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C₀.natDegree < x.2 + 1), zero_mul, mul_zero]
      · intro x hx
        have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
        by_cases h1 : x.1 > m
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C₀.natDegree < x.1), zero_mul]
        · rw [Polynomial.coeff_derivative,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A₀.natDegree < x.2 + 1), zero_mul, mul_zero]
    · have hn_eq : n = 2 * m - 1 := by omega
      subst hn_eq
      have hterm1 : ∑ x ∈ Finset.antidiagonal (2 * m - 1),
          C₀.coeff x.1 * (Polynomial.derivative A₀).coeff x.2 =
          C₀.coeff m * (A₀.coeff m * (m : QbarC)) := by
        rw [Finset.sum_eq_single (m, m - 1)]
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos, Nat.cast_sub hm_pos]; simp
        · intro x hx hne
          have hsum : x.1 + x.2 = 2 * m - 1 := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 > m
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C₀.natDegree < x.1), zero_mul]
          · have h2 : x.2 + 1 > m := by
              by_contra hle; push Not at hle
              apply hne; ext <;> dsimp <;> omega
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A₀.natDegree < x.2 + 1), zero_mul, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
      have hterm2 : ∑ x ∈ Finset.antidiagonal (2 * m - 1),
          A₀.coeff x.1 * (Polynomial.derivative C₀).coeff x.2 =
          A₀.coeff m * (C₀.coeff m * (m : QbarC)) := by
        rw [Finset.sum_eq_single (m, m - 1)]
        · rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm_pos, Nat.cast_sub hm_pos]; simp
        · intro x hx hne
          have hsum : x.1 + x.2 = 2 * m - 1 := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 > m
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A₀.natDegree < x.1), zero_mul]
          · have h2 : x.2 + 1 > m := by
              by_contra hle; push Not at hle
              apply hne; ext <;> dsimp <;> omega
            rw [Polynomial.coeff_derivative,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : C₀.natDegree < x.2 + 1), zero_mul, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
      rw [hterm1, hterm2]; ring
  have hW₁_deg : W₁.natDegree = 2 * m - 2 := by
    rw [hW₁_mob]
    have hcoeff : (c * 0 - 1 * 1 : QbarC) = -1 := by ring
    rw [hcoeff, Polynomial.C_neg, Polynomial.C_1, neg_one_mul, Polynomial.natDegree_neg]
    exact mobiusHomog_natDegree_eq_c110 c hW₁₀_deg hW₁₀_c
  have hW₁_ne : W₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hW₁_deg; omega
  have hF_hom : F.IsHomogeneous m :=
    (isHomogeneous_homogBiv (le_of_eq htd)).map (Int.castRingHom QbarC)
  have hF_pderiv_hom : ∀ i : Fin 3, (MvPolynomial.pderiv i F).IsHomogeneous (m - 1) := by
    intro i e he
    have hcoeff_ne : (MvPolynomial.pderiv i F).coeff e ≠ 0 := he
    rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
    have hF_ne : F.coeff (e + Finsupp.single i 1) ≠ 0 := fun h0 =>
      hcoeff_ne (by rw [h0, zero_mul])
    have hdeg := hF_hom hF_ne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hdeg ⊢
    simp only [Finsupp.add_apply, smul_eq_mul] at hdeg ⊢
    fin_cases i <;> simp at hdeg ⊢ <;> omega
  have hF₁_homog : (MvPolynomial.pderiv 1 F).IsHomogeneous (m - 1) := hF_pderiv_hom 1
  have hF₁_mob : MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) =
      mobiusHomog ((m - 1) * m) c 1 1 0 F₁₀ := by
    have h := mobiusHomog_aeval_homog c 1 1 0 hA0_deg hB0_deg hC0_deg.le hF₁_homog
    simpa [F₁₀, A, B, C, mul_comm] using h
  have hF₁₀_deg : F₁₀.natDegree ≤ (m - 1) * m := by
    have hle : (MvPolynomial.aeval ![A₀, B₀, C₀] (MvPolynomial.pderiv 1 F)).natDegree ≤ (m - 1) * m := by
      conv_lhs => rw [(MvPolynomial.pderiv 1 F).as_sum]
      rw [map_sum]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun e he => ?_⟩
      dsimp only [Function.comp_apply]
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have he_deg : e 0 + e 1 + e 2 = m - 1 := by
        have h := hF₁_homog (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
        simpa using h
      calc (Polynomial.C ((MvPolynomial.pderiv 1 F).coeff e) * (A₀ ^ e 0 * B₀ ^ e 1 * C₀ ^ e 2)).natDegree
          ≤ (A₀ ^ e 0 * B₀ ^ e 1 * C₀ ^ e 2).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ (A₀ ^ e 0 * B₀ ^ e 1).natDegree + (C₀ ^ e 2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ (A₀ ^ e 0).natDegree + (B₀ ^ e 1).natDegree + (C₀ ^ e 2).natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ ≤ e 0 * A₀.natDegree + e 1 * B₀.natDegree + e 2 * C₀.natDegree :=
            Nat.add_le_add (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
              Polynomial.natDegree_pow_le
        _ ≤ e 0 * m + e 1 * m + e 2 * m :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hA0_deg) (Nat.mul_le_mul_left _ hB0_deg))
              (Nat.mul_le_mul_left _ hC0_deg.le)
        _ = (m - 1) * m := by rw [← add_mul, ← add_mul, he_deg]
    exact hle
  have hF₁_deg : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)).natDegree = (m - 1) * m := by
    rw [hF₁_mob]
    exact mobiusHomog_natDegree_eq_c110 c hF₁₀_deg hF₁₀_c
  have hD_deg : D_cond.natDegree = (m - 1) * (m - 2) := by
    have hmul := congrArg Polynomial.natDegree hF₁
    rw [hF₁_deg, Polynomial.natDegree_mul hD_ne hW₁_ne, hW₁_deg] at hmul
    have hident : (m - 1) * (m - 2) + (2 * m - 2) = (m - 1) * m := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 2 ≤ 2 * m by omega]; ring
    omega
  -- Transform the nonsingular basepoint `t₀ := (t₀0 - c)⁻¹`
  set t₀ : QbarC := (t₀0 - c)⁻¹
  have ht₀_ne : t₀ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc_ne_t0.symm)
  have hq_t₀ : (1 : QbarC) * t₀ + 0 ≠ 0 := by simpa using ht₀_ne
  have hratio_t₀ : (c * t₀ + 1) / ((1 : QbarC) * t₀ + 0) = t₀0 := by
    have hsub : t₀0 - c ≠ 0 := sub_ne_zero.mpr hc_ne_t0.symm
    simp only [t₀, one_mul, add_zero]
    field_simp [hsub]
    ring
  have hC_t₀ : C.eval t₀ ≠ 0 := by
    rw [mobiusHomog_eval_of_denom_ne_zero hC0_deg.le hq_t₀, hratio_t₀]
    exact mul_ne_zero (pow_ne_zero m hq_t₀) hC0_t0
  have hx₀' : A.eval t₀ / C.eval t₀ = (x₀ : QbarC) := by
    rw [mobiusHomog_eval_of_denom_ne_zero hA0_deg hq_t₀,
      mobiusHomog_eval_of_denom_ne_zero hC0_deg.le hq_t₀, hratio_t₀,
      mul_div_mul_left _ _ (pow_ne_zero m hq_t₀)]
    exact hx0
  have hy₀' : B.eval t₀ / C.eval t₀ = (y₀ : QbarC) := by
    rw [mobiusHomog_eval_of_denom_ne_zero hB0_deg hq_t₀,
      mobiusHomog_eval_of_denom_ne_zero hC0_deg.le hq_t₀, hratio_t₀,
      mul_div_mul_left _ _ (pow_ne_zero m hq_t₀)]
    exact hy0
  -- `D_cond.eval t₀ ≠ 0` because `(x₀, y₀)` is nonsingular so some `pderiv i F` is nonzero at `(x₀, y₀, 1)`
  have hD_t₀ : D_cond.eval t₀ ≠ 0 := by
    intro hDt0
    have hFi0 : ∀ i : Fin 3, (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F)).eval t₀ = 0 := by
      intro i
      have hdvd : D_cond ∣ MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F) := by
        fin_cases i
        · exact ⟨_, hF₀⟩
        · exact ⟨_, hF₁⟩
        · exact ⟨_, hF₂⟩
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Polynomial.eval_mul, hDt0, zero_mul]
    have hpd_eval : ∀ i : Fin 2, MvPolynomial.aeval ![(x₀ : QbarC), (y₀ : QbarC)] (MvPolynomial.pderiv i g) = 0 := by
      intro i
      have h0 := hFi0 ⟨i.1, by omega⟩
      have hev_comp : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv ⟨i.1, by omega⟩ F)).eval t₀ =
          MvPolynomial.aeval ![A.eval t₀, B.eval t₀, C.eval t₀] (MvPolynomial.pderiv ⟨i.1, by omega⟩ F) := by
        have hc : (Polynomial.evalRingHom t₀).comp (MvPolynomial.aeval ![A, B, C]).toRingHom =
            (MvPolynomial.aeval ![A.eval t₀, B.eval t₀, C.eval t₀] :
              MvPolynomial (Fin 3) QbarC →ₐ[QbarC] QbarC).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro k; fin_cases k <;> simp
        exact congrArg (fun f => f (MvPolynomial.pderiv ⟨i.1, by omega⟩ F)) hc
      rw [hev_comp] at h0
      have hhom_i : (MvPolynomial.pderiv ⟨i.1, by omega⟩ F).IsHomogeneous (m - 1) :=
        hF_pderiv_hom ⟨i.1, by omega⟩
      -- Scale by `(C.eval t₀)⁻¹` to get `![x₀, y₀, 1]`
      have hscale : MvPolynomial.aeval ![A.eval t₀, B.eval t₀, C.eval t₀] (MvPolynomial.pderiv ⟨i.1, by omega⟩ F) =
          (C.eval t₀) ^ (m - 1) * MvPolynomial.aeval ![(x₀ : QbarC), (y₀ : QbarC), 1]
            (MvPolynomial.pderiv ⟨i.1, by omega⟩ F) := by
        have hvec : ![A.eval t₀, B.eval t₀, C.eval t₀] =
            fun k => C.eval t₀ * ![(x₀ : QbarC), (y₀ : QbarC), 1] k := by
          ext k; fin_cases k
          · simp [← hx₀', mul_div_cancel₀ _ hC_t₀]
          · simp [← hy₀', mul_div_cancel₀ _ hC_t₀]
          · simp
        rw [hvec]
        conv_lhs => rw [(MvPolynomial.pderiv ⟨i.1, by omega⟩ F).as_sum]
        conv_rhs => rw [(MvPolynomial.pderiv ⟨i.1, by omega⟩ F).as_sum]
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have he_deg : e 0 + e 1 + e 2 = m - 1 := by
          have h := hhom_i (MvPolynomial.mem_support_iff.mp he)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
          simpa using h
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
          Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [mul_pow, Algebra.algebraMap_self, RingHom.id_apply]
        have hpow : (C.eval t₀) ^ e 0 * (C.eval t₀) ^ e 1 * (C.eval t₀) ^ e 2 = (C.eval t₀) ^ (m - 1) := by
          rw [← pow_add, ← pow_add, he_deg]
        calc (MvPolynomial.pderiv ⟨i.1, by omega⟩ F).coeff e *
              ((C.eval t₀) ^ e 0 * ![(x₀ : QbarC), (y₀ : QbarC), 1] 0 ^ e 0 *
                ((C.eval t₀) ^ e 1 * ![(x₀ : QbarC), (y₀ : QbarC), 1] 1 ^ e 1) *
                ((C.eval t₀) ^ e 2 * ![(x₀ : QbarC), (y₀ : QbarC), 1] 2 ^ e 2))
            = ((C.eval t₀) ^ e 0 * (C.eval t₀) ^ e 1 * (C.eval t₀) ^ e 2) *
                ((MvPolynomial.pderiv ⟨i.1, by omega⟩ F).coeff e *
                  (![(x₀ : QbarC), (y₀ : QbarC), 1] 0 ^ e 0 *
                    ![(x₀ : QbarC), (y₀ : QbarC), 1] 1 ^ e 1 *
                    ![(x₀ : QbarC), (y₀ : QbarC), 1] 2 ^ e 2)) := by ring
          _ = _ := by rw [hpow]
      rw [hscale] at h0
      have h1 : MvPolynomial.aeval ![(x₀ : QbarC), (y₀ : QbarC), 1]
          (MvPolynomial.pderiv ⟨i.1, by omega⟩ F) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hC_t₀)
      -- Compare `pderiv i F` at `(x₀, y₀, 1)` with `pderiv i g` at `(x₀, y₀)`
      have hrel : MvPolynomial.aeval ![(x₀ : QbarC), (y₀ : QbarC), 1]
          (MvPolynomial.pderiv ⟨i.1, by omega⟩ F) =
          MvPolynomial.aeval ![(x₀ : QbarC), (y₀ : QbarC)] (MvPolynomial.pderiv i g) := by
        dsimp only [F]
        conv_rhs => rw [g.as_sum]
        unfold homogBiv
        rw [map_sum, map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.map_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
          Fin.prod_univ_three, Fin.prod_univ_two]
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, monomialExp3_zero, monomialExp3_one, monomialExp3_two,
            Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Nat.sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply, map_mul, eq_intCast]; push_cast; rfl
        · simp only [Fin.mk_one, Fin.isValue, monomialExp3_zero, monomialExp3_one, monomialExp3_two,
            Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Nat.sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one,
            Algebra.algebraMap_self, RingHom.id_apply, map_mul, eq_intCast]; push_cast; rfl
      rwa [hrel] at h1
    have van (i : Fin 2) : MvPolynomial.eval ![x₀,y₀] (MvPolynomial.pderiv i (toQ g)) = 0 := by
      apply (algebraMap ℚ QbarC).injective
      rw [map_zero,← rat_deriv_cast]
      unfold toAlgClosure
      rw [MvPolynomial.pderiv_map,MvPolynomial.eval_map]
      exact hpd_eval i
    exact hns.2.elim (fun h => h (van 0)) (fun h => h (van 1))
  -- `F(A, B, C) = 0`
  have hF_ABC : MvPolynomial.aeval ![A, B, C] F = 0 := by
    apply IsFractionRing.injective (Polynomial QbarC) QbarFunC
    rw [map_zero]
    have hC_rat_ne : toRat C ≠ 0 := fun h0 =>
      hC_ne (IsFractionRing.injective (Polynomial QbarC) QbarFunC (h0.trans (map_zero toRat).symm))
    have h1 : toRat (MvPolynomial.aeval ![A, B, C] F) =
        MvPolynomial.aeval ![toRat A, toRat B, toRat C] F := by
      have hc : toRat.comp (MvPolynomial.aeval (R := QbarC) ![A, B, C]).toRingHom =
          (MvPolynomial.aeval (R := QbarC) ![toRat A, toRat B, toRat C]).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]; rfl
        · intro i; fin_cases i <;> simp
      exact congrArg (fun f => f F) hc
    rw [h1]
    have hhomog_id : MvPolynomial.aeval ![toRat A, toRat B, toRat C] F =
        toRat C ^ m * MvPolynomial.aeval ![toRat A / toRat C, toRat B / toRat C] (toAlgClosure g) := by
      dsimp only [F]
      unfold homogBiv toAlgClosure
      conv_rhs => rw [MvPolynomial.as_sum (p := g)]
      rw [map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hle_td : e 0 + e 1 ≤ m := by
        have := MvPolynomial.le_totalDegree he
        rw [htd, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        exact this
      rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial,
        MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
        Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Int.coe_castRingHom]
      rw [div_pow, div_pow]
      have hpow_split : toRat C ^ m = toRat C ^ (m - (e 0 + e 1)) * toRat C ^ e 0 * toRat C ^ e 1 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow_split]
      field_simp [hC_rat_ne]
    rw [hhomog_id, hon, mul_zero]
  refine ⟨A, B, C, D_cond, t₀, hA_deg, hB_deg, hC_deg, hC_ne, hD_ne, hcard_le,
    hbp, htr, hadj, hon, hF_ABC, hC_t₀, hx₀', hy₀', hD_t₀,
    canonInfDivisor_eval_ne_zero hC_t₀, hD_deg,
    canonInfDivisor_natDegree hd3 hC_deg hcard_le, hF₁, fun i => ?_⟩
  fin_cases i
  · exact ⟨_, hF₀⟩
  · exact ⟨_, hF₁⟩
  · exact ⟨_, hF₂⟩

end Smale5.Paper
