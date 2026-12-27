/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Inverse
import Smale5.Geometry.AdjointDivisorToParam

/-! # A small birational triple from an effective adjoint system
Rational-point version of AdjointDivisorToParam. The matrix and divisor
control the height, even when the point supplied to the theorem is large.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial Matrix

private abbrev QbarD := AlgebraicNumbers
private abbrev QbarFunD := RatFunc AlgebraicNumbers

private lemma eval_homogEvalLinear_eq
    {p : Polynomial QbarD} {m : ℕ} (hp : p.natDegree ≤ m)
    (L₁ L₂ : MvPolynomial (Fin 3) QbarD) (v : Fin 3 → QbarD)
    (hL₂_ne : MvPolynomial.eval v L₂ ≠ 0) :
    MvPolynomial.eval v (homogEvalLinear p m L₁ L₂) =
      (MvPolynomial.eval v L₂) ^ m *
        p.eval (MvPolynomial.eval v L₁ / MvPolynomial.eval v L₂) := by
  set a := MvPolynomial.eval v L₁
  set b := MvPolynomial.eval v L₂
  unfold homogEvalLinear
  rw [map_sum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, MvPolynomial.eval_C]
  rw [div_pow]
  have hbm : b ^ m = b ^ j * b ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  have hbj_ne : b ^ j ≠ 0 := pow_ne_zero j hL₂_ne
  rw [hbm]
  field_simp [hbj_ne]
  dsimp only [a, b]
  ring

/-- Helper: a homogeneous degree-1 form scales linearly under scalar multiplication of its input. -/
private lemma eval_homog_one_scale {L : MvPolynomial (Fin 3) QbarD} (hL : L.IsHomogeneous 1)
    (c : QbarD) (v : Fin 3 → QbarD) :
    MvPolynomial.eval (fun i => c * v i) L = c * MvPolynomial.eval v L := by
  rw [MvPolynomial.as_sum L, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg : e 0 + e 1 + e 2 = 1 := by
    have hmem := hL (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [mul_pow]
  have hpow : c ^ e 0 * c ^ e 1 * c ^ e 2 = c := by
    rw [← pow_add, ← pow_add, hdeg, pow_one]
  calc L.coeff e * (c ^ e 0 * v 0 ^ e 0 * (c ^ e 1 * v 1 ^ e 1) * (c ^ e 2 * v 2 ^ e 2))
      = (c ^ e 0 * c ^ e 1 * c ^ e 2) * (L.coeff e * (v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2)) := by
        ring
    _ = c * (L.coeff e * (v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2)) := by rw [hpow]

theorem eval_ne_at_smooth_rat
    {k m : ℕ} {P₀ P₁ P₂ : IntTernPoly}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    {A B C D : Polynomial QbarD} (hC_deg : C.natDegree ≤ m)
    {q₀ q₁ q₂ : Polynomial QbarD}
    (hq₀ : MvPolynomial.aeval ![A, B, C] (P₀.map (Int.castRingHom QbarD)) = D * q₀)
    (hq₁ : MvPolynomial.aeval ![A, B, C] (P₁.map (Int.castRingHom QbarD)) = D * q₁)
    (hq₂ : MvPolynomial.aeval ![A, B, C] (P₂.map (Int.castRingHom QbarD)) = D * q₂)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarD}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hL₁_q : MvPolynomial.aeval ![q₀, q₁, q₂] L₁ = Polynomial.X)
    (hL₂_q : MvPolynomial.aeval ![q₀, q₁, q₂] L₂ = 1)
    {x₀ y₀ : ℚ} {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0) :
    (ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂) ≠ (0, 0, 0) ∧
    MvPolynomial.eval
      (fun i => (algebraMap ℚ QbarD)
        (![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂] i))
      (homogEvalLinear C m L₁ L₂) ≠ 0 := by
  let c₀ : QbarD := D.eval t₀ / (C.eval t₀) ^ k
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero hD_t₀ (pow_ne_zero k hC_t₀)
  have hev_int3 := ev3_cast x₀ y₀
  have hP_val : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      algebraMap ℚ QbarD (ev3 x₀ y₀ P) = c₀ * q.eval t₀ := by
    intro P q hP hq
    rw [hev_int3, ← hx₀, ← hy₀, eval_homog_div_eq (hP.map _) A B C t₀ hC_t₀, hq,
      Polynomial.eval_mul, mul_div_right_comm]
  have hv₀ := hP_val hP₀ hq₀
  have hv₁ := hP_val hP₁ hq₁
  have hv₂ := hP_val hP₂ hq₂
  let v_pt : Fin 3 → QbarD := fun i =>
    (algebraMap ℚ QbarD)
      (![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂] i)
  have hv_eq : v_pt = fun i => c₀ * (![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀] i) := by
    ext i; fin_cases i
    · simpa [v_pt] using hv₀
    · simpa [v_pt] using hv₁
    · simpa [v_pt] using hv₂
  -- Evaluate `L₁` and `L₂` at `![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀]`.
  have hev_L : ∀ L : MvPolynomial (Fin 3) QbarD,
      MvPolynomial.eval ![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀] L =
        (MvPolynomial.aeval ![q₀, q₁, q₂] L).eval t₀ := by
    intro L
    let ev : Polynomial QbarD →ₐ[QbarD] QbarD := Polynomial.aeval t₀
    let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      ev.comp (MvPolynomial.aeval ![q₀, q₁, q₂])
    let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarD :=
      MvPolynomial.aeval ![q₀.eval t₀, q₁.eval t₀, q₂.eval t₀]
    have hφ : φ₁ = φ₂ := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp [φ₁, φ₂, ev]
    exact (AlgHom.congr_fun hφ L).symm
  have hL₂_pt : MvPolynomial.eval v_pt L₂ = c₀ := by
    rw [hv_eq, eval_homog_one_scale hL₂, hev_L L₂, hL₂_q, Polynomial.eval_one, mul_one]
  have hL₁_pt : MvPolynomial.eval v_pt L₁ = c₀ * t₀ := by
    rw [hv_eq, eval_homog_one_scale hL₁, hev_L L₁, hL₁_q, Polynomial.eval_X]
  have hL₂_pt_ne : MvPolynomial.eval v_pt L₂ ≠ 0 := by rw [hL₂_pt]; exact hc₀_ne
  refine ⟨?_, ?_⟩
  · intro h0
    have h00 : ev3 x₀ y₀ P₀ = 0 := congrArg Prod.fst h0
    have h01 : ev3 x₀ y₀ P₁ = 0 := congrArg (fun p => p.2.1) h0
    have h02 : ev3 x₀ y₀ P₂ = 0 := congrArg (fun p => p.2.2) h0
    have hv_zero : v_pt = fun _ => 0 := by
      ext i; fin_cases i <;> simp [v_pt, h00, h01, h02]
    have hL₂_zero : MvPolynomial.eval v_pt L₂ = 0 := by
      rw [hv_zero]
      have hscale := eval_homog_one_scale hL₂ 0 (fun _ => 0)
      simpa using hscale
    exact hL₂_pt_ne hL₂_zero
  · change MvPolynomial.eval v_pt (homogEvalLinear C m L₁ L₂) ≠ 0
    rw [eval_homogEvalLinear_eq hC_deg L₁ L₂ v_pt hL₂_pt_ne, hL₁_pt, hL₂_pt,
      mul_div_cancel_left₀ t₀ hc₀_ne]
    exact mul_ne_zero (pow_ne_zero m hc₀_ne) hC_t₀


theorem forms_of_divisor
    {g : IntBivPoly} {d k m HF HP : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    {P₀ P₁ P₂ : IntTernPoly}
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hli_rat : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P₀, P₁, P₂] i).map (Int.castRingHom ℚ)))
    {x₀ y₀ : ℚ} (hg0 : MvPolynomial.eval ![x₀,y₀] (toQ g) = 0)
    {A B C D : Polynomial QbarD}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD A /
        algebraMap (Polynomial QbarD) QbarFunD C) ∨
      Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD B /
        algebraMap (Polynomial QbarD) QbarFunD C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C,
        algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C]
      (toAlgClosure g) = 0)
    {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : k * m ≤ D.natDegree + 2)
    (hdvd₀ : D ∣ MvPolynomial.aeval ![A, B, C] (P₀.map (Int.castRingHom QbarD)))
    (hdvd₁ : D ∣ MvPolynomial.aeval ![A, B, C] (P₁.map (Int.castRingHom QbarD)))
    (hdvd₂ : D ∣ MvPolynomial.aeval ![A, B, C] (P₂.map (Int.castRingHom QbarD))) :
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (_ : Forms g N' H'), 1 ≤ N' ∧ N' ≤ 2 * m := by
  rcases hdvd₀ with ⟨q₀, hq₀⟩
  rcases hdvd₁ with ⟨q₁, hq₁⟩
  rcases hdvd₂ with ⟨q₂, hq₂⟩
  have hdeg_q : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      q.natDegree ≤ 2 := by
    intro P q hP hq
    by_cases hq_zero : q = 0
    · simp [hq_zero]
    · have hle := natDegree_aeval_homog_le (hP.map (Int.castRingHom QbarD)) hA_deg hB_deg hC_deg
      rw [hq, Polynomial.natDegree_mul hD_ne hq_zero] at hle
      omega
  have hq₀_deg : q₀.natDegree ≤ 2 := hdeg_q hP₀_hom hq₀
  have hq₁_deg : q₁.natDegree ≤ 2 := hdeg_q hP₁_hom hq₁
  have hq₂_deg : q₂.natDegree ≤ 2 := hdeg_q hP₂_hom hq₂
  have hq_li := linIndep_residual_deg_le_two hg hdegX hdegY hd hk_lt
    hP₀_hom hP₁_hom hP₂_hom hli_rat hC_ne htrans hon hq₀ hq₁ hq₂
  obtain ⟨L₁, L₂, hL₁, hL₂, hL₁_q, hL₂_q⟩ :=
    exists_linear_recovery_of_linIndep_deg_le_two hq₀_deg hq₁_deg hq₂_deg hq_li
  obtain ⟨hP_pt, hq₀_ne⟩ := eval_ne_at_smooth_rat
    hP₀_hom hP₁_hom hP₂_hom hC_deg hq₀ hq₁ hq₂ hL₁ hL₂ hL₁_q hL₂_q hC_t₀ hx₀ hy₀ hD_t₀
  let alg := algebraMap (Polynomial QbarD) QbarFunD
  let lam : QbarFunD := alg D / (alg C) ^ k
  have hC_rf_ne : alg C ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarD)).mpr hC_ne
  have hD_rf_ne : alg D ≠ 0 := (map_ne_zero_iff alg (RatFunc.algebraMap_injective QbarD)).mpr hD_ne
  have hlam_ne : lam ≠ 0 := div_ne_zero hD_rf_ne (pow_ne_zero k hC_rf_ne)
  have hP_ev : ∀ {P : IntTernPoly} {q : Polynomial QbarD},
      P.IsHomogeneous k →
      MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD)) = D * q →
      MvPolynomial.aeval ![alg A / alg C, alg B / alg C, 1] (P.map (Int.castRingHom QbarD)) =
        lam * alg q := by
    intro P q hP hq
    rw [aeval_homog_div_eq (hP.map _) A B C hC_ne, hq, map_mul, mul_div_right_comm]
  have hP₀_ev := hP_ev hP₀_hom hq₀
  have hP₁_ev := hP_ev hP₁_hom hq₁
  have hP₂_ev := hP_ev hP₂_hom hq₂
  -- Helper: scaling by `lam` in `QbarFunD` for homogeneous degree-1 `L`.
  have haev_L_scale : ∀ {L : MvPolynomial (Fin 3) QbarD}, L.IsHomogeneous 1 →
      MvPolynomial.aeval ![lam * alg q₀, lam * alg q₁, lam * alg q₂] L =
        lam * alg (MvPolynomial.aeval ![q₀, q₁, q₂] L) := by
    intro L hL
    have halg_L :
        alg (MvPolynomial.aeval ![q₀, q₁, q₂] L) =
          MvPolynomial.aeval ![alg q₀, alg q₁, alg q₂] L := by
      let φ₁ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
        (IsScalarTower.toAlgHom QbarD (Polynomial QbarD) QbarFunD).comp
          (MvPolynomial.aeval ![q₀, q₁, q₂])
      let φ₂ : MvPolynomial (Fin 3) QbarD →ₐ[QbarD] QbarFunD :=
        MvPolynomial.aeval ![alg q₀, alg q₁, alg q₂]
      have hφ : φ₁ = φ₂ := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [φ₁, φ₂, alg]
      exact AlgHom.congr_fun hφ L
    rw [halg_L, MvPolynomial.as_sum L, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hdeg : e 0 + e 1 + e 2 = 1 := by
      have hmem := hL (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow]
    have hpow : lam ^ e 0 * lam ^ e 1 * lam ^ e 2 = lam := by
      rw [← pow_add, ← pow_add, hdeg, pow_one]
    calc algebraMap QbarD QbarFunD (L.coeff e) *
          (lam ^ e 0 * alg q₀ ^ e 0 * (lam ^ e 1 * alg q₁ ^ e 1) * (lam ^ e 2 * alg q₂ ^ e 2))
        = (lam ^ e 0 * lam ^ e 1 * lam ^ e 2) *
          (algebraMap QbarD QbarFunD (L.coeff e) *
            (alg q₀ ^ e 0 * alg q₁ ^ e 1 * alg q₂ ^ e 2)) := by ring
      _ = lam * (algebraMap QbarD QbarFunD (L.coeff e) *
            (alg q₀ ^ e 0 * alg q₁ ^ e 1 * alg q₂ ^ e 2)) := by rw [hpow]
  have hL₂_ne :
      let x := alg A / alg C
      let y := alg B / alg C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarD))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarD))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarD))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₂ ≠ 0 := by
    dsimp only
    rw [hP₀_ev, hP₁_ev, hP₂_ev, haev_L_scale hL₂, hL₂_q, map_one, mul_one]
    exact hlam_ne
  have hrec :
      let x := alg A / alg C
      let y := alg B / alg C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarD))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarD))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarD))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₁ / MvPolynomial.aeval ![p₀, p₁, p₂] L₂ =
        alg Polynomial.X := by
    dsimp only
    rw [hP₀_ev, hP₁_ev, hP₂_ev, haev_L_scale hL₁, haev_L_scale hL₂, hL₁_q, hL₂_q,
      map_one, mul_one, mul_div_cancel_left₀ _ hlam_ne]
  exact forms_of_linear_recovery
    hg hdegX hdegY hnh hd hHF hk_lt h2k hm hdeg_inv
    hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hli_rat hg0 hP_pt
    hA_deg hB_deg hC_deg hC_ne htrans hon
    hq₀_deg hq₁_deg hq₂_deg hP₀_ev hP₁_ev hP₂_ev
    hL₁ hL₂ hL₂_ne hrec hq₀_ne


theorem forms_of_matrix
    {g : IntBivPoly} {d k m M HF H_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hHF : maxCoeff2 g ≤ HF)
    (hk_lt : k < d) (h2k : d ≤ 2 * k) (hm : 1 ≤ m) (hdeg_inv : d ≤ k * m + 1)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms k).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hker : ∃ v : Fin 3 → Fin (ternMonoms k).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_mat.map (Int.castRingHom ℚ) *ᵥ v i = 0)
    {x₀ y₀ : ℚ} (hg0 : MvPolynomial.eval ![x₀,y₀] (toQ g) = 0)
    {A B C D : Polynomial QbarD}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD A /
        algebraMap (Polynomial QbarD) QbarFunD C) ∨
      Transcendental QbarD (algebraMap (Polynomial QbarD) QbarFunD B /
        algebraMap (Polynomial QbarD) QbarFunD C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarD) QbarFunD A / algebraMap (Polynomial QbarD) QbarFunD C,
        algebraMap (Polynomial QbarD) QbarFunD B / algebraMap (Polynomial QbarD) QbarFunD C]
      (toAlgClosure g) = 0)
    {t₀ : QbarD}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarD))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarD))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : k * m ≤ D.natDegree + 2)
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous k → A_mat *ᵥ vecOfTernPoly k P = 0 →
      D ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarD))) :
    let N_k : ℕ := (ternMonoms k).card
    let HP : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    ∃ (N' : ℕ) (_ : Forms g N' H'), 1 ≤ N' ∧ N' ≤ 2 * m := by
  obtain ⟨P, hP_li, hP_hom, hP_ker, hP_bound⟩ := effective_adjoint_basis A_mat H_A hA_bound hker
  have hli_vec : LinearIndependent ℚ (fun i : Fin 3 =>
      (![P 0, P 1, P 2] i).map (Int.castRingHom ℚ)) := by
    have heq : (fun i : Fin 3 => (![P 0, P 1, P 2] i).map (Int.castRingHom ℚ)) =
        (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)) := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact hP_li
  exact forms_of_divisor
    hg hdegX hdegY hnh hd hHF hk_lt h2k hm hdeg_inv
    (hP_hom 0) (hP_hom 1) (hP_hom 2)
    (hP_bound 0) (hP_bound 1) (hP_bound 2)
    hli_vec hg0
    hA_deg hB_deg hC_deg hC_ne hD_ne htrans hon
    hC_t₀ hx₀ hy₀ hD_t₀ hD_deg
    (hker_dvd (P 0) (hP_hom 0) (hP_ker 0))
    (hker_dvd (P 1) (hP_hom 1) (hP_ker 1))
    (hker_dvd (P 2) (hP_hom 2) (hP_ker 2))


end Smale5.Paper
