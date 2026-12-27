/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ParamCompleteness
import Smale5.Arithmetic.PseudoDivision
import Smale5.Arithmetic.LagariasMain
import Smale5.Parametrization.ParamRealQuadBounds

/-! # Witnesses for a real quadratic denominator

The congruence data of a Pell solution and a Lagarias certificate give a witness whose
length is controlled by the input size.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Smale5.Machine

namespace Smale5

private lemma pellWitness_width_le {f : IntBivPoly} (pw : PellWitnessData f) (B : ℕ)
    (hL : (Smale5.encodeDense f).length ≤ B)
    (hD : pw.D.natAbs.size ≤ B) (hq : pw.q.natAbs.size ≤ B)
    (hM : pw.M.natAbs.size ≤ B) (ha : pw.a.natAbs.size ≤ B)
    (hb : pw.b.natAbs.size ≤ B) (hlam : pw.lam.natAbs.size ≤ B)
    (hc : pw.c.natAbs.size ≤ B) (hsc : pw.scale.natAbs.size ≤ B)
    (hP : poly2BitWidth pw.m pw.P ≤ B) (hQ : poly2BitWidth pw.m pw.Q ≤ B)
    (hH : poly2BitWidth pw.hDeg pw.H ≤ B) (hHP : poly2BitWidth pw.hpDeg pw.HP ≤ B)
    (hA0 : poly1BitWidth pw.rDeg pw.A0 ≤ B) (hA1 : poly1BitWidth pw.rDeg pw.A1 ≤ B)
    (hdag : pw.dag.maxWidth ≤ B) :
    pw.width ≤ B := by
  unfold PellWitnessData.width
  exact max_le hL (max_le
    (max_le hD (max_le hq (max_le hM (max_le ha (max_le hb (max_le hlam (max_le hc hsc)))))))
    (max_le (max_le hP (max_le hQ (max_le hH (max_le hHP (max_le hA0 hA1))))) hdag))

/-- **Case (4) Completeness (`C = c * (U^2 - D V^2)^e`, `D > 0` non-square)**:
Assembles the congruence-lifted bivariate polynomials `P, Q`, the pseudo-division quotient `H`
and non-constant remainder `(HP, A0, A1)`, and the polynomial-size Lagarias DAG certificate
`dag` into a `PellWitnessData f`, proving that `encodePellWitness f pw` is accepted by both
`infinitudeVerifyBits` and `feasibilityVerifyBits` with explicit polynomial parameter bounds. -/
theorem witness_of_realQuad {f g : IntBivPoly} (hdvd : g ∣ f)
    {m e : ℕ} {A B C : IntBivPoly} (hA_deg : A.totalDegree ≤ m) (hB_deg : B.totalDegree ≤ m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c D K : ℤ} (_hc : c ≠ 0) (hD : 0 < D) (hnonsq : ¬ IsSquare D) (hK : K ≠ 0) (he : 1 ≤ e)
    (hC : ∀ u v : ℤ, evalInt C u v = c * (u ^ 2 - D * v ^ 2) ^ e)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → (u ^ 2 - D * v ^ 2) ∣ K)
    (hnc : ∀ (M a b lam : ℤ), M ≠ 0 → lam ≠ 0 →
      ({ p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam }).Infinite →
      ∃ z₁ w₁ z₂ w₂ : ℤ,
        (M * z₁ + a) ^ 2 - D * (M * w₁ + b) ^ 2 = lam ∧
        (M * z₂ + a) ^ 2 - D * (M * w₂ + b) ^ 2 = lam ∧
        (evalInt A (M * z₁ + a) (M * w₁ + b) ≠ evalInt A (M * z₂ + a) (M * w₂ + b) ∨
         evalInt B (M * z₁ + a) (M * w₁ + b) ≠ evalInt B (M * z₂ + a) (M * w₂ + b)))
    {u₀ v₀ : ℤ} (hcop : IsCoprime u₀ v₀) (hC0 : evalInt C u₀ v₀ ≠ 0)
    (hdivA : evalInt C u₀ v₀ ∣ evalInt A u₀ v₀) (hdivB : evalInt C u₀ v₀ ∣ evalInt B u₀ v₀) :
    let Lf := (Smale5.encodeDense f).length
    let Sp := m + e + (maxCoeff2 A).size + (maxCoeff2 B).size + c.natAbs.size + D.natAbs.size + K.natAbs.size + 1
    ∃ pw : PellWitnessData f,
      pw.D = D ∧
      pw.lam.natAbs ≤ K.natAbs ∧
      pw.M.natAbs ≤ c.natAbs * K.natAbs ^ e ∧
      pw.m = m ∧
      pw.hDeg ≤ 4 * (f.totalDegree * max 1 m) ∧
      pw.hpDeg ≤ 4 * m ∧
      pw.rDeg ≤ 3 * m ∧
      pw.dag.dagLen ≤ 4000 * (Lf + Sp + 2) ^ 3 ∧
      pw.width ≤ 64 * (Lf + Sp + 2) ^ 4 ∧
      infinitudeVerifyBits (Smale5.encodeDense f) (true :: encodePellWitness f pw) = true ∧
      feasibilityVerifyBits (Smale5.encodeDense f) (true :: true :: encodePellWitness f pw) = true := by
  intro Lf Sp
  set lam : ℤ := u₀ ^ 2 - D * v₀ ^ 2
  have hlam_dvd : lam ∣ K := hbez u₀ v₀ hcop hdivA hdivB
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [hC, show u₀ ^ 2 - D * v₀ ^ 2 = 0 from h0, zero_pow (by omega), mul_zero] at hC0
    exact hC0 rfl
  have hlam_le : lam.natAbs ≤ K.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hK) (Int.natAbs_dvd_natAbs.mpr hlam_dvd)
  set den : ℤ := c * lam ^ e
  have hden_eq : evalInt C u₀ v₀ = den := hC u₀ v₀
  have hden_ne : den ≠ 0 := hden_eq ▸ hC0
  set M : ℤ := (den.natAbs : ℤ)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hden_ne)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hM_le : M.natAbs ≤ c.natAbs * K.natAbs ^ e := by
    dsimp only [M, den]
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlam_le e)
  set a : ℤ := u₀ % M
  set b : ℤ := v₀ % M
  have hxa : M ∣ (u₀ - a) := ⟨u₀ / M, by dsimp only [a]; linarith [Int.emod_add_mul_ediv u₀ M]⟩
  have hyb : M ∣ (v₀ - b) := ⟨v₀ / M, by dsimp only [b]; linarith [Int.emod_add_mul_ediv v₀ M]⟩
  have hdvd_denM : den ∣ M := by dsimp only [M]; exact Int.dvd_natAbs.mpr dvd_rfl
  have hden_A : den ∣ evalInt A a b := by
    have h1 : den ∣ (evalInt A u₀ v₀ - evalInt A a b) := dvd_trans hdvd_denM (dvd_evalInt_sub A hxa hyb)
    have h2 : den ∣ evalInt A u₀ v₀ := hden_eq ▸ hdivA
    simpa using dvd_sub h2 h1
  have hden_B : den ∣ evalInt B a b := by
    have h1 : den ∣ (evalInt B u₀ v₀ - evalInt B a b) := dvd_trans hdvd_denM (dvd_evalInt_sub B hxa hyb)
    have h2 : den ∣ evalInt B u₀ v₀ := hden_eq ▸ hdivB
    simpa using dvd_sub h2 h1
  obtain ⟨P, hP_deg0, hP_l1, hP_ev⟩ := exists_congruence_lift_div A hden_ne hdvd_denM hden_A
  obtain ⟨Q, hQ_deg0, hQ_l1, hQ_ev⟩ := exists_congruence_lift_div B hden_ne hdvd_denM hden_B
  have hP_deg : P.totalDegree ≤ m := le_trans hP_deg0 hA_deg
  have hQ_deg : Q.totalDegree ≤ m := le_trans hQ_deg0 hB_deg
  obtain ⟨L, hL1, _, hRL_f, hRL_gt1⟩ := exists_pell_period hD hnonsq
  set RL := (initFormRep D).rhoIter L
  have hRL_a : RL.f.a = 1 := by rw [hRL_f]; rfl
  have hunit_raw : RL.u ^ 2 - D * RL.v ^ 2 = 1 := by rw [RL.ha, hRL_a]
  set rU : ℤ := (RL.u.natAbs : ℤ)
  set sV : ℤ := (RL.v.natAbs : ℤ)
  have hunit_eq : rU ^ 2 - D * sV ^ 2 = 1 := by
    dsimp only [rU, sV]; rw [Int.natAbs_sq, Int.natAbs_sq]; exact hunit_raw
  have hv_ne : RL.v ≠ 0 := by
    intro hv0
    rw [hv0] at hunit_raw
    have hu_sq : RL.u ^ 2 = 1 := by
      have : D * (0 : ℤ) ^ 2 = 0 := by simp
      linarith
    have hu_abs : |((RL.u : ℤ) : ℝ)| = 1 := by
      have hsq : ((RL.u : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hu_sq
      rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]
    have hqv : |quadVal D RL.u RL.v| = 1 := by unfold quadVal; rw [hv0]; simp [hu_abs]
    linarith [hRL_gt1]
  have hv_pos : 1 ≤ sV := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hv_ne)
  have hu_pos : 1 ≤ rU := by
    have h1 : 1 ≤ rU ^ 2 := by nlinarith [hunit_eq, hD, hv_pos]
    have h2 : 0 ≤ rU := Int.natCast_nonneg _
    nlinarith
  set S : Set (ℤ × ℤ) := { p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam }
  have hS_inf : S.Infinite := by
    have hMnat : (den.natAbs : ℤ) = M := rfl
    exact pellCongruence_infinite D rU sV lam a b (u₀ / M) (v₀ / M) den.natAbs
      hD hu_pos hv_pos hunit_eq hlam_ne (Int.natAbs_pos.mpr hden_ne) (by
        have h1 : (den.natAbs : ℤ) * (u₀ / M) + a = u₀ := by
          dsimp only [a]; rw [hMnat]; linarith [Int.emod_add_mul_ediv u₀ M]
        have h2 : (den.natAbs : ℤ) * (v₀ / M) + b = v₀ := by
          dsimp only [b]; rw [hMnat]; linarith [Int.emod_add_mul_ediv v₀ M]
        rw [h1, h2])
  set F : IntBivPoly := composeBiv f P Q
  have hF_ev : ∀ z w : ℤ, evalInt F z w = evalInt f (evalInt P z w) (evalInt Q z w) := by
    intro z w
    unfold F composeBiv evalInt
    have hhom : (MvPolynomial.eval ![z, w]).comp (MvPolynomial.aeval ![P, Q]).toRingHom =
        MvPolynomial.eval ![MvPolynomial.eval ![z, w] P, MvPolynomial.eval ![z, w] Q] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun hhom f
  have hF_deg : F.totalDegree ≤ f.totalDegree * max 1 m := by
    have h1 := totalDegree_compose_le f P Q
    have h2 : max 1 (max P.totalDegree Q.totalDegree) ≤ max 1 m := max_le_max le_rfl (max_le hP_deg hQ_deg)
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  obtain ⟨H, F_A0, F_A1, hH_deg0, hH_coeff, _, _, _, _, hF_div⟩ := exists_pseudoDiv_pellPoly D M a b lam F
  have hF_zero_S : ∀ p ∈ S, evalInt F p.1 p.2 = 0 := by
    rintro ⟨z, w⟩ hzw
    have hCzw : evalInt C (M * z + a) (M * w + b) = den := by rw [hC, hzw]
    have hdivAzw : evalInt C (M * z + a) (M * w + b) ∣ evalInt A (M * z + a) (M * w + b) :=
      ⟨evalInt P z w, by rw [hCzw, hP_ev z w]⟩
    have hdivBzw : evalInt C (M * z + a) (M * w + b) ∣ evalInt B (M * z + a) (M * w + b) :=
      ⟨evalInt Q z w, by rw [hCzw, hQ_ev z w]⟩
    have hg0 : evalInt g (evalInt P z w) (evalInt Q z w) = 0 := by
      have h1 := hon (M * z + a) (M * w + b) (hCzw ▸ hden_ne) hdivAzw hdivBzw
      rw [hCzw, ← hP_ev z w, ← hQ_ev z w, Int.mul_ediv_cancel_left _ hden_ne,
        Int.mul_ediv_cancel_left _ hden_ne] at h1
      exact h1
    rw [hF_ev]
    obtain ⟨h, rfl⟩ := hdvd
    unfold evalInt at hg0 ⊢
    rw [map_mul, hg0, zero_mul]
  have hnonsq' : ∀ q : ℤ, q ^ 2 ≠ D := fun q hq => hnonsq ⟨q, by linarith⟩
  have ⟨hFA0, hFA1⟩ := pell_rem_eq_zero_of_infinite hD hnonsq' hM_ne F_A0 F_A1 S hS_inf
    (fun p hp => sub_eq_zero.mpr hp) (fun p hp => by
      have h1 := hF_div p.1 p.2
      rw [hF_zero_S p hp, mul_zero, sub_eq_zero.mpr hp, zero_mul, zero_add] at h1
      exact h1.symm)
  have hdiv_final : ∀ z w : ℤ,
      M ^ (2 * F.totalDegree + 1) * evalInt f (evalInt P z w) (evalInt Q z w) =
        ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * evalInt H z w := by
    intro z w
    have h1 := hF_div z w
    rw [hF_ev, hFA0, hFA1, Polynomial.eval_zero, mul_zero, add_zero, add_zero] at h1
    exact h1
  obtain ⟨z₁, w₁, z₂, w₂, hp₁, hp₂, hneAB⟩ := hnc M a b lam hM_ne hlam_ne hS_inf
  have hnePQ : evalInt P z₁ w₁ ≠ evalInt P z₂ w₂ ∨ evalInt Q z₁ w₁ ≠ evalInt Q z₂ w₂ := by
    rcases hneAB with hA_ne | hB_ne
    · left; intro heq; apply hA_ne; rw [← hP_ev z₁ w₁, ← hP_ev z₂ w₂, heq]
    · right; intro heq; apply hB_ne; rw [← hQ_ev z₁ w₁, ← hQ_ev z₂ w₂, heq]
  obtain ⟨pickQ, scale, hscale_ne, hscale_le, HP, A0, A1, hHP_deg, hHP_c, hA0_deg, hA0_c, hA1_deg, hA1_c, hrem_nc, hrem_eq⟩ :
      ∃ (pickQ : Bool) (scale : ℤ) (_ : scale ≠ 0) (_ : scale.natAbs ≤ M.natAbs ^ (2 * m + 1))
        (HP : IntBivPoly) (A0 A1 : Polynomial ℤ),
        HP.totalDegree ≤ 4 * m ∧
        (∀ e : Fin 2 →₀ ℕ, (HP.coeff e).natAbs ≤
          pellParamScale D M a b lam * (4 * pellParamScale D M a b lam) ^ m * max (maxCoeff2 P) (maxCoeff2 Q)) ∧
        A0.natDegree ≤ 3 * m ∧
        maxCoeff1 A0 ≤ 2 * pellParamScale D M a b lam * (4 * pellParamScale D M a b lam) ^ m * max (maxCoeff2 P) (maxCoeff2 Q) ∧
        A1.natDegree ≤ 3 * m ∧
        maxCoeff1 A1 ≤ (4 * pellParamScale D M a b lam) ^ m * max (maxCoeff2 P) (maxCoeff2 Q) ∧
        (1 ≤ A0.natDegree ∨ A1 ≠ 0) ∧
        ∀ z w : ℤ,
          scale * evalInt (if pickQ then Q else P) z w =
            ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * evalInt HP z w +
              A0.eval w + (M * z + a) * A1.eval w := by
    have hps1 : 1 ≤ 4 * pellParamScale D M a b lam := by
      have h1 : 1 ≤ pellParamScale D M a b lam := by
        unfold pellParamScale; dsimp only
        have hs : 1 ≤ max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs)))) := le_max_left _ _
        have hpow : 1 ≤ (max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))) ^ 3 := Nat.one_le_pow 3 _ hs
        omega
      omega
    have hM1 : 1 ≤ M.natAbs := Int.natAbs_pos.mpr hM_ne
    rcases hnePQ with hP_ne | hQ_ne
    · obtain ⟨HP, A0, A1, hHPd, hHPc, hA0d, hA0c, hA1d, hA1c, hrem⟩ := exists_pseudoDiv_pellPoly D M a b lam P
      have hnc' := pell_rem_nonconst_of_nonconst hM_ne P.totalDegree P HP A0 A1 hrem z₁ w₁ z₂ w₂
        (sub_eq_zero.mpr hp₁) (sub_eq_zero.mpr hp₂) hP_ne
      refine ⟨false, M ^ (2 * P.totalDegree + 1), pow_ne_zero _ hM_ne, ?_, HP, A0, A1,
        le_trans hHPd (by omega), fun e => le_trans (hHPc e) ?_,
        le_trans hA0d (by omega), le_trans hA0c ?_,
        le_trans hA1d (by omega), le_trans hA1c ?_, hnc', hrem⟩
      · rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right hM1 (by omega)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hps1 hP_deg)) (le_max_left _ _)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hps1 hP_deg)) (le_max_left _ _)
      · exact Nat.mul_le_mul (Nat.pow_le_pow_right hps1 hP_deg) (le_max_left _ _)
    · obtain ⟨HP, A0, A1, hHPd, hHPc, hA0d, hA0c, hA1d, hA1c, hrem⟩ := exists_pseudoDiv_pellPoly D M a b lam Q
      have hnc' := pell_rem_nonconst_of_nonconst hM_ne Q.totalDegree Q HP A0 A1 hrem z₁ w₁ z₂ w₂
        (sub_eq_zero.mpr hp₁) (sub_eq_zero.mpr hp₂) hQ_ne
      refine ⟨true, M ^ (2 * Q.totalDegree + 1), pow_ne_zero _ hM_ne, ?_, HP, A0, A1,
        le_trans hHPd (by omega), fun e => le_trans (hHPc e) ?_,
        le_trans hA0d (by omega), le_trans hA0c ?_,
        le_trans hA1d (by omega), le_trans hA1c ?_, hnc', hrem⟩
      · rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right hM1 (by omega)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hps1 hQ_deg)) (le_max_right _ _)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hps1 hQ_deg)) (le_max_right _ _)
      · exact Nat.mul_le_mul (Nat.pow_le_pow_right hps1 hQ_deg) (le_max_right _ _)
  set qN : ℕ := Nat.sqrt D.toNat
  set q : ℤ := (qN : ℤ)
  have hD_nat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (le_of_lt hD)
  have hq_le : q ^ 2 ≤ D := by
    have h1 : qN * qN ≤ D.toNat := Nat.sqrt_le D.toNat
    have h2 : ((qN * qN : ℕ) : ℤ) ≤ (D.toNat : ℤ) := Int.ofNat_le.mpr h1
    rw [hD_nat, Nat.cast_mul] at h2
    simpa [q, sq] using h2
  have hq_lo : q ^ 2 < D := lt_of_le_of_ne hq_le (hnonsq' q)
  have hq_hi : D < (q + 1) ^ 2 := by
    have h1 : D.toNat < (qN + 1) * (qN + 1) := Nat.lt_succ_sqrt D.toNat
    have h2 : (D.toNat : ℤ) < (((qN + 1) * (qN + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr h1
    rw [hD_nat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2
    simpa [q, sq] using h2
  have ha_le_M : a.natAbs ≤ M.natAbs := Int.ofNat_le.mp (by
    have h1 : 0 ≤ a := Int.emod_nonneg u₀ hM_ne
    have h2 : a < M := Int.emod_lt_of_pos u₀ hM_pos
    rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg (le_of_lt hM_pos)]; exact le_of_lt h2)
  have hb_le_M : b.natAbs ≤ M.natAbs := Int.ofNat_le.mp (by
    have h1 : 0 ≤ b := Int.emod_nonneg v₀ hM_ne
    have h2 : b < M := Int.emod_lt_of_pos v₀ hM_pos
    rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg (le_of_lt hM_pos)]; exact le_of_lt h2)
  have hq_le_D : q.natAbs ≤ D.natAbs := by
    have h1 : qN ≤ D.toNat := Nat.sqrt_le_self D.toNat
    have h2 : D.toNat = D.natAbs := by omega
    dsimp only [q]; rw [Int.natAbs_natCast]; omega
  obtain ⟨hM_sz2, hL_le, hD_sz, hq_sz, hM_sz, ha_sz, hb_sz, hlam_sz,
      hc_sz, hsc_sz, hmcP_sz, hmcQ_sz, hH_sz, hHP_sz, hA0_sz, hA1_sz⟩ :=
    realQuad_scalar_bounds
      (N := Lf + Sp + 2) (by dsimp only [Lf, Sp]; omega)
      (totalDegree_le_encodeDense_length f) (maxCoeff2_size_le_encodeDense_length f)
      (l1Norm_le_mul_maxCoeff2 A) (l1Norm_le_mul_maxCoeff2 B) (l1Norm_le_mul_maxCoeff2 f)
      (maxCoeff2_le_l1Norm P) (maxCoeff2_le_l1Norm Q) (maxCoeff2_le_l1Norm F)
      hA_deg hB_deg hF_deg hlam_le hM_le ha_le_M hb_le_M hq_le_D hscale_le
      hP_l1 hQ_l1 (l1Norm_compose_le f P Q) (rfl : pellParamScale D M a b lam = _)
  have hB1 : 1 ≤ 64 * (Lf + Sp + 2) ^ 4 := by
    have h1 : 1 ≤ (Lf + Sp + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hP_w : poly2BitWidth m P ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly2BitWidth_le_of_bound _ _ _ hB1 fun i j _ =>
      le_trans (Nat.size_le_size (natAbs_coeff_le_maxCoeff2 P _)) hmcP_sz
  have hQ_w : poly2BitWidth m Q ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly2BitWidth_le_of_bound _ _ _ hB1 fun i j _ =>
      le_trans (Nat.size_le_size (natAbs_coeff_le_maxCoeff2 Q _)) hmcQ_sz
  have hH_w : poly2BitWidth (4 * (f.totalDegree * max 1 m)) H ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly2BitWidth_le_of_bound _ _ _ hB1 fun i j _ =>
      le_trans (Nat.size_le_size (hH_coeff _)) hH_sz
  have hHP_w : poly2BitWidth (4 * m) HP ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly2BitWidth_le_of_bound _ _ _ hB1 fun i j _ =>
      le_trans (Nat.size_le_size (hHP_c _)) hHP_sz
  have hA0_w : poly1BitWidth (3 * m) A0 ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly1BitWidth_le_of_bound _ _ _ hB1 fun k _ =>
      le_trans (Nat.size_le_size (le_trans (natAbs_coeff_le_maxCoeff1 A0 k) hA0_c)) hA0_sz
  have hA1_w : poly1BitWidth (3 * m) A1 ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    poly1BitWidth_le_of_bound _ _ _ hB1 fun k _ =>
      le_trans (Nat.size_le_size (le_trans (natAbs_coeff_le_maxCoeff1 A1 k) hA1_c)) hA1_sz
  obtain ⟨dag, hdag_len, hdag_w⟩ := exists_lagariasDagData_of_sol hD hnonsq (by omega : 1 ≤ M) hlam_ne rfl hxa hyb
  have ⟨hdag_len_bd, hdag_w_bd⟩ := lagarias_dag_poly_bounds_raw hD hM_pos (by omega)
    (by dsimp only [Lf, Sp]; omega) hM_sz2 ha_le_M hb_le_M
    (le_trans (Nat.size_le_size hlam_le) (by dsimp only [Lf, Sp]; omega)) hdag_len hdag_w
  let pw : PellWitnessData f := {
    D := D, q := q, M := M, a := a, b := b, lam := lam
    hD_pos := hD, hq_lo := hq_lo, hq_hi := hq_hi, hM_pos := hM_pos, hlam_ne := hlam_ne
    m := m, P := P, Q := Q, hP_deg := hP_deg, hQ_deg := hQ_deg
    c := M ^ (2 * F.totalDegree + 1), hc_ne := pow_ne_zero _ hM_ne
    hDeg := 4 * (f.totalDegree * max 1 m), H := H, hH_deg := le_trans hH_deg0 (by omega)
    hdiv := hdiv_final, pickQ := pickQ, scale := scale, hscale_ne := hscale_ne
    hpDeg := 4 * m, HP := HP, hHP_deg := hHP_deg
    rDeg := 3 * m, A0 := A0, A1 := A1, hA0_deg := hA0_deg, hA1_deg := hA1_deg
    hnc := hrem_nc, hrem := hrem_eq, dag := dag
  }
  have hwidth_bd : pw.width ≤ 64 * (Lf + Sp + 2) ^ 4 :=
    pellWitness_width_le pw (64 * (Lf + Sp + 2) ^ 4) hL_le hD_sz hq_sz hM_sz
      ha_sz hb_sz hlam_sz hc_sz hsc_sz hP_w hQ_w hH_w hHP_w hA0_w hA1_w hdag_w_bd
  have hacc := pellConicVerifyBits_encodePellWitness f pw
  exact ⟨pw, rfl, hlam_le, hM_le, rfl, le_rfl, le_rfl, le_rfl, hdag_len_bd, hwidth_bd, hacc, hacc⟩

end Smale5
