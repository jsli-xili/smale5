/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Evaluation
import Smale5.Geometry.AdjointRationalExistence

/-! # Effective adjoint conic with a rational starting point
Adapted from AdjointToCanonicalParam, AdjointStep34Auto and AdjointRationalExistence.
Retain the actual birational triple, before conversion to integer certificates.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

private abbrev QbarA := AlgebraicNumbers
private abbrev QbarS := AlgebraicNumbers
private abbrev QbarR := AlgebraicNumbers
private abbrev QbarFunR := RatFunc QbarR

theorem forms_of_inverse
    {g : IntBivPoly} {d m H : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (_hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (_hm : 1 ≤ m)
    {P₀ P₁ P₂ R_Q ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hC_dehomog :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ₂ U V W) ≠ 0)
    (hAH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₀ U V W) ≤ H)
    (hBH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₁ U V W) ≤ H)
    (hCH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₂ U V W) ≤ H)
    (hpoly :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 (homogBiv g d) (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0) :
    let H' := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H
    ∃ (N' : ℕ) (_ : Forms g N' H'), 1 ≤ N' ∧ N' ≤ 2 * m := by
  have hnonconst := nonconst_of_adjoint_birational_inverse hg hdegX hdegY hd.le hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog
  have hbirat := birational_of_adjoint_birational_inverse hg hdegX hdegY hd.le hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog hpoly
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  dsimp only at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  rw [hcp] at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  dsimp only at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hA_hom : (pullback3 ψ₀ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₀ hUVW.1 hUVW.2.1 hUVW.2.2
  have hB_hom : (pullback3 ψ₁ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₁ hUVW.1 hUVW.2.1 hUVW.2.2
  have hC_hom : (pullback3 ψ₂ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₂ hUVW.1 hUVW.2.1 hUVW.2.2
  have hc : pullback3 ψ₂ U V W ≠ 0 :=
    mt (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hC_hom).mpr hC_dehomog
  obtain ⟨j,G,A',B',C',hj,hjm,_,hG,ha,hb,hc',hc0,hA,hB,hC,h1,h2,h3,hfree,hx,hy,_⟩ :=
    remove_basepoints_homog hA_hom hB_hom hC_hom hc hAH hBH hCH hnonconst
  have hpol := (onCurve_of_remove_basepoints hd.le hG hA hB hC hpoly).1
  rw [← hd] at hpol
  have hheight : (2 * m + 1)^2 * (2*(2*m)+2)^(2*(2*m))*H =
      (2 * m + 1)^2 * (4*m+2)^(4*m)*H := by rw [show 2*(2*m) = 4*m by ring]
  rw [hheight] at h1 h2 h3
  refine ⟨j,⟨A',B',C',hj,ha,hb,hc',mt (dehomog_eq_zero_iff_eq_zero_of_isHomogeneous hc').mp hc0,
    h1,h2,h3,hfree,hpol,?_⟩,hj,hjm⟩
  rw [hx,hy]
  exact hbirat

theorem forms_of_conic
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
    (hP_pt : (ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂) ≠ (0, 0, 0))
    (hrat_Q : ∃ (q : Fin 6 → ℚ) (RQ : MvPolynomial (Fin 3) ℚ),
      q ≠ 0 ∧ RQ.IsHomogeneous (2 * k - d) ∧
      let fQ : IntTernPoly →+* MvPolynomial (Fin 3) ℚ := MvPolynomial.map (Int.castRingHom ℚ)
      MvPolynomial.C (q 0) * (fQ P₀ * fQ P₀) +
      MvPolynomial.C (q 1) * (fQ P₀ * fQ P₁) +
      MvPolynomial.C (q 2) * (fQ P₁ * fQ P₁) +
      MvPolynomial.C (q 3) * (fQ P₀ * fQ P₂) +
      MvPolynomial.C (q 4) * (fQ P₁ * fQ P₂) +
      MvPolynomial.C (q 5) * (fQ P₂ * fQ P₂) = fQ (homogBiv g d) * RQ)
    (hrat_inv : ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
      ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
      R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval
        ![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂]
        ψ₂Q ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₀Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 0 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₀Q ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₁Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 1 =
        (homogBiv g d).map (Int.castRingHom ℚ) * R₁Q) :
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
  dsimp only
  have hd_le : g.totalDegree ≤ d := hd.le
  have hg_ne : g ≠ 0 := by
    intro h0; subst h0; simp at hdegX
  have hF_ne : homogBiv g d ≠ 0 := homogBiv_ne_zero hg_ne
  have hF_hom : (homogBiv g d).IsHomogeneous d := isHomogeneous_homogBiv hd_le
  have hFH : maxCoeff3 (homogBiv g d) ≤ HF := le_trans (maxCoeff3_homogBiv_le g d) hHF
  -- 1. Linear independence modulo `g` over `Qbar` from `k < d` and `hli_rat`.
  have hli_mod : ∀ c₀ c₁ c₂ : QbarS,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarS) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarS)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 :=
    linIndep_mod_g_of_linIndep_rat_lt_deg (g := g) (P := ![P₀, P₁, P₂]) (k := k)
      (by omega) (fun i => by fin_cases i <;> assumption) hli_rat
  -- 2. Effective Step 3 conic implicitization.
  obtain ⟨a, b, c, d', e, f, R_Q, hQ_ne, _, hQ_rel, hQ_eval, ha, hb, hc, hd', he, hf⟩ :=
    effective_conic_implicitization (homogBiv g d) P₀ P₁ P₂ hF_ne hF_hom hFH
      hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ h2k hrat_Q
  -- 3. Effective Step 3b birational inverse.
  let q₀ : Fin 3 → ℚ :=
    ![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂]
  obtain ⟨ψ₀, ψ₁, ψ₂, R₀, R₁, hψ₀, hψ₁, hψ₂, _, _, hq₀_ne, hinv0, hinv1, _, hψ₀H, hψ₁H, hψ₂H⟩ :=
    effective_birational_inverse (homogBiv g d) P₀ P₁ P₂ d k m HF HP
      hF_hom hFH hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hdeg_inv q₀ hrat_inv
  have hF_pt := ev3_homog hd_le hg0
  have hp₀_zero : ternaryQuadR (a : ℚ) b c d' e f
      (ev3 x₀ y₀ P₀,ev3 x₀ y₀ P₁,ev3 x₀ y₀ P₂) = 0 := by
    have hh := congrArg (ev3 x₀ y₀) hQ_rel
    have hcast (u : ℤ) : ev3 x₀ y₀ (MvPolynomial.C u) = (u : ℚ) := by simp [ev3]
    simp only [map_add,map_mul,hcast,hF_pt,zero_mul] at hh
    simpa only [ternaryQuadR,pow_two,mul_assoc] using hh
  obtain ⟨p,hp_ne,_,hp_zero,hp_sup⟩ :=
    primitive_small a b c d' e f hP_pt hp₀_zero
  -- 5. Height bounds on `conicProjectPoly` and `pullback3 ψᵢ U V W`.
  set N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
  set H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
  have hH_Q_pos : 1 ≤ H_Q := Nat.pow_pos (Nat.mul_pos (by omega) (le_max_left 1 _))
  have hqh : quadFormHeight a b c d' e f ≤ H_Q := by
    unfold quadFormHeight
    omega
  have hp_sup' : tripleSup p ≤ (5 * H_Q + 1) ^ 2 :=
    le_trans hp_sup (Nat.pow_le_pow_left (by omega) 2)
  set P_cas : ℕ := (5 * H_Q + 1) ^ 2
  have hP_cas_pos : 1 ≤ P_cas := Nat.pow_pos (by omega)
  have hp1 : p.1.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp2 : p.2.1.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  have hp3 : p.2.2.natAbs ≤ P_cas := le_trans (by unfold tripleSup; omega) hp_sup'
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  have hwh := conicDirectionBasis_height p
  rw [hdir] at hwh
  rcases hwh with ⟨hw11, hw12, hw13, hw21, hw22, hw23⟩
  have hproj := maxCoeff2_conicProjectPoly_le a b c d' e f p w₁ w₂ H_Q P_cas 1
    ha hb hc hd' he hf hp1 hp2 hp3 hw11 hw12 hw13 hw21 hw22 hw23
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hcp] at hproj
  dsimp only at hproj
  simp only [one_pow, mul_one] at hproj
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  set H_proj : ℕ := 72 * H_Q * P_cas
  have hH_proj_pos : 1 ≤ H_proj := by
    dsimp only [H_proj]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hH_Q_pos) hP_cas_pos
  have hUdeg : U.totalDegree ≤ 2 := hUVW.1.totalDegree_le
  have hVdeg : V.totalDegree ≤ 2 := hUVW.2.1.totalDegree_le
  have hWdeg : W.totalDegree ≤ 2 := hUVW.2.2.totalDegree_le
  have hAH : maxCoeff2 (pullback3 ψ₀ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₀ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₀.totalDegree_le hψ₀H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  have hBH : maxCoeff2 (pullback3 ψ₁ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₁ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₁.totalDegree_le hψ₁H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  have hCH : maxCoeff2 (pullback3 ψ₂ U V W) ≤
      (m + 1) ^ 3 * (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card) *
        (9 * H_proj) ^ m := by
    have h := maxCoeff2_pullback3_le ψ₂ U V W m 2
      ((3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card).factorial *
        (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^
          (3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card))
      H_proj hψ₂.totalDegree_le hψ₂H hUdeg hVdeg hWdeg hproj.1 hproj.2.1 hproj.2.2 hH_proj_pos
    simpa [mul_assoc] using h
  -- 6. Automatic `dehomog C ≠ 0` and `pullback3 F A B C = 0`.
  have hC_dehomog := rat_pullback_ne_zero hg hd_le hψ₂ hQ_ne hQ_rel hli_mod
    hp_ne hp_zero hg0 hq₀_ne
  have hpoly := pullback3_homogBiv_eq_zero_of_step3_step3b hg hdegY hd_le hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero
  -- 7. Invoke `forms_of_inverse`.
  exact forms_of_inverse hg hdegX hdegY hnh hd hm hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hAH)
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hBH)
    (by rw [hdir]; dsimp only; rw [hcp]; simpa [mul_assoc] using hCH)
    hpoly

theorem forms_of_linear_recovery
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
    (hP_pt : (ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂) ≠ (0, 0, 0))
    {A B C : Polynomial QbarR}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR A /
        algebraMap (Polynomial QbarR) QbarFunR C) ∨
      Transcendental QbarR (algebraMap (Polynomial QbarR) QbarFunR B /
        algebraMap (Polynomial QbarR) QbarFunR C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C]
      (toAlgClosure g) = 0)
    {lam : QbarFunR} {q₀ q₁ q₂ : Polynomial QbarR}
    (hq₀_deg : q₀.natDegree ≤ 2) (hq₁_deg : q₁.natDegree ≤ 2) (hq₂_deg : q₂.natDegree ≤ 2)
    (hP₀_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₀.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₀)
    (hP₁_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₁.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₁)
    (hP₂_ev : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C,
        algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C, 1]
      (P₂.map (Int.castRingHom QbarR)) = lam * algebraMap (Polynomial QbarR) QbarFunR q₂)
    {L₁ L₂ : MvPolynomial (Fin 3) QbarR}
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    (hL₂_ne :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₂ ≠ 0)
    (hrec :
      let x := algebraMap (Polynomial QbarR) QbarFunR A / algebraMap (Polynomial QbarR) QbarFunR C
      let y := algebraMap (Polynomial QbarR) QbarFunR B / algebraMap (Polynomial QbarR) QbarFunR C
      let p₀ := MvPolynomial.aeval ![x, y, 1] (P₀.map (Int.castRingHom QbarR))
      let p₁ := MvPolynomial.aeval ![x, y, 1] (P₁.map (Int.castRingHom QbarR))
      let p₂ := MvPolynomial.aeval ![x, y, 1] (P₂.map (Int.castRingHom QbarR))
      MvPolynomial.aeval ![p₀, p₁, p₂] L₁ / MvPolynomial.aeval ![p₀, p₁, p₂] L₂ =
        algebraMap (Polynomial QbarR) QbarFunR Polynomial.X)
    (hq₀_ne : MvPolynomial.eval
      (fun i => (algebraMap ℚ QbarR)
        (![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂] i))
      (homogEvalLinear C m L₁ L₂) ≠ 0) :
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
  have hrat_Q := exists_rat_conic_rel_of_deg_le_two hg hdegX hdegY hd h2k
    hP₀_hom hP₁_hom hP₂_hom htrans hon hq₀_deg hq₁_deg hq₂_deg hP₀_ev hP₁_ev hP₂_ev
  have hrat_inv := exists_rat_birational_inverse_of_linear_recovery hg hdegX hdegY hd hdeg_inv
    hP₀_hom hP₁_hom hP₂_hom hA_deg hB_deg hC_deg hC_ne htrans hon hL₁ hL₂ hL₂_ne hrec
    ![ev3 x₀ y₀ P₀, ev3 x₀ y₀ P₁, ev3 x₀ y₀ P₂] hq₀_ne
  exact forms_of_conic hg hdegX hdegY hnh hd hHF
    hk_lt h2k hm hdeg_inv hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ hli_rat hg0 hP_pt
    hrat_Q hrat_inv

end Smale5.Paper
