/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Lemma4
import Smale5.Parametrization.ParamSectionPreimage
import Smale5.Parametrization.ExactParamDegree

/-! # A finite lift for an arbitrary smooth rational point
Adapted from RatFuncParamDegree. The degree drops to the total degree
by the exact-degree bound. No height of the chosen point enters it.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

private abbrev QbarP := AlgebraicNumbers
private abbrev QbarFunP := RatFunc AlgebraicNumbers
private noncomputable abbrev rfX : QbarFunP :=
  algebraMap (Polynomial QbarP) QbarFunP Polynomial.X

private noncomputable def swapIntBivP (g : IntBivPoly) : IntBivPoly :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) g

private noncomputable def swapEquivQbarP :
    MvPolynomial (Fin 2) QbarP ≃ₐ[QbarP] MvPolynomial (Fin 2) QbarP :=
  MvPolynomial.renameEquiv QbarP (Equiv.swap (0 : Fin 2) 1)

private lemma degreeOf_swapEquivQbarP_zero (f : MvPolynomial (Fin 2) QbarP) :
    (swapEquivQbarP f).degreeOf 0 = f.degreeOf 1 := by
  unfold swapEquivQbarP
  rw [MvPolynomial.renameEquiv_apply]
  simpa using MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 1 (p := f)

private lemma degreeOf_swapEquivQbarP_one (f : MvPolynomial (Fin 2) QbarP) :
    (swapEquivQbarP f).degreeOf 1 = f.degreeOf 0 := by
  unfold swapEquivQbarP
  rw [MvPolynomial.renameEquiv_apply]
  simpa using MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective 0 (p := f)


theorem rat_eval_cast (g : IntBivPoly) (x y : ℚ) :
    MvPolynomial.eval ![(x : AlgebraicNumbers), (y : AlgebraicNumbers)] (toAlgClosure g) =
      algebraMap ℚ AlgebraicNumbers (MvPolynomial.eval ![x,y] (toQ g)) := by
  unfold toAlgClosure toQ
  rw [MvPolynomial.eval_map,MvPolynomial.eval_map,MvPolynomial.hom_eval₂]
  have hc : (algebraMap ℚ AlgebraicNumbers).comp (Int.castRingHom ℚ) =
      Int.castRingHom AlgebraicNumbers := by ext; simp
  rw [hc]
  congr 1
  ext i; fin_cases i <;> simp

theorem rat_deriv_cast (g : IntBivPoly) (x y : ℚ) (i : Fin 2) :
    MvPolynomial.eval ![(x : AlgebraicNumbers), (y : AlgebraicNumbers)]
        (MvPolynomial.pderiv i (toAlgClosure g)) =
      algebraMap ℚ AlgebraicNumbers (MvPolynomial.eval ![x,y] (MvPolynomial.pderiv i (toQ g))) := by
  unfold toAlgClosure toQ
  rw [MvPolynomial.pderiv_map,MvPolynomial.pderiv_map]
  exact rat_eval_cast _ x y

theorem smooth_rat_lift
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g)
    {x₀ y₀ : ℚ} (hns : SmoothRat g x₀ y₀) :
    ∃ (m : ℕ) (A B C : Polynomial QbarP) (t₀ : QbarP),
      1 ≤ m ∧ m ≤ g.totalDegree ∧
      A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ C.natDegree = m ∧
      C ≠ 0 ∧
      (∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      (Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C)) ∧
      IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
          Set QbarFunP) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
        (toAlgClosure g) = 0 ∧
      C.eval t₀ ≠ 0 ∧
      A.eval t₀ / C.eval t₀ = (x₀ : QbarP) ∧
      B.eval t₀ / C.eval t₀ = (y₀ : QbarP) := by
  classical
  obtain ⟨A₀, B₀, C₀, hm_pos, _hm_le, hC₀_ne, hbp₀, hx₀_tr, hy₀_tr, hadj₀, hon₀⟩ :=
    nonhyperbolic_exists_coprime_poly_param hg hdegX hdegY hnh
  set m : ℕ := max A₀.natDegree (max B₀.natDegree C₀.natDegree)
  have hA₀_deg : A₀.natDegree ≤ m := le_max_left _ _
  have hB₀_deg : B₀.natDegree ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₀_deg : C₀.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Pick `c ∈ QbarP` such that `C₀(c) ≠ 0`, `A₀(c) ≠ x₀ * C₀(c)`, and `B₀(c) ≠ y₀ * C₀(c)`.
  have hAC_ne : A₀ - Polynomial.C (x₀ : QbarP) * C₀ ≠ 0 := by
    intro h0
    have hsub : A₀ = Polynomial.C (x₀ : QbarP) * C₀ := sub_eq_zero.mp h0
    have hx_const : algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀ =
        algebraMap QbarP QbarFunP (x₀ : QbarP) := by
      rw [hsub, map_mul]
      have hC_rf_ne : algebraMap (Polynomial QbarP) QbarFunP C₀ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC₀_ne
      rw [mul_div_cancel_right₀ _ hC_rf_ne]
      exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP _).symm
    exact hx₀_tr ⟨Polynomial.X - Polynomial.C (x₀ : QbarP), Polynomial.X_sub_C_ne_zero _,
      by simp [hx_const]⟩
  have hBC_ne : B₀ - Polynomial.C (y₀ : QbarP) * C₀ ≠ 0 := by
    intro h0
    have hsub : B₀ = Polynomial.C (y₀ : QbarP) * C₀ := sub_eq_zero.mp h0
    have hy_const : algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀ =
        algebraMap QbarP QbarFunP (y₀ : QbarP) := by
      rw [hsub, map_mul]
      have hC_rf_ne : algebraMap (Polynomial QbarP) QbarFunP C₀ ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC₀_ne
      rw [mul_div_cancel_right₀ _ hC_rf_ne]
      exact (IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP _).symm
    exact hy₀_tr ⟨Polynomial.X - Polynomial.C (y₀ : QbarP), Polynomial.X_sub_C_ne_zero _,
      by simp [hy_const]⟩
  let P_avoid : Polynomial QbarP :=
    C₀ * (A₀ - Polynomial.C (x₀ : QbarP) * C₀) * (B₀ - Polynomial.C (y₀ : QbarP) * C₀)
  have hP_avoid_ne : P_avoid ≠ 0 := mul_ne_zero (mul_ne_zero hC₀_ne hAC_ne) hBC_ne
  obtain ⟨c, hc_ne⟩ : ∃ c : QbarP, P_avoid.eval c ≠ 0 := by
    by_contra hall; push Not at hall
    -- Since `QbarP` is infinite, a nonzero polynomial cannot vanish everywhere.
    have hinf : Set.Infinite (Set.univ : Set QbarP) := Set.infinite_univ
    have hsub : (Set.univ : Set QbarP) ⊆ (P_avoid.roots.toFinset : Set QbarP) := by
      intro a _
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_avoid_ne,
        Polynomial.IsRoot]
      exact hall a
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  simp only [P_avoid, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C] at hc_ne
  have hCc_ne : C₀.eval c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc_ne)
  have hACc_ne : A₀.eval c ≠ (x₀ : QbarP) * C₀.eval c :=
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hc_ne))
  have hBCc_ne : B₀.eval c ≠ (y₀ : QbarP) * C₀.eval c :=
    sub_ne_zero.mp (right_ne_zero_of_mul hc_ne)
  -- Apply the degree-`m` Möbius shift at `c`.
  let A := mobiusShiftPoly A₀ m c
  let B := mobiusShiftPoly B₀ m c
  let C := mobiusShiftPoly C₀ m c
  have hA_deg : A.natDegree ≤ m := natDegree_mobiusShiftPoly_le A₀ m c
  have hB_deg : B.natDegree ≤ m := natDegree_mobiusShiftPoly_le B₀ m c
  have hC_deg : C.natDegree ≤ m := natDegree_mobiusShiftPoly_le C₀ m c
  have hC_coeff_m : C.coeff m = C₀.eval c := coeff_m_mobiusShiftPoly hC₀_deg c
  have hA_coeff_m : A.coeff m = A₀.eval c := coeff_m_mobiusShiftPoly hA₀_deg c
  have hB_coeff_m : B.coeff m = B₀.eval c := coeff_m_mobiusShiftPoly hB₀_deg c
  have hC_ne : C ≠ 0 := fun h0 => hCc_ne (by rw [← hC_coeff_m, h0, Polynomial.coeff_zero])
  have hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0) := by
    intro t ⟨hAt, hBt, hCt⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [eval_mobiusShiftPoly_zero] at hAt hBt hCt
      -- Since `m = max A₀.natDegree (max B₀.natDegree C₀.natDegree)` and `m ≥ 1`,
      -- one of `A₀, B₀, C₀` has `natDegree = m`, hence nonzero `m`-th coefficient.
      rcases le_or_gt A₀.natDegree (max B₀.natDegree C₀.natDegree) with h1 | h1
      · rcases le_or_gt B₀.natDegree C₀.natDegree with h2 | h2
        · have hmC : C₀.natDegree = m := by dsimp only [m]; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hC₀_ne (by rw [Polynomial.leadingCoeff, hmC]; exact hCt)
        · have hmB : B₀.natDegree = m := by dsimp only [m]; omega
          have hB₀_ne : B₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmB; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hB₀_ne (by rw [Polynomial.leadingCoeff, hmB]; exact hBt)
      · have hmA : A₀.natDegree = m := by dsimp only [m]; omega
        have hA₀_ne : A₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmA; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hA₀_ne (by rw [Polynomial.leadingCoeff, hmA]; exact hAt)
    · rw [eval_mobiusShiftPoly_of_ne_zero hA₀_deg c t ht0] at hAt
      rw [eval_mobiusShiftPoly_of_ne_zero hB₀_deg c t ht0] at hBt
      rw [eval_mobiusShiftPoly_of_ne_zero hC₀_deg c t ht0] at hCt
      have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
      exact hbp₀ (c + t⁻¹) ⟨(mul_eq_zero.mp hAt).resolve_left htm,
        (mul_eq_zero.mp hBt).resolve_left htm, (mul_eq_zero.mp hCt).resolve_left htm⟩
  -- Express `(A/C, B/C) = (σ(A₀/C₀), σ(B₀/C₀))` via `σ = mobiusShiftAlgEquiv c`.
  let σ := mobiusShiftAlgEquiv c
  have hX_rf_ne : rfX ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr Polynomial.X_ne_zero
  have hx_σ : algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀) := by
    rw [algebraMap_mobiusShiftPoly hA₀_deg c, algebraMap_mobiusShiftPoly hC₀_deg c,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
  have hy_σ : algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀) := by
    rw [algebraMap_mobiusShiftPoly hB₀_deg c, algebraMap_mobiusShiftPoly hC₀_deg c,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
  have htr_σ : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) := by
    rw [hx_σ]
    intro ⟨q, hq0, hqev⟩
    apply hx₀_tr
    refine ⟨q, hq0, ?_⟩
    apply σ.injective
    rw [map_zero, ← hqev]
    exact (Polynomial.aeval_algHom_apply σ.toAlgHom _ q).symm
  have hadj_σ : IntermediateField.adjoin QbarP
      ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
        Set QbarFunP) = ⊤ := by
    rw [hx_σ, hy_σ, eq_top_iff]
    intro z _
    set K_new := IntermediateField.adjoin QbarP
      ({σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀),
        σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀)} :
        Set QbarFunP)
    let K_pre : IntermediateField QbarP QbarFunP :=
      { carrier := {w | σ w ∈ K_new}
        add_mem' := fun ha hb => by change σ (_ + _) ∈ K_new; rw [map_add]; exact K_new.add_mem ha hb
        zero_mem' := by change σ 0 ∈ K_new; rw [map_zero]; exact K_new.zero_mem
        mul_mem' := fun ha hb => by change σ (_ * _) ∈ K_new; rw [map_mul]; exact K_new.mul_mem ha hb
        one_mem' := by change σ 1 ∈ K_new; rw [map_one]; exact K_new.one_mem
        inv_mem' := fun _ ha => by show σ (_⁻¹) ∈ K_new; rw [map_inv₀]; exact K_new.inv_mem ha
        algebraMap_mem' := fun a => by
          show σ (algebraMap QbarP QbarFunP a) ∈ K_new
          rw [AlgEquiv.commutes]; exact K_new.algebraMap_mem a }
    have hsub : IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀,
          algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀} :
          Set QbarFunP) ≤ K_pre := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | rfl
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hpre : σ.symm z ∈ K_pre := hsub (by rw [hadj₀]; trivial)
    change σ (σ.symm z) ∈ K_new at hpre
    simpa only [AlgEquiv.apply_symm_apply] using hpre
  have hon_σ : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0 := by
    rw [hx_σ, hy_σ]
    have hcomp : σ.toAlgHom.comp (MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀,
          algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀]) =
        MvPolynomial.aeval
          ![σ (algebraMap (Polynomial QbarP) QbarFunP A₀ / algebraMap (Polynomial QbarP) QbarFunP C₀),
            σ (algebraMap (Polynomial QbarP) QbarFunP B₀ / algebraMap (Polynomial QbarP) QbarFunP C₀)] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    rw [← AlgHom.congr_fun hcomp (toAlgClosure g), AlgHom.comp_apply, hon₀, map_zero]

  have hg0_qbar : MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (toAlgClosure g) = 0 := by
    rw [rat_eval_cast,hns.1,map_zero]
  have hc_top : C.coeff m ≠ 0 := by rwa [hC_coeff_m]
  have hc_eq : C.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hC_deg hc_top
  have hm' : m ≤ g.totalDegree := max_natDegree_le_totalDegree_of_param hg hC₀_ne hbp₀ hadj₀ hon₀
  have hex : ∃ t : QbarP, C.eval t ≠ 0 ∧ A.eval t / C.eval t = (x₀ : QbarP) ∧
      B.eval t / C.eval t = (y₀ : QbarP) := by
    rcases hns.2 with hdX | hdY
    · -- Swap `X ↔ Y`, `A ↔ B`, `x₀ ↔ y₀`.
      let g' := swapIntBivP g
      have hto : toAlgClosure g' = swapEquivQbarP (toAlgClosure g) := by
        unfold toAlgClosure g' swapIntBivP swapEquivQbarP
        rw [MvPolynomial.renameEquiv_apply]
        exact MvPolynomial.map_rename (Int.castRingHom QbarP) (Equiv.swap (0 : Fin 2) 1) g
      have hg' : IsAbsIrreducible g' := by
        unfold IsAbsIrreducible; rw [hto]
        exact (MulEquiv.irreducible_iff swapEquivQbarP.toMulEquiv).mpr hg
      have hdegX' : 1 ≤ g'.degreeOf 0 := by
        rw [← degreeOf_toAlgClosure, hto, degreeOf_swapEquivQbarP_zero, degreeOf_toAlgClosure]
        exact hdegY
      have hdegY' : 1 ≤ g'.degreeOf 1 := by
        rw [← degreeOf_toAlgClosure, hto, degreeOf_swapEquivQbarP_one, degreeOf_toAlgClosure]
        exact hdegX
      have hadj' : IntermediateField.adjoin QbarP
          ({algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
            algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C} :
            Set QbarFunP) = ⊤ := by rw [Set.pair_comm]; exact hadj_σ
      have hon' : MvPolynomial.aeval
          ![algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
            algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C]
          (toAlgClosure g') = 0 := by
        rw [hto]
        have hcomp : (MvPolynomial.aeval
            ![algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C,
              algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C]).comp
              swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval
              ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
                algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon_σ
      have hg0' : MvPolynomial.eval ![(y₀ : QbarP), (x₀ : QbarP)] (toAlgClosure g') = 0 := by
        rw [hto]
        have hcomp : (MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval ![(x₀ : QbarP), (y₀ : QbarP)] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hg0_qbar
      have hdY' : MvPolynomial.eval ![(y₀ : QbarP), (x₀ : QbarP)] (MvPolynomial.pderiv 1 (toAlgClosure g')) ≠ 0 := by
        have hp_sw : MvPolynomial.pderiv 1 (toAlgClosure g') =
            swapEquivQbarP (MvPolynomial.pderiv 0 (toAlgClosure g)) := by
          rw [hto]
          unfold swapEquivQbarP
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.renameEquiv_apply]
          have h := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective
            (0 : Fin 2) (toAlgClosure g)
          simpa [Equiv.swap_apply_left] using h
        rw [hp_sw]
        have hcomp : (MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom =
            MvPolynomial.aeval ![(x₀ : QbarP), (y₀ : QbarP)] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [swapEquivQbarP]
        change ((MvPolynomial.aeval ![(y₀ : QbarP), (x₀ : QbarP)]).comp swapEquivQbarP.toAlgHom) _ ≠ 0
        rw [hcomp]
        change MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)] (MvPolynomial.pderiv 0 (toAlgClosure g)) ≠ 0
        rw [rat_deriv_cast]
        exact (map_ne_zero_iff _ (algebraMap ℚ QbarP).injective).mpr hdX
      have hbp' : ∀ t : QbarP, ¬(B.eval t = 0 ∧ A.eval t = 0 ∧ C.eval t = 0) :=
        fun t ⟨h1, h2, h3⟩ => hbp t ⟨h2, h1, h3⟩
      obtain ⟨t,hc,hb,ha⟩ := exists_finite_preimage_of_nonsingular_dY hg' hdegX' hdegY'
        hB_deg hA_deg hC_deg (Or.inr (Or.inr hc_top)) hC_ne hbp' hadj' hon' hg0' hdY'
        (Or.inr (fun h => hBCc_ne (by rw [← hB_coeff_m,← hC_coeff_m]; exact (div_eq_iff hc_top).mp h)))
      exact ⟨t,hc,ha,hb⟩
    · have hdy : MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)]
          (MvPolynomial.pderiv 1 (toAlgClosure g)) ≠ 0 := by
        rw [rat_deriv_cast]
        exact (map_ne_zero_iff _ (algebraMap ℚ QbarP).injective).mpr hdY
      exact exists_finite_preimage_of_nonsingular_dY hg hdegX hdegY
        hA_deg hB_deg hC_deg (Or.inr (Or.inr hc_top)) hC_ne hbp hadj_σ hon_σ hg0_qbar hdy
        (Or.inr (fun h => hACc_ne (by rw [← hA_coeff_m,← hC_coeff_m]; exact (div_eq_iff hc_top).mp h)))
  obtain ⟨t,h⟩ := hex
  exact ⟨m,A,B,C,t,hm_pos,hm',hA_deg,hB_deg,hc_eq,hC_ne,hbp,htr_σ,hadj_σ,hon_σ,h⟩

end Smale5.Paper
