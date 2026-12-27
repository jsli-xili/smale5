/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Smale5.Parametrization.EffectiveConicImplicit

/-! # A birational inverse with bounded coefficients

An integer kernel calculation gives a basis for Poulakis's adjoint system and the
inverse identities used in Lemma 4.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Matrix

/-! ### 1. Effective Cramer Kernel Extraction and Integer Basis Extraction -/

/-- If a subspace `W ⊊ (Fin m → ℚ)` is proper, there exists a nonzero vector `g : Fin m → ℚ`
orthogonal to every `w ∈ W`. -/
private lemma exists_ne_zero_dotProduct_eq_zero_of_ne_top {m : ℕ}
    {W : Submodule ℚ (Fin m → ℚ)} (hW : W ≠ ⊤) :
    ∃ g : Fin m → ℚ, g ≠ 0 ∧ ∀ w ∈ W, dotProduct g w = 0 := by
  classical
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  have hW'_ne_bot : W' ≠ ⊥ := by
    intro hbot
    apply hW
    rw [← top_le_iff, ← hcompl.sup_eq_top, hbot, sup_bot_eq]
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne_bot
  -- Pick a linear functional `φ : W' →ₗ[ℚ] ℚ` with `φ u ≠ 0`, then extend by 0 on `W`.
  let U : Submodule ℚ W' := Submodule.span ℚ ({⟨u, hu_mem⟩} : Set W')
  obtain ⟨U', hUcompl⟩ := Submodule.exists_isCompl U
  -- Use a linear functional that is nonzero on the specified vector.
  let pW' : (Fin m → ℚ) →ₗ[ℚ] W' := Submodule.projectionOnto W' W hcompl.symm
  let pU : W' →ₗ[ℚ] U := Submodule.projectionOnto U U' hUcompl
  have hu_ne' : (⟨u, hu_mem⟩ : W') ≠ 0 := fun h => hu_ne (congrArg Subtype.val h)
  -- Linear functional `ψ : U →ₗ[ℚ] ℚ` sending `c • ⟨u, hu_mem⟩ ↦ c`.
  let eU : ℚ ≃ₗ[ℚ] U :=
    { toFun := fun c => ⟨c • ⟨u, hu_mem⟩, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      map_add' := fun a b => by ext; simp [add_smul]
      map_smul' := fun a b => by ext; simp [mul_smul]
      invFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
      left_inv := fun c => by
        have hspec := Classical.choose_spec
          (Submodule.mem_span_singleton.mp
            (Submodule.smul_mem U c (Submodule.subset_span (Set.mem_singleton (⟨u, hu_mem⟩ : W')))))
        exact smul_left_injective ℚ hu_ne' hspec
      right_inv := fun x => Subtype.ext (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)) }
  let φ : (Fin m → ℚ) →ₗ[ℚ] ℚ := (eU.symm.toLinearMap.comp pU).comp pW'
  let g : Fin m → ℚ := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ w : Fin m → ℚ, φ w = dotProduct g w := by
    intro w
    have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, g]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hφ_u : φ u = 1 := by
    have hpW' : pW' u = ⟨u, hu_mem⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨u, hu_mem⟩
    have hpU : pU ⟨u, hu_mem⟩ = eU 1 := by
      have hmem : (⟨u, hu_mem⟩ : W') ∈ U := Submodule.subset_span rfl
      have h1 := Submodule.projectionOnto_apply_left hUcompl ⟨⟨u, hu_mem⟩, hmem⟩
      exact h1.trans (Subtype.ext (by simp [eU]))
    simp only [φ, LinearMap.comp_apply, hpW', hpU, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  refine ⟨g, ?_, ?_⟩
  · intro hg0
    have h0 : φ u = 0 := by rw [hφ_eq, hg0]; simp
    linarith
  · intro w hw
    rw [← hφ_eq]
    have hpW' : pW' w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
    simp [φ, hpW']

/-- If a square rational matrix `D : Matrix (Fin m) (Fin m) ℚ` has linearly independent columns,
then `D.det ≠ 0`. -/
private lemma det_ne_zero_of_linearIndependent_cols {m : ℕ}
    (D : Matrix (Fin m) (Fin m) ℚ) (hli : LinearIndependent ℚ (fun b => Dᵀ b)) :
    D.det ≠ 0 := by
  have hinj : Function.Injective D.mulVecLin := by
    intro x y hxy
    have hsub : D *ᵥ (x - y) = 0 := by
      change D.mulVecLin (x - y) = 0
      rw [map_sub, hxy, sub_self]
    have hsum : ∑ b : Fin m, (x - y) b • Dᵀ b = 0 := by
      ext a
      have ha := congr_fun hsub a
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.transpose_apply, mul_comm] using ha
    have hzero := (Fintype.linearIndependent_iff.mp hli) (x - y) hsum
    ext b
    exact sub_eq_zero.mp (hzero b)
  have hsurj : Function.Surjective D.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  let e : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ) := LinearEquiv.ofBijective D.mulVecLin ⟨hinj, hsurj⟩
  let E : Matrix (Fin m) (Fin m) ℚ := LinearMap.toMatrix' e.symm.toLinearMap
  have hDE : D * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change D.mulVecLin (e.symm x) = x
    exact e.apply_symm_apply x
  have hdet_mul : D.det * E.det = 1 := by
    rw [← Matrix.det_mul, hDE, Matrix.det_one]
  intro hdet0
  rw [hdet0, zero_mul] at hdet_mul
  exact zero_ne_one hdet_mul

/-- Effective Cramer kernel extraction avoiding an arbitrary rational linear functional:
if an `M × n` integer matrix `A` with entries bounded by `H` has a rational kernel vector `v`
satisfying `dotProduct c v ≠ 0`, then `A` has an **integer** kernel vector `t` with
`dotProduct c (fun j => (t j : ℚ)) ≠ 0` and `|(t j)| ≤ n! * (max 1 H) ^ n`. -/
theorem cramer_int_kernel_avoiding_functional {M n : ℕ}
    (A : Matrix (Fin M) (Fin n) ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H)
    (c : Fin n → ℚ)
    (hker : ∃ v : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ v = 0 ∧ dotProduct c v ≠ 0) :
    ∃ t : Fin n → ℤ, A *ᵥ t = 0 ∧
      dotProduct c (fun j => (t j : ℚ)) ≠ 0 ∧
      ∀ j : Fin n, (t j).natAbs ≤ n.factorial * (max 1 H) ^ n := by
  classical
  rcases hker with ⟨v, hAv, hcv⟩
  let AQ : Matrix (Fin M) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
  -- Extract a maximal linearly independent subset `S` of the rows of `AQ`.
  let s : Set (Fin n → ℚ) := Set.range AQ
  obtain ⟨S, hS_sub, hS_span, hS_li⟩ := exists_linearIndependent ℚ s
  have hS_fin : S.Finite := (Set.finite_range AQ).subset hS_sub
  let Sf : Finset (Fin n → ℚ) := hS_fin.toFinset
  have hSf_coe : (Sf : Set (Fin n → ℚ)) = S := Set.Finite.coe_toFinset hS_fin
  let r : ℕ := Sf.card
  let e_S : Fin r ≃ Sf := (Fintype.equivFinOfCardEq (Fintype.card_coe Sf)).symm
  -- Lift each row in `Sf` back to a row index of `A`.
  let rowIdx : Fin r → Fin M := fun a =>
    Classical.choose (hS_sub (hSf_coe ▸ Finset.mem_coe.mpr (e_S a).2))
  have hrowIdx : ∀ a : Fin r, AQ (rowIdx a) = (e_S a).1 := fun a =>
    Classical.choose_spec (hS_sub (hSf_coe ▸ Finset.mem_coe.mpr (e_S a).2))
  let B : Matrix (Fin r) (Fin n) ℤ := fun a j => A (rowIdx a) j
  let BQ : Matrix (Fin r) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
  have hBQ_row : ∀ a : Fin r, BQ a = (e_S a).1 := by
    intro a
    ext j
    exact congr_fun (hrowIdx a) j
  -- Augmented `(r + 1) × n` matrix `B'` with `c` appended as the last row.
  let B' : Matrix (Fin (r + 1)) (Fin n) ℚ :=
    fun a j => Fin.lastCases (c j) (fun a' => BQ a' j) a
  have hB'_cast : ∀ a' : Fin r, B' a'.castSucc = BQ a' := by
    intro a'; ext j; simp [B']
  have hB'_last : B' (Fin.last r) = c := by
    ext j; simp [B']
  -- The `r + 1` rows of `B'` are linearly independent over `ℚ`.
  have hB'_row_li : LinearIndependent ℚ (fun a => B' a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : (∑ a' : Fin r, g a'.castSucc • BQ a') + g (Fin.last r) • c = 0 := by
      have h := Fin.sum_univ_castSucc (fun a : Fin (r + 1) => g a • B' a)
      rw [hg] at h
      simpa [hB'_cast, hB'_last] using h.symm
    -- Take dotProduct with `v` to kill the first sum and isolate `g (Fin.last r)`.
    have hlast0 : g (Fin.last r) = 0 := by
      have hdot : dotProduct ((∑ a' : Fin r, g a'.castSucc • BQ a') + g (Fin.last r) • c) v = 0 := by
        rw [hsplit]; simp
      have hsum0 : dotProduct (∑ a' : Fin r, g a'.castSucc • BQ a') v = 0 := by
        rw [sum_dotProduct]
        refine Finset.sum_eq_zero fun a' _ => ?_
        rw [smul_dotProduct]
        have hBa' : dotProduct (BQ a') v = 0 := by
          have : dotProduct (AQ (rowIdx a')) v = (AQ *ᵥ v) (rowIdx a') := rfl
          rw [hBQ_row, ← hrowIdx, this, hAv]; rfl
        rw [hBa', smul_zero]
      rw [add_dotProduct, hsum0, zero_add, smul_dotProduct, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hcv
    -- Now the first sum vanishes, so linear independence of `S` forces `g a'.castSucc = 0`.
    have hfirst : ∑ a' : Fin r, g a'.castSucc • (e_S a').1 = 0 := by
      simpa [hlast0, hBQ_row] using hsplit
    have hS_li_fin : LinearIndependent ℚ (fun a' : Fin r => (e_S a').1) := by
      let e_set : Fin r ≃ S := e_S.trans (Equiv.subtypeEquivRight (fun x => by rw [← hSf_coe, Finset.mem_coe]))
      have heq : (fun a' : Fin r => (e_S a').1) = (fun x : S => (x : Fin n → ℚ)) ∘ e_set := rfl
      rw [heq]
      exact hS_li.comp e_set e_set.injective
    have hcast0 := (Fintype.linearIndependent_iff.mp hS_li_fin) (fun a' => g a'.castSucc) hfirst
    intro a
    refine Fin.lastCases hlast0 (fun a' => hcast0 a') a
  -- Deduce `r + 1 ≤ n`.
  have hr1_le_n : r + 1 ≤ n := by
    have hle := hB'_row_li.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hle
  -- The columns of `B'` span `Fin (r + 1) → ℚ`.
  let T : Set (Fin (r + 1) → ℚ) := Set.range (B'ᵀ)
  have hT_span : Submodule.span ℚ T = ⊤ := by
    by_contra hne
    obtain ⟨g, hg0, hg_orth⟩ := exists_ne_zero_dotProduct_eq_zero_of_ne_top hne
    have hsum : ∑ a : Fin (r + 1), g a • B' a = 0 := by
      ext j
      have hj := hg_orth (B'ᵀ j) (Submodule.subset_span ⟨j, rfl⟩)
      simpa [dotProduct, Finset.sum_apply, Matrix.transpose_apply] using hj
    exact hg0 (funext ((Fintype.linearIndependent_iff.mp hB'_row_li) g hsum))
  -- Extract a basis `C ⊆ T` of `Fin (r + 1) → ℚ` of cardinality `r + 1`.
  obtain ⟨C, hC_sub, hC_span, hC_li⟩ := exists_linearIndependent ℚ T
  have hC_fin : C.Finite := (Set.finite_range (B'ᵀ)).subset hC_sub
  let Cf : Finset (Fin (r + 1) → ℚ) := hC_fin.toFinset
  have hCf_coe : (Cf : Set (Fin (r + 1) → ℚ)) = C := Set.Finite.coe_toFinset hC_fin
  have hCf_card : Cf.card = r + 1 := by
    let _ : Fintype C := hC_fin.fintype
    have h1 : Module.finrank ℚ (Submodule.span ℚ C) = Fintype.card C := by
      have h := finrank_span_eq_card (R := ℚ) hC_li
      rwa [Subtype.range_coe] at h
    have h2 : Submodule.span ℚ C = ⊤ := hC_span.trans hT_span
    rw [h2, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    have h3 : Cf.card = Fintype.card C := by
      rw [← Set.Finite.card_toFinset hC_fin]
    omega
  let e_C : Fin (r + 1) ≃ Cf := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCf_card])).symm
  let σ : Fin (r + 1) → Fin n := fun b =>
    Classical.choose (hC_sub (hCf_coe ▸ Finset.mem_coe.mpr (e_C b).2))
  have hσ_col : ∀ b : Fin (r + 1), B'ᵀ (σ b) = (e_C b).1 := fun b =>
    Classical.choose_spec (hC_sub (hCf_coe ▸ Finset.mem_coe.mpr (e_C b).2))
  have hσ_inj : Function.Injective σ := by
    intro b₁ b₂ hEq
    have hcol : (e_C b₁).1 = (e_C b₂).1 := by rw [← hσ_col b₁, ← hσ_col b₂, hEq]
    exact e_C.injective (Subtype.ext hcol)
  -- Square nonsingular `(r + 1) × (r + 1)` submatrix `D`.
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ := fun a b => B' a (σ b)
  have hD_col_li : LinearIndependent ℚ (fun b => Dᵀ b) := by
    have heq : (fun b => Dᵀ b) = (fun b => (e_C b).1) := by
      ext b a
      exact congr_fun (hσ_col b) a
    rw [heq]
    let e_set : Fin (r + 1) ≃ C := e_C.trans (Equiv.subtypeEquivRight (fun x => by rw [← hCf_coe, Finset.mem_coe]))
    have heq2 : (fun b => (e_C b).1) = (fun x : C => (x : Fin (r + 1) → ℚ)) ∘ e_set := rfl
    rw [heq2]
    exact hC_li.comp e_set e_set.injective
  have hD_det_ne : D.det ≠ 0 := det_ne_zero_of_linearIndependent_cols D hD_col_li
  -- Integer Cramer vector `t_sub b = det(M_b)` matching `D.adjugate b (Fin.last r)`.
  let M_b : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun b a k =>
    if h : a.1 < r then B ⟨a.1, h⟩ (σ k) else if k = b then 1 else 0
  let t_sub : Fin (r + 1) → ℤ := fun b => (M_b b).det
  have ht_sub_cast : ∀ b : Fin (r + 1), (t_sub b : ℚ) = D.adjugate b (Fin.last r) := by
    intro b
    rw [Matrix.adjugate_apply]
    change (Int.castRingHom ℚ) (M_b b).det = (D.updateRow (Fin.last r) (Pi.single b 1)).det
    rw [RingHom.map_det]
    congr 1
    ext a k
    change ((M_b b a k : ℤ) : ℚ) = (D.updateRow (Fin.last r) (Pi.single b 1)) a k
    by_cases ha : a = Fin.last r
    · subst ha
      have hnot : ¬ (Fin.last r).1 < r := by simp
      simp only [M_b, hnot, ↓reduceDIte, Matrix.updateRow_self, Pi.single_apply]
      by_cases hkb : k = b <;> simp [hkb]
    · have hlt : a.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2) (fun h => ha (Fin.ext h))
      have ha_eq : a = (⟨a.1, hlt⟩ : Fin r).castSucc := by ext; rfl
      have hupd : (D.updateRow (Fin.last r) (Pi.single b 1)) a k = B' a (σ k) := by
        rw [Matrix.updateRow_ne ha]
      rw [hupd]
      simp only [M_b, hlt, ↓reduceDIte]
      have hB'_eq : B' a = BQ ⟨a.1, hlt⟩ := (congrArg B' ha_eq).trans (hB'_cast ⟨a.1, hlt⟩)
      rw [hB'_eq]
      rfl
  -- Extend `t_sub` by 0 outside the image of `σ` to `t : Fin n → ℤ`.
  let t : Fin n → ℤ := fun j =>
    if h : ∃ b : Fin (r + 1), σ b = j then t_sub (Classical.choose h) else 0
  have ht_σ : ∀ b : Fin (r + 1), t (σ b) = t_sub b := by
    intro b
    have hex : ∃ b' : Fin (r + 1), σ b' = σ b := ⟨b, rfl⟩
    simp only [t, hex, ↓reduceDIte]
    exact congrArg t_sub (hσ_inj (Classical.choose_spec hex))
  have ht_dot : ∀ w : Fin n → ℚ,
      dotProduct w (fun j => (t j : ℚ)) = ∑ b : Fin (r + 1), w (σ b) * D.adjugate b (Fin.last r) := by
    intro w
    let img : Finset (Fin n) := Finset.univ.image σ
    have hsplit : ∑ j : Fin n, w j * (t j : ℚ) = ∑ j ∈ img, w j * (t j : ℚ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ img) ?_
      intro j _ hjnot
      have hnot : ¬ ∃ b : Fin (r + 1), σ b = j := by
        intro ⟨b, hb⟩
        exact hjnot (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
      simp [t, hnot]
    rw [dotProduct, hsplit, Finset.sum_image (fun b₁ _ b₂ _ h => hσ_inj h)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ht_σ b, ht_sub_cast b]
  -- Verify `A *ᵥ t = 0`, `dotProduct c t ≠ 0`, and entry bound.
  refine ⟨t, ?_, ?_, ?_⟩
  · -- First show `BQ a' · t = 0` for all `a' : Fin r`.
    have hBt_rat : ∀ a' : Fin r, dotProduct (BQ a') (fun j => (t j : ℚ)) = 0 := by
      intro a'
      rw [ht_dot (BQ a')]
      have hmul : (D * D.adjugate) a'.castSucc (Fin.last r) = 0 := by
        rw [Matrix.mul_adjugate]
        have hne : a'.castSucc ≠ Fin.last r := Fin.castSucc_ne_last a'
        simp [Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply] at hmul
      simpa [D, hB'_cast] using hmul
    -- Every row of `AQ` lies in `span ℚ S`, which is orthogonal to `t`.
    let tQ : Fin n → ℚ := fun j => (t j : ℚ)
    let K : Submodule ℚ (Fin n → ℚ) :=
      { carrier := {w | dotProduct w tQ = 0}
        add_mem' := fun {x y} hx hy => by
          change dotProduct (x + y) tQ = 0
          rw [add_dotProduct, hx, hy, add_zero]
        zero_mem' := by change dotProduct 0 tQ = 0; simp
        smul_mem' := fun c' {x} hx => by
          change dotProduct (c' • x) tQ = 0
          rw [smul_dotProduct, hx, smul_zero] }
    have hS_le_K : Submodule.span ℚ S ≤ K := by
      rw [Submodule.span_le]
      intro w hw
      have hwf : w ∈ Sf := by rwa [← Finset.mem_coe, hSf_coe]
      let a' : Fin r := e_S.symm ⟨w, hwf⟩
      have hwa : BQ a' = w := by rw [hBQ_row]; simp [a']
      change dotProduct w tQ = 0
      rw [← hwa]
      exact hBt_rat a'
    ext i
    simp only [Pi.zero_apply]
    have hi_mem : dotProduct (AQ i) tQ = 0 := by
      apply hS_le_K
      rw [hS_span]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hcast : ((A *ᵥ t) i : ℚ) = dotProduct (AQ i) tQ := by
      simp [Matrix.mulVec, dotProduct, AQ, tQ]
    exact Int.cast_eq_zero.mp (hcast.trans hi_mem)
  · -- `dotProduct c t = D.det ≠ 0`.
    rw [ht_dot c]
    have hmul : (D * D.adjugate) (Fin.last r) (Fin.last r) = D.det := by
      rw [Matrix.mul_adjugate]
      simp
    have hsum_eq : ∑ b : Fin (r + 1), c (σ b) * D.adjugate b (Fin.last r) = D.det := by
      rw [Matrix.mul_apply] at hmul
      simpa [D, hB'_last] using hmul
    rw [hsum_eq]
    exact hD_det_ne
  · -- Entry height bound: `|(t j)| ≤ (r + 1)! * (max 1 H)^(r + 1) ≤ n! * (max 1 H)^n`.
    intro j
    by_cases h : ∃ b : Fin (r + 1), σ b = j
    · simp only [t, h, ↓reduceDIte]
      let b := Classical.choose h
      have hMb_bound : ∀ a k, (M_b b a k).natAbs ≤ max 1 H := by
        intro a k
        simp only [M_b]
        split_ifs with hlt hkb
        · exact le_trans (hA (rowIdx ⟨a.1, hlt⟩) (σ k)) (le_max_right 1 H)
        · exact le_max_left 1 H
        · exact Nat.zero_le _
      have hdet_le := natAbs_det_le_factorial_mul_pow (M_b b) (max 1 H) hMb_bound
      have hfac_le : (r + 1).factorial ≤ n.factorial := Nat.factorial_le hr1_le_n
      have hpow_le : (max 1 H) ^ (r + 1) ≤ (max 1 H) ^ n :=
        Nat.pow_le_pow_right (by have := le_max_left 1 H; omega) hr1_le_n
      exact le_trans hdet_le (Nat.mul_le_mul hfac_le hpow_le)
    · simp [t, h]

/-- Effective integer basis extraction for rational kernels: if an `M × n` integer matrix `A`
with entries bounded by `H` admits `k` linearly independent rational kernel vectors, then it
admits `k` linearly independent **integer** kernel vectors with every entry bounded by
`n! * (max 1 H) ^ n`. -/
theorem cramer_int_kernel_basis {M n k : ℕ}
    (A : Matrix (Fin M) (Fin n) ℤ) (H : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hker : ∃ v : Fin k → Fin n → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin k, A.map (Int.castRingHom ℚ) *ᵥ v i = 0) :
    ∃ t : Fin k → Fin n → ℤ,
      LinearIndependent ℚ (fun i j => (t i j : ℚ)) ∧
      (∀ i : Fin k, A *ᵥ t i = 0) ∧
      (∀ i : Fin k, ∀ j : Fin n, (t i j).natAbs ≤ n.factorial * (max 1 H) ^ n) := by
  classical
  rcases hker with ⟨v, hv_li, hv_ker⟩
  -- Induct on `k` (keeping `v` as a family of `k` linearly independent kernel vectors).
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    exact linearIndependent_empty_type
  | succ k ih =>
    -- Apply IH to the first `k` vectors `v ∘ Fin.castSucc`.
    have hv_li' : LinearIndependent ℚ (fun i : Fin k => v i.castSucc) :=
      hv_li.comp Fin.castSucc (Fin.castSucc_injective k)
    obtain ⟨t', ht'_li, ht'_ker, ht'_bound⟩ := ih (fun i => v i.castSucc) hv_li' (fun i => hv_ker i.castSucc)
    -- Let `W` be the span of the `k` integer vectors `t'` in `Fin n → ℚ`.
    let t'Q : Fin k → Fin n → ℚ := fun i j => (t' i j : ℚ)
    let W : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range t'Q)
    have hW_finrank : Module.finrank ℚ W = k := by
      have h := finrank_span_eq_card (R := ℚ) ht'_li
      simpa [W, t'Q] using h
    -- The span `V` of all `k + 1` vectors `v` has finrank `k + 1`, so some `v i₀ ∉ W`.
    have hex_not_mem : ∃ i₀ : Fin (k + 1), v i₀ ∉ W := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span ℚ (Set.range v) ≤ W := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hall i
      have hfin_le := Submodule.finrank_mono hle
      have hV_fin : Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = k + 1 := by
        have h := finrank_span_eq_card (R := ℚ) hv_li
        simpa using h
      omega
    rcases hex_not_mem with ⟨i₀, hi₀_not⟩
    -- Build a linear functional `c` vanishing on `W` with `dotProduct c (v i₀) ≠ 0`.
    have hW_ne_top : W ≠ ⊤ := fun htop => hi₀_not (by rw [htop]; trivial)
    -- Project onto a complement of W and choose a coordinate that detects the nonzero
    -- projection.
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let pW' : (Fin n → ℚ) →ₗ[ℚ] W' := Submodule.projectionOnto W' W hcompl.symm
    let u : W' := pW' (v i₀)
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hv_in_W : v i₀ ∈ W := by
        have hker_pW' : LinearMap.ker pW' = W := Submodule.ker_projectionOnto hcompl.symm
        rw [← hker_pW']
        exact hu0
      exact hi₀_not hv_in_W
    let U : Submodule ℚ W' := Submodule.span ℚ ({u} : Set W')
    obtain ⟨U', hUcompl⟩ := Submodule.exists_isCompl U
    let pU : W' →ₗ[ℚ] U := Submodule.projectionOnto U U' hUcompl
    let eU : ℚ ≃ₗ[ℚ] U :=
      { toFun := fun c' => ⟨c' • u, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
        map_add' := fun a b => by ext; simp [add_smul]
        map_smul' := fun a b => by ext; simp [mul_smul]
        invFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
        left_inv := fun c' => by
          have hspec := Classical.choose_spec
            (Submodule.mem_span_singleton.mp
              (Submodule.smul_mem U c' (Submodule.subset_span (Set.mem_singleton u))))
          exact smul_left_injective ℚ hu_ne hspec
        right_inv := fun x => Subtype.ext (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)) }
    let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ := (eU.symm.toLinearMap.comp pU).comp pW'
    let c : Fin n → ℚ := fun j => φ (Pi.single j 1)
    have hφ_eq : ∀ w : Fin n → ℚ, φ w = dotProduct c w := by
      intro w
      have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, c]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc_W : ∀ w ∈ W, dotProduct c w = 0 := by
      intro w hw
      rw [← hφ_eq]
      have hpW' : pW' w = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨w, hw⟩
      simp [φ, hpW']
    have hc_vi₀ : dotProduct c (v i₀) = 1 := by
      rw [← hφ_eq]
      have hpU : pU u = eU 1 := by
        have hmem : u ∈ U := Submodule.subset_span rfl
        have h1 := Submodule.projectionOnto_apply_left hUcompl ⟨u, hmem⟩
        exact h1.trans (Subtype.ext (by simp [eU]))
      simp only [φ, LinearMap.comp_apply, u, hpU, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    -- Apply `cramer_int_kernel_avoiding_functional` with `c` and `v i₀`.
    obtain ⟨t_last, ht_last_ker, ht_last_c, ht_last_bound⟩ :=
      cramer_int_kernel_avoiding_functional A H hA c ⟨v i₀, hv_ker i₀, by rw [hc_vi₀]; exact one_ne_zero⟩
    let t : Fin (k + 1) → Fin n → ℤ := Fin.lastCases t_last t'
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : (∑ i : Fin k, g i.castSucc • t'Q i) + g (Fin.last k) • (fun j => (t_last j : ℚ)) = 0 := by
        have h := Fin.sum_univ_castSucc (fun i : Fin (k + 1) => g i • (fun j => (t i j : ℚ)))
        rw [hg] at h
        simpa [t, t'Q] using h.symm
      have hlast0 : g (Fin.last k) = 0 := by
        have hdot : dotProduct c ((∑ i : Fin k, g i.castSucc • t'Q i) + g (Fin.last k) • (fun j => (t_last j : ℚ))) = 0 := by
          rw [hsplit]; simp
        have hsum0 : dotProduct c (∑ i : Fin k, g i.castSucc • t'Q i) = 0 := by
          rw [dotProduct_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [dotProduct_smul, smul_eq_mul, hc_W (t'Q i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
        rw [dotProduct_add, hsum0, zero_add, dotProduct_smul, smul_eq_mul] at hdot
        exact (mul_eq_zero.mp hdot).resolve_right ht_last_c
      have hfirst : ∑ i : Fin k, g i.castSucc • t'Q i = 0 := by
        simpa [hlast0] using hsplit
      have hcast0 := (Fintype.linearIndependent_iff.mp ht'_li) (fun i => g i.castSucc) hfirst
      intro i
      exact Fin.lastCases hlast0 hcast0 i
    · intro i
      exact Fin.lastCases (motive := fun i => A *ᵥ t i = 0)
        (by simpa [t] using ht_last_ker) (fun i' => by simpa [t] using ht'_ker i') i
    · intro i j
      exact Fin.lastCases (motive := fun i => (t i j).natAbs ≤ n.factorial * (max 1 H) ^ n)
        (by simpa [t] using ht_last_bound j) (fun i' => by simpa [t] using ht'_bound i' j) i

/-! ### 2. Ternary Composition and `l1Norm3` Height Bounds -/

/-- Compose a ternary integer polynomial `ψ(U₀, U₁, U₂)` with three ternary polynomials
`(P₀, P₁, P₂)`. -/
noncomputable def compose3 (ψ P₀ P₁ P₂ : IntTernPoly) : IntTernPoly :=
  MvPolynomial.aeval ![P₀, P₁, P₂] ψ

@[simp]
lemma evalInt3_compose3 (ψ P₀ P₁ P₂ : IntTernPoly) (x y z : ℤ) :
    evalInt3 (compose3 ψ P₀ P₁ P₂) x y z =
      evalInt3 ψ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) := by
  unfold evalInt3 compose3
  induction ψ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> (simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]; rfl)

/-- `compose3` preserves homogeneity: if `ψ` is homogeneous of degree `m` and `P₀, P₁, P₂` are
homogeneous of degree `k`, then `compose3 ψ P₀ P₁ P₂` is homogeneous of degree `k * m`. -/
theorem isHomogeneous_compose3 {ψ P₀ P₁ P₂ : IntTernPoly} {m k : ℕ}
    (hψ : ψ.IsHomogeneous m) (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k)
    (hP₂ : P₂.IsHomogeneous k) :
    (compose3 ψ P₀ P₁ P₂).IsHomogeneous (k * m) := by
  unfold compose3
  rw [MvPolynomial.as_sum ψ, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hdeg : e 0 + e 1 + e 2 = m := by
    have hsum := hψ (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hsum
  have hprod_eq : (e.prod fun i n => (![P₀, P₁, P₂] i) ^ n) = P₀ ^ e 0 * P₁ ^ e 1 * P₂ ^ e 2 := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rfl
  rw [hprod_eq]
  have h0 : (P₀ ^ e 0).IsHomogeneous (k * e 0) := by simpa [mul_comm] using hP₀.pow (e 0)
  have h1 : (P₁ ^ e 1).IsHomogeneous (k * e 1) := by simpa [mul_comm] using hP₁.pow (e 1)
  have h2 : (P₂ ^ e 2).IsHomogeneous (k * e 2) := by simpa [mul_comm] using hP₂.pow (e 2)
  have h012 : (P₀ ^ e 0 * P₁ ^ e 1 * P₂ ^ e 2).IsHomogeneous (k * m) := by
    have hmul : k * e 0 + k * e 1 + k * e 2 = k * m := by rw [← hdeg]; ring
    simpa [hmul] using (h0.mul h1).mul h2
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (ψ.coeff e)).mul h012

private noncomputable def l1Norm3 (P : IntTernPoly) : ℕ :=
  ∑ e ∈ P.support, (P.coeff e).natAbs

private lemma natAbs_coeff_le_l1Norm3 (P : IntTernPoly) (e : Fin 3 →₀ ℕ) :
    (P.coeff e).natAbs ≤ l1Norm3 P := by
  by_cases he : e ∈ P.support
  · exact Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) he
  · rw [MvPolynomial.notMem_support_iff.mp he]; simp

private lemma maxCoeff3_le_l1Norm3 (P : IntTernPoly) : maxCoeff3 P ≤ l1Norm3 P := by
  unfold maxCoeff3
  exact Finset.sup_le fun e _ => natAbs_coeff_le_l1Norm3 P e

private lemma l1Norm3_one : l1Norm3 1 = 1 := by
  unfold l1Norm3
  rw [MvPolynomial.support_one]
  simp

private lemma l1Norm3_add_le (P Q : IntTernPoly) : l1Norm3 (P + Q) ≤ l1Norm3 P + l1Norm3 Q := by
  classical
  unfold l1Norm3
  have hsub : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  calc
    ∑ e ∈ (P + Q).support, ((P + Q).coeff e).natAbs
      ≤ ∑ e ∈ P.support ∪ Q.support, ((P + Q).coeff e).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ e ∈ P.support ∪ Q.support, ((P.coeff e).natAbs + (Q.coeff e).natAbs) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact Int.natAbs_add_le _ _
    _ = (∑ e ∈ P.support ∪ Q.support, (P.coeff e).natAbs) +
        (∑ e ∈ P.support ∪ Q.support, (Q.coeff e).natAbs) := Finset.sum_add_distrib
    _ = (∑ e ∈ P.support, (P.coeff e).natAbs) + (∑ e ∈ Q.support, (Q.coeff e).natAbs) := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun e _ he => by
            simp [MvPolynomial.notMem_support_iff.mp he]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => by
            simp [MvPolynomial.notMem_support_iff.mp he]).symm

private lemma l1Norm3_monomial_mul_le (e : Fin 3 →₀ ℕ) (c : ℤ) (Q : IntTernPoly) :
    l1Norm3 (MvPolynomial.monomial e c * Q) ≤ c.natAbs * l1Norm3 Q := by
  classical
  unfold l1Norm3
  have hsub : (MvPolynomial.monomial e c * Q).support ⊆ Q.support.image (e + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · rw [Finset.mem_image]
      refine ⟨m - e, ?_, add_tsub_cancel_of_le hle⟩
      rw [MvPolynomial.mem_support_iff]
      intro h0
      exact hm (by rw [h0, mul_zero])
    · exact absurd rfl hm
  calc
    ∑ m ∈ (MvPolynomial.monomial e c * Q).support, ((MvPolynomial.monomial e c * Q).coeff m).natAbs
      ≤ ∑ m ∈ Q.support.image (e + ·), ((MvPolynomial.monomial e c * Q).coeff m).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = ∑ m ∈ Q.support, ((MvPolynomial.monomial e c * Q).coeff (e + m)).natAbs := by
        rw [Finset.sum_image (fun a _ b _ h => add_left_cancel h)]
    _ = ∑ m ∈ Q.support, (c * Q.coeff m).natAbs := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [MvPolynomial.coeff_monomial_mul]
    _ = c.natAbs * ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => Int.natAbs_mul c (Q.coeff m)

private lemma l1Norm3_mul_le (P Q : IntTernPoly) : l1Norm3 (P * Q) ≤ l1Norm3 P * l1Norm3 Q := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, Finset.sum_mul]
  have hsum_le : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → IntTernPoly),
      l1Norm3 (∑ e ∈ s, f e) ≤ ∑ e ∈ s, l1Norm3 (f e) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [l1Norm3]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (l1Norm3_add_le _ _) (Nat.add_le_add_left ih _)
  calc
    l1Norm3 (∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) * Q)
      ≤ ∑ e ∈ P.support, l1Norm3 (MvPolynomial.monomial e (P.coeff e) * Q) := hsum_le _ _
    _ ≤ ∑ e ∈ P.support, (P.coeff e).natAbs * l1Norm3 Q :=
        Finset.sum_le_sum fun e _ => l1Norm3_monomial_mul_le e (P.coeff e) Q
    _ = (∑ e ∈ P.support, (P.coeff e).natAbs) * l1Norm3 Q := (Finset.sum_mul _ _ _).symm

private lemma l1Norm3_pow_le (P : IntTernPoly) (n : ℕ) : l1Norm3 (P ^ n) ≤ (l1Norm3 P) ^ n := by
  induction n with
  | zero => simp [l1Norm3_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (l1Norm3_mul_le _ _) (Nat.mul_le_mul_right _ ih)

private lemma l1Norm3_le_of_homog {P : IntTernPoly} {k : ℕ} (hP : P.IsHomogeneous k) :
    l1Norm3 P ≤ (k + 1) ^ 2 * maxCoeff3 P := by
  unfold l1Norm3
  calc
    ∑ e ∈ P.support, (P.coeff e).natAbs
      ≤ ∑ _e ∈ P.support, maxCoeff3 P := Finset.sum_le_sum fun e _ => natAbs_coeff_le_maxCoeff3 P e
    _ = P.support.card * maxCoeff3 P := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (ternMonoms k).card * maxCoeff3 P :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (support_subset_ternMonoms hP))
    _ ≤ (k + 1) ^ 2 * maxCoeff3 P := Nat.mul_le_mul_right _ (card_ternMonoms_le k)

/-- Explicit height bound for a degree-`m` monomial product `P₀ ^ (e 0) * P₁ ^ (e 1) * P₂ ^ (e 2)`
of homogeneous degree-`k` ternary integer polynomials. -/
theorem maxCoeff3_monomial_pow_le {P₀ P₁ P₂ : IntTernPoly} {k m HP : ℕ}
    (hP₀ : P₀.IsHomogeneous k) (hP₁ : P₁.IsHomogeneous k) (hP₂ : P₂.IsHomogeneous k)
    (hH₀ : maxCoeff3 P₀ ≤ HP) (hH₁ : maxCoeff3 P₁ ≤ HP) (hH₂ : maxCoeff3 P₂ ≤ HP)
    {e : Fin 3 →₀ ℕ} (he : e ∈ ternMonoms m) :
    maxCoeff3 (P₀ ^ e 0 * P₁ ^ e 1 * P₂ ^ e 2) ≤ ((k + 1) ^ 2 * HP) ^ m := by
  have hsum : e 0 + e 1 + e 2 = m := mem_ternMonoms_iff.mp he
  have hL0 : l1Norm3 P₀ ≤ (k + 1) ^ 2 * HP :=
    le_trans (l1Norm3_le_of_homog hP₀) (Nat.mul_le_mul_left _ hH₀)
  have hL1 : l1Norm3 P₁ ≤ (k + 1) ^ 2 * HP :=
    le_trans (l1Norm3_le_of_homog hP₁) (Nat.mul_le_mul_left _ hH₁)
  have hL2 : l1Norm3 P₂ ≤ (k + 1) ^ 2 * HP :=
    le_trans (l1Norm3_le_of_homog hP₂) (Nat.mul_le_mul_left _ hH₂)
  calc
    maxCoeff3 (P₀ ^ e 0 * P₁ ^ e 1 * P₂ ^ e 2)
      ≤ l1Norm3 (P₀ ^ e 0 * P₁ ^ e 1 * P₂ ^ e 2) := maxCoeff3_le_l1Norm3 _
    _ ≤ l1Norm3 (P₀ ^ e 0 * P₁ ^ e 1) * l1Norm3 (P₂ ^ e 2) := l1Norm3_mul_le _ _
    _ ≤ (l1Norm3 (P₀ ^ e 0) * l1Norm3 (P₁ ^ e 1)) * l1Norm3 (P₂ ^ e 2) :=
        Nat.mul_le_mul_right _ (l1Norm3_mul_le _ _)
    _ ≤ ((l1Norm3 P₀) ^ e 0 * (l1Norm3 P₁) ^ e 1) * (l1Norm3 P₂) ^ e 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (l1Norm3_pow_le _ _) (l1Norm3_pow_le _ _)) (l1Norm3_pow_le _ _)
    _ ≤ (((k + 1) ^ 2 * HP) ^ e 0 * ((k + 1) ^ 2 * HP) ^ e 1) * ((k + 1) ^ 2 * HP) ^ e 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hL0 _) (Nat.pow_le_pow_left hL1 _))
          (Nat.pow_le_pow_left hL2 _)
    _ = ((k + 1) ^ 2 * HP) ^ (e 0 + e 1 + e 2) := by rw [← pow_add, ← pow_add]
    _ = ((k + 1) ^ 2 * HP) ^ m := by rw [hsum]

/-! ### 3. Effective Birational Inverse Map (Lemma 4, Step 3b) -/

/-- Coefficient height of `P * X i` is bounded by `maxCoeff3 P`. -/
private lemma natAbs_coeff_mul_X_le (P : IntTernPoly) (i : Fin 3) (m : Fin 3 →₀ ℕ) :
    ((P * MvPolynomial.X i).coeff m).natAbs ≤ maxCoeff3 P := by
  have hX : (MvPolynomial.X i : IntTernPoly) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
    simp [MvPolynomial.X]
  rw [hX]
  exact natAbs_coeff_mul_monomial_one_le P (Finsupp.single i 1) m

/-- **Lemma 4, Step 3b (Effective Birational Inverse Map)**:
Given a homogeneous ternary curve `F` of degree `d` (height `≤ HF`), homogeneous degree-`k`
forms `(P₀, P₁, P₂)` (height `≤ HP`), and a target degree `m` with `d ≤ k * m + 1` such that
some rational homogeneous degree-`m` birational inverse `(ψ₀Q, ψ₁Q, ψ₂Q)` with cofactors
`(R₀Q, R₁Q)` satisfies the cross-multiplication identities modulo `F` and `ψ₂Q(q₀) ≠ 0` at some
rational point `q₀ : Fin 3 → ℚ`, there exist **integer** homogeneous degree-`m` forms
`(ψ₀, ψ₁, ψ₂)` and integer homogeneous degree-`(k * m + 1 - d)` cofactors `(R₀, R₁)` with:
1. Exact identities over `ℤ`:
   - `compose3 ψ₀ P₀ P₁ P₂ * X 2 - compose3 ψ₂ P₀ P₁ P₂ * X 0 = F * R₀`
   - `compose3 ψ₁ P₀ P₁ P₂ * X 2 - compose3 ψ₂ P₀ P₁ P₂ * X 1 = F * R₁`
2. Guaranteed non-vanishing at `q₀`: `MvPolynomial.eval q₀ (ψ₂.map (Int.castRingHom ℚ)) ≠ 0`.
3. Exact pointwise recovery on `F = 0`:
   `evalInt3 F x y z = 0 → evalInt3 ψ₀ u v w * z = evalInt3 ψ₂ u v w * x` and
   `evalInt3 ψ₁ u v w * z = evalInt3 ψ₂ u v w * y` where `(u, v, w) = (P₀, P₁, P₂)(x, y, z)`.
4. Explicit height bound independent of `q₀`:
   `maxCoeff3 ψᵢ ≤ N! * (max 1 H_mat) ^ N`, where
   `N = 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card` and
   `H_mat = max (((k + 1) ^ 2 * HP) ^ m) HF`. -/
private lemma evalInt3_X0 (x y z : ℤ) : evalInt3 (MvPolynomial.X 0) x y z = x := by simp [evalInt3]
private lemma evalInt3_X1 (x y z : ℤ) : evalInt3 (MvPolynomial.X 1) x y z = y := by simp [evalInt3]
private lemma evalInt3_X2 (x y z : ℤ) : evalInt3 (MvPolynomial.X 2) x y z = z := by simp [evalInt3]

set_option maxHeartbeats 400000 in
theorem effective_birational_inverse
    (F P₀ P₁ P₂ : IntTernPoly) (d k m HF HP : ℕ)
    (hF_hom : F.IsHomogeneous d) (hHF : maxCoeff3 F ≤ HF)
    (hP₀_hom : P₀.IsHomogeneous k) (hP₁_hom : P₁.IsHomogeneous k) (hP₂_hom : P₂.IsHomogeneous k)
    (hHP₀ : maxCoeff3 P₀ ≤ HP) (hHP₁ : maxCoeff3 P₁ ≤ HP) (hHP₂ : maxCoeff3 P₂ ≤ HP)
    (hdeg : d ≤ k * m + 1)
    (q₀ : Fin 3 → ℚ)
    (hrat : ∃ (ψ₀Q ψ₁Q ψ₂Q R₀Q R₁Q : MvPolynomial (Fin 3) ℚ),
      ψ₀Q.IsHomogeneous m ∧ ψ₁Q.IsHomogeneous m ∧ ψ₂Q.IsHomogeneous m ∧
      R₀Q.IsHomogeneous (k * m + 1 - d) ∧ R₁Q.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval q₀ ψ₂Q ≠ 0 ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₀Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 0 =
        F.map (Int.castRingHom ℚ) * R₀Q ∧
      MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₁Q * MvPolynomial.X 2 -
        MvPolynomial.aeval ![P₀.map (Int.castRingHom ℚ), P₁.map (Int.castRingHom ℚ),
          P₂.map (Int.castRingHom ℚ)] ψ₂Q * MvPolynomial.X 1 =
        F.map (Int.castRingHom ℚ) * R₁Q) :
    let N := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat := max (((k + 1) ^ 2 * HP) ^ m) HF
    ∃ (ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly),
      ψ₀.IsHomogeneous m ∧ ψ₁.IsHomogeneous m ∧ ψ₂.IsHomogeneous m ∧
      R₀.IsHomogeneous (k * m + 1 - d) ∧ R₁.IsHomogeneous (k * m + 1 - d) ∧
      MvPolynomial.eval q₀ (ψ₂.map (Int.castRingHom ℚ)) ≠ 0 ∧
      compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 = F * R₀ ∧
      compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 = F * R₁ ∧
      (∀ x y z : ℤ, evalInt3 F x y z = 0 →
        evalInt3 ψ₀ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
          evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * x ∧
        evalInt3 ψ₁ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
          evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * y) ∧
      maxCoeff3 ψ₀ ≤ N.factorial * (max 1 H_mat) ^ N ∧
      maxCoeff3 ψ₁ ≤ N.factorial * (max 1 H_mat) ^ N ∧
      maxCoeff3 ψ₂ ≤ N.factorial * (max 1 H_mat) ^ N := by
  classical
  dsimp only
  rcases hrat with ⟨ψ₀Q, ψ₁Q, ψ₂Q, R₀Q, R₁Q, hψ₀Q_hom, hψ₁Q_hom, hψ₂Q_hom, hR₀Q_hom, hR₁Q_hom,
    hq₀_ne, hEq0Q, hEq1Q⟩
  let S_ψ := ternMonoms m
  let S_R := ternMonoms (k * m + 1 - d)
  let S_eq := ternMonoms (k * m + 1)
  let nψ := S_ψ.card
  let nR := S_R.card
  let M_eq := S_eq.card
  let e_ψ : Fin nψ ≃ S_ψ := (Fintype.equivFinOfCardEq (Fintype.card_coe S_ψ)).symm
  let e_R : Fin nR ≃ S_R := (Fintype.equivFinOfCardEq (Fintype.card_coe S_R)).symm
  let e_eq : Fin M_eq ≃ S_eq := (Fintype.equivFinOfCardEq (Fintype.card_coe S_eq)).symm
  -- Monomial powers `B_ψ idx = P₀^(e 0) * P₁^(e 1) * P₂^(e 2)` for `e = e_ψ idx`.
  let B_ψ : Fin nψ → IntTernPoly := fun idx =>
    P₀ ^ (e_ψ idx).1 0 * P₁ ^ (e_ψ idx).1 1 * P₂ ^ (e_ψ idx).1 2
  have hB_ψ_bound : ∀ idx : Fin nψ, maxCoeff3 (B_ψ idx) ≤ ((k + 1) ^ 2 * HP) ^ m := fun idx =>
    maxCoeff3_monomial_pow_le hP₀_hom hP₁_hom hP₂_hom hHP₀ hHP₁ hHP₂ (e_ψ idx).2
  -- Unknowns layout of length `N = 3 * nψ + 2 * nR`:
  --   [0 .. nψ)                 : coeffs of ψ₀
  --   [nψ .. 2*nψ)              : coeffs of ψ₁
  --   [2*nψ .. 3*nψ)            : coeffs of ψ₂
  --   [3*nψ .. 3*nψ + nR)       : coeffs of R₀
  --   [3*nψ + nR .. 3*nψ + 2*nR): coeffs of R₁
  -- Rows layout of length `2 * M_eq`:
  --   [0 .. M_eq)       : equation 0 (coeff of `e_eq i` in `ψ₀(P) X₂ - ψ₂(P) X₀ - F R₀ = 0`)
  --   [M_eq .. 2*M_eq)  : equation 1 (coeff of `e_eq i` in `ψ₁(P) X₂ - ψ₂(P) X₁ - F R₁ = 0`)
  let N := 3 * nψ + 2 * nR
  let M_tot := 2 * M_eq
  let H_mat := max (((k + 1) ^ 2 * HP) ^ m) HF
  let A : Matrix (Fin M_tot) (Fin N) ℤ := fun row col =>
    if hrow : row.1 < M_eq then
      let m_e := (e_eq ⟨row.1, hrow⟩).1
      if h0 : col.1 < nψ then
        (B_ψ ⟨col.1, h0⟩ * MvPolynomial.X 2).coeff m_e
      else if h1 : col.1 < 2 * nψ then
        0
      else if h2 : col.1 < 3 * nψ then
        -((B_ψ ⟨col.1 - 2 * nψ, by omega⟩ * MvPolynomial.X 0).coeff m_e)
      else if h3 : col.1 < 3 * nψ + nR then
        -((F * MvPolynomial.monomial (e_R ⟨col.1 - 3 * nψ, by omega⟩).1 (1 : ℤ)).coeff m_e)
      else
        0
    else
      let m_e := (e_eq ⟨row.1 - M_eq, by omega⟩).1
      if h0 : col.1 < nψ then
        0
      else if h1 : col.1 < 2 * nψ then
        (B_ψ ⟨col.1 - nψ, by omega⟩ * MvPolynomial.X 2).coeff m_e
      else if h2 : col.1 < 3 * nψ then
        -((B_ψ ⟨col.1 - 2 * nψ, by omega⟩ * MvPolynomial.X 1).coeff m_e)
      else if h3 : col.1 < 3 * nψ + nR then
        0
      else
        -((F * MvPolynomial.monomial (e_R ⟨col.1 - (3 * nψ + nR), by omega⟩).1 (1 : ℤ)).coeff m_e)
  have hA_bound : ∀ row col, (A row col).natAbs ≤ H_mat := by
    intro row col
    simp only [A]
    split_ifs
    · exact le_trans (natAbs_coeff_mul_X_le _ 2 _) (le_trans (hB_ψ_bound _) (le_max_left _ _))
    · exact Nat.zero_le _
    · rw [Int.natAbs_neg]
      exact le_trans (natAbs_coeff_mul_X_le _ 0 _) (le_trans (hB_ψ_bound _) (le_max_left _ _))
    · rw [Int.natAbs_neg]
      exact le_trans (natAbs_coeff_mul_monomial_one_le F _ _) (le_trans hHF (le_max_right _ _))
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact le_trans (natAbs_coeff_mul_X_le _ 2 _) (le_trans (hB_ψ_bound _) (le_max_left _ _))
    · rw [Int.natAbs_neg]
      exact le_trans (natAbs_coeff_mul_X_le _ 1 _) (le_trans (hB_ψ_bound _) (le_max_left _ _))
    · exact Nat.zero_le _
    · rw [Int.natAbs_neg]
      exact le_trans (natAbs_coeff_mul_monomial_one_le F _ _) (le_trans hHF (le_max_right _ _))
  -- Linear functional `c : Fin N → ℚ` evaluating `ψ₂` at `q₀`.
  let c : Fin N → ℚ := fun col =>
    if h0 : col.1 < 2 * nψ then 0
    else if h2 : col.1 < 3 * nψ then
      let e := (e_ψ ⟨col.1 - 2 * nψ, by omega⟩).1
      q₀ 0 ^ e 0 * q₀ 1 ^ e 1 * q₀ 2 ^ e 2
    else 0
  -- Helper: evaluate any homogeneous degree-`m` rational polynomial `ψQ` at `q₀` as a sum over `Fin nψ`.
  have heval_q₀ : ∀ (ψQ : MvPolynomial (Fin 3) ℚ), ψQ.IsHomogeneous m →
      MvPolynomial.eval q₀ ψQ =
        ∑ idx : Fin nψ, ψQ.coeff (e_ψ idx).1 *
          (q₀ 0 ^ (e_ψ idx).1 0 * q₀ 1 ^ (e_ψ idx).1 1 * q₀ 2 ^ (e_ψ idx).1 2) := by
    intro ψQ hψQ_hom
    conv_lhs => rw [MvPolynomial.as_sum ψQ, map_sum]
    have hsub : ψQ.support ⊆ S_ψ := support_subset_ternMonoms hψQ_hom
    have hsum_sub :
        ∑ e ∈ ψQ.support, MvPolynomial.eval q₀ (MvPolynomial.monomial e (ψQ.coeff e)) =
          ∑ e ∈ S_ψ, MvPolynomial.eval q₀ (MvPolynomial.monomial e (ψQ.coeff e)) := by
      refine Finset.sum_subset hsub fun e _ henot => ?_
      rw [MvPolynomial.notMem_support_iff.mp henot, map_zero, map_zero]
    rw [hsum_sub, ← Finset.sum_coe_sort S_ψ, ← Equiv.sum_comp e_ψ]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_three]
  -- Helper: expand `aeval ![P₀Q, P₁Q, P₂Q] ψQ` over `Fin nψ`.
  let P₀Q := P₀.map (Int.castRingHom ℚ)
  let P₁Q := P₁.map (Int.castRingHom ℚ)
  let P₂Q := P₂.map (Int.castRingHom ℚ)
  let FQ := F.map (Int.castRingHom ℚ)
  have haeval_expand : ∀ (ψQ : MvPolynomial (Fin 3) ℚ), ψQ.IsHomogeneous m →
      MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψQ =
        ∑ idx : Fin nψ, MvPolynomial.C (ψQ.coeff (e_ψ idx).1) * (B_ψ idx).map (Int.castRingHom ℚ) := by
    intro ψQ hψQ_hom
    conv_lhs => rw [MvPolynomial.as_sum ψQ, map_sum]
    have hsub : ψQ.support ⊆ S_ψ := support_subset_ternMonoms hψQ_hom
    have hsum_sub :
        ∑ e ∈ ψQ.support, MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] (MvPolynomial.monomial e (ψQ.coeff e)) =
          ∑ e ∈ S_ψ, MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] (MvPolynomial.monomial e (ψQ.coeff e)) := by
      refine Finset.sum_subset hsub fun e _ henot => ?_
      rw [MvPolynomial.notMem_support_iff.mp henot, map_zero, map_zero]
    rw [hsum_sub, ← Finset.sum_coe_sort S_ψ, ← Equiv.sum_comp e_ψ]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp [B_ψ, P₀Q, P₁Q, P₂Q, map_mul, map_pow]
  have hFR_expand : ∀ (RQ : MvPolynomial (Fin 3) ℚ), RQ.IsHomogeneous (k * m + 1 - d) →
      FQ * RQ =
        ∑ idx : Fin nR, MvPolynomial.C (RQ.coeff (e_R idx).1) *
          (F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)).map (Int.castRingHom ℚ) := by
    intro RQ hRQ_hom
    conv_lhs => rw [MvPolynomial.as_sum RQ, Finset.mul_sum]
    have hsub : RQ.support ⊆ S_R := support_subset_ternMonoms hRQ_hom
    have hsum_sub :
        ∑ e ∈ RQ.support, FQ * MvPolynomial.monomial e (RQ.coeff e) =
          ∑ e ∈ S_R, FQ * MvPolynomial.monomial e (RQ.coeff e) := by
      refine Finset.sum_subset hsub fun e _ henot => ?_
      rw [MvPolynomial.notMem_support_iff.mp henot, map_zero, mul_zero]
    rw [hsum_sub, ← Finset.sum_coe_sort S_R, ← Equiv.sum_comp e_R]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hmon : MvPolynomial.monomial (e_R idx).1 (RQ.coeff (e_R idx).1) =
        MvPolynomial.C (RQ.coeff (e_R idx).1) * MvPolynomial.monomial (e_R idx).1 (1 : ℚ) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, mul_left_comm]
    simp [FQ, map_mul, MvPolynomial.map_monomial]
  -- Helper: split any sum over `Fin N` into its 5 blocks (monomorphic in `Type`).
  have hsum_N : ∀ {α : Type} [AddCommMonoid α] (f : Fin N → α),
      ∑ col : Fin N, f col =
        (∑ idx : Fin nψ, f ⟨idx.1, by omega⟩) +
        (∑ idx : Fin nψ, f ⟨nψ + idx.1, by omega⟩) +
        (∑ idx : Fin nψ, f ⟨2 * nψ + idx.1, by omega⟩) +
        (∑ idx : Fin nR, f ⟨3 * nψ + idx.1, by omega⟩) +
        (∑ idx : Fin nR, f ⟨3 * nψ + nR + idx.1, by omega⟩) := by
    intro α _ f
    have hN1 : N = (3 * nψ + nR) + nR := by omega
    have hN3 : 3 * nψ = (2 * nψ) + nψ := by omega
    have hN4 : 2 * nψ = nψ + nψ := by omega
    let g1 : Fin ((3 * nψ + nR) + nR) → α := fun j => f ⟨j.1, by omega⟩
    have s1 : ∑ col : Fin N, f col = ∑ j : Fin ((3 * nψ + nR) + nR), g1 j :=
      (Equiv.sum_comp (finCongr hN1).symm f).symm
    rw [s1, Fin.sum_univ_add]
    let g2 : Fin (3 * nψ + nR) → α := fun j => f ⟨j.1, by omega⟩
    change (∑ j : Fin (3 * nψ + nR), g2 j) + (∑ idx : Fin nR, f ⟨3 * nψ + nR + idx.1, by omega⟩) = _
    rw [Fin.sum_univ_add]
    let g3 : Fin (2 * nψ + nψ) → α := fun j => f ⟨j.1, by omega⟩
    have s3 : ∑ j : Fin (3 * nψ), f ⟨j.1, by omega⟩ = ∑ j : Fin (2 * nψ + nψ), g3 j :=
      (Equiv.sum_comp (finCongr hN3).symm (fun j : Fin (3 * nψ) => f ⟨j.1, by omega⟩)).symm
    change (∑ j : Fin (3 * nψ), f ⟨j.1, by omega⟩) + _ + _ = _
    rw [s3, Fin.sum_univ_add]
    let g4 : Fin (nψ + nψ) → α := fun j => f ⟨j.1, by omega⟩
    have s4 : ∑ j : Fin (2 * nψ), f ⟨j.1, by omega⟩ = ∑ j : Fin (nψ + nψ), g4 j :=
      (Equiv.sum_comp (finCongr hN4).symm (fun j : Fin (2 * nψ) => f ⟨j.1, by omega⟩)).symm
    change ((∑ j : Fin (2 * nψ), f ⟨j.1, by omega⟩) + _) + _ + _ = _
    rw [s4, Fin.sum_univ_add]
    rfl
  -- Build the rational kernel vector `v : Fin N → ℚ`.
  let v : Fin N → ℚ := fun col =>
    if h0 : col.1 < nψ then ψ₀Q.coeff (e_ψ ⟨col.1, h0⟩).1
    else if h1 : col.1 < 2 * nψ then ψ₁Q.coeff (e_ψ ⟨col.1 - nψ, by omega⟩).1
    else if h2 : col.1 < 3 * nψ then ψ₂Q.coeff (e_ψ ⟨col.1 - 2 * nψ, by omega⟩).1
    else if h3 : col.1 < 3 * nψ + nR then R₀Q.coeff (e_R ⟨col.1 - 3 * nψ, by omega⟩).1
    else R₁Q.coeff (e_R ⟨col.1 - (3 * nψ + nR), by omega⟩).1
  have hcv_ne : dotProduct c v ≠ 0 := by
    rw [dotProduct, hsum_N (fun col => c col * v col)]
    have h0 : ∑ idx : Fin nψ, c ⟨idx.1, by omega⟩ * v ⟨idx.1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hlt : idx.1 < 2 * nψ := by omega
      simp [c, hlt]
    have h1 : ∑ idx : Fin nψ, c ⟨nψ + idx.1, by omega⟩ * v ⟨nψ + idx.1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hlt : nψ + idx.1 < 2 * nψ := by omega
      simp [c, hlt]
    have h3 : ∑ idx : Fin nR, c ⟨3 * nψ + idx.1, by omega⟩ * v ⟨3 * nψ + idx.1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hge1 : ¬ (3 * nψ + idx.1 < 2 * nψ) := by omega
      have hge2 : ¬ (3 * nψ + idx.1 < 3 * nψ) := by omega
      simp [c, hge1, hge2]
    have h4 : ∑ idx : Fin nR, c ⟨3 * nψ + nR + idx.1, by omega⟩ * v ⟨3 * nψ + nR + idx.1, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hge1 : ¬ (3 * nψ + nR + idx.1 < 2 * nψ) := by omega
      have hge2 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ) := by omega
      simp [c, hge1, hge2]
    rw [h0, h1, h3, h4, zero_add, zero_add, add_zero, add_zero]
    have h2 : ∑ idx : Fin nψ, c ⟨2 * nψ + idx.1, by omega⟩ * v ⟨2 * nψ + idx.1, by omega⟩ =
        MvPolynomial.eval q₀ ψ₂Q := by
      rw [heval_q₀ ψ₂Q hψ₂Q_hom]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hge0 : ¬ (2 * nψ + idx.1 < nψ) := by omega
      have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
      have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
      have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
      simp only [c, v, hge0, hge1, hlt2, hsub, ↓reduceDIte]
      ring
    rw [h2]
    exact hq₀_ne
  -- Verify `A.map (Int.castRingHom ℚ) *ᵥ v = 0`.
  have hAv : A.map (Int.castRingHom ℚ) *ᵥ v = 0 := by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
    rw [hsum_N (fun col => (A row col : ℚ) * v col)]
    by_cases hrow : row.1 < M_eq
    · let m_e := (e_eq ⟨row.1, hrow⟩).1
      have hcoeff_eq := congrArg (fun p => p.coeff m_e) hEq0Q
      -- Simplify the 5 blocks on row `< M_eq`.
      have hb1 : ∑ idx : Fin nψ, (A row ⟨nψ + idx.1, by omega⟩ : ℚ) * v ⟨nψ + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hge0 : ¬ (nψ + idx.1 < nψ) := by omega
        have hlt1 : nψ + idx.1 < 2 * nψ := by omega
        simp [A, hrow, hge0, hlt1]
      have hb4 : ∑ idx : Fin nR, (A row ⟨3 * nψ + nR + idx.1, by omega⟩ : ℚ) * v ⟨3 * nψ + nR + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hge0 : ¬ (3 * nψ + nR + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + nR + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ) := by omega
        have hge3 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ + nR) := by omega
        simp [A, hrow, hge0, hge1, hge2, hge3]
      rw [hb1, hb4, add_zero, add_zero]
      have hb0 : ∑ idx : Fin nψ, (A row ⟨idx.1, by omega⟩ : ℚ) * v ⟨idx.1, by omega⟩ =
          (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₀Q * MvPolynomial.X 2).coeff m_e := by
        rw [haeval_expand ψ₀Q hψ₀Q_hom, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hmap : ((B_ψ idx).map (Int.castRingHom ℚ) * MvPolynomial.X 2).coeff m_e =
            ((B_ψ idx * MvPolynomial.X 2).coeff m_e : ℚ) := by
          rw [← MvPolynomial.map_X (Int.castRingHom ℚ) 2, ← map_mul, MvPolynomial.coeff_map]
          rfl
        rw [hmap]
        simp only [A, v, hrow, idx.2, ↓reduceDIte, m_e]
        ring
      have hb2 : ∑ idx : Fin nψ, (A row ⟨2 * nψ + idx.1, by omega⟩ : ℚ) * v ⟨2 * nψ + idx.1, by omega⟩ =
          -((MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₂Q * MvPolynomial.X 0).coeff m_e) := by
        rw [haeval_expand ψ₂Q hψ₂Q_hom, Finset.sum_mul, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hmap : ((B_ψ idx).map (Int.castRingHom ℚ) * MvPolynomial.X 0).coeff m_e =
            ((B_ψ idx * MvPolynomial.X 0).coeff m_e : ℚ) := by
          rw [← MvPolynomial.map_X (Int.castRingHom ℚ) 0, ← map_mul, MvPolynomial.coeff_map]
          rfl
        rw [hmap]
        have hge0 : ¬ (2 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
        have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
        have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
        simp only [A, v, hrow, hge0, hge1, hlt2, hsub, ↓reduceDIte, Int.cast_neg, m_e]
        ring
      have hb3 : ∑ idx : Fin nR, (A row ⟨3 * nψ + idx.1, by omega⟩ : ℚ) * v ⟨3 * nψ + idx.1, by omega⟩ =
          -((FQ * R₀Q).coeff m_e) := by
        rw [hFR_expand R₀Q hR₀Q_hom, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
        have hge0 : ¬ (3 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + idx.1 < 3 * nψ) := by omega
        have hlt3 : 3 * nψ + idx.1 < 3 * nψ + nR := by omega
        have hsub : 3 * nψ + idx.1 - 3 * nψ = idx.1 := by omega
        simp only [A, v, hrow, hge0, hge1, hge2, hlt3, hsub, ↓reduceDIte, Int.cast_neg,
          Int.coe_castRingHom, m_e]
        ring
      rw [hb0, hb2, hb3]
      have hsub_coeff :
          (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₀Q * MvPolynomial.X 2).coeff m_e -
            (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₂Q * MvPolynomial.X 0).coeff m_e =
          (FQ * R₀Q).coeff m_e := by
        simpa [MvPolynomial.coeff_sub] using hcoeff_eq
      linarith
    · let m_e := (e_eq ⟨row.1 - M_eq, by omega⟩).1
      have hcoeff_eq := congrArg (fun p => p.coeff m_e) hEq1Q
      have hb0 : ∑ idx : Fin nψ, (A row ⟨idx.1, by omega⟩ : ℚ) * v ⟨idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [A, hrow, idx.2]
      have hb3 : ∑ idx : Fin nR, (A row ⟨3 * nψ + idx.1, by omega⟩ : ℚ) * v ⟨3 * nψ + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        have hge0 : ¬ (3 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + idx.1 < 3 * nψ) := by omega
        have hlt3 : 3 * nψ + idx.1 < 3 * nψ + nR := by omega
        simp [A, hrow, hge0, hge1, hge2, hlt3]
      rw [hb0, hb3, zero_add, add_zero]
      have hb1 : ∑ idx : Fin nψ, (A row ⟨nψ + idx.1, by omega⟩ : ℚ) * v ⟨nψ + idx.1, by omega⟩ =
          (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₁Q * MvPolynomial.X 2).coeff m_e := by
        rw [haeval_expand ψ₁Q hψ₁Q_hom, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hmap : ((B_ψ idx).map (Int.castRingHom ℚ) * MvPolynomial.X 2).coeff m_e =
            ((B_ψ idx * MvPolynomial.X 2).coeff m_e : ℚ) := by
          rw [← MvPolynomial.map_X (Int.castRingHom ℚ) 2, ← map_mul, MvPolynomial.coeff_map]
          rfl
        rw [hmap]
        have hge0 : ¬ (nψ + idx.1 < nψ) := by omega
        have hlt1 : nψ + idx.1 < 2 * nψ := by omega
        have hsub : nψ + idx.1 - nψ = idx.1 := by omega
        simp only [A, v, hrow, hge0, hlt1, hsub, ↓reduceDIte, m_e]
        ring
      have hb2 : ∑ idx : Fin nψ, (A row ⟨2 * nψ + idx.1, by omega⟩ : ℚ) * v ⟨2 * nψ + idx.1, by omega⟩ =
          -((MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₂Q * MvPolynomial.X 1).coeff m_e) := by
        rw [haeval_expand ψ₂Q hψ₂Q_hom, Finset.sum_mul, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hmap : ((B_ψ idx).map (Int.castRingHom ℚ) * MvPolynomial.X 1).coeff m_e =
            ((B_ψ idx * MvPolynomial.X 1).coeff m_e : ℚ) := by
          rw [← MvPolynomial.map_X (Int.castRingHom ℚ) 1, ← map_mul, MvPolynomial.coeff_map]
          rfl
        rw [hmap]
        have hge0 : ¬ (2 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
        have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
        have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
        simp only [A, v, hrow, hge0, hge1, hlt2, hsub, ↓reduceDIte, Int.cast_neg, m_e]
        ring
      have hb4 : ∑ idx : Fin nR, (A row ⟨3 * nψ + nR + idx.1, by omega⟩ : ℚ) * v ⟨3 * nψ + nR + idx.1, by omega⟩ =
          -((FQ * R₁Q).coeff m_e) := by
        rw [hFR_expand R₁Q hR₁Q_hom, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
        have hge0 : ¬ (3 * nψ + nR + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + nR + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ) := by omega
        have hge3 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ + nR) := by omega
        have hsub : 3 * nψ + nR + idx.1 - (3 * nψ + nR) = idx.1 := by omega
        simp only [A, v, hrow, hge0, hge1, hge2, hge3, hsub, ↓reduceDIte, Int.cast_neg,
          Int.coe_castRingHom, m_e]
        ring
      rw [hb1, hb2, hb4]
      have hsub_coeff :
          (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₁Q * MvPolynomial.X 2).coeff m_e -
            (MvPolynomial.aeval ![P₀Q, P₁Q, P₂Q] ψ₂Q * MvPolynomial.X 1).coeff m_e =
          (FQ * R₁Q).coeff m_e := by
        simpa [MvPolynomial.coeff_sub] using hcoeff_eq
      linarith
  -- Apply `cramer_int_kernel_avoiding_functional`.
  obtain ⟨t, hAt, hct_ne, ht_bound⟩ :=
    cramer_int_kernel_avoiding_functional A H_mat hA_bound c ⟨v, hAv, hcv_ne⟩
  -- Reconstruct the integer polynomials `(ψ₀, ψ₁, ψ₂, R₀, R₁)`.
  let ψ₀ : IntTernPoly := ∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (t ⟨idx.1, by omega⟩)
  let ψ₁ : IntTernPoly := ∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (t ⟨nψ + idx.1, by omega⟩)
  let ψ₂ : IntTernPoly := ∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (t ⟨2 * nψ + idx.1, by omega⟩)
  let R₀ : IntTernPoly := ∑ idx : Fin nR, MvPolynomial.monomial (e_R idx).1 (t ⟨3 * nψ + idx.1, by omega⟩)
  let R₁ : IntTernPoly := ∑ idx : Fin nR, MvPolynomial.monomial (e_R idx).1 (t ⟨3 * nψ + nR + idx.1, by omega⟩)
  have hψ₀_hom : ψ₀.IsHomogeneous m :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => isHomogeneous_monomial_of_mem_ternMonoms (e_ψ idx).2 _
  have hψ₁_hom : ψ₁.IsHomogeneous m :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => isHomogeneous_monomial_of_mem_ternMonoms (e_ψ idx).2 _
  have hψ₂_hom : ψ₂.IsHomogeneous m :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => isHomogeneous_monomial_of_mem_ternMonoms (e_ψ idx).2 _
  have hR₀_hom : R₀.IsHomogeneous (k * m + 1 - d) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => isHomogeneous_monomial_of_mem_ternMonoms (e_R idx).2 _
  have hR₁_hom : R₁.IsHomogeneous (k * m + 1 - d) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ => isHomogeneous_monomial_of_mem_ternMonoms (e_R idx).2 _
  -- Helper for extracting coefficients of `∑ idx, monomial (e_ψ idx).1 (f idx)`.
  have hcoeff_sum_ψ : ∀ (f : Fin nψ → ℤ) (e : Fin 3 →₀ ℕ),
      (∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (f idx)).coeff e =
        if h : e ∈ S_ψ then f (e_ψ.symm ⟨e, h⟩) else 0 := by
    intro f e
    rw [MvPolynomial.coeff_sum]
    by_cases h : e ∈ S_ψ
    · rw [dite_eq_left_of_eq_true (eq_true h), Finset.sum_eq_single (e_ψ.symm ⟨e, h⟩)]
      · simp
      · intro b _ hb
        have hne : (e_ψ b).1 ≠ e := fun hEq => hb (by
          apply e_ψ.injective
          apply Subtype.ext
          simpa using hEq)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      refine Finset.sum_eq_zero fun idx _ => ?_
      have hne : (e_ψ idx).1 ≠ e := fun hEq => h (hEq ▸ (e_ψ idx).2)
      simp [MvPolynomial.coeff_monomial, hne]
  have hmax_sum_ψ : ∀ (f : Fin nψ → ℤ) (Bnd : ℕ),
      (∀ idx : Fin nψ, (f idx).natAbs ≤ Bnd) →
      maxCoeff3 (∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (f idx)) ≤ Bnd := by
    intro f Bnd hf
    unfold maxCoeff3
    refine Finset.sup_le fun e _ => ?_
    rw [hcoeff_sum_ψ]
    split_ifs with h
    · exact hf _
    · simp
  -- Non-vanishing of `ψ₂` at `q₀`.
  have hψ₂_q₀ : MvPolynomial.eval q₀ (ψ₂.map (Int.castRingHom ℚ)) ≠ 0 := by
    have hhomQ : (ψ₂.map (Int.castRingHom ℚ)).IsHomogeneous m := hψ₂_hom.map (Int.castRingHom ℚ)
    rw [heval_q₀ _ hhomQ]
    have hct_eq : dotProduct c (fun col => (t col : ℚ)) =
        ∑ idx : Fin nψ, (ψ₂.map (Int.castRingHom ℚ)).coeff (e_ψ idx).1 *
          (q₀ 0 ^ (e_ψ idx).1 0 * q₀ 1 ^ (e_ψ idx).1 1 * q₀ 2 ^ (e_ψ idx).1 2) := by
      rw [dotProduct, hsum_N (fun col => c col * (t col : ℚ))]
      have h0 : ∑ idx : Fin nψ, c ⟨idx.1, by omega⟩ * (t ⟨idx.1, by omega⟩ : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_; simp [c, show idx.1 < 2 * nψ by omega]
      have h1 : ∑ idx : Fin nψ, c ⟨nψ + idx.1, by omega⟩ * (t ⟨nψ + idx.1, by omega⟩ : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_; simp [c, show nψ + idx.1 < 2 * nψ by omega]
      have h3 : ∑ idx : Fin nR, c ⟨3 * nψ + idx.1, by omega⟩ * (t ⟨3 * nψ + idx.1, by omega⟩ : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [c, show ¬ (3 * nψ + idx.1 < 2 * nψ) by omega, show ¬ (3 * nψ + idx.1 < 3 * nψ) by omega]
      have h4 : ∑ idx : Fin nR, c ⟨3 * nψ + nR + idx.1, by omega⟩ * (t ⟨3 * nψ + nR + idx.1, by omega⟩ : ℚ) = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [c, show ¬ (3 * nψ + nR + idx.1 < 2 * nψ) by omega, show ¬ (3 * nψ + nR + idx.1 < 3 * nψ) by omega]
      rw [h0, h1, h3, h4, zero_add, zero_add, add_zero, add_zero]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [MvPolynomial.coeff_map, Int.coe_castRingHom]
      have hψ₂_c : ψ₂.coeff (e_ψ idx).1 = t ⟨2 * nψ + idx.1, by omega⟩ := by
        rw [hcoeff_sum_ψ, dite_eq_left_of_eq_true (eq_true (e_ψ idx).2)]
        simp
      rw [hψ₂_c]
      have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
      have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
      have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
      simp only [c, hge1, hlt2, hsub, ↓reduceDIte]
      ring
    rw [← hct_eq]
    exact hct_ne
  -- Helper: expand `compose3 (∑ idx, monomial (e_ψ idx).1 (f idx)) P₀ P₁ P₂`.
  have hcomp_sum : ∀ (f : Fin nψ → ℤ),
      compose3 (∑ idx : Fin nψ, MvPolynomial.monomial (e_ψ idx).1 (f idx)) P₀ P₁ P₂ =
        ∑ idx : Fin nψ, MvPolynomial.C (f idx) * B_ψ idx := by
    intro f
    unfold compose3
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    rfl
  have hFR_sum : ∀ (f : Fin nR → ℤ),
      F * (∑ idx : Fin nR, MvPolynomial.monomial (e_R idx).1 (f idx)) =
        ∑ idx : Fin nR, MvPolynomial.C (f idx) * (F * MvPolynomial.monomial (e_R idx).1 (1 : ℤ)) := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hmon : MvPolynomial.monomial (e_R idx).1 (f idx) =
        MvPolynomial.C (f idx) * MvPolynomial.monomial (e_R idx).1 (1 : ℤ) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, mul_left_comm]
  -- Exact polynomial identity 0.
  have hEq0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 = F * R₀ := by
    have hL_hom : (compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0).IsHomogeneous (k * m + 1) :=
      ((isHomogeneous_compose3 hψ₀_hom hP₀_hom hP₁_hom hP₂_hom).mul (MvPolynomial.isHomogeneous_X ℤ 2)).sub
        ((isHomogeneous_compose3 hψ₂_hom hP₀_hom hP₁_hom hP₂_hom).mul (MvPolynomial.isHomogeneous_X ℤ 0))
    have hR_hom : (F * R₀).IsHomogeneous (k * m + 1) := by
      have hsum : d + (k * m + 1 - d) = k * m + 1 := by omega
      simpa [hsum] using hF_hom.mul hR₀_hom
    ext m_e
    by_cases hm : m_e ∈ S_eq
    · let i : Fin M_eq := e_eq.symm ⟨m_e, hm⟩
      have hmi : (e_eq i).1 = m_e := by simp [i]
      let row : Fin M_tot := ⟨i.1, by omega⟩
      have hAt_row : (A *ᵥ t) row = 0 := congr_fun hAt row
      simp only [Matrix.mulVec, dotProduct] at hAt_row
      rw [hsum_N (fun col => A row col * t col)] at hAt_row
      have hrow_lt : row.1 < M_eq := i.2
      have hb1 : ∑ idx : Fin nψ, A row ⟨nψ + idx.1, by omega⟩ * t ⟨nψ + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [A, hrow_lt, show ¬ (nψ + idx.1 < nψ) by omega, show nψ + idx.1 < 2 * nψ by omega]
      have hb4 : ∑ idx : Fin nR, A row ⟨3 * nψ + nR + idx.1, by omega⟩ * t ⟨3 * nψ + nR + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [A, hrow_lt, show ¬ (3 * nψ + nR + idx.1 < nψ) by omega,
          show ¬ (3 * nψ + nR + idx.1 < 2 * nψ) by omega,
          show ¬ (3 * nψ + nR + idx.1 < 3 * nψ) by omega,
          show ¬ (3 * nψ + nR + idx.1 < 3 * nψ + nR) by omega]
      rw [hb1, hb4, add_zero, add_zero] at hAt_row
      have hc0 : (compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2).coeff m_e =
          ∑ idx : Fin nψ, A row ⟨idx.1, by omega⟩ * t ⟨idx.1, by omega⟩ := by
        rw [hcomp_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hi_eq : (⟨row.1, hrow_lt⟩ : Fin M_eq) = i := rfl
        simp only [A, hrow_lt, idx.2, ↓reduceDIte, hi_eq, hmi]
        ring
      have hc2 : -(compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0).coeff m_e =
          ∑ idx : Fin nψ, A row ⟨2 * nψ + idx.1, by omega⟩ * t ⟨2 * nψ + idx.1, by omega⟩ := by
        rw [hcomp_sum, Finset.sum_mul, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hi_eq : (⟨row.1, hrow_lt⟩ : Fin M_eq) = i := rfl
        have hge0 : ¬ (2 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
        have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
        have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
        simp only [A, hrow_lt, hge0, hge1, hlt2, hsub, ↓reduceDIte, hi_eq, hmi]
        ring
      have hc3 : -(F * R₀).coeff m_e =
          ∑ idx : Fin nR, A row ⟨3 * nψ + idx.1, by omega⟩ * t ⟨3 * nψ + idx.1, by omega⟩ := by
        rw [hFR_sum, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [MvPolynomial.coeff_C_mul]
        have hi_eq : (⟨row.1, hrow_lt⟩ : Fin M_eq) = i := rfl
        have hge0 : ¬ (3 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + idx.1 < 3 * nψ) := by omega
        have hlt3 : 3 * nψ + idx.1 < 3 * nψ + nR := by omega
        have hsub : 3 * nψ + idx.1 - 3 * nψ = idx.1 := by omega
        simp only [A, hrow_lt, hge0, hge1, hge2, hlt3, hsub, ↓reduceDIte, hi_eq, hmi]
        ring
      rw [MvPolynomial.coeff_sub]
      linarith
    · have hL0 := MvPolynomial.notMem_support_iff.mp (fun h => hm (support_subset_ternMonoms hL_hom h))
      have hR0 := MvPolynomial.notMem_support_iff.mp (fun h => hm (support_subset_ternMonoms hR_hom h))
      rw [hL0, hR0]
  -- Exact polynomial identity 1.
  have hEq1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 = F * R₁ := by
    have hL_hom : (compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1).IsHomogeneous (k * m + 1) :=
      ((isHomogeneous_compose3 hψ₁_hom hP₀_hom hP₁_hom hP₂_hom).mul (MvPolynomial.isHomogeneous_X ℤ 2)).sub
        ((isHomogeneous_compose3 hψ₂_hom hP₀_hom hP₁_hom hP₂_hom).mul (MvPolynomial.isHomogeneous_X ℤ 1))
    have hR_hom : (F * R₁).IsHomogeneous (k * m + 1) := by
      have hsum : d + (k * m + 1 - d) = k * m + 1 := by omega
      simpa [hsum] using hF_hom.mul hR₁_hom
    ext m_e
    by_cases hm : m_e ∈ S_eq
    · let i : Fin M_eq := e_eq.symm ⟨m_e, hm⟩
      have hmi : (e_eq i).1 = m_e := by simp [i]
      let row : Fin M_tot := ⟨M_eq + i.1, by omega⟩
      have hAt_row : (A *ᵥ t) row = 0 := congr_fun hAt row
      simp only [Matrix.mulVec, dotProduct] at hAt_row
      rw [hsum_N (fun col => A row col * t col)] at hAt_row
      have hrow_ge : ¬ row.1 < M_eq := by simp [row]
      have hrow_sub : (⟨row.1 - M_eq, by omega⟩ : Fin M_eq) = i := by ext; simp [row]
      have hb0 : ∑ idx : Fin nψ, A row ⟨idx.1, by omega⟩ * t ⟨idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_; simp [A, hrow_ge, idx.2]
      have hb3 : ∑ idx : Fin nR, A row ⟨3 * nψ + idx.1, by omega⟩ * t ⟨3 * nψ + idx.1, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp [A, hrow_ge, show ¬ (3 * nψ + idx.1 < nψ) by omega,
          show ¬ (3 * nψ + idx.1 < 2 * nψ) by omega,
          show ¬ (3 * nψ + idx.1 < 3 * nψ) by omega,
          show 3 * nψ + idx.1 < 3 * nψ + nR by omega]
      rw [hb0, hb3, zero_add, add_zero] at hAt_row
      have hc1 : (compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2).coeff m_e =
          ∑ idx : Fin nψ, A row ⟨nψ + idx.1, by omega⟩ * t ⟨nψ + idx.1, by omega⟩ := by
        rw [hcomp_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hge0 : ¬ (nψ + idx.1 < nψ) := by omega
        have hlt1 : nψ + idx.1 < 2 * nψ := by omega
        have hsub : nψ + idx.1 - nψ = idx.1 := by omega
        simp only [A, hrow_ge, hge0, hlt1, hsub, ↓reduceDIte, hrow_sub, hmi]
        ring
      have hc2 : -(compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1).coeff m_e =
          ∑ idx : Fin nψ, A row ⟨2 * nψ + idx.1, by omega⟩ * t ⟨2 * nψ + idx.1, by omega⟩ := by
        rw [hcomp_sum, Finset.sum_mul, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [mul_assoc, MvPolynomial.coeff_C_mul]
        have hge0 : ¬ (2 * nψ + idx.1 < nψ) := by omega
        have hge1 : ¬ (2 * nψ + idx.1 < 2 * nψ) := by omega
        have hlt2 : 2 * nψ + idx.1 < 3 * nψ := by omega
        have hsub : 2 * nψ + idx.1 - 2 * nψ = idx.1 := by omega
        simp only [A, hrow_ge, hge0, hge1, hlt2, hsub, ↓reduceDIte, hrow_sub, hmi]
        ring
      have hc4 : -(F * R₁).coeff m_e =
          ∑ idx : Fin nR, A row ⟨3 * nψ + nR + idx.1, by omega⟩ * t ⟨3 * nψ + nR + idx.1, by omega⟩ := by
        rw [hFR_sum, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [MvPolynomial.coeff_C_mul]
        have hge0 : ¬ (3 * nψ + nR + idx.1 < nψ) := by omega
        have hge1 : ¬ (3 * nψ + nR + idx.1 < 2 * nψ) := by omega
        have hge2 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ) := by omega
        have hge3 : ¬ (3 * nψ + nR + idx.1 < 3 * nψ + nR) := by omega
        have hsub : 3 * nψ + nR + idx.1 - (3 * nψ + nR) = idx.1 := by omega
        simp only [A, hrow_ge, hge0, hge1, hge2, hge3, hsub, ↓reduceDIte, hrow_sub, hmi]
        ring
      rw [MvPolynomial.coeff_sub]
      linarith
    · have hL0 := MvPolynomial.notMem_support_iff.mp (fun h => hm (support_subset_ternMonoms hL_hom h))
      have hR0 := MvPolynomial.notMem_support_iff.mp (fun h => hm (support_subset_ternMonoms hR_hom h))
      rw [hL0, hR0]
  -- Pointwise recovery on `F = 0`.
  have hpointwise : ∀ x y z : ℤ, evalInt3 F x y z = 0 →
      evalInt3 ψ₀ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
        evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * x ∧
      evalInt3 ψ₁ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * z =
        evalInt3 ψ₂ (evalInt3 P₀ x y z) (evalInt3 P₁ x y z) (evalInt3 P₂ x y z) * y := by
    intro x y z hFxyz
    have hsub : ∀ p q, evalInt3 (p - q) x y z = evalInt3 p x y z - evalInt3 q x y z :=
      fun p q => map_sub (MvPolynomial.eval ![x, y, z]) p q
    have hmul : ∀ p q, evalInt3 (p * q) x y z = evalInt3 p x y z * evalInt3 q x y z :=
      fun p q => map_mul (MvPolynomial.eval ![x, y, z]) p q
    constructor
    · have h := congrArg (fun p => evalInt3 p x y z) hEq0
      rw [hsub, hmul, hmul, hmul, evalInt3_compose3, evalInt3_compose3,
        evalInt3_X0, evalInt3_X2, hFxyz, zero_mul] at h
      linarith
    · have h := congrArg (fun p => evalInt3 p x y z) hEq1
      rw [hsub, hmul, hmul, hmul, evalInt3_compose3, evalInt3_compose3,
        evalInt3_X1, evalInt3_X2, hFxyz, zero_mul] at h
      linarith
  refine ⟨ψ₀, ψ₁, ψ₂, R₀, R₁, hψ₀_hom, hψ₁_hom, hψ₂_hom, hR₀_hom, hR₁_hom,
    hψ₂_q₀, hEq0, hEq1, hpointwise, ?_, ?_, ?_⟩
  · exact hmax_sum_ψ _ _ (fun idx => ht_bound ⟨idx.1, by omega⟩)
  · exact hmax_sum_ψ _ _ (fun idx => ht_bound ⟨nψ + idx.1, by omega⟩)
  · exact hmax_sum_ψ _ _ (fun idx => ht_bound ⟨2 * nψ + idx.1, by omega⟩)

/-! ### 4. Explicit Polynomial Bit-Size Bound for Effective Birational Inverse -/

private lemma factorial_le_pow_self (N : ℕ) : N.factorial ≤ N ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (N + 1) ?_
    exact le_trans ih (Nat.pow_le_pow_left (Nat.le_succ N) N)

/-- Explicit polynomial bit-size bound for the Cramer height bound `N! * (max 1 H) ^ N` produced
by `cramer_int_kernel_avoiding_functional`, `cramer_int_kernel_basis`, and
`effective_birational_inverse`. -/
theorem size_le_of_birational_inverse_bound (N H : ℕ) :
    (N.factorial * (max 1 H) ^ N).size ≤ N * (N.size + (max 1 H).size + 2) + 2 := by
  have hfac : N.factorial.size ≤ N * N.size + 1 :=
    le_trans (Nat.size_le_size (factorial_le_pow_self N)) (nat_size_pow_le N N)
  have hpow : ((max 1 H) ^ N).size ≤ N * (max 1 H).size + 1 :=
    nat_size_pow_le (max 1 H) N
  calc
    (N.factorial * (max 1 H) ^ N).size
      ≤ N.factorial.size + ((max 1 H) ^ N).size := nat_size_mul_le _ _
    _ ≤ (N * N.size + 1) + (N * (max 1 H).size + 1) := Nat.add_le_add hfac hpow
    _ ≤ N * (N.size + (max 1 H).size + 2) + 2 := by nlinarith

end Smale5
