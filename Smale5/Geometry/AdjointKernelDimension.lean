/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointBitSizePoly

/-! # Dimension and descent of the adjoint space

Dimension estimates over the algebraic closure and descent to the rationals control the
kernel of the adjoint matrix.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix

private abbrev QbarK := AlgebraicNumbers
private abbrev QbarFunK := RatFunc AlgebraicNumbers

/-! ### 1. Exact Ternary Monomial Count -/

private lemma sum_range_sub_eq (m : ℕ) :
    (Finset.range (m + 1)).sum (fun a => m + 1 - a) = (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep :
        (Finset.range (m + 2)).sum (fun a => m + 2 - a) =
          (Finset.range (m + 1)).sum (fun a => (m + 1 - a) + 1) + 1 := by
      rw [Finset.sum_range_succ]
      have hsub : m + 2 - (m + 1) = 1 := by omega
      rw [hsub]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      omega
    rw [hstep, Finset.sum_add_distrib, ih]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hmul : (m + 1) * (m + 2) / 2 + (m + 1) + 1 =
        ((m + 1) * (m + 2) + 2 * (m + 2)) / 2 := by omega
    rw [hmul]
    congr 1
    ring

/-- Exact count of degree-`m` ternary monomials: `(ternMonoms m).card = (m + 1) * (m + 2) / 2`. -/
theorem card_ternMonoms_eq (m : ℕ) :
    (ternMonoms m).card = (m + 1) * (m + 2) / 2 := by
  unfold ternMonoms
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ternMonom p.1 p.2 (m - p.1 - p.2))
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)) := by
    intro p₁ _ p₂ _ heq
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    simp only [ternMonom_apply_zero, ternMonom_apply_one] at h0 h1
    exact Prod.ext h0 h1
  rw [Finset.card_image_of_injOn hinj]
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (m + 1)).sigma fun a => Finset.range (m + 1 - a)
  have hcard_eq :
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)).card =
        S.card := by
    refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [S, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      injection heq with h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      simp only [S, Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(q.1, q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · cases q; rfl
  rw [hcard_eq, Finset.card_sigma]
  simpa [Finset.card_range] using sum_range_sub_eq m

/-- At adjoint degree `k = d - 1` (`1 ≤ d`), `(ternMonoms (d - 1)).card = d * (d + 1) / 2`. -/
theorem card_ternMonoms_sub_one_eq {d : ℕ} (hd : 1 ≤ d) :
    (ternMonoms (d - 1)).card = d * (d + 1) / 2 := by
  rw [card_ternMonoms_eq]
  have h1 : d - 1 + 1 = d := by omega
  have h2 : d - 1 + 2 = d + 1 := by omega
  rw [h1, h2]

/-! ### 2. Field-Extension Invariance of Matrix Kernel Dimension -/

/-- Lifting a `K`-linearly independent family in `Fin n → K` along `algebraMap K L` produces an
`L`-linearly independent family in `Fin n → L`. -/
lemma linearIndependent_map_vec {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι : Type*} {n : ℕ} {v : ι → (Fin n → K)} (hv : LinearIndependent K v) :
    LinearIndependent L (fun i j => algebraMap K L (v i j)) := by
  let e := Module.Basis.ofVectorSpace K L
  rw [linearIndependent_iff']
  intro s c hc i hi
  apply e.repr.injective
  ext α
  rw [map_zero, Finsupp.zero_apply]
  have hcoord : ∑ k ∈ s, (e.repr (c k) α) • v k = 0 := by
    ext j
    have hcj : (∑ k ∈ s, c k • (fun j' => algebraMap K L (v k j'))) j = 0 := by
      rw [hc]; rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcj ⊢
    have hmap := congrArg (fun x => e.repr x α) hcj
    rw [map_zero, map_sum] at hmap
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hmap
    have hterm : ∀ k ∈ s, e.repr (c k * algebraMap K L (v k j)) α = e.repr (c k) α * v k j := by
      intro k _
      rw [mul_comm, ← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    rw [Finset.sum_congr rfl hterm] at hmap
    exact hmap
  exact (linearIndependent_iff'.mp hv s (fun k => e.repr (c k) α) hcoord) i hi

/-- For any field extension `K →+* L` and `M : Matrix (Fin m) (Fin n) K`,
`finrank K (ker M) = finrank L (ker (M.map (algebraMap K L)))`. -/
theorem finrank_ker_map_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin M)) =
      Module.finrank L (LinearMap.ker (Matrix.mulVecLin (M.map (algebraMap K L)))) := by
  let φ : K →+* L := algebraMap K L
  let M' : Matrix (Fin m) (Fin n) L := M.map φ
  -- Step 1: `finrank K (ker M) ≤ finrank L (ker M')`.
  have hker_le : Module.finrank K (LinearMap.ker (Matrix.mulVecLin M)) ≤
      Module.finrank L (LinearMap.ker (Matrix.mulVecLin M')) := by
    let r := Module.finrank K (LinearMap.ker (Matrix.mulVecLin M))
    let b := Module.finBasis K (LinearMap.ker (Matrix.mulVecLin M))
    have hli_amb : LinearIndependent K (fun i : Fin r => (b i : Fin n → K)) :=
      b.linearIndependent.map' (Submodule.subtype _) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hli_L : LinearIndependent L (fun i : Fin r => fun j => φ ((b i : Fin n → K) j)) :=
      linearIndependent_map_vec hli_amb
    have hmem_ker : ∀ i : Fin r, (fun j => φ ((b i : Fin n → K) j)) ∈
        LinearMap.ker (Matrix.mulVecLin M') := by
      intro i
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext row
      have hrow : ∑ j : Fin n, M row j * (b i : Fin n → K) j = 0 :=
        congrFun (LinearMap.mem_ker.mp (b i).2) row
      simp only [M', Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      calc ∑ j : Fin n, φ (M row j) * φ ((b i : Fin n → K) j)
          = φ (∑ j : Fin n, M row j * (b i : Fin n → K) j) := by rw [map_sum]; simp [map_mul]
        _ = φ 0 := by rw [hrow]
        _ = 0 := map_zero φ
    let v_ker : Fin r → LinearMap.ker (Matrix.mulVecLin M') :=
      fun i => ⟨fun j => φ ((b i : Fin n → K) j), hmem_ker i⟩
    have hli_ker : LinearIndependent L v_ker := by
      refine LinearIndependent.of_comp (Submodule.subtype _) ?_
      exact hli_L
    have hcard := hli_ker.fintype_card_le_finrank
    simpa [r] using hcard
  -- Step 2: `finrank K (range M) ≤ finrank L (range M')`.
  have hrange_le : Module.finrank K (LinearMap.range (Matrix.mulVecLin M)) ≤
      Module.finrank L (LinearMap.range (Matrix.mulVecLin M')) := by
    let s := Module.finrank K (LinearMap.range (Matrix.mulVecLin M))
    let b := Module.finBasis K (LinearMap.range (Matrix.mulVecLin M))
    have hli_amb : LinearIndependent K (fun i : Fin s => (b i : Fin m → K)) :=
      b.linearIndependent.map' (Submodule.subtype _) (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hli_L : LinearIndependent L (fun i : Fin s => fun j => φ ((b i : Fin m → K) j)) :=
      linearIndependent_map_vec hli_amb
    have hmem_range : ∀ i : Fin s, (fun j => φ ((b i : Fin m → K) j)) ∈
        LinearMap.range (Matrix.mulVecLin M') := by
      intro i
      rcases (b i).2 with ⟨x, hx⟩
      refine ⟨fun j => φ (x j), ?_⟩
      ext row
      have hrow : ∑ j : Fin n, M row j * x j = (b i : Fin m → K) row := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx row
      simp only [M', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc ∑ j : Fin n, φ (M row j) * φ (x j)
          = φ (∑ j : Fin n, M row j * x j) := by rw [map_sum]; simp [map_mul]
        _ = φ ((b i : Fin m → K) row) := by rw [hrow]
    let w_rng : Fin s → LinearMap.range (Matrix.mulVecLin M') :=
      fun i => ⟨fun j => φ ((b i : Fin m → K) j), hmem_range i⟩
    have hli_rng : LinearIndependent L w_rng := by
      refine LinearIndependent.of_comp (Submodule.subtype _) ?_
      exact hli_L
    have hcard := hli_rng.fintype_card_le_finrank
    simpa [s] using hcard
  -- Step 3: Rank-nullity forces both inequalities to be equalities.
  have hrn_K := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have hrn_L := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M')
  simp only [Module.finrank_fin_fun] at hrn_K hrn_L
  change Module.finrank K (LinearMap.ker (Matrix.mulVecLin M)) =
    Module.finrank L (LinearMap.ker (Matrix.mulVecLin M'))
  omega

/-- For any integer matrix `A : Matrix (Fin M) (Fin N) ℤ`, the `ℚ`-kernel dimension equals the
`ℚ̄`-kernel dimension. -/
theorem finrank_ker_intMap_qbar_eq_rat {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) :
    Module.finrank QbarK (LinearMap.ker (Matrix.mulVecLin (A.map (Int.castRingHom QbarK)))) =
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A.map (Int.castRingHom ℚ)))) := by
  have hmap : A.map (Int.castRingHom QbarK) =
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ QbarK) := by
    ext i j
    simp [Matrix.map_apply]
  rw [hmap]
  exact (finrank_ker_map_eq (K := ℚ) (L := QbarK) (A.map (Int.castRingHom ℚ))).symm

/-! ### 3. `ℚ̄`-Coefficient Ternary Forms and Evaluation Injectivity (`k < d`) -/

/-- Build a homogeneous degree-`k` ternary polynomial over `ℚ̄` from a coefficient vector indexed
by `Fin (ternMonoms k).card`. -/
noncomputable def ternPolyOfVecQbar (k : ℕ) (v : Fin (ternMonoms k).card → QbarK) :
    MvPolynomial (Fin 3) QbarK :=
  ∑ j : Fin (ternMonoms k).card, MvPolynomial.monomial (ternMonomEquiv k j).1 (v j)

lemma isHomogeneous_ternPolyOfVecQbar (k : ℕ) (v : Fin (ternMonoms k).card → QbarK) :
    (ternPolyOfVecQbar k v).IsHomogeneous k := by
  unfold ternPolyOfVecQbar
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  have hmem := (ternMonomEquiv k j).2
  rw [mem_ternMonoms_iff] at hmem
  intro e he
  rw [MvPolynomial.coeff_monomial] at he
  by_cases h : (ternMonomEquiv k j).1 = e
  · subst h
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simpa using hmem
  · simp [h] at he

lemma ternPolyOfVecQbar_add (k : ℕ) (v w : Fin (ternMonoms k).card → QbarK) :
    ternPolyOfVecQbar k (v + w) = ternPolyOfVecQbar k v + ternPolyOfVecQbar k w := by
  unfold ternPolyOfVecQbar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.add_apply, map_add]

lemma ternPolyOfVecQbar_smul (k : ℕ) (c : QbarK) (v : Fin (ternMonoms k).card → QbarK) :
    ternPolyOfVecQbar k (c • v) = MvPolynomial.C c * ternPolyOfVecQbar k v := by
  unfold ternPolyOfVecQbar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul_monomial]

lemma coeff_ternPolyOfVecQbar_of_idx (k : ℕ) (v : Fin (ternMonoms k).card → QbarK)
    (j : Fin (ternMonoms k).card) :
    (ternPolyOfVecQbar k v).coeff (ternMonomEquiv k j).1 = v j := by
  unfold ternPolyOfVecQbar
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j]
  · simp [MvPolynomial.coeff_monomial]
  · intro b _ hbj
    have hne : (ternMonomEquiv k b).1 ≠ (ternMonomEquiv k j).1 := fun h =>
      hbj ((ternMonomEquiv k).injective (Subtype.ext h))
    simp [MvPolynomial.coeff_monomial, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma ternPolyOfVecQbar_injective (k : ℕ) :
    Function.Injective (ternPolyOfVecQbar k) := by
  intro v w h
  ext j
  have := congrArg (fun P : MvPolynomial (Fin 3) QbarK => P.coeff (ternMonomEquiv k j).1) h
  rwa [coeff_ternPolyOfVecQbar_of_idx, coeff_ternPolyOfVecQbar_of_idx] at this

lemma ternPolyOfVecQbar_map_int (k : ℕ) (v : Fin (ternMonoms k).card → ℤ) :
    (ternPolyOfVec k v).map (Int.castRingHom QbarK) =
      ternPolyOfVecQbar k (fun j => (v j : QbarK)) := by
  unfold ternPolyOfVec ternPolyOfVecQbar
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [MvPolynomial.map_monomial]

/-- `totalDegree` of `dehomog3 P` is at most `k` when `P` is homogeneous of degree `k`. -/
private lemma totalDegree_dehomog3_le' {P : MvPolynomial (Fin 3) QbarK} {k : ℕ}
    (hP : P.IsHomogeneous k) : (dehomog3 P).totalDegree ≤ k := by
  unfold dehomog3
  conv_lhs => rw [P.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun e he => ?_)
  have hek : e 0 + e 1 + e 2 = k := by
    have h := hP (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at h
    simpa using h
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, mul_one,
    MvPolynomial.algebraMap_eq]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial]
  refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, id_eq]
  omega

/-- `totalDegree` of `a * b` in `MvPolynomial (Fin 2) QbarK` equals `a.totalDegree + b.totalDegree`
for nonzero `a, b`. -/
private lemma totalDegree_mul_eq_add' {a b : MvPolynomial (Fin 2) QbarK}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul a b)
  set da := a.totalDegree
  set db := b.totalDegree
  have ha_ne : a.homogeneousComponent da ≠ 0 := by
    intro h0
    have hmem : ∃ s ∈ a.support, s.sum (fun _ n => n) = da := by
      have hne : a.support.Nonempty := MvPolynomial.support_nonempty.mpr ha
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ n => n)
      exact ⟨s, hs, hmax.symm⟩
    rcases hmem with ⟨s, hs, hsd⟩
    have hc : (a.homogeneousComponent da).coeff s = a.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left]
      simpa [Finsupp.degree_apply, Finsupp.sum] using hsd
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hb_ne : b.homogeneousComponent db ≠ 0 := by
    intro h0
    have hmem : ∃ s ∈ b.support, s.sum (fun _ n => n) = db := by
      have hne : b.support.Nonempty := MvPolynomial.support_nonempty.mpr hb
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ n => n)
      exact ⟨s, hs, hmax.symm⟩
    rcases hmem with ⟨s, hs, hsd⟩
    have hc : (b.homogeneousComponent db).coeff s = b.coeff s := by
      rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left]
      simpa [Finsupp.degree_apply, Finsupp.sum] using hsd
    rw [h0, AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc.symm
  have hprod_ne : a.homogeneousComponent da * b.homogeneousComponent db ≠ 0 :=
    mul_ne_zero ha_ne hb_ne
  have hcomp_eq : (a * b).homogeneousComponent (da + db) =
      a.homogeneousComponent da * b.homogeneousComponent db := by
    ext e
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    by_cases hde : Finsupp.degree e = da + db
    · rw [ite_eq_left hde]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hu : Finsupp.degree u = da
      · have hv : Finsupp.degree v = db := by
          have : Finsupp.degree u + Finsupp.degree v = da + db := by rw [← map_add, huv, hde]
          omega
        rw [ite_eq_left hu, ite_eq_left hv]
      · rw [ite_eq_right hu, zero_mul]
        have hlt_or : Finsupp.degree u > da ∨ Finsupp.degree v > db := by
          have : Finsupp.degree u + Finsupp.degree v = da + db := by rw [← map_add, huv, hde]
          omega
        rcases hlt_or with hgt | hgt
        · have hu0 : a.coeff u = 0 := by
            by_contra hne
            have hle : Finsupp.degree u ≤ da := by
              simpa [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [hu0, zero_mul]
        · have hv0 : b.coeff v = 0 := by
            by_contra hne
            have hle : Finsupp.degree v ≤ db := by
              simpa [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [hv0, mul_zero]
    · rw [ite_eq_right hde]
      symm
      refine Finset.sum_eq_zero fun ⟨u, v⟩ huv => ?_
      rw [Finset.mem_antidiagonal] at huv
      have hne : Finsupp.degree u + Finsupp.degree v ≠ da + db := by
        rw [← map_add, huv]; exact hde
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hu : Finsupp.degree u = da
      · rw [ite_eq_right (by omega : Finsupp.degree v ≠ db), mul_zero]
      · rw [ite_eq_right hu, zero_mul]
  by_contra hlt
  push Not at hlt
  have hcomp0 : (a * b).homogeneousComponent (da + db) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (da + db) (a * b) hlt
  rw [hcomp_eq] at hcomp0
  exact hprod_ne hcomp0

/-- **Homogeneous Evaluation Injectivity on `C` for `k < d`**:
If `g` is absolutely irreducible of total degree `d` with `1 ≤ deg_X g`, `1 ≤ deg_Y g`,
`(A, B, C)` is a transcendental parametrization on `g = 0` with `C ≠ 0`, and
`P ∈ ℚ̄[X, Y, Z]` is homogeneous of degree `k < d`, then `P(A, B, C) = 0 → P = 0`. -/
theorem aeval_homog_eq_zero_of_lt_deg
    {g : IntBivPoly} {d k : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hk_lt : k < d)
    {A B C : Polynomial QbarK} (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarK (algebraMap (Polynomial QbarK) QbarFunK A /
        algebraMap (Polynomial QbarK) QbarFunK C) ∨
      Transcendental QbarK (algebraMap (Polynomial QbarK) QbarFunK B /
        algebraMap (Polynomial QbarK) QbarFunK C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarK) QbarFunK A / algebraMap (Polynomial QbarK) QbarFunK C,
        algebraMap (Polynomial QbarK) QbarFunK B / algebraMap (Polynomial QbarK) QbarFunK C]
      (toAlgClosure g) = 0)
    {P : MvPolynomial (Fin 3) QbarK} (hP : P.IsHomogeneous k)
    (hzero : MvPolynomial.aeval ![A, B, C] P = 0) :
    P = 0 := by
  let x := algebraMap (Polynomial QbarK) QbarFunK A / algebraMap (Polynomial QbarK) QbarFunK C
  let y := algebraMap (Polynomial QbarK) QbarFunK B / algebraMap (Polynomial QbarK) QbarFunK C
  have hP_zero : MvPolynomial.aeval ![x, y] (dehomog3 P) = 0 := by
    have haev_deh : MvPolynomial.aeval ![x, y] (dehomog3 P) = MvPolynomial.aeval ![x, y, 1] P := by
      unfold dehomog3
      have hcomp : (MvPolynomial.aeval ![x, y]).comp
          (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1,
            (1 : MvPolynomial (Fin 2) QbarK)]) = MvPolynomial.aeval ![x, y, 1] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp
      exact AlgHom.congr_fun hcomp P
    rw [haev_deh, aeval_homog_div_eq hP A B C hC_ne, hzero, map_zero, zero_div]
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  have hdvd : toAlgClosure g ∣ dehomog3 P :=
    Ideal.mem_span_singleton.mp (by rw [← hker, RingHom.mem_ker]; exact hP_zero)
  have hdeh_zero : dehomog3 P = 0 := by
    rcases hdvd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq, hq0, mul_zero]
    · exfalso
      have hg_ne : toAlgClosure g ≠ 0 := hg.ne_zero
      have hdeg_g : (toAlgClosure g).totalDegree = d := by
        rw [← hd]
        unfold toAlgClosure MvPolynomial.totalDegree
        rw [MvPolynomial.support_map_of_injective _ Int.cast_injective]
      have hdeg_mul : (toAlgClosure g * q).totalDegree =
          (toAlgClosure g).totalDegree + q.totalDegree :=
        totalDegree_mul_eq_add' hg_ne hq0
      have hdeg_le : (dehomog3 P).totalDegree ≤ k := totalDegree_dehomog3_le' hP
      rw [hq, hdeg_mul, hdeg_g] at hdeg_le
      omega
  exact eq_of_dehomog3_eq_of_isHomogeneous hP (MvPolynomial.isHomogeneous_zero _ _ _)
    (by simpa [dehomog3] using hdeh_zero)

/-- Vector form of homogeneous evaluation injectivity for `k < d`. -/
theorem ternPolyOfVecQbar_aeval_injective_of_lt_deg
    {g : IntBivPoly} {d k : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree = d) (hk_lt : k < d)
    {A B C : Polynomial QbarK} (hC_ne : C ≠ 0)
    (htrans : Transcendental QbarK (algebraMap (Polynomial QbarK) QbarFunK A /
        algebraMap (Polynomial QbarK) QbarFunK C) ∨
      Transcendental QbarK (algebraMap (Polynomial QbarK) QbarFunK B /
        algebraMap (Polynomial QbarK) QbarFunK C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarK) QbarFunK A / algebraMap (Polynomial QbarK) QbarFunK C,
        algebraMap (Polynomial QbarK) QbarFunK B / algebraMap (Polynomial QbarK) QbarFunK C]
      (toAlgClosure g) = 0) :
    Function.Injective (fun v : Fin (ternMonoms k).card → QbarK =>
      MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v)) := by
  intro v w h
  dsimp only at h
  have hsub : MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k (v - w)) = 0 := by
    have : v - w = v + (-1 : QbarK) • w := by ext j; simp [sub_eq_add_neg]
    rw [this, ternPolyOfVecQbar_add, ternPolyOfVecQbar_smul, map_add, map_mul,
      MvPolynomial.aeval_C, map_neg, map_one, h]
    ring
  have hP0 := aeval_homog_eq_zero_of_lt_deg hg hdegX hdegY hd hk_lt hC_ne htrans hon
    (isHomogeneous_ternPolyOfVecQbar k (v - w)) hsub
  have hv0 : v - w = 0 := ternPolyOfVecQbar_injective k (by simpa [ternPolyOfVecQbar] using hP0)
  exact sub_eq_zero.mp hv0

/-! ### 4. Quotient-by-Divisor Kernel Dimension Lower Bound -/

/-- The monic normalization `C D.leadingCoeff⁻¹ * D` of a nonzero polynomial `D ∈ ℚ̄[t]`. -/
noncomputable def monicNorm (D : Polynomial QbarK) : Polynomial QbarK :=
  Polynomial.C D.leadingCoeff⁻¹ * D

lemma monicNorm_monic {D : Polynomial QbarK} (hD : D ≠ 0) :
    (monicNorm D).Monic := by
  unfold monicNorm
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
  exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hD)

lemma monicNorm_natDegree {D : Polynomial QbarK} (hD : D ≠ 0) :
    (monicNorm D).natDegree = D.natDegree := by
  unfold monicNorm
  exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD))

lemma monicNorm_dvd_iff {D q : Polynomial QbarK} (hD : D ≠ 0) :
    monicNorm D ∣ q ↔ D ∣ q := by
  unfold monicNorm
  have hu : IsUnit (Polynomial.C D.leadingCoeff⁻¹ : Polynomial QbarK) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD)))
  exact hu.mul_left_dvd

/-- `ℚ̄`-linear map sending a degree-`k` ternary form vector `v` to the coefficient vector
(in `Fin D.natDegree → ℚ̄`) of the remainder of `P_v(A, B, C)` modulo the monic normalization
of `D`. -/
noncomputable def evalModDivisor (k : ℕ) (A B C D : Polynomial QbarK) :
    (Fin (ternMonoms k).card → QbarK) →ₗ[QbarK] (Fin D.natDegree → QbarK) where
  toFun v i := ((MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v)) %ₘ monicNorm D).coeff i.1
  map_add' v w := by
    ext i
    simp only [Pi.add_apply, ternPolyOfVecQbar_add, map_add, Polynomial.add_modByMonic,
      Polynomial.coeff_add]
  map_smul' c v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ternPolyOfVecQbar_smul, map_mul,
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, ← Polynomial.smul_eq_C_mul,
      Polynomial.smul_modByMonic, Polynomial.coeff_smul]

/-- Kernel characterization: `v ∈ ker (evalModDivisor k A B C D) ↔ D ∣ P_v(A, B, C)`. -/
theorem mem_ker_evalModDivisor_iff {k : ℕ} {A B C D : Polynomial QbarK} (hD : D ≠ 0)
    (v : Fin (ternMonoms k).card → QbarK) :
    v ∈ LinearMap.ker (evalModDivisor k A B C D) ↔
      D ∣ MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v) := by
  have hmon := monicNorm_monic hD
  set r := (MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v)) %ₘ monicNorm D
  have hdeg_lt : r.degree < (D.natDegree : WithBot ℕ) := by
    rw [← monicNorm_natDegree hD, ← Polynomial.degree_eq_natDegree hmon.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hmon
  rw [LinearMap.mem_ker, ← monicNorm_dvd_iff hD, ← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
  constructor
  · intro h
    ext n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < D.natDegree
    · exact congrFun h ⟨n, hn⟩
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      exact lt_of_lt_of_le hdeg_lt (Nat.cast_le.mpr (by omega))
  · intro hr0
    ext i
    change ((MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v)) %ₘ monicNorm D).coeff i.1 = 0
    rw [hr0, Polynomial.coeff_zero]

/-- **Quotient-by-Divisor Kernel Dimension Lower Bound**:
`(ternMonoms k).card ≤ finrank ℚ̄ (ker (evalModDivisor k A B C D)) + D.natDegree`. -/
theorem finrank_ker_evalModDivisor_ge (k : ℕ) (A B C D : Polynomial QbarK) :
    (ternMonoms k).card ≤
      Module.finrank QbarK (LinearMap.ker (evalModDivisor k A B C D)) + D.natDegree := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalModDivisor k A B C D)
  have hdom : Module.finrank QbarK (Fin (ternMonoms k).card → QbarK) = (ternMonoms k).card :=
    Module.finrank_fin_fun QbarK
  have hcod : Module.finrank QbarK (Fin D.natDegree → QbarK) = D.natDegree :=
    Module.finrank_fin_fun QbarK
  have hrng_le : Module.finrank QbarK (LinearMap.range (evalModDivisor k A B C D)) ≤
      Module.finrank QbarK (Fin D.natDegree → QbarK) :=
    Submodule.finrank_le (LinearMap.range (evalModDivisor k A B C D))
  omega

/-- **Rational Kernel Dimension Lower Bound from Divisor Inclusion**:
If an integer matrix `A_cond` vanishes on every degree-`k` ternary form over `ℚ̄` whose pullback
`P(A, B, C)` is divisible by `D`, then
`(ternMonoms k).card ≤ finrank ℚ (ker (A_cond.map (Int.castRingHom ℚ))) + D.natDegree`. -/
theorem finrank_ker_intMatrix_ge_of_divisor_sub_ker
    {k M_cond : ℕ} {A B C D : Polynomial QbarK} (hD : D ≠ 0)
    (A_cond : Matrix (Fin M_cond) (Fin (ternMonoms k).card) ℤ)
    (hsub : ∀ v : Fin (ternMonoms k).card → QbarK,
      D ∣ MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar k v) →
      (A_cond.map (Int.castRingHom QbarK)) *ᵥ v = 0) :
    (ternMonoms k).card ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom ℚ)))) +
        D.natDegree := by
  have hle_sub : LinearMap.ker (evalModDivisor k A B C D) ≤
      LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom QbarK))) := by
    intro v hv
    rw [mem_ker_evalModDivisor_iff hD] at hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hsub v hv
  have hfin_le : Module.finrank QbarK (LinearMap.ker (evalModDivisor k A B C D)) ≤
      Module.finrank QbarK (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom QbarK)))) :=
    Submodule.finrank_mono hle_sub
  have hdesc := finrank_ker_intMap_qbar_eq_rat A_cond
  have hdiv := finrank_ker_evalModDivisor_ge k A B C D
  omega

/-- **Adjoint Riemann-Roch Dimension Bound (`k = d - 1`, `d ≥ 3`)**:
If `2 * D.natDegree ≤ (d - 1) * (d - 2)` and the integer conductor matrix `A_cond` vanishes on
all degree-`(d - 1)` ternary forms over `ℚ̄` whose pullback is divisible by `D`, then
`2 * d - 1 ≤ finrank ℚ (ker (A_cond.map (Int.castRingHom ℚ)))`. -/
theorem finrank_ker_adjoint_ge_of_conductor_deg
    {d M_cond : ℕ} (hd3 : 3 ≤ d)
    {A B C D : Polynomial QbarK} (hD : D ≠ 0)
    (hdegD : 2 * D.natDegree ≤ (d - 1) * (d - 2))
    (A_cond : Matrix (Fin M_cond) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hsub : ∀ v : Fin (ternMonoms (d - 1)).card → QbarK,
      D ∣ MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) v) →
      (A_cond.map (Int.castRingHom QbarK)) *ᵥ v = 0) :
    2 * d - 1 ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom ℚ)))) := by
  have h1 := finrank_ker_intMatrix_ge_of_divisor_sub_ker hD A_cond hsub
  have hcard := card_ternMonoms_sub_one_eq (by omega : 1 ≤ d)
  have harith : (d - 1) * (d - 2) + 2 * (2 * d - 1) = d * (d + 1) := by
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ 2 * d by omega]
    ring
  omega

end Smale5
