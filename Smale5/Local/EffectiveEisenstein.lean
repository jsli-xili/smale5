import Smale5.Geometry.BranchHeightAndResultant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Denominators of algebraic power series

An effective form of Eisenstein's theorem converts bounds for initial coefficients into
common denominator bounds for a formal branch.
-/

namespace Smale5

open scoped BigOperators Classical
open Polynomial

private abbrev QbarEis := AlgebraicNumbers

/-!
## Section 1: Sylvester–Bézout Identity over Arbitrary Commutative Rings
-/

section SylvesterBezout

/-- Row-vector multiplication `∑ i, X^i * C (sylvester f g m n i j)` recovers `X^{j₁} * g` on the
first `m` columns and `X^{j₁} * f` on the last `n` columns. -/
private lemma sylvester_col_poly_eval {R : Type*} [CommRing R]
    {f g : R[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (j : Fin (m + n)) :
    ∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (Polynomial.sylvester f g m n i j) =
      j.addCases (fun j₁ => Polynomial.X ^ j₁.1 * g) (fun j₁ => Polynomial.X ^ j₁.1 * f) := by
  refine j.addCases (fun j₁ => ?_) (fun j₁ => ?_)
  · simp only [Fin.addCases_left]
    ext k
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
    have hterm : ∀ i : Fin (m + n),
        ((Polynomial.X : R[X]) ^ i.1 * Polynomial.C (Polynomial.sylvester f g m n i (Fin.castAdd n j₁))).coeff k =
        if i.1 = k then Polynomial.sylvester f g m n i (Fin.castAdd n j₁) else 0 := by
      intro i
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i.1 = k
      · simp [h]
      · have h' : k ≠ i.1 := fun hk => h hk.symm
        simp [h, h']
    simp_rw [hterm]
    by_cases hk : k < m + n
    · let i₀ : Fin (m + n) := ⟨k, hk⟩
      have huniq : ∀ i : Fin (m + n), i.1 = k ↔ i = i₀ := fun i =>
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, i₀, Polynomial.sylvester, Matrix.of_apply,
        Fin.addCases_left, Set.mem_Icc]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 h1.1
      · have hgt : n < k - j₁.1 := by omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hgt)).symm
      · rfl
    · have hno : ∀ i : Fin (m + n), i.1 ≠ k := fun i h => hk (h ▸ i.2)
      have hz : ∀ i : Fin (m + n),
          (if i.1 = k then Polynomial.sylvester f g m n i (Fin.castAdd n j₁) else 0) = 0 :=
        fun i => ite_eq_right (fun h => False.elim (hno i h))
      simp_rw [hz, Finset.sum_const_zero]
      split_ifs with hle
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k - j₁.1)
      · rfl
  · simp only [Fin.addCases_right]
    ext k
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
    have hterm : ∀ i : Fin (m + n),
        ((Polynomial.X : R[X]) ^ i.1 * Polynomial.C (Polynomial.sylvester f g m n i (Fin.natAdd m j₁))).coeff k =
        if i.1 = k then Polynomial.sylvester f g m n i (Fin.natAdd m j₁) else 0 := by
      intro i
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow]
      by_cases h : i.1 = k
      · simp [h]
      · have h' : k ≠ i.1 := fun hk => h hk.symm
        simp [h, h']
    simp_rw [hterm]
    by_cases hk : k < m + n
    · let i₀ : Fin (m + n) := ⟨k, hk⟩
      have huniq : ∀ i : Fin (m + n), i.1 = k ↔ i = i₀ := fun i =>
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp_rw [huniq]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, i₀, Polynomial.sylvester, Matrix.of_apply,
        Fin.addCases_right, Set.mem_Icc]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 h1.1
      · have hgt : m < k - j₁.1 := by omega
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hgt)).symm
      · rfl
    · have hno : ∀ i : Fin (m + n), i.1 ≠ k := fun i h => hk (h ▸ i.2)
      have hz : ∀ i : Fin (m + n),
          (if i.1 = k then Polynomial.sylvester f g m n i (Fin.natAdd m j₁) else 0) = 0 :=
        fun i => ite_eq_right (fun h => False.elim (hno i h))
      simp_rw [hz, Finset.sum_const_zero]
      split_ifs with hle
      · symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k - j₁.1)
      · rfl

/-- **Sylvester–Bézout Resultant Identity over Any Commutative Ring**:
For `f, g ∈ R[X]` with `f.natDegree ≤ m`, `g.natDegree ≤ n`, and `1 ≤ m + n`, there exist
`U, V ∈ R[X]` with `U.natDegree ≤ n - 1`, `V.natDegree ≤ m - 1`, and
`U * f + V * g = Polynomial.C (Polynomial.resultant f g m n)`. -/
theorem sylvester_bezout_identity {R : Type*} [CommRing R]
    {f g : R[X]} {m n : ℕ} (hmn : 1 ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    ∃ U V : R[X],
      U.natDegree ≤ n - 1 ∧
      V.natDegree ≤ m - 1 ∧
      U * f + V * g = Polynomial.C (Polynomial.resultant f g m n) := by
  let M : Matrix (Fin (m + n)) (Fin (m + n)) R := Polynomial.sylvester f g m n
  let adjM : Matrix (Fin (m + n)) (Fin (m + n)) R := M.adjugate
  let z₀ : Fin (m + n) := ⟨0, hmn⟩
  let V : R[X] := ∑ j₁ : Fin m, Polynomial.C (adjM (Fin.castAdd n j₁) z₀) * Polynomial.X ^ j₁.1
  let U : R[X] := ∑ j₁ : Fin n, Polynomial.C (adjM (Fin.natAdd m j₁) z₀) * Polynomial.X ^ j₁.1
  refine ⟨U, V, ?_, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j₁ _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j₁ _ => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)
  · -- Compute `U * f + V * g` via `M * adjM = det M • 1`
    have hmul : M * adjM = M.det • (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) :=
      Matrix.mul_adjugate M
    have hrow : ∀ i : Fin (m + n),
        ∑ j : Fin (m + n), M i j * adjM j z₀ = if i = z₀ then M.det else 0 := by
      intro i
      have h := congrFun (congrFun hmul i) z₀
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hsum_split :
        U * f + V * g =
        ∑ j : Fin (m + n),
          (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j)) *
            Polynomial.C (adjM j z₀) := by
      rw [Fin.sum_univ_add]
      have h1 : V * g = ∑ j₁ : Fin m,
          (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i (Fin.castAdd n j₁))) *
            Polynomial.C (adjM (Fin.castAdd n j₁) z₀) := by
        dsimp only [V]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j₁ _
        rw [sylvester_col_poly_eval hf hg (Fin.castAdd n j₁), Fin.addCases_left]
        ring
      have h2 : U * f = ∑ j₁ : Fin n,
          (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i (Fin.natAdd m j₁))) *
            Polynomial.C (adjM (Fin.natAdd m j₁) z₀) := by
        dsimp only [U]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j₁ _
        rw [sylvester_col_poly_eval hf hg (Fin.natAdd m j₁), Fin.addCases_right]
        ring
      rw [h1, h2, add_comm]
    rw [hsum_split]
    calc ∑ j : Fin (m + n),
            (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j)) *
              Polynomial.C (adjM j z₀)
        = ∑ j : Fin (m + n), ∑ i : Fin (m + n),
            (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j * adjM j z₀) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul]; ring
      _ = ∑ i : Fin (m + n), ∑ j : Fin (m + n),
            (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j * adjM j z₀) := Finset.sum_comm
      _ = ∑ i : Fin (m + n),
            (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (∑ j : Fin (m + n), M i j * adjM j z₀) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, map_sum]
      _ = ∑ i : Fin (m + n),
            (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (if i = z₀ then M.det else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrow i]
      _ = (Polynomial.X : R[X]) ^ z₀.1 * Polynomial.C M.det := by
          have hite : ∀ i : Fin (m + n),
              (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (if i = z₀ then M.det else 0) =
              if i = z₀ then (Polynomial.X : R[X]) ^ z₀.1 * Polynomial.C M.det else 0 := by
            intro i
            split_ifs with h
            · subst h; rfl
            · simp
          simp_rw [hite, Finset.sum_ite_eq']
          simp
      _ = Polynomial.C (Polynomial.resultant f g m n) := by
          simp [z₀, M, Polynomial.resultant]

/-- **Integral-Coefficient Sylvester–Bézout over `QbarEis[s][Y]`**:
If every coefficient `(f.coeff j).coeff k` and `(g.coeff j).coeff k` is an algebraic integer,
then the Bézout cofactors `U, V ∈ QbarEis[s][Y]` also have algebraic-integer coefficients. -/
theorem sylvester_bezout_isIntegral
    {f g : Polynomial (Polynomial QbarEis)} {m n : ℕ}
    (hmn : 1 ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hf_int : ∀ j k, IsIntegral ℤ ((f.coeff j).coeff k))
    (hg_int : ∀ j k, IsIntegral ℤ ((g.coeff j).coeff k)) :
    ∃ U V : Polynomial (Polynomial QbarEis),
      U.natDegree ≤ n - 1 ∧
      V.natDegree ≤ m - 1 ∧
      (∀ j k, IsIntegral ℤ ((U.coeff j).coeff k)) ∧
      (∀ j k, IsIntegral ℤ ((V.coeff j).coeff k)) ∧
      U * f + V * g = Polynomial.C (Polynomial.resultant f g m n) := by
  let O := integralClosure ℤ QbarEis
  let ι : O →+* QbarEis := O.subtype
  let ιP : Polynomial O →+* Polynomial QbarEis := Polynomial.mapRingHom ι
  let ιPP : Polynomial (Polynomial O) →+* Polynomial (Polynomial QbarEis) := Polynomial.mapRingHom ιP
  -- Lift `f` and `g` to `Polynomial (Polynomial O)`
  let liftPoly : ∀ p : Polynomial QbarEis, (∀ k, IsIntegral ℤ (p.coeff k)) → Polynomial O :=
    fun p hp => ∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial k (⟨p.coeff k, hp k⟩ : O)
  have hliftPoly_map : ∀ (p : Polynomial QbarEis) (hp : ∀ k, IsIntegral ℤ (p.coeff k)),
      ιP (liftPoly p hp) = p := by
    intro p hp
    ext k
    simp only [ιP, Polynomial.coe_mapRingHom, liftPoly, Polynomial.map_sum,
      Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_ite_eq']
      simp [hk]; rfl
    · rw [Finset.sum_ite_eq']
      simp [hk]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let fO : Polynomial (Polynomial O) :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (liftPoly (f.coeff j) (hf_int j))
  let gO : Polynomial (Polynomial O) :=
    ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (liftPoly (g.coeff j) (hg_int j))
  have hfO_deg : fO.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact le_trans (Polynomial.natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)
  have hgO_deg : gO.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact le_trans (Polynomial.natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)
  have hfO_map : ιPP fO = f := by
    apply Polynomial.ext; intro j
    simp only [ιPP, Polynomial.coe_mapRingHom, fO, Polynomial.map_sum,
      Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < m + 1
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hj, ↓reduceIte]
      exact hliftPoly_map (f.coeff j) (hf_int j)
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range, hj, ↓reduceIte]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hgO_map : ιPP gO = g := by
    apply Polynomial.ext; intro j
    simp only [ιPP, Polynomial.coe_mapRingHom, gO, Polynomial.map_sum,
      Polynomial.map_monomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j < n + 1
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr hj, ↓reduceIte]
      exact hliftPoly_map (g.coeff j) (hg_int j)
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range, hj, ↓reduceIte]
      symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨UO, VO, hUO_deg, hVO_deg, hbezO⟩ := sylvester_bezout_identity hmn hfO_deg hgO_deg
  refine ⟨ιPP UO, ιPP VO, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans Polynomial.natDegree_map_le hUO_deg
  · exact le_trans Polynomial.natDegree_map_le hVO_deg
  · intro j k
    change IsIntegral ℤ (((UO.map ιP).coeff j).coeff k)
    rw [Polynomial.coeff_map]
    change IsIntegral ℤ (((UO.coeff j).map ι).coeff k)
    rw [Polynomial.coeff_map]
    exact ((UO.coeff j).coeff k).2
  · intro j k
    change IsIntegral ℤ (((VO.map ιP).coeff j).coeff k)
    rw [Polynomial.coeff_map]
    change IsIntegral ℤ (((VO.coeff j).map ι).coeff k)
    rw [Polynomial.coeff_map]
    exact ((VO.coeff j).coeff k).2
  · have hmap := congrArg ιPP hbezO
    rw [map_add, map_mul, map_mul, hfO_map, hgO_map] at hmap
    have hres : ιPP (Polynomial.C (Polynomial.resultant fO gO m n)) =
        Polynomial.C (Polynomial.resultant f g m n) := by
      change (Polynomial.C (Polynomial.resultant fO gO m n)).map ιP = _
      rw [Polynomial.map_C]
      congr 1
      have hrm := Polynomial.resultant_map_map (f := fO) (g := gO) (m := m) (n := n) ιP
      have h1 : fO.map ιP = f := hfO_map
      have h2 : gO.map ιP = g := hgO_map
      rw [h1, h2] at hrm
      exact hrm.symm
    rw [hres] at hmap
    exact hmap

end SylvesterBezout

/-!
## Section 2: Effective Algebraic-Integer Denominator Inversion and Monic Normalization
-/

section DenominatorInversion

/-- **Effective Algebraic-Integer Inversion**:
If `α ∈ QbarEis` is a nonzero algebraic integer (`IsIntegral ℤ α`) with
`Module.finrank ℚ ℚ⟮α⟯ ≤ m_α` (`1 ≤ m_α`) and `‖σ α‖ ≤ B` for every `σ : QbarEis →+* ℂ` (`1 ≤ B`),
then there exists a positive integer `D : ℕ` (`1 ≤ D`, `D ≤ B ^ m_α`) such that
`IsIntegral ℤ ((D : QbarEis) / α)`. -/
theorem exists_int_denom_div_algInt {m_α B : ℕ} (_hm : 1 ≤ m_α) (hB : 1 ≤ B)
    {α : QbarEis} (hα_ne : α ≠ 0) (hα_int : IsIntegral ℤ α)
    (hα_deg : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set QbarEis)) ≤ m_α)
    (hα_norm : ∀ σ : QbarEis →+* ℂ, ‖σ α‖ ≤ (B : ℝ)) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ B ^ m_α ∧ IsIntegral ℤ ((D : QbarEis) / α) := by
  set pZ : ℤ[X] := minpoly ℤ α
  have hpZ_monic : pZ.Monic := minpoly.monic hα_int
  have hpZ_deg_pos : 1 ≤ pZ.natDegree := by
    have hpos : 0 < pZ.natDegree := minpoly.natDegree_pos hα_int
    omega
  have hpZ_deg_le : pZ.natDegree ≤ m_α := by
    have hrat_eq : minpoly ℚ α = pZ.map (Int.castRingHom ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int
    have hrat_deg : (minpoly ℚ α).natDegree = pZ.natDegree := by
      rw [hrat_eq, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    have hfin := IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α))
    omega
  have hpZ_eval : (pZ.map (Int.castRingHom QbarEis)).eval α = 0 := by
    have h : Polynomial.aeval α pZ = 0 := minpoly.aeval ℤ α
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
    exact h
  -- Constant term `a₀ = pZ.coeff 0` is nonzero because `pZ` is irreducible and `α ≠ 0`
  have ha0_ne : pZ.coeff 0 ≠ 0 := by
    intro h0
    have hXdvd : Polynomial.X ∣ pZ := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨q, hq⟩ := hXdvd
    have hirr : Irreducible pZ := minpoly.irreducible hα_int
    rcases hirr.isUnit_or_isUnit hq with hX | hqU
    · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hX
      simp at hdeg
    · have hqdeg := Polynomial.natDegree_eq_zero_of_isUnit hqU
      have hqne : q ≠ 0 := hqU.ne_zero
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hqdeg
      have h1 : (pZ.map (Int.castRingHom QbarEis)).eval α =
          α * ((q.coeff 0 : ℤ) : QbarEis) := by
        rw [hq, hqC, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        simp
      rw [h1] at hpZ_eval
      have hqc : ((q.coeff 0 : ℤ) : QbarEis) ≠ 0 := by
        intro hcz
        have : q.coeff 0 = 0 := Int.cast_eq_zero.mp hcz
        exact hqne (by rw [hqC, this, map_zero])
      exact hα_ne ((mul_eq_zero.mp hpZ_eval).resolve_right hqc)
  set D : ℕ := (pZ.coeff 0).natAbs
  have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr ha0_ne
  -- Bound `D ≤ B ^ m_α` via complex roots of `pZ`
  have hD_le : D ≤ B ^ m_α := by
    set pC : ℂ[X] := pZ.map (Int.castRingHom ℂ)
    have hpC_monic : pC.Monic := hpZ_monic.map (Int.castRingHom ℂ)
    have hpC_deg : pC.natDegree = pZ.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) pZ
    have hsplit := IsAlgClosed.splits pC
    have hprod_roots : pC = (pC.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
      have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit.natDegree_eq_card_roots.symm
      rw [hpC_monic.leadingCoeff, map_one, one_mul] at h1
      exact h1.symm
    have hcoeff0 : pC.coeff 0 = (pC.roots.map fun r => -r).prod := by
      have hev := congrArg (Polynomial.eval 0) hprod_roots
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map] at hev
      simpa [Function.comp] using hev
    have hnorm_a0 : (D : ℝ) = ‖pC.coeff 0‖ := by
      have h1 : pC.coeff 0 = ((pZ.coeff 0 : ℤ) : ℂ) := by simp [pC]
      rw [h1, Complex.norm_intCast]
      simp [D]
    -- Every root `r ∈ pC.roots` is `σ α` for some `σ : QbarEis →+* ℂ`, hence `‖r‖ ≤ B`
    have hroot_norm : ∀ r ∈ pC.roots, ‖r‖ ≤ (B : ℝ) := by
      intro r hr
      have hr0 : pC.eval r = 0 := Polynomial.isRoot_of_mem_roots hr
      -- Lift `r` via `QbarEis` embedding
      set ιC : QbarEis →ₐ[ℚ] ℂ := IsAlgClosed.lift
      have hpQ : minpoly ℚ α = pZ.map (Int.castRingHom ℚ) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int
      -- `r` is algebraic over `ℚ`, so it lies in the image of `ιC`
      have hpC_ne : pC ≠ 0 := hpC_monic.ne_zero
      have hp_qbar_split := IsAlgClosed.splits (pZ.map (Int.castRingHom QbarEis))
      have hpC_eq_map : pC = (pZ.map (Int.castRingHom QbarEis)).map ιC.toRingHom := by
        dsimp only [pC]
        rw [Polynomial.map_map]
        congr 1
        apply RingHom.ext; intro n; simp
      have hr_img : ∃ r₀ : QbarEis, ιC r₀ = r ∧ (pZ.map (Int.castRingHom QbarEis)).eval r₀ = 0 := by
        have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
          hp_qbar_split.natDegree_eq_card_roots.symm
        have hmonQ : (pZ.map (Int.castRingHom QbarEis)).Monic := hpZ_monic.map _
        rw [hmonQ.leadingCoeff, map_one, one_mul] at h1
        have h2 := congrArg (Polynomial.map ιC.toRingHom) h1
        rw [← hpC_eq_map, Polynomial.map_multiset_prod, Multiset.map_map] at h2
        have h3 := congrArg (Polynomial.eval r) h2
        rw [hr0, Polynomial.eval_multiset_prod, Multiset.map_map] at h3
        have h0mem := Multiset.prod_eq_zero_iff.mp h3
        rcases Multiset.mem_map.mp h0mem with ⟨r₀, hr₀_mem, hx0⟩
        have hsub0 : r - ιC r₀ = 0 := by
          simpa [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hx0
        refine ⟨r₀, (sub_eq_zero.mp hsub0).symm, Polynomial.isRoot_of_mem_roots hr₀_mem⟩
      obtain ⟨r₀, hr₀_eq, hr₀_root⟩ := hr_img
      have hmin_root : ((minpoly ℚ α).map (algebraMap ℚ QbarEis)).eval r₀ = 0 := by
        rw [hpQ, Polynomial.map_map]
        have hcomp : (algebraMap ℚ QbarEis).comp (Int.castRingHom ℚ) = Int.castRingHom QbarEis := by
          apply RingHom.ext; intro n; simp
        rw [hcomp]
        exact hr₀_root
      obtain ⟨σ₀, hσ₀⟩ := exists_algHom_qbar_of_minpoly_root α hmin_root
      have hnorm := hα_norm (ιC.toRingHom.comp σ₀.toRingHom)
      simpa [RingHom.comp_apply, hσ₀, hr₀_eq] using hnorm
    have hnorm_prod : ‖pC.coeff 0‖ ≤ (B : ℝ) ^ pC.roots.card := by
      rw [hcoeff0]
      have hgen : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖r‖ ≤ (B : ℝ)) →
          ‖(s.map fun r => -r).prod‖ ≤ (B : ℝ) ^ s.card := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul, norm_neg]
          exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
            (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
            (norm_nonneg _) (by positivity)
      exact hgen pC.roots hroot_norm
    have hcard_le : pC.roots.card ≤ m_α := by
      rw [← hsplit.natDegree_eq_card_roots, hpC_deg]
      exact hpZ_deg_le
    have hB_pow : (B : ℝ) ^ pC.roots.card ≤ (B : ℝ) ^ m_α :=
      pow_le_pow_right₀ (by exact_mod_cast hB) hcard_le
    have hreal : (D : ℝ) ≤ ((B ^ m_α : ℕ) : ℝ) := by
      rw [Nat.cast_pow, hnorm_a0]
      exact le_trans hnorm_prod hB_pow
    exact_mod_cast hreal
  -- Prove `IsIntegral ℤ ((D : QbarEis) / α)` using `pZ(α) = 0`
  have hdiv_int : IsIntegral ℤ ((D : QbarEis) / α) := by
    -- Write `pZ = C (pZ.coeff 0) + X * q` where `q = pZ.divX`
    have hsplit : pZ = Polynomial.C (pZ.coeff 0) + Polynomial.X * pZ.divX := by
      ext k
      cases k with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_divX]
    have hev := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom QbarEis)).eval α) hsplit
    rw [hpZ_eval, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hev
    have ha0_div : ((pZ.coeff 0 : ℤ) : QbarEis) / α =
        -((pZ.divX.map (Int.castRingHom QbarEis)).eval α) := by
      rw [div_eq_iff hα_ne]
      have : ((pZ.coeff 0 : ℤ) : QbarEis) + α * (pZ.divX.map (Int.castRingHom QbarEis)).eval α = 0 :=
        hev.symm
      linear_combination this
    have hq_int : IsIntegral ℤ ((pZ.divX.map (Int.castRingHom QbarEis)).eval α) := by
      rw [Polynomial.eval_eq_sum_range]
      refine IsIntegral.sum _ fun k _ => ?_
      rw [Polynomial.coeff_map]
      exact (isIntegral_intCast (n := pZ.divX.coeff k)).mul (hα_int.pow k)
    have hneg_int : IsIntegral ℤ (((pZ.coeff 0 : ℤ) : QbarEis) / α) := by
      rw [ha0_div]
      exact hq_int.neg
    rcases Int.natAbs_eq (pZ.coeff 0) with hpos | hneg
    · have hcast : (D : QbarEis) = ((pZ.coeff 0 : ℤ) : QbarEis) := by
        have h1 := congrArg (Int.cast : ℤ → QbarEis) hpos
        simpa [D] using h1.symm
      rw [hcast]
      exact hneg_int
    · have hcast : (D : QbarEis) = -((pZ.coeff 0 : ℤ) : QbarEis) := by
        have h1 := congrArg (Int.cast : ℤ → QbarEis) hneg
        have h2 : ((pZ.coeff 0 : ℤ) : QbarEis) = -(D : QbarEis) := by simpa [D] using h1
        rw [h2, neg_neg]
      rw [hcast, neg_div]
      exact hneg_int.neg
  exact ⟨D, hD_pos, hD_le, hdiv_int⟩

/-- Monicization of a degree-`d` polynomial `G(s, Y)` with constant leading coefficient `c_Y`
and denominator `L`: `monicizeBivPoly d L c_Y G = ∑_{j=0}^d (L * c_Y)^{d - j} * G_j * Y^j`
(after scaling by `L`, so `Gt(s, (L * c_Y) * Y) = (L * c_Y)^d / c_Y * G(s, Y)`). -/
noncomputable def monicizeBivPoly (d L : ℕ) (c_Y : ℤ) (G : Polynomial (Polynomial QbarEis)) :
    Polynomial (Polynomial QbarEis) :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j
      (if j = d then 1
       else Polynomial.C (((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) * G.coeff j)

lemma monicizeBivPoly_coeff (d L : ℕ) (c_Y : ℤ) (G : Polynomial (Polynomial QbarEis)) (j : ℕ) :
    (monicizeBivPoly d L c_Y G).coeff j =
      if j < d then
        Polynomial.C (((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) * G.coeff j
      else if j = d then 1
      else 0 := by
  unfold monicizeBivPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hj : j < d + 1
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hj, ↓reduceIte]
    by_cases hlt : j < d
    · have hne : j ≠ d := by omega
      simp [hlt, hne]
    · have heq : j = d := by omega
      simp [heq]
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, hj, ↓reduceIte]
    have h1 : ¬ j < d := by omega
    have h2 : j ≠ d := by omega
    simp [h1, h2]

lemma monicizeBivPoly_natDegree {d L : ℕ} {c_Y : ℤ} {G : Polynomial (Polynomial QbarEis)} :
    (monicizeBivPoly d L c_Y G).natDegree = d := by
  apply le_antisymm
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact le_trans (Polynomial.natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [monicizeBivPoly_coeff]
    simp

lemma monicizeBivPoly_monic {d L : ℕ} {c_Y : ℤ} {G : Polynomial (Polynomial QbarEis)} :
    (monicizeBivPoly d L c_Y G).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicizeBivPoly_natDegree, monicizeBivPoly_coeff]
  simp

lemma monicizeBivPoly_isIntegral {d L : ℕ} {c_Y : ℤ} {G : Polynomial (Polynomial QbarEis)}
    (hG_int : ∀ j k, IsIntegral ℤ ((L : QbarEis) * (G.coeff j).coeff k)) (j k : ℕ) :
    IsIntegral ℤ (((monicizeBivPoly d L c_Y G).coeff j).coeff k) := by
  rw [monicizeBivPoly_coeff]
  split_ifs with hlt heq
  · rw [Polynomial.coeff_C_mul]
    have hcast : (((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) * (G.coeff j).coeff k =
        (((L * c_Y : ℤ) ^ (d - 1 - j) : ℤ) : QbarEis) * ((L : QbarEis) * (G.coeff j).coeff k) := by
      push_cast; ring
    rw [hcast]
    exact (isIntegral_intCast (n := _)).mul (hG_int j k)
  · rw [Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · simp [isIntegral_zero]

lemma monicizeBivPoly_eval_scale {d L : ℕ} {c_Y : ℤ} {G : Polynomial (Polynomial QbarEis)}
    (hd : 1 ≤ d) (hG_deg : G.natDegree = d) (hG_lc : G.coeff d = Polynomial.C (c_Y : QbarEis))
    (p : Polynomial QbarEis) :
    (monicizeBivPoly d L c_Y G).eval (Polynomial.C ((L * c_Y : ℤ) : QbarEis) * p) =
      Polynomial.C (((L * c_Y : ℤ) ^ (d - 1) * (L : ℤ) : ℤ) : QbarEis) * G.eval p := by
  rw [Polynomial.eval_eq_sum_range, monicizeBivPoly_natDegree,
    Polynomial.eval_eq_sum_range, hG_deg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [monicizeBivPoly_coeff]
  by_cases hlt : j < d
  · simp only [hlt, ↓reduceIte]
    rw [mul_pow (Polynomial.C ((L * c_Y : ℤ) : QbarEis)) p j, ← map_pow Polynomial.C]
    have hpow : (((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) *
        ((L * c_Y : ℤ) : QbarEis) ^ j =
        (((L * c_Y : ℤ) ^ (d - 1) * (L : ℤ) : ℤ) : QbarEis) := by
      push_cast
      have hadd : d - 1 - j + j = d - 1 := by omega
      calc ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - j) * (L : QbarEis) *
              ((L : QbarEis) * (c_Y : QbarEis)) ^ j
          = ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - j + j) * (L : QbarEis) := by
            rw [pow_add]; ring
        _ = ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1) * (L : QbarEis) := by rw [hadd]
    calc Polynomial.C (((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) * G.coeff j *
            (Polynomial.C (((L * c_Y : ℤ) : QbarEis) ^ j) * p ^ j)
        = Polynomial.C ((((L * c_Y : ℤ) ^ (d - 1 - j) * (L : ℤ) : ℤ) : QbarEis) *
            ((L * c_Y : ℤ) : QbarEis) ^ j) * (G.coeff j * p ^ j) := by
          rw [map_mul]; ring
      _ = Polynomial.C (((L * c_Y : ℤ) ^ (d - 1) * (L : ℤ) : ℤ) : QbarEis) * (G.coeff j * p ^ j) := by
          rw [hpow]
  · have hjeq : j = d := by omega
    subst hjeq
    simp only [lt_self_iff_false, ↓reduceIte, one_mul, hG_lc]
    rw [mul_pow (Polynomial.C ((L * c_Y : ℤ) : QbarEis)) p j, ← map_pow Polynomial.C, ← mul_assoc, ← map_mul]
    congr 2
    push_cast
    have hd1 : j - 1 + 1 = j := by omega
    calc ((L : QbarEis) * (c_Y : QbarEis)) ^ j
        = ((L : QbarEis) * (c_Y : QbarEis)) ^ (j - 1 + 1) := by rw [hd1]
      _ = ((L : QbarEis) * (c_Y : QbarEis)) ^ (j - 1) * ((L : QbarEis) * (c_Y : QbarEis)) := by
          rw [pow_succ]
      _ = ((L : QbarEis) * (c_Y : QbarEis)) ^ (j - 1) * (L : QbarEis) * (c_Y : QbarEis) := by ring

end DenominatorInversion

/-!
## Section 3: Exact Newton–Hensel Tail Integrality and Unramified Effective Eisenstein
-/

section NewtonTail

/-- Evaluate a polynomial `P(s, Y) ∈ QbarEis[s][Y]` at `seqTrunc y M`:
the `k`-th coefficient depends only on `y 0, …, y k` (for `k < M`), and if every
`(P.coeff j).coeff r` is an algebraic integer and `D * y i` is an algebraic integer for `i ≤ k`,
then `D ^ P.natDegree * (P.eval (seqTrunc y M)).coeff k` is an algebraic integer. -/
lemma eval_seqTrunc_coeff_isIntegral
    {P : Polynomial (Polynomial QbarEis)} {y : ℕ → QbarEis} {D M k : ℕ}
    (hP_int : ∀ j r, IsIntegral ℤ ((P.coeff j).coeff r))
    (hy_int : ∀ i ≤ k, IsIntegral ℤ ((D : QbarEis) * y i)) :
    IsIntegral ℤ ((D : QbarEis) ^ P.natDegree * (P.eval (seqTrunc y M)).coeff k) := by
  -- First prove `IsIntegral ℤ (D^j * ((seqTrunc y M)^j).coeff r)` for all `j` and `r ≤ k`
  have hpow_int : ∀ j r, r ≤ k → IsIntegral ℤ ((D : QbarEis) ^ j * ((seqTrunc y M) ^ j).coeff r) := by
    intro j
    induction j with
    | zero =>
      intro r _
      rw [pow_zero, pow_zero, one_mul, Polynomial.coeff_one]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    | succ j ih =>
      intro r hr
      rw [pow_succ', pow_succ', Polynomial.coeff_mul, Finset.mul_sum]
      refine IsIntegral.sum _ fun x hx => ?_
      have hx_sum := Finset.mem_antidiagonal.mp hx
      have h1 : IsIntegral ℤ ((D : QbarEis) * (seqTrunc y M).coeff x.1) := by
        rw [seqTrunc_coeff]
        split_ifs
        · exact hy_int x.1 (by omega)
        · rw [mul_zero]; exact isIntegral_zero
      have h2 : IsIntegral ℤ ((D : QbarEis) ^ j * ((seqTrunc y M) ^ j).coeff x.2) :=
        ih x.2 (by omega)
      have hmul : (D : QbarEis) * (D : QbarEis) ^ j * ((seqTrunc y M).coeff x.1 * ((seqTrunc y M) ^ j).coeff x.2) =
          ((D : QbarEis) * (seqTrunc y M).coeff x.1) *
            ((D : QbarEis) ^ j * ((seqTrunc y M) ^ j).coeff x.2) := by ring
      rw [hmul]
      exact h1.mul h2
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine IsIntegral.sum _ fun j hj => ?_
  have hj_le : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Polynomial.coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun x hx => ?_
  have hx_sum := Finset.mem_antidiagonal.mp hx
  have hsplit : (D : QbarEis) ^ P.natDegree = (D : QbarEis) ^ (P.natDegree - j) * (D : QbarEis) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj_le]
  rw [hsplit]
  have hre : (D : QbarEis) ^ (P.natDegree - j) * (D : QbarEis) ^ j *
      ((P.coeff j).coeff x.1 * ((seqTrunc y M) ^ j).coeff x.2) =
      (D : QbarEis) ^ (P.natDegree - j) * (P.coeff j).coeff x.1 *
        ((D : QbarEis) ^ j * ((seqTrunc y M) ^ j).coeff x.2) := by ring
  rw [hre]
  exact (((isIntegral_natCast (a := _)).pow _).mul (hP_int j x.1)).mul (hpow_int j x.2 (by omega))

/-- For any polynomial `P : QbarEis[s][Y]`, `(P.eval (seqTrunc y M)).coeff k` is independent of
`M` as soon as `k < M`. -/
lemma eval_seqTrunc_coeff_stable (P : Polynomial (Polynomial QbarEis)) (y : ℕ → QbarEis)
    {k M₁ M₂ : ℕ} (h1 : k < M₁) (h2 : k < M₂) :
    (P.eval (seqTrunc y M₁)).coeff k = (P.eval (seqTrunc y M₂)).coeff k := by
  have hdiff : (Polynomial.X : Polynomial QbarEis) ^ (k + 1) ∣ seqTrunc y M₁ - seqTrunc y M₂ := by
    rw [Polynomial.X_pow_dvd_iff]
    intro r hr
    rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
    simp only [show r < M₁ by omega, show r < M₂ by omega, ↓reduceIte, sub_self]
  have hdvd_eval : seqTrunc y M₁ - seqTrunc y M₂ ∣ P.eval (seqTrunc y M₁) - P.eval (seqTrunc y M₂) :=
    Polynomial.sub_dvd_eval_sub (seqTrunc y M₁) (seqTrunc y M₂) P
  have hXk := dvd_trans hdiff hdvd_eval
  have h0 := (Polynomial.X_pow_dvd_iff.mp hXk) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Taylor Expansion Identity for `P.eval (a + b)` in `R[X]`**:
`P.eval (a + b) = P.eval a + P.derivative.eval a * b + b ^ 2 * Q` where `Q` is an explicit
`ℤ`-linear combination of `a^i * b^j * P.coeff r` (with `i + j + 2 = r`), hence preserves
algebraic-integer coefficients. -/
private lemma poly_eval_add_taylor_quad {R : Type*} [CommRing R] (P : R[X]) (a b : R) :
    ∃ Q : R,
      P.eval (a + b) = P.eval a + P.derivative.eval a * b + b ^ 2 * Q ∧
      ∀ (S : Subring R), (∀ r, P.coeff r ∈ S) → a ∈ S → b ∈ S → Q ∈ S := by
  -- Prove for each monomial `c * (a + b)^r` using the binomial expansion
  have hpow : ∀ r : ℕ, ∃ q : R,
      (a + b) ^ r = a ^ r + (r : R) * a ^ (r - 1) * b + b ^ 2 * q ∧
      ∀ (S : Subring R), a ∈ S → b ∈ S → q ∈ S := by
    intro r
    induction r with
    | zero =>
      refine ⟨0, by simp, fun S _ _ => S.zero_mem⟩
    | succ r ih =>
      obtain ⟨q, hq, hqS⟩ := ih
      cases r with
      | zero =>
        refine ⟨0, by simp, fun S _ _ => S.zero_mem⟩
      | succ r =>
        refine ⟨(r + 1 : R) * a ^ r + q * (a + b), ?_, fun S ha hb => ?_⟩
        · have h1 : (a + b) ^ (r + 2) = (a + b) ^ (r + 1) * (a + b) := pow_succ _ _
          rw [h1, hq]
          push_cast
          ring
        · exact S.add_mem (S.mul_mem (S.add_mem (natCast_mem S _) S.one_mem) (S.pow_mem ha _))
            (S.mul_mem (hqS S ha hb) (S.add_mem ha hb))
  choose q_pow hq_pow hq_powS using hpow
  refine ⟨∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * q_pow r, ?_, fun S hP ha hb => ?_⟩
  · rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.eval_eq_sum_range]
    have hder : ∑ i ∈ Finset.range (P.derivative.natDegree + 1), P.derivative.coeff i * a ^ i =
        ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * ((r : R) * a ^ (r - 1)) := by
      have hlen : P.derivative.natDegree + 1 ≤ P.natDegree + 1 := by
        have := Polynomial.natDegree_derivative_le P; omega
      -- Sum over `r = 0..P.natDegree`
      cases hd : P.natDegree with
      | zero =>
        have hP0 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
        rw [hP0]; simp
      | succ d =>
        have hder_le : P.derivative.natDegree ≤ d := by
          have := Polynomial.natDegree_derivative_le P; omega
        have hsum1 : ∑ i ∈ Finset.range (P.derivative.natDegree + 1), P.derivative.coeff i * a ^ i =
            ∑ i ∈ Finset.range (d + 1), P.derivative.coeff i * a ^ i := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni => ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
            have := Finset.mem_range.mp hi
            have : ¬ i < P.derivative.natDegree + 1 := fun h => hni (Finset.mem_range.mpr h)
            omega), zero_mul]
        rw [hsum1]
        rw [Finset.sum_range_succ' (fun r => P.coeff r * ((r : R) * a ^ (r - 1)))]
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
        apply Finset.sum_congr rfl
        intro i _
        rw [Polynomial.coeff_derivative]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hder, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [hq_pow r]
    ring
  · exact S.sum_mem fun r _ => S.mul_mem (hP r) (hq_powS r S ha hb)

/-- **Exact Newton–Hensel Tail Integrality Theorem**:
Let `Gt ∈ QbarEis[s][Y]` be a polynomial of `Y`-degree `d ≥ 1` with algebraic-integer coefficients
(`∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k)`), whose resultant `Δ = Gt.resultant Gt.derivative d (d-1)`
has lowest nonzero `s`-term `δ_ν = Δ.coeff ν ≠ 0` (`∀ k < ν, Δ.coeff k = 0`), with `D_R ≥ 1`
satisfying `IsIntegral ℤ ((D_R : QbarEis) / δ_ν)`.
Let `y : ℕ → QbarEis` be a formal power-series root (`∀ M, X^M ∣ Gt.eval (seqTrunc y M)`).
Then:
1. `Gt.derivative.eval (seqTrunc y (ν + 1))` has a nonzero coefficient at some smallest `μ ≤ ν`,
   with `β := (Gt.derivative.eval (seqTrunc y (ν + 1))).coeff μ ≠ 0`.
2. For any `D_μ ≥ 1` such that `IsIntegral ℤ ((D_μ : QbarEis) * y n)` for all `n ≤ ν`,
   we have `IsIntegral ℤ (((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β)`, AND for every `m : ℕ`:
   `IsIntegral ℤ (((D_μ ^ d * (D_μ ^ (2 * d - 1) * D_R) ^ (2 * m + 1) : ℕ) : QbarEis) * y (μ + 1 + m))`. -/
theorem eisenstein_tail_isIntegral
    {d ν D_R : ℕ} (hd : 1 ≤ d) (hDR : 1 ≤ D_R)
    {G : Polynomial (Polynomial QbarEis)}
    (hG_deg : G.natDegree = d)
    (hG_int : ∀ j k, IsIntegral ℤ ((G.coeff j).coeff k))
    (hR_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hR_below : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hDR_div : IsIntegral ℤ ((D_R : QbarEis) / (G.resultant G.derivative d (d - 1)).coeff ν))
    {y : ℕ → QbarEis}
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ μ : ℕ, μ ≤ ν ∧
      let β := (G.derivative.eval (seqTrunc y (ν + 1))).coeff μ
      β ≠ 0 ∧
      (∀ k < μ, (G.derivative.eval (seqTrunc y (ν + 1))).coeff k = 0) ∧
      ∀ (D_μ : ℕ), 1 ≤ D_μ →
        (∀ n ≤ ν, IsIntegral ℤ ((D_μ : QbarEis) * y n)) →
        IsIntegral ℤ (((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β) ∧
        ∀ m : ℕ,
          IsIntegral ℤ
            ((((D_μ ^ (2 * d - 1) * D_R) ^ (2 * m + 1) : ℕ) : QbarEis) *
              y (μ + 1 + m)) := by
  have hGder_deg : G.derivative.natDegree ≤ d - 1 := by
    have := Polynomial.natDegree_derivative_le G; omega
  have hGder_int : ∀ j k, IsIntegral ℤ ((G.derivative.coeff j).coeff k) := by
    intro j k
    rw [Polynomial.coeff_derivative]
    have hC : ((j : Polynomial QbarEis) + 1) = Polynomial.C ((j + 1 : ℕ) : QbarEis) := by
      simp [Polynomial.C_add]
    rw [hC, Polynomial.coeff_mul_C]
    exact (hG_int (j + 1) k).mul (isIntegral_natCast (a := _))
  -- Step 1: Sylvester–Bézout gives integral `U, V` with `U * G + V * G' = C Δ`
  obtain ⟨U, V, _hU_deg, hV_deg, _hU_int, hV_int, hbez⟩ :=
    sylvester_bezout_isIntegral (m := d) (n := d - 1) (by omega) (le_of_eq hG_deg)
      hGder_deg hG_int hGder_int
  set Δ : Polynomial QbarEis := G.resultant G.derivative d (d - 1)
  set P_ν : Polynomial QbarEis := seqTrunc y (ν + 1)
  -- Evaluate `U * G + V * G' = C Δ` at `P_ν` modulo `X^(ν + 1)`
  have hVG_mod : (V.eval P_ν * G.derivative.eval P_ν).coeff ν = Δ.coeff ν := by
    have hev := congrArg (Polynomial.eval P_ν) hbez
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C] at hev
    have hUG : (U.eval P_ν * G.eval P_ν).coeff ν = 0 :=
      Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hroot (ν + 1)) _) ν (Nat.lt_succ_self ν)
    have hc := congrArg (fun p : Polynomial QbarEis => p.coeff ν) hev
    rw [Polynomial.coeff_add, hUG, zero_add] at hc
    exact hc
  -- Therefore `G.derivative.eval P_ν` has a nonzero coefficient at some index `≤ ν`
  have hex_nz : ∃ k, k ≤ ν ∧ (G.derivative.eval P_ν).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Polynomial.coeff_mul] at hVG_mod
    have h0 : ∑ x ∈ Finset.antidiagonal ν, (V.eval P_ν).coeff x.1 * (G.derivative.eval P_ν).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_le : x.2 ≤ ν := by have := Finset.mem_antidiagonal.mp hx; omega
      rw [hall x.2 hx_le, mul_zero]
    exact hR_ne (hVG_mod.symm.trans h0)
  let μ : ℕ := Nat.find hex_nz
  have hμ_spec : μ ≤ ν ∧ (G.derivative.eval P_ν).coeff μ ≠ 0 := Nat.find_spec hex_nz
  have hμ_le : μ ≤ ν := hμ_spec.1
  have hβ_ne : (G.derivative.eval P_ν).coeff μ ≠ 0 := hμ_spec.2
  have hμ_below : ∀ k < μ, (G.derivative.eval P_ν).coeff k = 0 := fun k hk => by
    by_contra hne
    exact Nat.find_min hex_nz hk ⟨by omega, hne⟩
  refine ⟨μ, hμ_le, hβ_ne, hμ_below, ?_⟩
  intro D_μ hDμ_pos hy_init
  set β : QbarEis := (G.derivative.eval P_ν).coeff μ
  -- Step 2: Prove `V_{ν - μ} * β = δ_ν` and hence `IsIntegral ℤ (D_R * D_μ^(d-1) / β)`
  have hV_below : ∀ k < ν - μ, (V.eval P_ν).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk_lt
      -- Coefficient of `X^(k + μ)` in `V.eval P_ν * G'.eval P_ν` equals `Δ.coeff (k + μ) = 0`
      have hkm_lt : k + μ < ν := by omega
      have hVG_k : (V.eval P_ν * G.derivative.eval P_ν).coeff (k + μ) = 0 := by
        have hev := congrArg (Polynomial.eval P_ν) hbez
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C] at hev
        have hUG : (U.eval P_ν * G.eval P_ν).coeff (k + μ) = 0 :=
          Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (hroot (ν + 1)) _) (k + μ) (by omega)
        have hc := congrArg (fun p : Polynomial QbarEis => p.coeff (k + μ)) hev
        rw [Polynomial.coeff_add, hUG, zero_add] at hc
        exact hc.trans (hR_below (k + μ) hkm_lt)
      rw [Polynomial.coeff_mul] at hVG_k
      have hsingle : ∑ x ∈ Finset.antidiagonal (k + μ),
          (V.eval P_ν).coeff x.1 * (G.derivative.eval P_ν).coeff x.2 =
          (V.eval P_ν).coeff k * β := by
        have hmem : (k, μ) ∈ Finset.antidiagonal (k + μ) := Finset.mem_antidiagonal.mpr rfl
        rw [Finset.sum_eq_single (k, μ)]
        · intro x hx hne
          have hxsum := Finset.mem_antidiagonal.mp hx
          by_cases hx2 : x.2 < μ
          · rw [hμ_below x.2 hx2, mul_zero]
          · have hx1 : x.1 < k := by
              by_contra hge
              exact hne (Prod.ext (by omega) (by omega))
            rw [ih x.1 hx1 (by omega), zero_mul]
        · intro hnot; exact False.elim (hnot hmem)
      rw [hsingle] at hVG_k
      exact (mul_eq_zero.mp hVG_k).resolve_right hβ_ne
  have hVβ_eq : (V.eval P_ν).coeff (ν - μ) * β = Δ.coeff ν := by
    rw [← hVG_mod, Polynomial.coeff_mul]
    have hmem : (ν - μ, μ) ∈ Finset.antidiagonal ν := Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (ν - μ, μ)]
    · intro x hx hne
      have hxsum := Finset.mem_antidiagonal.mp hx
      by_cases hx2 : x.2 < μ
      · rw [hμ_below x.2 hx2, mul_zero]
      · have hx1 : x.1 < ν - μ := by
          by_contra hge
          exact hne (Prod.ext (by omega) (by omega))
        rw [hV_below x.1 hx1, zero_mul]
    · intro hnot; exact False.elim (hnot hmem)
  have hV_int_coeff : IsIntegral ℤ ((D_μ : QbarEis) ^ (d - 1) * (V.eval P_ν).coeff (ν - μ)) := by
    have h1 := eval_seqTrunc_coeff_isIntegral (P := V) (y := y) (D := D_μ) (M := ν + 1) (k := ν - μ)
      hV_int (fun i hi => hy_init i (by omega))
    have hsplit : (D_μ : QbarEis) ^ (d - 1) =
        (D_μ : QbarEis) ^ (d - 1 - V.natDegree) * (D_μ : QbarEis) ^ V.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hV_deg]
    rw [hsplit, mul_assoc]
    exact ((isIntegral_natCast (a := _)).pow _).mul h1
  have hDβ_div : IsIntegral ℤ (((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β) := by
    have hΔ_ne : Δ.coeff ν ≠ 0 := hR_ne
    have heq : (((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β) =
        ((D_R : QbarEis) / Δ.coeff ν) * ((D_μ : QbarEis) ^ (d - 1) * (V.eval P_ν).coeff (ν - μ)) := by
      rw [div_eq_iff hβ_ne]
      push_cast
      symm
      calc (D_R : QbarEis) / Δ.coeff ν * ((D_μ : QbarEis) ^ (d - 1) * (V.eval P_ν).coeff (ν - μ)) * β
          = (D_R : QbarEis) * (D_μ : QbarEis) ^ (d - 1) * (((V.eval P_ν).coeff (ν - μ) * β) / Δ.coeff ν) := by
            ring
        _ = (D_R : QbarEis) * (D_μ : QbarEis) ^ (d - 1) * (Δ.coeff ν / Δ.coeff ν) := by rw [hVβ_eq]
        _ = (D_R : QbarEis) * (D_μ : QbarEis) ^ (d - 1) := by rw [div_self hΔ_ne, mul_one]
    rw [heq]
    exact hDR_div.mul hV_int_coeff
  refine ⟨hDβ_div, ?_⟩
  -- Step 3: Strong induction on `m` for `y (μ + 1 + m)` using Taylor expansion around `seqTrunc y (μ + 1 + m)`.
  set D_β : ℕ := D_R * D_μ ^ (d - 1)
  set E : ℕ := D_μ ^ (2 * d - 1) * D_R
  have hE_eq : E = D_μ ^ d * D_β := by
    dsimp only [E, D_β]
    have : d + (d - 1) = 2 * d - 1 := by omega
    calc D_μ ^ (2 * d - 1) * D_R = D_μ ^ (d + (d - 1)) * D_R := by rw [this]
      _ = D_μ ^ d * (D_R * D_μ ^ (d - 1)) := by rw [pow_add]; ring
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    -- Split the truncation at degree μ + 1 + m. The shifted tail starts with the coefficient
    -- to be estimated.
    set M : ℕ := 2 * μ + m + 2
    set a : Polynomial QbarEis := seqTrunc y (μ + 1 + m)
    set b : Polynomial QbarEis := seqTrunc y M - a
    have hab : a + b = seqTrunc y M := add_sub_cancel a (seqTrunc y M)
    -- `X ^ (μ + 1 + m) ∣ b` and `b.coeff (μ + 1 + m) = y (μ + 1 + m)`
    have hb_dvd : (Polynomial.X : Polynomial QbarEis) ^ (μ + 1 + m) ∣ b := by
      rw [Polynomial.X_pow_dvd_iff]
      intro r hr
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
      simp only [show r < M by omega, hr, ↓reduceIte, sub_self]
    have hb_lead : b.coeff (μ + 1 + m) = y (μ + 1 + m) := by
      rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff]
      simp only [show μ + 1 + m < M by omega, lt_self_iff_false, ↓reduceIte, sub_zero]
    -- Apply Taylor expansion `G.eval (a + b) = G.eval a + G'.eval a * b + b^2 * Q`
    obtain ⟨Q, hQ_eq, _⟩ := poly_eval_add_taylor_quad G a b
    -- Extract the coefficient of `X ^ (2 * μ + 1 + m)`.
    -- 1. `(G.eval (a + b)).coeff (2 * μ + 1 + m) = 0` since `X ^ M ∣ G.eval (seqTrunc y M)` and `2*μ+1+m < M`
    have hLHS0 : (G.eval (a + b)).coeff (2 * μ + 1 + m) = 0 := by
      rw [hab]
      exact Polynomial.X_pow_dvd_iff.mp (hroot M) (2 * μ + 1 + m) (by omega)
    -- 2. `(b ^ 2 * Q).coeff (2 * μ + 1 + m) = 0` since `X ^ (2 * (μ + 1 + m)) ∣ b ^ 2` and `2*μ+1+m < 2*(μ+1+m)`
    have hQ0 : (b ^ 2 * Q).coeff (2 * μ + 1 + m) = 0 := by
      have hb2 : (Polynomial.X : Polynomial QbarEis) ^ (2 * (μ + 1 + m)) ∣ b ^ 2 := by
        rw [show 2 * (μ + 1 + m) = (μ + 1 + m) + (μ + 1 + m) by omega, pow_add, sq]
        exact mul_dvd_mul hb_dvd hb_dvd
      exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hb2 Q) (2 * μ + 1 + m) (by omega)
    -- 3. `(G'.eval a * b).coeff (2 * μ + 1 + m) = β * y (μ + 1 + m)`.
    have hGa_below : ∀ k < μ, (G.derivative.eval a).coeff k = 0 := fun k hk => by
      rw [eval_seqTrunc_coeff_stable G.derivative y (by omega : k < μ + 1 + m) (by omega : k < ν + 1)]
      exact hμ_below k hk
    have hGa_μ : (G.derivative.eval a).coeff μ = β := by
      rw [eval_seqTrunc_coeff_stable G.derivative y (by omega : μ < μ + 1 + m) (by omega : μ < ν + 1)]
    have hGb_coeff : (G.derivative.eval a * b).coeff (2 * μ + 1 + m) = β * y (μ + 1 + m) := by
      rw [Polynomial.coeff_mul]
      have hmem : (μ, μ + 1 + m) ∈ Finset.antidiagonal (2 * μ + 1 + m) :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [Finset.sum_eq_single (μ, μ + 1 + m)]
      · rw [hGa_μ, hb_lead]
      · intro x hx hne
        have hxsum := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 < μ
        · rw [hGa_below x.1 hx1, zero_mul]
        · have hx2 : x.2 < μ + 1 + m := by
            by_contra hge
            exact hne (Prod.ext (by omega) (by omega))
          have hbx2 : b.coeff x.2 = 0 := Polynomial.X_pow_dvd_iff.mp hb_dvd x.2 hx2
          rw [hbx2, mul_zero]
      · intro hnot; exact False.elim (hnot hmem)
    -- Therefore `β * y (μ + 1 + m) = - (G.eval a).coeff (2 * μ + 1 + m)`.
    have hrec : β * y (μ + 1 + m) = -(G.eval a).coeff (2 * μ + 1 + m) := by
      have hc := congrArg (fun p : Polynomial QbarEis => p.coeff (2 * μ + 1 + m)) hQ_eq
      rw [hLHS0, Polynomial.coeff_add, Polynomial.coeff_add, hGb_coeff, hQ0, add_zero] at hc
      linear_combination -hc
    -- Weighted integrality of `a ^ r` using `W k := if k ≤ μ then 0 else min (2 * m) (2 * (k - μ) - 1)`
    let W : ℕ → ℕ := fun k => if k ≤ μ then 0 else min (2 * m) (2 * (k - μ) - 1)
    have hW_add : ∀ k₁ k₂ : ℕ, k₁ ≤ μ + m → k₁ + k₂ ≤ 2 * μ + 1 + m →
        W k₁ + W k₂ ≤ W (k₁ + k₂) := by
      intro k₁ k₂ hk1 hsum
      dsimp only [W]
      split_ifs <;> omega
    have hE_pos : 1 ≤ E := Nat.mul_pos (Nat.pow_pos hDμ_pos) hDR
    have ha_int : ∀ k : ℕ, IsIntegral ℤ ((D_μ : QbarEis) * (E : QbarEis) ^ W k * a.coeff k) := by
      intro k
      rw [seqTrunc_coeff]
      split_ifs with hk
      · by_cases hkμ : k ≤ μ
        · have hWk : W k = 0 := by simp [W, hkμ]
          rw [hWk, pow_zero, mul_one]
          exact hy_init k (by omega)
        · have hlt : k - (μ + 1) < m := by omega
          have hkeq : μ + 1 + (k - (μ + 1)) = k := by omega
          have hWk : W k = 2 * (k - (μ + 1)) + 1 := by
            dsimp only [W]
            rw [ite_eq_right (fun h => False.elim (hkμ h))]
            omega
          have hih := ih (k - (μ + 1)) hlt
          rw [hkeq] at hih
          rw [hWk, mul_assoc]
          have hih' : IsIntegral ℤ ((E : QbarEis) ^ (2 * (k - (μ + 1)) + 1) * y k) := by
            simpa [E] using hih
          exact (isIntegral_natCast (a := _)).mul hih'
      · rw [mul_zero]; exact isIntegral_zero
    have hpow_int : ∀ r k : ℕ, k ≤ 2 * μ + 1 + m →
        IsIntegral ℤ ((D_μ : QbarEis) ^ r * (E : QbarEis) ^ W k * (a ^ r).coeff k) := by
      intro r
      induction r with
      | zero =>
        intro k _
        rw [pow_zero, pow_zero, one_mul, Polynomial.coeff_one]
        split_ifs
        · exact ((isIntegral_natCast (a := _)).pow _).mul isIntegral_one
        · rw [mul_zero]; exact isIntegral_zero
      | succ r ihr =>
        intro k hk
        rw [pow_succ', pow_succ', Polynomial.coeff_mul, Finset.mul_sum]
        refine IsIntegral.sum _ fun x hx => ?_
        have hxsum := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 ≤ μ + m
        · have hle := hW_add x.1 x.2 hx1 (by omega)
          rw [hxsum] at hle
          have h1 := ha_int x.1
          have h2 := ihr x.2 (by omega)
          have hsplit : (E : QbarEis) ^ W k =
              (E : QbarEis) ^ (W k - (W x.1 + W x.2)) * ((E : QbarEis) ^ W x.1 * (E : QbarEis) ^ W x.2) := by
            rw [← pow_add (E : QbarEis) (W x.1) (W x.2), ← pow_add, Nat.sub_add_cancel hle]
          have hre : (D_μ : QbarEis) * (D_μ : QbarEis) ^ r * (E : QbarEis) ^ W k *
              (a.coeff x.1 * (a ^ r).coeff x.2) =
              (E : QbarEis) ^ (W k - (W x.1 + W x.2)) *
                ((D_μ : QbarEis) * (E : QbarEis) ^ W x.1 * a.coeff x.1) *
                ((D_μ : QbarEis) ^ r * (E : QbarEis) ^ W x.2 * (a ^ r).coeff x.2) := by
            rw [hsplit]; ring
          rw [hre]
          exact (((isIntegral_natCast (a := _)).pow _).mul h1).mul h2
        · have ha0 : a.coeff x.1 = 0 := by
            rw [seqTrunc_coeff, ite_eq_right (fun h => False.elim (hx1 (by omega)))]
          rw [ha0, zero_mul, mul_zero]
          exact isIntegral_zero
    -- Combine across `G.eval a` at `k := 2 * μ + 1 + m`
    have hGa_int : IsIntegral ℤ ((D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m) *
        (G.eval a).coeff (2 * μ + 1 + m)) := by
      rw [Polynomial.eval_eq_sum_range, hG_deg, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine IsIntegral.sum _ fun r hr => ?_
      have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Polynomial.coeff_mul, Finset.mul_sum]
      refine IsIntegral.sum _ fun x hx => ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      have hWx2 : W x.2 ≤ 2 * m := by
        dsimp only [W]
        split_ifs
        · exact Nat.zero_le _
        · exact min_le_left _ _
      have hsplitD : (D_μ : QbarEis) ^ d = (D_μ : QbarEis) ^ (d - r) * (D_μ : QbarEis) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr_le]
      have hsplitE : (E : QbarEis) ^ (2 * m) = (E : QbarEis) ^ (2 * m - W x.2) * (E : QbarEis) ^ W x.2 := by
        rw [← pow_add, Nat.sub_add_cancel hWx2]
      have hre : (D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m) *
          ((G.coeff r).coeff x.1 * (a ^ r).coeff x.2) =
          (D_μ : QbarEis) ^ (d - r) * (E : QbarEis) ^ (2 * m - W x.2) * (G.coeff r).coeff x.1 *
            ((D_μ : QbarEis) ^ r * (E : QbarEis) ^ W x.2 * (a ^ r).coeff x.2) := by
        rw [hsplitD, hsplitE]; ring
      rw [hre]
      exact ((((isIntegral_natCast (a := _)).pow _).mul ((isIntegral_natCast (a := _)).pow _)).mul (hG_int r x.1)).mul
        (hpow_int r x.2 (by omega))
    -- Multiply `hGa_int` by `(D_β / β)` to get `E ^ (2 * m + 1) * y (μ + 1 + m)` integral.
    have hfinal : (((E ^ (2 * m + 1) : ℕ) : QbarEis) * y (μ + 1 + m)) =
        -((((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β) *
          ((D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m) * (G.eval a).coeff (2 * μ + 1 + m))) := by
      have hE1 : ((E ^ (2 * m + 1) : ℕ) : QbarEis) =
          ((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) * ((D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m)) := by
        push_cast
        rw [pow_succ, hE_eq]
        dsimp only [D_β]
        push_cast
        ring
      rw [hE1]
      have hstep : -(((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) / β *
            ((D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m) * (G.eval a).coeff (2 * μ + 1 + m))) =
          ((D_R * D_μ ^ (d - 1) : ℕ) : QbarEis) * ((D_μ : QbarEis) ^ d * (E : QbarEis) ^ (2 * m)) *
            ((-(G.eval a).coeff (2 * μ + 1 + m)) / β) := by ring
      rw [hstep, ← hrec, mul_div_cancel_left₀ _ hβ_ne]
    rw [hfinal]
    exact (hDβ_div.mul hGa_int).neg

/-- **Monic Root Integrality (`y 0`)**:
For any monic polynomial `Gt ∈ QbarEis[s][Y]` with algebraic-integer coefficients and any
formal root `y : ℕ → QbarEis` (`X^1 ∣ Gt.eval (seqTrunc y 1)`), `y 0` is an algebraic integer. -/
lemma monic_formal_root_zero_isIntegral
    {G : Polynomial (Polynomial QbarEis)} (hmon : G.Monic)
    (hG_int : ∀ j k, IsIntegral ℤ ((G.coeff j).coeff k))
    {y : ℕ → QbarEis}
    (hroot1 : (Polynomial.X : Polynomial QbarEis) ^ 1 ∣ G.eval (seqTrunc y 1)) :
    IsIntegral ℤ (y 0) := by
  let O := integralClosure ℤ QbarEis
  -- `G_0(Y) := ∑ j, (G.coeff j).coeff 0 * Y^j ∈ O[Y]` is monic and vanishes at `y 0`
  let G0 : Polynomial O :=
    ∑ j ∈ Finset.range (G.natDegree + 1),
      Polynomial.monomial j (⟨(G.coeff j).coeff 0, hG_int j 0⟩ : O)
  have hG0_monic : G0.Monic := by
    have hdeg : G0.natDegree ≤ G.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      exact le_trans (Polynomial.natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)
    have hlead : G0.coeff G.natDegree = 1 := by
      dsimp only [G0]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range.mpr (Nat.lt_succ_self _), ↓reduceIte]
      ext
      change (G.coeff G.natDegree).coeff 0 = 1
      have hlc : G.coeff G.natDegree = 1 := hmon
      rw [hlc, Polynomial.coeff_one_zero]
    have hdeg_eq : G0.natDegree = G.natDegree :=
      le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hlead]
  have hG0_eval : Polynomial.aeval (y 0) G0 = 0 := by
    have h0 : (G.eval (seqTrunc y 1)).coeff 0 = 0 :=
      Polynomial.X_pow_dvd_iff.mp hroot1 0 (by decide)
    have hseq1 : seqTrunc y 1 = Polynomial.C (y 0) := by
      ext k
      rw [seqTrunc_coeff, Polynomial.coeff_C]
      cases k with
      | zero => simp
      | succ k => simp
    rw [hseq1] at h0
    have hev : (G.eval (Polynomial.C (y 0))).coeff 0 = Polynomial.aeval (y 0) G0 := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      have hdeg_eq : G0.natDegree = G.natDegree := by
        apply le_antisymm
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
          exact le_trans (Polynomial.natDegree_monomial_le _) (by have := Finset.mem_range.mp hj; omega)
        · apply Polynomial.le_natDegree_of_ne_zero
          dsimp only [G0]
          rw [Polynomial.finsetSum_coeff]
          simp_rw [Polynomial.coeff_monomial]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_range.mpr (Nat.lt_succ_self _), ↓reduceIte]
          intro hzero
          have hval := congrArg Subtype.val hzero
          change (G.coeff G.natDegree).coeff 0 = 0 at hval
          have hlc : G.coeff G.natDegree = 1 := hmon
          rw [hlc, Polynomial.coeff_one_zero] at hval
          exact one_ne_zero hval
      rw [hdeg_eq]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Polynomial.C_pow, Polynomial.coeff_mul_C]
      dsimp only [G0]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [hj, ↓reduceIte]
      rfl
    rw [← hev, h0]
  have hintO : IsIntegral O (y 0) := ⟨G0, hG0_monic, hG0_eval⟩
  have : Algebra.IsIntegral ℤ O :=
    ⟨fun x => (isIntegral_algebraMap_iff (R := ℤ) (A := O) (B := QbarEis)).mp x.2⟩
  exact isIntegral_trans (R := ℤ) (A := O) (B := QbarEis) (y 0) hintO

end NewtonTail


/-!
## Section 4: Resultant Scaling, Sylvester Norm Bound, and Effective Eisenstein Theorems
-/

section EffectiveEisensteinMain

/-- Degree-`m` homogeneous scaling `scalePoly m a f = ∑_{j=0}^m a^{m - j} f_j X^j`. -/
noncomputable def scalePoly {R : Type*} [CommRing R] (m : ℕ) (a : R) (f : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (a ^ (m - j) * f.coeff j)

lemma scalePoly_coeff {R : Type*} [CommRing R] (m : ℕ) (a : R) (f : R[X]) (j : ℕ) :
    (scalePoly m a f).coeff j = if j ≤ m then a ^ (m - j) * f.coeff j else 0 := by
  unfold scalePoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hj : j ≤ m
  · rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hj, ↓reduceIte]
  · rw [Finset.sum_ite_eq']
    have hnot : ¬ j < m + 1 := by omega
    simp only [Finset.mem_range, hnot, hj, ↓reduceIte]

/-- Diagonal-scaling identity for the Sylvester matrix:
`diag(a^r) * sylvester (scalePoly m a f) (scalePoly n a g) m n = sylvester f g m n * diag(col_exp)`. -/
lemma sylvester_scalePoly_resultant {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} {m n : ℕ} {a : R} (ha : a ≠ 0) :
    Polynomial.resultant (scalePoly m a f) (scalePoly n a g) m n =
      a ^ (m * n) * Polynomial.resultant f g m n := by
  let dRow : Fin (m + n) → R := fun r => a ^ r.1
  let dCol : Fin (m + n) → R :=
    Fin.addCases (fun j₁ : Fin m => a ^ (n + j₁.1)) (fun j₁ : Fin n => a ^ (m + j₁.1))
  have hmat :
      Matrix.diagonal dRow * Polynomial.sylvester (scalePoly m a f) (scalePoly n a g) m n =
      Polynomial.sylvester f g m n * Matrix.diagonal dCol := by
    ext r c
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) c
    · simp only [dRow, dCol, Fin.addCases_left, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc]
      split_ifs with h
      · rw [scalePoly_coeff]
        simp only [show r.1 - j₁.1 ≤ n by omega, ↓reduceIte]
        have hexp : r.1 + (n - (r.1 - j₁.1)) = n + j₁.1 := by omega
        calc a ^ r.1 * (a ^ (n - (r.1 - j₁.1)) * g.coeff (r.1 - j₁.1))
            = (a ^ r.1 * a ^ (n - (r.1 - j₁.1))) * g.coeff (r.1 - j₁.1) := by ring
          _ = a ^ (r.1 + (n - (r.1 - j₁.1))) * g.coeff (r.1 - j₁.1) := by rw [← pow_add]
          _ = a ^ (n + j₁.1) * g.coeff (r.1 - j₁.1) := by rw [hexp]
          _ = g.coeff (r.1 - j₁.1) * a ^ (n + j₁.1) := by ring
      · simp
    · simp only [dRow, dCol, Fin.addCases_right, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc]
      split_ifs with h
      · rw [scalePoly_coeff]
        simp only [show r.1 - j₁.1 ≤ m by omega, ↓reduceIte]
        have hexp : r.1 + (m - (r.1 - j₁.1)) = m + j₁.1 := by omega
        calc a ^ r.1 * (a ^ (m - (r.1 - j₁.1)) * f.coeff (r.1 - j₁.1))
            = (a ^ r.1 * a ^ (m - (r.1 - j₁.1))) * f.coeff (r.1 - j₁.1) := by ring
          _ = a ^ (r.1 + (m - (r.1 - j₁.1))) * f.coeff (r.1 - j₁.1) := by rw [← pow_add]
          _ = a ^ (m + j₁.1) * f.coeff (r.1 - j₁.1) := by rw [hexp]
          _ = f.coeff (r.1 - j₁.1) * a ^ (m + j₁.1) := by ring
      · simp
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  have hprodRow : (∏ r : Fin (m + n), dRow r) = a ^ (∑ r : Fin (m + n), r.1) := by
    dsimp only [dRow]
    rw [Finset.prod_pow_eq_pow_sum]
  have hprodCol : (∏ c : Fin (m + n), dCol c) =
      a ^ ((∑ j₁ : Fin m, (n + j₁.1)) + (∑ j₁ : Fin n, (m + j₁.1))) := by
    rw [Fin.prod_univ_add]
    dsimp only [dCol]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hsum_exp :
      (∑ j₁ : Fin m, (n + j₁.1)) + (∑ j₁ : Fin n, (m + j₁.1)) =
      (∑ r : Fin (m + n), r.1) + m * n := by
    rw [Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [hprodRow, hprodCol, hsum_exp, pow_add] at hdet
  have hcancel : a ^ (∑ r : Fin (m + n), r.1) ≠ 0 := pow_ne_zero _ ha
  apply mul_left_cancel₀ hcancel
  calc a ^ (∑ r : Fin (m + n), r.1) * Polynomial.resultant (scalePoly m a f) (scalePoly n a g) m n
      = Polynomial.resultant f g m n * (a ^ (∑ r : Fin (m + n), r.1) * a ^ (m * n)) := hdet
    _ = a ^ (∑ r : Fin (m + n), r.1) * (a ^ (m * n) * Polynomial.resultant f g m n) := by ring

/-- Exact resultant scaling law for `monicizeBivPoly`:
`C (c_Y ^ (2*d - 1)) * Res_Y(Gt, Gt'; d, d-1) = C ((L * c_Y) ^ (d*(d-1))) * Res_Y(G, G'; d, d-1)`. -/
lemma monicizeBivPoly_resultant {d L : ℕ} {c_Y : ℤ} {G : Polynomial (Polynomial QbarEis)}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hcY : c_Y ≠ 0)
    (hG_deg : G.natDegree = d) (hG_lc : G.coeff d = Polynomial.C (c_Y : QbarEis)) :
    Polynomial.C ((c_Y : QbarEis) ^ (2 * d - 1)) *
        (monicizeBivPoly d L c_Y G).resultant (monicizeBivPoly d L c_Y G).derivative d (d - 1) =
      Polynomial.C (((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) *
        G.resultant G.derivative d (d - 1) := by
  let a : Polynomial QbarEis := Polynomial.C ((L * c_Y : ℤ) : QbarEis)
  let ℓ : Polynomial QbarEis := Polynomial.C (L : QbarEis)
  have hL_ne : (L : QbarEis) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcY_ne : (c_Y : QbarEis) ≠ 0 := Int.cast_ne_zero.mpr hcY
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    rw [ne_eq, Polynomial.C_eq_zero]
    push_cast
    exact mul_ne_zero hL_ne hcY_ne
  have hℓ_ne : ℓ ≠ 0 := by
    dsimp only [ℓ]
    rw [ne_eq, Polynomial.C_eq_zero]
    exact hL_ne
  have hG_scale : Polynomial.C a * monicizeBivPoly d L c_Y G = Polynomial.C ℓ * scalePoly d a G := by
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, monicizeBivPoly_coeff, scalePoly_coeff]
    by_cases hlt : j < d
    · have hle : j ≤ d := le_of_lt hlt
      simp only [hlt, hle, ↓reduceIte]
      dsimp only [a, ℓ]
      rw [← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2
      push_cast
      have hexp : 1 + (d - 1 - j) = d - j := by omega
      calc (L : QbarEis) * (c_Y : QbarEis) *
              (((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - j) * (L : QbarEis))
          = (L : QbarEis) * (((L : QbarEis) * (c_Y : QbarEis)) ^ 1 *
              ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - j)) := by ring
        _ = (L : QbarEis) * ((L : QbarEis) * (c_Y : QbarEis)) ^ (1 + (d - 1 - j)) := by
              rw [← pow_add]
        _ = (L : QbarEis) * ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - j) := by rw [hexp]
    · by_cases heq : j = d
      · subst heq
        simp only [lt_self_iff_false, le_refl, ↓reduceIte, mul_one, Nat.sub_self, pow_zero, one_mul,
          hG_lc]
        dsimp only [a, ℓ]
        rw [← map_mul]
        congr 1; push_cast; ring
      · have hgt : ¬ j ≤ d := by omega
        simp only [hlt, heq, hgt, ↓reduceIte, mul_zero]
  have hGder_scale : Polynomial.C a * (monicizeBivPoly d L c_Y G).derivative =
      Polynomial.C ℓ * scalePoly (d - 1) a G.derivative := by
    apply Polynomial.ext; intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
      monicizeBivPoly_coeff, scalePoly_coeff]
    by_cases hle : j ≤ d - 1
    · simp only [hle, ↓reduceIte, Polynomial.coeff_derivative]
      by_cases hlt : j + 1 < d
      · simp only [hlt, ↓reduceIte]
        dsimp only [a, ℓ]
        have hexp : 1 + (d - 1 - (j + 1)) = d - 1 - j := by omega
        have hC : ((j : Polynomial QbarEis) + 1) = Polynomial.C ((j + 1 : ℕ) : QbarEis) := by
          simp [Polynomial.C_add]
        rw [hC, ← map_pow]
        have hc : ((L * c_Y : ℤ) : QbarEis) *
              (((L * c_Y : ℤ) ^ (d - 1 - (j + 1)) * (L : ℤ) : ℤ) : QbarEis) =
            (L : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d - 1 - j) := by
          push_cast
          calc (L : QbarEis) * (c_Y : QbarEis) *
                  (((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - (j + 1)) * (L : QbarEis))
              = (L : QbarEis) * (((L : QbarEis) * (c_Y : QbarEis)) ^ 1 *
                  ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - (j + 1))) := by ring
            _ = (L : QbarEis) * ((L : QbarEis) * (c_Y : QbarEis)) ^ (1 + (d - 1 - (j + 1))) := by
                  rw [← pow_add]
            _ = (L : QbarEis) * ((L : QbarEis) * (c_Y : QbarEis)) ^ (d - 1 - j) := by rw [hexp]
        calc Polynomial.C ((L * c_Y : ℤ) : QbarEis) *
              (Polynomial.C (((L * c_Y : ℤ) ^ (d - 1 - (j + 1)) * (L : ℤ) : ℤ) : QbarEis) *
                G.coeff (j + 1) * Polynomial.C ((j + 1 : ℕ) : QbarEis))
            = Polynomial.C (((L * c_Y : ℤ) : QbarEis) *
                (((L * c_Y : ℤ) ^ (d - 1 - (j + 1)) * (L : ℤ) : ℤ) : QbarEis)) *
                (G.coeff (j + 1) * Polynomial.C ((j + 1 : ℕ) : QbarEis)) := by
              rw [map_mul]; ring
          _ = Polynomial.C ((L : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d - 1 - j)) *
                (G.coeff (j + 1) * Polynomial.C ((j + 1 : ℕ) : QbarEis)) := by rw [hc]
          _ = Polynomial.C (L : QbarEis) *
                (Polynomial.C (((L * c_Y : ℤ) : QbarEis) ^ (d - 1 - j)) *
                  (G.coeff (j + 1) * Polynomial.C ((j + 1 : ℕ) : QbarEis))) := by
              rw [map_mul]; ring
      · have heq : j + 1 = d := by omega
        have hsub0 : d - 1 - j = 0 := by omega
        simp only [heq, lt_self_iff_false, hsub0, ↓reduceIte, one_mul, pow_zero, hG_lc]
        dsimp only [a, ℓ]
        have hC : ((j : Polynomial QbarEis) + 1) = Polynomial.C ((j + 1 : ℕ) : QbarEis) := by
          simp [Polynomial.C_add]
        rw [hC]
        simp only [← map_mul]
        apply congrArg Polynomial.C
        push_cast; ring
    · have h1 : ¬ j + 1 < d := by omega
      have h2 : j + 1 ≠ d := by omega
      simp only [hle, h1, h2, ↓reduceIte, zero_mul, mul_zero]
  have hres_eq := congrArg₂ (fun p q => Polynomial.resultant p q d (d - 1)) hG_scale hGder_scale
  rw [Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right,
    Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right,
    sylvester_scalePoly_resultant ha_ne] at hres_eq
  -- Cancel `ℓ ^ (2 * d - 1)` from both sides
  have hexp_sum : d - 1 + d = 2 * d - 1 := by omega
  have ha_eq : a = ℓ * Polynomial.C (c_Y : QbarEis) := by
    dsimp only [a, ℓ]; rw [← map_mul]; congr 1; push_cast; ring
  have hcancel : ℓ ^ (2 * d - 1) ≠ 0 := pow_ne_zero _ hℓ_ne
  apply mul_left_cancel₀ hcancel
  calc ℓ ^ (2 * d - 1) * (Polynomial.C ((c_Y : QbarEis) ^ (2 * d - 1)) *
          (monicizeBivPoly d L c_Y G).resultant (monicizeBivPoly d L c_Y G).derivative d (d - 1))
      = a ^ (d - 1) * (a ^ d *
          (monicizeBivPoly d L c_Y G).resultant (monicizeBivPoly d L c_Y G).derivative d (d - 1)) := by
        rw [ha_eq, mul_pow, mul_pow, map_pow]
        have : ℓ ^ (d - 1) * ℓ ^ d = ℓ ^ (2 * d - 1) := by rw [← pow_add, hexp_sum]
        have h2 : (Polynomial.C (c_Y : QbarEis)) ^ (d - 1) * (Polynomial.C (c_Y : QbarEis)) ^ d =
            (Polynomial.C (c_Y : QbarEis)) ^ (2 * d - 1) := by rw [← pow_add, hexp_sum]
        calc ℓ ^ (2 * d - 1) * ((Polynomial.C (c_Y : QbarEis)) ^ (2 * d - 1) *
                (monicizeBivPoly d L c_Y G).resultant (monicizeBivPoly d L c_Y G).derivative d (d - 1))
            = (ℓ ^ (d - 1) * ℓ ^ d) *
                (((Polynomial.C (c_Y : QbarEis)) ^ (d - 1) * (Polynomial.C (c_Y : QbarEis)) ^ d) *
                (monicizeBivPoly d L c_Y G).resultant (monicizeBivPoly d L c_Y G).derivative d (d - 1)) := by
              rw [this, h2]
          _ = _ := by ring
    _ = ℓ ^ (d - 1) * (ℓ ^ d * (a ^ (d * (d - 1)) * G.resultant G.derivative d (d - 1))) := hres_eq
    _ = ℓ ^ (2 * d - 1) * (Polynomial.C (((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) *
          G.resultant G.derivative d (d - 1)) := by
        have : ℓ ^ (d - 1) * ℓ ^ d = ℓ ^ (2 * d - 1) := by rw [← pow_add, hexp_sum]
        dsimp only [a]
        rw [map_pow]
        calc ℓ ^ (d - 1) * (ℓ ^ d * ((Polynomial.C ((L * c_Y : ℤ) : QbarEis)) ^ (d * (d - 1)) *
                G.resultant G.derivative d (d - 1)))
            = (ℓ ^ (d - 1) * ℓ ^ d) * ((Polynomial.C ((L * c_Y : ℤ) : QbarEis)) ^ (d * (d - 1)) *
                G.resultant G.derivative d (d - 1)) := by ring
          _ = _ := by rw [this]

/-- Coefficient norm bound for a product of `k` polynomials of degree `≤ D_s` and coefficient norm `≤ B`. -/
lemma poly_prod_coeff_norm_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial QbarEis)
    (σ : QbarEis →+* ℂ) (D_s : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ i ∈ s, (f i).natDegree ≤ D_s)
    (hnorm : ∀ i ∈ s, ∀ k, ‖σ ((f i).coeff k)‖ ≤ B) (k : ℕ) :
    ‖σ ((∏ i ∈ s, f i).coeff k)‖ ≤ ((D_s + 1 : ℝ) * B) ^ s.card := by
  induction s using Finset.cons_induction generalizing k with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ', Polynomial.coeff_mul, map_sum]
    have hsum_le :
        ‖∑ x ∈ Finset.antidiagonal k, σ ((f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2)‖ ≤
        ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s),
          ‖σ ((f a).coeff x.1)‖ * ‖σ ((∏ i ∈ s, f i).coeff x.2)‖ := by
      have hfilt : ∑ x ∈ Finset.antidiagonal k, σ ((f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2) =
          ∑ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s),
            σ ((f a).coeff x.1 * (∏ i ∈ s, f i).coeff x.2) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
        simp only [Finset.mem_filter, not_and] at hnot
        have hgt : D_s < x.1 := by have := hnot hx; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg a (Finset.mem_cons_self a s)) hgt),
          zero_mul, map_zero]
      rw [hfilt]
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun x _ => ?_
      rw [map_mul, norm_mul]
    have hcard : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).card ≤ D_s + 1 := by
      have hsub : ((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).image Prod.fst ⊆
          Finset.range (D_s + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
      have hinj : Set.InjOn Prod.fst (((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p hp q hq heq
        have hp' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        have hq' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
        exact Prod.ext heq (by omega)
      calc ((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).card
          = (((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (D_s + 1)).card := Finset.card_le_card hsub
        _ = D_s + 1 := Finset.card_range _
    refine le_trans hsum_le ?_
    have hterm_le : ∀ x ∈ (Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s),
        ‖σ ((f a).coeff x.1)‖ * ‖σ ((∏ i ∈ s, f i).coeff x.2)‖ ≤
        B * ((D_s + 1 : ℝ) * B) ^ s.card := fun x _ =>
      mul_le_mul (hnorm a (Finset.mem_cons_self a s) x.1)
        (ih (fun i hi => hdeg i (Finset.mem_cons_of_mem hi))
          (fun i hi => hnorm i (Finset.mem_cons_of_mem hi)) x.2)
        (norm_nonneg _) hB
    refine le_trans (Finset.sum_le_sum hterm_le) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).card : ℝ) ≤ (D_s + 1 : ℝ) := by
      exact_mod_cast hcard
    calc (((Finset.antidiagonal k).filter (fun x => x.1 ≤ D_s)).card : ℝ) *
            (B * ((D_s + 1 : ℝ) * B) ^ s.card)
        ≤ (D_s + 1 : ℝ) * (B * ((D_s + 1 : ℝ) * B) ^ s.card) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (D_s + 1 : ℝ) * B * ((D_s + 1 : ℝ) * B) ^ s.card := by ring

/-- Explicit Sylvester determinant coefficient norm bound:
`‖σ ((G.resultant G.derivative d (d - 1)).coeff ν)‖ ≤ ((2 * d) * (D_s + 1) * d * H) ^ (2 * d - 1)`. -/
lemma resultant_coeff_norm_le {d D_s H : ℕ} (hd : 1 ≤ d)
    {G : Polynomial (Polynomial QbarEis)}
    (hG_deg : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hG_norm : ∀ (σ : QbarEis →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H : ℝ))
    (σ : QbarEis →+* ℂ) (ν : ℕ) :
    ‖σ ((G.resultant G.derivative d (d - 1)).coeff ν)‖ ≤
      ((((2 * d) * (D_s + 1) * d * H : ℕ) : ℝ)) ^ (2 * d - 1) := by
  set M := Polynomial.sylvester G G.derivative d (d - 1)
  have hM_deg : ∀ r c : Fin (d + (d - 1)), (M r c).natDegree ≤ D_s := by
    intro r c
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) c
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        have hC : ((((r.1 - j₁.1 : ℕ) : Polynomial QbarEis)) + 1) =
            Polynomial.C ((r.1 - j₁.1 + 1 : ℕ) : QbarEis) := by simp [Polynomial.C_add]
        rw [hC]
        exact le_trans (Polynomial.natDegree_mul_C_le _ _) (hG_deg _)
      · simp
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs
      · exact hG_deg _
      · simp
  have hM_norm : ∀ r c : Fin (d + (d - 1)), ∀ k, ‖σ ((M r c).coeff k)‖ ≤ ((d * H : ℕ) : ℝ) := by
    intro r c k
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) c
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
      split_ifs with h
      · rw [Polynomial.coeff_derivative]
        have hC : ((((r.1 - j₁.1 : ℕ) : Polynomial QbarEis)) + 1) =
            Polynomial.C ((r.1 - j₁.1 + 1 : ℕ) : QbarEis) := by simp [Polynomial.C_add]
        rw [hC, Polynomial.coeff_mul_C, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
        have hle1 : ((r.1 - j₁.1 + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
          have : r.1 - j₁.1 + 1 ≤ d := by omega
          exact_mod_cast this
        calc ‖σ ((G.coeff (r.1 - j₁.1 + 1)).coeff k)‖ * ((r.1 - j₁.1 + 1 : ℕ) : ℝ)
            ≤ (H : ℝ) * (d : ℝ) := mul_le_mul (hG_norm σ _ k) hle1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = ((d * H : ℕ) : ℝ) := by push_cast; ring
      · simp; positivity
    · simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
      split_ifs
      · have h1 : (H : ℝ) ≤ ((d * H : ℕ) : ℝ) := by
          push_cast
          nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
        exact le_trans (hG_norm σ _ k) h1
      · simp; positivity
  change ‖σ (M.det.coeff ν)‖ ≤ _
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff, map_sum]
  refine le_trans (norm_sum_le _ _) ?_
  have hcard_dim : d + (d - 1) = 2 * d - 1 := by omega
  have hterm : ∀ π : Equiv.Perm (Fin (d + (d - 1))),
      ‖σ ((Equiv.Perm.sign π • ∏ i : Fin (d + (d - 1)), M (π i) i).coeff ν)‖ ≤
      ((D_s + 1 : ℝ) * ((d * H : ℕ) : ℝ)) ^ (2 * d - 1) := by
    intro π
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul, map_mul, norm_mul,
      map_intCast, Complex.norm_intCast]
    have hsign : (|(Equiv.Perm.sign π : ℤ)| : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign, one_mul]
    have hprod := poly_prod_coeff_norm_le Finset.univ (fun i => M (π i) i) σ D_s ((d * H : ℕ) : ℝ)
      (by positivity) (fun i _ => hM_deg (π i) i) (fun i _ => hM_norm (π i) i) ν
    have hcard_u : (Finset.univ : Finset (Fin (d + (d - 1)))).card = 2 * d - 1 := by
      rw [Finset.card_univ, Fintype.card_fin, hcard_dim]
    rw [hcard_u] at hprod
    exact hprod
  refine le_trans (Finset.sum_le_sum fun π _ => hterm π) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hcard_dim,
    nsmul_eq_mul]
  have hfact : ((2 * d - 1).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d - 1) := by
    have hnat : (2 * d - 1).factorial ≤ (2 * d) ^ (2 * d - 1) :=
      le_trans (Nat.factorial_le_pow (2 * d - 1)) (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hnat
  calc ((2 * d - 1).factorial : ℝ) * ((D_s + 1 : ℝ) * ((d * H : ℕ) : ℝ)) ^ (2 * d - 1)
      ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d - 1) * ((D_s + 1 : ℝ) * ((d * H : ℕ) : ℝ)) ^ (2 * d - 1) :=
        mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = (((2 * d : ℕ) : ℝ) * ((D_s + 1 : ℝ) * ((d * H : ℕ) : ℝ))) ^ (2 * d - 1) := (mul_pow _ _ _).symm
    _ = ((((2 * d) * (D_s + 1) * d * H : ℕ) : ℝ)) ^ (2 * d - 1) := by push_cast; ring

/-- Basic bit-size bounds for products and powers. -/
private lemma eis_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Nat.size_le]
  have ha' : a < 2 ^ a.size := Nat.lt_size_self a
  have hb' : b < 2 ^ b.size := Nat.lt_size_self b
  rw [pow_add]
  exact Nat.mul_lt_mul'' ha' hb'

private lemma eis_size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (eis_size_mul_le (a ^ k) a) ?_
    by_cases ha : a = 0
    · subst ha; cases k <;> simp
    have h1 : 1 ≤ a.size := by
      have : a ≠ 0 := ha
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      have := Nat.lt_size_self a
      rw [h0, pow_zero] at this
      omega
    have hk : k * a.size + 1 + a.size = (k + 1) * a.size + 1 := by ring
    omega

private lemma eis_size_le_self (a : ℕ) : a.size ≤ a := by
  induction a with
  | zero => simp
  | succ n _ =>
    rw [Nat.size_le]
    exact Nat.lt_two_pow_self

set_option maxHeartbeats 800000 in
/-- **Effective Eisenstein Reduction Theorem**:
Given any polynomial `G(s, Y) ∈ QbarEis[s][Y]` satisfying the exact hypotheses of
`BranchCommonDenomHyp` together with a common denominator `D_μ ≥ 1` for the finite initial
prefix `n ≤ ν` of the scaled series `yt n = (L * c_Y) * y n`, there exists an explicit
common denominator `D_den ≥ 1` clearing `y n` for all `n ≤ N`, with explicit bit-size bound
polynomial in `(d, D_s, m_R, N, L.size, L_R.size, H.size, D_μ.size)`. -/
theorem effective_eisenstein_of_prefix
    {d D_s L L_R m_R H ν N D_μ : ℕ} {c_Y : ℤ}
    {G : Polynomial (Polynomial QbarEis)} {y : ℕ → QbarEis}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hLR : 1 ≤ L_R) (hmR : 1 ≤ m_R) (hH : 1 ≤ H) (hcY : c_Y ≠ 0)
    (hDμ : 1 ≤ D_μ)
    (hG_deg : G.natDegree = d)
    (hG_lc : G.coeff d = Polynomial.C (c_Y : QbarEis))
    (hG_sdeg : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hG_int : ∀ j k, IsIntegral ℤ ((L : QbarEis) * (G.coeff j).coeff k))
    (hG_norm : ∀ (σ : QbarEis →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H : ℝ))
    (hR_ne : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hR_below : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hR_int : IsIntegral ℤ ((L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff ν))
    (hR_deg : Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        ({(L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarEis)) ≤ m_R)
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ G.eval (seqTrunc y M))
    (hprefix : ∀ n ≤ ν, IsIntegral ℤ ((D_μ : QbarEis) * (((L * c_Y : ℤ) : QbarEis) * y n))) :
    ∃ D_den : ℕ, 1 ≤ D_den ∧
      D_den.size ≤
        200 * (d + D_s + m_R + N + L.size + L_R.size + H.size + 1) ^ 5 * (D_μ.size + 1) ∧
      ∀ n ≤ N, IsIntegral ℤ ((D_den : QbarEis) * y n) := by
  set Gt := monicizeBivPoly d L c_Y G
  set yt : ℕ → QbarEis := fun n => ((L * c_Y : ℤ) : QbarEis) * y n
  set Δ := G.resultant G.derivative d (d - 1)
  set Δt := Gt.resultant Gt.derivative d (d - 1)
  have hGt_deg : Gt.natDegree = d := monicizeBivPoly_natDegree
  have hGt_int : ∀ j k, IsIntegral ℤ ((Gt.coeff j).coeff k) := monicizeBivPoly_isIntegral hG_int
  have hL_ne : (L : QbarEis) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcY_ne : (c_Y : QbarEis) ≠ 0 := Int.cast_ne_zero.mpr hcY
  have hLcY_ne : ((L * c_Y : ℤ) : QbarEis) ≠ 0 := by push_cast; exact mul_ne_zero hL_ne hcY_ne
  -- `c_Y.natAbs ≤ H`
  have hcY_le : c_Y.natAbs ≤ H := by
    let ιC : QbarEis →+* ℂ := (IsAlgClosed.lift : QbarEis →ₐ[ℚ] ℂ).toRingHom
    have h1 := hG_norm ιC d 0
    rw [hG_lc, Polynomial.coeff_C_zero, map_intCast, Complex.norm_intCast] at h1
    have h2 : (c_Y.natAbs : ℝ) ≤ (H : ℝ) := by simpa using h1
    exact_mod_cast h2
  -- `yt` is a formal root of `Gt`
  have hroott : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ Gt.eval (seqTrunc yt M) := by
    intro M
    have hseq : seqTrunc yt M = Polynomial.C ((L * c_Y : ℤ) : QbarEis) * seqTrunc y M := by
      ext k
      rw [seqTrunc_coeff, Polynomial.coeff_C_mul, seqTrunc_coeff]
      split_ifs <;> simp [yt]
    rw [hseq, monicizeBivPoly_eval_scale hd hG_deg hG_lc]
    exact dvd_mul_of_dvd_right (hroot M) _
  -- Exact resultant relation between `Δt` and `Δ`
  have hΔ_rel := monicizeBivPoly_resultant hd hL hcY hG_deg hG_lc
  have hΔ_coeff : ∀ k, (c_Y : QbarEis) ^ (2 * d - 1) * Δt.coeff k =
      ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * Δ.coeff k := fun k => by
    have hk := congrArg (fun p : Polynomial QbarEis => p.coeff k) hΔ_rel
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hk
    exact hk
  have hΔt_ne : Δt.coeff ν ≠ 0 := by
    intro h0
    have h1 := hΔ_coeff ν
    rw [h0, mul_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hLcY_ne) hR_ne h1.symm
  have hΔt_below : ∀ k < ν, Δt.coeff k = 0 := by
    intro k hk
    have h1 := hΔ_coeff k
    rw [hR_below k hk, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hcY_ne)
  -- Invert `α_R := L_R * Δ.coeff ν` via `exists_int_denom_div_algInt`
  set α_R : QbarEis := (L_R : QbarEis) * Δ.coeff ν
  have hαR_ne : α_R ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hR_ne
  set B_R : ℕ := L_R * ((2 * d) * (D_s + 1) * d * H) ^ (2 * d - 1)
  have hBR_pos : 1 ≤ B_R := by
    dsimp only [B_R]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by positivity))
  have hαR_norm : ∀ σ : QbarEis →+* ℂ, ‖σ α_R‖ ≤ (B_R : ℝ) := by
    intro σ
    have hres := resultant_coeff_norm_le hd hG_sdeg hG_norm σ ν
    calc ‖σ α_R‖
        = (L_R : ℝ) * ‖σ (Δ.coeff ν)‖ := by
          dsimp only [α_R]; rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      _ ≤ (L_R : ℝ) * ((((2 * d) * (D_s + 1) * d * H : ℕ) : ℝ)) ^ (2 * d - 1) :=
          mul_le_mul_of_nonneg_left hres (Nat.cast_nonneg _)
      _ = (B_R : ℝ) := by dsimp only [B_R]; push_cast; ring
  obtain ⟨D_0, hD0_pos, hD0_le, hD0_div⟩ :=
    exists_int_denom_div_algInt hmR hBR_pos hαR_ne hR_int hR_deg hαR_norm
  -- Construct `D_R := D_0 * (L * c_Y.natAbs) ^ (d * (d - 1))` clearing `1 / Δt.coeff ν`
  set D_R : ℕ := D_0 * (L * c_Y.natAbs) ^ (d * (d - 1))
  have hcY_abs_pos : 1 ≤ c_Y.natAbs := Int.natAbs_pos.mpr hcY
  have hDR_pos : 1 ≤ D_R :=
    Nat.mul_pos hD0_pos (Nat.pow_pos (Nat.mul_pos hL hcY_abs_pos))
  have hDR_div : IsIntegral ℤ ((D_R : QbarEis) / Δt.coeff ν) := by
    have hsign : ((L * c_Y.natAbs : ℕ) : QbarEis) ^ (d * (d - 1)) =
        ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) ∨
        ((L * c_Y.natAbs : ℕ) : QbarEis) ^ (d * (d - 1)) =
        -(((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) := by
      rcases Int.natAbs_eq c_Y with hpos | hneg
      · left
        have hc : (c_Y.natAbs : QbarEis) = (c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hpos; simpa using this.symm
        push_cast; rw [hc]
      · have hc : (c_Y.natAbs : QbarEis) = -(c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hneg
          have h2 : (c_Y : QbarEis) = -(c_Y.natAbs : QbarEis) := by simpa using this
          rw [h2, neg_neg]
        rcases Nat.even_or_odd (d * (d - 1)) with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          push_cast; rw [hc, mul_neg, hk, ← two_mul, pow_mul, neg_sq, ← pow_mul]
        · right
          push_cast; rw [hc, mul_neg, hk, pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
    have hcore : ((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) / Δt.coeff ν =
        ((L_R : QbarEis) * (c_Y : QbarEis) ^ (2 * d - 1)) * ((D_0 : QbarEis) / α_R) := by
      rw [div_eq_iff hΔt_ne]
      symm
      calc (L_R : QbarEis) * (c_Y : QbarEis) ^ (2 * d - 1) * ((D_0 : QbarEis) / α_R) * Δt.coeff ν
          = (D_0 : QbarEis) * ((L_R : QbarEis) * ((c_Y : QbarEis) ^ (2 * d - 1) * Δt.coeff ν)) / α_R := by
            ring
        _ = (D_0 : QbarEis) * ((L_R : QbarEis) * (((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * Δ.coeff ν)) / α_R := by
            rw [hΔ_coeff ν]
        _ = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) * (α_R / α_R) := by
            dsimp only [α_R]; ring
        _ = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) := by
            rw [div_self hαR_ne, mul_one]
    have hcore_int : IsIntegral ℤ (((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) / Δt.coeff ν) := by
      rw [hcore]
      exact ((isIntegral_natCast (a := L_R)).mul ((isIntegral_intCast (n := c_Y)).pow _)).mul hD0_div
    rcases hsign with hs | hs
    · have heq : (D_R : QbarEis) = (D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1)) := by
        dsimp only [D_R]; rw [Nat.cast_mul, Nat.cast_pow, hs]
      rw [heq]; exact hcore_int
    · have heq : (D_R : QbarEis) = -((D_0 : QbarEis) * ((L * c_Y : ℤ) : QbarEis) ^ (d * (d - 1))) := by
        dsimp only [D_R]; rw [Nat.cast_mul, Nat.cast_pow, hs]; ring
      rw [heq, neg_div]; exact hcore_int.neg
  -- Apply `eisenstein_tail_isIntegral` to `Gt` and `yt`.
  obtain ⟨μ, hμ_le, _, _, htail_fn⟩ :=
    eisenstein_tail_isIntegral hd hDR_pos hGt_deg hGt_int hΔt_ne hΔt_below hDR_div hroott
  obtain ⟨_, htail⟩ := htail_fn D_μ hDμ hprefix
  set E : ℕ := D_μ ^ (2 * d - 1) * D_R
  set D_den : ℕ := (L * c_Y.natAbs) * D_μ * E ^ (2 * N)
  have hE_pos : 1 ≤ E := Nat.mul_pos (Nat.pow_pos hDμ) hDR_pos
  have hDden_pos : 1 ≤ D_den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hL hcY_abs_pos) hDμ) (Nat.pow_pos hE_pos)
  refine ⟨D_den, hDden_pos, ?_, ?_⟩
  · -- Polynomial bit-size bound on `D_den`
    set S : ℕ := d + D_s + m_R + N + L.size + L_R.size + H.size + 1
    have hS_pos : 1 ≤ S := by omega
    have hBR_size : B_R.size ≤ 10 * d * S := by
      dsimp only [B_R]
      have h1 := eis_size_mul_le L_R (((2 * d) * (D_s + 1) * d * H) ^ (2 * d - 1))
      have h2 := eis_size_pow_le ((2 * d) * (D_s + 1) * d * H) (2 * d - 1)
      have h3 : ((2 * d) * (D_s + 1) * d * H).size ≤ 4 * S := by
        have ha := eis_size_mul_le ((2 * d) * (D_s + 1) * d) H
        have hb := eis_size_mul_le ((2 * d) * (D_s + 1)) d
        have hc := eis_size_mul_le (2 * d) (D_s + 1)
        have hd1 := eis_size_le_self (2 * d)
        have hd2 := eis_size_le_self (D_s + 1)
        have hd3 := eis_size_le_self d
        omega
      have hmul : (2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size ≤ (2 * d) * (4 * S) :=
        Nat.mul_le_mul (by omega) h3
      have hLR_le : L_R.size + 1 ≤ 2 * d * S := by
        have h1 : L_R.size + 1 ≤ 2 * S := by omega
        calc L_R.size + 1 ≤ 2 * S := h1
          _ = 2 * 1 * S := by ring
          _ ≤ 2 * d * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 2 hd)
      calc B_R.size ≤ L_R.size + ((2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size + 1) :=
            le_trans h1 (Nat.add_le_add_left h2 _)
        _ = (L_R.size + 1) + (2 * d - 1) * ((2 * d) * (D_s + 1) * d * H).size := by ring
        _ ≤ 2 * d * S + (2 * d) * (4 * S) := Nat.add_le_add hLR_le hmul
        _ = 10 * d * S := by ring
    have hD0_size : D_0.size ≤ 11 * d * m_R * S := by
      have hle : D_0.size ≤ (B_R ^ m_R).size := Nat.size_le_size hD0_le
      have hpow := eis_size_pow_le B_R m_R
      have hm1 : m_R * B_R.size ≤ m_R * (10 * d * S) := Nat.mul_le_mul_left m_R hBR_size
      have h1 : 1 ≤ d * m_R * S := Nat.mul_pos (Nat.mul_pos hd hmR) hS_pos
      calc D_0.size ≤ m_R * B_R.size + 1 := le_trans hle hpow
        _ ≤ m_R * (10 * d * S) + d * m_R * S := Nat.add_le_add hm1 h1
        _ = 11 * d * m_R * S := by ring
    have hLcY_size : (L * c_Y.natAbs).size ≤ S := by
      have h1 := eis_size_mul_le L c_Y.natAbs
      have h2 : c_Y.natAbs.size ≤ H.size := Nat.size_le_size hcY_le
      omega
    have hDR_size : D_R.size ≤ 13 * d * (m_R + d) * S := by
      dsimp only [D_R]
      have h1 := eis_size_mul_le D_0 ((L * c_Y.natAbs) ^ (d * (d - 1)))
      have h2 := eis_size_pow_le (L * c_Y.natAbs) (d * (d - 1))
      have h3 : d * (d - 1) * (L * c_Y.natAbs).size ≤ d * d * S :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) hLcY_size
      have h4 : 1 ≤ d * (m_R + d) * S := Nat.mul_pos (Nat.mul_pos hd (by omega)) hS_pos
      calc D_R.size ≤ D_0.size + (d * (d - 1) * (L * c_Y.natAbs).size + 1) :=
            le_trans h1 (Nat.add_le_add_left h2 _)
        _ ≤ 11 * d * m_R * S + (d * d * S + d * (m_R + d) * S) :=
            Nat.add_le_add hD0_size (Nat.add_le_add h3 h4)
        _ ≤ 11 * d * (m_R + d) * S + (d * (m_R + d) * S + d * (m_R + d) * S) := by
            refine Nat.add_le_add ?_ (Nat.add_le_add ?_ le_rfl)
            · exact Nat.mul_le_mul_right S (Nat.mul_le_mul_left (11 * d) (Nat.le_add_right m_R d))
            · exact Nat.mul_le_mul_right S (Nat.mul_le_mul_left d (Nat.le_add_left d m_R))
        _ = 13 * d * (m_R + d) * S := by ring
    have hE_size : E.size ≤ 15 * d * (m_R + d) * S * (D_μ.size + 1) := by
      dsimp only [E]
      have h1 := eis_size_mul_le (D_μ ^ (2 * d - 1)) D_R
      have h2 := eis_size_pow_le D_μ (2 * d - 1)
      have h3 : (2 * d - 1) * D_μ.size + 1 ≤ 2 * d * (D_μ.size + 1) := by
        have ha : (2 * d - 1) * D_μ.size ≤ 2 * d * D_μ.size := Nat.mul_le_mul_right _ (by omega)
        calc (2 * d - 1) * D_μ.size + 1 ≤ 2 * d * D_μ.size + 2 * d := Nat.add_le_add ha (by omega)
          _ = 2 * d * (D_μ.size + 1) := by ring
      have h4 : 1 ≤ (m_R + d) * S := Nat.mul_pos (by omega) hS_pos
      have h5 : 2 * d * (D_μ.size + 1) ≤ 2 * d * (m_R + d) * S * (D_μ.size + 1) := by
        calc 2 * d * (D_μ.size + 1)
            = 2 * d * 1 * (D_μ.size + 1) := by ring
          _ ≤ 2 * d * ((m_R + d) * S) * (D_μ.size + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * d) h4)
          _ = 2 * d * (m_R + d) * S * (D_μ.size + 1) := by ring
      have h6 : 13 * d * (m_R + d) * S ≤ 13 * d * (m_R + d) * S * (D_μ.size + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      calc E.size ≤ (D_μ ^ (2 * d - 1)).size + D_R.size := h1
        _ ≤ ((2 * d - 1) * D_μ.size + 1) + 13 * d * (m_R + d) * S := Nat.add_le_add h2 hDR_size
        _ ≤ 2 * d * (m_R + d) * S * (D_μ.size + 1) + 13 * d * (m_R + d) * S * (D_μ.size + 1) :=
            Nat.add_le_add (le_trans h3 h5) h6
        _ = 15 * d * (m_R + d) * S * (D_μ.size + 1) := by ring
    have hDden_size : D_den.size ≤ 200 * S ^ 5 * (D_μ.size + 1) := by
      dsimp only [D_den]
      have h1 := eis_size_mul_le ((L * c_Y.natAbs) * D_μ) (E ^ (2 * N))
      have h2 := eis_size_mul_le (L * c_Y.natAbs) D_μ
      have h3 := eis_size_pow_le E (2 * N)
      have h4 : (2 * N) * E.size ≤ (2 * S) * (15 * d * (m_R + d) * S * (D_μ.size + 1)) :=
        Nat.mul_le_mul (by omega) hE_size
      have hdS : d ≤ S := by omega
      have hmS : m_R + d ≤ S := by omega
      have hprod_le : d * (m_R + d) ≤ S * S := Nat.mul_le_mul hdS hmS
      have hmain : (2 * S) * (15 * d * (m_R + d) * S * (D_μ.size + 1)) ≤ 30 * S ^ 4 * (D_μ.size + 1) := by
        have hstep2 : 30 * (d * (m_R + d)) * (S * S) * (D_μ.size + 1) ≤ 30 * (S * S) * (S * S) * (D_μ.size + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hprod_le))
        calc (2 * S) * (15 * d * (m_R + d) * S * (D_μ.size + 1))
            = 30 * (d * (m_R + d)) * (S * S) * (D_μ.size + 1) := by ring
          _ ≤ 30 * (S * S) * (S * S) * (D_μ.size + 1) := hstep2
          _ = 30 * S ^ 4 * (D_μ.size + 1) := by ring
      have hS4_le : S ^ 4 ≤ S ^ 5 := Nat.pow_le_pow_right hS_pos (by omega)
      have hS1_le : S ≤ S ^ 5 := le_trans (by simp) (Nat.pow_le_pow_right hS_pos (show 1 ≤ 5 by omega))
      have h1_le : 1 ≤ S ^ 5 := Nat.one_le_pow 5 S hS_pos
      have hA : (L * c_Y.natAbs).size ≤ S ^ 5 * (D_μ.size + 1) :=
        le_trans (le_trans hLcY_size hS1_le) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hB : D_μ.size + 1 ≤ S ^ 5 * (D_μ.size + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.one_le_pow 5 S hS_pos)
      have hC : (2 * N) * E.size ≤ 30 * S ^ 5 * (D_μ.size + 1) :=
        le_trans (le_trans h4 hmain) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 30 hS4_le))
      calc D_den.size
          ≤ (L * c_Y.natAbs).size + D_μ.size + ((2 * N) * E.size + 1) :=
            le_trans h1 (Nat.add_le_add h2 h3)
        _ = (L * c_Y.natAbs).size + (D_μ.size + 1) + (2 * N) * E.size := by ring
        _ ≤ S ^ 5 * (D_μ.size + 1) + S ^ 5 * (D_μ.size + 1) + 30 * S ^ 5 * (D_μ.size + 1) :=
            Nat.add_le_add (Nat.add_le_add hA hB) hC
        _ = 32 * S ^ 5 * (D_μ.size + 1) := by ring
        _ ≤ 200 * S ^ 5 * (D_μ.size + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact hDden_size
  · -- Integrality of `D_den * y n` for every `n ≤ N`
    intro n hn
    -- First relate `(L * c_Y.natAbs) * y n` to `± yt n`
    have hsign_y : ((L * c_Y.natAbs : ℕ) : QbarEis) * y n = yt n ∨
        ((L * c_Y.natAbs : ℕ) : QbarEis) * y n = -yt n := by
      dsimp only [yt]
      rcases Int.natAbs_eq c_Y with hpos | hneg
      · left
        have hc : (c_Y.natAbs : QbarEis) = (c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hpos; simpa using this.symm
        push_cast; rw [hc]
      · right
        have hc : (c_Y.natAbs : QbarEis) = -(c_Y : QbarEis) := by
          have := congrArg (Int.cast : ℤ → QbarEis) hneg
          have h2 : (c_Y : QbarEis) = -(c_Y.natAbs : QbarEis) := by simpa using this
          rw [h2, neg_neg]
        push_cast; rw [hc]; ring
    have hDden_yt : IsIntegral ℤ ((D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n) := by
      by_cases hle : n ≤ μ
      · have hp := hprefix n (le_trans hle hμ_le)
        have hre : (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n =
            (E : QbarEis) ^ (2 * N) * ((D_μ : QbarEis) * yt n) := by ring
        rw [hre]
        exact ((isIntegral_natCast (a := E)).pow _).mul hp
      · set m : ℕ := n - (μ + 1)
        have hn_eq : μ + 1 + m = n := by omega
        have hm_exp : 2 * m + 1 ≤ 2 * N := by omega
        have ht := htail m
        rw [hn_eq] at ht
        have ht' : IsIntegral ℤ ((E : QbarEis) ^ (2 * m + 1) * yt n) := by simpa [E] using ht
        have hsplit : (E : QbarEis) ^ (2 * N) =
            (E : QbarEis) ^ (2 * N - (2 * m + 1)) * (E : QbarEis) ^ (2 * m + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hm_exp]
        have hre : (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n =
            ((D_μ : QbarEis) * (E : QbarEis) ^ (2 * N - (2 * m + 1))) *
              ((E : QbarEis) ^ (2 * m + 1) * yt n) := by
          rw [hsplit]; ring
        rw [hre]
        exact ((isIntegral_natCast (a := D_μ)).mul ((isIntegral_natCast (a := E)).pow _)).mul ht'
    rcases hsign_y with hs | hs
    · have hre : (D_den : QbarEis) * y n =
          (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n := by
        dsimp only [D_den]; push_cast
        calc (L : QbarEis) * (c_Y.natAbs : QbarEis) * (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * y n
            = (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * (((L * c_Y.natAbs : ℕ) : QbarEis) * y n) := by
              push_cast; ring
          _ = (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n := by rw [hs]
      rw [hre]; exact hDden_yt
    · have hre : (D_den : QbarEis) * y n =
          -((D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n) := by
        dsimp only [D_den]; push_cast
        calc (L : QbarEis) * (c_Y.natAbs : QbarEis) * (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * y n
            = (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * (((L * c_Y.natAbs : ℕ) : QbarEis) * y n) := by
              push_cast; ring
          _ = (D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * (-yt n) := by rw [hs]
          _ = -((D_μ : QbarEis) * (E : QbarEis) ^ (2 * N) * yt n) := by ring
      rw [hre]; exact hDden_yt.neg

/-- **Effective Eisenstein Theorem (Unramified Case `ν = 0`)**:
Whenever the discriminant/resultant `Res_Y(G, G_Y)` does not vanish at `s = 0` (`ν = 0`),
the full `BranchCommonDenomHyp` bound holds unconditionally with `C_eis = 400`, `e_eis = 5`. -/
theorem effective_eisenstein_unramified
    {d D_s L L_R m_R H N : ℕ} {c_Y : ℤ}
    {G : Polynomial (Polynomial QbarEis)} {y : ℕ → QbarEis}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hLR : 1 ≤ L_R) (hmR : 1 ≤ m_R) (hH : 1 ≤ H) (hcY : c_Y ≠ 0)
    (hG_deg : G.natDegree = d)
    (hG_lc : G.coeff d = Polynomial.C (c_Y : QbarEis))
    (hG_sdeg : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hG_int : ∀ j k, IsIntegral ℤ ((L : QbarEis) * (G.coeff j).coeff k))
    (hG_norm : ∀ (σ : QbarEis →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H : ℝ))
    (hR_ne : (G.resultant G.derivative d (d - 1)).coeff 0 ≠ 0)
    (hR_int : IsIntegral ℤ ((L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff 0))
    (hR_deg : Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        ({(L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff 0} : Set QbarEis)) ≤ m_R)
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ D_den : ℕ, 1 ≤ D_den ∧
      D_den.size ≤ 400 * (d + D_s + m_R + N + L.size + L_R.size + H.size + 1) ^ 5 ∧
      ∀ n ≤ N, IsIntegral ℤ ((D_den : QbarEis) * y n) := by
  have hprefix0 : ∀ n ≤ 0, IsIntegral ℤ (((1 : ℕ) : QbarEis) * (((L * c_Y : ℤ) : QbarEis) * y n)) := by
    intro n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    rw [Nat.cast_one, one_mul]
    set yt : ℕ → QbarEis := fun k => ((L * c_Y : ℤ) : QbarEis) * y k
    have hseq : seqTrunc yt 1 = Polynomial.C ((L * c_Y : ℤ) : QbarEis) * seqTrunc y 1 := by
      ext k
      rw [seqTrunc_coeff, Polynomial.coeff_C_mul, seqTrunc_coeff]
      split_ifs <;> simp [yt]
    have hroot1 : (Polynomial.X : Polynomial QbarEis) ^ 1 ∣
        (monicizeBivPoly d L c_Y G).eval (seqTrunc yt 1) := by
      rw [hseq, monicizeBivPoly_eval_scale hd hG_deg hG_lc]
      exact dvd_mul_of_dvd_right (hroot 1) _
    exact monic_formal_root_zero_isIntegral monicizeBivPoly_monic
      (monicizeBivPoly_isIntegral hG_int) hroot1
  obtain ⟨D_den, hpos, hsize, hint⟩ :=
    effective_eisenstein_of_prefix (D_μ := 1) (ν := 0) hd hL hLR hmR hH hcY le_rfl
      hG_deg hG_lc hG_sdeg hG_int hG_norm hR_ne (fun k hk => False.elim (Nat.not_lt_zero k hk))
      hR_int hR_deg hroot hprefix0
  refine ⟨D_den, hpos, ?_, hint⟩
  have h1size : (1 : ℕ).size = 1 := by decide
  rw [h1size] at hsize
  linarith

/-- **Initial-Prefix Reduction for Full `BranchCommonDenomHyp`**:
Full `BranchCommonDenomHyp` (all `ν ≥ 0`) reduces to bounding a common denominator `D_μ`
for the finite initial prefix `n ≤ ν` of the monicized power series `yt n = (L * c_Y) * y n`. -/
def BranchInitialPrefixHyp : Prop :=
  ∃ C_pre e_pre : ℕ,
    ∀ (d D_s L L_R m_R H ν : ℕ) (c_Y : ℤ)
      (G : Polynomial (Polynomial QbarEis)) (y : ℕ → QbarEis),
      1 ≤ d → 1 ≤ L → 1 ≤ L_R → 1 ≤ m_R → 1 ≤ H → c_Y ≠ 0 →
      G.natDegree = d →
      G.coeff d = Polynomial.C (c_Y : QbarEis) →
      (∀ j, (G.coeff j).natDegree ≤ D_s) →
      (∀ j k, IsIntegral ℤ ((L : QbarEis) * (G.coeff j).coeff k)) →
      (∀ (σ : QbarEis →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H : ℝ)) →
      (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0 →
      (∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0) →
      IsIntegral ℤ ((L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff ν) →
      Module.finrank ℚ
        (IntermediateField.adjoin ℚ
          ({(L_R : QbarEis) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarEis)) ≤ m_R →
      (∀ M, (Polynomial.X : Polynomial QbarEis) ^ M ∣ G.eval (seqTrunc y M)) →
      ∃ D_μ : ℕ, 1 ≤ D_μ ∧
        D_μ.size ≤ C_pre * (d + D_s + m_R + L.size + L_R.size + H.size + 1) ^ e_pre ∧
        ∀ n ≤ ν, IsIntegral ℤ ((D_μ : QbarEis) * (((L * c_Y : ℤ) : QbarEis) * y n))

theorem branchCommonDenomHyp_of_initial_prefix_bound (hpre : BranchInitialPrefixHyp) :
    BranchCommonDenomHyp := by
  rcases hpre with ⟨C_pre, e_pre, hpre⟩
  refine ⟨200 * (C_pre + 1), 5 + e_pre, ?_⟩
  intro d D_s L L_R m_R H ν N c_Y G y hd hL hLR hmR hH hcY hG_deg hG_lc hG_sdeg hG_int
    hG_norm hR_ne hR_below hR_int hR_deg hroot
  obtain ⟨D_μ, hDμ_pos, hDμ_size, hprefix⟩ :=
    hpre d D_s L L_R m_R H ν c_Y G y hd hL hLR hmR hH hcY hG_deg hG_lc hG_sdeg hG_int
      hG_norm hR_ne hR_below hR_int hR_deg hroot
  obtain ⟨D_den, hpos, hsize, hint⟩ :=
    effective_eisenstein_of_prefix hd hL hLR hmR hH hcY hDμ_pos hG_deg hG_lc hG_sdeg hG_int
      hG_norm hR_ne hR_below hR_int hR_deg hroot hprefix
  refine ⟨D_den, hpos, ?_, hint⟩
  set S : ℕ := d + D_s + m_R + N + L.size + L_R.size + H.size + 1
  have hS_pos : 1 ≤ S := by omega
  have hS_sub : d + D_s + m_R + L.size + L_R.size + H.size + 1 ≤ S := by omega
  have hDμ_le : D_μ.size + 1 ≤ (C_pre + 1) * S ^ e_pre := by
    have h1 : D_μ.size ≤ C_pre * S ^ e_pre :=
      le_trans hDμ_size (Nat.mul_le_mul_left C_pre (Nat.pow_le_pow_left hS_sub e_pre))
    have h2 : 1 ≤ S ^ e_pre := Nat.one_le_pow e_pre S hS_pos
    calc D_μ.size + 1 ≤ C_pre * S ^ e_pre + S ^ e_pre := Nat.add_le_add h1 h2
      _ = (C_pre + 1) * S ^ e_pre := by ring
  calc D_den.size
      ≤ 200 * S ^ 5 * (D_μ.size + 1) := hsize
    _ ≤ 200 * S ^ 5 * ((C_pre + 1) * S ^ e_pre) := Nat.mul_le_mul_left _ hDμ_le
    _ = 200 * (C_pre + 1) * (S ^ 5 * S ^ e_pre) := by ring
    _ = 200 * (C_pre + 1) * S ^ (5 + e_pre) := by rw [← pow_add]

end EffectiveEisensteinMain

end Smale5
