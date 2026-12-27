/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.GaussNormDisk
import Smale5.Series.RootDeflation

/-! # Bézout cofactors and Gauss norms on a disk

The Sylvester matrix gives a Bézout identity for the power series. The identity controls
the Gauss norm on a disk without zeros.
-/

open scoped BigOperators Classical
open Polynomial

namespace Smale5

/-! ### 1. Canonical Adjugate Sylvester–Bézout Cofactors and Mod-`X^M` Stability -/

section CanonicalSylvesterBezout

/-- Row-vector multiplication `∑ i, X^i * C (sylvester f g m n i j)` recovers `X^{j₁} * g` on the
first `m` columns and `X^{j₁} * f` on the last `n` columns. -/
private lemma sylvester_col_poly_eval_bdn {R : Type*} [CommRing R]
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

/-- Canonical adjugate-based first Bézout cofactor `U` for `Polynomial.sylvester f g m n`. -/
noncomputable def sylvesterBezoutU {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hmn : 1 ≤ m + n) : R[X] :=
  let adjM := (Polynomial.sylvester f g m n).adjugate
  let z₀ : Fin (m + n) := ⟨0, hmn⟩
  ∑ j₁ : Fin n, Polynomial.C (adjM (Fin.natAdd m j₁) z₀) * Polynomial.X ^ j₁.1

/-- Canonical adjugate-based second Bézout cofactor `V` for `Polynomial.sylvester f g m n`. -/
noncomputable def sylvesterBezoutV {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hmn : 1 ≤ m + n) : R[X] :=
  let adjM := (Polynomial.sylvester f g m n).adjugate
  let z₀ : Fin (m + n) := ⟨0, hmn⟩
  ∑ j₁ : Fin m, Polynomial.C (adjM (Fin.castAdd n j₁) z₀) * Polynomial.X ^ j₁.1

lemma sylvesterBezoutV_natDegree_le {R : Type*} [CommRing R]
    (f g : R[X]) (m n : ℕ) (hmn : 1 ≤ m + n) :
    (sylvesterBezoutV f g m n hmn).natDegree ≤ m - 1 := by
  unfold sylvesterBezoutV
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j₁ _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  exact le_trans (Polynomial.natDegree_X_pow_le _) (by omega)

/-- Exact Sylvester–Bézout identity for the canonical cofactors `sylvesterBezoutU` and
`sylvesterBezoutV`. -/
theorem sylvesterBezout_identity {R : Type*} [CommRing R]
    {f g : R[X]} {m n : ℕ} (hmn : 1 ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    sylvesterBezoutU f g m n hmn * f + sylvesterBezoutV f g m n hmn * g =
      Polynomial.C (Polynomial.resultant f g m n) := by
  let M : Matrix (Fin (m + n)) (Fin (m + n)) R := Polynomial.sylvester f g m n
  let adjM : Matrix (Fin (m + n)) (Fin (m + n)) R := M.adjugate
  let z₀ : Fin (m + n) := ⟨0, hmn⟩
  have hmul : M * adjM = M.det • (1 : Matrix (Fin (m + n)) (Fin (m + n)) R) :=
    Matrix.mul_adjugate M
  have hrow : ∀ i : Fin (m + n),
      ∑ j : Fin (m + n), M i j * adjM j z₀ = if i = z₀ then M.det else 0 := by
    intro i
    have h := congrFun (congrFun hmul i) z₀
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hsum_split :
      sylvesterBezoutU f g m n hmn * f + sylvesterBezoutV f g m n hmn * g =
      ∑ j : Fin (m + n),
        (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j)) *
          Polynomial.C (adjM j z₀) := by
    rw [Fin.sum_univ_add]
    have h1 : sylvesterBezoutV f g m n hmn * g = ∑ j₁ : Fin m,
        (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i (Fin.castAdd n j₁))) *
          Polynomial.C (adjM (Fin.castAdd n j₁) z₀) := by
      unfold sylvesterBezoutV
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j₁ _
      rw [sylvester_col_poly_eval_bdn hf hg (Fin.castAdd n j₁), Fin.addCases_left]
      ring
    have h2 : sylvesterBezoutU f g m n hmn * f = ∑ j₁ : Fin n,
        (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i (Fin.natAdd m j₁))) *
          Polynomial.C (adjM (Fin.natAdd m j₁) z₀) := by
      unfold sylvesterBezoutU
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j₁ _
      rw [sylvester_col_poly_eval_bdn hf hg (Fin.natAdd m j₁), Fin.addCases_right]
      ring
    rw [h1, h2, add_comm]
  rw [hsum_split]
  have hswap :
      ∑ j : Fin (m + n),
        (∑ i : Fin (m + n), (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (M i j)) *
          Polynomial.C (adjM j z₀) =
      ∑ i : Fin (m + n),
        (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (∑ j : Fin (m + n), M i j * adjM j z₀) := by
    trans (∑ j : Fin (m + n), ∑ i : Fin (m + n),
        (Polynomial.X : R[X]) ^ i.1 * (Polynomial.C (M i j) * Polynomial.C (adjM j z₀)))
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
  rw [hswap]
  have hterm : ∀ i : Fin (m + n),
      (Polynomial.X : R[X]) ^ i.1 * Polynomial.C (∑ j : Fin (m + n), M i j * adjM j z₀) =
      if i = z₀ then Polynomial.C M.det else 0 := by
    intro i
    rw [hrow i]
    split_ifs with hi
    · subst hi; simp [z₀]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp [M, Polynomial.resultant]

/-- Mod-`X^M` stability of the canonical adjugate cofactor `sylvesterBezoutV`:
if `f₁ ≡ f₂ (mod X^M)` and `g₁ ≡ g₂ (mod X^M)` coefficient-wise in `K[T][Y]`, then
`sylvesterBezoutV f₁ g₁ ≡ sylvesterBezoutV f₂ g₂ (mod X^M)` coefficient-wise. -/
theorem sylvesterBezoutV_congr_mod_X_pow {K : Type*} [Field K]
    {f₁ f₂ g₁ g₂ : Polynomial (Polynomial K)} {m n M : ℕ} (hmn : 1 ≤ m + n)
    (hf : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ f₁.coeff j - f₂.coeff j)
    (hg : ∀ j, (Polynomial.X : Polynomial K) ^ M ∣ g₁.coeff j - g₂.coeff j) :
    ∀ j, (Polynomial.X : Polynomial K) ^ M ∣
      (sylvesterBezoutV f₁ g₁ m n hmn).coeff j - (sylvesterBezoutV f₂ g₂ m n hmn).coeff j := by
  let I : Ideal (Polynomial K) := Ideal.span {(Polynomial.X : Polynomial K) ^ M}
  let π : Polynomial K →+* Polynomial K ⧸ I := Ideal.Quotient.mk I
  have hπ_eq : ∀ p q : Polynomial K,
      (Polynomial.X : Polynomial K) ^ M ∣ p - q ↔ π p = π q := by
    intro p q
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hmat : (Polynomial.sylvester f₁ g₁ m n).map π = (Polynomial.sylvester f₂ g₂ m n).map π := by
    ext i j
    simp only [Matrix.map_apply, Polynomial.sylvester, Matrix.of_apply]
    refine j.addCases (fun j₁ => ?_) (fun j₁ => ?_)
    · simp only [Fin.addCases_left]
      split_ifs
      · exact (hπ_eq _ _).mp (hg _)
      · rfl
    · simp only [Fin.addCases_right]
      split_ifs
      · exact (hπ_eq _ _).mp (hf _)
      · rfl
  have hadj : ∀ i j, π ((Polynomial.sylvester f₁ g₁ m n).adjugate i j) =
      π ((Polynomial.sylvester f₂ g₂ m n).adjugate i j) := by
    intro i j
    have h1 : (π.mapMatrix (Polynomial.sylvester f₁ g₁ m n).adjugate) i j =
        (π.mapMatrix (Polynomial.sylvester f₂ g₂ m n).adjugate) i j := by
      rw [RingHom.map_adjugate, RingHom.map_adjugate]
      change ((Polynomial.sylvester f₁ g₁ m n).map π).adjugate i j =
        ((Polynomial.sylvester f₂ g₂ m n).map π).adjugate i j
      rw [hmat]
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h1
  intro j
  rw [hπ_eq]
  unfold sylvesterBezoutV
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  split_ifs
  · exact hadj _ _
  · rfl

/-- `v`-integrality of the canonical Sylvester–Bézout cofactor `sylvesterBezoutV`:
if all coefficients of `f, g ∈ K[T][Y]` have `v ≤ 1`, then so do all coefficients of
`sylvesterBezoutV f g m n hmn`. -/
theorem val_sylvesterBezoutV_le_one {K : Type*} [Field K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {f g : Polynomial (Polynomial K)} {m n : ℕ} (hmn : 1 ≤ m + n)
    (hf : ∀ j k, v ((f.coeff j).coeff k) ≤ 1)
    (hg : ∀ j k, v ((g.coeff j).coeff k) ≤ 1) :
    ∀ j k, v (((sylvesterBezoutV f g m n hmn).coeff j).coeff k) ≤ 1 := by
  have hmat_val : ∀ (i j : Fin (m + n)) (k : ℕ),
      v ((Polynomial.sylvester f g m n i j).coeff k) ≤ 1 := by
    intro i j k
    simp only [Polynomial.sylvester, Matrix.of_apply]
    refine j.addCases (fun j₁ => ?_) (fun j₁ => ?_)
    · simp only [Fin.addCases_left]
      split_ifs
      · exact hg _ k
      · simp
    · simp only [Fin.addCases_right]
      split_ifs
      · exact hf _ k
      · simp
  -- Lift the Sylvester matrix entrywise to `Polynomial v.integer`.
  let ι : v.integer →+* K := v.integer.subtype
  let ιP : Polynomial v.integer →+* Polynomial K := Polynomial.mapRingHom ι
  have hlift_poly : ∀ p : Polynomial K, (∀ k, v (p.coeff k) ≤ 1) →
      ∃ p₀ : Polynomial v.integer, ιP p₀ = p := by
    intro p hp
    refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.C ⟨p.coeff k, hp k⟩ * Polynomial.X ^ k, ?_⟩
    ext k
    simp only [ιP, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rw [map_sum]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]; rfl
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hk))
    · rw [Finset.sum_eq_zero]
      · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hbk : k ≠ b := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbk]
  have hlift_mat : ∃ M₀ : Matrix (Fin (m + n)) (Fin (m + n)) (Polynomial v.integer),
      M₀.map ιP = Polynomial.sylvester f g m n := by
    choose M₀ hM₀ using fun i j => hlift_poly (Polynomial.sylvester f g m n i j) (hmat_val i j)
    exact ⟨M₀, funext fun i => funext fun j => hM₀ i j⟩
  obtain ⟨M₀, hM₀⟩ := hlift_mat
  have hadj_val : ∀ (i j : Fin (m + n)) (k : ℕ),
      v (((Polynomial.sylvester f g m n).adjugate i j).coeff k) ≤ 1 := by
    intro i j k
    have heq : (Polynomial.sylvester f g m n).adjugate = M₀.adjugate.map ιP := by
      rw [← hM₀]
      exact (RingHom.map_adjugate ιP M₀).symm
    rw [heq, Matrix.map_apply]
    simp only [ιP, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (M₀.adjugate i j |>.coeff k).2
  intro j k
  unfold sylvesterBezoutV
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun j₁ _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hadj_val _ _ k
  · simp

end CanonicalSylvesterBezout

/-! ### 2. Canonical Formal Power-Series Bézout Cofactor `seriesBezoutCofactor` -/

section SeriesBezoutCofactor

variable {K : Type*} [Field K]

/-- Canonical formal power-series Bézout cofactor `b : ℕ → K` associated to a series `c` of
degree `d` and a formal root `y`: its `k`-th coefficient is extracted from the adjugate
Sylvester–Bézout cofactor of `bivTrunc c (k + 1) d` and its `Y`-derivative, evaluated at
`seqTrunc y (k + 1)`. -/
noncomputable def seriesBezoutCofactor (c : ℕ → ℕ → K) (y : ℕ → K) (d k : ℕ) : K :=
  if h : 1 ≤ d then
    let G := bivTrunc c (k + 1) d
    ((sylvesterBezoutV G G.derivative d (d - 1) (by omega)).eval (seqTrunc y (k + 1))).coeff k
  else 0

private lemma seqTrunc_sub_dvd_bdn (y : ℕ → K) {M N : ℕ} (hMN : M ≤ N) :
    (Polynomial.X : Polynomial K) ^ M ∣ seqTrunc y N - seqTrunc y M := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
    ite_eq_left (by omega : k < N), ite_eq_left hk, sub_self]

/-- Truncation invariance of `seriesBezoutCofactor`: for any `k < M` and `1 ≤ d`, evaluating the
truncation-`M` canonical Bézout cofactor at `seqTrunc y M` recovers `seriesBezoutCofactor c y d k`. -/
theorem seriesBezoutCofactor_eq_trunc (c : ℕ → ℕ → K) (y : ℕ → K) {d M k : ℕ}
    (hd : 1 ≤ d) (hM : k < M) :
    ((sylvesterBezoutV (bivTrunc c M d) (bivTrunc c M d).derivative d (d - 1) (by omega)).eval
      (seqTrunc y M)).coeff k = seriesBezoutCofactor c y d k := by
  unfold seriesBezoutCofactor
  simp only [hd, ↓reduceDIte]
  set GM := bivTrunc c M d
  set Gk := bivTrunc c (k + 1) d
  set VM := sylvesterBezoutV GM GM.derivative d (d - 1) (by omega)
  set Vk := sylvesterBezoutV Gk Gk.derivative d (d - 1) (by omega)
  have hG_congr : ∀ j, (Polynomial.X : Polynomial K) ^ (k + 1) ∣ GM.coeff j - Gk.coeff j :=
    fun j => bivTrunc_sub_dvd_of_le c (d := d) (by omega) j
  have hGD_congr : ∀ j, (Polynomial.X : Polynomial K) ^ (k + 1) ∣
      GM.derivative.coeff j - Gk.derivative.coeff j := by
    intro j
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, ← sub_mul]
    exact dvd_mul_of_dvd_left (hG_congr (j + 1)) _
  have hV_congr : ∀ j, (Polynomial.X : Polynomial K) ^ (k + 1) ∣ VM.coeff j - Vk.coeff j :=
    sylvesterBezoutV_congr_mod_X_pow (by omega) hG_congr hGD_congr
  have h1 : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
      VM.eval (seqTrunc y M) - VM.eval (seqTrunc y (k + 1)) :=
    dvd_trans (seqTrunc_sub_dvd_bdn y (by omega : k + 1 ≤ M))
      (Polynomial.sub_dvd_eval_sub (seqTrunc y M) (seqTrunc y (k + 1)) VM)
  have h2 : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
      VM.eval (seqTrunc y (k + 1)) - Vk.eval (seqTrunc y (k + 1)) := by
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
    refine Finset.dvd_sum fun j _ => ?_
    rw [Polynomial.coeff_sub]
    exact dvd_mul_of_dvd_left (hV_congr j) _
  have hdvd : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
      VM.eval (seqTrunc y M) - Vk.eval (seqTrunc y (k + 1)) := by
    have hrew : VM.eval (seqTrunc y M) - Vk.eval (seqTrunc y (k + 1)) =
        (VM.eval (seqTrunc y M) - VM.eval (seqTrunc y (k + 1))) +
        (VM.eval (seqTrunc y (k + 1)) - Vk.eval (seqTrunc y (k + 1))) := by ring
    rw [hrew]
    exact dvd_add h1 h2
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- **Exact All-Orders Formal Power-Series Bézout Identity**:
for any monic series `c` of degree `d ≥ 1` and any formal root `y`,
`cauchyMul (seriesBezoutCofactor c y d) (seriesDerivEval c y d) k = seriesDiscCoeff c d k`
for every `k : ℕ`. -/
theorem cauchyMul_seriesBezoutCofactor_seriesDerivEval
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M)) :
    ∀ k : ℕ, cauchyMul (seriesBezoutCofactor c y d) (seriesDerivEval c y d) k =
      seriesDiscCoeff c d k := by
  intro k
  let M : ℕ := k + 1
  set G := bivTrunc c M d
  set a := seqTrunc y M
  have hG_deg : G.natDegree ≤ d := bivTrunc_natDegree_le c M d
  have hGD_deg : G.derivative.natDegree ≤ d - 1 :=
    le_trans (Polynomial.natDegree_derivative_le G) (Nat.sub_le_sub_right hG_deg 1)
  have hbez := sylvesterBezout_identity (f := G) (g := G.derivative) (m := d) (n := d - 1)
    (by omega) hG_deg hGD_deg
  have heval := congrArg (fun P => P.eval a) hbez
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at heval
  have hU_dvd : (Polynomial.X : Polynomial K) ^ M ∣
      (sylvesterBezoutU G G.derivative d (d - 1) (by omega)).eval a * G.eval a :=
    dvd_mul_of_dvd_right (hroot M) _
  have hU_coeff : ((sylvesterBezoutU G G.derivative d (d - 1) (by omega)).eval a * G.eval a).coeff k = 0 :=
    (Polynomial.X_pow_dvd_iff.mp hU_dvd) k (Nat.lt_succ_self k)
  have hcoeff := congrArg (fun p => p.coeff k) heval
  rw [Polynomial.coeff_add, hU_coeff, zero_add] at hcoeff
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((sylvesterBezoutV G G.derivative d (d - 1) (by omega)).eval a).coeff i * (G.derivative.eval a).coeff j)] at hcoeff
  have hLHS : ∑ i ∈ Finset.range (k + 1),
      ((sylvesterBezoutV G G.derivative d (d - 1) (by omega)).eval a).coeff i *
        (G.derivative.eval a).coeff (k - i) =
      cauchyMul (seriesBezoutCofactor c y d) (seriesDerivEval c y d) k := by
    unfold cauchyMul
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < M := by have := Finset.mem_range.mp hi; omega
    have hki : k - i < M := by omega
    rw [seriesBezoutCofactor_eq_trunc c y hd hik, seriesDerivEval_eq_trunc c y hki]
  rw [hLHS] at hcoeff
  rw [hcoeff]
  exact seriesDiscCoeff_eq_trunc c (Nat.lt_succ_self k)

/-- Clean weighted sum bound for `valRat v`. -/
private lemma valRat_finset_sum_mul_pow_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ι : Type*} (s : Finset ι) (f : ι → K) (c : WithZero (Multiplicative ℚ))
    (hf : ∀ i ∈ s, valToRat (v (f i)) * c ≤ 1) :
    valToRat (v (∑ i ∈ s, f i)) * c ≤ 1 := by
  have h1 : valRat v (∑ i ∈ s, f i) * c ≤ 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hadd : valRat v (f a + ∑ i ∈ s, f i) ≤ max (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) :=
        (valRat v).map_add _ _
      rcases le_total (valRat v (f a)) (valRat v (∑ i ∈ s, f i)) with hle | hle
      · rw [max_eq_right hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
      · rw [max_eq_left hle] at hadd
        exact le_trans (mul_le_mul_of_nonneg_right hadd zero_le)
          (hf a (Finset.mem_cons_self a s))
  simpa only [valRat_apply] using h1

private lemma valRat_poly_mul_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {p q : Polynomial K}
    (hp : ∀ m, valToRat (v (p.coeff m)) * ρ ^ m ≤ 1)
    (hq : ∀ m, valToRat (v (q.coeff m)) * ρ ^ m ≤ 1) :
    ∀ k, valToRat (v ((p * q).coeff k)) * ρ ^ k ≤ 1 := by
  intro k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  refine valRat_finset_sum_mul_pow_le_one v _ _ (ρ ^ k) fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ρ ^ k = ρ ^ i * ρ ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik]
  rw [map_mul, map_mul, hpow]
  calc valToRat (v (p.coeff i)) * valToRat (v (q.coeff (k - i))) * (ρ ^ i * ρ ^ (k - i))
      = (valToRat (v (p.coeff i)) * ρ ^ i) * (valToRat (v (q.coeff (k - i))) * ρ ^ (k - i)) := by rw [mul_mul_mul_comm]
    _ ≤ 1 * 1 := mul_le_mul' (hp i) (hq (k - i))
    _ = 1 := mul_one 1

private lemma valRat_poly_pow_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)}
    {a : Polynomial K}
    (ha : ∀ m, valToRat (v (a.coeff m)) * ρ ^ m ≤ 1) :
    ∀ n m, valToRat (v ((a ^ n).coeff m)) * ρ ^ m ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with hm
    · subst hm; simp
    · simp
  | succ n ih =>
    intro m
    rw [pow_succ]
    exact valRat_poly_mul_le_one v ih ha m

private lemma valRat_poly_eval_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ρ : WithZero (Multiplicative ℚ)} (hρ_le : ρ ≤ 1)
    {P : Polynomial (Polynomial K)} {a : Polynomial K}
    (hP : ∀ j m, v ((P.coeff j).coeff m) ≤ 1)
    (ha : ∀ m, valToRat (v (a.coeff m)) * ρ ^ m ≤ 1) :
    ∀ k, valToRat (v ((P.eval a).coeff k)) * ρ ^ k ≤ 1 := by
  intro k
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine valRat_finset_sum_mul_pow_le_one v _ _ (ρ ^ k) fun j _ => ?_
  refine valRat_poly_mul_le_one v (fun m => ?_) (valRat_poly_pow_le_one v ha j) k
  calc valToRat (v ((P.coeff j).coeff m)) * ρ ^ m
      ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hP j m)) (pow_le_one' hρ_le m)
    _ = 1 := mul_one 1

/-- Disk Gauss-norm `≤ 1` bound for `seriesBezoutCofactor`: if `c` is `v`-integral and
`∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1` for `ρ ≤ 1`, then
`∀ k, valToRat (v (seriesBezoutCofactor c y d k)) * ρ ^ k ≤ 1`. -/
theorem diskGauss_seriesBezoutCofactor_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {ρ : WithZero (Multiplicative ℚ)} (hρ_le : ρ ≤ 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy : ∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1) :
    ∀ k, valToRat (v (seriesBezoutCofactor c y d k)) * ρ ^ k ≤ 1 := by
  intro k
  unfold seriesBezoutCofactor
  split_ifs with hd
  · set G := bivTrunc c (k + 1) d
    have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (k + 1) d
    have hGD_val : ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := val_deriv_biv_le_one v hG_val
    have hV_val := val_sylvesterBezoutV_le_one v (m := d) (n := d - 1) (by omega) hG_val hGD_val
    have ha_val : ∀ m, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * ρ ^ m ≤ 1 := by
      intro m
      rw [seqTrunc_coeff]
      split_ifs
      · exact hy m
      · simp
    exact valRat_poly_eval_le_one v hρ_le hV_val ha_val k
  · simp

/-- Disk Gauss-norm `≤ 1` bound for `seriesDerivEval`: if `c` is `v`-integral and
`∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1` for `ρ ≤ 1`, then
`∀ k, valToRat (v (seriesDerivEval c y d k)) * ρ ^ k ≤ 1`. -/
theorem diskGauss_seriesDerivEval_le_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {ρ : WithZero (Multiplicative ℚ)} (hρ_le : ρ ≤ 1)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy : ∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1) :
    ∀ k, valToRat (v (seriesDerivEval c y d k)) * ρ ^ k ≤ 1 := by
  intro k
  unfold seriesDerivEval
  set G := bivTrunc c (k + 1) d
  have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (k + 1) d
  have hGD_val : ∀ j m, v ((G.derivative.coeff j).coeff m) ≤ 1 := val_deriv_biv_le_one v hG_val
  have ha_val : ∀ m, valToRat (v ((seqTrunc y (k + 1)).coeff m)) * ρ ^ m ≤ 1 := by
    intro m
    rw [seqTrunc_coeff]
    split_ifs
    · exact hy m
    · simp
  exact valRat_poly_eval_le_one v hρ_le hGD_val ha_val k

end SeriesBezoutCofactor

/-! ### 3. Algebraic Newton-Polygon Constant-Slope Rigidity on `(0, R₀)` -/

section ConstantSlopeRigidity

variable {K : Type*} [Field K]

/-- For `a, b > 0` in `WithZero (Multiplicative ℚ)` and `m ≥ 1`, there exists `r > 0` with
`a * r ^ m = b`. -/
private lemma exists_pow_eq_div_rat {a b : WithZero (Multiplicative ℚ)} {m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    ∃ r : WithZero (Multiplicative ℚ), 0 < r ∧ a * r ^ m = b := by
  cases a with
  | zero => exact False.elim (lt_irrefl 0 ha)
  | coe am =>
    cases b with
    | zero => exact False.elim (lt_irrefl 0 hb)
    | coe bm =>
      let aq : ℚ := Multiplicative.toAdd am
      let bq : ℚ := Multiplicative.toAdd bm
      let rq : ℚ := (bq - aq) / (m : ℚ)
      refine ⟨WithZero.coe (Multiplicative.ofAdd rq), WithZero.zero_lt_coe _, ?_⟩
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (WithZero.coe (Multiplicative.ofAdd rq) : WithZero (Multiplicative ℚ)) ^ m =
          WithZero.coe (Multiplicative.ofAdd ((m : ℚ) * rq)) := by
        rw [← WithZero.coe_pow]
        congr 1
      rw [hpow, ← WithZero.coe_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      change aq + (m : ℚ) * rq = bq
      dsimp only [rq]
      field_simp [hm_ne]
      ring

/-- In `WithZero (Multiplicative ℚ)`, if `a * r ^ m = b` with `0 < a` and `1 ≤ m`, then for any
`0 < ρ`, `a * ρ ^ m ≤ b ↔ ρ ≤ r` and `a * ρ ^ m < b ↔ ρ < r`. -/
private lemma mul_pow_le_iff_le_root {a b r ρ : WithZero (Multiplicative ℚ)} {m : ℕ}
    (ha : 0 < a) (hr : 0 < r) (_hρ : 0 < ρ) (hm : 1 ≤ m) (heq : a * r ^ m = b) :
    a * ρ ^ m ≤ b ↔ ρ ≤ r := by
  rw [← heq, mul_le_mul_iff_right₀ ha]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hpow : r ^ m < ρ ^ m := pow_lt_pow_left₀ hlt (le_of_lt hr) (by omega)
    exact not_lt_of_ge h hpow
  · intro h
    exact pow_le_pow_left' h m

private lemma mul_pow_lt_iff_lt_root {a b r ρ : WithZero (Multiplicative ℚ)} {m : ℕ}
    (ha : 0 < a) (_hr : 0 < r) (hρ : 0 < ρ) (hm : 1 ≤ m) (heq : a * r ^ m = b) :
    a * ρ ^ m < b ↔ ρ < r := by
  rw [← heq, mul_lt_mul_iff_right₀ ha]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact not_le_of_gt h (pow_le_pow_left' hle m)
  · intro h
    exact pow_lt_pow_left₀ h (le_of_lt hρ) (by omega)

/-- Helper: in `WithZero (Multiplicative ℚ)`, if `0 < ρ₁ < R₀`, there exists `ρ'` with
`ρ₁ < ρ' < R₀`. -/
private lemma exists_between_rat {ρ₁ R₀ : WithZero (Multiplicative ℚ)}
    (hρ₁_pos : 0 < ρ₁) (hρ₁_lt : ρ₁ < R₀) :
    ∃ ρ' : WithZero (Multiplicative ℚ), ρ₁ < ρ' ∧ ρ' < R₀ := by
  cases ρ₁ with
  | zero => exact False.elim (lt_irrefl 0 hρ₁_pos)
  | coe r1 =>
    cases R₀ with
    | zero => exact False.elim (not_lt_of_ge zero_le hρ₁_lt)
    | coe r0 =>
      have hlt : Multiplicative.toAdd r1 < Multiplicative.toAdd r0 := WithZero.coe_lt_coe.mp hρ₁_lt
      let mid : ℚ := (Multiplicative.toAdd r1 + Multiplicative.toAdd r0) / 2
      refine ⟨WithZero.coe (Multiplicative.ofAdd mid),
        WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd r1 < mid; dsimp [mid]; linarith),
        WithZero.coe_lt_coe.mpr (by change mid < Multiplicative.toAdd r0; dsimp [mid]; linarith)⟩

/-- Helper: in `WithZero (Multiplicative ℚ)`, if `a * ρ ^ m ≤ b * ρ ^ n` for all `0 < ρ < R₀`
(with `0 < R₀`), then `a * R₀ ^ m ≤ b * R₀ ^ n`. -/
theorem le_at_radius_of_forall_lt {a b R₀ : WithZero (Multiplicative ℚ)} {m n : ℕ}
    (hR₀ : 0 < R₀)
    (h : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → a * ρ ^ m ≤ b * ρ ^ n) :
    a * R₀ ^ m ≤ b * R₀ ^ n := by
  by_contra hlt
  push Not at hlt
  cases R₀ with
  | zero => exact False.elim (lt_irrefl 0 hR₀)
  | coe r0 =>
    cases a with
    | zero =>
      simp only [zero_mul] at hlt
      exact not_lt_of_ge zero_le hlt
    | coe am =>
      cases b with
      | zero =>
        simp only [zero_mul] at h
        let ρ₀ : WithZero (Multiplicative ℚ) :=
          WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd r0 - 1))
        have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
        have hρ₀_lt : ρ₀ < WithZero.coe r0 :=
          WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd r0 - 1 < Multiplicative.toAdd r0; linarith)
        have hle := h ρ₀ hρ₀_pos hρ₀_lt
        have hpos : 0 < (WithZero.coe am : WithZero (Multiplicative ℚ)) * ρ₀ ^ m :=
          mul_pos (WithZero.zero_lt_coe _) (pow_pos hρ₀_pos m)
        exact not_lt_of_ge hle hpos
      | coe bm =>
        set aq : ℚ := Multiplicative.toAdd am
        set bq : ℚ := Multiplicative.toAdd bm
        set rq : ℚ := Multiplicative.toAdd r0
        have hpow_m : (WithZero.coe r0 : WithZero (Multiplicative ℚ)) ^ m =
            WithZero.coe (Multiplicative.ofAdd ((m : ℚ) * rq)) := by
          rw [← WithZero.coe_pow]; congr 1
        have hpow_n : (WithZero.coe r0 : WithZero (Multiplicative ℚ)) ^ n =
            WithZero.coe (Multiplicative.ofAdd ((n : ℚ) * rq)) := by
          rw [← WithZero.coe_pow]; congr 1
        rw [hpow_m, hpow_n, ← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_lt_coe] at hlt
        have hgt_q : bq + (n : ℚ) * rq < aq + (m : ℚ) * rq := hlt
        set gap : ℚ := (aq + (m : ℚ) * rq) - (bq + (n : ℚ) * rq)
        have hgap_pos : 0 < gap := by dsimp [gap]; linarith
        set δ : ℚ := gap / (2 * ((m : ℚ) + (n : ℚ) + 1))
        have hδ_pos : 0 < δ := by positivity
        let ρ₀ : WithZero (Multiplicative ℚ) := WithZero.coe (Multiplicative.ofAdd (rq - δ))
        have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
        have hρ₀_lt : ρ₀ < WithZero.coe r0 :=
          WithZero.coe_lt_coe.mpr (by change rq - δ < rq; linarith)
        have hle := h ρ₀ hρ₀_pos hρ₀_lt
        have hpow_m0 : ρ₀ ^ m = WithZero.coe (Multiplicative.ofAdd ((m : ℚ) * (rq - δ))) := by
          dsimp only [ρ₀]; rw [← WithZero.coe_pow]; congr 1
        have hpow_n0 : ρ₀ ^ n = WithZero.coe (Multiplicative.ofAdd ((n : ℚ) * (rq - δ))) := by
          dsimp only [ρ₀]; rw [← WithZero.coe_pow]; congr 1
        rw [hpow_m0, hpow_n0, ← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_le_coe] at hle
        have hle_q : aq + (m : ℚ) * (rq - δ) ≤ bq + (n : ℚ) * (rq - δ) := hle
        have hmn_δ : ((m : ℚ) + (n : ℚ)) * δ < gap := by
          have h1 : (m : ℚ) + (n : ℚ) < 2 * ((m : ℚ) + (n : ℚ) + 1) := by linarith
          have h2 : 0 < 2 * ((m : ℚ) + (n : ℚ) + 1) := by positivity
          calc ((m : ℚ) + (n : ℚ)) * δ
              = ((m : ℚ) + (n : ℚ)) * gap / (2 * ((m : ℚ) + (n : ℚ) + 1)) := by dsimp [δ]; ring
            _ < (2 * ((m : ℚ) + (n : ℚ) + 1)) * gap / (2 * ((m : ℚ) + (n : ℚ) + 1)) := by gcongr
            _ = gap := by field_simp
        have : ((m : ℚ) - (n : ℚ)) * δ ≤ ((m : ℚ) + (n : ℚ)) * δ := by
          have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
          nlinarith
        dsimp only [gap] at hmn_δ
        linarith

/-- Helper: in `WithZero (Multiplicative ℚ)`, if `0 < q < 1` and `0 < ε`, then `B * q ^ k < ε`
for all sufficiently large `k`. -/
private lemma exists_mul_pow_lt_of_lt_one_bdn {q B ε : WithZero (Multiplicative ℚ)}
    (hq_pos : 0 < q) (hq_lt : q < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, B * q ^ k < ε := by
  cases B with
  | zero => exact ⟨0, fun _ _ => by simpa using hε⟩
  | coe bm =>
    cases q with
    | zero => exact False.elim (lt_irrefl 0 hq_pos)
    | coe qm =>
      cases ε with
      | zero => exact False.elim (lt_irrefl 0 hε)
      | coe εm =>
        have hq_neg : Multiplicative.toAdd qm < 0 := WithZero.coe_lt_coe.mp hq_lt
        have hpos : 0 < -Multiplicative.toAdd qm := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt
          ((Multiplicative.toAdd bm - Multiplicative.toAdd εm) / (-Multiplicative.toAdd qm))
        refine ⟨N, fun k hk => ?_⟩
        have hpow : (WithZero.coe qm : WithZero (Multiplicative ℚ)) ^ k =
            WithZero.coe (Multiplicative.ofAdd ((k : ℚ) * Multiplicative.toAdd qm)) := by
          rw [← WithZero.coe_pow]; congr 1
        rw [hpow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
        change Multiplicative.toAdd bm + (k : ℚ) * Multiplicative.toAdd qm < Multiplicative.toAdd εm
        have hkN : (N : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk
        have h1 : Multiplicative.toAdd bm - Multiplicative.toAdd εm <
            (N : ℚ) * (-Multiplicative.toAdd qm) := (div_lt_iff₀ hpos).mp hN
        have h2 : (N : ℚ) * (-Multiplicative.toAdd qm) ≤ (k : ℚ) * (-Multiplicative.toAdd qm) :=
          mul_le_mul_of_nonneg_right hkN (le_of_lt hpos)
        linarith

/-- **Algebraic Newton-Polygon Constant-Slope Rigidity**:
if `f : ℕ → K` has exact vanishing order `μ` (`f μ ≠ 0` and `∀ k < μ, f k = 0`), is bounded on
every circle `0 < ρ < R₀`, and has a singleton disk Gauss maximizer `IsDiskGaussMax v ρ f M a a`
on every circle `0 < ρ < R₀`, then the maximizing index is identically `μ` for all `0 < ρ < R₀`,
with `IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ`. -/
theorem isDiskGaussMax_const_slope_of_singleton
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {f : ℕ → K} {μ : ℕ} {R₀ : WithZero (Multiplicative ℚ)}
    (hfμ : f μ ≠ 0)
    (hf_lt : ∀ k < μ, f k = 0)
    (hbdd : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ f)
    (hsing : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∃ M a, IsDiskGaussMax v ρ f M a a) :
    ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ := by
  intro ρ₁ hρ₁_pos hρ₁_lt
  obtain ⟨M₁, a₁, hmax₁⟩ := hsing ρ₁ hρ₁_pos hρ₁_lt
  suffices ha₁_eq : a₁ = μ by
    subst ha₁_eq
    have hM₁ : M₁ = valToRat (v (f a₁)) * ρ₁ ^ a₁ := hmax₁.2.2.2.1.symm
    rwa [hM₁] at hmax₁
  by_contra hne
  have hμ_lt_a₁ : μ < a₁ := by
    by_contra hle
    have ha₁_lt : a₁ < μ := by omega
    have h0 := hf_lt a₁ ha₁_lt
    have hMpos := hmax₁.1
    rw [← hmax₁.2.2.2.1, h0, map_zero, map_zero, zero_mul] at hMpos
    exact lt_irrefl 0 hMpos
  -- Step 1: pick `ρ'` with `ρ₁ < ρ' < R₀` and bound the tail `k > N` uniformly for all `0 < ρ ≤ ρ₁`.
  obtain ⟨ρ', hρ₁_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat hρ₁_pos hρ₁_lt
  have hρ'_pos : 0 < ρ' := lt_trans hρ₁_pos hρ₁_lt_ρ'
  obtain ⟨B, hB⟩ := hbdd ρ' hρ'_pos hρ'_lt_R₀
  have hμ_pos : 0 < valToRat (v (f μ)) :=
    (valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hfμ))
  have hq_pos : 0 < ρ₁ * ρ'⁻¹ := mul_pos hρ₁_pos (inv_pos.mpr hρ'_pos)
  have hq_lt : ρ₁ * ρ'⁻¹ < 1 := by
    calc ρ₁ * ρ'⁻¹ < ρ' * ρ'⁻¹ := (mul_lt_mul_iff_left₀ (inv_pos.mpr hρ'_pos)).mpr hρ₁_lt_ρ'
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hρ'_pos)
  obtain ⟨N₀, hN₀⟩ := exists_mul_pow_lt_of_lt_one_bdn (B := B) hq_pos hq_lt
    (mul_pos hμ_pos (pow_pos hρ₁_pos μ))
  let N : ℕ := max (max N₀ (μ + 1)) a₁
  have htail : ∀ (ρ : WithZero (Multiplicative ℚ)), 0 < ρ → ρ ≤ ρ₁ →
      ∀ k > N, valToRat (v (f k)) * ρ ^ k < valToRat (v (f μ)) * ρ ^ μ := by
    intro ρ hρ_pos hρ_le k hk
    have hk_ge_N₀ : k ≥ N₀ := by omega
    have hk_ge_μ : μ ≤ k := by omega
    have h1 : valToRat (v (f k)) * ρ₁ ^ k < valToRat (v (f μ)) * ρ₁ ^ μ := by
      have hsplit : ρ₁ ^ k = ρ' ^ k * (ρ₁ * ρ'⁻¹) ^ k := by
        rw [← mul_pow, mul_comm ρ' (ρ₁ * ρ'⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hρ'_pos), mul_one]
      calc valToRat (v (f k)) * ρ₁ ^ k
          = (valToRat (v (f k)) * ρ' ^ k) * (ρ₁ * ρ'⁻¹) ^ k := by rw [hsplit, mul_assoc]
        _ ≤ B * (ρ₁ * ρ'⁻¹) ^ k := mul_le_mul_of_nonneg_right (hB k) zero_le
        _ < valToRat (v (f μ)) * ρ₁ ^ μ := hN₀ k hk_ge_N₀
    have hratio_le : ρ * ρ₁⁻¹ ≤ 1 := by
      calc ρ * ρ₁⁻¹ ≤ ρ₁ * ρ₁⁻¹ := mul_le_mul_of_nonneg_right hρ_le zero_le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hρ₁_pos)
    have hpow_ratio : (ρ * ρ₁⁻¹) ^ k ≤ (ρ * ρ₁⁻¹) ^ μ := by
      have hdiff : k = μ + (k - μ) := by omega
      rw [hdiff, pow_add]
      calc (ρ * ρ₁⁻¹) ^ μ * (ρ * ρ₁⁻¹) ^ (k - μ)
          ≤ (ρ * ρ₁⁻¹) ^ μ * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hratio_le _) zero_le
        _ = (ρ * ρ₁⁻¹) ^ μ := mul_one _
    have hρ_eq : ∀ m : ℕ, ρ ^ m = ρ₁ ^ m * (ρ * ρ₁⁻¹) ^ m := fun m => by
      rw [← mul_pow, mul_comm ρ₁ (ρ * ρ₁⁻¹), mul_assoc, inv_mul_cancel₀ (ne_of_gt hρ₁_pos), mul_one]
    rw [hρ_eq k, hρ_eq μ, ← mul_assoc, ← mul_assoc]
    calc (valToRat (v (f k)) * ρ₁ ^ k) * (ρ * ρ₁⁻¹) ^ k
        ≤ (valToRat (v (f k)) * ρ₁ ^ k) * (ρ * ρ₁⁻¹) ^ μ :=
          mul_le_mul_of_nonneg_left hpow_ratio zero_le
      _ < (valToRat (v (f μ)) * ρ₁ ^ μ) * (ρ * ρ₁⁻¹) ^ μ :=
          (mul_lt_mul_iff_left₀ (pow_pos (mul_pos hρ_pos (inv_pos.mpr hρ₁_pos)) μ)).mpr h1
  -- Step 2: collect the finite nonempty set of competing indices `k ∈ (μ, N]` with `f k ≠ 0`.
  let S : Finset ℕ := (Finset.Ioc μ N).filter (fun k => f k ≠ 0)
  have ha₁_ne : f a₁ ≠ 0 := by
    intro h0
    have hMpos := hmax₁.1
    rw [← hmax₁.2.2.2.1, h0, map_zero, map_zero, zero_mul] at hMpos
    exact lt_irrefl 0 hMpos
  have ha₁_mem : a₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hμ_lt_a₁, le_max_right _ _⟩, ha₁_ne⟩
  have hS_ne : S.Nonempty := ⟨a₁, ha₁_mem⟩
  -- For each `k ∈ S`, define the exact rational crossing radius `r k` where `v(f k) * r^k = v(f μ) * r^μ`.
  have hex_r : ∀ k ∈ S, ∃ r : WithZero (Multiplicative ℚ),
      0 < r ∧ valToRat (v (f k)) * r ^ (k - μ) = valToRat (v (f μ)) := by
    intro k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hk_gt : μ < k := (Finset.mem_Ioc.mp hk_mem.1).1
    have hfk_pos : 0 < valToRat (v (f k)) :=
      (valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hk_mem.2))
    exact exists_pow_eq_div_rat hfk_pos hμ_pos (by omega)
  let rFun : ℕ → WithZero (Multiplicative ℚ) := fun k =>
    if hk : k ∈ S then Classical.choose (hex_r k hk) else 1
  have hr_pos : ∀ k ∈ S, 0 < rFun k := fun k hk => by
    simp only [rFun, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hex_r k hk)).1
  have hr_eq : ∀ k ∈ S, valToRat (v (f k)) * (rFun k) ^ (k - μ) = valToRat (v (f μ)) := fun k hk => by
    simp only [rFun, hk, ↓reduceDIte]
    exact (Classical.choose_spec (hex_r k hk)).2
  -- Take the minimum `ρ_* = rFun k_*` over `S`.
  obtain ⟨k_star, hk_star_mem, hk_star_min⟩ := S.exists_min_image rFun hS_ne
  let ρ_star : WithZero (Multiplicative ℚ) := rFun k_star
  have hρ_star_pos : 0 < ρ_star := hr_pos k_star hk_star_mem
  -- Show `ρ_star < ρ₁` using `a₁ ∈ S` and `v(f μ) * ρ₁ ^ μ < v(f a₁) * ρ₁ ^ a₁`.
  have hρ_star_lt_ρ₁ : ρ_star < ρ₁ := by
    have hle_a₁ : ρ_star ≤ rFun a₁ := hk_star_min a₁ ha₁_mem
    have hstrict_a₁ : valToRat (v (f μ)) * ρ₁ ^ μ < valToRat (v (f a₁)) * ρ₁ ^ a₁ := by
      have := hmax₁.2.2.2.2.2.1 μ hμ_lt_a₁
      rwa [← hmax₁.2.2.2.1] at this
    have ha₁_pos : 0 < valToRat (v (f a₁)) :=
      (valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr ha₁_ne))
    have hpow_a₁ : ρ₁ ^ a₁ = ρ₁ ^ (a₁ - μ) * ρ₁ ^ μ := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hμ_lt_a₁)]
    rw [hpow_a₁, ← mul_assoc] at hstrict_a₁
    have hgt_a₁ : valToRat (v (f μ)) < valToRat (v (f a₁)) * ρ₁ ^ (a₁ - μ) :=
      (mul_lt_mul_iff_left₀ (pow_pos hρ₁_pos μ)).mp hstrict_a₁
    have hra₁_lt : rFun a₁ < ρ₁ := by
      by_contra hge
      push Not at hge
      have hle := (mul_pow_le_iff_le_root ha₁_pos (hr_pos a₁ ha₁_mem) hρ₁_pos (by omega)
        (hr_eq a₁ ha₁_mem)).mpr hge
      exact not_lt_of_ge hle hgt_a₁
    exact lt_of_le_of_lt hle_a₁ hra₁_lt
  have hρ_star_lt_R₀ : ρ_star < R₀ := lt_trans hρ_star_lt_ρ₁ hρ₁_lt
  -- Step 3: at `ρ_star`, both `μ` and `k_star > μ` attain the maximum `valToRat (v (f μ)) * ρ_star ^ μ`.
  have hk_star_gt : μ < k_star := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk_star_mem).1).1
  have hM_star_eq : valToRat (v (f k_star)) * ρ_star ^ k_star = valToRat (v (f μ)) * ρ_star ^ μ := by
    have hpow : ρ_star ^ k_star = ρ_star ^ (k_star - μ) * ρ_star ^ μ := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_star_gt)]
    rw [hpow, ← mul_assoc, hr_eq k_star hk_star_mem]
  have hall_le : ∀ k : ℕ, valToRat (v (f k)) * ρ_star ^ k ≤ valToRat (v (f μ)) * ρ_star ^ μ := by
    intro k
    by_cases hk_lt : k < μ
    · rw [hf_lt k hk_lt, map_zero, map_zero, zero_mul]; exact zero_le
    · by_cases hk_eq : k = μ
      · subst hk_eq; exact le_rfl
      · have hk_gt : μ < k := by omega
        by_cases hk_N : k > N
        · exact le_of_lt (htail ρ_star hρ_star_pos (le_of_lt hρ_star_lt_ρ₁) k hk_N)
        · by_cases hfk : f k = 0
          · rw [hfk, map_zero, map_zero, zero_mul]; exact zero_le
          · have hk_mem : k ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt, by omega⟩, hfk⟩
            have hfk_pos : 0 < valToRat (v (f k)) :=
              (valToRat_pos_iff _).mpr (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hfk))
            have hle_r : ρ_star ≤ rFun k := hk_star_min k hk_mem
            have hle_sub := (mul_pow_le_iff_le_root hfk_pos (hr_pos k hk_mem) hρ_star_pos (by omega)
              (hr_eq k hk_mem)).mpr hle_r
            have hpow : ρ_star ^ k = ρ_star ^ (k - μ) * ρ_star ^ μ := by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk_gt)]
            rw [hpow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hle_sub zero_le
  -- Contradict singleton disk Gauss max at `ρ_star`:
  obtain ⟨M_s, a_s, hmax_s⟩ := hsing ρ_star hρ_star_pos hρ_star_lt_R₀
  have hM_s_eq : M_s = valToRat (v (f μ)) * ρ_star ^ μ :=
    le_antisymm (hmax_s.2.2.2.1 ▸ hall_le a_s) (hmax_s.2.2.1 μ)
  have ha_s_eq_μ : a_s = μ := by
    by_contra hne_s
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · exact ne_of_lt (hmax_s.2.2.2.2.2.2 μ hlt) hM_s_eq.symm
    · exact ne_of_lt (hmax_s.2.2.2.2.2.1 μ hgt) hM_s_eq.symm
  subst ha_s_eq_μ
  exact ne_of_lt (hmax_s.2.2.2.2.2.2 k_star hk_star_gt) (hM_s_eq.symm ▸ hM_star_eq)

end ConstantSlopeRigidity

/-! ### 4. Zero-Free Disk Gauss-Norm Rigidity for `seriesDerivEval` and `seriesBezoutCofactor` -/

section DerivEvalDiskRigidity

variable {K : Type*} [Field K]

/-- **Zero-Free Disk Gauss-Norm Rigidity for `seriesDerivEval` (General `d ≥ 1`, All Places)**:
for any monic `v`-integral series `c` of degree `d ≥ 1`, any formal root `y` disk-bounded on the
open disk `0 < ρ < R₀` (`0 < R₀ ≤ 1`), and `IsUnitLeading v (seriesDiscCoeff c d) ν`,
there exists a unique `μ ≤ ν` (the exact vanishing order of `f = seriesDerivEval c y d`) such that:
1. `f μ ≠ 0` and `∀ k < μ, f k = 0`;
2. `∀ ρ, 0 < ρ → ρ < R₀ → IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ`;
3. `∀ k, valToRat (v (f k)) * R₀ ^ k ≤ valToRat (v (f μ)) * R₀ ^ μ`;
4. `valToRat (v (seriesDiscCoeff c d ν)) * R₀ ^ (ν - μ) ≤ valToRat (v (f μ))`. -/
theorem seriesDerivEval_diskGaussMax_of_open_disk
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    {R₀ : WithZero (Multiplicative ℚ)}
    (hd : 1 ≤ d)
    (hR₀_pos : 0 < R₀) (hR₀_le : R₀ ≤ 1)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ → IsDiskBounded v ρ y) :
    ∃ μ ≤ ν,
      seriesDerivEval c y d μ ≠ 0 ∧
      (∀ k < μ, seriesDerivEval c y d k = 0) ∧
      (∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
        IsDiskGaussMax v ρ (seriesDerivEval c y d)
          (valToRat (v (seriesDerivEval c y d μ)) * ρ ^ μ) μ μ) ∧
      (∀ k : ℕ, valToRat (v (seriesDerivEval c y d k)) * R₀ ^ k ≤
        valToRat (v (seriesDerivEval c y d μ)) * R₀ ^ μ) ∧
      valToRat (v (seriesDiscCoeff c d ν)) * R₀ ^ (ν - μ) ≤
        valToRat (v (seriesDerivEval c y d μ)) := by
  let b := seriesBezoutCofactor c y d
  let f := seriesDerivEval c y d
  have hmul : ∀ k, cauchyMul b f k = seriesDiscCoeff c d k :=
    cauchyMul_seriesBezoutCofactor_seriesDerivEval hd hroot
  -- Both `b` and `f` are bounded by `1` on every circle `0 < ρ < R₀`.
  have hy_le_one : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∀ k, valToRat (v (y k)) * ρ ^ k ≤ 1 := by
    intro ρ hρ_pos hρ_lt
    obtain ⟨ρ', hρ_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat hρ_pos hρ_lt
    exact diskGauss_root_le_one v hd hc_mon hc_val hroot hρ_pos hρ_lt_ρ'
      (le_trans (le_of_lt hρ'_lt_R₀) hR₀_le) (hopen ρ' (lt_trans hρ_pos hρ_lt_ρ') hρ'_lt_R₀)
  have hb_le_one : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∀ k, valToRat (v (b k)) * ρ ^ k ≤ 1 := fun ρ hρ_pos hρ_lt =>
    diskGauss_seriesBezoutCofactor_le_one v (le_trans (le_of_lt hρ_lt) hR₀_le) hc_val
      (hy_le_one ρ hρ_pos hρ_lt)
  have hf_le_one : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∀ k, valToRat (v (f k)) * ρ ^ k ≤ 1 := fun ρ hρ_pos hρ_lt =>
    diskGauss_seriesDerivEval_le_one v (le_trans (le_of_lt hρ_lt) hR₀_le) hc_val
      (hy_le_one ρ hρ_pos hρ_lt)
  -- Both `b` and `f` are nonzero because `cauchyMul b f ν = Δ ν ≠ 0`.
  have hb_ne : ∃ k, b k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : cauchyMul b f ν = 0 := by
      unfold cauchyMul
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    rw [hmul ν] at h0
    exact hΔ_ul.1 h0
  have hf_ne : ∃ k, f k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : cauchyMul b f ν = 0 := by
      unfold cauchyMul
      exact Finset.sum_eq_zero fun i _ => by rw [hall (ν - i), mul_zero]
    rw [hmul ν] at h0
    exact hΔ_ul.1 h0
  -- On every circle `0 < ρ < R₀`, both `b` and `f` have singleton disk Gauss maximizers summing to `ν`.
  have hsing_both : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      ∃ M_b M_f a_b a_f,
        IsDiskGaussMax v ρ b M_b a_b a_b ∧
        IsDiskGaussMax v ρ f M_f a_f a_f ∧
        M_b * M_f = valToRat (v (seriesDiscCoeff c d ν)) * ρ ^ ν ∧
        a_b + a_f = ν ∧ M_b ≤ 1 := by
    intro ρ hρ_pos hρ_lt
    obtain ⟨ρ', hρ_lt_ρ', hρ'_lt_R₀⟩ := exists_between_rat hρ_pos hρ_lt
    have hρ'_pos : 0 < ρ' := lt_trans hρ_pos hρ_lt_ρ'
    obtain ⟨M_b, a_b, b_b, hmax_b⟩ :=
      exists_isDiskGaussMax v hρ_pos hρ_lt_ρ' ⟨1, hb_le_one ρ' hρ'_pos hρ'_lt_R₀⟩ hb_ne
    obtain ⟨M_f, a_f, b_f, hmax_f⟩ :=
      exists_isDiskGaussMax v hρ_pos hρ_lt_ρ' ⟨1, hf_le_one ρ' hρ'_pos hρ'_lt_R₀⟩ hf_ne
    have hmax_mul := isDiskGaussMax_cauchyMul v hρ_pos hmax_b hmax_f
    have hmax_Δ : IsDiskGaussMax v ρ (cauchyMul b f)
        (valToRat (v (seriesDiscCoeff c d ν)) * ρ ^ ν) ν ν := by
      have hfun : cauchyMul b f = seriesDiscCoeff c d := funext hmul
      rw [hfun]
      exact isDiskGaussMax_of_isUnitLeading v hΔ_ul hρ_pos (lt_of_lt_of_le hρ_lt hR₀_le)
    obtain ⟨hM_eq, ha_eq, hb_eq⟩ := isDiskGaussMax_unique hmax_mul hmax_Δ
    have hab_b : a_b = b_b := by have := hmax_b.2.1; have := hmax_f.2.1; omega
    have hab_f : a_f = b_f := by have := hmax_b.2.1; have := hmax_f.2.1; omega
    subst hab_b hab_f
    have hMb_le : M_b ≤ 1 := hmax_b.2.2.2.1 ▸ hb_le_one ρ hρ_pos hρ_lt a_b
    exact ⟨M_b, M_f, a_b, a_f, hmax_b, hmax_f, hM_eq, ha_eq, hMb_le⟩
  -- Let `μ` be the minimal index with `f μ ≠ 0`.
  let μ : ℕ := Nat.find hf_ne
  have hfμ : f μ ≠ 0 := Nat.find_spec hf_ne
  have hf_lt : ∀ k < μ, f k = 0 := fun k hk => not_not.mp (Nat.find_min hf_ne hk)
  have hconst_f : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < R₀ →
      IsDiskGaussMax v ρ f (valToRat (v (f μ)) * ρ ^ μ) μ μ :=
    isDiskGaussMax_const_slope_of_singleton v hfμ hf_lt
      (fun ρ hρ_pos hρ_lt => ⟨1, hf_le_one ρ hρ_pos hρ_lt⟩)
      (fun ρ hρ_pos hρ_lt => by
        obtain ⟨_, M_f, _, a_f, _, hmax_f, _, _, _⟩ := hsing_both ρ hρ_pos hρ_lt
        exact ⟨M_f, a_f, hmax_f⟩)
  -- Pick any sample radius `0 < ρ₀ < R₀` to deduce `μ ≤ ν`.
  have hμ_le_ν : μ ≤ ν := by
    cases R₀ with
    | zero => exact False.elim (lt_irrefl 0 hR₀_pos)
    | coe r0 =>
      let ρ₀ : WithZero (Multiplicative ℚ) :=
        WithZero.coe (Multiplicative.ofAdd (Multiplicative.toAdd r0 - 1))
      have hρ₀_pos : 0 < ρ₀ := WithZero.zero_lt_coe _
      have hρ₀_lt : ρ₀ < WithZero.coe r0 :=
        WithZero.coe_lt_coe.mpr (by change Multiplicative.toAdd r0 - 1 < Multiplicative.toAdd r0; linarith)
      obtain ⟨_, M_f, a_b, a_f, _, hmax_f, _, hsum, _⟩ := hsing_both ρ₀ hρ₀_pos hρ₀_lt
      have ⟨_, hμ_eq, _⟩ := isDiskGaussMax_unique hmax_f (hconst_f ρ₀ hρ₀_pos hρ₀_lt)
      omega
  -- Deduce the boundary inequality `valToRat (v (f k)) * R₀ ^ k ≤ valToRat (v (f μ)) * R₀ ^ μ`.
  have hbd_f : ∀ k : ℕ, valToRat (v (f k)) * R₀ ^ k ≤ valToRat (v (f μ)) * R₀ ^ μ := fun k =>
    le_at_radius_of_forall_lt hR₀_pos fun ρ hρ_pos hρ_lt => (hconst_f ρ hρ_pos hρ_lt).2.2.1 k
  -- Deduce `valToRat (v (Δ ν)) * R₀ ^ (ν - μ) ≤ valToRat (v (f μ))`.
  have hΔ_le_fμ : valToRat (v (seriesDiscCoeff c d ν)) * R₀ ^ (ν - μ) ≤ valToRat (v (f μ)) := by
    have hpow0 : valToRat (v (f μ)) = valToRat (v (f μ)) * R₀ ^ 0 := by simp
    rw [hpow0]
    refine le_at_radius_of_forall_lt hR₀_pos fun ρ hρ_pos hρ_lt => ?_
    rw [pow_zero, mul_one]
    obtain ⟨M_b, M_f, _, _, _, hmax_f, hM_eq, _, hMb_le⟩ := hsing_both ρ hρ_pos hρ_lt
    have ⟨hMf_eq, _, _⟩ := isDiskGaussMax_unique hmax_f (hconst_f ρ hρ_pos hρ_lt)
    have h1 : valToRat (v (seriesDiscCoeff c d ν)) * ρ ^ ν ≤ valToRat (v (f μ)) * ρ ^ μ := by
      rw [← hM_eq, hMf_eq]
      calc M_b * (valToRat (v (f μ)) * ρ ^ μ)
          ≤ 1 * (valToRat (v (f μ)) * ρ ^ μ) := mul_le_mul_of_nonneg_right hMb_le zero_le
        _ = valToRat (v (f μ)) * ρ ^ μ := one_mul _
    have hsplit : ρ ^ ν = ρ ^ (ν - μ) * ρ ^ μ := by rw [← pow_add, Nat.sub_add_cancel hμ_le_ν]
    rw [hsplit, ← mul_assoc] at h1
    exact (mul_le_mul_iff_left₀ (pow_pos hρ_pos μ)).mp h1
  exact ⟨μ, hμ_le_ν, hfμ, hf_lt, hconst_f, hbd_f, hΔ_le_fμ⟩

/-- **Unit-Leading Rigidity of `seriesDerivEval` for `v`-Integral Roots (`R₀ = 1`)**:
for any monic `v`-integral series `c` of degree `d ≥ 1`, any `v`-integral formal root `y`, and
`IsUnitLeading v (seriesDiscCoeff c d) ν`, there exists `μ ≤ ν` such that
`IsUnitLeading v (seriesDerivEval c y d) μ` and
`v (seriesDiscCoeff c d ν) ≤ v (seriesDerivEval c y d μ)`. -/
theorem seriesDerivEval_isUnitLeading_of_integral
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hy_int : ∀ n, v (y n) ≤ 1) :
    ∃ μ ≤ ν,
      IsUnitLeading v (seriesDerivEval c y d) μ ∧
      v (seriesDiscCoeff c d ν) ≤ v (seriesDerivEval c y d μ) := by
  have hopen : ∀ ρ : WithZero (Multiplicative ℚ), 0 < ρ → ρ < 1 → IsDiskBounded v ρ y :=
    fun ρ _ hρ_lt => ⟨1, fun k => by
      calc valToRat (v (y k)) * ρ ^ k
          ≤ 1 * 1 := mul_le_mul' ((valToRat_le_one_iff _).mpr (hy_int k))
            (pow_le_one' (le_of_lt hρ_lt) k)
        _ = 1 := mul_one 1⟩
  obtain ⟨μ, hμ_le, hfμ, hf_lt, hconst, _, hΔ_le⟩ :=
    seriesDerivEval_diskGaussMax_of_open_disk v hd zero_lt_one le_rfl hc_mon hc_val hΔ_ul hroot hopen
  have hul : IsUnitLeading v (seriesDerivEval c y d) μ :=
    isUnitLeading_of_diskGaussMax_const v hconst
  have hval_le : v (seriesDiscCoeff c d ν) ≤ v (seriesDerivEval c y d μ) := by
    rw [one_pow, mul_one, valToRat_le_iff] at hΔ_le
    exact hΔ_le
  exact ⟨μ, hμ_le, hul, hval_le⟩

/-- **Unit-Leading Derivative Corollary when `v (Δ_ν) = 1`**:
if `v (seriesDiscCoeff c d ν) = 1` and `y` is `v`-integral, then `seriesDerivEval c y d` is
`IsUnitLeading` at some `μ ≤ ν` with unit leading coefficient `v (seriesDerivEval c y d μ) = 1`. -/
theorem seriesDerivEval_leading_val_eq_one_of_val_disc_eq_one
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hd : 1 ≤ d)
    (hc_mon : IsMonicSeries c d)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hΔ_ul : IsUnitLeading v (seriesDiscCoeff c d) ν)
    (hΔ_one : v (seriesDiscCoeff c d ν) = 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (hy_int : ∀ n, v (y n) ≤ 1) :
    ∃ μ ≤ ν,
      IsUnitLeading v (seriesDerivEval c y d) μ ∧
      v (seriesDerivEval c y d μ) = 1 := by
  obtain ⟨μ, hμ_le, hul, hval_le⟩ :=
    seriesDerivEval_isUnitLeading_of_integral v hd hc_mon hc_val hΔ_ul hroot hy_int
  rw [hΔ_one] at hval_le
  exact ⟨μ, hμ_le, hul, le_antisymm (val_seriesDerivEval_le_one v d hc_val hy_int μ) hval_le⟩

end DerivEvalDiskRigidity

end Smale5
