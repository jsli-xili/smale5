import Smale5.Local.UnitDiscriminantReduction

/-! # Differential equations for formal roots

A differential equation for a bivariate algebraic series gives a radius bound in degree
two when the discriminant is a unit.
-/

namespace Smale5

open Polynomial

/-! ### 1. Coefficientwise `T`-Derivative and Exact Bivariate Chain Rule -/

section BivDerivT

variable {R : Type*} [CommRing R]

/-- Coefficientwise `T`-derivative `∂G/∂T` of a bivariate polynomial `G ∈ R[T][Y]`. -/
noncomputable def bivDerivT (G : Polynomial (Polynomial R)) : Polynomial (Polynomial R) :=
  ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.monomial j (G.coeff j).derivative

lemma bivDerivT_coeff (G : Polynomial (Polynomial R)) (j : ℕ) :
    (bivDerivT G).coeff j = (G.coeff j).derivative := by
  simp only [bivDerivT, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ G.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j),
        Polynomial.derivative_zero]
    · intro i hi
      have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

lemma bivDerivT_C (p : Polynomial R) :
    bivDerivT (Polynomial.C p) = Polynomial.C p.derivative := by
  ext j
  rw [bivDerivT_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma bivDerivT_add (G H : Polynomial (Polynomial R)) :
    bivDerivT (G + H) = bivDerivT G + bivDerivT H := by
  ext j
  simp [bivDerivT_coeff]

lemma bivDerivT_mul_X (G : Polynomial (Polynomial R)) :
    bivDerivT (G * Polynomial.X) = bivDerivT G * Polynomial.X := by
  ext j
  rw [bivDerivT_coeff]
  rcases j with _ | j
  · simp
  · simp [bivDerivT_coeff]

lemma bivDerivT_natDegree_le (G : Polynomial (Polynomial R)) :
    (bivDerivT G).natDegree ≤ G.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [bivDerivT_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.derivative_zero]

lemma val_bivDerivT_le_one {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {G : Polynomial (Polynomial K)}
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    ∀ j k, v (((bivDerivT G).coeff j).coeff k) ≤ 1 := by
  intro j k
  rw [bivDerivT_coeff, Polynomial.coeff_derivative, map_mul, ← Nat.cast_add_one]
  calc v ((G.coeff j).coeff (k + 1)) * v ((k + 1 : ℕ) : K)
      ≤ 1 * 1 := mul_le_mul' (hG j (k + 1)) (val_natCast_le_one v (k + 1))
    _ = 1 := mul_one 1

/-- **Exact Bivariate Chain Rule** on `R[T][Y]`:
`d/dT (G(T, a(T))) = (∂G/∂T)(T, a(T)) + (∂G/∂Y)(T, a(T)) * a'(T)`. -/
theorem deriv_eval_eq_bivDerivT_add (G : Polynomial (Polynomial R)) (a : Polynomial R) :
    (G.eval a).derivative = (bivDerivT G).eval a + G.derivative.eval a * a.derivative := by
  induction G using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.eval_add, Polynomial.derivative_add, bivDerivT_add, Polynomial.eval_add,
      Polynomial.derivative_add, Polynomial.eval_add, ihp, ihq]
    ring
  | monomial n p =>
    induction n with
    | zero =>
      change ((Polynomial.C p).eval a).derivative =
        (bivDerivT (Polynomial.C p)).eval a + (Polynomial.C p).derivative.eval a * a.derivative
      rw [bivDerivT_C, Polynomial.derivative_C]
      simp
    | succ n ih =>
      have hmul : Polynomial.monomial (n + 1) p = Polynomial.monomial n p * Polynomial.X := by
        rw [Polynomial.monomial_mul_X]
      rw [hmul, bivDerivT_mul_X, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, ih]
      ring

lemma X_pow_dvd_derivative_of_X_pow_succ_dvd {p : Polynomial R} {M : ℕ}
    (h : (Polynomial.X : Polynomial R) ^ (M + 1) ∣ p) :
    (Polynomial.X : Polynomial R) ^ M ∣ p.derivative := by
  obtain ⟨q, rfl⟩ := h
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  refine ⟨Polynomial.C ((M + 1 : ℕ) : R) * q + Polynomial.X * q.derivative, ?_⟩
  rw [pow_succ]
  ring

/-- **Formal Root Chain Rule mod `T^M`**:
If `y : ℕ → R` is a formal root of `G`, then for every `M`,
`X ^ M ∣ (∂G/∂T)(T, y_{M+1}(T)) + (∂G/∂Y)(T, y_{M+1}(T)) * y_{M+1}'(T)`. -/
theorem formal_root_chain_rule {G : Polynomial (Polynomial R)} {y : ℕ → R}
    (hroot : ∀ M, (Polynomial.X : Polynomial R) ^ M ∣ G.eval (seqTrunc y M)) (M : ℕ) :
    (Polynomial.X : Polynomial R) ^ M ∣
      (bivDerivT G).eval (seqTrunc y (M + 1)) +
        G.derivative.eval (seqTrunc y (M + 1)) * (seqTrunc y (M + 1)).derivative := by
  rw [← deriv_eval_eq_bivDerivT_add]
  exact X_pow_dvd_derivative_of_X_pow_succ_dvd (hroot (M + 1))

end BivDerivT

/-! ### 2. Integral Discriminant ODE (General `d ≥ 1`, All `ν`, All `v`) -/

section IntegralODE

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private noncomputable def liftBivToValInt (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    Polynomial (Polynomial v.integer) :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : v.integer))

private lemma mapBivPoly_liftBivToValInt (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    mapBivPoly v.integer.subtype (liftBivToValInt v G hG) = G := by
  ext j k
  rw [mapBivPoly_coeff]
  simp only [liftBivToValInt, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ G.natDegree
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k ≤ (G.coeff j).natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro s _ hs; simp [hs]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (G.coeff j).natDegree < k)]
        · intro s hs
          have hs_lt : s < (G.coeff j).natDegree + 1 := Finset.mem_range.mp hs
          simp [show s ≠ k by omega]
    · intro i _ hi; simp [hi]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j)]
    · intro i hi
      have hi_lt : i < G.natDegree + 1 := Finset.mem_range.mp hi
      simp [show i ≠ j by omega]

private lemma mapBivPoly_modByMonic {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Polynomial (Polynomial R)) (hB : B.Monic) :
    mapBivPoly f (A %ₘ B) = (mapBivPoly f A) %ₘ (mapBivPoly f B) := by
  change (A %ₘ B).map (Polynomial.mapRingHom f) =
    (A.map (Polynomial.mapRingHom f)) %ₘ (B.map (Polynomial.mapRingHom f))
  exact Polynomial.map_modByMonic (Polynomial.mapRingHom f) hB

/-- **Integral Discriminant ODE**:
For any monic `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` and any formal root `y : ℕ → K` of `G`,
there exists `P ∈ O_v[T][Y]` with `P.natDegree < d` such that for all `M : ℕ`,
`X ^ M ∣ Δ_G * (seqTrunc y (M + 1)).derivative - P.eval (seqTrunc y (M + 1))`. -/
theorem integral_discriminant_ode (v : Valuation K Γ₀)
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ P : Polynomial (Polynomial K),
      P.natDegree < d ∧
      (∀ j k, v ((P.coeff j).coeff k) ≤ 1) ∧
      (∀ M, (Polynomial.X : Polynomial K) ^ M ∣
        G.resultant G.derivative d (d - 1) * (seqTrunc y (M + 1)).derivative -
          P.eval (seqTrunc y (M + 1))) := by
  have hDdeg : G.derivative.natDegree ≤ d - 1 := by
    rw [← hdeg]; exact Polynomial.natDegree_derivative_le G
  obtain ⟨U, V, _, hV_int, hbez⟩ := val_sylvester_bezout v (by omega : 1 ≤ d + (d - 1))
    (le_of_eq hdeg) hDdeg hG
  set A : Polynomial (Polynomial K) := -V * bivDerivT G
  have hA_int : ∀ j k, v ((A.coeff j).coeff k) ≤ 1 := by
    have hnegV : ∀ j k, v (((-V).coeff j).coeff k) ≤ 1 := by
      intro j k
      rw [Polynomial.coeff_neg, Polynomial.coeff_neg, Valuation.map_neg]
      exact hV_int j k
    have hGt : ∀ j k, v (((bivDerivT G).coeff j).coeff k) ≤ 1 := val_bivDerivT_le_one v hG
    intro j k
    change v (((-V * bivDerivT G).coeff j).coeff k) ≤ 1
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine val_finset_sum_le v _ _ fun x _ => ?_
    exact val_poly_mul_le_one v (hnegV x.1) (hGt x.2) k
  let A₀ := liftBivToValInt v A hA_int
  let G₀ := liftBivToValInt v G hG
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree = d := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [mapBivPoly_liftBivToValInt, hdeg] at h1
    exact h1.symm
  have hG₀_mon : G₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG₀_deg]
    apply hmap_inj
    have h1 := congrArg (fun F : Polynomial (Polynomial K) => F.coeff d)
      (mapBivPoly_liftBivToValInt v G hG)
    change (G₀.map (Polynomial.mapRingHom v.integer.subtype)).coeff d = G.coeff d at h1
    rw [Polynomial.coeff_map] at h1
    rw [h1, map_one, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  let P₀ := A₀ %ₘ G₀
  let P := mapBivPoly v.integer.subtype P₀
  have hP_eq : P = A %ₘ G := by
    dsimp only [P, P₀]
    rw [mapBivPoly_modByMonic v.integer.subtype A₀ G₀ hG₀_mon,
      mapBivPoly_liftBivToValInt, mapBivPoly_liftBivToValInt]
  have hP_deg : P.natDegree < d := by
    rw [hP_eq, ← hdeg]
    exact Polynomial.natDegree_modByMonic_lt A hmon (by
      intro h0
      rw [h0, Polynomial.natDegree_one] at hdeg
      omega)
  have hP_int : ∀ j k, v ((P.coeff j).coeff k) ≤ 1 := by
    intro j k
    rw [mapBivPoly_coeff]
    exact ((P₀.coeff j).coeff k).2
  refine ⟨P, hP_deg, hP_int, fun M => ?_⟩
  set a := seqTrunc y (M + 1)
  have hGa : (Polynomial.X : Polynomial K) ^ M ∣ G.eval a :=
    dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ M)) (hroot (M + 1))
  have hchain := formal_root_chain_rule hroot M
  have hbez_eval : U.eval a * G.eval a + V.eval a * G.derivative.eval a =
      G.resultant G.derivative d (d - 1) := by
    have h := congrArg (fun F : Polynomial (Polynomial K) => F.eval a) hbez
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
  have hmod_eq : A = G * (A /ₘ G) + P := by
    rw [hP_eq]
    exact ((Polynomial.modByMonic_add_div A G).symm).trans (add_comm _ _)
  have hP_eval : P.eval a = -V.eval a * (bivDerivT G).eval a - G.eval a * (A /ₘ G).eval a := by
    have h := congrArg (fun F : Polynomial (Polynomial K) => F.eval a) hmod_eq
    simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg] at h
    linear_combination -h
  have hdiff : G.resultant G.derivative d (d - 1) * a.derivative - P.eval a =
      (U.eval a * a.derivative + (A /ₘ G).eval a) * G.eval a +
        V.eval a * ((bivDerivT G).eval a + G.derivative.eval a * a.derivative) := by
    rw [← hbez_eval, hP_eval]
    ring
  rw [hdiff]
  exact dvd_add (dvd_mul_of_dvd_right hGa _) (dvd_mul_of_dvd_right hchain _)

end IntegralODE

/-! ### 3. Degree-2 Unit-Discriminant Radius Bound (All `ν`, All Places) -/

section DegreeTwo

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- Exact Sylvester discriminant formula for a monic quadratic `G = Y^2 + b Y + c`:
`Res_Y(G, G', 2, 1) = 4 c - b^2`. -/
theorem resultant_deg_two_monic {R : Type*} [CommRing R] {G : Polynomial R}
    (hmon : G.Monic) (hdeg : G.natDegree = 2) :
    G.resultant G.derivative 2 1 = 4 * G.coeff 0 - (G.coeff 1) ^ 2 := by
  have h2 : G.coeff 2 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  have hG_gt : ∀ k > 2, G.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hD0 : G.derivative.coeff 0 = G.coeff 1 := by
    rw [Polynomial.coeff_derivative]; simp
  have hD1 : G.derivative.coeff 1 = 2 := by
    rw [Polynomial.coeff_derivative, h2]; norm_num
  have hD_gt : ∀ k > 1, G.derivative.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative, hG_gt (k + 1) (by omega), zero_mul]
  unfold Polynomial.resultant
  change (G.sylvester G.derivative 2 1).det = _
  rw [Matrix.det_fin_three]
  simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases]
  norm_num [h2, hD0, hD1]
  ring

private lemma coeff_sq_seqTrunc_eq {R : Type*} [CommRing R] (f : ℕ → R) {M n : ℕ}
    (hn : n < M) :
    ((seqTrunc f M) ^ 2).coeff n =
      ∑ i ∈ Finset.range (n + 1), f i * f (n - i) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (seqTrunc f M).coeff i * (seqTrunc f M).coeff j) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [seqTrunc_coeff, seqTrunc_coeff, ite_eq_left (by omega : i < M),
    ite_eq_left (by omega : n - i < M)]

private lemma val_sqrt_series_bound (v : Valuation K Γ₀)
    {w : ℕ → K} {R : Polynomial K}
    (hw0 : w 0 = 1)
    (hR : ∀ k, v (R.coeff k) ≤ 1)
    (hsq : ∀ n, ∑ i ∈ Finset.range (n + 1), w i * w (n - i) = R.coeff n) :
    ∀ n : ℕ, v (w n) * v (2 : K) ^ (2 * n) ≤ 1 := by
  have hv2 : v (2 : K) ≤ 1 := by
    simpa using val_natCast_le_one v 2
  have hstrong : ∀ n : ℕ, v (w n) * v (2 : K) ^ (2 * n) ≤ 1 ∧
      (1 ≤ n → v (w n) * v (2 : K) ^ (2 * n - 1) ≤ 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · refine ⟨?_, fun h => by omega⟩
        rw [hw0, map_one, pow_zero, mul_one]
      · have hsum := hsq (n + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hsum
        simp only [Nat.sub_self, Nat.sub_zero, hw0, one_mul, mul_one] at hsum
        have h2w : (2 : K) * w (n + 1) =
            R.coeff (n + 1) - ∑ i ∈ Finset.range n, w (i + 1) * w (n - i) := by
          have hsub : ∀ i ∈ Finset.range n, n + 1 - (i + 1) = n - i := fun i _ => by omega
          have hcongr : ∑ i ∈ Finset.range n, w (i + 1) * w (n + 1 - (i + 1)) =
              ∑ i ∈ Finset.range n, w (i + 1) * w (n - i) :=
            Finset.sum_congr rfl fun i hi => by rw [hsub i hi]
          rw [hcongr] at hsum
          linear_combination hsum
        have hterm_le : ∀ i ∈ Finset.range n,
            v (w (i + 1) * w (n - i)) * v (2 : K) ^ (2 * n) ≤ 1 := by
          intro i hi
          have hi_lt : i < n := Finset.mem_range.mp hi
          have h1 := (ih (i + 1) (by omega)).2 (by omega)
          have h2 := (ih (n - i) (by omega)).2 (by omega)
          have hexp : 2 * n = (2 * (i + 1) - 1) + (2 * (n - i) - 1) := by omega
          rw [map_mul, hexp, pow_add]
          calc v (w (i + 1)) * v (w (n - i)) *
                (v (2 : K) ^ (2 * (i + 1) - 1) * v (2 : K) ^ (2 * (n - i) - 1))
              = (v (w (i + 1)) * v (2 : K) ^ (2 * (i + 1) - 1)) *
                (v (w (n - i)) * v (2 : K) ^ (2 * (n - i) - 1)) := by
                  rw [mul_assoc, mul_left_comm (v (w (n - i))), ← mul_assoc]
            _ ≤ 1 * 1 := mul_le_mul' h1 h2
            _ = 1 := mul_one 1
        have hrhs_le : v ((2 : K) * w (n + 1)) * v (2 : K) ^ (2 * n) ≤ 1 := by
          rw [h2w]
          have hsub_le : v (R.coeff (n + 1) - ∑ i ∈ Finset.range n, w (i + 1) * w (n - i)) *
              v (2 : K) ^ (2 * n) ≤
              max (v (R.coeff (n + 1)) * v (2 : K) ^ (2 * n))
                  (v (∑ i ∈ Finset.range n, w (i + 1) * w (n - i)) * v (2 : K) ^ (2 * n)) := by
            calc v (R.coeff (n + 1) - ∑ i ∈ Finset.range n, w (i + 1) * w (n - i)) *
                  v (2 : K) ^ (2 * n)
                ≤ max (v (R.coeff (n + 1))) (v (∑ i ∈ Finset.range n, w (i + 1) * w (n - i))) *
                  v (2 : K) ^ (2 * n) :=
                  mul_le_mul_of_nonneg_right (v.map_sub _ _) zero_le
              _ = _ := by
                  rcases le_total (v (R.coeff (n + 1)))
                      (v (∑ i ∈ Finset.range n, w (i + 1) * w (n - i))) with hle | hle
                  · rw [max_eq_right hle,
                      max_eq_right (mul_le_mul_of_nonneg_right hle zero_le)]
                  · rw [max_eq_left hle,
                      max_eq_left (mul_le_mul_of_nonneg_right hle zero_le)]
          refine le_trans hsub_le (max_le ?_ ?_)
          · calc v (R.coeff (n + 1)) * v (2 : K) ^ (2 * n)
                ≤ 1 * 1 := mul_le_mul' (hR (n + 1)) (pow_le_one' hv2 (2 * n))
              _ = 1 := mul_one 1
          · have hsum_val : v (∑ i ∈ Finset.range n, w (i + 1) * w (n - i)) *
                v (2 : K) ^ (2 * n) =
                v (∑ i ∈ Finset.range n,
                  (w (i + 1) * w (n - i)) * (2 : K) ^ (2 * n)) := by
              rw [← Finset.sum_mul, map_mul, map_pow]
            rw [hsum_val]
            refine val_finset_sum_le v _ _ fun i hi => ?_
            rw [map_mul, map_pow]
            exact hterm_le i hi
        have hodd : v (w (n + 1)) * v (2 : K) ^ (2 * (n + 1) - 1) ≤ 1 := by
          have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
          rw [hexp, pow_succ]
          rw [map_mul] at hrhs_le
          calc v (w (n + 1)) * (v (2 : K) ^ (2 * n) * v (2 : K))
              = v (2 : K) * v (w (n + 1)) * v (2 : K) ^ (2 * n) := by
                  rw [← mul_assoc, mul_comm (v (w (n + 1)) * _), ← mul_assoc,
                    mul_comm (v (2 : K)) (v (w (n + 1))), mul_assoc]
            _ ≤ 1 := hrhs_le
        refine ⟨?_, fun _ => hodd⟩
        have hexp : 2 * (n + 1) = (2 * (n + 1) - 1) + 1 := by omega
        rw [hexp, pow_succ, ← mul_assoc]
        calc v (w (n + 1)) * v (2 : K) ^ (2 * (n + 1) - 1) * v (2 : K)
            ≤ 1 * 1 := mul_le_mul' hodd hv2
          _ = 1 := mul_one 1
  exact fun n => (hstrong n).1

/-- **Degree-2 Unit-Discriminant Radius Bound (All `ν`, All Places Including `p = 2`)**:
For any field `K` of characteristic `0`, any valuation `v` on `K`, any monic quadratic
`G ∈ O_v[T][Y]` satisfying the unit-discriminant condition at `ν : ℕ`, and any formal root
`y : ℕ → K` of `G`, the sequence `n ↦ v(y n) * (v(2!^2))^n` is bounded above by `(v 2)⁻¹`. -/
theorem unitDisc_radius_bound_deg_two [CharZero K] (v : Valuation K Γ₀)
    {ν : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hmon : G.Monic) (hdeg : G.natDegree = 2)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hδ_ne : (G.resultant G.derivative 2 1).coeff ν ≠ 0)
    (hδ_lt : ∀ k < ν, (G.resultant G.derivative 2 1).coeff k = 0)
    (hunit : ∀ k, v ((G.resultant G.derivative 2 1).coeff k) ≤
                  v ((G.resultant G.derivative 2 1).coeff ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * (v ((Nat.factorial 2 : K) ^ 2)) ^ n ≤ (v (2 : K))⁻¹ := by
  set b := G.coeff 1
  set c := G.coeff 0
  set Δ := G.resultant G.derivative 2 1
  have hΔ_eq : Δ = 4 * c - b ^ 2 := resultant_deg_two_monic hmon hdeg
  have hG_eq : G = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
    ext j
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    rcases j with _ | _ | _ | j
    · simp [c]
    · simp [b]
    · simp [show G.coeff 2 = 1 by rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < j + 3)]
  let z : ℕ → K := fun n => 2 * y n + b.coeff n
  have hz_sq : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), z i * z (n - i) = -(Δ.coeff n) := by
    intro n
    set M := n + 1
    have hz_trunc : seqTrunc z M = 2 * seqTrunc y M + seqTrunc (fun k => b.coeff k) M := by
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, seqTrunc_coeff, seqTrunc_coeff,
        seqTrunc_coeff]
      by_cases hk : k < M <;> simp [hk, z]
    have hb_diff : (Polynomial.X : Polynomial K) ^ M ∣ b - seqTrunc (fun k => b.coeff k) M := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [Polynomial.coeff_sub, seqTrunc_coeff, ite_eq_left hk, sub_self]
    have hsq_mod : (Polynomial.X : Polynomial K) ^ M ∣ (seqTrunc z M) ^ 2 + Δ := by
      have hG_eval_eq : G.eval (seqTrunc y M) =
          (seqTrunc y M) ^ 2 + b * seqTrunc y M + c := by
        rw [hG_eq, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
      have hid : (2 * seqTrunc y M + b) ^ 2 + Δ = 4 * G.eval (seqTrunc y M) := by
        rw [hΔ_eq, hG_eval_eq]; ring
      have hdiff_z : (Polynomial.X : Polynomial K) ^ M ∣
          (2 * seqTrunc y M + b) - seqTrunc z M := by
        rw [hz_trunc]
        have : 2 * seqTrunc y M + b - (2 * seqTrunc y M + seqTrunc (fun k => b.coeff k) M) =
            b - seqTrunc (fun k => b.coeff k) M := by ring
        rw [this]
        exact hb_diff
      have hsq_diff : (Polynomial.X : Polynomial K) ^ M ∣
          (2 * seqTrunc y M + b) ^ 2 - (seqTrunc z M) ^ 2 := by
        have : (2 * seqTrunc y M + b) ^ 2 - (seqTrunc z M) ^ 2 =
            ((2 * seqTrunc y M + b) + seqTrunc z M) *
              ((2 * seqTrunc y M + b) - seqTrunc z M) := by ring
        rw [this]
        exact dvd_mul_of_dvd_right hdiff_z _
      have h4G : (Polynomial.X : Polynomial K) ^ M ∣ (2 * seqTrunc y M + b) ^ 2 + Δ := by
        rw [hid]
        exact dvd_mul_of_dvd_right (hroot M) 4
      have hfinal : (seqTrunc z M) ^ 2 + Δ =
          ((2 * seqTrunc y M + b) ^ 2 + Δ) -
            ((2 * seqTrunc y M + b) ^ 2 - (seqTrunc z M) ^ 2) := by ring
      rw [hfinal]
      exact dvd_sub h4G hsq_diff
    have hc0 := (Polynomial.X_pow_dvd_iff.mp hsq_mod) n (by omega)
    rw [Polynomial.coeff_add, coeff_sq_seqTrunc_eq z (by omega : n < M)] at hc0
    exact eq_neg_of_add_eq_zero_left hc0
  have hz_exists : ∃ k, z k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hν := hz_sq ν
    have hzero : ∑ i ∈ Finset.range (ν + 1), z i * z (ν - i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    rw [hzero] at hν
    exact hδ_ne (neg_eq_zero.mp hν.symm)
  classical
  let m := Nat.find hz_exists
  have hzm_ne : z m ≠ 0 := Nat.find_spec hz_exists
  have hz_lt : ∀ k < m, z k = 0 := fun k hk => by
    by_contra hne
    exact Nat.find_min hz_exists hk hne
  have hsq_lt : ∀ n < 2 * m, ∑ i ∈ Finset.range (n + 1), z i * z (n - i) = 0 := by
    intro n hn
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < m
    · rw [hz_lt i h1, zero_mul]
    · rw [hz_lt (n - i) (by omega), mul_zero]
  have hsq_2m : ∑ i ∈ Finset.range (2 * m + 1), z i * z (2 * m - i) = z m * z m := by
    rw [Finset.sum_eq_single m]
    · simp [show 2 * m - m = m by omega]
    · intro i hi hne
      have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i < m
      · rw [hz_lt i h1, zero_mul]
      · rw [hz_lt (2 * m - i) (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have h2m_eq_ν : 2 * m = ν := by
    rcases lt_trichotomy (2 * m) ν with hlt | heq | hgt
    · have h1 := hz_sq (2 * m)
      rw [hsq_2m, hδ_lt (2 * m) hlt, neg_zero] at h1
      exact False.elim (mul_ne_zero hzm_ne hzm_ne h1)
    · exact heq
    · have h1 := hz_sq ν
      rw [hsq_lt ν hgt] at h1
      exact False.elim (hδ_ne (neg_eq_zero.mp h1.symm))
  have hzm_sq : z m * z m = -(Δ.coeff ν) := by
    rw [← h2m_eq_ν, ← hsq_2m]
    exact hz_sq (2 * m)
  let w : ℕ → K := fun k => (z m)⁻¹ * z (m + k)
  have hw0 : w 0 = 1 := by simp [w, inv_mul_cancel₀ hzm_ne]
  have hw_sq : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), w i * w (k - i) = (unitDiscFactor Δ ν).coeff k := by
    intro k
    have hfull := hz_sq (2 * m + k)
    have hsplit : ∑ i ∈ Finset.range (2 * m + k + 1), z i * z (2 * m + k - i) =
        ∑ j ∈ Finset.range (k + 1), z (m + j) * z (m + (k - j)) := by
      have h1 : 2 * m + k + 1 = m + (k + 1) + m := by omega
      rw [h1, Finset.sum_range_add, Finset.sum_range_add]
      have hleft : ∑ i ∈ Finset.range m, z i * z (2 * m + k - i) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hz_lt i (Finset.mem_range.mp hi), zero_mul]
      have hright : ∑ i ∈ Finset.range m, z (m + (k + 1) + i) * z (2 * m + k - (m + (k + 1) + i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi_lt : i < m := Finset.mem_range.mp hi
          rw [hz_lt (2 * m + k - (m + (k + 1) + i)) (by omega), mul_zero]
      rw [hleft, zero_add, hright, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k + 1 := Finset.mem_range.mp hj
      rw [show 2 * m + k - (m + j) = m + (k - j) by omega]
    rw [hsplit, h2m_eq_ν] at hfull
    rw [unitDiscFactor_coeff hδ_lt k]
    have hzm_sq_inv : (z m)⁻¹ * (z m)⁻¹ = -(Δ.coeff ν)⁻¹ := by
      calc (z m)⁻¹ * (z m)⁻¹ = (z m * z m)⁻¹ := (mul_inv _ _).symm
        _ = (-(Δ.coeff ν))⁻¹ := by rw [hzm_sq]
        _ = -(Δ.coeff ν)⁻¹ := inv_neg
    calc ∑ i ∈ Finset.range (k + 1), w i * w (k - i)
        = (z m)⁻¹ * (z m)⁻¹ * ∑ i ∈ Finset.range (k + 1), z (m + i) * z (m + (k - i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [w]; ring
      _ = (-(Δ.coeff ν)⁻¹) * (-(Δ.coeff (ν + k))) := by rw [hzm_sq_inv, hfull]
      _ = (Δ.coeff ν)⁻¹ * Δ.coeff (ν + k) := by ring
  have hR_le : ∀ k, v ((unitDiscFactor Δ ν).coeff k) ≤ 1 :=
    (unitDiscFactor_val_le_one_iff v hδ_lt hδ_ne).mpr hunit
  have hw_bdd := val_sqrt_series_bound v hw0 hR_le hw_sq
  have hΔ_le : v (Δ.coeff ν) ≤ 1 :=
    val_resultant_le_one v hG (val_deriv_biv_le_one v hG) ν
  have hzm_le : v (z m) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsq_gt : (1 : Γ₀) < v (z m) ^ 2 := by
      simpa using pow_lt_pow_right₀ hgt (by omega : 0 < 2)
    have hsq_le : v (z m) ^ 2 ≤ 1 := by
      rw [sq, ← map_mul, hzm_sq, Valuation.map_neg]
      exact hΔ_le
    exact not_lt_of_ge hsq_le hsq_gt
  have hv2_le : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have hv2_ne : v (2 : K) ≠ 0 := (v.ne_zero_iff).mpr (by norm_num)
  have hz_bdd : ∀ n : ℕ, v (z n) * (v (2 : K) ^ 2) ^ n ≤ 1 := by
    intro n
    by_cases hn : n < m
    · rw [hz_lt n hn, map_zero, zero_mul]; exact zero_le
    · set k := n - m
      have hnk : n = m + k := by omega
      have hzk : z n = z m * w k := by
        rw [hnk]; simp [w, mul_inv_cancel_left₀ hzm_ne]
      rw [hzk, map_mul, ← pow_mul, hnk, mul_add, pow_add]
      calc v (z m) * v (w k) * (v (2 : K) ^ (2 * m) * v (2 : K) ^ (2 * k))
          = (v (z m) * v (2 : K) ^ (2 * m)) * (v (w k) * v (2 : K) ^ (2 * k)) := by
              rw [mul_assoc, mul_left_comm (v (w k)), ← mul_assoc]
        _ ≤ (1 * 1) * 1 := mul_le_mul' (mul_le_mul' hzm_le (pow_le_one' hv2_le _)) (hw_bdd k)
        _ = 1 := by simp
  intro n
  have h2y : (2 : K) * y n = z n - b.coeff n := by simp [z]
  have hfac2 : (Nat.factorial 2 : K) = (2 : K) := by norm_num
  rw [hfac2, map_pow]
  have h2y_bdd : v (2 : K) * (v (y n) * (v (2 : K) ^ 2) ^ n) ≤ 1 := by
    rw [← mul_assoc, ← map_mul, h2y]
    have hsub : v (z n - b.coeff n) * (v (2 : K) ^ 2) ^ n ≤
        max (v (z n) * (v (2 : K) ^ 2) ^ n) (v (b.coeff n) * (v (2 : K) ^ 2) ^ n) := by
      calc v (z n - b.coeff n) * (v (2 : K) ^ 2) ^ n
          ≤ max (v (z n)) (v (b.coeff n)) * (v (2 : K) ^ 2) ^ n :=
            mul_le_mul_of_nonneg_right (v.map_sub _ _) zero_le
        _ = _ := by
            rcases le_total (v (z n)) (v (b.coeff n)) with hle | hle
            · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_right hle zero_le)]
            · rw [max_eq_left hle, max_eq_left (mul_le_mul_of_nonneg_right hle zero_le)]
    refine le_trans hsub (max_le (hz_bdd n) ?_)
    calc v (b.coeff n) * (v (2 : K) ^ 2) ^ n
        ≤ 1 * 1 := mul_le_mul' (hG 1 n) (pow_le_one' (pow_le_one' hv2_le 2) n)
      _ = 1 := mul_one 1
  have hmul := mul_le_mul_of_nonneg_left h2y_bdd (zero_le : (0 : Γ₀) ≤ (v (2 : K))⁻¹)
  rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hv2_ne, one_mul] at hmul
  exact hmul

end DegreeTwo

end Smale5
