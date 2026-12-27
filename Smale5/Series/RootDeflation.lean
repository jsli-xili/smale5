import Smale5.Series.Transformations

/-! # Deflation by a formal root

Removing a linear factor expresses the discriminant as a product involving the
derivative at the root and the discriminant of the quotient.
-/

namespace Smale5

section DeflationDefinition

variable {R : Type*} [CommRing R]

/-- Downward Horner recurrence for deflating a formal power series root `y` from a monic
series `c` of degree `d + 1`. Here `seriesDeflateRootAux c y d r` is the coefficient series
of `Y ^ (d - r)` in the quotient `Q(T, Y) = (G(T, Y) - G(T, y(T))) / (Y - y(T))`. -/
def seriesDeflateRootAux (c : ℕ → ℕ → R) (y : ℕ → R) (d : ℕ) : ℕ → ℕ → R
  | 0 => fun k => if k = 0 then 1 else 0
  | r + 1 => fun k => c (d - r) k + cauchyMul y (seriesDeflateRootAux c y d r) k

/-- The deflated monic formal power series of degree `d` obtained by dividing a monic series `c`
of degree `d + 1` by `(Y - y(T))`. -/
def seriesDeflateRoot (c : ℕ → ℕ → R) (y : ℕ → R) (d : ℕ) : ℕ → ℕ → R :=
  fun j k => if j ≤ d then seriesDeflateRootAux c y d (d - j) k else 0

lemma seriesDeflateRoot_top (c : ℕ → ℕ → R) (y : ℕ → R) (d k : ℕ) :
    seriesDeflateRoot c y d d k = if k = 0 then 1 else 0 := by
  simp [seriesDeflateRoot, seriesDeflateRootAux]

lemma seriesDeflateRoot_gt (c : ℕ → ℕ → R) (y : ℕ → R) {d j : ℕ} (hj : d < j) (k : ℕ) :
    seriesDeflateRoot c y d j k = 0 := by
  simp [seriesDeflateRoot, show ¬ j ≤ d by omega]

lemma seriesDeflateRoot_step (c : ℕ → ℕ → R) (y : ℕ → R) {d j : ℕ} (hj : j < d) (k : ℕ) :
    seriesDeflateRoot c y d j k =
      c (j + 1) k + cauchyMul y (seriesDeflateRoot c y d (j + 1)) k := by
  have hj_le : j ≤ d := by omega
  have hj1_le : j + 1 ≤ d := by omega
  have hsub : d - j = (d - (j + 1)) + 1 := by omega
  have hsub2 : d - (d - (j + 1)) = j + 1 := by omega
  simp only [seriesDeflateRoot, hj_le, ↓reduceIte, hsub, seriesDeflateRootAux, hsub2]
  congr 1
  have hfun : seriesDeflateRootAux c y d (d - (j + 1)) = seriesDeflateRoot c y d (j + 1) := by
    funext m
    simp [seriesDeflateRoot, hj1_le]
  rw [hfun]

lemma isMonicSeries_seriesDeflateRoot (c : ℕ → ℕ → R) (y : ℕ → R) (d : ℕ) :
    IsMonicSeries (seriesDeflateRoot c y d) d := by
  refine ⟨?_, ?_⟩
  · intro k; simp [seriesDeflateRoot_top]
  · intro j hj k; exact seriesDeflateRoot_gt c y hj k

end DeflationDefinition

section DeflationValuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private lemma val_cauchyMul_le_one_rd (v : Valuation K Γ₀) {f g : ℕ → K}
    (hf : ∀ k, v (f k) ≤ 1) (hg : ∀ k, v (g k) ≤ 1) (k : ℕ) :
    v (cauchyMul f g k) ≤ 1 := by
  unfold cauchyMul
  refine val_finset_sum_le v _ _ fun i _ => ?_
  rw [map_mul]
  calc v (f i) * v (g (k - i)) ≤ 1 * 1 := mul_le_mul' (hf i) (hg (k - i))
    _ = 1 := mul_one 1

lemma val_seriesDeflateRootAux_le_one (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K} (d : ℕ)
    (hc_val : ∀ j k, v (c j k) ≤ 1) (hy_val : ∀ k, v (y k) ≤ 1) :
    ∀ r k, v (seriesDeflateRootAux c y d r k) ≤ 1 := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [seriesDeflateRootAux]
    split_ifs <;> simp
  | succ r ih =>
    intro k
    simp only [seriesDeflateRootAux]
    exact le_trans (v.map_add _ _)
      (max_le (hc_val (d - r) k) (val_cauchyMul_le_one_rd v hy_val ih k))

/-- If `c` and `y` are `v`-integral, then the deflated series `seriesDeflateRoot c y d`
is also `v`-integral. -/
theorem val_seriesDeflateRoot_le_one (v : Valuation K Γ₀)
    {c : ℕ → ℕ → K} {y : ℕ → K} (d : ℕ)
    (hc_val : ∀ j k, v (c j k) ≤ 1) (hy_val : ∀ k, v (y k) ≤ 1) :
    ∀ j k, v (seriesDeflateRoot c y d j k) ≤ 1 := by
  intro j k
  simp only [seriesDeflateRoot]
  split_ifs
  · exact val_seriesDeflateRootAux_le_one v d hc_val hy_val (d - j) k
  · simp

end DeflationValuation

section DeflationTruncation

variable {K : Type*} [Field K]

/-- Coefficient-wise congruence: for any `M ≥ 1` and `j : ℕ`, the polynomial quotient
`bivTrunc c M (d + 1) /ₘ (X - C (seqTrunc y M))` agrees with `bivTrunc (seriesDeflateRoot c y d) M d`
modulo `X ^ M` on every `Y`-coefficient. -/
theorem bivTrunc_seriesDeflateRoot_congr {d M : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hM : 1 ≤ M) (hc_mon : IsMonicSeries c (d + 1)) :
    ∀ j : ℕ,
      (Polynomial.X : Polynomial K) ^ M ∣
        (bivTrunc c M (d + 1) /ₘ (Polynomial.X - Polynomial.C (seqTrunc y M))).coeff j -
          (bivTrunc (seriesDeflateRoot c y d) M d).coeff j := by
  set G := bivTrunc c M (d + 1)
  set a := seqTrunc y M
  set L : Polynomial (Polynomial K) := Polynomial.X - Polynomial.C a
  set Q_div := G /ₘ L
  set Q_ser := bivTrunc (seriesDeflateRoot c y d) M d
  have hG_mon : G.Monic := bivTrunc_monic hc_mon hM
  have hG_deg : G.natDegree = d + 1 := bivTrunc_natDegree hc_mon hM
  obtain ⟨hQdiv_mon, hQdiv_deg⟩ :=
    monic_and_natDegree_divByMonic_X_sub_C (by omega : 1 ≤ d + 1) hG_mon hG_deg a
  simp only [Nat.add_sub_cancel] at hQdiv_deg
  have hQser_mon : Q_ser.Monic := bivTrunc_monic (isMonicSeries_seriesDeflateRoot c y d) hM
  have hQser_deg : Q_ser.natDegree = d := bivTrunc_natDegree (isMonicSeries_seriesDeflateRoot c y d) hM
  have hdiv : G = L * Q_div + Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G L).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hrec_div : ∀ j : ℕ, Q_div.coeff j = G.coeff (j + 1) + a * Q_div.coeff (j + 1) := by
    intro j
    have hcoeff := congrArg (fun p : Polynomial (Polynomial K) => p.coeff (j + 1)) hdiv
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero j), add_zero] at hcoeff
    have hLmul : (L * Q_div).coeff (j + 1) = Q_div.coeff j - a * Q_div.coeff (j + 1) := by
      simp only [L, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hLmul] at hcoeff
    linear_combination -hcoeff
  -- Prove by induction on `r` that `X ^ M ∣ Q_div.coeff (d - r) - Q_ser.coeff (d - r)` for `r ≤ d`.
  have hdown : ∀ r ≤ d, (Polynomial.X : Polynomial K) ^ M ∣
      Q_div.coeff (d - r) - Q_ser.coeff (d - r) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      have h1 : Q_div.coeff d = 1 := by rw [← hQdiv_deg]; exact hQdiv_mon.leadingCoeff
      have h2 : Q_ser.coeff d = 1 := by rw [← hQser_deg]; exact hQser_mon.leadingCoeff
      rw [h1, h2, sub_self]
      exact dvd_zero _
    | succ r ih =>
      intro hr
      have hj_lt : d - (r + 1) < d := by omega
      have hj1 : d - (r + 1) + 1 = d - r := by omega
      rw [hrec_div (d - (r + 1)), hj1]
      have hstep : (Polynomial.X : Polynomial K) ^ M ∣
          (G.coeff (d - r) + a * Q_ser.coeff (d - r)) - Q_ser.coeff (d - (r + 1)) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_add]
        have hG_c : (G.coeff (d - r)).coeff k = c (d - r) k := by
          rw [bivTrunc_coeff, ite_eq_left (by omega : d - r ≤ d + 1), seqTrunc_coeff, ite_eq_left hk]
        have hQser_c : (Q_ser.coeff (d - (r + 1))).coeff k =
            c (d - r) k + cauchyMul y (seriesDeflateRoot c y d (d - r)) k := by
          rw [bivTrunc_coeff, ite_eq_left (by omega : d - (r + 1) ≤ d), seqTrunc_coeff,
            ite_eq_left hk, seriesDeflateRoot_step c y hj_lt k, hj1]
        have hmul_c : (a * Q_ser.coeff (d - r)).coeff k =
            cauchyMul y (seriesDeflateRoot c y d (d - r)) k := by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => a.coeff i * (Q_ser.coeff (d - r)).coeff j)]
          simp only [cauchyMul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < M := by have := Finset.mem_range.mp hi; omega
          have hki_lt : k - i < M := by omega
          rw [seqTrunc_coeff, ite_eq_left hi_lt, bivTrunc_coeff,
            ite_eq_left (by omega : d - r ≤ d), seqTrunc_coeff, ite_eq_left hki_lt]
        rw [hG_c, hmul_c, hQser_c, sub_self]
      have hdiff : (G.coeff (d - r) + a * Q_div.coeff (d - r)) - Q_ser.coeff (d - (r + 1)) =
          a * (Q_div.coeff (d - r) - Q_ser.coeff (d - r)) +
            ((G.coeff (d - r) + a * Q_ser.coeff (d - r)) - Q_ser.coeff (d - (r + 1))) := by ring
      rw [hdiff]
      exact dvd_add (dvd_mul_of_dvd_right (ih (by omega)) a) hstep
  intro j
  by_cases hj : j ≤ d
  · have h := hdown (d - j) (by omega)
    rwa [Nat.sub_sub_self hj] at h
  · have h1 : Q_div.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQdiv_deg]; omega)
    have h2 : Q_ser.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQser_deg]; omega)
    rw [h1, h2, sub_self]
    exact dvd_zero _

private lemma seqTrunc_sub_dvd_rd (y : ℕ → K) {M N : ℕ} (hMN : M ≤ N) :
    (Polynomial.X : Polynomial K) ^ M ∣ seqTrunc y N - seqTrunc y M := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
    ite_eq_left (by omega : k < N), ite_eq_left hk, sub_self]

/-- The `k`-th coefficient of the formal derivative evaluation `G'(T, y(T))` for a series `c`
of degree `d`. -/
noncomputable def seriesDerivEval (c : ℕ → ℕ → K) (y : ℕ → K) (d k : ℕ) : K :=
  ((bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1))).coeff k

lemma seriesDerivEval_eq_trunc (c : ℕ → ℕ → K) (y : ℕ → K) {d M k : ℕ} (hM : k < M) :
    ((bivTrunc c M d).derivative.eval (seqTrunc y M)).coeff k = seriesDerivEval c y d k := by
  unfold seriesDerivEval
  have hdvd : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
      (bivTrunc c M d).derivative.eval (seqTrunc y M) -
        (bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1)) := by
    have h1 : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
        (bivTrunc c M d).derivative.eval (seqTrunc y M) -
          (bivTrunc c M d).derivative.eval (seqTrunc y (k + 1)) :=
      dvd_trans (seqTrunc_sub_dvd_rd y (by omega : k + 1 ≤ M))
        (Polynomial.sub_dvd_eval_sub (seqTrunc y M) (seqTrunc y (k + 1)) (bivTrunc c M d).derivative)
    have h2 : (Polynomial.X : Polynomial K) ^ (k + 1) ∣
        (bivTrunc c M d).derivative.eval (seqTrunc y (k + 1)) -
          (bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1)) := by
      have hsub : (bivTrunc c M d).derivative.eval (seqTrunc y (k + 1)) -
          (bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1)) =
          ((bivTrunc c M d - bivTrunc c (k + 1) d).derivative).eval (seqTrunc y (k + 1)) := by
        rw [Polynomial.derivative_sub, Polynomial.eval_sub]
      rw [hsub]
      set D := (bivTrunc c M d - bivTrunc c (k + 1) d).derivative
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      refine dvd_mul_of_dvd_left ?_ _
      rw [Polynomial.coeff_derivative, Polynomial.coeff_sub]
      exact dvd_mul_of_dvd_left (bivTrunc_sub_dvd_of_le c (d := d) (by omega) (j + 1)) _
    have hrew : (bivTrunc c M d).derivative.eval (seqTrunc y M) -
        (bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1)) =
        ((bivTrunc c M d).derivative.eval (seqTrunc y M) -
          (bivTrunc c M d).derivative.eval (seqTrunc y (k + 1))) +
        ((bivTrunc c M d).derivative.eval (seqTrunc y (k + 1)) -
          (bivTrunc c (k + 1) d).derivative.eval (seqTrunc y (k + 1))) := by ring
    rw [hrew]
    exact dvd_add h1 h2
  have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  exact sub_eq_zero.mp h0

/-- Valuation bound for `seriesDerivEval`: if `c` and `y` are `v`-integral, then
`v (seriesDerivEval c y d k) ≤ 1` for all `k`. -/
theorem val_seriesDerivEval_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {c : ℕ → ℕ → K} {y : ℕ → K} (d : ℕ)
    (hc_val : ∀ j k, v (c j k) ≤ 1) (hy_val : ∀ k, v (y k) ≤ 1) :
    ∀ k, v (seriesDerivEval c y d k) ≤ 1 := by
  intro k
  unfold seriesDerivEval
  set G := bivTrunc c (k + 1) d
  set a := seqTrunc y (k + 1)
  have ha_val : ∀ m, v (a.coeff m) ≤ 1 := by
    intro m; rw [seqTrunc_coeff]; split_ifs; exact hy_val m; simp
  have hG_val : ∀ j m, v ((G.coeff j).coeff m) ≤ 1 := bivTrunc_val_le_one v hc_val (k + 1) d
  rw [Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun j _ => ?_
  have hd_val : ∀ m, v ((G.derivative.coeff j).coeff m) ≤ 1 := by
    intro m
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ, Polynomial.coeff_mul_natCast, map_mul]
    calc v ((G.coeff (j + 1)).coeff m) * v ((j + 1 : ℕ) : K)
        ≤ 1 * 1 := mul_le_mul' (hG_val (j + 1) m) (val_natCast_le_one v (j + 1))
      _ = 1 := mul_one 1
  have hpow_val : ∀ n m, v ((a ^ n).coeff m) ≤ 1 := by
    intro n
    induction n with
    | zero => intro m; rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp
    | succ n ih => intro m; rw [pow_succ]; exact val_poly_mul_le_one v ih ha_val m
  exact val_poly_mul_le_one v hd_val (hpow_val j) k

/-- **Multiplicative Power-Series Discriminant Identity under Root Deflation**:
for any monic series `c` of degree `d + 1` and formal root `y`, letting
`q = seriesDeflateRoot c y d` and `P = seriesDerivEval c y (d + 1)`, we have for every `k : ℕ`:
`seriesDiscCoeff c (d + 1) k = (-1) ^ d * cauchyMul (cauchyPow P 2) (seriesDiscCoeff q d) k`. -/
theorem seriesDiscCoeff_seriesDeflateRoot {d : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c (d + 1))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M)) :
    ∀ k : ℕ,
      seriesDiscCoeff c (d + 1) k =
        (-1 : K) ^ d *
          cauchyMul (cauchyPow (seriesDerivEval c y (d + 1)) 2)
            (seriesDiscCoeff (seriesDeflateRoot c y d) d) k := by
  intro k
  set M := k + 1
  set G := bivTrunc c M (d + 1)
  set a := seqTrunc y M
  set Q_div := G /ₘ (Polynomial.X - Polynomial.C a)
  set q := seriesDeflateRoot c y d
  set Q_ser := bivTrunc q M d
  have hG_mon : G.Monic := bivTrunc_monic hc_mon (by omega)
  have hG_deg : G.natDegree = d + 1 := bivTrunc_natDegree hc_mon (by omega)
  have hres1 := resultant_mod_X_pow_eq_deriv_sq_mul_quot (d := d + 1) (M := M)
    (by omega) hG_mon hG_deg (hroot M)
  simp only [Nat.add_sub_cancel] at hres1
  have hsub2 : d + 1 - 2 = d - 1 := by omega
  rw [hsub2] at hres1
  have hres_congr : (Polynomial.X : Polynomial K) ^ M ∣
      Q_div.resultant Q_div.derivative d (d - 1) -
        Q_ser.resultant Q_ser.derivative d (d - 1) :=
    resultant_congr_mod_X_pow (m := d) (n := d - 1) (M := M)
      (bivTrunc_seriesDeflateRoot_congr (by omega) hc_mon)
  have hres2 : (Polynomial.X : Polynomial K) ^ M ∣
      G.resultant G.derivative (d + 1) d -
        (-1 : Polynomial K) ^ d * (G.derivative.eval a) ^ 2 *
          Q_ser.resultant Q_ser.derivative d (d - 1) := by
    have hrew : G.resultant G.derivative (d + 1) d -
        (-1 : Polynomial K) ^ d * (G.derivative.eval a) ^ 2 *
          Q_ser.resultant Q_ser.derivative d (d - 1) =
        (G.resultant G.derivative (d + 1) d -
          (-1 : Polynomial K) ^ d * (G.derivative.eval a) ^ 2 *
            Q_div.resultant Q_div.derivative d (d - 1)) +
        (-1 : Polynomial K) ^ d * (G.derivative.eval a) ^ 2 *
          (Q_div.resultant Q_div.derivative d (d - 1) -
            Q_ser.resultant Q_ser.derivative d (d - 1)) := by ring
    rw [hrew]
    exact dvd_add hres1 (dvd_mul_of_dvd_right hres_congr _)
  have h0 := (Polynomial.X_pow_dvd_iff.mp hres2) k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub] at h0
  have heq := sub_eq_zero.mp h0
  have hsc := seriesDiscCoeff_eq_trunc c (d := d + 1) (M := M) (k := k) (Nat.lt_succ_self k)
  simp only [Nat.add_sub_cancel] at hsc
  rw [hsc] at heq
  rw [heq]
  have hsign : ((-1 : Polynomial K) ^ d : Polynomial K) = Polynomial.C ((-1 : K) ^ d) := by
    rw [map_pow, map_neg, map_one]
  rw [mul_assoc, hsign, Polynomial.coeff_C_mul]
  congr 1
  set P_poly := G.derivative.eval a
  set Δ_Q := Q_ser.resultant Q_ser.derivative d (d - 1)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (P_poly ^ 2).coeff i * Δ_Q.coeff j)]
  simp only [cauchyMul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < M := by have := Finset.mem_range.mp hi; omega
  have hki_lt : k - i < M := by omega
  have hP2 : (P_poly ^ 2).coeff i = cauchyPow (seriesDerivEval c y (d + 1)) 2 i := by
    have hpow2 : ∀ (f : ℕ → K) (n : ℕ), cauchyPow f 2 n = cauchyMul f f n := by
      intro f n
      simp only [cauchyPow]
      have h1 : cauchyMul (fun m => if m = 0 then 1 else 0) f = f := by
        funext m
        simp only [cauchyMul]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro t _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
      rw [h1]
    rw [hpow2, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s => P_poly.coeff r * P_poly.coeff s)]
    simp only [cauchyMul]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_lt : r < M := by have := Finset.mem_range.mp hr; omega
    have hir_lt : i - r < M := by omega
    rw [seriesDerivEval_eq_trunc c y hr_lt, seriesDerivEval_eq_trunc c y hir_lt]
  have hΔQ : Δ_Q.coeff (k - i) = seriesDiscCoeff q d (k - i) :=
    seriesDiscCoeff_eq_trunc q hki_lt
  rw [hP2, hΔQ]

end DeflationTruncation

section DeflationUnitDiscAndRoots

variable {K : Type*} [Field K]

/-- **Unit-Discriminant Preservation under Root Deflation**:
for any discrete valuation `v : Valuation K (WithZero (Multiplicative ℤ))`, if a monic
`v`-integral series `c` of degree `d + 1` satisfies the unit-discriminant condition at order `ν`
and `y` is a `v`-integral formal root of `c`, then the deflated degree-`d` series
`q = seriesDeflateRoot c y d` is monic, `v`-integral, and satisfies the unit-discriminant
condition at some order `ν_q ≤ ν`. -/
theorem seriesDeflateRoot_unitDisc
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {d ν : ℕ} {c : ℕ → ℕ → K} {y : ℕ → K}
    (hc_mon : IsMonicSeries c (d + 1))
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy_val : ∀ k, v (y k) ≤ 1)
    (hΔ_ne : seriesDiscCoeff c (d + 1) ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c (d + 1) k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c (d + 1) k) ≤ v (seriesDiscCoeff c (d + 1) ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M)) :
    let q := seriesDeflateRoot c y d
    IsMonicSeries q d ∧
    (∀ j k, v (q j k) ≤ 1) ∧
    ∃ ν_q ≤ ν,
      seriesDiscCoeff q d ν_q ≠ 0 ∧
      (∀ k < ν_q, seriesDiscCoeff q d k = 0) ∧
      (∀ k, v (seriesDiscCoeff q d k) ≤ v (seriesDiscCoeff q d ν_q)) := by
  intro q
  refine ⟨isMonicSeries_seriesDeflateRoot c y d, val_seriesDeflateRoot_le_one v d hc_val hy_val, ?_⟩
  set P := seriesDerivEval c y (d + 1)
  set Δ_F := fun k => (-1 : K) ^ d * cauchyPow P 2 k
  set Δ_H := seriesDiscCoeff q d
  have hP_val : ∀ k, v (P k) ≤ 1 := val_seriesDerivEval_le_one v (d + 1) hc_val hy_val
  have hP2_val : ∀ k, v (cauchyPow P 2 k) ≤ 1 := by
    intro k
    have h0 : ∀ t : ℕ, v (if t = 0 then (1 : K) else 0) ≤ 1 := fun t => by split_ifs <;> simp
    have h1 : ∀ m, v (cauchyPow P 1 m) ≤ 1 := fun m => val_cauchyMul_le_one_rd v h0 hP_val m
    exact val_cauchyMul_le_one_rd v h1 hP_val k
  have hF_int : ∀ k, v (Δ_F k) ≤ 1 := by
    intro k
    simp only [Δ_F, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    exact hP2_val k
  have hH_int : ∀ k, v (Δ_H k) ≤ 1 :=
    fun k => val_seriesDiscCoeff_le_one v (val_seriesDeflateRoot_le_one v d hc_val hy_val) d k
  have hmul : cauchyMul Δ_F Δ_H = seriesDiscCoeff c (d + 1) := by
    funext k
    rw [seriesDiscCoeff_seriesDeflateRoot hc_mon hroot k]
    simp only [cauchyMul, Δ_F, Δ_H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨ν_F, ν_H, hsum, _, _, hH_ne, hH_lt, _, hH_unit⟩ :=
    unitDisc_preserved_by_two_series_product v hF_int hH_int hmul hΔ_ne hΔ_lt hΔ_unit
  exact ⟨ν_H, by omega, hH_ne, hH_lt, hH_unit⟩

/-- **Other Formal Roots Transfer to the Deflated Series**:
if `y` and `z` are distinct formal roots of a monic series `c` of degree `d + 1`
(meaning `∃ m, z m ≠ y m`), then `z` is a formal root of `seriesDeflateRoot c y d`. -/
theorem seriesDeflateRoot_other_root {d : ℕ} {c : ℕ → ℕ → K} {y z : ℕ → K}
    (hc_mon : IsMonicSeries c (d + 1))
    (hy_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc y M))
    (hz_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M (d + 1)).eval (seqTrunc z M))
    (hne : ∃ m, z m ≠ y m) :
    ∀ M, (Polynomial.X : Polynomial K) ^ M ∣
      (bivTrunc (seriesDeflateRoot c y d) M d).eval (seqTrunc z M) := by
  classical
  let m₀ := Nat.find hne
  have hm₀_ne : z m₀ ≠ y m₀ := Nat.find_spec hne
  have hm₀_lt : ∀ k < m₀, z k = y k := by
    intro k hk
    by_contra h
    exact Nat.find_min hne hk h
  intro M
  set N := M + m₀ + 1
  set G := bivTrunc c N (d + 1)
  set a := seqTrunc y N
  set b := seqTrunc z N
  set L : Polynomial (Polynomial K) := Polynomial.X - Polynomial.C a
  set Q_div := G /ₘ L
  set q := seriesDeflateRoot c y d
  set Q_ser := bivTrunc q N d
  have hdiv : G = L * Q_div + Polynomial.C (G.eval a) := by
    have h := (Polynomial.modByMonic_add_div G L).symm
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, add_comm] at h
    exact h
  have hev := congrArg (Polynomial.eval b) hdiv
  simp only [L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hev
  have hprod_dvd : (Polynomial.X : Polynomial K) ^ N ∣ (b - a) * Q_div.eval b := by
    have hrew : (b - a) * Q_div.eval b = G.eval b - G.eval a := by rw [hev]; ring
    rw [hrew]
    exact dvd_sub (hz_root N) (hy_root N)
  -- Factor `b - a = X ^ m₀ * u` with `u.coeff 0 = z m₀ - y m₀ ≠ 0`.
  have hba_dvd : (Polynomial.X : Polynomial K) ^ m₀ ∣ b - a := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
      ite_eq_left (by omega : k < N), ite_eq_left (by omega : k < N), hm₀_lt k hk, sub_self]
  obtain ⟨u, hu⟩ := hba_dvd
  have hu0_ne : u.coeff 0 ≠ 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff m₀) hu
    rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
      ite_eq_left (by omega : m₀ < N), ite_eq_left (by omega : m₀ < N),
      Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl m₀), Nat.sub_self] at h
    rw [← h]
    exact sub_ne_zero.mpr hm₀_ne
  -- Cancel `X ^ m₀` from `X ^ N ∣ X ^ m₀ * (u * Q_div.eval b)`.
  have huQ_dvd : (Polynomial.X : Polynomial K) ^ M ∣ u * Q_div.eval b := by
    have h1 : (Polynomial.X : Polynomial K) ^ (m₀ + M) ∣
        (Polynomial.X : Polynomial K) ^ m₀ * (u * Q_div.eval b) := by
      have hN : (Polynomial.X : Polynomial K) ^ (m₀ + M) ∣ (Polynomial.X : Polynomial K) ^ N :=
        pow_dvd_pow _ (by omega)
      have h2 := dvd_trans hN hprod_dvd
      rwa [hu, mul_assoc] at h2
    rw [pow_add] at h1
    obtain ⟨w, hw⟩ := h1
    have hXne : (Polynomial.X : Polynomial K) ^ m₀ ≠ 0 := pow_ne_zero m₀ Polynomial.X_ne_zero
    exact ⟨w, mul_left_cancel₀ hXne (by rw [hw]; ring)⟩
  -- Since `u.coeff 0 ≠ 0`, `X ^ M ∣ u * Q_div.eval b` implies `X ^ M ∣ Q_div.eval b`.
  have hQdiv_dvd : (Polynomial.X : Polynomial K) ^ M ∣ Q_div.eval b := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have h0 := (Polynomial.X_pow_dvd_iff.mp huQ_dvd) k hk
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => u.coeff i * (Q_div.eval b).coeff j)] at h0
      rw [Finset.sum_eq_single 0] at h0
      · rw [Nat.sub_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hu0_ne
      · intro i hi hi0
        have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        have hki_lt : k - i < k := by have := Finset.mem_range.mp hi; omega
        rw [ih (k - i) hki_lt (by omega), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  -- Transfer from `Q_div.eval b` to `Q_ser.eval b`, then truncate from `N` to `M`.
  have hQser_N : (Polynomial.X : Polynomial K) ^ M ∣ Q_ser.eval b := by
    have hdiff : (Polynomial.X : Polynomial K) ^ N ∣ Q_div.eval b - Q_ser.eval b := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun j _ => ?_
      refine dvd_mul_of_dvd_left ?_ _
      rw [Polynomial.coeff_sub]
      exact bivTrunc_seriesDeflateRoot_congr (by omega : 1 ≤ N) hc_mon j
    have hdiffM : (Polynomial.X : Polynomial K) ^ M ∣ Q_div.eval b - Q_ser.eval b :=
      dvd_trans (pow_dvd_pow _ (by omega)) hdiff
    have hrew : Q_ser.eval b = Q_div.eval b - (Q_div.eval b - Q_ser.eval b) := by ring
    rw [hrew]
    exact dvd_sub hQdiv_dvd hdiffM
  -- Finally transfer from `(bivTrunc q N d).eval (seqTrunc z N)` to `(bivTrunc q M d).eval (seqTrunc z M)`.
  have htrunc1 : (Polynomial.X : Polynomial K) ^ M ∣
      Q_ser.eval b - Q_ser.eval (seqTrunc z M) :=
    dvd_trans (seqTrunc_sub_dvd_rd z (by omega : M ≤ N))
      (Polynomial.sub_dvd_eval_sub b (seqTrunc z M) Q_ser)
  have htrunc2 : (Polynomial.X : Polynomial K) ^ M ∣
      Q_ser.eval (seqTrunc z M) - (bivTrunc q M d).eval (seqTrunc z M) := by
    rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
    refine Finset.dvd_sum fun j _ => ?_
    refine dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.coeff_sub]
    exact bivTrunc_sub_dvd_of_le q (d := d) (by omega : M ≤ N) j
  have hrew2 : (bivTrunc q M d).eval (seqTrunc z M) =
      Q_ser.eval b - (Q_ser.eval b - Q_ser.eval (seqTrunc z M)) -
        (Q_ser.eval (seqTrunc z M) - (bivTrunc q M d).eval (seqTrunc z M)) := by ring
  rw [hrew2]
  exact dvd_sub (dvd_sub hQser_N htrunc1) htrunc2

/-- **Cubic Radius Bound from Any Single `v`-Integral Root** (all `ν`, all places
including wild primes `p = 2, 3`):
if a monic `v`-integral unit-discriminant cubic `c` admits at least one `v`-integral formal
root `y₀`, then **every** formal root `y` of `c` satisfies the unconditional degree-2 radius
bound: `∀ n, v (y n) * v (2 : K) ^ (2 * n) ≤ 1` (in particular, exact `v`-integrality at
every odd prime `v 2 = 1`, and radius `≥ |2|_v ^ 2` at `p = 2`). -/
theorem series_deg_three_radius_bound_of_integral_root
    [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    {ν : ℕ} {c : ℕ → ℕ → K} {y₀ y : ℕ → K}
    (hc_mon : IsMonicSeries c 3)
    (hc_val : ∀ j k, v (c j k) ≤ 1)
    (hy₀_val : ∀ k, v (y₀ k) ≤ 1)
    (hy₀_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y₀ M))
    (hΔ_ne : seriesDiscCoeff c 3 ν ≠ 0)
    (hΔ_lt : ∀ k < ν, seriesDiscCoeff c 3 k = 0)
    (hΔ_unit : ∀ k, v (seriesDiscCoeff c 3 k) ≤ v (seriesDiscCoeff c 3 ν))
    (hy_root : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M 3).eval (seqTrunc y M)) :
    ∀ n : ℕ, v (y n) * v (2 : K) ^ (2 * n) ≤ (v (2 : K))⁻¹ := by
  have hv2 : v (2 : K) ≤ 1 := by simpa using val_natCast_le_one v 2
  have hv2_ne : v (2 : K) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; norm_num
  have h1_le_inv : (1 : WithZero (Multiplicative ℤ)) ≤ (v (2 : K))⁻¹ := by
    have h := mul_le_mul_of_nonneg_right hv2 (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (v (2 : K))⁻¹)
    rwa [mul_inv_cancel₀ hv2_ne, one_mul] at h
  by_cases heq : y = y₀
  · subst heq
    intro n
    calc v (y n) * v (2 : K) ^ (2 * n)
        ≤ 1 * 1 := mul_le_mul' (hy₀_val n) (pow_le_one' hv2 (2 * n))
      _ = 1 := mul_one 1
      _ ≤ (v (2 : K))⁻¹ := h1_le_inv
  · have hne : ∃ m, y m ≠ y₀ m := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    obtain ⟨hq_mon, hq_val, ν_q, _, hΔq_ne, hΔq_lt, hΔq_unit⟩ :=
      seriesDeflateRoot_unitDisc v hc_mon hc_val hy₀_val hΔ_ne hΔ_lt hΔ_unit hy₀_root
    have hq_root := seriesDeflateRoot_other_root hc_mon hy₀_root hy_root hne
    intro n
    have h2 := series_unitDisc_radius_bound_deg_two v hq_mon hq_val hΔq_ne hΔq_lt hΔq_unit hq_root n
    rw [← pow_mul, map_inv₀] at h2
    exact h2

end DeflationUnitDiscAndRoots

end Smale5
