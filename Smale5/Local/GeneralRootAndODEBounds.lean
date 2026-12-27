import Smale5.Local.FormalODEBound
import Smale5.Local.PowerSeriesGaussLemma

/-! # Root estimates and companion matrices

Bounds for extracting roots and inverting unit series control the iterated differential
equations for the companion matrix.
-/

namespace Smale5

open Polynomial

/-! ### 1. Iterated Cauchy Power and General `m`-th Root Valuation Bound -/

section MthRootBound

variable {R : Type*} [CommRing R]

/-- Iterated Cauchy power `f^m` of a formal power series `f : ℕ → R`. -/
def cauchyPow (f : ℕ → R) : ℕ → (ℕ → R)
  | 0 => fun n => if n = 0 then 1 else 0
  | m + 1 => cauchyMul (cauchyPow f m) f

lemma cauchyPow_zero_apply (f : ℕ → R) (n : ℕ) :
    cauchyPow f 0 n = if n = 0 then 1 else 0 := rfl

lemma cauchyPow_succ_apply (f : ℕ → R) (m n : ℕ) :
    cauchyPow f (m + 1) n = cauchyMul (cauchyPow f m) f n := rfl

lemma cauchyPow_eval_zero (f : ℕ → R) (m : ℕ) :
    cauchyPow f m 0 = (f 0) ^ m := by
  induction m with
  | zero => simp [cauchyPow]
  | succ m ih =>
    rw [cauchyPow_succ_apply, cauchyMul_zero, ih, pow_succ]

lemma coeff_pow_seqTrunc_eq (f : ℕ → R) (m : ℕ) {M n : ℕ} (hn : n < M) :
    ((seqTrunc f M) ^ m).coeff n = cauchyPow f m n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, cauchyPow_zero_apply]
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((seqTrunc f M) ^ m).coeff i * (seqTrunc f M).coeff j) n,
      cauchyPow_succ_apply, cauchyMul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih (by omega : i < M), seqTrunc_coeff, ite_eq_left (by omega : n - i < M)]

private lemma pow_le_pow_of_le_one' {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {c : Γ₀} (hc : c ≤ 1) {a b : ℕ} (hab : a ≤ b) : c ^ b ≤ c ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc c ^ a * c ^ k ≤ c ^ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one' hc k) zero_le
    _ = c ^ a := mul_one _

private lemma val_finset_sum_mul_le {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {ι : Type*}
    (s : Finset ι) (f : ι → K) (w B : Γ₀)
    (hf : ∀ i ∈ s, v (f i) * w ≤ B) :
    v (∑ i ∈ s, f i) * w ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := mul_le_mul_of_nonneg_right (v.map_add (f a) (∑ i ∈ s, f i)) (zero_le : 0 ≤ w)
    refine le_trans hadd ?_
    rcases le_total (v (f a)) (v (∑ i ∈ s, f i)) with hle | hle
    · rw [max_eq_right hle]
      exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    · rw [max_eq_left hle]
      exact hf a (Finset.mem_insert_self a s)

private lemma val_cauchyPow_le_of_lt {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {c : Γ₀} (hc : c ≤ 1)
    {w : ℕ → K} (hw0 : w 0 = 1) {n : ℕ}
    (hw : ∀ k, 1 ≤ k → k < n → v (w k) * c ^ (2 * k - 1) ≤ 1) :
    ∀ m i, 1 ≤ i → i < n → v (cauchyPow w m i) * c ^ (2 * i - 1) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    intro i hi _
    rw [cauchyPow_zero_apply, ite_eq_right (by omega), map_zero, zero_mul]
    exact zero_le
  | succ m ih =>
    intro i hi hin
    rw [cauchyPow_succ_apply, cauchyMul]
    refine val_finset_sum_mul_le v _ _ _ _ fun j hj => ?_
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0
      rw [cauchyPow_eval_zero, hw0, one_pow, one_mul, Nat.sub_zero]
      exact hw i hi hin
    · by_cases hji : j = i
      · subst hji
        rw [Nat.sub_self, hw0, mul_one]
        exact ih j (by omega) hin
      · have hj1 : 1 ≤ j := by omega
        have hij1 : 1 ≤ i - j := by omega
        have hexp : (2 * j - 1) + (2 * (i - j) - 1) ≤ 2 * i - 1 := by omega
        have hpow_le : c ^ (2 * i - 1) ≤ c ^ (2 * j - 1) * c ^ (2 * (i - j) - 1) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one' hc hexp
        rw [map_mul]
        calc v (cauchyPow w m j) * v (w (i - j)) * c ^ (2 * i - 1)
            ≤ v (cauchyPow w m j) * v (w (i - j)) * (c ^ (2 * j - 1) * c ^ (2 * (i - j) - 1)) :=
              mul_le_mul_of_nonneg_left hpow_le zero_le
          _ = (v (cauchyPow w m j) * c ^ (2 * j - 1)) * (v (w (i - j)) * c ^ (2 * (i - j) - 1)) := by
              rw [mul_assoc, mul_left_comm (v (w (i - j))), ← mul_assoc]
          _ ≤ 1 * 1 := mul_le_mul' (ih j hj1 (by omega)) (hw (i - j) hij1 (by omega))
          _ = 1 := mul_one 1

private lemma val_cauchyPow_sub_linear_le {K : Type*} [Field K] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) {c : Γ₀} (hc : c ≤ 1)
    {w : ℕ → K} (hw0 : w 0 = 1) {n : ℕ} (hn : 1 ≤ n)
    (hw : ∀ k, 1 ≤ k → k < n → v (w k) * c ^ (2 * k - 1) ≤ 1) :
    ∀ m : ℕ, v (cauchyPow w m n - (m : K) * w n) * c ^ (2 * n - 2) ≤ 1 := by
  intro m
  induction m with
  | zero =>
    rw [cauchyPow_zero_apply, ite_eq_right (by omega), Nat.cast_zero, zero_mul, sub_self, map_zero, zero_mul]
    exact zero_le
  | succ m ih =>
    have hsplit : cauchyPow w (m + 1) n - ((m + 1 : ℕ) : K) * w n =
        (cauchyPow w m n - (m : K) * w n) +
          ∑ j ∈ Finset.Ico 1 n, cauchyPow w m j * w (n - j) := by
      rw [cauchyPow_succ_apply, cauchyMul]
      have hrange : Finset.range (n + 1) = insert n (insert 0 (Finset.Ico 1 n)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hn_not : n ∉ insert 0 (Finset.Ico 1 n) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have h0_not : (0 : ℕ) ∉ Finset.Ico 1 n := by
        simp only [Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert hn_not, Finset.sum_insert h0_not,
        Nat.sub_self, hw0, mul_one, cauchyPow_eval_zero, hw0, one_pow, one_mul, Nat.sub_zero,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit]
    have hadd := mul_le_mul_of_nonneg_right
      (v.map_add (cauchyPow w m n - (m : K) * w n)
        (∑ j ∈ Finset.Ico 1 n, cauchyPow w m j * w (n - j)))
      (zero_le : 0 ≤ c ^ (2 * n - 2))
    refine le_trans hadd ?_
    have hsum_le : v (∑ j ∈ Finset.Ico 1 n, cauchyPow w m j * w (n - j)) * c ^ (2 * n - 2) ≤ 1 := by
      refine val_finset_sum_mul_le v _ _ _ _ fun j hj => ?_
      obtain ⟨hj1, hjn⟩ := Finset.mem_Ico.mp hj
      have hnj1 : 1 ≤ n - j := by omega
      have hexp : 2 * n - 2 = (2 * j - 1) + (2 * (n - j) - 1) := by omega
      rw [map_mul, hexp, pow_add]
      calc v (cauchyPow w m j) * v (w (n - j)) * (c ^ (2 * j - 1) * c ^ (2 * (n - j) - 1))
          = (v (cauchyPow w m j) * c ^ (2 * j - 1)) * (v (w (n - j)) * c ^ (2 * (n - j) - 1)) := by
              rw [mul_assoc, mul_left_comm (v (w (n - j))), ← mul_assoc]
        _ ≤ 1 * 1 := mul_le_mul' (val_cauchyPow_le_of_lt v hc hw0 hw m j hj1 hjn)
            (hw (n - j) hnj1 (by omega))
        _ = 1 := mul_one 1
    rcases le_total (v (cauchyPow w m n - (m : K) * w n))
        (v (∑ j ∈ Finset.Ico 1 n, cauchyPow w m j * w (n - j))) with hle | hle
    · rw [max_eq_right hle]; exact hsum_le
    · rw [max_eq_left hle]; exact ih

/-- **General `m`-th Root Power Series Valuation Bound**:
For any `CharZero` field `K`, any valuation `v : Valuation K Γ₀`, any `m ≥ 1`, and any
power series `w, R : ℕ → K` with `w 0 = 1`, `∀ k, v (R k) ≤ 1`, and `cauchyPow w m = R`,
every coefficient `w n` (`n ≥ 1`) satisfies `v (w n) * v (m : K) ^ (2 * n - 1) ≤ 1`,
and hence `∀ n, v (w n) * (v (m : K) ^ 2) ^ n ≤ 1`. -/
theorem val_mth_root_series_bound {K : Type*} [Field K] [CharZero K]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    {m : ℕ} (_hm : 1 ≤ m) {w R : ℕ → K}
    (hw0 : w 0 = 1) (hR : ∀ k, v (R k) ≤ 1)
    (hpow : ∀ k, cauchyPow w m k = R k) :
    (∀ n : ℕ, 1 ≤ n → v (w n) * v (m : K) ^ (2 * n - 1) ≤ 1) ∧
    (∀ n : ℕ, v (w n) * (v (m : K) ^ 2) ^ n ≤ 1) := by
  have hvm_le : v (m : K) ≤ 1 := val_natCast_le_one v m
  have hstrong : ∀ n : ℕ, 1 ≤ n → v (w n) * v (m : K) ^ (2 * n - 1) ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hrem := val_cauchyPow_sub_linear_le v hvm_le hw0 hn
        (fun k hk1 hkn => ih k hkn hk1) m
      have hmw_eq : (m : K) * w n = R n - (cauchyPow w m n - (m : K) * w n) := by
        rw [hpow n]; ring
      have hexp : 2 * n - 1 = 1 + (2 * n - 2) := by omega
      rw [hexp, pow_add, pow_one, ← mul_assoc, mul_comm (v (w n)) (v (m : K)),
        ← map_mul, hmw_eq]
      have hsub := mul_le_mul_of_nonneg_right
        (v.map_sub (R n) (cauchyPow w m n - (m : K) * w n))
        (zero_le : 0 ≤ v (m : K) ^ (2 * n - 2))
      refine le_trans hsub ?_
      have hRn : v (R n) * v (m : K) ^ (2 * n - 2) ≤ 1 := by
        calc v (R n) * v (m : K) ^ (2 * n - 2)
            ≤ 1 * 1 := mul_le_mul' (hR n) (pow_le_one' hvm_le _)
          _ = 1 := mul_one 1
      rcases le_total (v (R n)) (v (cauchyPow w m n - (m : K) * w n)) with hle | hle
      · rw [max_eq_right hle]; exact hrem
      · rw [max_eq_left hle]; exact hRn
  refine ⟨hstrong, fun n => ?_⟩
  rcases n with _ | n
  · rw [pow_zero, mul_one, hw0, map_one]
  · rw [← pow_mul]
    calc v (w (n + 1)) * v (m : K) ^ (2 * (n + 1))
        ≤ v (w (n + 1)) * v (m : K) ^ (2 * (n + 1) - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one' hvm_le (by omega)) zero_le
      _ ≤ 1 := hstrong (n + 1) (by omega)

end MthRootBound

/-! ### 2. Unit Power Series Inversion -/

section UnitSeriesInversion

variable {K : Type*} [Field K]

/-- Recursive formal power series inverse of `u : ℕ → K` (assuming `u 0 ≠ 0`). -/
noncomputable def cauchyInv (u : ℕ → K) : ℕ → K
  | 0 => (u 0)⁻¹
  | n + 1 => -(u 0)⁻¹ * ∑ i : Fin (n + 1), cauchyInv u i.1 * u (n + 1 - i.1)

lemma cauchyInv_zero (u : ℕ → K) : cauchyInv u 0 = (u 0)⁻¹ := by rw [cauchyInv]

lemma cauchyInv_succ (u : ℕ → K) (n : ℕ) :
    cauchyInv u (n + 1) =
      -(u 0)⁻¹ * ∑ i ∈ Finset.range (n + 1), cauchyInv u i * u (n + 1 - i) := by
  rw [cauchyInv, Fin.sum_univ_eq_sum_range (fun i => cauchyInv u i * u (n + 1 - i))]

/-- `cauchyMul (cauchyInv u) u = 1` whenever `u 0 ≠ 0`. -/
theorem cauchyMul_cauchyInv_eq_one {u : ℕ → K} (hu0 : u 0 ≠ 0) :
    ∀ n : ℕ, cauchyMul (cauchyInv u) u n = if n = 0 then 1 else 0 := by
  intro n
  cases n with
  | zero =>
    rw [cauchyMul_zero, cauchyInv_zero, inv_mul_cancel₀ hu0, ite_eq_left rfl]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), cauchyMul, Finset.sum_range_succ, Nat.sub_self,
      cauchyInv_succ]
    set S := ∑ i ∈ Finset.range (n + 1), cauchyInv u i * u (n + 1 - i)
    calc S + -(u 0)⁻¹ * S * u 0
        = S - S * ((u 0)⁻¹ * u 0) := by ring
      _ = S - S * 1 := by rw [inv_mul_cancel₀ hu0]
      _ = 0 := by ring

/-- **Unit-Series Inversion Preserves `v`-Integrality**:
If `v (u 0) = 1` and `∀ k, v (u k) ≤ 1`, then `∀ n, v (cauchyInv u n) ≤ 1`. -/
theorem val_cauchyInv_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {u : ℕ → K}
    (hu0 : v (u 0) = 1) (hu : ∀ k, v (u k) ≤ 1) :
    ∀ n : ℕ, v (cauchyInv u n) ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [cauchyInv_zero, map_inv₀, hu0, inv_one]
    | succ n =>
      rw [cauchyInv_succ, map_mul, Valuation.map_neg, map_inv₀, hu0, inv_one, one_mul]
      refine val_finset_sum_le v _ _ fun i hi => ?_
      have hi_lt : i < n + 1 := Finset.mem_range.mp hi
      rw [map_mul]
      calc v (cauchyInv u i) * v (u (n + 1 - i))
          ≤ 1 * 1 := mul_le_mul' (ih i hi_lt) (hu (n + 1 - i))
        _ = 1 := mul_one 1

end UnitSeriesInversion

/-! ### 3. General-Degree `v`-Integral Companion-Matrix ODE and Iterated Derivative ODE -/

section CompanionMatrixODE

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private noncomputable def liftBivToValInt' (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    Polynomial (Polynomial v.integer) :=
  ∑ j ∈ Finset.range (G.natDegree + 1),
    Polynomial.monomial j
      (∑ k ∈ Finset.range ((G.coeff j).natDegree + 1),
        Polynomial.monomial k (⟨(G.coeff j).coeff k, hG j k⟩ : v.integer))

private lemma mapBivPoly_liftBivToValInt' (v : Valuation K Γ₀)
    (G : Polynomial (Polynomial K)) (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1) :
    mapBivPoly v.integer.subtype (liftBivToValInt' v G hG) = G := by
  ext j k
  rw [mapBivPoly_coeff]
  simp only [liftBivToValInt', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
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

private lemma val_biv_mul_le_one (v : Valuation K Γ₀) {A B : Polynomial (Polynomial K)}
    (hA : ∀ j k, v ((A.coeff j).coeff k) ≤ 1) (hB : ∀ j k, v ((B.coeff j).coeff k) ≤ 1) :
    ∀ j k, v (((A * B).coeff j).coeff k) ≤ 1 := by
  intro j k
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun x _ => ?_
  exact val_poly_mul_le_one v (hA x.1) (hB x.2) k

private lemma val_poly_deriv_le_one (v : Valuation K Γ₀) {p : Polynomial K}
    (hp : ∀ k, v (p.coeff k) ≤ 1) :
    ∀ k, v (p.derivative.coeff k) ≤ 1 := by
  intro k
  rw [Polynomial.coeff_derivative, map_mul, ← Nat.cast_add_one]
  calc v (p.coeff (k + 1)) * v ((k + 1 : ℕ) : K)
      ≤ 1 * 1 := mul_le_mul' (hp (k + 1)) (val_natCast_le_one v (k + 1))
    _ = 1 := mul_one 1

private lemma X_pow_dvd_deriv_of_succ {R : Type*} [CommRing R] {p : Polynomial R} {M : ℕ}
    (h : (Polynomial.X : Polynomial R) ^ (M + 1) ∣ p) :
    (Polynomial.X : Polynomial R) ^ M ∣ p.derivative := by
  obtain ⟨q, rfl⟩ := h
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
  simp only [Nat.add_sub_cancel]
  refine ⟨Polynomial.C ((M + 1 : ℕ) : R) * q + Polynomial.X * q.derivative, ?_⟩
  rw [pow_succ]; ring

private lemma X_pow_dvd_seqTrunc_sub {R : Type*} [CommRing R] (y : ℕ → R) {M₁ M₂ : ℕ}
    (h : M₁ ≤ M₂) :
    (Polynomial.X : Polynomial R) ^ M₁ ∣ seqTrunc y M₂ - seqTrunc y M₁ := by
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, seqTrunc_coeff, seqTrunc_coeff,
    ite_eq_left (by omega : k < M₂), ite_eq_left hk, sub_self]

private lemma X_pow_dvd_pow_sub_pow {R : Type*} [CommRing R] {a b : R} {M : ℕ} (j : ℕ)
    {x : R} (h : x ^ M ∣ a - b) : x ^ M ∣ a ^ j - b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hid : a ^ (j + 1) - b ^ (j + 1) = a ^ j * (a - b) + (a ^ j - b ^ j) * b := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left ih _)

private lemma eval_eq_sum_fin {R : Type*} [CommRing R] {d : ℕ} {P : Polynomial (Polynomial R)}
    (hdeg : P.natDegree < d) (a : Polynomial R) :
    P.eval a = ∑ j : Fin d, P.coeff j * a ^ (j : ℕ) := by
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]

/-- **General-Degree `v`-Integral Companion-Matrix ODE**:
For any monic `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` and any formal root `y : ℕ → K` of `G`,
there exists a `d × d` matrix `M : Matrix (Fin d) (Fin d) (Polynomial K)` with `v`-integral
entries (`∀ i j k, v ((M i j).coeff k) ≤ 1`) such that for every `i : Fin d` and `M_ord : ℕ`,
`X ^ M_ord ∣ Δ_G * ((seqTrunc y (M_ord + 1)) ^ (i : ℕ)).derivative - ∑ j, M i j * (seqTrunc y (M_ord + 1)) ^ (j : ℕ)`. -/
theorem companion_matrix_ode (v : Valuation K Γ₀)
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ M : Matrix (Fin d) (Fin d) (Polynomial K),
      (∀ i j k, v ((M i j).coeff k) ≤ 1) ∧
      (∀ (i : Fin d) (M_ord : ℕ),
        (Polynomial.X : Polynomial K) ^ M_ord ∣
          G.resultant G.derivative d (d - 1) * ((seqTrunc y (M_ord + 1)) ^ (i : ℕ)).derivative -
            ∑ j : Fin d, M i j * (seqTrunc y (M_ord + 1)) ^ (j : ℕ)) := by
  obtain ⟨P, _, hP_int, hP_ode⟩ := integral_discriminant_ode v hd hmon hdeg hG hroot
  let G₀ := liftBivToValInt' v G hG
  have hmap_inj : Function.Injective (Polynomial.mapRingHom v.integer.subtype) :=
    fun p q hpq => Polynomial.map_injective _ Subtype.val_injective hpq
  have hG₀_deg : G₀.natDegree = d := by
    have h1 : (mapBivPoly v.integer.subtype G₀).natDegree = G₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hmap_inj G₀
    rw [mapBivPoly_liftBivToValInt', hdeg] at h1
    exact h1.symm
  have hG₀_mon : G₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG₀_deg]
    apply hmap_inj
    have h1 := congrArg (fun F : Polynomial (Polynomial K) => F.coeff d)
      (mapBivPoly_liftBivToValInt' v G hG)
    change (G₀.map (Polynomial.mapRingHom v.integer.subtype)).coeff d = G.coeff d at h1
    rw [Polynomial.coeff_map] at h1
    rw [h1, map_one, ← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
  let rowPoly : Fin d → Polynomial (Polynomial K) := fun i =>
    if (i : ℕ) = 0 then 0
    else (Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * P) %ₘ G
  have hrow_deg : ∀ i : Fin d, (rowPoly i).natDegree < d := by
    intro i
    dsimp only [rowPoly]
    split_ifs with hi
    · rw [Polynomial.natDegree_zero]; omega
    · exact lt_of_lt_of_eq (Polynomial.natDegree_modByMonic_lt _ hmon (by
        intro h1; rw [h1, Polynomial.natDegree_one] at hdeg; omega)) hdeg
  have hrow_int : ∀ i : Fin d, ∀ j k, v (((rowPoly i).coeff j).coeff k) ≤ 1 := by
    intro i
    dsimp only [rowPoly]
    split_ifs with hi
    · intro j k; simp
    · set A : Polynomial (Polynomial K) :=
        Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * P
      have hA_int : ∀ j k, v ((A.coeff j).coeff k) ≤ 1 := by
        have hC_int : ∀ j k, v (((Polynomial.C (Polynomial.C ((i : ℕ) : K))).coeff j).coeff k) ≤ 1 := by
          intro j k
          rw [Polynomial.coeff_C]
          split_ifs
          · rw [Polynomial.coeff_C]
            split_ifs
            · exact val_natCast_le_one v (i : ℕ)
            · simp
          · simp
        have hX_int : ∀ j k, v (((Polynomial.X ^ ((i : ℕ) - 1) : Polynomial (Polynomial K)).coeff j).coeff k) ≤ 1 := by
          intro j k
          rw [Polynomial.coeff_X_pow]
          split_ifs
          · rw [Polynomial.coeff_one]
            split_ifs <;> simp
          · simp
        exact val_biv_mul_le_one v (val_biv_mul_le_one v hC_int hX_int) hP_int
      let A₀ := liftBivToValInt' v A hA_int
      have hmod_map : mapBivPoly v.integer.subtype (A₀ %ₘ G₀) = A %ₘ G := by
        change ((A₀ %ₘ G₀).map (Polynomial.mapRingHom v.integer.subtype)) = A %ₘ G
        rw [Polynomial.map_modByMonic _ hG₀_mon]
        exact congrArg₂ (· %ₘ ·) (mapBivPoly_liftBivToValInt' v A hA_int)
          (mapBivPoly_liftBivToValInt' v G hG)
      intro j k
      rw [← hmod_map, mapBivPoly_coeff]
      exact (((A₀ %ₘ G₀).coeff j).coeff k).2
  let M : Matrix (Fin d) (Fin d) (Polynomial K) := fun i j => (rowPoly i).coeff j
  refine ⟨M, fun i j k => hrow_int i j k, fun i M_ord => ?_⟩
  set Δ := G.resultant G.derivative d (d - 1)
  set a := seqTrunc y (M_ord + 1)
  have hsum_eq : ∑ j : Fin d, M i j * a ^ (j : ℕ) = (rowPoly i).eval a :=
    (eval_eq_sum_fin (hrow_deg i) a).symm
  rw [hsum_eq]
  dsimp only [rowPoly]
  split_ifs with hi
  · rw [hi, pow_zero, Polynomial.derivative_one, mul_zero, Polynomial.eval_zero, sub_self]
    exact dvd_zero _
  · set A : Polynomial (Polynomial K) :=
      Polynomial.C (Polynomial.C ((i : ℕ) : K)) * Polynomial.X ^ ((i : ℕ) - 1) * P
    have hdiv_eq : A %ₘ G + G * (A /ₘ G) = A := Polynomial.modByMonic_add_div A G
    have hev_A : A.eval a - (A %ₘ G).eval a = G.eval a * (A /ₘ G).eval a := by
      have h1 := congrArg (fun F : Polynomial (Polynomial K) => F.eval a) hdiv_eq
      rw [Polynomial.eval_add, Polynomial.eval_mul] at h1
      rw [← h1]; ring
    have hderiv_pow : (a ^ (i : ℕ)).derivative =
        Polynomial.C ((i : ℕ) : K) * a ^ ((i : ℕ) - 1) * a.derivative := by
      rw [Polynomial.derivative_pow, mul_assoc, Polynomial.C_eq_natCast]
    have hA_eval : A.eval a = Polynomial.C ((i : ℕ) : K) * a ^ ((i : ℕ) - 1) * P.eval a := by
      simp only [A, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsplit : Δ * (a ^ (i : ℕ)).derivative - (A %ₘ G).eval a =
        Polynomial.C ((i : ℕ) : K) * a ^ ((i : ℕ) - 1) * (Δ * a.derivative - P.eval a) +
          G.eval a * (A /ₘ G).eval a := by
      rw [hderiv_pow, ← hev_A, hA_eval]; ring
    rw [hsplit]
    have hG_dvd : (Polynomial.X : Polynomial K) ^ M_ord ∣ G.eval a :=
      dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ M_ord)) (hroot (M_ord + 1))
    exact dvd_add (dvd_mul_of_dvd_right (hP_ode M_ord) _) (dvd_mul_of_dvd_left hG_dvd _)

/-- **Iterated Higher-Order Derivative Matrix ODE**:
For any monic `G ∈ O_v[T][Y]` of `Y`-degree `d ≥ 1` and any formal root `y : ℕ → K` of `G`,
there exists a sequence of `v`-integral `d × d` matrices `M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K)`
such that for all `k : ℕ`, `i : Fin d`, and `M_ord : ℕ`,
`X ^ M_ord ∣ Δ_G ^ k * (d^k/dT^k)(a^i) - ∑ j, M_iter k i j * a^j` where `a = seqTrunc y (M_ord + k)`. -/
theorem iterated_discriminant_ode (v : Valuation K Γ₀)
    {d : ℕ} {G : Polynomial (Polynomial K)} {y : ℕ → K}
    (hd : 1 ≤ d) (hmon : G.Monic) (hdeg : G.natDegree = d)
    (hG : ∀ j k, v ((G.coeff j).coeff k) ≤ 1)
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K),
      (∀ k i j n, v ((M_iter k i j).coeff n) ≤ 1) ∧
      (∀ (k : ℕ) (i : Fin d) (M_ord : ℕ),
        (Polynomial.X : Polynomial K) ^ M_ord ∣
          (G.resultant G.derivative d (d - 1)) ^ k *
              (Polynomial.derivative^[k] ((seqTrunc y (M_ord + k)) ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * (seqTrunc y (M_ord + k)) ^ (j : ℕ)) := by
  obtain ⟨M, hM_int, hM_ode⟩ := companion_matrix_ode v hd hmon hdeg hG hroot
  set Δ := G.resultant G.derivative d (d - 1)
  have hΔ_int : ∀ n, v (Δ.coeff n) ≤ 1 :=
    val_resultant_le_one v hG (val_deriv_biv_le_one v hG)
  have hΔ'_int : ∀ n, v (Δ.derivative.coeff n) ≤ 1 := val_poly_deriv_le_one v hΔ_int
  let step : ℕ → Matrix (Fin d) (Fin d) (Polynomial K) → Matrix (Fin d) (Fin d) (Polynomial K) :=
    fun k A i l =>
      Δ * (A i l).derivative - Polynomial.C (k : K) * Δ.derivative * A i l +
        ∑ j : Fin d, A i j * M j l
  let M_iter : ℕ → Matrix (Fin d) (Fin d) (Polynomial K) :=
    Nat.rec (1 : Matrix (Fin d) (Fin d) (Polynomial K)) step
  have hM_iter_int : ∀ k i j n, v ((M_iter k i j).coeff n) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro i j n
      change v (((1 : Matrix (Fin d) (Fin d) (Polynomial K)) i j).coeff n) ≤ 1
      rw [Matrix.one_apply]
      split_ifs
      · rw [Polynomial.coeff_one]; split_ifs <;> simp
      · simp
    | succ k ih =>
      intro i l n
      change v ((Δ * (M_iter k i l).derivative -
        Polynomial.C (k : K) * Δ.derivative * M_iter k i l +
        ∑ j : Fin d, M_iter k i j * M j l).coeff n) ≤ 1
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
      refine le_trans (v.map_add _ _) (max_le ?_ ?_)
      · refine le_trans (v.map_sub _ _) (max_le ?_ ?_)
        · exact val_poly_mul_le_one v hΔ_int (val_poly_deriv_le_one v (ih i l)) n
        · have hCΔ' : ∀ r, v ((Polynomial.C (k : K) * Δ.derivative).coeff r) ≤ 1 := by
            intro r
            rw [Polynomial.coeff_C_mul, map_mul]
            calc v (k : K) * v (Δ.derivative.coeff r)
                ≤ 1 * 1 := mul_le_mul' (val_natCast_le_one v k) (hΔ'_int r)
              _ = 1 := mul_one 1
          exact val_poly_mul_le_one v hCΔ' (ih i l) n
      · refine val_finset_sum_le v _ _ fun j _ => ?_
        exact val_poly_mul_le_one v (ih i j) (hM_int j l) n
  refine ⟨M_iter, hM_iter_int, fun k => ?_⟩
  induction k with
  | zero =>
    intro i M_ord
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Nat.add_zero]
    have hsum : ∑ j : Fin d, M_iter 0 i j * (seqTrunc y M_ord) ^ (j : ℕ) =
        (seqTrunc y M_ord) ^ (i : ℕ) := by
      change ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) (Polynomial K)) i j *
        (seqTrunc y M_ord) ^ (j : ℕ) = _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hsum, sub_self]
    exact dvd_zero _
  | succ k ih =>
    intro i M_ord
    set a := seqTrunc y (M_ord + (k + 1))
    have ha_eq : M_ord + (k + 1) = (M_ord + 1) + k := by omega
    have hih := ih i (M_ord + 1)
    rw [← ha_eq] at hih
    have hdiff := X_pow_dvd_deriv_of_succ hih
    have hderiv_lhs :
        (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)).derivative =
        Polynomial.C (k : K) * Δ ^ (k - 1) * Δ.derivative * (Polynomial.derivative^[k] (a ^ (i : ℕ))) +
          Δ ^ k * (Polynomial.derivative^[k + 1] (a ^ (i : ℕ))) -
          ∑ j : Fin d, ((M_iter k i j).derivative * a ^ (j : ℕ) +
            M_iter k i j * (a ^ (j : ℕ)).derivative) := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sum, Function.iterate_succ_apply']
      refine congrArg₂ (· - ·) ?_ ?_
      · rw [Polynomial.C_eq_natCast]; try ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.derivative_mul]
    rw [hderiv_lhs] at hdiff
    have hmul_Δ := dvd_mul_of_dvd_right hdiff Δ
    -- Transfer `hM_ode` from `seqTrunc y (M_ord + 1)` to `a = seqTrunc y (M_ord + k + 1)` mod `X ^ M_ord`.
    have hM_ode_a : ∀ j : Fin d,
        (Polynomial.X : Polynomial K) ^ M_ord ∣
          Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a ^ (l : ℕ) := by
      intro j
      set a₁ := seqTrunc y (M_ord + 1)
      have ha_sub : (Polynomial.X : Polynomial K) ^ (M_ord + 1) ∣ a - a₁ :=
        X_pow_dvd_seqTrunc_sub y (by omega : M_ord + 1 ≤ M_ord + (k + 1))
      have hpow_sub : ∀ r : ℕ, (Polynomial.X : Polynomial K) ^ (M_ord + 1) ∣ a ^ r - a₁ ^ r :=
        fun r => X_pow_dvd_pow_sub_pow r ha_sub
      have hderiv_sub : (Polynomial.X : Polynomial K) ^ M_ord ∣
          (a ^ (j : ℕ)).derivative - (a₁ ^ (j : ℕ)).derivative := by
        rw [← Polynomial.derivative_sub]
        exact X_pow_dvd_deriv_of_succ (hpow_sub (j : ℕ))
      have hsum_sub : (Polynomial.X : Polynomial K) ^ M_ord ∣
          ∑ l : Fin d, M j l * a ^ (l : ℕ) - ∑ l : Fin d, M j l * a₁ ^ (l : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun l _ => ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right
          (dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ M_ord)) (hpow_sub (l : ℕ))) _
      have hid : Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a ^ (l : ℕ) =
          (Δ * (a₁ ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a₁ ^ (l : ℕ)) +
            Δ * ((a ^ (j : ℕ)).derivative - (a₁ ^ (j : ℕ)).derivative) -
            (∑ l : Fin d, M j l * a ^ (l : ℕ) - ∑ l : Fin d, M j l * a₁ ^ (l : ℕ)) := by ring
      rw [hid]
      exact dvd_sub (dvd_add (hM_ode j M_ord) (dvd_mul_of_dvd_right hderiv_sub Δ)) hsum_sub
    have hih_M : (Polynomial.X : Polynomial K) ^ M_ord ∣
        Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ) :=
      dvd_trans (pow_dvd_pow Polynomial.X (Nat.le_succ M_ord)) hih
    have hterm_k : (Polynomial.X : Polynomial K) ^ M_ord ∣
        Polynomial.C (k : K) * Δ.derivative *
          (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)) :=
      dvd_mul_of_dvd_right hih_M _
    have hterm_M : (Polynomial.X : Polynomial K) ^ M_ord ∣
        ∑ j : Fin d, M_iter k i j *
          (Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a ^ (l : ℕ)) :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hM_ode_a j) _
    -- Combine the three divisibilities into the `k + 1` matrix identity.
    have hpow_k : Polynomial.C (k : K) * Δ * Δ ^ (k - 1) = Polynomial.C (k : K) * Δ ^ k := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hfinal_id :
        Δ ^ (k + 1) * (Polynomial.derivative^[k + 1] (a ^ (i : ℕ))) -
          ∑ l : Fin d, M_iter (k + 1) i l * a ^ (l : ℕ) =
        Δ * (Polynomial.C (k : K) * Δ ^ (k - 1) * Δ.derivative * (Polynomial.derivative^[k] (a ^ (i : ℕ))) +
          Δ ^ k * (Polynomial.derivative^[k + 1] (a ^ (i : ℕ))) -
          ∑ j : Fin d, ((M_iter k i j).derivative * a ^ (j : ℕ) +
            M_iter k i j * (a ^ (j : ℕ)).derivative)) -
        Polynomial.C (k : K) * Δ.derivative *
          (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ))) -
            ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ)) +
        ∑ j : Fin d, M_iter k i j *
          (Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a ^ (l : ℕ)) := by
      have hstep_sum :
          ∑ l : Fin d, M_iter (k + 1) i l * a ^ (l : ℕ) =
            ∑ l : Fin d, Δ * (M_iter k i l).derivative * a ^ (l : ℕ) -
              ∑ l : Fin d, Polynomial.C (k : K) * Δ.derivative * M_iter k i l * a ^ (l : ℕ) +
              ∑ j : Fin d, M_iter k i j * ∑ l : Fin d, M j l * a ^ (l : ℕ) := by
        have h1 : ∀ l : Fin d, M_iter (k + 1) i l * a ^ (l : ℕ) =
            (Δ * (M_iter k i l).derivative * a ^ (l : ℕ) -
              Polynomial.C (k : K) * Δ.derivative * M_iter k i l * a ^ (l : ℕ)) +
            (∑ j : Fin d, M_iter k i j * M j l) * a ^ (l : ℕ) := by
          intro l
          change (Δ * (M_iter k i l).derivative -
            Polynomial.C (k : K) * Δ.derivative * M_iter k i l +
            ∑ j : Fin d, M_iter k i j * M j l) * a ^ (l : ℕ) = _
          ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [hstep_sum]
      have hmul_sum1 : Δ * ∑ j : Fin d, ((M_iter k i j).derivative * a ^ (j : ℕ) +
          M_iter k i j * (a ^ (j : ℕ)).derivative) =
          ∑ j : Fin d, Δ * (M_iter k i j).derivative * a ^ (j : ℕ) +
            ∑ j : Fin d, M_iter k i j * (Δ * (a ^ (j : ℕ)).derivative) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hmul_sum2 : Polynomial.C (k : K) * Δ.derivative *
          ∑ j : Fin d, M_iter k i j * a ^ (j : ℕ) =
          ∑ j : Fin d, Polynomial.C (k : K) * Δ.derivative * M_iter k i j * a ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum_sub : ∑ j : Fin d, M_iter k i j *
          (Δ * (a ^ (j : ℕ)).derivative - ∑ l : Fin d, M j l * a ^ (l : ℕ)) =
          ∑ j : Fin d, M_iter k i j * (Δ * (a ^ (j : ℕ)).derivative) -
            ∑ j : Fin d, M_iter k i j * ∑ l : Fin d, M j l * a ^ (l : ℕ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [mul_sub, mul_add, hmul_sum1, mul_sub, hmul_sum2, hsum_sub]
      have hΔk : Δ * (Polynomial.C (k : K) * Δ ^ (k - 1) * Δ.derivative *
          (Polynomial.derivative^[k] (a ^ (i : ℕ)))) =
          Polynomial.C (k : K) * Δ.derivative *
            (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ)))) := by
        calc Δ * (Polynomial.C (k : K) * Δ ^ (k - 1) * Δ.derivative *
              (Polynomial.derivative^[k] (a ^ (i : ℕ))))
            = (Polynomial.C (k : K) * Δ * Δ ^ (k - 1)) * Δ.derivative *
                (Polynomial.derivative^[k] (a ^ (i : ℕ))) := by ring
          _ = (Polynomial.C (k : K) * Δ ^ k) * Δ.derivative *
                (Polynomial.derivative^[k] (a ^ (i : ℕ))) := by rw [hpow_k]
          _ = Polynomial.C (k : K) * Δ.derivative *
                (Δ ^ k * (Polynomial.derivative^[k] (a ^ (i : ℕ)))) := by ring
      rw [hΔk, pow_succ]
      ring
    rw [hfinal_id]
    exact dvd_add (dvd_sub hmul_Δ hterm_k) hterm_M

end CompanionMatrixODE

end Smale5
