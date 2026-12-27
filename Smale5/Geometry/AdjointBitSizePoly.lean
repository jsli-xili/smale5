/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Geometry.AdjointConductorBridge
import Smale5.Parametrization.ParamCompleteness

/-! # Bit lengths in the adjoint construction

The bounds for the successive adjoint and parametrization steps give a uniform
polynomial bound in the dense input size for curves of degree at least three.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

open MvPolynomial Polynomial Matrix

private abbrev QbarP2 := AlgebraicNumbers
private abbrev QbarFunP2 := RatFunc AlgebraicNumbers

/-! ### 1. Elementary `Nat.size` Bounds -/

private lemma nat_size_le_self' (n : ℕ) : n.size ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    by_cases h : Nat.bit b k = 0
    · rw [h]; simp
    · rw [Nat.size_bit h]
      cases b
      · have hk : k ≠ 0 := by intro hk0; subst hk0; simp at h
        have : Nat.bit false k = 2 * k := by simp [Nat.bit]
        omega
      · have : Nat.bit true k = 2 * k + 1 := by simp [Nat.bit]
        omega

private lemma nat_factorial_le_pow' (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma nat_size_factorial_le' (n : ℕ) : n.factorial.size ≤ n * n + 1 := by
  refine le_trans (Nat.size_le_size (nat_factorial_le_pow' n)) ?_
  refine le_trans (nat_size_pow_le n n) ?_
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (nat_size_le_self' n)) 1

private lemma self_le_pow {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) : L ≤ L ^ k := by
  simpa using Nat.pow_le_pow_right hL hk

private lemma nat_size_max_le (a b : ℕ) : (max a b).size ≤ max a.size b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h]; exact le_max_left _ _

private lemma nat_size_max_one_le (a : ℕ) : (max 1 a).size ≤ a.size + 1 := by
  refine le_trans (nat_size_max_le 1 a) ?_
  have h1 : (1 : ℕ).size = 1 := by decide
  rw [h1]; omega

private lemma nat_size_denomFactorHeightBound_le (N H_C : ℕ) :
    (denomFactorHeightBound N H_C).size ≤
      2 * (2 * N + 1) + 4 * N * (4 * N + 2) + H_C.size + 3 := by
  unfold denomFactorHeightBound
  refine le_trans (nat_size_mul_le _ _) ?_
  refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_max_one_le H_C)) ?_
  have h1 : ((2 * N + 1) ^ 2).size ≤ 2 * (2 * N + 1) + 1 :=
    le_trans (nat_size_pow_le _ 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_size_le_self' _)) 1)
  have h2 : ((4 * N + 2) ^ (4 * N)).size ≤ 4 * N * (4 * N + 2) + 1 :=
    le_trans (nat_size_pow_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_le_self' _)) 1)
  omega

private lemma nat_size_denomFactorHeightBoundArb_le (N H : ℕ) :
    (denomFactorHeightBoundArb N H).size ≤
      16 * N ^ 2 + 13 * N + 2 * H.size + 8 := by
  unfold denomFactorHeightBoundArb
  refine le_trans (nat_size_denomFactorHeightBound_le N ((N + 1) * H ^ 2 + 1)) ?_
  have hinner : ((N + 1) * H ^ 2 + 1).size ≤ (N + 1) + 2 * H.size + 2 := by
    refine le_trans (nat_size_add_le _ 1) ?_
    have h1 : (1 : ℕ).size = 1 := by decide
    rw [h1]
    have hmul : ((N + 1) * H ^ 2).size ≤ (N + 1) + (2 * H.size + 1) :=
      le_trans (nat_size_mul_le _ _) (Nat.add_le_add (nat_size_le_self' _) (nat_size_pow_le H 2))
    omega
  nlinarith

/-! ### 2. Modular Stage-by-Stage Size Bounds -/

private lemma size_HP_le {N_k H_A L S : ℕ} (hL3 : 3 ≤ L) (hS1 : 1 ≤ S)
    (hNk : N_k ≤ L ^ 2) (hHA : H_A.size ≤ S) :
    (N_k.factorial * (max 1 H_A) ^ N_k).size ≤ 4 * (L ^ 4 * S) := by
  refine le_trans (nat_size_mul_le _ _) ?_
  have h1 : N_k.factorial.size ≤ N_k * N_k + 1 := nat_size_factorial_le' N_k
  have h2 : ((max 1 H_A) ^ N_k).size ≤ N_k * (H_A.size + 1) + 1 :=
    le_trans (nat_size_pow_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_max_one_le H_A)) 1)
  have hNk2 : N_k * N_k ≤ L ^ 4 := by
    calc N_k * N_k ≤ L ^ 2 * L ^ 2 := Nat.mul_le_mul hNk hNk
      _ = L ^ 4 := by ring
  have hNkS : N_k * (H_A.size + 1) ≤ 2 * (L ^ 2 * S) := by
    have : H_A.size + 1 ≤ 2 * S := by omega
    calc N_k * (H_A.size + 1) ≤ L ^ 2 * (2 * S) := Nat.mul_le_mul hNk this
      _ = 2 * (L ^ 2 * S) := by ring
  have hL2_L4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_L4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
  have hL4_S : L ^ 4 ≤ L ^ 4 * S := Nat.le_mul_of_pos_right _ hS1
  have h2L2 : 2 * (L ^ 2 * S) ≤ 2 * (L ^ 4 * S) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S hL2_L4)
  have h2_L4S : 2 ≤ L ^ 4 * S := by
    have : 2 ≤ L ^ 4 := by
      have : 3 ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hL3 4
      omega
    omega
  omega

private lemma size_HQ_le {N_Q HF k HP L S : ℕ} (hL3 : 3 ≤ L) (hS1 : 1 ≤ S)
    (hNQ : N_Q ≤ 2 * L ^ 2) (hk : k + 1 ≤ L) (hHF : HF.size ≤ L)
    (hHP : HP.size ≤ 4 * (L ^ 4 * S)) :
    ((N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)).size ≤ 21 * (L ^ 6 * S) := by
  refine le_trans (nat_size_pow_le _ _) ?_
  have hinner : (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))).size ≤
      N_Q + (max HF.size (2 * L + 2 * HP.size + 2) + 1) := by
    refine le_trans (nat_size_mul_le _ _) ?_
    refine Nat.add_le_add (nat_size_le_self' N_Q) ?_
    refine le_trans (nat_size_max_one_le _) ?_
    refine Nat.add_le_add_right (le_trans (nat_size_max_le _ _) ?_) 1
    apply max_le_max le_rfl
    refine le_trans (nat_size_mul_le _ _) ?_
    have h1 : ((k + 1) ^ 2).size ≤ 2 * L + 1 :=
      le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self' (k + 1); omega)
    have h2 : (HP ^ 2).size ≤ 2 * HP.size + 1 := nat_size_pow_le HP 2
    omega
  have hL_L4 : L ≤ L ^ 4 := self_le_pow (by omega) (by omega)
  have hL2_L4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL4_S : L ^ 4 ≤ L ^ 4 * S := Nat.le_mul_of_pos_right _ hS1
  have h3_L4 : 9 ≤ L ^ 4 := by
    have : 3 ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hL3 4
    omega
  have hmax : max HF.size (2 * L + 2 * HP.size + 2) ≤ 9 * (L ^ 4 * S) := by
    apply max_le
    · omega
    · have h2L : 2 * L + 2 ≤ L ^ 4 := by
        have hL3_ge : 27 ≤ L ^ 3 := by
          have : 3 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL3 3
          omega
        have hL4_eq : L ^ 4 = L ^ 3 * L := by ring
        nlinarith
      omega
  have hbase : (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))).size ≤ 10 * (L ^ 4 * S) := by
    have h2L2_1 : 2 * L ^ 2 + 1 ≤ L ^ 4 := by
      have hL2_ge : 9 ≤ L ^ 2 := by nlinarith
      have hL4_eq : L ^ 4 = L ^ 2 * L ^ 2 := by ring
      nlinarith
    omega
  have hprod : (N_Q - 1) * (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))).size ≤
      20 * (L ^ 6 * S) := by
    calc
      (N_Q - 1) * (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))).size
        ≤ (2 * L ^ 2) * (10 * (L ^ 4 * S)) := Nat.mul_le_mul (by omega) hbase
      _ = 20 * (L ^ 6 * S) := by ring
  have h1_L6 : 1 ≤ L ^ 6 * S := Nat.mul_pos (Nat.one_le_pow 6 L (by omega)) hS1
  omega

private lemma size_Hpsi_le {N_ψ m k HP HF L S : ℕ} (hL3 : 3 ≤ L) (hS1 : 1 ≤ S)
    (hNψ : N_ψ ≤ 10 * L ^ 4) (hm : m ≤ L) (hk : k + 1 ≤ L) (hHF : HF.size ≤ L)
    (hHP : HP.size ≤ 4 * (L ^ 4 * S)) :
    (N_ψ.factorial * (max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^ N_ψ).size ≤ 200 * (L ^ 9 * S) := by
  have hmat : (max (((k + 1) ^ 2 * HP) ^ m) HF).size ≤ 5 * (L ^ 5 * S) := by
    refine le_trans (nat_size_max_le _ _) ?_
    apply max_le
    · refine le_trans (nat_size_pow_le _ m) ?_
      have hinner : ((k + 1) ^ 2 * HP).size ≤ 4 * (L ^ 4 * S) + 2 * L + 1 := by
        refine le_trans (nat_size_mul_le _ _) ?_
        have h1 : ((k + 1) ^ 2).size ≤ 2 * L + 1 :=
          le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self' (k + 1); omega)
        omega
      have hmul : m * ((k + 1) ^ 2 * HP).size ≤ 4 * (L ^ 5 * S) + 2 * L ^ 2 + L := by
        calc
          m * ((k + 1) ^ 2 * HP).size ≤ L * (4 * (L ^ 4 * S) + 2 * L + 1) := Nat.mul_le_mul hm hinner
          _ = 4 * (L ^ 5 * S) + 2 * L ^ 2 + L := by ring
      have hL5_S : L ^ 5 ≤ L ^ 5 * S := Nat.le_mul_of_pos_right _ hS1
      have h2L2 : 2 * L ^ 2 + L + 1 ≤ L ^ 5 := by
        have hL3_ge : 27 ≤ L ^ 3 := by
          have : 3 ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hL3 3
          omega
        have hL5_eq : L ^ 5 = L ^ 3 * L ^ 2 := by ring
        have hL_L2 : L ≤ L ^ 2 := by nlinarith
        have h1_L2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
        nlinarith
      omega
    · have hL_L5 : L ≤ L ^ 5 := self_le_pow (by omega) (by omega)
      have hL5_S : L ^ 5 ≤ L ^ 5 * S := Nat.le_mul_of_pos_right _ hS1
      omega
  refine le_trans (nat_size_mul_le _ _) ?_
  have h1 : N_ψ.factorial.size ≤ N_ψ * N_ψ + 1 := nat_size_factorial_le' N_ψ
  have h2 : ((max 1 (max (((k + 1) ^ 2 * HP) ^ m) HF)) ^ N_ψ).size ≤
      N_ψ * ((max (((k + 1) ^ 2 * HP) ^ m) HF).size + 1) + 1 :=
    le_trans (nat_size_pow_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_max_one_le _)) 1)
  have hN2 : N_ψ * N_ψ ≤ 100 * L ^ 8 := by
    calc N_ψ * N_ψ ≤ (10 * L ^ 4) * (10 * L ^ 4) := Nat.mul_le_mul hNψ hNψ
      _ = 100 * L ^ 8 := by ring
  have h1_L5 : 1 ≤ L ^ 5 * S := Nat.mul_pos (Nat.one_le_pow 5 L (by omega)) hS1
  have hNmat : N_ψ * ((max (((k + 1) ^ 2 * HP) ^ m) HF).size + 1) ≤ 60 * (L ^ 9 * S) := by
    calc N_ψ * ((max (((k + 1) ^ 2 * HP) ^ m) HF).size + 1)
        ≤ (10 * L ^ 4) * (6 * (L ^ 5 * S)) := Nat.mul_le_mul hNψ (by omega)
      _ = 60 * (L ^ 9 * S) := by ring
  have hL8_L9 : L ^ 8 ≤ L ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
  have hL9_S : L ^ 9 ≤ L ^ 9 * S := Nat.le_mul_of_pos_right _ hS1
  have h2_L9S : 2 ≤ L ^ 9 * S := by
    have : 2 ≤ L ^ 9 := by
      have : 3 ^ 9 ≤ L ^ 9 := Nat.pow_le_pow_left hL3 9
      omega
    omega
  omega

private lemma size_Hprime_le {m H_ψ H_Q L S : ℕ} (hL3 : 3 ≤ L) (hS1 : 1 ≤ S)
    (hm : m ≤ L) (hHψ : H_ψ.size ≤ 200 * (L ^ 9 * S)) (hHQ : H_Q.size ≤ 21 * (L ^ 6 * S)) :
    ((2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) *
      ((m + 1) ^ 3 * H_ψ * (9 * (72 * H_Q * (5 * H_Q + 1) ^ 2)) ^ m)).size ≤ 400 * (L ^ 9 * S) := by
  have hHproj : (72 * H_Q * (5 * H_Q + 1) ^ 2).size ≤ 70 * (L ^ 6 * S) := by
    refine le_trans (nat_size_mul_le _ _) ?_
    refine le_trans (Nat.add_le_add (nat_size_mul_le 72 H_Q) (nat_size_pow_le _ 2)) ?_
    have h72 : (72 : ℕ).size = 7 := by decide
    have h5 : (5 : ℕ).size = 3 := by decide
    have h1 : (1 : ℕ).size = 1 := by decide
    have h5HQ : (5 * H_Q + 1).size ≤ H_Q.size + 5 := by
      refine le_trans (nat_size_add_le _ 1) ?_
      rw [h1]
      have hmul := nat_size_mul_le 5 H_Q; rw [h5] at hmul; omega
    have h20_L6 : 20 ≤ L ^ 6 * S := by
      have : 3 ^ 6 ≤ L ^ 6 := Nat.pow_le_pow_left hL3 6
      have hS := Nat.le_mul_of_pos_right (L ^ 6) hS1
      omega
    omega
  have hHpull : ((m + 1) ^ 3 * H_ψ * (9 * (72 * H_Q * (5 * H_Q + 1) ^ 2)) ^ m).size ≤
      300 * (L ^ 9 * S) := by
    refine le_trans (nat_size_mul_le _ _) ?_
    refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_pow_le _ m)) ?_
    have hm3 : ((m + 1) ^ 3).size ≤ 3 * (m + 1) + 1 :=
      le_trans (nat_size_pow_le _ 3) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (nat_size_le_self' _)) 1)
    have h9 : (9 : ℕ).size = 4 := by decide
    have h9p : (9 * (72 * H_Q * (5 * H_Q + 1) ^ 2)).size ≤ 75 * (L ^ 6 * S) := by
      have hmul := nat_size_mul_le 9 (72 * H_Q * (5 * H_Q + 1) ^ 2)
      rw [h9] at hmul
      have h1_L6 : 1 ≤ L ^ 6 * S := Nat.mul_pos (Nat.one_le_pow 6 L (by omega)) hS1
      omega
    have hm_proj : m * (9 * (72 * H_Q * (5 * H_Q + 1) ^ 2)).size ≤ 75 * (L ^ 7 * S) := by
      calc m * (9 * (72 * H_Q * (5 * H_Q + 1) ^ 2)).size
          ≤ L * (75 * (L ^ 6 * S)) := Nat.mul_le_mul hm h9p
        _ = 75 * (L ^ 7 * S) := by ring
    have hL7_L9 : L ^ 7 * S ≤ L ^ 9 * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
    have hL_L9 : L ≤ L ^ 9 * S :=
      le_trans (self_le_pow (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
    have h1_L9 : 1 ≤ L ^ 9 * S := Nat.mul_pos (Nat.one_le_pow 9 L (by omega)) hS1
    omega
  refine le_trans (nat_size_mul_le _ _) ?_
  refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) hHpull) ?_
  have h1 : ((2 * m + 1) ^ 2).size ≤ 2 * (2 * m + 1) + 1 :=
    le_trans (nat_size_pow_le _ 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (nat_size_le_self' _)) 1)
  have h2 : ((4 * m + 2) ^ (4 * m)).size ≤ 4 * m * (4 * m + 2) + 1 :=
    le_trans (nat_size_pow_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_le_self' _)) 1)
  have h4m : 4 * m * (4 * m + 2) ≤ 24 * L ^ 2 := by nlinarith
  have hL2_L9 : L ^ 2 ≤ L ^ 9 * S :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
  have hL_L9 : L ≤ L ^ 9 * S :=
    le_trans (self_le_pow (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
  have h1_L9 : 1 ≤ L ^ 9 * S := Nat.mul_pos (Nat.one_le_pow 9 L (by omega)) hS1
  omega

/-! ### 3. Polynomial bit bounds for adjoint forms -/

/-- Uniform multiplicative constant for the degree-`(e_A + 10)` polynomial bit-size bound of the
adjoint parametrization. -/
def adjointPolyConst (C_A : ℕ) : ℕ :=
  2000000 * max 1 C_A

/-- **Polynomial bit bounds for adjoint forms**:
For `3 ≤ d`, `1 ≤ m ≤ d`, `d ≤ L`, `HF.size ≤ L`, and `H_A.size ≤ C_A * L ^ e_A`
(for any constants `C_A, e_A`), the full bit-size bound `canonicalParamBitSizeBoundArb N' H'`
output by `effective_adjoint_matrix_to_canonicalParam` at `k = d - 1` satisfies
`canonicalParamBitSizeBoundArb N' H' ≤ adjointPolyConst C_A * L ^ (e_A + 10)` for all
`N' ≤ 2 * m`. -/
theorem canonicalParamBitSizeBoundArb_adjoint_le
    {d m HF H_A N' L C_A e_A : ℕ}
    (hd3 : 3 ≤ d) (_hm : 1 ≤ m) (hmd : m ≤ d) (hdL : d ≤ L)
    (hHF_size : HF.size ≤ L) (hHA_size : H_A.size ≤ C_A * L ^ e_A)
    (hN' : N' ≤ 2 * m) :
    let k : ℕ := d - 1
    let N_k : ℕ := (ternMonoms k).card
    let HP : ℕ := N_k.factorial * (max 1 H_A) ^ N_k
    let N_Q : ℕ := 6 + (2 * k - d + 1) ^ 2
    let H_Q : ℕ := (N_Q * max 1 (max HF ((k + 1) ^ 2 * HP ^ 2))) ^ (N_Q - 1)
    let N_ψ : ℕ := 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card
    let H_mat_ψ : ℕ := max (((k + 1) ^ 2 * HP) ^ m) HF
    let H_ψ : ℕ := N_ψ.factorial * (max 1 H_mat_ψ) ^ N_ψ
    let P_cas : ℕ := (5 * H_Q + 1) ^ 2
    let H_proj : ℕ := 72 * H_Q * P_cas
    let H_pull : ℕ := (m + 1) ^ 3 * H_ψ * (9 * H_proj) ^ m
    let H' : ℕ := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H_pull
    canonicalParamBitSizeBoundArb N' H' ≤ adjointPolyConst C_A * L ^ (e_A + 10) := by
  extract_lets k N_k HP N_Q H_Q N_ψ H_mat_ψ H_ψ P_cas H_proj H_pull H'
  have hL3 : 3 ≤ L := by omega
  have hCA1 : 1 ≤ max 1 C_A := le_max_left 1 C_A
  set S : ℕ := max 1 C_A * L ^ e_A
  have hS1 : 1 ≤ S := Nat.mul_pos hCA1 (Nat.one_le_pow e_A L (by omega))
  have hHA_S : H_A.size ≤ S :=
    le_trans hHA_size (Nat.mul_le_mul_right _ (le_max_right 1 C_A))
  have hk_add : d - 1 + 1 = d := by omega
  have hNk_le : N_k ≤ L ^ 2 := by
    refine le_trans (card_ternMonoms_le (d - 1)) ?_
    rw [hk_add]; exact Nat.pow_le_pow_left hdL 2
  have hHP : HP.size ≤ 4 * (L ^ 4 * S) :=
    size_HP_le hL3 hS1 hNk_le hHA_S
  have hNQ_le : N_Q ≤ 2 * L ^ 2 := by
    have hsub : 2 * k - d + 1 = d - 1 := by omega
    change 6 + (2 * k - d + 1) ^ 2 ≤ 2 * L ^ 2
    rw [hsub]
    have : (d - 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hHQ : H_Q.size ≤ 21 * (L ^ 6 * S) :=
    size_HQ_le hL3 hS1 hNQ_le (by omega) hHF_size hHP
  have hNψ_le : N_ψ ≤ 10 * L ^ 4 := by
    have h1 : (ternMonoms m).card ≤ (m + 1) ^ 2 := card_ternMonoms_le m
    have h2 : (ternMonoms (k * m + 1 - d)).card ≤ (k * m + 1 - d + 1) ^ 2 :=
      card_ternMonoms_le _
    have hkm : k * m + 1 - d + 1 ≤ L ^ 2 := by
      have hkm1 : k * m ≤ k * d := Nat.mul_le_mul_left _ hmd
      have hdd1 : k * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      have hdd2 : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
      have hd2 : d * d ≤ L ^ 2 := by nlinarith
      omega
    have h1' : (m + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have h2' : (k * m + 1 - d + 1) ^ 2 ≤ L ^ 4 := by
      calc (k * m + 1 - d + 1) ^ 2 ≤ (L ^ 2) ^ 2 := Nat.pow_le_pow_left hkm 2
        _ = L ^ 4 := by ring
    have hL2_L4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    change 3 * (ternMonoms m).card + 2 * (ternMonoms (k * m + 1 - d)).card ≤ 10 * L ^ 4
    nlinarith
  have hHψ : H_ψ.size ≤ 200 * (L ^ 9 * S) :=
    size_Hpsi_le hL3 hS1 hNψ_le (by omega) (by omega) hHF_size hHP
  have hH' : H'.size ≤ 400 * (L ^ 9 * S) :=
    size_Hprime_le hL3 hS1 (by omega) hHψ hHQ
  -- Collapse `canonicalParamBitSizeBoundArb N' H'`.
  have hfin : ∀ H_val : ℕ, H_val.size ≤ 400 * (L ^ 9 * S) →
      canonicalParamBitSizeBoundArb N' H_val ≤ adjointPolyConst C_A * L ^ (e_A + 10) := by
    intro H_val hHv
    unfold canonicalParamBitSizeBoundArb adjointPolyConst
    have hden : (denomFactorHeightBoundArb N' H_val).size ≤ 1000 * (L ^ 9 * S) := by
      refine le_trans (nat_size_denomFactorHeightBoundArb_le N' H_val) ?_
      have hN'L : N' ≤ 2 * L := by omega
      have hN'2 : N' ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have hL2_L9 : L ^ 2 ≤ L ^ 9 * S :=
        le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
      have hL_L9 : L ≤ L ^ 9 * S :=
        le_trans (self_le_pow (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
      have h1_L9 : 1 ≤ L ^ 9 * S := Nat.mul_pos (Nat.one_le_pow 9 L (by omega)) hS1
      omega
    have hN'L : N' ≤ 2 * L := by omega
    have hprod : (7 * N' + 4) * (denomFactorHeightBoundArb N' H_val).size ≤ 18000 * (L ^ 10 * S) := by
      calc (7 * N' + 4) * (denomFactorHeightBoundArb N' H_val).size
          ≤ (18 * L) * (1000 * (L ^ 9 * S)) := Nat.mul_le_mul (by omega) hden
        _ = 18000 * (L ^ 10 * S) := by ring
    have hL9_L10 : L ^ 9 * S ≤ L ^ 10 * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
    have hL_L10 : L ≤ L ^ 10 * S :=
      le_trans (self_le_pow (by omega) (by omega)) (Nat.le_mul_of_pos_right _ hS1)
    have h1_L10 : 1 ≤ L ^ 10 * S := Nat.mul_pos (Nat.one_le_pow 10 L (by omega)) hS1
    have hpow_eq : 2000000 * max 1 C_A * L ^ (e_A + 10) = 2000000 * (L ^ 10 * S) := by
      dsimp only [S]
      rw [pow_add]
      ring
    rw [hpow_eq]
    omega
  exact hfin _ hH'

/-! ### 4. Bounds in the form required by `NonhyperbolicParamHyp` -/

private lemma totalDegree_le_encodeDense_length' (f : IntBivPoly) :
    f.totalDegree ≤ (encodeDense f).length := by
  have h1 : denseSize f ≤ (encodeDense f).length := denseSize_le_encodeDense_length f
  have h2 : f.totalDegree ≤ (f.totalDegree + 1) * (f.totalDegree + 2) / 2 := by
    have hmul : 2 * f.totalDegree ≤ (f.totalDegree + 1) * (f.totalDegree + 2) := by nlinarith
    omega
  have h3 : (Finset.range (f.totalDegree + 1)).sum (fun k => k + 1) ≤ denseSize f := by
    unfold denseSize
    refine Finset.sum_le_sum fun k _ => ?_
    calc k + 1 = ∑ _i ∈ Finset.range (k + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size) :=
        Finset.sum_le_sum fun i _ => by omega
  have hsum_eq : ∀ d : ℕ, (Finset.range (d + 1)).sum (fun k => k + 1) = (d + 1) * (d + 2) / 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (d + 1) * (d + 2) / 2 + (d + 2) = ((d + 1) * (d + 2) + 2 * (d + 2)) / 2 := by omega
      rw [hmul]
      congr 1; ring
  rw [hsum_eq] at h3
  omega

/-- **`NonhyperbolicParamHyp`-Format Conductor + Basepoints Bridge (`d ≥ 3`)**:
Upgrades `conductor_plus_basepoints_to_canonicalParam` with the uniform polynomial bit-size
collapse: whenever `H_cond.size` and `H_base.size` are bounded by `C_A * (|encodeDense g| + 1) ^ e_A`,
unconditionally produces `cp : CanonicalParam g` satisfying
`cp.bitSize ≤ adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10)` and full
nonsingular integer-point surjectivity. -/
theorem conductor_plus_basepoints_to_poly_canonicalParam
    {g : IntBivPoly} {d m M_cond M_base H_cond H_base C_A e_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {x₀ y₀ : ℤ} (hg0 : evalInt g x₀ y₀ = 0)
    {A B C D_adj : Polynomial QbarP2}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_adj_ne : D_adj ≠ 0)
    (htrans : Transcendental QbarP2 (algebraMap (Polynomial QbarP2) QbarFunP2 A /
        algebraMap (Polynomial QbarP2) QbarFunP2 C) ∨
      Transcendental QbarP2 (algebraMap (Polynomial QbarP2) QbarFunP2 B /
        algebraMap (Polynomial QbarP2) QbarFunP2 C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP2) QbarFunP2 A / algebraMap (Polynomial QbarP2) QbarFunP2 C,
        algebraMap (Polynomial QbarP2) QbarFunP2 B / algebraMap (Polynomial QbarP2) QbarFunP2 C]
      (toAlgClosure g) = 0)
    {t₀ : QbarP2}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarP2))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarP2))
    (hD_adj_t₀ : D_adj.eval t₀ ≠ 0)
    (A_cond : Matrix (Fin M_cond) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_cond_bound : ∀ i j, (A_cond i j).natAbs ≤ H_cond)
    (hH_cond_size : H_cond.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (hcond_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_cond *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D_adj ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarP2)))
    (A_base : Matrix (Fin M_base) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_base_bound : ∀ i j, (A_base i j).natAbs ≤ H_base)
    (hH_base_size : H_base.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (S : Finset QbarP2)
    (hS_t₀ : t₀ ∉ S)
    (hS_avoid : ∀ r ∈ S, D_adj.eval r ≠ 0)
    (hbase_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_base *ᵥ vecOfTernPoly (d - 1) P = 0 →
      ∀ r ∈ S, Polynomial.X - Polynomial.C r ∣
        MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarP2)))
    (hdeg_sum : (d - 1) * m ≤ D_adj.natDegree + S.card + 2)
    (hdim : 3 + M_base ≤
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (A_cond.map (Int.castRingHom ℚ))))) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10) ∧
      ∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v' := by
  obtain ⟨N', cp, _, hN'_le, hbit, hsurj⟩ :=
    conductor_plus_basepoints_to_canonicalParam
      hg hdegX hdegY hnh hd hd3 (le_refl (maxCoeff2 g)) hm hg0
      hA_deg hB_deg hC_deg hC_ne hD_adj_ne htrans hon
      hC_t₀ hx₀ hy₀ hD_adj_t₀
      A_cond hA_cond_bound hcond_dvd
      A_base hA_base_bound S hS_t₀ hS_avoid hbase_dvd hdeg_sum hdim
  have hdL : d ≤ (encodeDense g).length + 1 := by
    have := totalDegree_le_encodeDense_length' g
    omega
  have hHF_size : (maxCoeff2 g).size ≤ (encodeDense g).length + 1 := by
    have := maxCoeff2_size_le_encodeDense_length g
    omega
  have hHA_size : (max H_cond H_base).size ≤ C_A * ((encodeDense g).length + 1) ^ e_A := by
    refine le_trans (nat_size_max_le H_cond H_base) ?_
    exact max_le hH_cond_size hH_base_size
  have hcollapse := canonicalParamBitSizeBoundArb_adjoint_le
    (d := d) (m := m) (HF := maxCoeff2 g) (H_A := max H_cond H_base) (N' := N')
    (L := (encodeDense g).length + 1) (C_A := C_A) (e_A := e_A)
    hd3 hm hmd hdL hHF_size hHA_size hN'_le
  exact ⟨cp, le_trans hbit hcollapse, hsurj⟩

end Smale5
