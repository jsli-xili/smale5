/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Bit lengths in the real quadratic case

The bounds cover the coefficients, congruence data and form representations used in the
Pell and Lagarias certificates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

private lemma nat_size_add_le' (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ, mul_two]
  omega

private lemma nat_size_mul_le' (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

private lemma nat_size_pow_le' (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (nat_size_mul_le' _ _) ?_
    have : (k + 1) * a.size + 1 = k * a.size + 1 + a.size := by ring
    omega

private lemma nat_size_le_self' (n : ℕ) : n.size ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

private lemma nat_log2_le_size' (n : ℕ) : Nat.log 2 n ≤ n.size := by
  by_cases hn : n = 0
  · simp [hn]
  · exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.pow_log_le_self 2 hn) (Nat.lt_size_self n)))

private lemma nat_pow_chain {N : ℕ} (hN2 : 2 ≤ N) :
    N ≤ N ^ 2 ∧ N ^ 2 ≤ N ^ 3 ∧ N ^ 3 ≤ N ^ 4 ∧
    4 ≤ N ^ 2 ∧ 8 ≤ N ^ 3 ∧ 16 ≤ N ^ 4 := by
  have h1 : N ≤ N ^ 2 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 2))
  have h2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 4 ≤ N ^ 2 := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2)
  have h5 : 8 ≤ N ^ 3 := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3)
  have h6 : 16 ≤ N ^ 4 := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hN2 4)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma max_size_le_of_le {x y B : ℕ} (hx : x.size ≤ B) (hy : y.size ≤ B) :
    (max x y).size ≤ B := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

private lemma orbitMaxAbs_raw_size_le {D M : ℤ} {N : ℕ} (hD : 0 < D) (hN2 : 2 ≤ N)
    (hD_sz : D.natAbs.size ≤ N) (hM2_size : (max M 2).toNat.size ≤ 2 * N ^ 2 + 2) :
    (1000000 * (D + 2) ^ 6 * (max M 2 + 2) ^ 12 + 1000 : ℤ).natAbs.size ≤ 32 * N ^ 2 + 90 := by
  have ⟨hN_2, _, _, h4_N2, _, _⟩ := nat_pow_chain hN2
  have hD_cast : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (le_of_lt hD)
  have hM2_nn : (0 : ℤ) ≤ max M 2 := le_trans (by norm_num : (0 : ℤ) ≤ 2) (le_max_right M 2)
  have hM2_cast : ((max M 2).toNat : ℤ) = max M 2 := Int.toNat_of_nonneg hM2_nn
  have heq : (1000000 * (D + 2) ^ 6 * (max M 2 + 2) ^ 12 + 1000 : ℤ) =
      ((1000000 * (D.natAbs + 2) ^ 6 * ((max M 2).toNat + 2) ^ 12 + 1000 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hD_cast, hM2_cast]
  rw [heq, Int.natAbs_natCast]
  refine le_trans (nat_size_add_le' _ 1000) ?_
  have h1000 : (1000 : ℕ).size ≤ 10 := by rw [Nat.size_le]; norm_num
  have h1m : (1000000 : ℕ).size ≤ 20 := by rw [Nat.size_le]; norm_num
  have h2s : (2 : ℕ).size ≤ 2 := by rw [Nat.size_le]; norm_num
  have hD2 : (D.natAbs + 2).size ≤ N + 2 := by
    have h1 := nat_size_add_le' D.natAbs 2
    have hm : max D.natAbs.size (2 : ℕ).size ≤ N + 1 := max_le (by linarith) (by linarith)
    linarith
  have hM2 : ((max M 2).toNat + 2).size ≤ 2 * N ^ 2 + 4 := by
    have h1 := nat_size_add_le' (max M 2).toNat 2
    have hm : max (max M 2).toNat.size (2 : ℕ).size ≤ 2 * N ^ 2 + 3 := max_le (by linarith) (by linarith)
    linarith
  have hD6 : ((D.natAbs + 2) ^ 6).size ≤ 6 * (D.natAbs + 2).size + 1 := nat_size_pow_le' _ 6
  have hM12 : (((max M 2).toNat + 2) ^ 12).size ≤ 12 * ((max M 2).toNat + 2).size + 1 := nat_size_pow_le' _ 12
  have hP_sz : (1000000 * (D.natAbs + 2) ^ 6 * ((max M 2).toNat + 2) ^ 12).size ≤
      (1000000 : ℕ).size + ((D.natAbs + 2) ^ 6).size + (((max M 2).toNat + 2) ^ 12).size :=
    le_trans (nat_size_mul_le' (1000000 * (D.natAbs + 2) ^ 6) (((max M 2).toNat + 2) ^ 12))
      (Nat.add_le_add_right (nat_size_mul_le' 1000000 ((D.natAbs + 2) ^ 6)) _)
  have hP_le : (1000000 * (D.natAbs + 2) ^ 6 * ((max M 2).toNat + 2) ^ 12).size ≤ 32 * N ^ 2 + 85 := by
    linarith
  have hmax : max (1000000 * (D.natAbs + 2) ^ 6 * ((max M 2).toNat + 2) ^ 12).size (1000 : ℕ).size ≤
      32 * N ^ 2 + 85 := max_le hP_le (by linarith)
  linarith

private lemma lagarias_tail_size_le {D M a b lam : ℤ} {N : ℕ} (hD : 0 < D) (hN2 : 2 ≤ N)
    (hD_sz : D.natAbs.size ≤ N) (hM2_size : (max M 2).toNat.size ≤ 2 * N ^ 2 + 2)
    (ha_le : a.natAbs ≤ M.natAbs) (hb_le : b.natAbs ≤ M.natAbs)
    (_hM : 0 < M) (hlam_sz : lam.natAbs.size ≤ N) :
    (8 * (2 * |lam| + 4 * D + max M 2 + 6) ^ 3 + |lam| * max M 2 + |a| + |b| + 20 : ℤ).natAbs.size ≤
      16 * N ^ 2 + 50 := by
  have ⟨hN_2, _, _, h4_N2, _, _⟩ := nat_pow_chain hN2
  have hD_cast : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (le_of_lt hD)
  have hM2_nn : (0 : ℤ) ≤ max M 2 := le_trans (by norm_num : (0 : ℤ) ≤ 2) (le_max_right M 2)
  have hM2_cast : ((max M 2).toNat : ℤ) = max M 2 := Int.toNat_of_nonneg hM2_nn
  generalize hT_def : 2 * lam.natAbs + 4 * D.natAbs + (max M 2).toNat + 6 = T
  have hT_cast : (T : ℤ) = 2 * |lam| + 4 * D + max M 2 + 6 := by
    rw [← hT_def]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hD_cast, hM2_cast, Int.natCast_natAbs]
  have heq : (8 * (2 * |lam| + 4 * D + max M 2 + 6) ^ 3 + |lam| * max M 2 + |a| + |b| + 20 : ℤ) =
      ((8 * T ^ 3 + lam.natAbs * (max M 2).toNat + a.natAbs + b.natAbs + 20 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hT_cast, hM2_cast, Int.natCast_natAbs]
  rw [heq, Int.natAbs_natCast]
  have hT_sz : T.size ≤ 2 * N ^ 2 + 12 := by
    have hT_le : T ≤ 4 * ((lam.natAbs + D.natAbs) + ((max M 2).toNat + 2)) := by omega
    refine le_trans (Nat.size_le_size hT_le) (le_trans (nat_size_mul_le' _ _) ?_)
    have h4 : (4 : ℕ).size ≤ 3 := by rw [Nat.size_le]; norm_num
    have h1 := nat_size_add_le' (lam.natAbs + D.natAbs) ((max M 2).toNat + 2)
    have h2 := nat_size_add_le' lam.natAbs D.natAbs
    have h3 := nat_size_add_le' (max M 2).toNat 2
    have h2s : (2 : ℕ).size ≤ 2 := by rw [Nat.size_le]; norm_num
    have hm2 : max lam.natAbs.size D.natAbs.size ≤ N := max_le hlam_sz hD_sz
    have hm3 : max (max M 2).toNat.size (2 : ℕ).size ≤ 2 * N ^ 2 + 2 := max_le hM2_size (by linarith)
    have hm1 : max (lam.natAbs + D.natAbs).size ((max M 2).toNat + 2).size ≤ 2 * N ^ 2 + 3 :=
      max_le (by linarith) (by linarith)
    linarith
  have hle2 : 8 * T ^ 3 + lam.natAbs * (max M 2).toNat + a.natAbs + b.natAbs + 20 ≤ 16 * T ^ 3 + 20 := by
    have hM_le_M2 : M.natAbs ≤ (max M 2).toNat := by omega
    have hlamT : lam.natAbs ≤ T := by omega
    have hMT : (max M 2).toNat ≤ T := by omega
    have haT : a.natAbs ≤ T := by omega
    have hbT : b.natAbs ≤ T := by omega
    have hprod : lam.natAbs * (max M 2).toNat ≤ T * T := Nat.mul_le_mul hlamT hMT
    have hT1 : 1 ≤ T := by omega
    have hT2 : T * T ≤ T ^ 3 := by
      have : T ^ 3 = T * (T * T) := by ring
      rw [this]; exact Nat.le_mul_of_pos_left _ hT1
    have hT_le3 : T ≤ T ^ 3 := le_trans (by simp) (Nat.pow_le_pow_right hT1 (by norm_num : 1 ≤ 3))
    linarith
  refine le_trans (Nat.size_le_size hle2) (le_trans (nat_size_add_le' (16 * T ^ 3) 20) ?_)
  have h20 : (20 : ℕ).size ≤ 5 := by rw [Nat.size_le]; norm_num
  have h16 : (16 : ℕ).size ≤ 5 := by rw [Nat.size_le]; norm_num
  have hmul : (16 * T ^ 3).size ≤ (16 : ℕ).size + (3 * T.size + 1) :=
    le_trans (nat_size_mul_le' 16 (T ^ 3)) (Nat.add_le_add_left (nat_size_pow_le' T 3) _)
  have hmax : max (16 * T ^ 3).size (20 : ℕ).size ≤ 16 * N ^ 2 + 49 := max_le (by linarith) (by linarith)
  linarith

lemma lagarias_dag_poly_bounds_raw {D M a b lam : ℤ} {N dagLen maxW : ℕ}
    (hD : 0 < D) (hM : 0 < M) (hN2 : 2 ≤ N)
    (hD_sz : D.natAbs.size ≤ N) (hM_sz : M.natAbs.size ≤ 2 * N ^ 2)
    (ha_le : a.natAbs ≤ M.natAbs) (hb_le : b.natAbs ≤ M.natAbs)
    (hlam_sz : lam.natAbs.size ≤ N)
    (hdag_len : dagLen ≤
      2 * (2 * Nat.log 2 D.toNat + 11) * (8 * Nat.log 2 (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16) + 20) +
      2 * Nat.log 2 ((max M 2).toNat ^ 2) + 2 * Nat.log 2 lam.natAbs + 20)
    (hdag_w : maxW ≤
      (max (1000000 * (D + 2) ^ 6 * (max M 2 + 2) ^ 12 + 1000)
        (8 * (2 * |lam| + 4 * D + max M 2 + 6) ^ 3 + |lam| * max M 2 + |a| + |b| + 20)).natAbs.size + 6) :
    dagLen ≤ 4000 * N ^ 3 ∧ maxW ≤ 64 * N ^ 4 := by
  have ⟨hN_2, hN2_3, hN3_4, h4_N2, h8_N3, h16_N4⟩ := nat_pow_chain hN2
  have hM2_size : (max M 2).toNat.size ≤ 2 * N ^ 2 + 2 := by
    have hle : (max M 2).toNat ≤ M.natAbs + 2 := by omega
    refine le_trans (Nat.size_le_size hle) (le_trans (nat_size_add_le' _ _) ?_)
    have : (2 : ℕ).size ≤ 2 := by rw [Nat.size_le]; norm_num
    have hm : max M.natAbs.size (2 : ℕ).size ≤ 2 * N ^ 2 + 1 := max_le (by linarith) (by linarith)
    linarith
  have hD_toNat_size : D.toNat.size ≤ N := by
    have : D.toNat = D.natAbs := by omega
    rw [this]; exact hD_sz
  constructor
  · refine le_trans hdag_len ?_
    have hlogD : Nat.log 2 D.toNat ≤ N := le_trans (nat_log2_le_size' _) hD_toNat_size
    have hlogM2 : Nat.log 2 ((max M 2).toNat ^ 2) ≤ 4 * N ^ 2 + 5 := by
      refine le_trans (nat_log2_le_size' _) (le_trans (nat_size_pow_le' _ 2) ?_); linarith
    have hlogLam : Nat.log 2 lam.natAbs ≤ N := le_trans (nat_log2_le_size' _) hlam_sz
    have hstep : 8 * Nat.log 2 (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16) + 20 ≤ 180 * N ^ 2 + 284 := by
      have hsz : (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16).size ≤ 22 * N ^ 2 + 33 := by
        refine le_trans (nat_size_add_le' _ 16) ?_
        have h16 : (16 : ℕ).size ≤ 5 := by rw [Nat.size_le]; norm_num
        have h16000 : (16000 : ℕ).size ≤ 14 := by rw [Nat.size_le]; norm_num
        have hmul : (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8).size ≤
            (16000 : ℕ).size + (D.toNat ^ 6).size + (8 * (max M 2).toNat.size + 1) :=
          le_trans (nat_size_mul_le' (16000 * D.toNat ^ 6) ((max M 2).toNat ^ 8))
            (Nat.add_le_add (nat_size_mul_le' 16000 (D.toNat ^ 6)) (nat_size_pow_le' (max M 2).toNat 8))
        have hD6 := nat_size_pow_le' D.toNat 6
        have hmax : max (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8).size (16 : ℕ).size ≤ 22 * N ^ 2 + 32 :=
          max_le (by linarith) (by linarith)
        linarith
      have hlog := le_trans (nat_log2_le_size' _) hsz
      linarith
    have hprod : (2 * Nat.log 2 D.toNat + 11) * (8 * Nat.log 2 (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16) + 20) ≤
        (2 * N + 11) * (180 * N ^ 2 + 284) := Nat.mul_le_mul (by linarith) hstep
    have hexp : (2 * N + 11) * (180 * N ^ 2 + 284) = 360 * N ^ 3 + 1980 * N ^ 2 + 568 * N + 3124 := by ring
    have hassoc : 2 * (2 * Nat.log 2 D.toNat + 11) * (8 * Nat.log 2 (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16) + 20) =
        2 * ((2 * Nat.log 2 D.toNat + 11) * (8 * Nat.log 2 (16000 * D.toNat ^ 6 * (max M 2).toNat ^ 8 + 16) + 20)) := by ring
    have h2N2 : 2 * N ^ 2 ≤ N ^ 3 := by
      have : N ^ 3 = N * N ^ 2 := by ring
      rw [this]; exact Nat.mul_le_mul_right (N ^ 2) hN2
    have h4N : 4 * N ≤ N ^ 3 := by
      have : N ^ 3 = N ^ 2 * N := by ring
      rw [this]; exact Nat.mul_le_mul_right N h4_N2
    linarith
  · refine le_trans hdag_w ?_
    have hmax1 := orbitMaxAbs_raw_size_le hD hN2 hD_sz hM2_size
    have hmax2 := lagarias_tail_size_le hD hN2 hD_sz hM2_size ha_le hb_le hM hlam_sz
    have hboth : (max (1000000 * (D + 2) ^ 6 * (max M 2 + 2) ^ 12 + 1000)
        (8 * (2 * |lam| + 4 * D + max M 2 + 6) ^ 3 + |lam| * max M 2 + |a| + |b| + 20)).natAbs.size ≤
        32 * N ^ 2 + 90 := by
      rcases le_total (1000000 * (D + 2) ^ 6 * (max M 2 + 2) ^ 12 + 1000 : ℤ)
          (8 * (2 * |lam| + 4 * D + max M 2 + 6) ^ 3 + |lam| * max M 2 + |a| + |b| + 20) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    linarith

private lemma l1_subst_size_le_nat {degA mcA l1A l1P N : ℕ} {M a b : ℤ}
    (hN2 : 2 ≤ N) (hdegA : degA ≤ N) (hmcA : mcA.size ≤ N)
    (hl1A : l1A ≤ (degA + 1) ^ 2 * mcA)
    (hM_size : M.natAbs.size ≤ 2 * N ^ 2)
    (ha_le : a.natAbs ≤ M.natAbs) (hb_le : b.natAbs ≤ M.natAbs)
    (hl1P : l1P ≤ l1A * (max 1 (M.natAbs + a.natAbs + b.natAbs)) ^ degA) :
    l1P.size ≤ 7 * N ^ 3 := by
  have ⟨hN_2, hN2_3, _, h4_N2, h8_N3, _⟩ := nat_pow_chain hN2
  refine le_trans (Nat.size_le_size hl1P) (le_trans (nat_size_mul_le' _ _) ?_)
  have hAl1 : l1A.size ≤ 3 * N + 3 := by
    refine le_trans (Nat.size_le_size hl1A) (le_trans (nat_size_mul_le' _ _) ?_)
    have hsq : ((degA + 1) ^ 2).size ≤ 2 * (degA + 1).size + 1 := nat_size_pow_le' _ 2
    have hdeg : (degA + 1).size ≤ degA + 1 := nat_size_le_self' _
    linarith
  have hbase : (max 1 (M.natAbs + a.natAbs + b.natAbs)).size ≤ 3 * N ^ 2 := by
    have hle : max 1 (M.natAbs + a.natAbs + b.natAbs) ≤ 3 * M.natAbs + 1 := by omega
    refine le_trans (Nat.size_le_size hle) (le_trans (nat_size_add_le' _ _) ?_)
    have h1 : (1 : ℕ).size ≤ 1 := by rw [Nat.size_le]; norm_num
    have h3 : (3 : ℕ).size ≤ 2 := by rw [Nat.size_le]; norm_num
    have hmul := nat_size_mul_le' 3 M.natAbs
    have hmax : max (3 * M.natAbs).size (1 : ℕ).size ≤ 2 * N ^ 2 + 2 := max_le (by linarith) (by linarith)
    linarith
  have hpow : (max 1 (M.natAbs + a.natAbs + b.natAbs) ^ degA).size ≤ degA * (3 * N ^ 2) + 1 :=
    le_trans (nat_size_pow_le' _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbase) 1)
  have hmul : degA * (3 * N ^ 2) ≤ N * (3 * N ^ 2) := Nat.mul_le_mul_right _ hdegA
  have hN3 : N * (3 * N ^ 2) = 3 * N ^ 3 := by ring
  linarith

private lemma f_subst_size_le_nat {degf mcf l1f l1P l1Q l1F mcF N : ℕ}
    (hN2 : 2 ≤ N) (hdegf : degf ≤ N) (hmcf : mcf.size ≤ N)
    (hl1f : l1f ≤ (degf + 1) ^ 2 * mcf) (hmcF : mcF ≤ l1F)
    (hPl1 : l1P.size ≤ 7 * N ^ 3) (hQl1 : l1Q.size ≤ 7 * N ^ 3)
    (hl1F : l1F ≤ l1f * (max 1 (max l1P l1Q)) ^ degf) :
    mcF.size ≤ 12 * N ^ 4 := by
  have ⟨hN_2, hN2_3, hN3_4, h4_N2, h8_N3, h16_N4⟩ := nat_pow_chain hN2
  refine le_trans (Nat.size_le_size (le_trans hmcF hl1F)) (le_trans (nat_size_mul_le' _ _) ?_)
  have hfl1 : l1f.size ≤ 3 * N + 3 := by
    refine le_trans (Nat.size_le_size hl1f) (le_trans (nat_size_mul_le' _ _) ?_)
    have hsq : ((degf + 1) ^ 2).size ≤ 2 * (degf + 1).size + 1 := nat_size_pow_le' _ 2
    have hdeg : (degf + 1).size ≤ degf + 1 := nat_size_le_self' _
    linarith
  have hbase : (max 1 (max l1P l1Q)).size ≤ 7 * N ^ 3 := by
    have h1' : (1 : ℕ).size ≤ 1 := by rw [Nat.size_le]; norm_num
    exact max_size_le_of_le (by linarith) (max_size_le_of_le hPl1 hQl1)
  have hpow : (max 1 (max l1P l1Q) ^ degf).size ≤ degf * (7 * N ^ 3) + 1 :=
    le_trans (nat_size_pow_le' _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbase) 1)
  have hmul : degf * (7 * N ^ 3) ≤ N * (7 * N ^ 3) := Nat.mul_le_mul_right _ hdegf
  have hN4 : N * (7 * N ^ 3) = 7 * N ^ 4 := by ring
  linarith

private lemma ps_pow_mul_size_le {cMul ps expDeg baseVal N : ℕ}
    (hN2 : 2 ≤ N)
    (hcMul : cMul.size ≤ 9 * N ^ 2 + 2)
    (hps : ps.size ≤ 9 * N ^ 2) (hexp : expDeg ≤ N ^ 2) (hbase : baseVal.size ≤ 12 * N ^ 4) :
    (cMul * (4 * ps) ^ expDeg * baseVal).size ≤ 64 * N ^ 4 := by
  have ⟨hN_2, hN2_3, hN3_4, h4_N2, h8_N3, h16_N4⟩ := nat_pow_chain hN2
  refine le_trans (nat_size_mul_le' _ _) ?_
  refine le_trans (Nat.add_le_add_right (nat_size_mul_le' _ _) _) ?_
  have h4ps : (4 * ps).size ≤ 9 * N ^ 2 + 3 := by
    have := nat_size_mul_le' 4 ps
    have : (4 : ℕ).size ≤ 3 := by rw [Nat.size_le]; norm_num
    linarith
  have hpow : ((4 * ps) ^ expDeg).size ≤ expDeg * (9 * N ^ 2 + 3) + 1 :=
    le_trans (nat_size_pow_le' _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ h4ps) 1)
  have hmul : expDeg * (9 * N ^ 2 + 3) ≤ N ^ 2 * (9 * N ^ 2 + 3) := Nat.mul_le_mul_right _ hexp
  have hN4 : N ^ 2 * (9 * N ^ 2 + 3) = 9 * N ^ 4 + 3 * N ^ 2 := by ring
  linarith

lemma realQuad_scalar_bounds
    {Lf degf mcf l1f degA degB mcA mcB l1A l1B l1P l1Q mcP mcQ degF l1F mcF m e ps N : ℕ}
    {c D K lam M a b q scale : ℤ}
    (hN_ge : Lf + m + e + mcA.size + mcB.size + c.natAbs.size + D.natAbs.size + K.natAbs.size + 3 ≤ N)
    (hf_deg_len : degf ≤ Lf) (hf_mc_len : mcf.size ≤ Lf)
    (hA_l1_mc : l1A ≤ (degA + 1) ^ 2 * mcA)
    (hB_l1_mc : l1B ≤ (degB + 1) ^ 2 * mcB)
    (hf_l1_mc : l1f ≤ (degf + 1) ^ 2 * mcf)
    (hP_mc_l1 : mcP ≤ l1P) (hQ_mc_l1 : mcQ ≤ l1Q) (hF_mc_l1 : mcF ≤ l1F)
    (hA_deg : degA ≤ m) (hB_deg : degB ≤ m)
    (hF_deg : degF ≤ degf * max 1 m)
    (hlam_le : lam.natAbs ≤ K.natAbs)
    (hM_le : M.natAbs ≤ c.natAbs * K.natAbs ^ e)
    (ha_le_M : a.natAbs ≤ M.natAbs) (hb_le_M : b.natAbs ≤ M.natAbs)
    (hq_le_D : q.natAbs ≤ D.natAbs)
    (hscale_le : scale.natAbs ≤ M.natAbs ^ (2 * m + 1))
    (hP_l1 : l1P ≤ l1A * (max 1 (M.natAbs + a.natAbs + b.natAbs)) ^ degA)
    (hQ_l1 : l1Q ≤ l1B * (max 1 (M.natAbs + a.natAbs + b.natAbs)) ^ degB)
    (hF_l1 : l1F ≤ l1f * (max 1 (max l1P l1Q)) ^ degf)
    (hps_def : ps = 16 * (max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))) ^ 3) :
    M.natAbs.size ≤ 2 * N ^ 2 ∧
    Lf ≤ 64 * N ^ 4 ∧
    D.natAbs.size ≤ 64 * N ^ 4 ∧ q.natAbs.size ≤ 64 * N ^ 4 ∧
    M.natAbs.size ≤ 64 * N ^ 4 ∧ a.natAbs.size ≤ 64 * N ^ 4 ∧
    b.natAbs.size ≤ 64 * N ^ 4 ∧ lam.natAbs.size ≤ 64 * N ^ 4 ∧
    (M ^ (2 * degF + 1)).natAbs.size ≤ 64 * N ^ 4 ∧
    scale.natAbs.size ≤ 64 * N ^ 4 ∧
    mcP.size ≤ 64 * N ^ 4 ∧ mcQ.size ≤ 64 * N ^ 4 ∧
    (ps * (4 * ps) ^ degF * mcF).size ≤ 64 * N ^ 4 ∧
    (ps * (4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 ∧
    (2 * ps * (4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 ∧
    ((4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 := by
  have hN2 : 2 ≤ N := by linarith
  have ⟨hN_2, hN2_3, hN3_4, h4_N2, h8_N3, h16_N4⟩ := nat_pow_chain hN2
  have hNsq : N * N = N ^ 2 := by ring
  have hd_le : degf ≤ N := by linarith
  have hmf : mcf.size ≤ N := by linarith
  have hM_size : M.natAbs.size ≤ 2 * N ^ 2 := by
    have h1 := le_trans (Nat.size_le_size hM_le) (nat_size_mul_le' _ _)
    have h2 := nat_size_pow_le' K.natAbs e
    have h3 : e * K.natAbs.size ≤ N * N := Nat.mul_le_mul (by linarith) (by linarith)
    linarith
  have hD_s : D.natAbs.size ≤ 2 * N ^ 2 := by linarith
  have ha_s : a.natAbs.size ≤ 2 * N ^ 2 := le_trans (Nat.size_le_size ha_le_M) hM_size
  have hb_s : b.natAbs.size ≤ 2 * N ^ 2 := le_trans (Nat.size_le_size hb_le_M) hM_size
  have hlam_s : lam.natAbs.size ≤ 2 * N ^ 2 := le_trans (Nat.size_le_size hlam_le) (by linarith)
  have hps_size : ps.size ≤ 9 * N ^ 2 := by
    rw [hps_def]
    have h1 : (1 : ℕ).size ≤ 1 := by rw [Nat.size_le]; norm_num
    have hs_sz : (max 1 (max D.natAbs (max M.natAbs (max a.natAbs (max b.natAbs lam.natAbs))))).size ≤ 2 * N ^ 2 :=
      max_size_le_of_le (by linarith)
        (max_size_le_of_le hD_s (max_size_le_of_le hM_size (max_size_le_of_le ha_s (max_size_le_of_le hb_s hlam_s))))
    have h16 : (16 : ℕ).size ≤ 5 := by rw [Nat.size_le]; norm_num
    refine le_trans (nat_size_mul_le' 16 _) (le_trans (Nat.add_le_add_left (nat_size_pow_le' _ 3) _) ?_)
    linarith
  have hPl1_size : l1P.size ≤ 7 * N ^ 3 :=
    l1_subst_size_le_nat hN2 (by linarith) (by linarith) hA_l1_mc hM_size ha_le_M hb_le_M hP_l1
  have hQl1_size : l1Q.size ≤ 7 * N ^ 3 :=
    l1_subst_size_le_nat hN2 (by linarith) (by linarith) hB_l1_mc hM_size ha_le_M hb_le_M hQ_l1
  have hF_size : mcF.size ≤ 12 * N ^ 4 :=
    f_subst_size_le_nat hN2 hd_le hmf hf_l1_mc hF_mc_l1 hPl1_size hQl1_size hF_l1
  have hFdeg_le : degF ≤ N ^ 2 := by
    have hmax1m : max 1 m ≤ N := max_le (by linarith) (by linarith)
    have : degf * max 1 m ≤ N * N := Nat.mul_le_mul hd_le hmax1m
    linarith
  have hmcP_sz : mcP.size ≤ 7 * N ^ 3 := le_trans (Nat.size_le_size hP_mc_l1) hPl1_size
  have hmcQ_sz : mcQ.size ≤ 7 * N ^ 3 := le_trans (Nat.size_le_size hQ_mc_l1) hQl1_size
  have hPQmax_size : (max mcP mcQ).size ≤ 12 * N ^ 4 :=
    le_trans (max_size_le_of_le hmcP_sz hmcQ_sz) (by linarith)
  have hm_N2 : m ≤ N ^ 2 := by linarith
  have h2ps : (2 * ps).size ≤ 9 * N ^ 2 + 2 := by
    have := nat_size_mul_le' 2 ps
    have : (2 : ℕ).size ≤ 2 := by rw [Nat.size_le]; norm_num
    linarith
  have h1s : (1 : ℕ).size ≤ 9 * N ^ 2 + 2 := by
    have : (1 : ℕ).size ≤ 1 := by rw [Nat.size_le]; norm_num
    linarith
  have hH_sz : (ps * (4 * ps) ^ degF * mcF).size ≤ 64 * N ^ 4 :=
    ps_pow_mul_size_le hN2 (by linarith) hps_size hFdeg_le hF_size
  have hHP_sz : (ps * (4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 :=
    ps_pow_mul_size_le hN2 (by linarith) hps_size hm_N2 hPQmax_size
  have hA0_sz : (2 * ps * (4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 :=
    ps_pow_mul_size_le hN2 h2ps hps_size hm_N2 hPQmax_size
  have hA1_sz : ((4 * ps) ^ m * max mcP mcQ).size ≤ 64 * N ^ 4 := by
    simpa only [one_mul] using ps_pow_mul_size_le hN2 h1s hps_size hm_N2 hPQmax_size
  have hc_sz : (M ^ (2 * degF + 1)).natAbs.size ≤ 64 * N ^ 4 := by
    rw [Int.natAbs_pow]
    refine le_trans (nat_size_pow_le' _ _) ?_
    have : (2 * degF + 1) * M.natAbs.size ≤ (2 * N ^ 2 + 1) * (2 * N ^ 2) :=
      Nat.mul_le_mul (by linarith) hM_size
    have hexp : (2 * N ^ 2 + 1) * (2 * N ^ 2) = 4 * N ^ 4 + 2 * N ^ 2 := by ring
    linarith
  have hsc_sz : scale.natAbs.size ≤ 64 * N ^ 4 := by
    refine le_trans (Nat.size_le_size hscale_le) (le_trans (nat_size_pow_le' _ _) ?_)
    have : (2 * m + 1) * M.natAbs.size ≤ (2 * N + 1) * (2 * N ^ 2) :=
      Nat.mul_le_mul (by linarith) hM_size
    have hexp : (2 * N + 1) * (2 * N ^ 2) = 4 * N ^ 3 + 2 * N ^ 2 := by ring
    linarith
  have h2_64 : 2 * N ^ 2 ≤ 64 * N ^ 4 := by linarith
  have hLf_64 : Lf ≤ 64 * N ^ 4 := by linarith
  exact ⟨hM_size, hLf_64,
    le_trans hD_s h2_64, le_trans (Nat.size_le_size hq_le_D) (le_trans hD_s h2_64),
    le_trans hM_size h2_64, le_trans ha_s h2_64, le_trans hb_s h2_64, le_trans hlam_s h2_64,
    hc_sz, hsc_sz, le_trans hmcP_sz (by linarith), le_trans hmcQ_sz (by linarith),
    hH_sz, hHP_sz, hA0_sz, hA1_sz⟩

end Smale5
