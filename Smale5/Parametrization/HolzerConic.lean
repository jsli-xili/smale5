/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.Basic
import Smale5.Parametrization.CanonicalDenomReduce
import Mathlib.Data.Fintype.Pigeonhole

/-! # Small zeros of ternary quadratic forms

The bound of Cassels, as used in Poulakis's Lemma 3.5, provides a small point for conic
projection. The degree-one case gives the corresponding parametrization of a line.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

/-! ### 1. Cassels's Theorem for Ternary Quadratic Forms -/

/-- Coefficient height `max(|a|, |b|, |c|, |d|, |e|, |f|)` of a ternary quadratic form. -/
def quadFormHeight (a b c d e f : ℤ) : ℕ :=
  max (max a.natAbs b.natAbs) (max (max c.natAbs d.natAbs) (max e.natAbs f.natAbs))

/-- Sup-norm `max(|p₀|, |p₁|, |p₂|)` of an integer triple. -/
def tripleSup (p : ℤ × ℤ × ℤ) : ℕ :=
  max p.1.natAbs (max p.2.1.natAbs p.2.2.natAbs)

lemma tripleSup_eq_zero_iff (p : ℤ × ℤ × ℤ) :
    tripleSup p = 0 ↔ p = (0, 0, 0) := by
  rcases p with ⟨x, y, z⟩
  simp only [tripleSup, Nat.max_eq_zero_iff, Int.natAbs_eq_zero, Prod.mk.injEq]

lemma ternaryQuad_scale (a b c d e f t : ℤ) (p : ℤ × ℤ × ℤ) :
    ternaryQuad a b c d e f (t * p.1, t * p.2.1, t * p.2.2) =
      t ^ 2 * ternaryQuad a b c d e f p := by
  rcases p with ⟨x, y, z⟩
  unfold ternaryQuad; dsimp only; ring

lemma ternaryQuad_neg (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ) :
    ternaryQuad a b c d e f (-p.1, -p.2.1, -p.2.2) = ternaryQuad a b c d e f p := by
  rcases p with ⟨x, y, z⟩
  unfold ternaryQuad; dsimp only; ring

lemma natAbs_ternaryQuad_le (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ) :
    (ternaryQuad a b c d e f p).natAbs ≤
      6 * quadFormHeight a b c d e f * tripleSup p ^ 2 := by
  rcases p with ⟨x, y, z⟩
  set H := quadFormHeight a b c d e f
  set M := tripleSup (x, y, z)
  have ha : a.natAbs ≤ H := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.natAbs ≤ H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.natAbs ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hd : d.natAbs ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have he : e.natAbs ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hf : f.natAbs ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hx : x.natAbs ≤ M := le_max_left _ _
  have hy : y.natAbs ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz : z.natAbs ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : (a * x ^ 2).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hx 2)
  have h2 : (b * x * y).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, sq, mul_assoc]
    exact Nat.mul_le_mul hb (Nat.mul_le_mul hx hy)
  have h3 : (c * y ^ 2).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul hc (Nat.pow_le_pow_left hy 2)
  have h4 : (d * x * z).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, sq, mul_assoc]
    exact Nat.mul_le_mul hd (Nat.mul_le_mul hx hz)
  have h5 : (e * y * z).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_mul, sq, mul_assoc]
    exact Nat.mul_le_mul he (Nat.mul_le_mul hy hz)
  have h6 : (f * z ^ 2).natAbs ≤ H * M ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hz 2)
  unfold ternaryQuad; dsimp only
  have hadd6 : ∀ u1 u2 u3 u4 u5 u6 : ℤ,
      (u1 + u2 + u3 + u4 + u5 + u6).natAbs ≤
        u1.natAbs + u2.natAbs + u3.natAbs + u4.natAbs + u5.natAbs + u6.natAbs := by
    intro u1 u2 u3 u4 u5 u6
    have t1 := Int.natAbs_add_le (u1 + u2 + u3 + u4 + u5) u6
    have t2 := Int.natAbs_add_le (u1 + u2 + u3 + u4) u5
    have t3 := Int.natAbs_add_le (u1 + u2 + u3) u4
    have t4 := Int.natAbs_add_le (u1 + u2) u3
    have t5 := Int.natAbs_add_le u1 u2
    omega
  calc (a * x ^ 2 + b * x * y + c * y ^ 2 + d * x * z + e * y * z + f * z ^ 2).natAbs
      ≤ (a * x ^ 2).natAbs + (b * x * y).natAbs + (c * y ^ 2).natAbs +
          (d * x * z).natAbs + (e * y * z).natAbs + (f * z ^ 2).natAbs :=
        hadd6 _ _ _ _ _ _
    _ ≤ H * M ^ 2 + H * M ^ 2 + H * M ^ 2 + H * M ^ 2 + H * M ^ 2 + H * M ^ 2 := by omega
    _ = 6 * H * M ^ 2 := by ring

lemma natAbs_ternaryQuadPolar_le (a b c d e f : ℤ) (p q : ℤ × ℤ × ℤ) :
    (ternaryQuadPolar a b c d e f p q).natAbs ≤
      12 * quadFormHeight a b c d e f * tripleSup p * tripleSup q := by
  rcases p with ⟨x, y, z⟩
  rcases q with ⟨u, v, w⟩
  set H := quadFormHeight a b c d e f
  set Mp := tripleSup (x, y, z)
  set Mq := tripleSup (u, v, w)
  have hpol :
      ternaryQuadPolar a b c d e f (x, y, z) (u, v, w) =
      2 * a * x * u + b * x * v + b * y * u + 2 * c * y * v +
      d * x * w + d * z * u + e * y * w + e * z * v + 2 * f * z * w := by
    unfold ternaryQuadPolar ternaryQuad; dsimp only; ring
  rw [hpol]
  have ha : a.natAbs ≤ H := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.natAbs ≤ H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.natAbs ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hd : d.natAbs ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have he : e.natAbs ≤ H := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hf : f.natAbs ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hx : x.natAbs ≤ Mp := le_max_left _ _
  have hy : y.natAbs ≤ Mp := le_trans (le_max_left _ _) (le_max_right _ _)
  have hz : z.natAbs ≤ Mp := le_trans (le_max_right _ _) (le_max_right _ _)
  have hu : u.natAbs ≤ Mq := le_max_left _ _
  have hv : v.natAbs ≤ Mq := le_trans (le_max_left _ _) (le_max_right _ _)
  have hw : w.natAbs ≤ Mq := le_trans (le_max_right _ _) (le_max_right _ _)
  have hterm : ∀ {k r s : ℤ}, k.natAbs ≤ H → r.natAbs ≤ Mp → s.natAbs ≤ Mq →
      (k * r * s).natAbs ≤ H * Mp * Mq := by
    intro k r s hk hr hs
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk hr) hs
  have hterm2 : ∀ {k r s : ℤ}, k.natAbs ≤ H → r.natAbs ≤ Mp → s.natAbs ≤ Mq →
      (2 * k * r * s).natAbs ≤ 2 * (H * Mp * Mq) := by
    intro k r s hk hr hs
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
    have : (2 : ℤ).natAbs = 2 := rfl
    rw [this, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by rw [← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hk hr) hs)
  have h1 := hterm2 ha hx hu
  have h2 := hterm hb hx hv
  have h3 := hterm hb hy hu
  have h4 := hterm2 hc hy hv
  have h5 := hterm hd hx hw
  have h6 := hterm hd hz hu
  have h7 := hterm he hy hw
  have h8 := hterm he hz hv
  have h9 := hterm2 hf hz hw
  have hadd9 : ∀ u1 u2 u3 u4 u5 u6 u7 u8 u9 : ℤ,
      (u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9).natAbs ≤
        u1.natAbs + u2.natAbs + u3.natAbs + u4.natAbs + u5.natAbs +
        u6.natAbs + u7.natAbs + u8.natAbs + u9.natAbs := by
    intro u1 u2 u3 u4 u5 u6 u7 u8 u9
    have t1 := Int.natAbs_add_le (u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8) u9
    have t2 := Int.natAbs_add_le (u1 + u2 + u3 + u4 + u5 + u6 + u7) u8
    have t3 := Int.natAbs_add_le (u1 + u2 + u3 + u4 + u5 + u6) u7
    have t4 := Int.natAbs_add_le (u1 + u2 + u3 + u4 + u5) u6
    have t5 := Int.natAbs_add_le (u1 + u2 + u3 + u4) u5
    have t6 := Int.natAbs_add_le (u1 + u2 + u3) u4
    have t7 := Int.natAbs_add_le (u1 + u2) u3
    have t8 := Int.natAbs_add_le u1 u2
    omega
  calc _ ≤ (2 * a * x * u).natAbs + (b * x * v).natAbs + (b * y * u).natAbs +
          (2 * c * y * v).natAbs + (d * x * w).natAbs + (d * z * u).natAbs +
          (e * y * w).natAbs + (e * z * v).natAbs + (2 * f * z * w).natAbs :=
        hadd9 _ _ _ _ _ _ _ _ _
    _ ≤ 2 * (H * Mp * Mq) + (H * Mp * Mq) + (H * Mp * Mq) + 2 * (H * Mp * Mq) +
          (H * Mp * Mq) + (H * Mp * Mq) + (H * Mp * Mq) + (H * Mp * Mq) +
          2 * (H * Mp * Mq) := by omega
    _ = 12 * H * Mp * Mq := by ring

/-- Core descent step of Cassels's theorem assuming `x.1 = X > (5 * H + 1) ^ 2` and `tripleSup x = X`. -/
private lemma cassels_descent_first (a b c d e f : ℤ) (x : ℤ × ℤ × ℤ)
    (hx0 : ternaryQuad a b c d e f x = 0)
    (hfirst : x.1 = (tripleSup x : ℤ))
    (hbig : (5 * quadFormHeight a b c d e f + 1) ^ 2 < tripleSup x) :
    ∃ x' : ℤ × ℤ × ℤ, x' ≠ (0, 0, 0) ∧
      ternaryQuad a b c d e f x' = 0 ∧ tripleSup x' < tripleSup x := by
  set H : ℕ := quadFormHeight a b c d e f
  set N : ℕ := 5 * H + 1
  set X : ℕ := tripleSup x
  have hN_pos : 0 < N := by omega
  have hX_pos : 0 < X := lt_of_le_of_lt (Nat.zero_le _) hbig
  have hXZ_pos : (0 : ℤ) < (X : ℤ) := Int.natCast_pos.mpr hX_pos
  have hXZ_ne : (X : ℤ) ≠ 0 := ne_of_gt hXZ_pos
  -- Dirichlet pigeonhole on `k ∈ Fin (N^2 + 1) ↦ (⌊N * ((k * x.2.1) % X) / X⌋, ⌊N * ((k * x.2.2) % X) / X⌋)`
  let bucket : Fin (N ^ 2 + 1) → Fin N × Fin N := fun k =>
    let r1 : ℕ := ((k.1 : ℤ) * x.2.1 % (X : ℤ)).toNat
    let r2 : ℕ := ((k.1 : ℤ) * x.2.2 % (X : ℤ)).toNat
    have hr1 : r1 < X := by
      have h1 : 0 ≤ (k.1 : ℤ) * x.2.1 % (X : ℤ) := Int.emod_nonneg _ hXZ_ne
      have h2 : (k.1 : ℤ) * x.2.1 % (X : ℤ) < (X : ℤ) := by
        simpa [Int.natAbs_natCast] using Int.emod_lt _ hXZ_ne
      omega
    have hr2 : r2 < X := by
      have h1 : 0 ≤ (k.1 : ℤ) * x.2.2 % (X : ℤ) := Int.emod_nonneg _ hXZ_ne
      have h2 : (k.1 : ℤ) * x.2.2 % (X : ℤ) < (X : ℤ) := by
        simpa [Int.natAbs_natCast] using Int.emod_lt _ hXZ_ne
      omega
    (⟨N * r1 / X, (Nat.div_lt_iff_lt_mul hX_pos).mpr (Nat.mul_lt_mul_of_pos_left hr1 hN_pos)⟩,
     ⟨N * r2 / X, (Nat.div_lt_iff_lt_mul hX_pos).mpr (Nat.mul_lt_mul_of_pos_left hr2 hN_pos)⟩)
  have hcard : Fintype.card (Fin N × Fin N) < Fintype.card (Fin (N ^ 2 + 1)) := by
    simp [sq]
  obtain ⟨k₁, k₂, hne, hbuck⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- WLOG `k₁.1 < k₂.1`
  obtain ⟨i, j, hij, hbuck_ij⟩ : ∃ i j : Fin (N ^ 2 + 1), i.1 < j.1 ∧ bucket i = bucket j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁, k₂, hlt, hbuck⟩
    · exact ⟨k₂, k₁, hgt, hbuck.symm⟩
  set k : ℕ := j.1 - i.1
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ N ^ 2 := by omega
  have hk_lt_X : k < X := lt_of_le_of_lt hk_le hbig
  -- Define `y` from the quotients and `dvec = X • y - k • x`
  set q1i := (i.1 : ℤ) * x.2.1 / (X : ℤ)
  set q1j := (j.1 : ℤ) * x.2.1 / (X : ℤ)
  set r1i := (i.1 : ℤ) * x.2.1 % (X : ℤ)
  set r1j := (j.1 : ℤ) * x.2.1 % (X : ℤ)
  set q2i := (i.1 : ℤ) * x.2.2 / (X : ℤ)
  set q2j := (j.1 : ℤ) * x.2.2 / (X : ℤ)
  set r2i := (i.1 : ℤ) * x.2.2 % (X : ℤ)
  set r2j := (j.1 : ℤ) * x.2.2 % (X : ℤ)
  let y : ℤ × ℤ × ℤ := ((k : ℤ), q1j - q1i, q2j - q2i)
  let dv : ℤ × ℤ × ℤ := ((X : ℤ) * y.1 - (k : ℤ) * x.1,
                          (X : ℤ) * y.2.1 - (k : ℤ) * x.2.1,
                          (X : ℤ) * y.2.2 - (k : ℤ) * x.2.2)
  have hdv0 : dv.1 = 0 := by
    simp only [dv, y, hfirst]; ring
  have hdv1 : dv.2.1 = -(r1j - r1i) := by
    have h1 : (X : ℤ) * q1i + r1i = (i.1 : ℤ) * x.2.1 := by simp only [q1i, r1i, Int.emod_def]; ring
    have h2 : (X : ℤ) * q1j + r1j = (j.1 : ℤ) * x.2.1 := by simp only [q1j, r1j, Int.emod_def]; ring
    have hkZ : (k : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) := by omega
    simp only [dv, y, q1i, q1j, r1i, r1j] at *
    rw [hkZ]; linear_combination h2 - h1
  have hdv2 : dv.2.2 = -(r2j - r2i) := by
    have h1 : (X : ℤ) * q2i + r2i = (i.1 : ℤ) * x.2.2 := by simp only [q2i, r2i, Int.emod_def]; ring
    have h2 : (X : ℤ) * q2j + r2j = (j.1 : ℤ) * x.2.2 := by simp only [q2j, r2j, Int.emod_def]; ring
    have hkZ : (k : ℤ) = (j.1 : ℤ) - (i.1 : ℤ) := by omega
    simp only [dv, y, q2i, q2j, r2i, r2j] at *
    rw [hkZ]; linear_combination h2 - h1
  -- Same bucket implies `N * |dv.2.1| < X` and `N * |dv.2.2| < X`
  have hdv1_lt : N * dv.2.1.natAbs < X := by
    have h1 := congrArg (fun p : Fin N × Fin N => p.1.1) hbuck_ij
    simp only [bucket] at h1
    have hr1i_nn : 0 ≤ r1i := Int.emod_nonneg _ hXZ_ne
    have hr1j_nn : 0 ≤ r1j := Int.emod_nonneg _ hXZ_ne
    have hdiv1 := Nat.div_add_mod (N * r1i.toNat) X
    have hdiv2 := Nat.div_add_mod (N * r1j.toNat) X
    have hmod1 : N * r1i.toNat % X < X := Nat.mod_lt _ hX_pos
    have hmod2 : N * r1j.toNat % X < X := Nat.mod_lt _ hX_pos
    have hnat_eq : N * r1i.toNat / X = N * r1j.toNat / X := h1
    have hqeq : X * (N * r1i.toNat / X) = X * (N * r1j.toNat / X) := congrArg (X * ·) hnat_eq
    have hri : (r1i.toNat : ℤ) = r1i := Int.toNat_of_nonneg hr1i_nn
    have hrj : (r1j.toNat : ℤ) = r1j := Int.toNat_of_nonneg hr1j_nn
    have hdiff_lt : ((N : ℤ) * (r1j - r1i)).natAbs < X := by
      have heq : (N : ℤ) * (r1j - r1i) = (N * r1j.toNat : ℕ) - (N * r1i.toNat : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hri, hrj]; ring
      rw [heq]
      omega
    rw [hdv1, Int.natAbs_neg]
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using hdiff_lt
  have hdv2_lt : N * dv.2.2.natAbs < X := by
    have h2 := congrArg (fun p : Fin N × Fin N => p.2.1) hbuck_ij
    simp only [bucket] at h2
    have hr2i_nn : 0 ≤ r2i := Int.emod_nonneg _ hXZ_ne
    have hr2j_nn : 0 ≤ r2j := Int.emod_nonneg _ hXZ_ne
    have hdiv1 := Nat.div_add_mod (N * r2i.toNat) X
    have hdiv2 := Nat.div_add_mod (N * r2j.toNat) X
    have hmod1 : N * r2i.toNat % X < X := Nat.mod_lt _ hX_pos
    have hmod2 : N * r2j.toNat % X < X := Nat.mod_lt _ hX_pos
    have hnat_eq : N * r2i.toNat / X = N * r2j.toNat / X := h2
    have hqeq : X * (N * r2i.toNat / X) = X * (N * r2j.toNat / X) := congrArg (X * ·) hnat_eq
    have hri : (r2i.toNat : ℤ) = r2i := Int.toNat_of_nonneg hr2i_nn
    have hrj : (r2j.toNat : ℤ) = r2j := Int.toNat_of_nonneg hr2j_nn
    have hdiff_lt : ((N : ℤ) * (r2j - r2i)).natAbs < X := by
      have heq : (N : ℤ) * (r2j - r2i) = (N * r2j.toNat : ℕ) - (N * r2i.toNat : ℕ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hri, hrj]; ring
      rw [heq]
      omega
    rw [hdv2, Int.natAbs_neg]
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using hdiff_lt
  have hdv_sup : N * tripleSup dv < X := by
    unfold tripleSup
    rw [hdv0, Int.natAbs_zero, Nat.zero_max]
    rcases max_choice dv.2.1.natAbs dv.2.2.natAbs with h | h <;> rw [h]
    · exact hdv1_lt
    · exact hdv2_lt
  -- Bound `tripleSup y < X`
  have hy_ne : y ≠ (0, 0, 0) := by
    intro h0
    have := congrArg Prod.fst h0
    simp only [y] at this
    omega
  have hy_lt : tripleSup y < X := by
    have h1 : y.1.natAbs = k := by simp [y]
    have h2 : y.2.1.natAbs ≤ k := by
      have hx1 : x.2.1.natAbs ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
      have hdv1_X : dv.2.1.natAbs < X := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hN_pos) hdv1_lt
      have heq : (X : ℤ) * y.2.1 = (k : ℤ) * x.2.1 + dv.2.1 := by simp only [dv]; ring
      have habs : X * y.2.1.natAbs ≤ k * X + dv.2.1.natAbs := by
        calc X * y.2.1.natAbs
            = ((X : ℤ) * y.2.1).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ = ((k : ℤ) * x.2.1 + dv.2.1).natAbs := by rw [heq]
          _ ≤ ((k : ℤ) * x.2.1).natAbs + dv.2.1.natAbs := Int.natAbs_add_le _ _
          _ = k * x.2.1.natAbs + dv.2.1.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ k * X + dv.2.1.natAbs := Nat.add_le_add_right (Nat.mul_le_mul_left k hx1) _
      have hlt : X * y.2.1.natAbs < X * (k + 1) := by
        calc X * y.2.1.natAbs ≤ k * X + dv.2.1.natAbs := habs
          _ < k * X + X := Nat.add_lt_add_left hdv1_X _
          _ = X * (k + 1) := by ring
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    have h3 : y.2.2.natAbs ≤ k := by
      have hx2 : x.2.2.natAbs ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
      have hdv2_X : dv.2.2.natAbs < X := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hN_pos) hdv2_lt
      have heq : (X : ℤ) * y.2.2 = (k : ℤ) * x.2.2 + dv.2.2 := by simp only [dv]; ring
      have habs : X * y.2.2.natAbs ≤ k * X + dv.2.2.natAbs := by
        calc X * y.2.2.natAbs
            = ((X : ℤ) * y.2.2).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ = ((k : ℤ) * x.2.2 + dv.2.2).natAbs := by rw [heq]
          _ ≤ ((k : ℤ) * x.2.2).natAbs + dv.2.2.natAbs := Int.natAbs_add_le _ _
          _ = k * x.2.2.natAbs + dv.2.2.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ k * X + dv.2.2.natAbs := Nat.add_le_add_right (Nat.mul_le_mul_left k hx2) _
      have hlt : X * y.2.2.natAbs < X * (k + 1) := by
        calc X * y.2.2.natAbs ≤ k * X + dv.2.2.natAbs := habs
          _ < k * X + X := Nat.add_lt_add_left hdv2_X _
          _ = X * (k + 1) := by ring
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    unfold tripleSup
    omega
  -- Case 1: `y` itself is already a zero of `Q`
  by_cases hQy : ternaryQuad a b c d e f y = 0
  · exact ⟨y, hy_ne, hQy, hy_lt⟩
  -- Case 2: `Q(y) ≠ 0`, use `Φ(y) = conicProject a b c d e f x y`
  · let z := conicProject a b c d e f x y
    have hz_zero : ternaryQuad a b c d e f z = 0 := ternaryQuad_conicProject a b c d e f x y hx0
    have hz_ne : z ≠ (0, 0, 0) := by
      intro hz0
      have h1 : ternaryQuad a b c d e f y * x.1 = ternaryQuadPolar a b c d e f x y * y.1 :=
        sub_eq_zero.mp (congrArg Prod.fst hz0)
      have h2 : ternaryQuad a b c d e f y * x.2.1 = ternaryQuadPolar a b c d e f x y * y.2.1 :=
        sub_eq_zero.mp (congrArg (fun p => p.2.1) hz0)
      have h3 : ternaryQuad a b c d e f y * x.2.2 = ternaryQuadPolar a b c d e f x y * y.2.2 :=
        sub_eq_zero.mp (congrArg (fun p => p.2.2) hz0)
      have hscaled :
          ternaryQuad a b c d e f (ternaryQuad a b c d e f y * x.1,
            ternaryQuad a b c d e f y * x.2.1, ternaryQuad a b c d e f y * x.2.2) =
          ternaryQuad a b c d e f (ternaryQuadPolar a b c d e f x y * y.1,
            ternaryQuadPolar a b c d e f x y * y.2.1, ternaryQuadPolar a b c d e f x y * y.2.2) := by
        rw [h1, h2, h3]
      rw [ternaryQuad_scale, ternaryQuad_scale, hx0, mul_zero] at hscaled
      have hpol0 : ternaryQuadPolar a b c d e f x y = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hscaled.symm).resolve_right hQy)
      rw [hpol0, zero_mul] at h1
      have hx1_0 : x.1 = 0 := (mul_eq_zero.mp h1).resolve_left hQy
      rw [hfirst] at hx1_0
      exact hXZ_ne hx1_0
    -- Key algebraic cancellation identity: `X^2 * z = Q(dv) • x - B(x, dv) • dv`
    have hid : ∀ (i : Fin 3),
        let coord : ℤ × ℤ × ℤ → ℤ := fun p => match i with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        (X : ℤ) ^ 2 * coord z =
          ternaryQuad a b c d e f dv * coord x - ternaryQuadPolar a b c d e f x dv * coord dv := by
      intro i
      rcases x with ⟨x0, x1, x2⟩
      have hid0 : (X : ℤ) ^ 2 * z.1 =
          ternaryQuad a b c d e f dv * x0 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.1 := by
        have hpoly :
            (X : ℤ) ^ 2 * z.1 -
              (ternaryQuad a b c d e f dv * x0 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.1) =
            (k : ℤ) ^ 2 * x0 * ternaryQuad a b c d e f (x0, x1, x2) -
              2 * (k : ℤ) * (X : ℤ) * y.1 * ternaryQuad a b c d e f (x0, x1, x2) := by
          simp only [z, conicProject, dv, ternaryQuadPolar, ternaryQuad]; ring
        rw [hx0] at hpoly; linarith
      have hid1 : (X : ℤ) ^ 2 * z.2.1 =
          ternaryQuad a b c d e f dv * x1 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.2.1 := by
        have hpoly :
            (X : ℤ) ^ 2 * z.2.1 -
              (ternaryQuad a b c d e f dv * x1 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.2.1) =
            (k : ℤ) ^ 2 * x1 * ternaryQuad a b c d e f (x0, x1, x2) -
              2 * (k : ℤ) * (X : ℤ) * y.2.1 * ternaryQuad a b c d e f (x0, x1, x2) := by
          simp only [z, conicProject, dv, ternaryQuadPolar, ternaryQuad]; ring
        rw [hx0] at hpoly; linarith
      have hid2 : (X : ℤ) ^ 2 * z.2.2 =
          ternaryQuad a b c d e f dv * x2 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.2.2 := by
        have hpoly :
            (X : ℤ) ^ 2 * z.2.2 -
              (ternaryQuad a b c d e f dv * x2 - ternaryQuadPolar a b c d e f (x0, x1, x2) dv * dv.2.2) =
            (k : ℤ) ^ 2 * x2 * ternaryQuad a b c d e f (x0, x1, x2) -
              2 * (k : ℤ) * (X : ℤ) * y.2.2 * ternaryQuad a b c d e f (x0, x1, x2) := by
          simp only [z, conicProject, dv, ternaryQuadPolar, ternaryQuad]; ring
        rw [hx0] at hpoly; linarith
      fin_cases i
      · exact hid0
      · exact hid1
      · exact hid2
    -- Bound each coordinate of `z` strictly below `X`
    have hz_coord_lt : ∀ i : Fin 3,
        (match i with | 0 => z.1 | 1 => z.2.1 | 2 => z.2.2).natAbs < X := by
      intro i
      set zi := match i with | 0 => z.1 | 1 => z.2.1 | 2 => z.2.2
      set xi := match i with | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2
      set dvi := match i with | 0 => dv.1 | 1 => dv.2.1 | 2 => dv.2.2
      have hxi : xi.natAbs ≤ X := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hdvi : dvi.natAbs ≤ tripleSup dv := by
        fin_cases i
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hQdv : (ternaryQuad a b c d e f dv).natAbs ≤ 6 * H * tripleSup dv ^ 2 :=
        natAbs_ternaryQuad_le a b c d e f dv
      have hBdv : (ternaryQuadPolar a b c d e f x dv).natAbs ≤ 12 * H * X * tripleSup dv :=
        natAbs_ternaryQuadPolar_le a b c d e f x dv
      have hstep : X ^ 2 * zi.natAbs ≤ 18 * H * X * tripleSup dv ^ 2 := by
        have heq := hid i
        calc X ^ 2 * zi.natAbs
            = ((X : ℤ) ^ 2 * zi).natAbs := by rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          _ = (ternaryQuad a b c d e f dv * xi -
                ternaryQuadPolar a b c d e f x dv * dvi).natAbs := by rw [heq]
          _ ≤ (ternaryQuad a b c d e f dv * xi).natAbs +
                (ternaryQuadPolar a b c d e f x dv * dvi).natAbs := Int.natAbs_sub_le _ _
          _ = (ternaryQuad a b c d e f dv).natAbs * xi.natAbs +
                (ternaryQuadPolar a b c d e f x dv).natAbs * dvi.natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul]
          _ ≤ (6 * H * tripleSup dv ^ 2) * X + (12 * H * X * tripleSup dv) * tripleSup dv :=
              Nat.add_le_add (Nat.mul_le_mul hQdv hxi) (Nat.mul_le_mul hBdv hdvi)
          _ = 18 * H * X * tripleSup dv ^ 2 := by ring
      have hsq : N ^ 2 * tripleSup dv ^ 2 ≤ X ^ 2 := by
        have h1 : (N * tripleSup dv) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (le_of_lt hdv_sup) 2
        rwa [mul_pow] at h1
      have h18_lt : 18 * H < N ^ 2 := by
        have hNsq : N ^ 2 = 25 * H * H + 10 * H + 1 := by simp only [N]; ring
        rcases Nat.eq_zero_or_pos H with hH0 | hHpos
        · rw [hH0] at hNsq ⊢; omega
        · have : 8 * H ≤ 25 * H * H := by nlinarith
          omega
      have hmul_lt : N ^ 2 * X ^ 2 * zi.natAbs < N ^ 2 * X ^ 2 * X := by
        calc N ^ 2 * X ^ 2 * zi.natAbs
            = N ^ 2 * (X ^ 2 * zi.natAbs) := by ring
          _ ≤ N ^ 2 * (18 * H * X * tripleSup dv ^ 2) := Nat.mul_le_mul_left _ hstep
          _ = 18 * H * X * (N ^ 2 * tripleSup dv ^ 2) := by ring
          _ ≤ 18 * H * X * X ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = (18 * H) * (X ^ 2 * X) := by ring
          _ < N ^ 2 * (X ^ 2 * X) :=
              Nat.mul_lt_mul_of_pos_right h18_lt (Nat.mul_pos (Nat.pow_pos hX_pos) hX_pos)
          _ = N ^ 2 * X ^ 2 * X := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    have hz_lt : tripleSup z < X := by
      unfold tripleSup
      have h0 := hz_coord_lt 0
      have h1 := hz_coord_lt 1
      have h2 := hz_coord_lt 2
      dsimp only at h0 h1 h2
      omega
    exact ⟨z, hz_ne, hz_zero, hz_lt⟩

/-- **Cassels's Theorem (1955) / Poulakis Lemma 3.5**:
If an integral ternary quadratic form `G(X, Y, Z) = a X² + b X Y + c Y² + d X Z + e Y Z + f Z²`
has any nontrivial integer zero, then it has a nontrivial integer zero `P` with
`max(|P.1|, |P.2.1|, |P.2.2|) ≤ (5 * quadFormHeight a b c d e f + 1) ^ 2`. -/
theorem cassels_ternaryQuad_small_zero (a b c d e f : ℤ)
    (p : ℤ × ℤ × ℤ) (hp_ne : p ≠ (0, 0, 0))
    (hp_zero : ternaryQuad a b c d e f p = 0) :
    ∃ P : ℤ × ℤ × ℤ, P ≠ (0, 0, 0) ∧
      ternaryQuad a b c d e f P = 0 ∧
      tripleSup P ≤ (5 * quadFormHeight a b c d e f + 1) ^ 2 := by
  -- Strong induction on `n = tripleSup p`
  suffices h : ∀ n : ℕ, ∀ (a b c d e f : ℤ) (p : ℤ × ℤ × ℤ),
      tripleSup p = n → p ≠ (0, 0, 0) → ternaryQuad a b c d e f p = 0 →
      ∃ P : ℤ × ℤ × ℤ, P ≠ (0, 0, 0) ∧
        ternaryQuad a b c d e f P = 0 ∧
        tripleSup P ≤ (5 * quadFormHeight a b c d e f + 1) ^ 2 from
    h (tripleSup p) a b c d e f p rfl hp_ne hp_zero
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c d e f p hsup hp_ne hp_zero
    by_cases hle : tripleSup p ≤ (5 * quadFormHeight a b c d e f + 1) ^ 2
    · exact ⟨p, hp_ne, hp_zero, hle⟩
    · have hbig : (5 * quadFormHeight a b c d e f + 1) ^ 2 < tripleSup p := Nat.lt_of_not_le hle
      -- Permute coordinates so the largest coordinate is first, and orient it positive
      rcases p with ⟨x0, x1, x2⟩
      by_cases h0 : x0.natAbs = tripleSup (x0, x1, x2)
      · -- Coordinate 0 is maximal
        set s : ℤ := if 0 ≤ x0 then 1 else -1
        have hs0 : s * x0 = (tripleSup (x0, x1, x2) : ℤ) := by
          simp only [s]; split_ifs with hnn <;> omega
        let q : ℤ × ℤ × ℤ := (s * x0, s * x1, s * x2)
        have hq_sup : tripleSup q = tripleSup (x0, x1, x2) := by
          simp only [q, tripleSup, Int.natAbs_mul, s]
          split_ifs <;> simp
        have hq_zero : ternaryQuad a b c d e f q = 0 := by
          have hsc := ternaryQuad_scale a b c d e f s (x0, x1, x2)
          simpa [q, hp_zero] using hsc
        obtain ⟨x', hx'_ne, hx'_zero, hx'_lt⟩ :=
          cassels_descent_first a b c d e f q hq_zero (by rwa [hq_sup]) (by rwa [hq_sup])
        exact ih (tripleSup x') (by rw [← hsup, ← hq_sup]; exact hx'_lt) a b c d e f x' rfl hx'_ne hx'_zero
      · by_cases h1 : x1.natAbs = tripleSup (x0, x1, x2)
        · -- Coordinate 1 is maximal: swap (0, 1) ↔ (c, b, a, e, d, f)
          set s : ℤ := if 0 ≤ x1 then 1 else -1
          have hs1 : s * x1 = (tripleSup (x0, x1, x2) : ℤ) := by
            simp only [s]; split_ifs with hnn <;> omega
          let q : ℤ × ℤ × ℤ := (s * x1, s * x0, s * x2)
          have hq_sup : tripleSup q = tripleSup (x0, x1, x2) := by
            simp only [q, tripleSup, Int.natAbs_mul, s]
            split_ifs <;> (simp only [Int.natAbs_one, Int.natAbs_neg, one_mul]; omega)
          have hH_eq : quadFormHeight c b a e d f = quadFormHeight a b c d e f := by
            unfold quadFormHeight; ac_rfl
          have hq_zero : ternaryQuad c b a e d f q = 0 := by
            have hswap : ternaryQuad c b a e d f (x1, x0, x2) = ternaryQuad a b c d e f (x0, x1, x2) := by
              unfold ternaryQuad; dsimp only; ring
            have hsc := ternaryQuad_scale c b a e d f s (x1, x0, x2)
            simpa [q, hswap, hp_zero] using hsc
          obtain ⟨x', hx'_ne, hx'_zero, hx'_lt⟩ :=
            cassels_descent_first c b a e d f q hq_zero (by rwa [hq_sup]) (by rwa [hH_eq, hq_sup])
          let x'' : ℤ × ℤ × ℤ := (x'.2.1, x'.1, x'.2.2)
          have hx''_ne : x'' ≠ (0, 0, 0) := by
            intro h; apply hx'_ne; rcases x' with ⟨u, v, w⟩; simp only [x'', Prod.mk.injEq] at h ⊢; tauto
          have hx''_zero : ternaryQuad a b c d e f x'' = 0 := by
            have hswap : ternaryQuad a b c d e f x'' = ternaryQuad c b a e d f x' := by
              rcases x' with ⟨u, v, w⟩; unfold ternaryQuad x''; dsimp only; ring
            rw [hswap, hx'_zero]
          have hx''_sup : tripleSup x'' = tripleSup x' := by
            rcases x' with ⟨u, v, w⟩; unfold tripleSup x''; dsimp only; omega
          exact ih (tripleSup x'') (by rw [hx''_sup, ← hsup, ← hq_sup]; exact hx'_lt)
            a b c d e f x'' rfl hx''_ne hx''_zero
        · -- Coordinate 2 is maximal: swap (0, 2) ↔ (f, e, c, d, b, a)
          have h2 : x2.natAbs = tripleSup (x0, x1, x2) := by
            unfold tripleSup at h0 h1 ⊢; dsimp only at h0 h1 ⊢; omega
          set s : ℤ := if 0 ≤ x2 then 1 else -1
          have hs2 : s * x2 = (tripleSup (x0, x1, x2) : ℤ) := by
            simp only [s]; split_ifs with hnn <;> omega
          let q : ℤ × ℤ × ℤ := (s * x2, s * x1, s * x0)
          have hq_sup : tripleSup q = tripleSup (x0, x1, x2) := by
            simp only [q, tripleSup, Int.natAbs_mul, s]
            split_ifs <;> (simp only [Int.natAbs_one, Int.natAbs_neg, one_mul]; omega)
          have hH_eq : quadFormHeight f e c d b a = quadFormHeight a b c d e f := by
            unfold quadFormHeight; ac_rfl
          have hq_zero : ternaryQuad f e c d b a q = 0 := by
            have hswap : ternaryQuad f e c d b a (x2, x1, x0) = ternaryQuad a b c d e f (x0, x1, x2) := by
              unfold ternaryQuad; dsimp only; ring
            have hsc := ternaryQuad_scale f e c d b a s (x2, x1, x0)
            simpa [q, hswap, hp_zero] using hsc
          obtain ⟨x', hx'_ne, hx'_zero, hx'_lt⟩ :=
            cassels_descent_first f e c d b a q hq_zero (by rwa [hq_sup]) (by rwa [hH_eq, hq_sup])
          let x'' : ℤ × ℤ × ℤ := (x'.2.2, x'.2.1, x'.1)
          have hx''_ne : x'' ≠ (0, 0, 0) := by
            intro h; apply hx'_ne; rcases x' with ⟨u, v, w⟩; simp only [x'', Prod.mk.injEq] at h ⊢; tauto
          have hx''_zero : ternaryQuad a b c d e f x'' = 0 := by
            have hswap : ternaryQuad a b c d e f x'' = ternaryQuad f e c d b a x' := by
              rcases x' with ⟨u, v, w⟩; unfold ternaryQuad x''; dsimp only; ring
            rw [hswap, hx'_zero]
          have hx''_sup : tripleSup x'' = tripleSup x' := by
            rcases x' with ⟨u, v, w⟩; unfold tripleSup x''; dsimp only; omega
          exact ih (tripleSup x'') (by rw [hx''_sup, ← hsup, ← hq_sup]; exact hx'_lt)
            a b c d e f x'' rfl hx''_ne hx''_zero

/-! ### 2. Lemma 4 for Degree-1 Lines -/

lemma evalInt_of_totalDegree_le_one {g : IntBivPoly} (hg : g.totalDegree ≤ 1) (x y : ℤ) :
    evalInt g x y = coeffIJ g 0 0 + coeffIJ g 1 0 * x + coeffIJ g 0 1 * y := by
  classical
  unfold evalInt
  rw [MvPolynomial.eval_eq']
  have hsub : g.support ⊆ {monomialExp 0 0, monomialExp 1 0, monomialExp 0 1} := by
    intro e he
    have hdeg := le_trans (MvPolynomial.le_totalDegree he) hg
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    have hcases : (e 0 = 0 ∧ e 1 = 0) ∨ (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]; left
      ext k; fin_cases k <;> simp [monomialExp, h0, h1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right; left
      ext k; fin_cases k <;> simp [monomialExp, h0, h1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; right; right
      ext k; fin_cases k <;> simp [monomialExp, h0, h1]
  have h01 : monomialExp 0 0 ≠ monomialExp 1 0 := by
    intro h; have := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h; simp [monomialExp] at this
  have h02 : monomialExp 0 0 ≠ monomialExp 0 1 := by
    intro h; have := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h; simp [monomialExp] at this
  have h12 : monomialExp 1 0 ≠ monomialExp 0 1 := by
    intro h; have := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h; simp [monomialExp] at this
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp only [Fin.prod_univ_two, coeffIJ, monomialExp, Finsupp.add_apply, Finsupp.single_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp; ring
  · intro e _ he
    rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]

/-- **Lemma 4 for Degree-1 Lines**:
Every `g ∈ ℤ[X, Y]` of total degree `1` with `1 ≤ deg_X g`, `1 ≤ deg_Y g`, and an integer zero
admits a `CanonicalParam g` (of type `singleLinear`, degree `m = 1`, `C = V`) whose bit-size is
linear in `maxCoeff2 g` and whose coprime integer image covers **every** integer zero of `g`. -/
theorem canonicalParam_of_line (g : IntBivPoly)
    (hdeg : g.totalDegree ≤ 1)
    (hx_deg : 1 ≤ g.degreeOf 0) (hy_deg : 1 ≤ g.degreeOf 1)
    (hzero : ∃ x₀ y₀ : ℤ, evalInt g x₀ y₀ = 0) :
    ∃ cp : CanonicalParam g,
      cp.bitSize ≤ 6 * (maxCoeff2 g).size + 12 ∧
      ∀ x y : ℤ, evalInt g x y = 0 →
        ∃ u v : ℤ, IsCoprime u v ∧
          evalInt cp.C u v ≠ 0 ∧
          evalInt cp.C u v ∣ evalInt cp.A u v ∧
          evalInt cp.C u v ∣ evalInt cp.B u v ∧
          x = evalInt cp.A u v / evalInt cp.C u v ∧
          y = evalInt cp.B u v / evalInt cp.C u v := by
  set α : ℤ := coeffIJ g 1 0
  set β : ℤ := coeffIJ g 0 1
  set γ : ℤ := coeffIJ g 0 0
  have hα0 : α ≠ 0 := by
    intro h0
    have hdeg0 : g.degreeOf 0 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.le_zero]
      apply Finset.sup_le
      intro e he
      have hd := le_trans (MvPolynomial.le_totalDegree he) hdeg
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
      by_cases he0 : e 0 = 0
      · omega
      · have he1 : e 1 = 0 := by omega
        have he_eq : e = monomialExp 1 0 := by
          ext k; fin_cases k <;> simp [monomialExp] <;> omega
        rw [he_eq] at he
        exact absurd h0 (MvPolynomial.mem_support_iff.mp he)
    omega
  have hβ0 : β ≠ 0 := by
    intro h0
    have hdeg1 : g.degreeOf 1 = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup, ← Nat.le_zero]
      apply Finset.sup_le
      intro e he
      have hd := le_trans (MvPolynomial.le_totalDegree he) hdeg
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
      by_cases he1 : e 1 = 0
      · omega
      · have he0 : e 0 = 0 := by omega
        have he_eq : e = monomialExp 0 1 := by
          ext k; fin_cases k <;> simp [monomialExp] <;> omega
        rw [he_eq] at he
        exact absurd h0 (MvPolynomial.mem_support_iff.mp he)
    omega
  rcases hzero with ⟨x₀, y₀, hxy0⟩
  have hline0 : γ + α * x₀ + β * y₀ = 0 := by
    rw [evalInt_of_totalDegree_le_one hdeg] at hxy0; exact hxy0
  set d : ℕ := Int.gcd α β
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hα0 (Int.gcd_eq_zero_iff.mp h).1)
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  obtain ⟨p, hp⟩ : (d : ℤ) ∣ α := Int.gcd_dvd_left α β
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ β := Int.gcd_dvd_right α β
  have hp0 : p ≠ 0 := fun h => hα0 (by simp [hp, h])
  have hq0 : q ≠ 0 := fun h => hβ0 (by simp [hq, h])
  have hcop_pq : IsCoprime p q := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    have hmul : Int.gcd ((d : ℤ) * p) ((d : ℤ) * q) = d * Int.gcd p q := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [← hp, ← hq] at hmul
    exact (Nat.mul_left_cancel hd_pos (by simpa [d] using hmul)).symm
  -- Reduce base point `(x₀, y₀)` to `(x₁, y₁)` with `0 ≤ x₁ < |q| ≤ |β|` and `|y₁| ≤ maxCoeff2 g`
  set x₁ : ℤ := x₀ % q
  set y₁ : ℤ := y₀ + p * (x₀ / q)
  have hline1 : γ + α * x₁ + β * y₁ = 0 := by
    have hdiv : q * (x₀ / q) + x₀ % q = x₀ := by rw [Int.emod_def]; ring
    simp only [x₁, y₁]
    linear_combination hline0 + (x₀ / q) * p * hq - (x₀ / q) * q * hp + α * hdiv - α * x₀
  have hHα : α.natAbs ≤ maxCoeff2 g := natAbs_coeff_le_maxCoeff2 g _
  have hHβ : β.natAbs ≤ maxCoeff2 g := natAbs_coeff_le_maxCoeff2 g _
  have hHγ : γ.natAbs ≤ maxCoeff2 g := natAbs_coeff_le_maxCoeff2 g _
  have hp_le : p.natAbs ≤ maxCoeff2 g := by
    have : d * p.natAbs = α.natAbs := by rw [hp, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (Nat.le_mul_of_pos_left _ hd_pos) (le_of_eq_of_le this hHα)
  have hq_le : q.natAbs ≤ maxCoeff2 g := by
    have : d * q.natAbs = β.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
    exact le_trans (Nat.le_mul_of_pos_left _ hd_pos) (le_of_eq_of_le this hHβ)
  have hx₁_nn : 0 ≤ x₁ := Int.emod_nonneg x₀ hq0
  have hx₁_lt : x₁ < (q.natAbs : ℤ) := Int.emod_lt x₀ hq0
  have hx₁_le : x₁.natAbs ≤ maxCoeff2 g := by omega
  have hy₁_le : y₁.natAbs ≤ maxCoeff2 g := by
    have h1 : β * y₁ = -(γ + α * x₁) := by linarith
    have h2 : β.natAbs * y₁.natAbs ≤ γ.natAbs + α.natAbs * x₁.natAbs := by
      calc β.natAbs * y₁.natAbs
          = (β * y₁).natAbs := (Int.natAbs_mul _ _).symm
        _ = (γ + α * x₁).natAbs := by rw [h1, Int.natAbs_neg]
        _ ≤ γ.natAbs + (α * x₁).natAbs := Int.natAbs_add_le _ _
        _ = γ.natAbs + α.natAbs * x₁.natAbs := by rw [Int.natAbs_mul]
    have hx₁_le' : x₁.natAbs + 1 ≤ β.natAbs := by
      have : x₁.natAbs < q.natAbs := by omega
      have : q.natAbs ≤ β.natAbs := by
        have hmul : d * q.natAbs = β.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        exact le_trans (Nat.le_mul_of_pos_left _ hd_pos) (le_of_eq hmul)
      omega
    have h3 : β.natAbs * y₁.natAbs ≤ β.natAbs * maxCoeff2 g := by
      calc β.natAbs * y₁.natAbs
          ≤ maxCoeff2 g + maxCoeff2 g * x₁.natAbs :=
            le_trans h2 (Nat.add_le_add hHγ (Nat.mul_le_mul_right _ hHα))
        _ = (x₁.natAbs + 1) * maxCoeff2 g := by ring
        _ ≤ β.natAbs * maxCoeff2 g := Nat.mul_le_mul_right _ hx₁_le'
    exact Nat.le_of_mul_le_mul_left h3 (Int.natAbs_pos.mpr hβ0)
  -- Build `CanonicalParam g` with `A = q U + x₁ V`, `B = -p U + y₁ V`, `C = V`
  let A : IntBivPoly := MvPolynomial.C q * varX + MvPolynomial.C x₁ * varY
  let B : IntBivPoly := MvPolynomial.C (-p) * varX + MvPolynomial.C y₁ * varY
  let C : IntBivPoly := varY
  have hA_eval : ∀ u v : ℤ, evalInt A u v = q * u + x₁ * v := by
    intro u v; simp [A, evalInt, varX, varY]
  have hB_eval : ∀ u v : ℤ, evalInt B u v = -p * u + y₁ * v := by
    intro u v; simp [B, evalInt, varX, varY]
  have hC_eval : ∀ u v : ℤ, evalInt C u v = v := by
    intro u v; simp [C, evalInt, varY]
  have hA_hom : A.IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) q).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) x₁).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [A, varX, varY] using h1.add h2
  have hB_hom : B.IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) (-p)).mul (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) y₁).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    simpa [B, varX, varY] using h1.add h2
  have hC_hom : C.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)
  have hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0 := by
    intro u v hv hdivA hdivB
    rw [hC_eval] at hv hdivA hdivB ⊢
    obtain ⟨qx, hqx⟩ := hdivA
    obtain ⟨qy, hqy⟩ := hdivB
    rw [hqx, hqy, Int.mul_ediv_cancel_left _ hv, Int.mul_ediv_cancel_left _ hv]
    rw [evalInt_of_totalDegree_le_one hdeg]
    apply mul_left_cancel₀ hv
    have hAx : v * qx = q * u + x₁ * v := by rw [← hqx, hA_eval]
    have hBy : v * qy = -p * u + y₁ * v := by rw [← hqy, hB_eval]
    calc v * (γ + α * qx + β * qy)
        = γ * v + α * (v * qx) + β * (v * qy) := by ring
      _ = γ * v + α * (q * u + x₁ * v) + β * (-p * u + y₁ * v) := by rw [hAx, hBy]
      _ = (γ + α * x₁ + β * y₁) * v + (α * q - β * p) * u := by ring
      _ = 0 * v + ((d : ℤ) * p * q - (d : ℤ) * q * p) * u := by rw [hline1, hp, hq]
      _ = v * 0 := by ring
  have hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → v ∣ q := by
    intro u v hcop hdivA _
    rw [hC_eval] at hdivA
    have h1 := dvd_eval_one_zero_of_homog hA_hom hcop hdivA
    simpa [hA_eval] using h1
  have hnc : ∀ (v M u₀ : ℤ), v ≠ 0 → M ≠ 0 →
      ∃ t₁ t₂ : ℤ,
        evalInt A (M * t₁ + u₀) v ≠ evalInt A (M * t₂ + u₀) v ∨
        evalInt B (M * t₁ + u₀) v ≠ evalInt B (M * t₂ + u₀) v := by
    intro v M u₀ _ hM
    refine ⟨0, 1, Or.inl ?_⟩
    simp only [hA_eval]
    intro heq
    have : q * M = 0 := by linarith
    exact mul_ne_zero hq0 hM this
  let cp : CanonicalParam g :=
    { m := 1
      hm := le_rfl
      A := A
      B := B
      C := C
      hA_deg := hA_hom.totalDegree_le
      hB_deg := hB_hom.totalDegree_le
      hC_deg := hC_hom.totalDegree_le
      hon := hon
      denom := .singleLinear 1 q (by norm_num) hq0
        (fun u v => by rw [hC_eval]; ring) hbez hnc }
  have hmaxA : maxCoeff2 A ≤ maxCoeff2 g := by
    change A.support.sup (fun e => (A.coeff e).natAbs) ≤ maxCoeff2 g
    apply Finset.sup_le
    intro e _
    simp only [A, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, varX, varY,
      MvPolynomial.coeff_X']
    split_ifs with h1 h2
    · exfalso; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) (h1.trans h2.symm); simp at this
    · simpa using hq_le
    · simpa using hx₁_le
    · simp
  have hmaxB : maxCoeff2 B ≤ maxCoeff2 g := by
    change B.support.sup (fun e => (B.coeff e).natAbs) ≤ maxCoeff2 g
    apply Finset.sup_le
    intro e _
    simp only [B, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, varX, varY,
      MvPolynomial.coeff_X']
    split_ifs with h1 h2
    · exfalso; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) (h1.trans h2.symm); simp at this
    · simpa [Int.natAbs_neg] using hp_le
    · simpa using hy₁_le
    · simp
  have hbits : cp.bitSize ≤ 6 * (maxCoeff2 g).size + 12 := by
    simp only [cp, CanonicalParam.bitSize, CanonicalDenom.paramBitSize]
    have h1 : (maxCoeff2 A).size ≤ (maxCoeff2 g).size := Nat.size_le_size hmaxA
    have h2 : (maxCoeff2 B).size ≤ (maxCoeff2 g).size := Nat.size_le_size hmaxB
    have h3 : q.natAbs.size ≤ (maxCoeff2 g).size := Nat.size_le_size hq_le
    have h4 : (1 : ℤ).natAbs.size = 1 := by decide
    omega
  refine ⟨cp, hbits, ?_⟩
  intro x y hxy
  rw [evalInt_of_totalDegree_le_one hdeg] at hxy
  have hdiff : p * (x - x₁) = -q * (y - y₁) := by
    apply mul_left_cancel₀ hdZ
    calc (d : ℤ) * (p * (x - x₁))
        = α * (x - x₁) := by rw [hp]; ring
      _ = -β * (y - y₁) := by linarith
      _ = (d : ℤ) * (-q * (y - y₁)) := by rw [hq]; ring
  have hq_dvd : q ∣ x - x₁ := by
    have : q ∣ p * (x - x₁) := ⟨-(y - y₁), by linarith⟩
    exact hcop_pq.symm.dvd_of_dvd_mul_left this
  obtain ⟨u, hu⟩ := hq_dvd
  have hy_eq : y - y₁ = -p * u := by
    apply mul_left_cancel₀ hq0
    rw [hu] at hdiff; linarith
  refine ⟨u, 1, isCoprime_one_right, by simp [cp, hC_eval], by simp [cp, hC_eval],
    by simp [cp, hC_eval], ?_, ?_⟩
  · simp only [cp, hA_eval, hC_eval, mul_one, Int.ediv_one]; linarith
  · simp only [cp, hB_eval, hC_eval, mul_one, Int.ediv_one]; linarith

end Smale5
