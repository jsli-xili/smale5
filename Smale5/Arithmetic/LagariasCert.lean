import Mathlib.Algebra.Ring.Divisibility.Basic
/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Certificates for quadratic equations with congruences

Following Lagarias, encode a representation by a binary quadratic form together with
residue conditions. A directed acyclic graph records the composition steps without
expanding their intermediate representations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-- A certified form-residue state `(a, β, c, ū, v̄, r̄, s̄)` for `X^2 - D Y^2` modulo `M`. -/
structure FormResState where
  a : ℤ
  beta : ℤ
  c : ℤ
  uBar : ℤ
  vBar : ℤ
  rBar : ℤ
  sBar : ℤ
  deriving DecidableEq

/-- Semantic validity invariant of a `FormResState`: there exists `U ∈ SL₂(ℤ)` pulling
`X^2 - D Y^2` back to `a X^2 + 2 β X Y + c Y^2` and congruent to `(ū, v̄, r̄, s̄)` mod `M`. -/
def FormResValid (D M : ℤ) (st : FormResState) : Prop :=
  ∃ u v r s : ℤ,
    u * s - v * r = 1 ∧
    u ^ 2 - D * v ^ 2 = st.a ∧
    u * r - D * v * s = st.beta ∧
    r ^ 2 - D * s ^ 2 = st.c ∧
    M ∣ (u - st.uBar) ∧
    M ∣ (v - st.vBar) ∧
    M ∣ (r - st.rBar) ∧
    M ∣ (s - st.sBar)

/-- Base state `(1, 0, -D, 1, 0, 0, 1)` is always valid. -/
theorem formResValid_base (D M : ℤ) :
    FormResValid D M ⟨1, 0, -D, 1, 0, 0, 1⟩ := by
  refine ⟨1, 0, 0, 1, by ring, by ring, by ring, by ring,
    by simp, by simp, by simp, by simp⟩

/-- Helper: congruence preservation under multiplication. -/
private theorem dvd_sub_mul_of_dvd_sub {M x x' y y' : ℤ}
    (hx : M ∣ (x - x')) (hy : M ∣ (y - y')) :
    M ∣ (x * y - x' * y') := by
  have h : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x')

/-- Unimodular `SL₂(ℤ)` transition preserves `FormResValid`. -/
theorem formResValid_unimodular (D M : ℤ) (st₁ st₂ : FormResState)
    (t11 t12 t21 t22 : ℤ)
    (h1 : FormResValid D M st₁)
    (hdet : t11 * t22 - t12 * t21 = 1)
    (ha : st₂.a = st₁.a * t11 ^ 2 + 2 * st₁.beta * t11 * t21 + st₁.c * t21 ^ 2)
    (hb : st₂.beta = st₁.a * t11 * t12 + st₁.beta * (t11 * t22 + t12 * t21) + st₁.c * t21 * t22)
    (hc : st₂.c = st₁.a * t12 ^ 2 + 2 * st₁.beta * t12 * t22 + st₁.c * t22 ^ 2)
    (hu : M ∣ (st₁.uBar * t11 + st₁.rBar * t21 - st₂.uBar))
    (hv : M ∣ (st₁.vBar * t11 + st₁.sBar * t21 - st₂.vBar))
    (hr : M ∣ (st₁.uBar * t12 + st₁.rBar * t22 - st₂.rBar))
    (hs : M ∣ (st₁.vBar * t12 + st₁.sBar * t22 - st₂.sBar)) :
    FormResValid D M st₂ := by
  obtain ⟨u, v, r, s, hUdet, hUa, hUb, hUc, hdu, hdv, hdr, hds⟩ := h1
  refine ⟨u * t11 + r * t21, v * t11 + s * t21, u * t12 + r * t22, v * t12 + s * t22,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (u * t11 + r * t21) * (v * t12 + s * t22) - (v * t11 + s * t21) * (u * t12 + r * t22)
        = (u * s - v * r) * (t11 * t22 - t12 * t21) := by ring
      _ = 1 := by rw [hUdet, hdet]; ring
  · rw [ha, ← hUa, ← hUb, ← hUc]; ring
  · rw [hb, ← hUa, ← hUb, ← hUc]; ring
  · rw [hc, ← hUa, ← hUb, ← hUc]; ring
  · have hlin : (u * t11 + r * t21) - st₂.uBar =
        (u - st₁.uBar) * t11 + (r - st₁.rBar) * t21 + (st₁.uBar * t11 + st₁.rBar * t21 - st₂.uBar) := by ring
    rw [hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdu t11) (dvd_mul_of_dvd_left hdr t21)) hu
  · have hlin : (v * t11 + s * t21) - st₂.vBar =
        (v - st₁.vBar) * t11 + (s - st₁.sBar) * t21 + (st₁.vBar * t11 + st₁.sBar * t21 - st₂.vBar) := by ring
    rw [hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdv t11) (dvd_mul_of_dvd_left hds t21)) hv
  · have hlin : (u * t12 + r * t22) - st₂.rBar =
        (u - st₁.uBar) * t12 + (r - st₁.rBar) * t22 + (st₁.uBar * t12 + st₁.rBar * t22 - st₂.rBar) := by ring
    rw [hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdu t12) (dvd_mul_of_dvd_left hdr t22)) hr
  · have hlin : (v * t12 + s * t22) - st₂.sBar =
        (v - st₁.vBar) * t12 + (s - st₁.sBar) * t22 + (st₁.vBar * t12 + st₁.sBar * t22 - st₂.sBar) := by ring
    rw [hlin]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hdv t12) (dvd_mul_of_dvd_left hds t22)) hs

/-- Gauss composition transition preserves `FormResValid`, tracking `SL₂(ℤ)` residues mod `M`
whenever `g` is invertible mod `M` (`M ∣ g * g_inv - 1`). -/
theorem formResValid_compose (D M : ℤ) (st₁ st₂ st₃ : FormResState)
    (g gInv w1 w2 w3 : ℤ)
    (h1 : FormResValid D M st₁)
    (h2 : FormResValid D M st₂)
    (hg_ne : g ≠ 0)
    (hgInv : M ∣ (g * gInv - 1))
    (hbez : w1 * st₁.a + w2 * st₂.a + w3 * (st₁.beta + st₂.beta) = g)
    (ha1 : g ∣ st₁.a)
    (ha2 : g ∣ st₂.a)
    (hb12 : g ∣ (st₁.beta + st₂.beta))
    (ha3 : g ^ 2 * st₃.a = st₁.a * st₂.a)
    (hb3 : g * st₃.beta = w1 * st₁.a * st₂.beta + w2 * st₂.a * st₁.beta + w3 * (st₁.beta * st₂.beta + D))
    (hc3 : st₃.a * st₃.c = st₃.beta ^ 2 - D)
    (ha3_ne : st₃.a ≠ 0)
    (hu3 : M ∣ (gInv * (st₁.uBar * st₂.uBar + D * st₁.vBar * st₂.vBar) - st₃.uBar))
    (hv3 : M ∣ (gInv * (st₁.uBar * st₂.vBar + st₁.vBar * st₂.uBar) - st₃.vBar))
    (hr3 : M ∣ (w1 * (st₁.uBar * st₂.rBar + D * st₁.vBar * st₂.sBar) +
                w2 * (st₁.rBar * st₂.uBar + D * st₁.sBar * st₂.vBar) +
                w3 * (st₁.rBar * st₂.rBar + D * st₁.sBar * st₂.sBar) - st₃.rBar))
    (hs3 : M ∣ (w1 * (st₁.uBar * st₂.sBar + st₁.vBar * st₂.rBar) +
                w2 * (st₁.rBar * st₂.vBar + st₁.sBar * st₂.uBar) +
                w3 * (st₁.rBar * st₂.sBar + st₁.sBar * st₂.rBar) - st₃.sBar)) :
    FormResValid D M st₃ := by
  obtain ⟨u1, v1, r1, s1, hdet1, hUa1, hUb1, hUc1, hdu1, hdv1, hdr1, hds1⟩ := h1
  obtain ⟨u2, v2, r2, s2, hdet2, hUa2, hUb2, hUc2, hdu2, hdv2, hdr2, hds2⟩ := h2
  -- Product α₁ * α₂ = X + Y √D
  set X : ℤ := u1 * u2 + D * v1 * v2
  set Y : ℤ := u1 * v2 + v1 * u2
  -- Step 1: Prove g ∣ X and g ∣ Y using the unimodular determinant u1 * s1 - v1 * r1 = 1
  have hYu1 : Y * u1 - X * v1 = v2 * st₁.a := by
    rw [← hUa1]; dsimp only [X, Y]; ring
  have hYr1 : Y * r1 - X * s1 = u2 * (st₁.beta + st₂.beta) - s2 * st₁.a - r2 * (u1 * s1 - v1 * r1) * 0 +
      (r1 * u1 * v2 + r1 * v1 * u2 - s1 * u1 * u2 - D * s1 * v1 * v2 -
        (u2 * (st₁.beta + st₂.beta) - s2 * st₁.a)) := by ring
  -- Combine the two bilinear identities to eliminate the intermediate coefficients.
  have hYr1_clean : Y * r1 - X * s1 = v2 * (st₁.beta + st₂.beta) - s2 * st₂.a := by
    have hA : (Y * r1 - X * s1) = v2 * (u1 * r1 - D * v1 * s1) - u2 * (u1 * s1 - v1 * r1) := by
      dsimp only [X, Y]; ring
    have hB : v2 * (u2 * r2 - D * v2 * s2) + u2 * (u2 * s2 - v2 * r2) = s2 * (u2 ^ 2 - D * v2 ^ 2) := by
      ring
    rw [hUb1, hdet1] at hA
    rw [hUb2, hdet2, hUa2] at hB
    linarith
  have hdvd1 : g ∣ (Y * u1 - X * v1) := by rw [hYu1]; exact dvd_mul_of_dvd_right ha1 v2
  have hdvd2 : g ∣ (Y * r1 - X * s1) := by
    rw [hYr1_clean]
    exact dvd_sub (dvd_mul_of_dvd_right hb12 v2) (dvd_mul_of_dvd_right ha2 s2)
  have hgX : g ∣ X := by
    have hXeq : X = r1 * (Y * u1 - X * v1) - u1 * (Y * r1 - X * s1) := by
      have : r1 * (Y * u1 - X * v1) - u1 * (Y * r1 - X * s1) = X * (u1 * s1 - v1 * r1) := by ring
      rw [this, hdet1, mul_one]
    rw [hXeq]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd1 r1) (dvd_mul_of_dvd_right hdvd2 u1)
  have hgY : g ∣ Y := by
    have hYeq : Y = s1 * (Y * u1 - X * v1) - v1 * (Y * r1 - X * s1) := by
      have : s1 * (Y * u1 - X * v1) - v1 * (Y * r1 - X * s1) = Y * (u1 * s1 - v1 * r1) := by ring
      rw [this, hdet1, mul_one]
    rw [hYeq]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd1 s1) (dvd_mul_of_dvd_right hdvd2 v1)
  obtain ⟨u3, hu3_eq⟩ := hgX
  obtain ⟨v3, hv3_eq⟩ := hgY
  -- Define r3, s3 directly from the bilinear combination γ₃ = w1 α₁ γ₂ + w2 γ₁ α₂ + w3 γ₁ γ₂
  set r3 : ℤ := w1 * (u1 * r2 + D * v1 * s2) + w2 * (r1 * u2 + D * s1 * v2) +
                w3 * (r1 * r2 + D * s1 * s2)
  set s3 : ℤ := w1 * (u1 * s2 + v1 * r2) + w2 * (r1 * v2 + s1 * u2) +
                w3 * (r1 * s2 + s1 * r2)
  -- Norm of α₃ = u3 + v3 √D
  have hnorm3 : u3 ^ 2 - D * v3 ^ 2 = st₃.a := by
    have hmul : g ^ 2 * (u3 ^ 2 - D * v3 ^ 2) = g ^ 2 * st₃.a := by
      rw [ha3, ← hUa1, ← hUa2]
      have h1 : g ^ 2 * (u3 ^ 2 - D * v3 ^ 2) = X ^ 2 - D * Y ^ 2 := by
        rw [hu3_eq, hv3_eq]; ring
      rw [h1]; dsimp only [X, Y]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_ne) hmul
  -- Product α₃ * γ̄₃: check real and √D parts by multiplying by g
  have hdet3 : u3 * s3 - v3 * r3 = 1 := by
    have hmul : g * (u3 * s3 - v3 * r3) = g * 1 := by
      have h1 : g * (u3 * s3 - v3 * r3) = X * s3 - Y * r3 := by
        rw [hu3_eq, hv3_eq]; ring
      rw [h1, mul_one, ← hbez, ← hUa1, ← hUa2, ← hUb1, ← hUb2]
      have hid : X * s3 - Y * r3 =
          w1 * (u1 ^ 2 - D * v1 ^ 2) * (u2 * s2 - v2 * r2) +
          w2 * (u2 ^ 2 - D * v2 ^ 2) * (u1 * s1 - v1 * r1) +
          w3 * ((u1 * r1 - D * v1 * s1) * (u2 * s2 - v2 * r2) +
                (u2 * r2 - D * v2 * s2) * (u1 * s1 - v1 * r1)) := by
        dsimp only [X, Y, r3, s3]; ring
      rw [hid, hdet1, hdet2]; ring
    exact mul_left_cancel₀ hg_ne hmul
  have hbeta3 : u3 * r3 - D * v3 * s3 = st₃.beta := by
    have hmul : g * (u3 * r3 - D * v3 * s3) = g * st₃.beta := by
      have h1 : g * (u3 * r3 - D * v3 * s3) = X * r3 - D * Y * s3 := by
        rw [hu3_eq, hv3_eq]; ring
      rw [h1, hb3, ← hUa1, ← hUa2, ← hUb1, ← hUb2]
      have hid : X * r3 - D * Y * s3 =
          w1 * (u1 ^ 2 - D * v1 ^ 2) * (u2 * r2 - D * v2 * s2) +
          w2 * (u2 ^ 2 - D * v2 ^ 2) * (u1 * r1 - D * v1 * s1) +
          w3 * ((u1 * r1 - D * v1 * s1) * (u2 * r2 - D * v2 * s2) +
                D * (u1 * s1 - v1 * r1) * (u2 * s2 - v2 * r2)) := by
        dsimp only [X, Y, r3, s3]; ring
      rw [hid, hdet1, hdet2]; ring
    exact mul_left_cancel₀ hg_ne hmul
  have hc3_eq : r3 ^ 2 - D * s3 ^ 2 = st₃.c := by
    have hmul : st₃.a * (r3 ^ 2 - D * s3 ^ 2) = st₃.a * st₃.c := by
      rw [hc3, ← hnorm3, ← hbeta3]
      have hid : (u3 ^ 2 - D * v3 ^ 2) * (r3 ^ 2 - D * s3 ^ 2) =
          (u3 * r3 - D * v3 * s3) ^ 2 - D * (u3 * s3 - v3 * r3) ^ 2 := by ring
      rw [hid, hdet3]; ring
    exact mul_left_cancel₀ ha3_ne hmul
  -- Modulo M congruences
  have hXmod : M ∣ (X - (st₁.uBar * st₂.uBar + D * st₁.vBar * st₂.vBar)) := by
    have h : X - (st₁.uBar * st₂.uBar + D * st₁.vBar * st₂.vBar) =
        (u1 * u2 - st₁.uBar * st₂.uBar) + D * (v1 * v2 - st₁.vBar * st₂.vBar) := by
      dsimp only [X]; ring
    rw [h]
    exact dvd_add (dvd_sub_mul_of_dvd_sub hdu1 hdu2)
      (dvd_mul_of_dvd_right (dvd_sub_mul_of_dvd_sub hdv1 hdv2) D)
  have hYmod : M ∣ (Y - (st₁.uBar * st₂.vBar + st₁.vBar * st₂.uBar)) := by
    have h : Y - (st₁.uBar * st₂.vBar + st₁.vBar * st₂.uBar) =
        (u1 * v2 - st₁.uBar * st₂.vBar) + (v1 * u2 - st₁.vBar * st₂.uBar) := by
      dsimp only [Y]; ring
    rw [h]
    exact dvd_add (dvd_sub_mul_of_dvd_sub hdu1 hdv2) (dvd_sub_mul_of_dvd_sub hdv1 hdu2)
  have hdu3 : M ∣ (u3 - st₃.uBar) := by
    have h : u3 - st₃.uBar =
        -(g * gInv - 1) * u3 + gInv * (X - (st₁.uBar * st₂.uBar + D * st₁.vBar * st₂.vBar)) +
        (gInv * (st₁.uBar * st₂.uBar + D * st₁.vBar * st₂.vBar) - st₃.uBar) := by
      rw [hu3_eq]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hgInv) u3)
      (dvd_mul_of_dvd_right hXmod gInv)) hu3
  have hdv3 : M ∣ (v3 - st₃.vBar) := by
    have h : v3 - st₃.vBar =
        -(g * gInv - 1) * v3 + gInv * (Y - (st₁.uBar * st₂.vBar + st₁.vBar * st₂.uBar)) +
        (gInv * (st₁.uBar * st₂.vBar + st₁.vBar * st₂.uBar) - st₃.vBar) := by
      rw [hv3_eq]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hgInv) v3)
      (dvd_mul_of_dvd_right hYmod gInv)) hv3
  have hdr3 : M ∣ (r3 - st₃.rBar) := by
    have h : r3 - st₃.rBar =
        w1 * ((u1 * r2 - st₁.uBar * st₂.rBar) + D * (v1 * s2 - st₁.vBar * st₂.sBar)) +
        w2 * ((r1 * u2 - st₁.rBar * st₂.uBar) + D * (s1 * v2 - st₁.sBar * st₂.vBar)) +
        w3 * ((r1 * r2 - st₁.rBar * st₂.rBar) + D * (s1 * s2 - st₁.sBar * st₂.sBar)) +
        (w1 * (st₁.uBar * st₂.rBar + D * st₁.vBar * st₂.sBar) +
         w2 * (st₁.rBar * st₂.uBar + D * st₁.sBar * st₂.vBar) +
         w3 * (st₁.rBar * st₂.rBar + D * st₁.sBar * st₂.sBar) - st₃.rBar) := by
      dsimp only [r3]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdu1 hdr2)
        (dvd_mul_of_dvd_right (dvd_sub_mul_of_dvd_sub hdv1 hds2) D)) w1)
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdr1 hdu2)
        (dvd_mul_of_dvd_right (dvd_sub_mul_of_dvd_sub hds1 hdv2) D)) w2))
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdr1 hdr2)
        (dvd_mul_of_dvd_right (dvd_sub_mul_of_dvd_sub hds1 hds2) D)) w3)) hr3
  have hds3 : M ∣ (s3 - st₃.sBar) := by
    have h : s3 - st₃.sBar =
        w1 * ((u1 * s2 - st₁.uBar * st₂.sBar) + (v1 * r2 - st₁.vBar * st₂.rBar)) +
        w2 * ((r1 * v2 - st₁.rBar * st₂.vBar) + (s1 * u2 - st₁.sBar * st₂.uBar)) +
        w3 * ((r1 * s2 - st₁.rBar * st₂.sBar) + (s1 * r2 - st₁.sBar * st₂.rBar)) +
        (w1 * (st₁.uBar * st₂.sBar + st₁.vBar * st₂.rBar) +
         w2 * (st₁.rBar * st₂.vBar + st₁.sBar * st₂.uBar) +
         w3 * (st₁.rBar * st₂.sBar + st₁.sBar * st₂.rBar) - st₃.sBar) := by
      dsimp only [s3]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdu1 hds2)
        (dvd_sub_mul_of_dvd_sub hdv1 hdr2)) w1)
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdr1 hdv2)
        (dvd_sub_mul_of_dvd_sub hds1 hdu2)) w2))
      (dvd_mul_of_dvd_right (dvd_add (dvd_sub_mul_of_dvd_sub hdr1 hds2)
        (dvd_sub_mul_of_dvd_sub hds1 hdr2)) w3)) hs3
  exact ⟨u3, v3, r3, s3, hdet3, hnorm3, hbeta3, hc3_eq, hdu3, hdv3, hdr3, hds3⟩

/-- Final extraction: a valid `FormResState` with `g₀^2 * st.a = lam` and
`(g₀ * st.uBar, g₀ * st.vBar) ≡ (a, b) (mod M)` yields an integer solution `(z, w)` of
`(M * z + a)^2 - D * (M * w + b)^2 = lam`. -/
theorem exists_pellCongruence_of_formResValid (D M a b lam g0 : ℤ) (st : FormResState)
    (hvalid : FormResValid D M st)
    (hlam : g0 ^ 2 * st.a = lam)
    (ha : M ∣ (g0 * st.uBar - a))
    (hb : M ∣ (g0 * st.vBar - b)) :
    ∃ z w : ℤ, (M * z + a) ^ 2 - D * (M * w + b) ^ 2 = lam := by
  obtain ⟨u, v, _, _, _, hnorm, _, _, hdu, hdv, _, _⟩ := hvalid
  have h1 : M ∣ (g0 * u - a) := by
    have : g0 * u - a = g0 * (u - st.uBar) + (g0 * st.uBar - a) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hdu g0) ha
  have h2 : M ∣ (g0 * v - b) := by
    have : g0 * v - b = g0 * (v - st.vBar) + (g0 * st.vBar - b) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hdv g0) hb
  obtain ⟨z, hz⟩ := h1
  obtain ⟨w, hw⟩ := h2
  refine ⟨z, w, ?_⟩
  have hMz : M * z + a = g0 * u := by linarith
  have hMw : M * w + b = g0 * v := by linarith
  rw [hMz, hMw]
  calc (g0 * u) ^ 2 - D * (g0 * v) ^ 2
      = g0 ^ 2 * (u ^ 2 - D * v ^ 2) := by ring
    _ = g0 ^ 2 * st.a := by rw [hnorm]
    _ = lam := hlam

end Smale5
