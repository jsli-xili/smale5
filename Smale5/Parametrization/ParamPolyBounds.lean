/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.ParamRealQuad

/-! # Polynomial bounds for the witnesses

Degree and coefficient bounds for the canonical forms give polynomial bounds for the
encoded witnesses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Smale5.Machine

namespace Smale5

/-! ### 8. Completeness from Any `CanonicalParam` -/

/-- **Canonical Parametrization Completeness (All 4 Cases of Lemma 4)**:
Given any `g ∣ f` with a `CanonicalParam g` and a coprime `(u₀, v₀)` producing an integer point:
- In all 4 cases, there is an explicit bitstring witness `w` accepted by `feasibilityVerifyBits`.
- In cases (1) and (4) (the infinite cases), there is an explicit bitstring witness `w` accepted
  by `infinitudeVerifyBits` (and in cases (2) and (3), only finitely many integer points are
  covered by coprime `(u, v)`). -/
theorem feasibility_witness_of_canonicalParam {f g : IntBivPoly} (hdvd : g ∣ f)
    (cp : CanonicalParam g) {u₀ v₀ : ℤ}
    (hcop : IsCoprime u₀ v₀) (hC0 : evalInt cp.C u₀ v₀ ≠ 0)
    (hdivA : evalInt cp.C u₀ v₀ ∣ evalInt cp.A u₀ v₀)
    (hdivB : evalInt cp.C u₀ v₀ ∣ evalInt cp.B u₀ v₀) :
    ∃ w : List Bool, feasibilityVerifyBits (Smale5.encodeDense f) w = true := by
  cases hden : cp.denom with
  | singleLinear c K hc hK hC hbez hnc =>
    obtain ⟨P, Q, _, _, _, _, _, hfeas⟩ :=
      witness_of_singleLinear hdvd cp.hA_deg cp.hB_deg cp.hon hc hK hC hbez hnc hcop hC0 hdivA hdivB
    exact ⟨true :: false :: encodeAffineLineWitness f P Q, hfeas⟩
  | splitLinear c Ku Kv a b hc hKu hKv ha hb hab hC hbez =>
    obtain ⟨_, _, hfeas⟩ :=
      witness_of_splitLinear hdvd cp.hA_deg cp.hB_deg cp.hon hKu hKv hbez hcop hC0 hdivA hdivB
    exact ⟨false :: encodePointWitness f (evalInt cp.A u₀ v₀ / evalInt cp.C u₀ v₀)
      (evalInt cp.B u₀ v₀ / evalInt cp.C u₀ v₀), hfeas⟩
  | imagQuad c D K e hc hD hK he hC hbez =>
    obtain ⟨_, _, hfeas⟩ :=
      witness_of_imagQuad hdvd cp.hA_deg cp.hB_deg cp.hon hD hK hbez hcop hC0 hdivA hdivB
    exact ⟨false :: encodePointWitness f (evalInt cp.A u₀ v₀ / evalInt cp.C u₀ v₀)
      (evalInt cp.B u₀ v₀ / evalInt cp.C u₀ v₀), hfeas⟩
  | realQuad c D K e hc hD hnonsq hK he hC hbez hnc =>
    obtain ⟨pw, _, _, _, _, _, _, _, _, _, _, hfeas⟩ :=
      witness_of_realQuad hdvd cp.hA_deg cp.hB_deg cp.hon hc hD hnonsq hK he hC hbez hnc hcop hC0 hdivA hdivB
    exact ⟨true :: true :: encodePellWitness f pw, hfeas⟩

/-! ### 9. Finiteness of Cases (2) and (3), Explicit Polynomial Witness Lengths, Soundness and Completeness -/

/-- **Case (2) Finiteness (`C = c * U^a * V^b`)**: coprime `(u, v)` yielding integer points
lie in the finite box `[-|Ku|, |Ku|] × [-|Kv|, |Kv|]`, so they produce only finitely many
integer points on `g`. -/
theorem finite_intPoints_of_splitLinear {A B C : IntBivPoly}
    {Ku Kv : ℤ} (hKu : Ku ≠ 0) (hKv : Kv ≠ 0)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → u ∣ Ku ∧ v ∣ Kv) :
    ({ p : ℤ × ℤ | ∃ u v : ℤ, IsCoprime u v ∧ evalInt C u v ≠ 0 ∧
      evalInt C u v ∣ evalInt A u v ∧ evalInt C u v ∣ evalInt B u v ∧
      p.1 = evalInt A u v / evalInt C u v ∧ p.2 = evalInt B u v / evalInt C u v }).Finite := by
  let box : Set (ℤ × ℤ) :=
    (Set.Icc (-(Ku.natAbs : ℤ)) (Ku.natAbs : ℤ)) ×ˢ (Set.Icc (-(Kv.natAbs : ℤ)) (Kv.natAbs : ℤ))
  have hbox_fin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let φ : ℤ × ℤ → ℤ × ℤ := fun q =>
    (evalInt A q.1 q.2 / evalInt C q.1 q.2, evalInt B q.1 q.2 / evalInt C q.1 q.2)
  refine (hbox_fin.image φ).subset ?_
  rintro ⟨x, y⟩ ⟨u, v, hcop, _, hdivA, hdivB, hx, hy⟩
  have ⟨hu, hv⟩ := hbez u v hcop hdivA hdivB
  have hu_le : u.natAbs ≤ Ku.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hKu) (Int.natAbs_dvd_natAbs.mpr hu)
  have hv_le : v.natAbs ≤ Kv.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hKv) (Int.natAbs_dvd_natAbs.mpr hv)
  refine ⟨(u, v), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
  exact Prod.ext hx.symm hy.symm

/-- **Case (3) Finiteness (`C = c * (U^2 - D V^2)^e`, `D < 0`)**: positive-definiteness confines
coprime `(u, v)` to `[-|K|, |K|]^2`, so they produce only finitely many integer points on `g`. -/
theorem finite_intPoints_of_imagQuad {A B C : IntBivPoly}
    {D K : ℤ} (hD : D < 0) (hK : K ≠ 0)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → (u ^ 2 - D * v ^ 2) ∣ K) :
    ({ p : ℤ × ℤ | ∃ u v : ℤ, IsCoprime u v ∧ evalInt C u v ≠ 0 ∧
      evalInt C u v ∣ evalInt A u v ∧ evalInt C u v ∣ evalInt B u v ∧
      p.1 = evalInt A u v / evalInt C u v ∧ p.2 = evalInt B u v / evalInt C u v }).Finite := by
  let box : Set (ℤ × ℤ) :=
    (Set.Icc (-(K.natAbs : ℤ)) (K.natAbs : ℤ)) ×ˢ (Set.Icc (-(K.natAbs : ℤ)) (K.natAbs : ℤ))
  have hbox_fin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let φ : ℤ × ℤ → ℤ × ℤ := fun q =>
    (evalInt A q.1 q.2 / evalInt C q.1 q.2, evalInt B q.1 q.2 / evalInt C q.1 q.2)
  refine (hbox_fin.image φ).subset ?_
  rintro ⟨x, y⟩ ⟨u, v, hcop, _, hdivA, hdivB, hx, hy⟩
  have hdvdK := hbez u v hcop hdivA hdivB
  have hpos : 0 ≤ u ^ 2 - D * v ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg v]
  have hleK : (u ^ 2 - D * v ^ 2).natAbs ≤ K.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hK) (Int.natAbs_dvd_natAbs.mpr hdvdK)
  have hleK_Z : u ^ 2 - D * v ^ 2 ≤ (K.natAbs : ℤ) := by omega
  have hu_le : u.natAbs ≤ K.natAbs := by
    have h1 : ((u.natAbs ^ 2 : ℕ) : ℤ) ≤ u ^ 2 - D * v ^ 2 := by
      push_cast; rw [sq_abs]; nlinarith [sq_nonneg v]
    exact le_trans (Nat.le_self_pow (by norm_num) _) (Int.ofNat_le.mp (le_trans h1 hleK_Z))
  have hv_le : v.natAbs ≤ K.natAbs := by
    have h1 : ((v.natAbs ^ 2 : ℕ) : ℤ) ≤ u ^ 2 - D * v ^ 2 := by
      push_cast; rw [sq_abs]; nlinarith [sq_nonneg u, sq_nonneg v]
    exact le_trans (Nat.le_self_pow (by norm_num) _) (Int.ofNat_le.mp (le_trans h1 hleK_Z))
  refine ⟨(u, v), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
  exact Prod.ext hx.symm hy.symm

/-- Bit-size of a `CanonicalDenom` (degree/exponent + parameter bit-lengths). -/
def CanonicalDenom.paramBitSize {m : ℕ} {A B C : IntBivPoly} : CanonicalDenom m A B C → ℕ
  | .singleLinear c K _ _ _ _ _ => c.natAbs.size + K.natAbs.size + 1
  | .splitLinear c Ku Kv a b _ _ _ _ _ _ _ _ =>
      a + b + c.natAbs.size + Ku.natAbs.size + Kv.natAbs.size + 1
  | .imagQuad c D K e _ _ _ _ _ _ =>
      e + c.natAbs.size + D.natAbs.size + K.natAbs.size + 1
  | .realQuad c D K e _ _ _ _ _ _ _ _ =>
      e + c.natAbs.size + D.natAbs.size + K.natAbs.size + 1

/-- Total bit-size of a `CanonicalParam g` (degree + coefficient bit-lengths + denominator parameters). -/
noncomputable def CanonicalParam.bitSize {g : IntBivPoly} (cp : CanonicalParam g) : ℕ :=
  cp.m + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + cp.denom.paramBitSize + 1

/-- Uniform explicit polynomial witness-length ceiling for all four Lemma 4 canonical denominators. -/
private lemma pellWitness_length_le_bound {N d m hDeg hpDeg rDeg dagLen width len : ℕ}
    (hN2 : 2 ≤ N) (hd : d ≤ N) (hm : m ≤ N) (hh : hDeg ≤ 4 * N ^ 2)
    (hhp : hpDeg ≤ 4 * N) (hr : rDeg ≤ 3 * N)
    (hdag : dagLen ≤ 4000 * N ^ 3) (hw : width ≤ 64 * N ^ 4)
    (hlen : len ≤
      4 * ((d + 1) * (d + 2) + 2 * (m + 1) * (m + 2) + (hDeg + 1) * (hDeg + 2) +
           (hpDeg + 1) * (hpDeg + 2) + 2 * (rDeg + 1) + 16 * (dagLen + 1) + 20) * (width + 1) +
      8 * (dagLen + 1) * dagLen + 4 * (d + m + hDeg + hpDeg + rDeg) + 128) :
    len + 2 ≤ 100000000 * N ^ 10 := by
  have h1 : (d + 1) * (d + 2) ≤ (N + 1) * (N + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 * (m + 1) * (m + 2) ≤ 2 * (N + 1) * (N + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  have h3 : (hDeg + 1) * (hDeg + 2) ≤ (4 * N ^ 2 + 1) * (4 * N ^ 2 + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (hpDeg + 1) * (hpDeg + 2) ≤ (4 * N + 1) * (4 * N + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hN3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN2_4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN_4 : N ≤ N ^ 4 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 4))
  have h16 : 16 ≤ N ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hN2 4)
  have he1 : (N + 1) * (N + 2) = N ^ 2 + 3 * N + 2 := by ring
  have he2 : 2 * (N + 1) * (N + 2) = 2 * N ^ 2 + 6 * N + 4 := by ring
  have he3 : (4 * N ^ 2 + 1) * (4 * N ^ 2 + 2) = 16 * N ^ 4 + 12 * N ^ 2 + 2 := by ring
  have he4 : (4 * N + 1) * (4 * N + 2) = 16 * N ^ 2 + 12 * N + 2 := by ring
  have hbig : (d + 1) * (d + 2) + 2 * (m + 1) * (m + 2) + (hDeg + 1) * (hDeg + 2) +
      (hpDeg + 1) * (hpDeg + 2) + 2 * (rDeg + 1) + 16 * (dagLen + 1) + 20 ≤ 70000 * N ^ 4 := by omega
  have hprod1 : 4 * ((d + 1) * (d + 2) + 2 * (m + 1) * (m + 2) + (hDeg + 1) * (hDeg + 2) +
      (hpDeg + 1) * (hpDeg + 2) + 2 * (rDeg + 1) + 16 * (dagLen + 1) + 20) * (width + 1) ≤
      4 * (70000 * N ^ 4) * (64 * N ^ 4 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hbig) (by omega)
  have hprod2 : 8 * (dagLen + 1) * dagLen ≤ 8 * (4000 * N ^ 3 + 1) * (4000 * N ^ 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) hdag
  have hN8 : N ^ 8 ≤ N ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN6 : N ^ 6 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN4 : N ^ 4 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN3_8 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN2_8 : N ^ 2 ≤ N ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hN_8 : N ≤ N ^ 8 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 8))
  have h256 : 256 ≤ N ^ 8 := le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_left hN2 8)
  have hexp1 : 4 * (70000 * N ^ 4) * (64 * N ^ 4 + 1) = 17920000 * N ^ 8 + 280000 * N ^ 4 := by ring
  have hexp2 : 8 * (4000 * N ^ 3 + 1) * (4000 * N ^ 3) = 128000000 * N ^ 6 + 32000 * N ^ 3 := by ring
  have hN6_10 : 16 * N ^ 6 ≤ N ^ 10 := by
    have h16 : 16 ≤ N ^ 4 := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hN2 4)
    calc 16 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ h16
      _ = N ^ 10 := by ring
  omega

def canonicalWitnessLengthBound (L S : ℕ) : ℕ :=
  100000000 * (L + S + 2) ^ 10

set_option maxHeartbeats 400000 in
/-- **Polynomial-Length Feasibility Completeness (All 4 Cases of Lemma 4)**:
Given any `g ∣ f` with a `CanonicalParam g` and a coprime `(u₀, v₀)` producing an integer point,
there is an explicit bitstring witness `w` accepted by `feasibilityVerifyBits` with length
explicitly bounded by `canonicalWitnessLengthBound (encodeDense f).length cp.bitSize`. -/
theorem feasibility_witness_poly_of_canonicalParam {f g : IntBivPoly} (hdvd : g ∣ f)
    (cp : CanonicalParam g) {u₀ v₀ : ℤ}
    (hcop : IsCoprime u₀ v₀) (hC0 : evalInt cp.C u₀ v₀ ≠ 0)
    (hdivA : evalInt cp.C u₀ v₀ ∣ evalInt cp.A u₀ v₀)
    (hdivB : evalInt cp.C u₀ v₀ ∣ evalInt cp.B u₀ v₀) :
    ∃ w : List Bool,
      w.length ≤ canonicalWitnessLengthBound (Smale5.encodeDense f).length cp.bitSize ∧
      feasibilityVerifyBits (Smale5.encodeDense f) w = true := by
  set L := (Smale5.encodeDense f).length
  set S := cp.bitSize
  set N := L + S + 2
  have hN2 : 2 ≤ N := by omega
  cases hden : cp.denom with
  | singleLinear c K hc hK hC hbez hnc =>
    obtain ⟨P, Q, hPd, hQd, hPc, hQc, _, hfeas⟩ :=
      witness_of_singleLinear hdvd cp.hA_deg cp.hB_deg cp.hon hc hK hC hbez hnc hcop hC0 hdivA hdivB
    refine ⟨true :: false :: encodeAffineLineWitness f P Q, ?_, hfeas⟩
    have hS_ge : cp.m + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + c.natAbs.size + K.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hbase_sz : (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ 5 * N ^ 2 := by
      have hle : max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs) ≤
          2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs + 1 := by omega
      refine le_trans (Nat.size_le_size hle) (le_trans (nat_size_add_le _ _) ?_)
      have h1s : (1 : ℕ).size = 1 := by decide
      have h2s : (2 : ℕ).size = 2 := by decide
      have hadd := nat_size_add_le (2 * c.natAbs * K.natAbs ^ cp.m) K.natAbs
      have hmul := le_trans (nat_size_mul_le (2 * c.natAbs) (K.natAbs ^ cp.m))
        (Nat.add_le_add (nat_size_mul_le 2 c.natAbs) (nat_size_pow_le K.natAbs cp.m))
      have hprod : cp.m * K.natAbs.size ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
      have hN2_sq : N * N = N ^ 2 := by ring
      have hN2_ge : N ≤ N ^ 2 := by nlinarith
      have hmax1 : max (2 * c.natAbs * K.natAbs ^ cp.m).size K.natAbs.size ≤ N ^ 2 + N + 3 :=
        max_le (by omega) (by omega)
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      have hmax2 : max (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs).size (1 : ℕ).size ≤ N ^ 2 + N + 4 :=
        max_le (by omega) (by omega)
      omega
    have hW_P : poly1BitWidth (max P.natDegree Q.natDegree) P ≤ 8 * N ^ 3 := by
      apply poly1BitWidth_le_of_bound _ _ _ (by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega)
      intro k _
      refine le_trans (Nat.size_le_size (hPc k)) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_pow_le _ _)) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hprod : cp.m * (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ N * (5 * N ^ 2) :=
        Nat.mul_le_mul (by omega) hbase_sz
      have hN3_eq : N * (5 * N ^ 2) = 5 * N ^ 3 := by ring
      have hN_le3 : N ≤ N ^ 3 := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega) (by norm_num))
      have hN3_ge : 8 ≤ N ^ 3 := by
        have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
      omega
    have hW_Q : poly1BitWidth (max P.natDegree Q.natDegree) Q ≤ 8 * N ^ 3 := by
      apply poly1BitWidth_le_of_bound _ _ _ (by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega)
      intro k _
      refine le_trans (Nat.size_le_size (hQc k)) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_pow_le _ _)) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hprod : cp.m * (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ N * (5 * N ^ 2) :=
        Nat.mul_le_mul (by omega) hbase_sz
      have hN3_eq : N * (5 * N ^ 2) = 5 * N ^ 3 := by ring
      have hN_le3 : N ≤ N ^ 3 := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega) (by norm_num))
      have hN3_ge : 8 ≤ N ^ 3 := by
        have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
      omega
    have hlen := encodeAffineLineWitness_length_le f P Q
    dsimp only at hlen
    set W := max L (max (poly1BitWidth (max P.natDegree Q.natDegree) P)
      (poly1BitWidth (max P.natDegree Q.natDegree) Q))
    change (encodeAffineLineWitness f P Q).length ≤
      2 * L + 2 * W + 2 * (L + 1) * (L + 2) * (W + 1) +
      2 * max P.natDegree Q.natDegree + 4 * (max P.natDegree Q.natDegree + 1) * (W + 1) + 14 at hlen
    have hW_le : W ≤ 8 * N ^ 3 := max_le (by have := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega : 1 ≤ N) (by norm_num : 1 ≤ 3)); omega) (max_le hW_P hW_Q)
    have hm_le : max P.natDegree Q.natDegree ≤ N := max_le (by omega) (by omega)
    have h1 : 2 * (L + 1) * (L + 2) * (W + 1) ≤ 2 * N * (N + 1) * (8 * N ^ 3 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)) (by omega)
    have h2 : 4 * (max P.natDegree Q.natDegree + 1) * (W + 1) ≤ 4 * (N + 1) * (8 * N ^ 3 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    have hNpow : N ^ 5 ≤ N ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN_le5 : N ≤ N ^ 5 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 5))
    have hN3_le5 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN4_le5 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN2_le5 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp1 : 2 * N * (N + 1) * (8 * N ^ 3 + 1) = 16 * N ^ 5 + 16 * N ^ 4 + 2 * N ^ 2 + 2 * N := by ring
    have hexp2 : 4 * (N + 1) * (8 * N ^ 3 + 1) = 32 * N ^ 4 + 32 * N ^ 3 + 4 * N + 4 := by ring
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega
  | splitLinear c Ku Kv a b hc hKu hKv ha hb hab hC hbez =>
    obtain ⟨hx_le, hy_le, hfeas⟩ :=
      witness_of_splitLinear hdvd cp.hA_deg cp.hB_deg cp.hon hKu hKv hbez hcop hC0 hdivA hdivB
    set x0 := evalInt cp.A u₀ v₀ / evalInt cp.C u₀ v₀
    set y0 := evalInt cp.B u₀ v₀ / evalInt cp.C u₀ v₀
    refine ⟨false :: encodePointWitness f x0 y0, ?_, hfeas⟩
    have hS_ge : cp.m + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + Ku.natAbs.size + Kv.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hbase : (max Ku.natAbs Kv.natAbs + 1).size ≤ N + 1 := by
      refine le_trans (nat_size_add_le _ _) ?_
      have h1s : (1 : ℕ).size = 1 := by decide
      have hm : (max Ku.natAbs Kv.natAbs).size ≤ N := by
        rcases le_total Ku.natAbs Kv.natAbs with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      omega
    have hx_sz : x0.natAbs.size ≤ 4 * N ^ 2 := by
      refine le_trans (Nat.size_le_size hx_le) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hpow := nat_size_pow_le (max Ku.natAbs Kv.natAbs + 1) cp.m
      have hprod : cp.m * (max Ku.natAbs Kv.natAbs + 1).size ≤ N * (N + 1) :=
        Nat.mul_le_mul (by omega) hbase
      have hexp : N * (N + 1) = N ^ 2 + N := by ring
      have hN_le2 : N ≤ N ^ 2 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 2))
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      omega
    have hy_sz : y0.natAbs.size ≤ 4 * N ^ 2 := by
      refine le_trans (Nat.size_le_size hy_le) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hpow := nat_size_pow_le (max Ku.natAbs Kv.natAbs + 1) cp.m
      have hprod : cp.m * (max Ku.natAbs Kv.natAbs + 1).size ≤ N * (N + 1) :=
        Nat.mul_le_mul (by omega) hbase
      have hexp : N * (N + 1) = N ^ 2 + N := by ring
      have hN_le2 : N ≤ N ^ 2 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 2))
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      omega
    have hlen := encodePointWitness_length_le f x0 y0
    change (encodePointWitness f x0 y0).length ≤ 4 * (L + 1) ^ 3 + 2 * x0.natAbs.size + y0.natAbs.size + 20 at hlen
    have hL3 : (L + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hN2_le : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hNpow : N ^ 3 ≤ N ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h8_le : 8 ≤ N ^ 3 := by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega
  | imagQuad c D K e hc hD hK he hC hbez =>
    obtain ⟨hx_le, hy_le, hfeas⟩ :=
      witness_of_imagQuad hdvd cp.hA_deg cp.hB_deg cp.hon hD hK hbez hcop hC0 hdivA hdivB
    set x0 := evalInt cp.A u₀ v₀ / evalInt cp.C u₀ v₀
    set y0 := evalInt cp.B u₀ v₀ / evalInt cp.C u₀ v₀
    refine ⟨false :: encodePointWitness f x0 y0, ?_, hfeas⟩
    have hS_ge : cp.m + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + K.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hbase : (K.natAbs + 1).size ≤ N + 1 := by
      refine le_trans (nat_size_add_le _ _) ?_
      have h1s : (1 : ℕ).size = 1 := by decide
      omega
    have hx_sz : x0.natAbs.size ≤ 4 * N ^ 2 := by
      refine le_trans (Nat.size_le_size hx_le) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hpow := nat_size_pow_le (K.natAbs + 1) cp.m
      have hprod : cp.m * (K.natAbs + 1).size ≤ N * (N + 1) := Nat.mul_le_mul (by omega) hbase
      have hexp : N * (N + 1) = N ^ 2 + N := by ring
      have hN_le2 : N ≤ N ^ 2 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 2))
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      omega
    have hy_sz : y0.natAbs.size ≤ 4 * N ^ 2 := by
      refine le_trans (Nat.size_le_size hy_le) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hpow := nat_size_pow_le (K.natAbs + 1) cp.m
      have hprod : cp.m * (K.natAbs + 1).size ≤ N * (N + 1) := Nat.mul_le_mul (by omega) hbase
      have hexp : N * (N + 1) = N ^ 2 + N := by ring
      have hN_le2 : N ≤ N ^ 2 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 2))
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      omega
    have hlen := encodePointWitness_length_le f x0 y0
    change (encodePointWitness f x0 y0).length ≤ 4 * (L + 1) ^ 3 + 2 * x0.natAbs.size + y0.natAbs.size + 20 at hlen
    have hL3 : (L + 1) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hN2_le : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hNpow : N ^ 3 ≤ N ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h8_le : 8 ≤ N ^ 3 := by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega
  | realQuad c D K e hc hD hnonsq hK he hC hbez hnc =>
    obtain ⟨pw, _, _, _, hpm, hph, hphp, hpr, hdag, hw, _, hfeas⟩ :=
      witness_of_realQuad hdvd cp.hA_deg cp.hB_deg cp.hon hc hD hnonsq hK he hC hbez hnc hcop hC0 hdivA hdivB
    refine ⟨true :: true :: encodePellWitness f pw, ?_, hfeas⟩
    have hS_eq : cp.m + e + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
        c.natAbs.size + D.natAbs.size + K.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hN_le : L + (cp.m + e + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
        c.natAbs.size + D.natAbs.size + K.natAbs.size + 1) + 2 ≤ N := by omega
    have hdag' : pw.dag.dagLen ≤ 4000 * N ^ 3 :=
      le_trans hdag (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 3))
    have hw' : pw.width ≤ 64 * N ^ 4 :=
      le_trans hw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 4))
    have hd_le : f.totalDegree ≤ N := le_trans (totalDegree_le_encodeDense_length f) (by omega)
    have hm_le : pw.m ≤ N := by omega
    have hh_le : pw.hDeg ≤ 4 * N ^ 2 := by
      have : f.totalDegree * max 1 cp.m ≤ N * N := Nat.mul_le_mul hd_le (by omega)
      have : N * N = N ^ 2 := by ring
      omega
    have hhp_le : pw.hpDeg ≤ 4 * N := by omega
    have hr_le : pw.rDeg ≤ 3 * N := by omega
    have hbd := pellWitness_length_le_bound hN2 hd_le hm_le hh_le hhp_le hr_le hdag' hw'
      (encodePellWitness_length_le f pw)
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega

set_option maxHeartbeats 400000 in
/-- **Polynomial-Length Infinitude Completeness (Lemma 4)**:
If a `CanonicalParam g` (for `g ∣ f`) produces infinitely many integer points from coprime `(u, v)`,
then Cases (2) `splitLinear` and (3) `imagQuad` are ruled out by `finite_intPoints_of_splitLinear`
and `finite_intPoints_of_imagQuad`, so Case (1) or (4) holds and produces an explicit bitstring
witness `w` of length `≤ canonicalWitnessLengthBound (encodeDense f).length cp.bitSize` accepted
by `infinitudeVerifyBits`. -/
theorem infinitude_witness_poly_of_canonicalParam {f g : IntBivPoly} (hdvd : g ∣ f)
    (cp : CanonicalParam g)
    (hinf : ({ p : ℤ × ℤ | ∃ u v : ℤ, IsCoprime u v ∧ evalInt cp.C u v ≠ 0 ∧
      evalInt cp.C u v ∣ evalInt cp.A u v ∧ evalInt cp.C u v ∣ evalInt cp.B u v ∧
      p.1 = evalInt cp.A u v / evalInt cp.C u v ∧ p.2 = evalInt cp.B u v / evalInt cp.C u v }).Infinite) :
    ∃ w : List Bool,
      w.length ≤ canonicalWitnessLengthBound (Smale5.encodeDense f).length cp.bitSize ∧
      infinitudeVerifyBits (Smale5.encodeDense f) w = true := by
  obtain ⟨_, u₀, v₀, hcop, hC0, hdivA, hdivB, _, _⟩ := hinf.nonempty
  set L := (Smale5.encodeDense f).length
  set S := cp.bitSize
  set N := L + S + 2
  have hN2 : 2 ≤ N := by omega
  cases hden : cp.denom with
  | singleLinear c K hc hK hC hbez hnc =>
    obtain ⟨P, Q, hPd, hQd, hPc, hQc, hinf_acc, _⟩ :=
      witness_of_singleLinear hdvd cp.hA_deg cp.hB_deg cp.hon hc hK hC hbez hnc hcop hC0 hdivA hdivB
    refine ⟨false :: encodeAffineLineWitness f P Q, ?_, hinf_acc⟩
    have hS_ge : cp.m + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size + c.natAbs.size + K.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hbase_sz : (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ 5 * N ^ 2 := by
      have hle : max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs) ≤
          2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs + 1 := by omega
      refine le_trans (Nat.size_le_size hle) (le_trans (nat_size_add_le _ _) ?_)
      have h1s : (1 : ℕ).size = 1 := by decide
      have h2s : (2 : ℕ).size = 2 := by decide
      have hadd := nat_size_add_le (2 * c.natAbs * K.natAbs ^ cp.m) K.natAbs
      have hmul := le_trans (nat_size_mul_le (2 * c.natAbs) (K.natAbs ^ cp.m))
        (Nat.add_le_add (nat_size_mul_le 2 c.natAbs) (nat_size_pow_le K.natAbs cp.m))
      have hprod : cp.m * K.natAbs.size ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
      have hN2_sq : N * N = N ^ 2 := by ring
      have hN2_ge : N ≤ N ^ 2 := by nlinarith
      have hmax1 : max (2 * c.natAbs * K.natAbs ^ cp.m).size K.natAbs.size ≤ N ^ 2 + N + 3 :=
        max_le (by omega) (by omega)
      have h4_le : 4 ≤ N ^ 2 := by have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_left hN2 2); omega
      have hmax2 : max (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs).size (1 : ℕ).size ≤ N ^ 2 + N + 4 :=
        max_le (by omega) (by omega)
      omega
    have hW_P : poly1BitWidth (max P.natDegree Q.natDegree) P ≤ 8 * N ^ 3 := by
      apply poly1BitWidth_le_of_bound _ _ _ (by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega)
      intro k _
      refine le_trans (Nat.size_le_size (hPc k)) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_pow_le _ _)) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hprod : cp.m * (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ N * (5 * N ^ 2) :=
        Nat.mul_le_mul (by omega) hbase_sz
      have hN3_eq : N * (5 * N ^ 2) = 5 * N ^ 3 := by ring
      have hN_le3 : N ≤ N ^ 3 := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega) (by norm_num))
      have hN3_ge : 8 ≤ N ^ 3 := by
        have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
      omega
    have hW_Q : poly1BitWidth (max P.natDegree Q.natDegree) Q ≤ 8 * N ^ 3 := by
      apply poly1BitWidth_le_of_bound _ _ _ (by have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega)
      intro k _
      refine le_trans (Nat.size_le_size (hQc k)) (le_trans (nat_size_mul_le _ _) ?_)
      refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) (nat_size_pow_le _ _)) ?_
      have hsq : ((cp.m + 1) ^ 2).size ≤ 2 * (cp.m + 1) + 1 :=
        le_trans (nat_size_pow_le _ 2) (by have := nat_size_le_self (cp.m + 1); omega)
      have hprod : cp.m * (max 1 (2 * c.natAbs * K.natAbs ^ cp.m + K.natAbs)).size ≤ N * (5 * N ^ 2) :=
        Nat.mul_le_mul (by omega) hbase_sz
      have hN3_eq : N * (5 * N ^ 2) = 5 * N ^ 3 := by ring
      have hN_le3 : N ≤ N ^ 3 := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega) (by norm_num))
      have hN3_ge : 8 ≤ N ^ 3 := by
        have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left hN2 3); omega
      omega
    have hlen := encodeAffineLineWitness_length_le f P Q
    dsimp only at hlen
    set W := max L (max (poly1BitWidth (max P.natDegree Q.natDegree) P)
      (poly1BitWidth (max P.natDegree Q.natDegree) Q))
    change (encodeAffineLineWitness f P Q).length ≤
      2 * L + 2 * W + 2 * (L + 1) * (L + 2) * (W + 1) +
      2 * max P.natDegree Q.natDegree + 4 * (max P.natDegree Q.natDegree + 1) * (W + 1) + 14 at hlen
    have hW_le : W ≤ 8 * N ^ 3 := max_le (by have := le_trans (by simp : N ≤ N ^ 1) (Nat.pow_le_pow_right (by omega : 1 ≤ N) (by norm_num : 1 ≤ 3)); omega) (max_le hW_P hW_Q)
    have hm_le : max P.natDegree Q.natDegree ≤ N := max_le (by omega) (by omega)
    have h1 : 2 * (L + 1) * (L + 2) * (W + 1) ≤ 2 * N * (N + 1) * (8 * N ^ 3 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)) (by omega)
    have h2 : 4 * (max P.natDegree Q.natDegree + 1) * (W + 1) ≤ 4 * (N + 1) * (8 * N ^ 3 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    have hNpow : N ^ 5 ≤ N ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN_le5 : N ≤ N ^ 5 := le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by norm_num : 1 ≤ 5))
    have hN3_le5 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN4_le5 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hN2_le5 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hexp1 : 2 * N * (N + 1) * (8 * N ^ 3 + 1) = 16 * N ^ 5 + 16 * N ^ 4 + 2 * N ^ 2 + 2 * N := by ring
    have hexp2 : 4 * (N + 1) * (8 * N ^ 3 + 1) = 32 * N ^ 4 + 32 * N ^ 3 + 4 * N + 4 := by ring
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega
  | splitLinear c Ku Kv a b hc hKu hKv ha hb hab hC hbez =>
    exact absurd (finite_intPoints_of_splitLinear hKu hKv hbez) hinf
  | imagQuad c D K e hc hD hK he hC hbez =>
    exact absurd (finite_intPoints_of_imagQuad hD hK hbez) hinf
  | realQuad c D K e hc hD hnonsq hK he hC hbez hnc =>
    obtain ⟨pw, _, _, _, hpm, hph, hphp, hpr, hdag, hw, hinf_acc, _⟩ :=
      witness_of_realQuad hdvd cp.hA_deg cp.hB_deg cp.hon hc hD hnonsq hK he hC hbez hnc hcop hC0 hdivA hdivB
    refine ⟨true :: encodePellWitness f pw, ?_, hinf_acc⟩
    have hS_eq : cp.m + e + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
        c.natAbs.size + D.natAbs.size + K.natAbs.size + 1 ≤ S := by
      simp only [S, CanonicalParam.bitSize, hden, CanonicalDenom.paramBitSize]; omega
    have hN_le : L + (cp.m + e + (maxCoeff2 cp.A).size + (maxCoeff2 cp.B).size +
        c.natAbs.size + D.natAbs.size + K.natAbs.size + 1) + 2 ≤ N := by omega
    have hdag' : pw.dag.dagLen ≤ 4000 * N ^ 3 :=
      le_trans hdag (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 3))
    have hw' : pw.width ≤ 64 * N ^ 4 :=
      le_trans hw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 4))
    have hd_le : f.totalDegree ≤ N := le_trans (totalDegree_le_encodeDense_length f) (by omega)
    have hm_le : pw.m ≤ N := by omega
    have hh_le : pw.hDeg ≤ 4 * N ^ 2 := by
      have : f.totalDegree * max 1 cp.m ≤ N * N := Nat.mul_le_mul hd_le (by omega)
      have : N * N = N ^ 2 := by ring
      omega
    have hhp_le : pw.hpDeg ≤ 4 * N := by omega
    have hr_le : pw.rDeg ≤ 3 * N := by omega
    have hbd := pellWitness_length_le_bound hN2 hd_le hm_le hh_le hhp_le hr_le hdag' hw'
      (encodePellWitness_length_le f pw)
    simp only [List.length_cons, canonicalWitnessLengthBound]
    change _ ≤ 100000000 * N ^ 10
    omega

/-- **Soundness of accepted feasibility witnesses**: any bitstring `w` accepted by
`feasibilityVerifyBits (encodeDense f)` certifies `HasIntZero f`. -/
theorem canonical_feasibility_sound (f : IntBivPoly) (w : List Bool)
    (hacc : feasibilityVerifyBits (Smale5.encodeDense f) w = true) :
    HasIntZero f := by
  have h := feasibilityVerifyBits_sound (Smale5.encodeDense f) w hacc
  rcases h with ⟨f', hdec, hzero⟩
  rw [decodeDense_encodeDense] at hdec
  exact Option.some.inj hdec ▸ hzero

/-- **Soundness of accepted infinitude witnesses**: any bitstring `w` accepted by
`infinitudeVerifyBits (encodeDense f)` certifies `HasInfinitelyManyIntZeros f`. -/
theorem canonical_infinitude_sound (f : IntBivPoly) (w : List Bool)
    (hacc : infinitudeVerifyBits (Smale5.encodeDense f) w = true) :
    HasInfinitelyManyIntZeros f := by
  have h := infinitudeVerifyBits_sound (Smale5.encodeDense f) w hacc
  rcases h with ⟨f', hdec, hinf⟩
  rw [decodeDense_encodeDense] at hdec
  exact Option.some.inj hdec ▸ hinf

end Smale5
