/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.LagariasCert
import Smale5.Machine.PointAffineVerifier

/-! # Checking a Lagarias certificate

The verifier checks the form, residue and predecessor data at each node of the
certificate graph.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Signed equality, positivity, and strict inequality in `BitPoly` -/

/-- Check `signedBitsVal x = signedBitsVal y`. -/
def signedEqBits (x y : List Bool) : List Bool :=
  signedIsZeroBits (signedSubBits x y)

theorem signedEqBits_eq (x y : List Bool) :
    signedEqBits x y = if signedBitsVal x = signedBitsVal y then [true] else [] := by
  unfold signedEqBits
  rw [signedIsZeroBits_eq, signedSubBits_val]
  by_cases h : signedBitsVal x = signedBitsVal y
  · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
  · rw [if_neg (sub_ne_zero.mpr h), if_neg h]

theorem signedEqBits_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => signedEqBits (fx v) (fy v)) :=
  signedIsZeroBits_bitPoly (signedSubBits_bitPoly hx hy)

/-- Check `0 < signedBitsVal x`. -/
def signedPosBits : List Bool → List Bool
  | [] => []
  | false :: mag => boolNot (signedIsZeroBits (false :: mag))
  | true :: _ => []

theorem signedPosBits_eq (x : List Bool) :
    signedPosBits x = if 0 < signedBitsVal x then [true] else [] := by
  cases x with
  | nil => simp [signedPosBits, signedBitsVal]
  | cons s mag =>
    cases s with
    | false =>
      simp only [signedPosBits, signedIsZeroBits_eq]
      change boolNot (if (Binary.value mag : ℤ) = 0 then [true] else []) =
        if 0 < (Binary.value mag : ℤ) then [true] else []
      split_ifs <;> first | rfl | omega
    | true =>
      change ([] : List Bool) = if 0 < -(Binary.value mag : ℤ) then [true] else []
      split_ifs <;> first | rfl | omega

theorem signedPosBits_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) :
    BitPoly (fun v => signedPosBits (fx v)) := by
  have hbr := BitPoly.cond hx
    (BitPoly.const [])
    (BitPoly.boolNot (signedIsZeroBits_bitPoly hx))
    (BitPoly.const [])
  refine BitPoly.of_eq hbr fun v => ?_
  cases h : fx v with
  | nil => rfl
  | cons b bs => cases b <;> simp [signedPosBits, h]

/-- Check `signedBitsVal x < signedBitsVal y`. -/
def signedLtBits (x y : List Bool) : List Bool :=
  signedPosBits (signedSubBits y x)

theorem signedLtBits_eq (x y : List Bool) :
    signedLtBits x y = if signedBitsVal x < signedBitsVal y then [true] else [] := by
  unfold signedLtBits
  rw [signedPosBits_eq, signedSubBits_val]
  by_cases h : signedBitsVal x < signedBitsVal y
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem signedLtBits_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => signedLtBits (fx v) (fy v)) :=
  signedPosBits_bitPoly (signedSubBits_bitPoly hy hx)

/-- Check `signedBitsVal expr = signedBitsVal M * signedBitsVal q` (witnessing `M ∣ expr`). -/
def signedDvdCheck (M expr q : List Bool) : List Bool :=
  signedEqBits expr (signedMulBits M q)

theorem signedDvdCheck_bitPoly {m : ℕ} {fM fe fq : (Fin m → List Bool) → List Bool}
    (hM : BitPoly fM) (he : BitPoly fe) (hq : BitPoly fq) :
    BitPoly (fun v => signedDvdCheck (fM v) (fe v) (fq v)) :=
  signedEqBits_bitPoly he (signedMulBits_bitPoly hM hq)

private theorem isBitTrue_boolAnd_split (a b : List Bool) (h : isBitTrue (boolAnd a b) = true) :
    isBitTrue a = true ∧ isBitTrue b = true := by
  cases a with
  | nil => simp [boolAnd, isBitTrue] at h
  | cons x _ =>
    cases x with
    | false => simp [boolAnd, isBitTrue] at h
    | true =>
      cases b with
      | nil => simp [boolAnd, isBitTrue] at h
      | cons y _ =>
        cases y with
        | false => simp [boolAnd, isBitTrue] at h
        | true => exact ⟨rfl, rfl⟩

private theorem isBitTrue_boolOr_split (a b : List Bool) (h : isBitTrue (boolOr a b) = true) :
    isBitTrue a = true ∨ isBitTrue b = true := by
  cases a with
  | nil =>
    right
    cases b with
    | nil => simp [boolOr, isBitTrue] at h
    | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢
  | cons x _ =>
    cases x with
    | false =>
      right
      cases b with
      | nil => simp [boolOr, isBitTrue] at h
      | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢
    | true => left; rfl

private theorem signedEqBits_true_iff (x y : List Bool) :
    isBitTrue (signedEqBits x y) = true ↔ signedBitsVal x = signedBitsVal y := by
  rw [signedEqBits_eq]
  split_ifs with h <;> simp [isBitTrue, h]

private theorem signedDvdCheck_dvd (M expr q : List Bool)
    (h : isBitTrue (signedDvdCheck M expr q) = true) :
    signedBitsVal M ∣ signedBitsVal expr := by
  rw [signedDvdCheck, signedEqBits_true_iff, signedMulBits_val] at h
  exact ⟨signedBitsVal q, h⟩

/-- Fixed signed constants 0, 1, 2 as bitstrings. -/
def signedZeroWord : List Bool := [false]
def signedOneWord : List Bool := [false, true]
def signedTwoWord : List Bool := [false, false, true]

theorem signedZeroWord_val : signedBitsVal signedZeroWord = 0 := by
  simp [signedZeroWord, signedBitsVal, Binary.value]

theorem signedOneWord_val : signedBitsVal signedOneWord = 1 := by
  simp [signedOneWord, signedBitsVal, Binary.value]

theorem signedTwoWord_val : signedBitsVal signedTwoWord = 2 := by
  simp [signedTwoWord, signedBitsVal, Binary.value]

/-! ### 2. Table accessors for DAG states (7 words/node) and steps (14 words/node) -/

/-- Extract the `k`-th word (`0 ≤ k < 7`) of node `iU` from `states`. -/
def stateField (wU states iU : List Bool) (k : ℕ) : List Bool :=
  sliceAt wU states (unaryMul (List.replicate 7 true) iU ++ List.replicate k true)

theorem stateField_bitPoly {m : ℕ} {fw fs fi : (Fin m → List Bool) → List Bool} (k : ℕ)
    (hw : BitPoly fw) (hs : BitPoly fs) (hi : BitPoly fi) :
    BitPoly (fun v => stateField (fw v) (fs v) (fi v) k) :=
  sliceAt_bitPoly hw hs
    (BitPoly.append (unaryMul_bitPoly (BitPoly.const (List.replicate 7 true)) hi)
      (BitPoly.const (List.replicate k true)))

theorem stateField_length_dep (wU states iU jU : List Bool) (k : ℕ)
    (h : iU.length = jU.length) :
    stateField wU states iU k = stateField wU states jU k := by
  unfold stateField
  exact sliceAt_length_dep wU wU states _ _ rfl (by simp [unaryMul, h])

/-- Extract the `k`-th word (`0 ≤ k < 14`) of node `iU` from `steps`. -/
def stepField (wU steps iU : List Bool) (k : ℕ) : List Bool :=
  sliceAt wU steps (unaryMul (List.replicate 14 true) iU ++ List.replicate k true)

theorem stepField_bitPoly {m : ℕ} {fw fs fi : (Fin m → List Bool) → List Bool} (k : ℕ)
    (hw : BitPoly fw) (hs : BitPoly fs) (hi : BitPoly fi) :
    BitPoly (fun v => stepField (fw v) (fs v) (fi v) k) :=
  sliceAt_bitPoly hw hs
    (BitPoly.append (unaryMul_bitPoly (BitPoly.const (List.replicate 14 true)) hi)
      (BitPoly.const (List.replicate k true)))

theorem stepField_length_dep (wU steps iU jU : List Bool) (k : ℕ)
    (h : iU.length = jU.length) :
    stepField wU steps iU k = stepField wU steps jU k := by
  unfold stepField
  exact sliceAt_length_dep wU wU steps _ _ rfl (by simp [unaryMul, h])

/-- Decode node `i`'s `FormResState` from `states`. -/
def decodeFormResState (wU states : List Bool) (i : ℕ) : Smale5.FormResState :=
  let iU := List.replicate i true
  { a := signedBitsVal (stateField wU states iU 0)
    beta := signedBitsVal (stateField wU states iU 1)
    c := signedBitsVal (stateField wU states iU 2)
    uBar := signedBitsVal (stateField wU states iU 3)
    vBar := signedBitsVal (stateField wU states iU 4)
    rBar := signedBitsVal (stateField wU states iU 5)
    sBar := signedBitsVal (stateField wU states iU 6) }

/-! ### 3. Base, unimodular, and compose step verifiers -/

/-- Base step check (`tag = 0`): state equals `(1, 0, -D, 1, 0, 0, 1)`. -/
def lagariasBaseCheck (wU DWord states iU : List Bool) : List Bool :=
  let a := stateField wU states iU 0
  let beta := stateField wU states iU 1
  let c := stateField wU states iU 2
  let uBar := stateField wU states iU 3
  let vBar := stateField wU states iU 4
  let rBar := stateField wU states iU 5
  let sBar := stateField wU states iU 6
  boolAnd (signedEqBits a signedOneWord)
  (boolAnd (signedEqBits beta signedZeroWord)
  (boolAnd (signedEqBits c (signedNegBits DWord))
  (boolAnd (signedEqBits uBar signedOneWord)
  (boolAnd (signedEqBits vBar signedZeroWord)
  (boolAnd (signedEqBits rBar signedZeroWord)
           (signedEqBits sBar signedOneWord))))))

theorem lagariasBaseCheck_bitPoly {m : ℕ}
    {fw fD fs fi : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hD : BitPoly fD) (hs : BitPoly fs) (hi : BitPoly fi) :
    BitPoly (fun v => lagariasBaseCheck (fw v) (fD v) (fs v) (fi v)) := by
  unfold lagariasBaseCheck
  exact BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 0 hw hs hi) (BitPoly.const _))
    (BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 1 hw hs hi) (BitPoly.const _))
    (BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 2 hw hs hi) (signedNegBits_bitPoly hD))
    (BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 3 hw hs hi) (BitPoly.const _))
    (BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 4 hw hs hi) (BitPoly.const _))
    (BitPoly.boolAnd (signedEqBits_bitPoly (stateField_bitPoly 5 hw hs hi) (BitPoly.const _))
      (signedEqBits_bitPoly (stateField_bitPoly 6 hw hs hi) (BitPoly.const _)))))))

theorem lagariasBaseCheck_sound (wU DWord MWord states : List Bool) (i : ℕ)
    (h : isBitTrue (lagariasBaseCheck wU DWord states (List.replicate i true)) = true) :
    Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states i) := by
  unfold lagariasBaseCheck at h
  obtain ⟨ha, h1⟩ := isBitTrue_boolAnd_split _ _ h
  obtain ⟨hb, h2⟩ := isBitTrue_boolAnd_split _ _ h1
  obtain ⟨hc, h3⟩ := isBitTrue_boolAnd_split _ _ h2
  obtain ⟨hu, h4⟩ := isBitTrue_boolAnd_split _ _ h3
  obtain ⟨hv, h5⟩ := isBitTrue_boolAnd_split _ _ h4
  obtain ⟨hr, hs⟩ := isBitTrue_boolAnd_split _ _ h5
  rw [signedEqBits_true_iff, signedOneWord_val] at ha hu hs
  rw [signedEqBits_true_iff, signedZeroWord_val] at hb hv hr
  rw [signedEqBits_true_iff, signedNegBits_val] at hc
  have hst : decodeFormResState wU states i = ⟨1, 0, -(signedBitsVal DWord), 1, 0, 0, 1⟩ := by
    unfold decodeFormResState
    simp only [ha, hb, hc, hu, hv, hr, hs]
  rw [hst]
  exact Smale5.formResValid_base (signedBitsVal DWord) (signedBitsVal MWord)

/-- Unimodular step check (`tag = 1`): `st₂` is obtained from valid parent `p1 < i` via `T ∈ SL₂(ℤ)`. -/
def lagariasUnimCheck (wU MWord states steps iU p1U : List Bool) : List Bool :=
  let a1 := stateField wU states p1U 0
  let b1 := stateField wU states p1U 1
  let c1 := stateField wU states p1U 2
  let u1 := stateField wU states p1U 3
  let v1 := stateField wU states p1U 4
  let r1 := stateField wU states p1U 5
  let s1 := stateField wU states p1U 6
  let a2 := stateField wU states iU 0
  let b2 := stateField wU states iU 1
  let c2 := stateField wU states iU 2
  let u2 := stateField wU states iU 3
  let v2 := stateField wU states iU 4
  let r2 := stateField wU states iU 5
  let s2 := stateField wU states iU 6
  let t11 := stepField wU steps iU 1
  let t12 := stepField wU steps iU 2
  let t21 := stepField wU steps iU 3
  let t22 := stepField wU steps iU 4
  let qu := stepField wU steps iU 5
  let qv := stepField wU steps iU 6
  let qr := stepField wU steps iU 7
  let qs := stepField wU steps iU 8
  let detOk := signedEqBits (signedSubBits (signedMulBits t11 t22) (signedMulBits t12 t21)) signedOneWord
  let aOk := signedEqBits a2
    (signedAddBits (signedAddBits (signedMulBits a1 (signedMulBits t11 t11))
      (signedMulBits signedTwoWord (signedMulBits b1 (signedMulBits t11 t21))))
      (signedMulBits c1 (signedMulBits t21 t21)))
  let bOk := signedEqBits b2
    (signedAddBits (signedAddBits (signedMulBits a1 (signedMulBits t11 t12))
      (signedMulBits b1 (signedAddBits (signedMulBits t11 t22) (signedMulBits t12 t21))))
      (signedMulBits c1 (signedMulBits t21 t22)))
  let cOk := signedEqBits c2
    (signedAddBits (signedAddBits (signedMulBits a1 (signedMulBits t12 t12))
      (signedMulBits signedTwoWord (signedMulBits b1 (signedMulBits t12 t22))))
      (signedMulBits c1 (signedMulBits t22 t22)))
  let uOk := signedDvdCheck MWord (signedSubBits (signedAddBits (signedMulBits u1 t11) (signedMulBits r1 t21)) u2) qu
  let vOk := signedDvdCheck MWord (signedSubBits (signedAddBits (signedMulBits v1 t11) (signedMulBits s1 t21)) v2) qv
  let rOk := signedDvdCheck MWord (signedSubBits (signedAddBits (signedMulBits u1 t12) (signedMulBits r1 t22)) r2) qr
  let sOk := signedDvdCheck MWord (signedSubBits (signedAddBits (signedMulBits v1 t12) (signedMulBits s1 t22)) s2) qs
  boolAnd (unaryLt p1U iU)
  (boolAnd detOk (boolAnd aOk (boolAnd bOk (boolAnd cOk (boolAnd uOk (boolAnd vOk (boolAnd rOk sOk)))))))

theorem lagariasUnimCheck_bitPoly {m : ℕ}
    {fw fM fs fst fi fp1 : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hM : BitPoly fM) (hs : BitPoly fs) (hst : BitPoly fst)
    (hi : BitPoly fi) (hp1 : BitPoly fp1) :
    BitPoly (fun v => lagariasUnimCheck (fw v) (fM v) (fs v) (fst v) (fi v) (fp1 v)) := by
  unfold lagariasUnimCheck
  have ha1 := stateField_bitPoly 0 hw hs hp1
  have hb1 := stateField_bitPoly 1 hw hs hp1
  have hc1 := stateField_bitPoly 2 hw hs hp1
  have hu1 := stateField_bitPoly 3 hw hs hp1
  have hv1 := stateField_bitPoly 4 hw hs hp1
  have hr1 := stateField_bitPoly 5 hw hs hp1
  have hs1 := stateField_bitPoly 6 hw hs hp1
  have ha2 := stateField_bitPoly 0 hw hs hi
  have hb2 := stateField_bitPoly 1 hw hs hi
  have hc2 := stateField_bitPoly 2 hw hs hi
  have hu2 := stateField_bitPoly 3 hw hs hi
  have hv2 := stateField_bitPoly 4 hw hs hi
  have hr2 := stateField_bitPoly 5 hw hs hi
  have hs2 := stateField_bitPoly 6 hw hs hi
  have ht11 := stepField_bitPoly 1 hw hst hi
  have ht12 := stepField_bitPoly 2 hw hst hi
  have ht21 := stepField_bitPoly 3 hw hst hi
  have ht22 := stepField_bitPoly 4 hw hst hi
  have hqu := stepField_bitPoly 5 hw hst hi
  have hqv := stepField_bitPoly 6 hw hst hi
  have hqr := stepField_bitPoly 7 hw hst hi
  have hqs := stepField_bitPoly 8 hw hst hi
  have hdet := signedEqBits_bitPoly (signedSubBits_bitPoly (signedMulBits_bitPoly ht11 ht22) (signedMulBits_bitPoly ht12 ht21)) (BitPoly.const signedOneWord)
  have haOk := signedEqBits_bitPoly ha2
    (signedAddBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly ha1 (signedMulBits_bitPoly ht11 ht11))
      (signedMulBits_bitPoly (BitPoly.const signedTwoWord) (signedMulBits_bitPoly hb1 (signedMulBits_bitPoly ht11 ht21))))
      (signedMulBits_bitPoly hc1 (signedMulBits_bitPoly ht21 ht21)))
  have hbOk := signedEqBits_bitPoly hb2
    (signedAddBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly ha1 (signedMulBits_bitPoly ht11 ht12))
      (signedMulBits_bitPoly hb1 (signedAddBits_bitPoly (signedMulBits_bitPoly ht11 ht22) (signedMulBits_bitPoly ht12 ht21))))
      (signedMulBits_bitPoly hc1 (signedMulBits_bitPoly ht21 ht22)))
  have hcOk := signedEqBits_bitPoly hc2
    (signedAddBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly ha1 (signedMulBits_bitPoly ht12 ht12))
      (signedMulBits_bitPoly (BitPoly.const signedTwoWord) (signedMulBits_bitPoly hb1 (signedMulBits_bitPoly ht12 ht22))))
      (signedMulBits_bitPoly hc1 (signedMulBits_bitPoly ht22 ht22)))
  have huOk := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 ht11) (signedMulBits_bitPoly hr1 ht21)) hu2) hqu
  have hvOk := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly hv1 ht11) (signedMulBits_bitPoly hs1 ht21)) hv2) hqv
  have hrOk := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 ht12) (signedMulBits_bitPoly hr1 ht22)) hr2) hqr
  have hsOk := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly hv1 ht12) (signedMulBits_bitPoly hs1 ht22)) hs2) hqs
  exact BitPoly.boolAnd (BitPoly.unaryLt hp1 hi)
    (BitPoly.boolAnd hdet (BitPoly.boolAnd haOk (BitPoly.boolAnd hbOk
      (BitPoly.boolAnd hcOk (BitPoly.boolAnd huOk (BitPoly.boolAnd hvOk (BitPoly.boolAnd hrOk hsOk)))))))

theorem lagariasUnimCheck_sound (wU DWord MWord states steps : List Bool) (i : ℕ) (p1U : List Bool)
    (h : isBitTrue (lagariasUnimCheck wU MWord states steps (List.replicate i true) p1U) = true)
    (hp1_valid : p1U.length < i →
      Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states p1U.length)) :
    Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states i) := by
  unfold lagariasUnimCheck at h
  obtain ⟨hlt, h1⟩ := isBitTrue_boolAnd_split _ _ h
  obtain ⟨hdet, h2⟩ := isBitTrue_boolAnd_split _ _ h1
  obtain ⟨ha, h3⟩ := isBitTrue_boolAnd_split _ _ h2
  obtain ⟨hb, h4⟩ := isBitTrue_boolAnd_split _ _ h3
  obtain ⟨hc, h5⟩ := isBitTrue_boolAnd_split _ _ h4
  obtain ⟨hu, h6⟩ := isBitTrue_boolAnd_split _ _ h5
  obtain ⟨hv, h7⟩ := isBitTrue_boolAnd_split _ _ h6
  obtain ⟨hr, hs⟩ := isBitTrue_boolAnd_split _ _ h7
  have hlt' : p1U.length < i := by
    rw [unaryLt_eq, List.length_replicate] at hlt
    split_ifs at hlt with h'
    · exact h'
    · simp [isBitTrue] at hlt
  have hv1 := hp1_valid hlt'
  have hrep : ∀ k, stateField wU states p1U k = stateField wU states (List.replicate p1U.length true) k :=
    fun k => stateField_length_dep wU states p1U (List.replicate p1U.length true) k (by simp)
  rw [signedEqBits_true_iff, signedSubBits_val, signedMulBits_val, signedMulBits_val, signedOneWord_val] at hdet
  rw [signedEqBits_true_iff, signedAddBits_val, signedAddBits_val, signedMulBits_val, signedMulBits_val,
    signedMulBits_val, signedMulBits_val, signedMulBits_val, signedMulBits_val, signedMulBits_val,
    signedTwoWord_val] at ha hc
  rw [signedEqBits_true_iff, signedAddBits_val, signedAddBits_val, signedMulBits_val, signedMulBits_val,
    signedMulBits_val, signedAddBits_val, signedMulBits_val, signedMulBits_val, signedMulBits_val,
    signedMulBits_val] at hb
  have hdu := signedDvdCheck_dvd _ _ _ hu
  have hdv := signedDvdCheck_dvd _ _ _ hv
  have hdr := signedDvdCheck_dvd _ _ _ hr
  have hds := signedDvdCheck_dvd _ _ _ hs
  rw [signedSubBits_val, signedAddBits_val, signedMulBits_val, signedMulBits_val] at hdu hdv hdr hds
  simp only [hrep] at ha hb hc hdu hdv hdr hds
  refine Smale5.formResValid_unimodular (signedBitsVal DWord) (signedBitsVal MWord)
    (decodeFormResState wU states p1U.length) (decodeFormResState wU states i)
    (signedBitsVal (stepField wU steps (List.replicate i true) 1))
    (signedBitsVal (stepField wU steps (List.replicate i true) 2))
    (signedBitsVal (stepField wU steps (List.replicate i true) 3))
    (signedBitsVal (stepField wU steps (List.replicate i true) 4))
    hv1 hdet ?_ ?_ ?_ hdu hdv hdr hds
  · unfold decodeFormResState; dsimp only; linarith [ha]
  · unfold decodeFormResState; dsimp only; linarith [hb]
  · unfold decodeFormResState; dsimp only; linarith [hc]

/-- Gauss composition step check (`tag = 2`): `st₃` is composed from valid parents `p1, p2 < i`. -/
def lagariasCompCheck (wU DWord MWord states steps iU p1U p2U : List Bool) : List Bool :=
  let a1 := stateField wU states p1U 0
  let b1 := stateField wU states p1U 1
  let u1 := stateField wU states p1U 3
  let v1 := stateField wU states p1U 4
  let r1 := stateField wU states p1U 5
  let s1 := stateField wU states p1U 6
  let a2 := stateField wU states p2U 0
  let b2 := stateField wU states p2U 1
  let u2 := stateField wU states p2U 3
  let v2 := stateField wU states p2U 4
  let r2 := stateField wU states p2U 5
  let s2 := stateField wU states p2U 6
  let a3 := stateField wU states iU 0
  let b3 := stateField wU states iU 1
  let c3 := stateField wU states iU 2
  let u3 := stateField wU states iU 3
  let v3 := stateField wU states iU 4
  let r3 := stateField wU states iU 5
  let s3 := stateField wU states iU 6
  let g := stepField wU steps iU 1
  let gInv := stepField wU steps iU 2
  let qgInv := stepField wU steps iU 3
  let w1 := stepField wU steps iU 4
  let w2 := stepField wU steps iU 5
  let w3 := stepField wU steps iU 6
  let qa1 := stepField wU steps iU 7
  let qa2 := stepField wU steps iU 8
  let qb12 := stepField wU steps iU 9
  let qu3 := stepField wU steps iU 10
  let qv3 := stepField wU steps iU 11
  let qr3 := stepField wU steps iU 12
  let qs3 := stepField wU steps iU 13
  let pOk := boolAnd (unaryLt p1U iU) (unaryLt p2U iU)
  let nzOk := boolAnd (boolNot (signedIsZeroBits g)) (boolNot (signedIsZeroBits a3))
  let gInvOk := signedDvdCheck MWord (signedSubBits (signedMulBits g gInv) signedOneWord) qgInv
  let bezOk := signedEqBits
    (signedAddBits (signedAddBits (signedMulBits w1 a1) (signedMulBits w2 a2))
      (signedMulBits w3 (signedAddBits b1 b2))) g
  let dvdOk := boolAnd (signedDvdCheck g a1 qa1)
    (boolAnd (signedDvdCheck g a2 qa2) (signedDvdCheck g (signedAddBits b1 b2) qb12))
  let a3Ok := signedEqBits (signedMulBits (signedMulBits g g) a3) (signedMulBits a1 a2)
  let b3Ok := signedEqBits (signedMulBits g b3)
    (signedAddBits (signedAddBits (signedMulBits (signedMulBits w1 a1) b2)
      (signedMulBits (signedMulBits w2 a2) b1))
      (signedMulBits w3 (signedAddBits (signedMulBits b1 b2) DWord)))
  let c3Ok := signedEqBits (signedMulBits a3 c3) (signedSubBits (signedMulBits b3 b3) DWord)
  let u3Ok := signedDvdCheck MWord
    (signedSubBits (signedMulBits gInv (signedAddBits (signedMulBits u1 u2) (signedMulBits DWord (signedMulBits v1 v2)))) u3) qu3
  let v3Ok := signedDvdCheck MWord
    (signedSubBits (signedMulBits gInv (signedAddBits (signedMulBits u1 v2) (signedMulBits v1 u2))) v3) qv3
  let r3Ok := signedDvdCheck MWord
    (signedSubBits
      (signedAddBits
        (signedAddBits
          (signedMulBits w1 (signedAddBits (signedMulBits u1 r2) (signedMulBits DWord (signedMulBits v1 s2))))
          (signedMulBits w2 (signedAddBits (signedMulBits r1 u2) (signedMulBits DWord (signedMulBits s1 v2)))))
        (signedMulBits w3 (signedAddBits (signedMulBits r1 r2) (signedMulBits DWord (signedMulBits s1 s2)))))
      r3) qr3
  let s3Ok := signedDvdCheck MWord
    (signedSubBits
      (signedAddBits
        (signedAddBits
          (signedMulBits w1 (signedAddBits (signedMulBits u1 s2) (signedMulBits v1 r2)))
          (signedMulBits w2 (signedAddBits (signedMulBits r1 v2) (signedMulBits s1 u2))))
        (signedMulBits w3 (signedAddBits (signedMulBits r1 s2) (signedMulBits s1 r2))))
      s3) qs3
  boolAnd pOk (boolAnd nzOk (boolAnd gInvOk (boolAnd bezOk (boolAnd dvdOk
    (boolAnd a3Ok (boolAnd b3Ok (boolAnd c3Ok (boolAnd u3Ok (boolAnd v3Ok (boolAnd r3Ok s3Ok))))))))))

theorem lagariasCompCheck_bitPoly {m : ℕ}
    {fw fD fM fs fst fi fp1 fp2 : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hD : BitPoly fD) (hM : BitPoly fM) (hs : BitPoly fs) (hst : BitPoly fst)
    (hi : BitPoly fi) (hp1 : BitPoly fp1) (hp2 : BitPoly fp2) :
    BitPoly (fun v => lagariasCompCheck (fw v) (fD v) (fM v) (fs v) (fst v) (fi v) (fp1 v) (fp2 v)) := by
  unfold lagariasCompCheck
  have ha1 := stateField_bitPoly 0 hw hs hp1
  have hb1 := stateField_bitPoly 1 hw hs hp1
  have hu1 := stateField_bitPoly 3 hw hs hp1
  have hv1 := stateField_bitPoly 4 hw hs hp1
  have hr1 := stateField_bitPoly 5 hw hs hp1
  have hs1 := stateField_bitPoly 6 hw hs hp1
  have ha2 := stateField_bitPoly 0 hw hs hp2
  have hb2 := stateField_bitPoly 1 hw hs hp2
  have hu2 := stateField_bitPoly 3 hw hs hp2
  have hv2 := stateField_bitPoly 4 hw hs hp2
  have hr2 := stateField_bitPoly 5 hw hs hp2
  have hs2 := stateField_bitPoly 6 hw hs hp2
  have ha3 := stateField_bitPoly 0 hw hs hi
  have hb3 := stateField_bitPoly 1 hw hs hi
  have hc3 := stateField_bitPoly 2 hw hs hi
  have hu3 := stateField_bitPoly 3 hw hs hi
  have hv3 := stateField_bitPoly 4 hw hs hi
  have hr3 := stateField_bitPoly 5 hw hs hi
  have hs3 := stateField_bitPoly 6 hw hs hi
  have hg := stepField_bitPoly 1 hw hst hi
  have hgInv := stepField_bitPoly 2 hw hst hi
  have hqgInv := stepField_bitPoly 3 hw hst hi
  have hw1 := stepField_bitPoly 4 hw hst hi
  have hw2 := stepField_bitPoly 5 hw hst hi
  have hw3 := stepField_bitPoly 6 hw hst hi
  have hqa1 := stepField_bitPoly 7 hw hst hi
  have hqa2 := stepField_bitPoly 8 hw hst hi
  have hqb12 := stepField_bitPoly 9 hw hst hi
  have hqu3 := stepField_bitPoly 10 hw hst hi
  have hqv3 := stepField_bitPoly 11 hw hst hi
  have hqr3 := stepField_bitPoly 12 hw hst hi
  have hqs3 := stepField_bitPoly 13 hw hst hi
  have hpOk := BitPoly.boolAnd (BitPoly.unaryLt hp1 hi) (BitPoly.unaryLt hp2 hi)
  have hnzOk := BitPoly.boolAnd (BitPoly.boolNot (signedIsZeroBits_bitPoly hg)) (BitPoly.boolNot (signedIsZeroBits_bitPoly ha3))
  have hgInvOk := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedMulBits_bitPoly hg hgInv) (BitPoly.const signedOneWord)) hqgInv
  have hbezOk := signedEqBits_bitPoly
    (signedAddBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly hw1 ha1) (signedMulBits_bitPoly hw2 ha2))
      (signedMulBits_bitPoly hw3 (signedAddBits_bitPoly hb1 hb2))) hg
  have hdvdOk := BitPoly.boolAnd (signedDvdCheck_bitPoly hg ha1 hqa1)
    (BitPoly.boolAnd (signedDvdCheck_bitPoly hg ha2 hqa2) (signedDvdCheck_bitPoly hg (signedAddBits_bitPoly hb1 hb2) hqb12))
  have ha3Ok := signedEqBits_bitPoly (signedMulBits_bitPoly (signedMulBits_bitPoly hg hg) ha3) (signedMulBits_bitPoly ha1 ha2)
  have hb3Ok := signedEqBits_bitPoly (signedMulBits_bitPoly hg hb3)
    (signedAddBits_bitPoly (signedAddBits_bitPoly (signedMulBits_bitPoly (signedMulBits_bitPoly hw1 ha1) hb2)
      (signedMulBits_bitPoly (signedMulBits_bitPoly hw2 ha2) hb1))
      (signedMulBits_bitPoly hw3 (signedAddBits_bitPoly (signedMulBits_bitPoly hb1 hb2) hD)))
  have hc3Ok := signedEqBits_bitPoly (signedMulBits_bitPoly ha3 hc3) (signedSubBits_bitPoly (signedMulBits_bitPoly hb3 hb3) hD)
  have hu3Ok := signedDvdCheck_bitPoly hM
    (signedSubBits_bitPoly (signedMulBits_bitPoly hgInv (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 hu2)
      (signedMulBits_bitPoly hD (signedMulBits_bitPoly hv1 hv2)))) hu3) hqu3
  have hv3Ok := signedDvdCheck_bitPoly hM
    (signedSubBits_bitPoly (signedMulBits_bitPoly hgInv (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 hv2)
      (signedMulBits_bitPoly hv1 hu2))) hv3) hqv3
  have hr3Ok := signedDvdCheck_bitPoly hM
    (signedSubBits_bitPoly
      (signedAddBits_bitPoly
        (signedAddBits_bitPoly
          (signedMulBits_bitPoly hw1 (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 hr2) (signedMulBits_bitPoly hD (signedMulBits_bitPoly hv1 hs2))))
          (signedMulBits_bitPoly hw2 (signedAddBits_bitPoly (signedMulBits_bitPoly hr1 hu2) (signedMulBits_bitPoly hD (signedMulBits_bitPoly hs1 hv2)))))
        (signedMulBits_bitPoly hw3 (signedAddBits_bitPoly (signedMulBits_bitPoly hr1 hr2) (signedMulBits_bitPoly hD (signedMulBits_bitPoly hs1 hs2)))))
      hr3) hqr3
  have hs3Ok := signedDvdCheck_bitPoly hM
    (signedSubBits_bitPoly
      (signedAddBits_bitPoly
        (signedAddBits_bitPoly
          (signedMulBits_bitPoly hw1 (signedAddBits_bitPoly (signedMulBits_bitPoly hu1 hs2) (signedMulBits_bitPoly hv1 hr2)))
          (signedMulBits_bitPoly hw2 (signedAddBits_bitPoly (signedMulBits_bitPoly hr1 hv2) (signedMulBits_bitPoly hs1 hu2))))
        (signedMulBits_bitPoly hw3 (signedAddBits_bitPoly (signedMulBits_bitPoly hr1 hs2) (signedMulBits_bitPoly hs1 hr2))))
      hs3) hqs3
  exact BitPoly.boolAnd hpOk (BitPoly.boolAnd hnzOk (BitPoly.boolAnd hgInvOk (BitPoly.boolAnd hbezOk
    (BitPoly.boolAnd hdvdOk (BitPoly.boolAnd ha3Ok (BitPoly.boolAnd hb3Ok (BitPoly.boolAnd hc3Ok
      (BitPoly.boolAnd hu3Ok (BitPoly.boolAnd hv3Ok (BitPoly.boolAnd hr3Ok hs3Ok))))))))))

theorem lagariasCompCheck_sound (wU DWord MWord states steps : List Bool) (i : ℕ) (p1U p2U : List Bool)
    (h : isBitTrue (lagariasCompCheck wU DWord MWord states steps (List.replicate i true) p1U p2U) = true)
    (hp1_valid : p1U.length < i →
      Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states p1U.length))
    (hp2_valid : p2U.length < i →
      Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states p2U.length)) :
    Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states i) := by
  unfold lagariasCompCheck at h
  obtain ⟨hpOk, h1⟩ := isBitTrue_boolAnd_split _ _ h
  obtain ⟨hnzOk, h2⟩ := isBitTrue_boolAnd_split _ _ h1
  obtain ⟨hgInvOk, h3⟩ := isBitTrue_boolAnd_split _ _ h2
  obtain ⟨hbezOk, h4⟩ := isBitTrue_boolAnd_split _ _ h3
  obtain ⟨hdvdOk, h5⟩ := isBitTrue_boolAnd_split _ _ h4
  obtain ⟨ha3Ok, h6⟩ := isBitTrue_boolAnd_split _ _ h5
  obtain ⟨hb3Ok, h7⟩ := isBitTrue_boolAnd_split _ _ h6
  obtain ⟨hc3Ok, h8⟩ := isBitTrue_boolAnd_split _ _ h7
  obtain ⟨hu3Ok, h9⟩ := isBitTrue_boolAnd_split _ _ h8
  obtain ⟨hv3Ok, h10⟩ := isBitTrue_boolAnd_split _ _ h9
  obtain ⟨hr3Ok, hs3Ok⟩ := isBitTrue_boolAnd_split _ _ h10
  obtain ⟨hlt1, hlt2⟩ := isBitTrue_boolAnd_split _ _ hpOk
  obtain ⟨hg_nz, ha3_nz⟩ := isBitTrue_boolAnd_split _ _ hnzOk
  obtain ⟨ha1_d, hdvd2⟩ := isBitTrue_boolAnd_split _ _ hdvdOk
  obtain ⟨ha2_d, hb12_d⟩ := isBitTrue_boolAnd_split _ _ hdvd2
  have hlt1' : p1U.length < i := by
    rw [unaryLt_eq, List.length_replicate] at hlt1
    split_ifs at hlt1 with h'
    · exact h'
    · simp [isBitTrue] at hlt1
  have hlt2' : p2U.length < i := by
    rw [unaryLt_eq, List.length_replicate] at hlt2
    split_ifs at hlt2 with h'
    · exact h'
    · simp [isBitTrue] at hlt2
  have hv1 := hp1_valid hlt1'
  have hv2 := hp2_valid hlt2'
  have hg_ne : signedBitsVal (stepField wU steps (List.replicate i true) 1) ≠ 0 := by
    intro h0; rw [signedIsZeroBits_eq, if_pos h0] at hg_nz; simp [boolNot, isBitTrue] at hg_nz
  have ha3_ne : signedBitsVal (stateField wU states (List.replicate i true) 0) ≠ 0 := by
    intro h0; rw [signedIsZeroBits_eq, if_pos h0] at ha3_nz; simp [boolNot, isBitTrue] at ha3_nz
  have hrep1 : ∀ k, stateField wU states p1U k = stateField wU states (List.replicate p1U.length true) k :=
    fun k => stateField_length_dep wU states p1U (List.replicate p1U.length true) k (by simp)
  have hrep2 : ∀ k, stateField wU states p2U k = stateField wU states (List.replicate p2U.length true) k :=
    fun k => stateField_length_dep wU states p2U (List.replicate p2U.length true) k (by simp)
  have hgInv := signedDvdCheck_dvd _ _ _ hgInvOk
  rw [signedSubBits_val, signedMulBits_val, signedOneWord_val] at hgInv
  rw [signedEqBits_true_iff, signedAddBits_val, signedAddBits_val, signedMulBits_val, signedMulBits_val,
    signedMulBits_val, signedAddBits_val] at hbezOk
  have ha1 := signedDvdCheck_dvd _ _ _ ha1_d
  have ha2 := signedDvdCheck_dvd _ _ _ ha2_d
  have hb12 := signedDvdCheck_dvd _ _ _ hb12_d
  rw [signedAddBits_val] at hb12
  rw [signedEqBits_true_iff, signedMulBits_val, signedMulBits_val, signedMulBits_val] at ha3Ok
  rw [signedEqBits_true_iff, signedMulBits_val, signedAddBits_val, signedAddBits_val,
    signedMulBits_val, signedMulBits_val, signedMulBits_val, signedMulBits_val,
    signedMulBits_val, signedAddBits_val, signedMulBits_val] at hb3Ok
  rw [signedEqBits_true_iff, signedMulBits_val, signedSubBits_val, signedMulBits_val] at hc3Ok
  have hu3 := signedDvdCheck_dvd _ _ _ hu3Ok
  have hv3 := signedDvdCheck_dvd _ _ _ hv3Ok
  have hr3 := signedDvdCheck_dvd _ _ _ hr3Ok
  have hs3 := signedDvdCheck_dvd _ _ _ hs3Ok
  simp only [signedSubBits_val, signedAddBits_val, signedMulBits_val] at hu3 hv3 hr3 hs3
  simp only [hrep1, hrep2] at hbezOk ha1 ha2 hb12 ha3Ok hb3Ok hu3 hv3 hr3 hs3
  refine Smale5.formResValid_compose (signedBitsVal DWord) (signedBitsVal MWord)
    (decodeFormResState wU states p1U.length)
    (decodeFormResState wU states p2U.length)
    (decodeFormResState wU states i)
    (signedBitsVal (stepField wU steps (List.replicate i true) 1))
    (signedBitsVal (stepField wU steps (List.replicate i true) 2))
    (signedBitsVal (stepField wU steps (List.replicate i true) 4))
    (signedBitsVal (stepField wU steps (List.replicate i true) 5))
    (signedBitsVal (stepField wU steps (List.replicate i true) 6))
    hv1 hv2 hg_ne hgInv hbezOk ha1 ha2 hb12 ?_ hb3Ok ?_ ha3_ne ?_ ?_ ?_ ?_
  · unfold decodeFormResState; dsimp only; linarith [ha3Ok]
  · unfold decodeFormResState; dsimp only; linarith [hc3Ok]
  · unfold decodeFormResState; dsimp only; simpa [mul_assoc] using hu3
  · unfold decodeFormResState; dsimp only; simpa [mul_assoc] using hv3
  · unfold decodeFormResState; dsimp only; simpa [mul_assoc] using hr3
  · unfold decodeFormResState; dsimp only; simpa [mul_assoc] using hs3

/-! ### 4. Full Lagarias DAG verifier -/

/-- Witness layout for `lagariasDagVerifyBits`:
`packPair dagLenU (packPair states (packPair steps (packPair p1Tab (packPair p2Tab (packPair g0 (packPair qa qb))))))`.
Here `dagLenU.length + 1` is the total number of DAG nodes (indexed `0 .. dagLenU.length`). -/
def lagariasDagVerifyBitsRaw (wU DWord MWord aWord bWord lamWord dagW : List Bool) : List Bool :=
  let dagLenU := unpackFst dagW
  let r1 := unpackSnd dagW
  let states := unpackFst r1
  let r2 := unpackSnd r1
  let steps := unpackFst r2
  let r3 := unpackSnd r2
  let p1Tab := unpackFst r3
  let r4 := unpackSnd r3
  let p2Tab := unpackFst r4
  let r5 := unpackSnd r4
  let g0 := unpackFst r5
  let r6 := unpackSnd r5
  let qa := unpackFst r6
  let qb := unpackSnd r6
  let allNodes := forallRange (fun iU =>
    let tag := stepField wU steps iU 0
    let p1U := countTrue (sliceAt dagLenU p1Tab iU)
    let p2U := countTrue (sliceAt dagLenU p2Tab iU)
    boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states iU))
      (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps iU p1U))
              (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps iU p1U p2U))))
    (true :: dagLenU)
  let lastA := stateField wU states dagLenU 0
  let lastU := stateField wU states dagLenU 3
  let lastV := stateField wU states dagLenU 4
  let finLam := signedEqBits (signedMulBits (signedMulBits g0 g0) lastA) lamWord
  let finA := signedDvdCheck MWord (signedSubBits (signedMulBits g0 lastU) aWord) qa
  let finB := signedDvdCheck MWord (signedSubBits (signedMulBits g0 lastV) bWord) qb
  boolAnd allNodes (boolAnd finLam (boolAnd finA finB))

def lagariasDagVerifyBits (wU DWord MWord aWord bWord lamWord dagW : List Bool) : Bool :=
  isBitTrue (lagariasDagVerifyBitsRaw wU DWord MWord aWord bWord lamWord dagW)

theorem lagariasDagVerifyBitsRaw_bitPoly {m : ℕ}
    {fw fD fM fa fb flam fdag : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hD : BitPoly fD) (hM : BitPoly fM)
    (ha : BitPoly fa) (hb : BitPoly fb) (hlam : BitPoly flam) (hdag : BitPoly fdag) :
    BitPoly (fun v => lagariasDagVerifyBitsRaw (fw v) (fD v) (fM v) (fa v) (fb v) (flam v) (fdag v)) := by
  unfold lagariasDagVerifyBitsRaw
  have hdagLen := BitPoly.unpackFst hdag
  have hr1 := BitPoly.unpackSnd hdag
  have hstates := BitPoly.unpackFst hr1
  have hr2 := BitPoly.unpackSnd hr1
  have hsteps := BitPoly.unpackFst hr2
  have hr3 := BitPoly.unpackSnd hr2
  have hp1Tab := BitPoly.unpackFst hr3
  have hr4 := BitPoly.unpackSnd hr3
  have hp2Tab := BitPoly.unpackFst hr4
  have hr5 := BitPoly.unpackSnd hr4
  have hg0 := BitPoly.unpackFst hr5
  have hr6 := BitPoly.unpackSnd hr5
  have hqa := BitPoly.unpackFst hr6
  have hqb := BitPoly.unpackSnd hr6
  have hNodePred : BitPoly (fun u : Fin (m + 1) → List Bool =>
      let v := Fin.tail u
      let iU := u 0
      let dagLenU := unpackFst (fdag v)
      let states := unpackFst (unpackSnd (fdag v))
      let steps := unpackFst (unpackSnd (unpackSnd (fdag v)))
      let p1Tab := unpackFst (unpackSnd (unpackSnd (unpackSnd (fdag v))))
      let p2Tab := unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (fdag v)))))
      let tag := stepField (fw v) steps iU 0
      let p1U := countTrue (sliceAt dagLenU p1Tab iU)
      let p2U := countTrue (sliceAt dagLenU p2Tab iU)
      boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck (fw v) (fD v) states iU))
        (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck (fw v) (fM v) states steps iU p1U))
                (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck (fw v) (fD v) (fM v) states steps iU p1U p2U)))) := by
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have hD' := BitPoly.comp hD (fun i => BitPoly.proj i.succ)
    have hM' := BitPoly.comp hM (fun i => BitPoly.proj i.succ)
    have hdagLen' := BitPoly.comp hdagLen (fun i => BitPoly.proj i.succ)
    have hstates' := BitPoly.comp hstates (fun i => BitPoly.proj i.succ)
    have hsteps' := BitPoly.comp hsteps (fun i => BitPoly.proj i.succ)
    have hp1Tab' := BitPoly.comp hp1Tab (fun i => BitPoly.proj i.succ)
    have hp2Tab' := BitPoly.comp hp2Tab (fun i => BitPoly.proj i.succ)
    have hiU : BitPoly (fun u : Fin (m + 1) → List Bool => u 0) := BitPoly.proj 0
    have htag := stepField_bitPoly 0 hw' hsteps' hiU
    have hp1U := countTrue_bitPoly (sliceAt_bitPoly hdagLen' hp1Tab' hiU)
    have hp2U := countTrue_bitPoly (sliceAt_bitPoly hdagLen' hp2Tab' hiU)
    exact BitPoly.boolOr
      (BitPoly.boolAnd (signedEqBits_bitPoly htag (BitPoly.const _)) (lagariasBaseCheck_bitPoly hw' hD' hstates' hiU))
      (BitPoly.boolOr
        (BitPoly.boolAnd (signedEqBits_bitPoly htag (BitPoly.const _)) (lagariasUnimCheck_bitPoly hw' hM' hstates' hsteps' hiU hp1U))
        (BitPoly.boolAnd (signedEqBits_bitPoly htag (BitPoly.const _)) (lagariasCompCheck_bitPoly hw' hD' hM' hstates' hsteps' hiU hp1U hp2U)))
  have hall := forallRange_bitPoly hNodePred (BitPoly.cons true hdagLen)
  have hlastA := stateField_bitPoly 0 hw hstates hdagLen
  have hlastU := stateField_bitPoly 3 hw hstates hdagLen
  have hlastV := stateField_bitPoly 4 hw hstates hdagLen
  have hfinLam := signedEqBits_bitPoly (signedMulBits_bitPoly (signedMulBits_bitPoly hg0 hg0) hlastA) hlam
  have hfinA := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedMulBits_bitPoly hg0 hlastU) ha) hqa
  have hfinB := signedDvdCheck_bitPoly hM (signedSubBits_bitPoly (signedMulBits_bitPoly hg0 hlastV) hb) hqb
  exact BitPoly.boolAnd hall (BitPoly.boolAnd hfinLam (BitPoly.boolAnd hfinA hfinB))

/-- Soundness of `lagariasDagVerifyBits`: an accepted DAG certifies existence of an integer
solution `(z, w)` to `(M * z + a)^2 - D * (M * w + b)^2 = lam`. -/
theorem lagariasDagVerifyBits_sound (wU DWord MWord aWord bWord lamWord dagW : List Bool)
    (h : lagariasDagVerifyBits wU DWord MWord aWord bWord lamWord dagW = true) :
    ∃ z w : ℤ,
      (signedBitsVal MWord * z + signedBitsVal aWord) ^ 2 -
        signedBitsVal DWord * (signedBitsVal MWord * w + signedBitsVal bWord) ^ 2 =
      signedBitsVal lamWord := by
  unfold lagariasDagVerifyBits lagariasDagVerifyBitsRaw at h
  set dagLenU := unpackFst dagW
  set r1 := unpackSnd dagW
  set states := unpackFst r1
  set r2 := unpackSnd r1
  set steps := unpackFst r2
  set r3 := unpackSnd r2
  set p1Tab := unpackFst r3
  set r4 := unpackSnd r3
  set p2Tab := unpackFst r4
  set r5 := unpackSnd r4
  set g0 := unpackFst r5
  set r6 := unpackSnd r5
  set qa := unpackFst r6
  set qb := unpackSnd r6
  obtain ⟨hall, hfin⟩ := isBitTrue_boolAnd_split _ _ h
  obtain ⟨hfinLam, hfinAB⟩ := isBitTrue_boolAnd_split _ _ hfin
  obtain ⟨hfinA, hfinB⟩ := isBitTrue_boolAnd_split _ _ hfinAB
  have hall' : isBitTrue (forallRange (fun iU =>
      let tag := stepField wU steps iU 0
      let p1U := countTrue (sliceAt dagLenU p1Tab iU)
      let p2U := countTrue (sliceAt dagLenU p2Tab iU)
      boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states iU))
        (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps iU p1U))
                (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps iU p1U p2U))))
      (true :: dagLenU)) = true := hall
  have hdep : ∀ u v : List Bool, u.length = v.length →
      isBitTrue (boolOr
        (boolAnd (signedEqBits (stepField wU steps u 0) signedZeroWord) (lagariasBaseCheck wU DWord states u))
        (boolOr
          (boolAnd (signedEqBits (stepField wU steps u 0) signedOneWord)
            (lagariasUnimCheck wU MWord states steps u (countTrue (sliceAt dagLenU p1Tab u))))
          (boolAnd (signedEqBits (stepField wU steps u 0) signedTwoWord)
            (lagariasCompCheck wU DWord MWord states steps u
              (countTrue (sliceAt dagLenU p1Tab u)) (countTrue (sliceAt dagLenU p2Tab u)))))) =
      isBitTrue (boolOr
        (boolAnd (signedEqBits (stepField wU steps v 0) signedZeroWord) (lagariasBaseCheck wU DWord states v))
        (boolOr
          (boolAnd (signedEqBits (stepField wU steps v 0) signedOneWord)
            (lagariasUnimCheck wU MWord states steps v (countTrue (sliceAt dagLenU p1Tab v))))
          (boolAnd (signedEqBits (stepField wU steps v 0) signedTwoWord)
            (lagariasCompCheck wU DWord MWord states steps v
              (countTrue (sliceAt dagLenU p1Tab v)) (countTrue (sliceAt dagLenU p2Tab v)))))) := by
    intro u v huv
    have hsf : ∀ k, stateField wU states u k = stateField wU states v k :=
      fun k => stateField_length_dep wU states u v k huv
    have hst : ∀ k, stepField wU steps u k = stepField wU steps v k :=
      fun k => stepField_length_dep wU steps u v k huv
    have hp1 : sliceAt dagLenU p1Tab u = sliceAt dagLenU p1Tab v :=
      sliceAt_length_dep dagLenU dagLenU p1Tab u v rfl huv
    have hp2 : sliceAt dagLenU p2Tab u = sliceAt dagLenU p2Tab v :=
      sliceAt_length_dep dagLenU dagLenU p2Tab u v rfl huv
    have hbase : lagariasBaseCheck wU DWord states u = lagariasBaseCheck wU DWord states v := by
      unfold lagariasBaseCheck; simp only [hsf]
    have hunim : lagariasUnimCheck wU MWord states steps u (countTrue (sliceAt dagLenU p1Tab u)) =
        lagariasUnimCheck wU MWord states steps v (countTrue (sliceAt dagLenU p1Tab v)) := by
      unfold lagariasUnimCheck
      have hlt : unaryLt (countTrue (sliceAt dagLenU p1Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p1Tab v)) v := by
        rw [unaryLt_eq, unaryLt_eq, huv]
      simp only [hsf, hst, hp1, hlt]
    have hcomp : lagariasCompCheck wU DWord MWord states steps u
          (countTrue (sliceAt dagLenU p1Tab u)) (countTrue (sliceAt dagLenU p2Tab u)) =
        lagariasCompCheck wU DWord MWord states steps v
          (countTrue (sliceAt dagLenU p1Tab v)) (countTrue (sliceAt dagLenU p2Tab v)) := by
      unfold lagariasCompCheck
      have hlt1 : unaryLt (countTrue (sliceAt dagLenU p1Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p1Tab v)) v := by
        rw [unaryLt_eq, unaryLt_eq, huv]
      have hlt2 : unaryLt (countTrue (sliceAt dagLenU p2Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p2Tab v)) v := by
        rw [unaryLt_eq, unaryLt_eq, huv]
      simp only [hsf, hst, hp1, hp2, hlt1, hlt2]
    rw [hst 0, hbase, hunim, hcomp]
  rw [forallRange_eq _ _ hdep] at hall'
  have hall_nodes : ∀ i : ℕ, i ≤ dagLenU.length →
      isBitTrue (boolOr
        (boolAnd (signedEqBits (stepField wU steps (List.replicate i true) 0) signedZeroWord)
          (lagariasBaseCheck wU DWord states (List.replicate i true)))
        (boolOr
          (boolAnd (signedEqBits (stepField wU steps (List.replicate i true) 0) signedOneWord)
            (lagariasUnimCheck wU MWord states steps (List.replicate i true)
              (countTrue (sliceAt dagLenU p1Tab (List.replicate i true)))))
          (boolAnd (signedEqBits (stepField wU steps (List.replicate i true) 0) signedTwoWord)
            (lagariasCompCheck wU DWord MWord states steps (List.replicate i true)
              (countTrue (sliceAt dagLenU p1Tab (List.replicate i true)))
              (countTrue (sliceAt dagLenU p2Tab (List.replicate i true))))))) = true := by
    split_ifs at hall' with hfor
    · intro i hi; exact hfor i (by simp; omega)
    · simp [isBitTrue] at hall'
  -- Strong induction on node index `i ≤ dagLenU.length`
  have hvalid : ∀ i : ℕ, i ≤ dagLenU.length →
      Smale5.FormResValid (signedBitsVal DWord) (signedBitsVal MWord) (decodeFormResState wU states i) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have hnode := hall_nodes i hi
      rcases isBitTrue_boolOr_split _ _ hnode with hbase | hrest
      · exact lagariasBaseCheck_sound wU DWord MWord states i (isBitTrue_boolAnd_split _ _ hbase).2
      · rcases isBitTrue_boolOr_split _ _ hrest with hunim | hcomp
        · exact lagariasUnimCheck_sound wU DWord MWord states steps i _
            (isBitTrue_boolAnd_split _ _ hunim).2
            (fun hlt => ih _ hlt (by omega))
        · exact lagariasCompCheck_sound wU DWord MWord states steps i _ _
            (isBitTrue_boolAnd_split _ _ hcomp).2
            (fun hlt => ih _ hlt (by omega))
            (fun hlt => ih _ hlt (by omega))
  have hlast_valid := hvalid dagLenU.length le_rfl
  have hrep_last : ∀ k, stateField wU states dagLenU k = stateField wU states (List.replicate dagLenU.length true) k :=
    fun k => stateField_length_dep wU states dagLenU (List.replicate dagLenU.length true) k (by simp)
  rw [signedEqBits_true_iff, signedMulBits_val, signedMulBits_val, hrep_last 0] at hfinLam
  have hda := signedDvdCheck_dvd _ _ _ hfinA
  have hdb := signedDvdCheck_dvd _ _ _ hfinB
  rw [signedSubBits_val, signedMulBits_val, hrep_last 3] at hda
  rw [signedSubBits_val, signedMulBits_val, hrep_last 4] at hdb
  exact Smale5.exists_pellCongruence_of_formResValid
    (signedBitsVal DWord) (signedBitsVal MWord) (signedBitsVal aWord)
    (signedBitsVal bWord) (signedBitsVal lamWord) (signedBitsVal g0)
    (decodeFormResState wU states dagLenU.length) hlast_valid
    (by unfold decodeFormResState; dsimp only; linarith [hfinLam]) hda hdb

end Smale5.Machine
