/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.DenseEncoding
import Smale5.Machine.BitPolyIntArith
import Smale5.Machine.BitPolyListCombinators
import Smale5.Machine.BitPolyTactic
import Mathlib.Algebra.Polynomial.Roots

/-! # Dense polynomial evaluation

The bitstring algorithms reconstruct dense encodings, evaluate polynomials and check
vanishing on finite grids.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Bounded quantifiers and `bitsEq` in `BitPoly` -/

/-- `buildRowAux` value-zero characterization: `Binary.value (buildRowAux pred xs) = 0`
iff `pred` returns `false` on every proper tail of `xs`. -/
theorem binValue_buildRowAux_eq_zero_iff (pred : List Bool → Bool) (xs : List Bool)
    (hdep : ∀ u v : List Bool, u.length = v.length → pred u = pred v) :
    Binary.value (buildRowAux pred xs) = 0 ↔ ∀ k < xs.length, pred (List.replicate k true) = false := by
  induction xs with
  | nil => simp [buildRowAux, Binary.value]
  | cons _ tl ih =>
    simp only [buildRowAux, Binary.value, List.length_cons]
    have hhead : (pred tl).toNat + 2 * Binary.value (buildRowAux pred tl) = 0 ↔
        pred tl = false ∧ Binary.value (buildRowAux pred tl) = 0 := by
      cases pred tl <;> simp
    rw [hhead, ih]
    have htl : pred tl = pred (List.replicate tl.length true) :=
      hdep tl (List.replicate tl.length true) (by simp)
    rw [htl]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h2 k hlt
      · exact h1
    · intro h
      exact ⟨h tl.length (Nat.lt_succ_self _), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- Convert a `BitPoly`-style boolean output (`true :: _` = true, else false) to `Bool`. -/
def isBitTrue : List Bool → Bool
  | true :: _ => true
  | _ => false

theorem binValue_reverse_eq_zero_iff (bs : List Bool) :
    Binary.value bs.reverse = 0 ↔ Binary.value bs = 0 := by
  have hzero : ∀ xs : List Bool, Binary.value xs = 0 ↔ ∀ b ∈ xs, b = false := by
    intro xs
    induction xs with
    | nil => simp [Binary.value]
    | cons b tl ih =>
      cases b with
      | false => simpa [Binary.value] using ih
      | true => simp [Binary.value]
  rw [hzero, hzero]
  simp

/-- Check `∀ k < n.length, isBitTrue (f k) = true`. Returns `[true]` if so, `[]` otherwise. -/
def forallRange (f : List Bool → List Bool) (n : List Bool) : List Bool :=
  binIsZero (buildRow (fun i => !(isBitTrue (f i))) n)

theorem forallRange_eq (f : List Bool → List Bool) (n : List Bool)
    (hdep : ∀ u v : List Bool, u.length = v.length → isBitTrue (f u) = isBitTrue (f v)) :
    forallRange f n = if (∀ k < n.length, isBitTrue (f (List.replicate k true)) = true) then [true] else [] := by
  unfold forallRange buildRow
  rw [binIsZero_eq]
  have hiff : Binary.value (buildRowAux (fun i => !isBitTrue (f i)) n).reverse = 0 ↔
      ∀ k < n.length, isBitTrue (f (List.replicate k true)) = true := by
    rw [binValue_reverse_eq_zero_iff, binValue_buildRowAux_eq_zero_iff]
    · simp only [Bool.not_eq_false']
    · intro u v hlen; rw [hdep u v hlen]
  by_cases h : ∀ k < n.length, isBitTrue (f (List.replicate k true)) = true
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

theorem forallRange_bitPoly {m : ℕ}
    {ff : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hf : BitPoly ff) (hn : BitPoly fn) :
    BitPoly (fun v => forallRange (fun i => ff (Fin.cons i v)) (fn v)) := by
  have hnot : BitPoly (fun u : Fin (m + 1) → List Bool => boolNot (ff u)) :=
    BitPoly.boolNot hf
  have hrow := buildRow_bitPoly hnot hn
  have hz := binIsZero_bitPoly hrow
  refine hz.of_eq fun v => ?_
  unfold forallRange
  congr 2
  funext i
  dsimp only
  cases ff (Fin.cons i v) with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Check `∃ k < n.length, isBitTrue (f k) = true`. Returns `[true]` if so, `[]` otherwise. -/
def existsRange (f : List Bool → List Bool) (n : List Bool) : List Bool :=
  boolNot (binIsZero (buildRow (fun i => isBitTrue (f i)) n))

theorem existsRange_eq (f : List Bool → List Bool) (n : List Bool)
    (hdep : ∀ u v : List Bool, u.length = v.length → isBitTrue (f u) = isBitTrue (f v)) :
    existsRange f n = if (∃ k < n.length, isBitTrue (f (List.replicate k true)) = true) then [true] else [] := by
  unfold existsRange buildRow
  rw [binIsZero_eq]
  have hiff : Binary.value (buildRowAux (fun i => isBitTrue (f i)) n).reverse = 0 ↔
      ∀ k < n.length, isBitTrue (f (List.replicate k true)) = false := by
    rw [binValue_reverse_eq_zero_iff, binValue_buildRowAux_eq_zero_iff _ _ hdep]
  by_cases h : ∃ k < n.length, isBitTrue (f (List.replicate k true)) = true
  · have hnot : ¬ Binary.value (buildRowAux (fun i => isBitTrue (f i)) n).reverse = 0 := by
      rw [hiff]; rintro hall
      obtain ⟨k, hk, htk⟩ := h
      rw [hall k hk] at htk; cases htk
    rw [if_neg hnot, if_pos h]; rfl
  · have hall : Binary.value (buildRowAux (fun i => isBitTrue (f i)) n).reverse = 0 := by
      rw [hiff]; intro k hk
      cases hval : isBitTrue (f (List.replicate k true)) with
      | false => rfl
      | true => exact absurd ⟨k, hk, hval⟩ h
    rw [if_pos hall, if_neg h]; rfl

theorem existsRange_bitPoly {m : ℕ}
    {ff : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hf : BitPoly ff) (hn : BitPoly fn) :
    BitPoly (fun v => existsRange (fun i => ff (Fin.cons i v)) (fn v)) := by
  have hrow := buildRow_bitPoly hf hn
  have hz := BitPoly.boolNot (binIsZero_bitPoly hrow)
  refine hz.of_eq fun v => ?_
  rfl

/-- Exact equality of two bitstrings: returns `[true]` iff `x = y`, `[]` otherwise. -/
def bitsEq (x y : List Bool) : List Bool :=
  boolAnd (unaryEq x y)
    (forallRange (fun i => boolOr (boolAnd (nthBit x i) (nthBit y i))
      (boolAnd (boolNot (nthBit x i)) (boolNot (nthBit y i)))) x)

theorem bitsEq_eq (x y : List Bool) :
    bitsEq x y = if x = y then [true] else [] := by
  unfold bitsEq
  rw [unaryEq_eq]
  rw [forallRange_eq]
  · by_cases hlen : x.length = y.length
    · rw [if_pos hlen]
      have hbit : (∀ k < x.length, isBitTrue (boolOr (boolAnd (nthBit x (List.replicate k true))
          (nthBit y (List.replicate k true)))
          (boolAnd (boolNot (nthBit x (List.replicate k true)))
          (boolNot (nthBit y (List.replicate k true))))) = true) ↔ x = y := by
        constructor
        · intro h
          apply List.ext_getElem hlen
          intro k hk1 hk2
          have hk := h k hk1
          simp only [nthBit_eq, List.length_replicate] at hk
          have hx : x[k]?.getD false = x[k] := by simp [hk1]
          have hy : y[k]?.getD false = y[k] := by simp [hk2]
          rw [hx, hy] at hk
          cases hxk : x[k] <;> cases hyk : y[k] <;> simp [hxk, hyk, boolAnd, boolOr, boolNot, isBitTrue] at hk ⊢
        · intro hxy k hk
          subst hxy
          simp only [nthBit_eq, List.length_replicate]
          cases x[k]?.getD false <;> simp [boolAnd, boolOr, boolNot, isBitTrue]
      change (boolAnd [true] (if (∀ k < x.length, isBitTrue (boolOr (boolAnd (nthBit x (List.replicate k true))
          (nthBit y (List.replicate k true)))
          (boolAnd (boolNot (nthBit x (List.replicate k true)))
          (boolNot (nthBit y (List.replicate k true))))) = true) then [true] else [])) = if x = y then [true] else []
      by_cases hxy : x = y
      · rw [if_pos (hbit.mpr hxy), if_pos hxy]; rfl
      · rw [if_neg (fun h => hxy (hbit.mp h)), if_neg hxy]; rfl
    · have hne : x ≠ y := fun h => hlen (congrArg List.length h)
      simp [hlen, hne, boolAnd]
  · intro u v huv
    simp only [nthBit_eq, huv]

@[bitpoly] theorem bitsEq_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => bitsEq (fx v) (fy v)) := by
  have hpred : BitPoly (fun u : Fin (m + 1) → List Bool =>
      boolOr (boolAnd (nthBit (fx (Fin.tail u)) (u 0)) (nthBit (fy (Fin.tail u)) (u 0)))
        (boolAnd (boolNot (nthBit (fx (Fin.tail u)) (u 0))) (boolNot (nthBit (fy (Fin.tail u)) (u 0))))) := by
    have hx' : BitPoly (fun u : Fin (m + 1) → List Bool => fx (Fin.tail u)) :=
      BitPoly.comp hx (fun i => BitPoly.proj i.succ)
    have hy' : BitPoly (fun u : Fin (m + 1) → List Bool => fy (Fin.tail u)) :=
      BitPoly.comp hy (fun i => BitPoly.proj i.succ)
    have hnx := BitPoly.nthBit hx' (BitPoly.proj 0)
    have hny := BitPoly.nthBit hy' (BitPoly.proj 0)
    exact BitPoly.boolOr (BitPoly.boolAnd hnx hny) (BitPoly.boolAnd (BitPoly.boolNot hnx) (BitPoly.boolNot hny))
  exact BitPoly.boolAnd (BitPoly.unaryEq hx hy) (forallRange_bitPoly hpred hx)

/-! ### 2. Length bounds for signed arithmetic, bounded summation, and exponentiation -/

theorem binSub_length (xs ys : List Bool) :
    (binSub xs ys).length = xs.length + ys.length := by
  unfold binSub
  rw [List.length_reverse]
  have haux : ∀ (u v cl : List Bool), (unpackSnd (binSubAux u v cl)).length = cl.length := by
    intro u v cl
    induction cl with
    | nil => simp [binSubAux]
    | cons _ cs ih =>
      simp only [binSubAux, unpackSnd_packPair, List.length_cons, ih]
  rw [haux, List.length_append]

theorem binAdd_length (xs ys : List Bool) :
    (binAdd xs ys).length = xs.length + ys.length + 1 := by
  unfold binAdd
  rw [binAddWithClock_length, List.length_append]

theorem signedAddBits_length_le (x y : List Bool) :
    (signedAddBits x y).length ≤ x.length + y.length + 2 := by
  unfold signedAddBits
  dsimp only
  have htlx : x.tail.length ≤ x.length := by cases x <;> simp
  have htly : y.tail.length ≤ y.length := by cases y <;> simp
  split_ifs
  · simp only [List.length_cons, binAdd_length]; omega
  · cases binLt x.tail y.tail with
    | nil => simp only [List.length_cons, binSub_length]; omega
    | cons b _ => cases b <;> simp only [List.length_cons, binSub_length] <;> omega

theorem signedMulBits_length_le (x y : List Bool) :
    (signedMulBits x y).length ≤ x.length + y.length + 2 := by
  unfold signedMulBits
  dsimp only
  simp only [List.length_cons, binMul_length]
  have htlx : x.tail.length ≤ x.length := by cases x <;> simp
  have htly : y.tail.length ≤ y.length := by cases y <;> simp
  omega

/-- Subtract two signed words: `x - y = x + (-y)`. -/
def signedSubBits (x y : List Bool) : List Bool :=
  signedAddBits x (signedNegBits y)

theorem signedSubBits_val (x y : List Bool) :
    signedBitsVal (signedSubBits x y) = signedBitsVal x - signedBitsVal y := by
  unfold signedSubBits
  rw [signedAddBits_val, signedNegBits_val]; ring

@[bitpoly] theorem signedSubBits_bitPoly {m : ℕ} {fx fy : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => signedSubBits (fx v) (fy v)) :=
  signedAddBits_bitPoly hx (signedNegBits_bitPoly hy)

/-- Sum signed words `f 0 + f 1 + ... + f (n.length - 1)`. -/
def sumSignedRange (f : List Bool → List Bool) : List Bool → List Bool
  | [] => [false]
  | _ :: cs => signedAddBits (sumSignedRange f cs) (f cs)

theorem sumSignedRange_val (f : List Bool → List Bool) (n : List Bool)
    (hdep : ∀ u v : List Bool, u.length = v.length → signedBitsVal (f u) = signedBitsVal (f v)) :
    signedBitsVal (sumSignedRange f n) =
      ∑ k ∈ Finset.range n.length, signedBitsVal (f (List.replicate k true)) := by
  induction n with
  | nil => simp [sumSignedRange, signedBitsVal, Binary.value]
  | cons _ cs ih =>
    simp only [sumSignedRange, signedAddBits_val, ih, List.length_cons, Finset.sum_range_succ]
    congr 1
    exact hdep cs (List.replicate cs.length true) (by simp)

theorem sumSignedRange_length_le (f : List Bool → List Bool) (n : List Bool) (B : ℕ)
    (hB : ∀ c, c.length ≤ n.length → (f c).length ≤ B) :
    (sumSignedRange f n).length ≤ 1 + n.length * (B + 2) := by
  induction n with
  | nil => simp [sumSignedRange]
  | cons _ cs ih =>
    rw [sumSignedRange]
    have h1 := signedAddBits_length_le (sumSignedRange f cs) (f cs)
    have h2 := ih (fun c hc => hB c (Nat.le_succ_of_le hc))
    have h3 := hB cs (Nat.le_succ _)
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem sumSignedRange_bitPoly {m : ℕ}
    {ff : (Fin (m + 1) → List Bool) → List Bool}
    {fn : (Fin m → List Bool) → List Bool}
    (hf : BitPoly ff) (hn : BitPoly fn) :
    BitPoly (fun v => sumSignedRange (fun i => ff (Fin.cons i v)) (fn v)) := by
  obtain ⟨Cf, Df, hflen⟩ := BitPoly.length_poly hf
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      signedAddBits (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w))))) := by
    have hf' : BitPoly (fun w : Fin (m + 2) → List Bool => ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hf (hs := fun i w => match i with
        | ⟨0, _⟩ => w 0
        | ⟨j + 1, hj⟩ => w ⟨j + 2, by omega⟩) ?_).of_eq fun w => ?_
      · intro i
        cases i using Fin.cases with
        | zero => exact BitPoly.proj 0
        | succ j => exact BitPoly.proj ⟨j.val + 2, by omega⟩
      · congr 1; funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
    exact signedAddBits_bitPoly (BitPoly.proj 1) hf'
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun _ : Fin m → List Bool => [false])
        (fun w : Fin (m + 2) → List Bool => signedAddBits (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (fun w : Fin (m + 2) → List Bool => signedAddBits (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec (Cf + 3) (Df + 1) (BitPoly.const [false]) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin m → List Bool => [false])
        (fun w : Fin (m + 2) → List Bool => signedAddBits (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        (fun w : Fin (m + 2) → List Bool => signedAddBits (w 1) (ff (Fin.cons (w 0) (Fin.tail (Fin.tail w)))))
        clock env = sumSignedRange (fun i => ff (Fin.cons i env)) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (change signedAddBits (recBits _ _ _ cs env) (ff (Fin.cons cs env)) = _; rw [ih, sumSignedRange])
    rw [hEq]
    set N := clock.length + tupleLen env + 1
    let B := Cf * N ^ Df
    have hB : ∀ c, c.length ≤ clock.length → (ff (Fin.cons c env)).length ≤ B := by
      intro c hc
      have h1 := hflen (Fin.cons c env)
      rw [tupleLen_cons] at h1
      exact h1.trans (Nat.mul_le_mul_left Cf (Nat.pow_le_pow_left (by omega) Df))
    have hsum := sumSignedRange_length_le (fun i => ff (Fin.cons i env)) clock B hB
    have hN1 : 1 ≤ N := by omega
    have hpow1 : 1 ≤ N ^ Df := Nat.one_le_pow Df N hN1
    have hpow2 : 1 ≤ N ^ (Df + 1) := Nat.one_le_pow (Df + 1) N hN1
    have hmul : clock.length * (B + 2) ≤ N * ((Cf + 2) * N ^ Df) := by
      have hB2 : B + 2 ≤ (Cf + 2) * N ^ Df := by
        calc Cf * N ^ Df + 2 ≤ Cf * N ^ Df + 2 * N ^ Df := by nlinarith
          _ = (Cf + 2) * N ^ Df := by ring
      exact Nat.mul_le_mul (by omega) hB2
    calc (sumSignedRange (fun i => ff (Fin.cons i env)) clock).length
        ≤ 1 + clock.length * (B + 2) := hsum
      _ ≤ 1 + N * ((Cf + 2) * N ^ Df) := by omega
      _ = 1 + (Cf + 2) * N ^ (Df + 1) := by rw [pow_succ]; ring
      _ ≤ (Cf + 3) * N ^ (Df + 1) := by nlinarith
  have hcomp := BitPoly.comp hrec (hs := fun i (v : Fin m → List Bool) => (Fin.cons (fn v) v : Fin (m + 1) → List Bool) i)
    (fun i => by cases i using Fin.cases with | zero => exact hn | succ j => exact BitPoly.proj j)
  refine hcomp.of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize fn v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> (change signedAddBits (recBits _ _ _ cs v) (ff (Fin.cons cs v)) = _; rw [ih, sumSignedRange])

/-- Compute `x ^ k.length` as a signed word. -/
def signedPow (x : List Bool) : List Bool → List Bool
  | [] => [false, true]
  | _ :: ks => signedMulBits (signedPow x ks) x

theorem signedPow_val (x k : List Bool) :
    signedBitsVal (signedPow x k) = (signedBitsVal x) ^ k.length := by
  induction k with
  | nil => simp [signedPow, signedBitsVal, Binary.value]
  | cons _ ks ih =>
    simp only [signedPow, signedMulBits_val, ih, List.length_cons, pow_succ]

theorem signedPow_length_le (x k : List Bool) :
    (signedPow x k).length ≤ 2 + k.length * (x.length + 2) := by
  induction k with
  | nil => simp [signedPow]
  | cons _ ks ih =>
    rw [signedPow]
    have h := signedMulBits_length_le (signedPow x ks) x
    simp only [List.length_cons, Nat.succ_mul]
    omega

@[bitpoly] theorem signedPow_bitPoly {m : ℕ} {fx fk : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hk : BitPoly fk) :
    BitPoly (fun v => signedPow (fx v) (fk v)) := by
  have hstep : BitPoly (fun w : Fin 3 → List Bool => signedMulBits (w 1) (w 2)) :=
    signedMulBits_bitPoly (BitPoly.proj 1) (BitPoly.proj 2)
  have hrec : BitPoly (fun u : Fin 2 → List Bool =>
      recBits (fun _ : Fin 1 → List Bool => [false, true])
        (fun w : Fin 3 → List Bool => signedMulBits (w 1) (w 2))
        (fun w : Fin 3 → List Bool => signedMulBits (w 1) (w 2))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 3 2 (BitPoly.const [false, true]) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin 1 → List Bool => [false, true])
        (fun w : Fin 3 → List Bool => signedMulBits (w 1) (w 2))
        (fun w : Fin 3 → List Bool => signedMulBits (w 1) (w 2))
        clock env = signedPow (env 0) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (change signedMulBits (recBits _ _ _ cs env) (env 0) = _; rw [ih, signedPow])
    rw [hEq]
    have hlen := signedPow_length_le (env 0) clock
    have ht : tupleLen env = (env 0).length := by simp [tupleLen]
    rw [ht]
    nlinarith
  have hcomp := BitPoly.comp2 hrec hk hx
  refine hcomp.of_eq fun v => ?_
  change recBits _ _ _ (fk v) ![fx v] = signedPow (fx v) (fk v)
  generalize fk v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> (change signedMulBits (recBits _ _ _ cs ![fx v]) (fx v) = _; rw [ih, signedPow])

/-! ### 3. Canonical dense re-encoding from fixed-width signed tables in `BitPoly` -/

/-- Strip leading `false` bits from an MSB-first list (used on reversed LSB-first lists). -/
def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: tl => stripLeadingFalse tl
  | true :: tl => true :: tl

theorem stripLeadingFalse_length_le (bs : List Bool) :
    (stripLeadingFalse bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [stripLeadingFalse]
  | cons b tl ih => cases b <;> simp [stripLeadingFalse] <;> omega

@[bitpoly] theorem stripLeadingFalse_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) :
    BitPoly (fun v => stripLeadingFalse (fx v)) := by
  have hrec : BitPoly (fun u : Fin 1 → List Bool =>
      recBits (fun _ : Fin 0 → List Bool => [])
        (fun w : Fin 2 → List Bool => w 1)
        (fun w : Fin 2 → List Bool => true :: w 0)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0)) (BitPoly.proj 1)
      (BitPoly.cons true (BitPoly.proj 0))
    intro clock env
    have hEq : recBits (fun _ : Fin 0 → List Bool => [])
        (fun w : Fin 2 → List Bool => w 1)
        (fun w : Fin 2 → List Bool => true :: w 0)
        clock env = stripLeadingFalse clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b with
        | false => change recBits _ _ _ cs env = stripLeadingFalse cs; exact ih
        | true => rfl
    rw [hEq]
    have hlen := stripLeadingFalse_length_le clock
    simp only [pow_one, one_mul]; omega
  have hEq : ∀ (clock : List Bool) (env : Fin 0 → List Bool),
      recBits (fun _ : Fin 0 → List Bool => [])
        (fun w : Fin 2 → List Bool => w 1)
        (fun w : Fin 2 → List Bool => true :: w 0)
        clock env = stripLeadingFalse clock := by
    intro clock env
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b with
      | false => change recBits _ _ _ cs env = stripLeadingFalse cs; exact ih
      | true => rfl
  exact (BitPoly.comp1 hrec hx).of_eq fun v => hEq (fx v) _

/-- Encode each bit `b` of a stripped LSB-first natural number as `[false, b]`, terminated by `[true, true]`. -/
def encodeStrippedNatBits : List Bool → List Bool
  | [] => [true, true]
  | b :: tl => false :: b :: encodeStrippedNatBits tl

theorem encodeStrippedNatBits_length (bs : List Bool) :
    (encodeStrippedNatBits bs).length = 2 * bs.length + 2 := by
  induction bs with
  | nil => rfl
  | cons b tl ih => simp [encodeStrippedNatBits, ih]; omega

@[bitpoly] theorem encodeStrippedNatBits_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) :
    BitPoly (fun v => encodeStrippedNatBits (fx v)) := by
  have hrec : BitPoly (fun u : Fin 1 → List Bool =>
      recBits (fun _ : Fin 0 → List Bool => [true, true])
        (fun w : Fin 2 → List Bool => false :: false :: w 1)
        (fun w : Fin 2 → List Bool => false :: true :: w 1)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 2 1 (BitPoly.const [true, true])
      (BitPoly.cons false (BitPoly.cons false (BitPoly.proj 1)))
      (BitPoly.cons false (BitPoly.cons true (BitPoly.proj 1)))
    intro clock env
    have hEq : recBits (fun _ : Fin 0 → List Bool => [true, true])
        (fun w : Fin 2 → List Bool => false :: false :: w 1)
        (fun w : Fin 2 → List Bool => false :: true :: w 1)
        clock env = encodeStrippedNatBits clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;> (change false :: _ :: recBits _ _ _ cs env = _; rw [ih]; rfl)
    rw [hEq, encodeStrippedNatBits_length]
    simp only [pow_one]; omega
  have hEq : ∀ (clock : List Bool) (env : Fin 0 → List Bool),
      recBits (fun _ : Fin 0 → List Bool => [true, true])
        (fun w : Fin 2 → List Bool => false :: false :: w 1)
        (fun w : Fin 2 → List Bool => false :: true :: w 1)
        clock env = encodeStrippedNatBits clock := by
    intro clock env
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;> (change false :: _ :: recBits _ _ _ cs env = _; rw [ih]; rfl)
  exact (BitPoly.comp1 hrec hx).of_eq fun v => hEq (fx v) _

/-- Canonical `Smale5.encodeNatBits` computed from an arbitrary LSB-first binary word `bs`. -/
def encodeNatBitsFromLSB (bs : List Bool) : List Bool :=
  encodeStrippedNatBits (stripLeadingFalse bs.reverse).reverse

private theorem stripLeadingFalse_reverse_value (bs : List Bool) :
    Binary.value (stripLeadingFalse bs.reverse).reverse = Binary.value bs := by
  have hrev : ∀ xs : List Bool, Binary.value (stripLeadingFalse xs).reverse = Binary.value xs.reverse := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b tl ih =>
      cases b with
      | true => rfl
      | false =>
        simp only [stripLeadingFalse, List.reverse_cons]
        rw [ih]
        have happ : ∀ (l : List Bool), Binary.value (l ++ [false]) = Binary.value l := by
          intro l; induction l with
          | nil => rfl
          | cons a as iha => simp [Binary.value, iha]
        exact (happ tl.reverse).symm
  simpa using hrev bs.reverse

private theorem stripLeadingFalse_not_ends_false (xs : List Bool) :
    match stripLeadingFalse xs with
    | [] => True
    | b :: _ => b = true := by
  induction xs with
  | nil => trivial
  | cons b tl ih => cases b with | false => exact ih | true => rfl

private theorem encodeStrippedNatBits_eq_encodeNatBits (bs : List Bool)
    (hlast : bs = [] ∨ bs.getLast? = some true) :
    encodeStrippedNatBits bs = Smale5.encodeNatBits (Binary.value bs) := by
  induction bs with
  | nil => simp [encodeStrippedNatBits, Binary.value, Smale5.encodeNatBits]
  | cons b tl ih =>
    have hval_ne : Binary.value (b :: tl) ≠ 0 := by
      rcases hlast with h | h
      · cases h
      · cases tl with
        | nil =>
          simp at h; subst h; simp [Binary.value]
        | cons c cs =>
          have htl_last : (c :: cs).getLast? = some true := by simpa using h
          have htl_ne : Binary.value (c :: cs) ≠ 0 := by
            clear ih h
            induction cs generalizing c with
            | nil => simp at htl_last; subst htl_last; simp [Binary.value]
            | cons d ds ihd =>
              have h1 := ihd d (by simpa using htl_last)
              show c.toNat + 2 * Binary.value (d :: ds) ≠ 0
              cases c <;> simp [Bool.toNat, h1]
          show b.toNat + 2 * Binary.value (c :: cs) ≠ 0
          cases b <;> simp [Bool.toNat, htl_ne]
    have hdiv : Binary.value (b :: tl) / 2 = Binary.value tl := by
      cases b with
      | false => simp only [Binary.value, Bool.toNat_false, zero_add]; omega
      | true => simp only [Binary.value, Bool.toNat_true]; omega
    have hmod : decide (Binary.value (b :: tl) % 2 = 1) = b := by
      cases b with
      | false => simp only [Binary.value, Bool.toNat_false, zero_add, Nat.mul_mod_right]; decide
      | true =>
        simp only [Binary.value, Bool.toNat_true]
        have : (1 + 2 * Binary.value tl) % 2 = 1 := by omega
        simp [this]
    have htl_last : tl = [] ∨ tl.getLast? = some true := by
      cases tl with
      | nil => left; rfl
      | cons c cs =>
        right
        rcases hlast with h | h
        · cases h
        · simpa using h
    conv_rhs => unfold Smale5.encodeNatBits
    rw [dif_neg hval_ne, hmod, hdiv, ← ih htl_last]
    rfl

theorem encodeNatBitsFromLSB_eq (bs : List Bool) :
    encodeNatBitsFromLSB bs = Smale5.encodeNatBits (Binary.value bs) := by
  unfold encodeNatBitsFromLSB
  rw [encodeStrippedNatBits_eq_encodeNatBits, stripLeadingFalse_reverse_value]
  have hhead := stripLeadingFalse_not_ends_false bs.reverse
  cases h : stripLeadingFalse bs.reverse with
  | nil => left; rfl
  | cons a as =>
    rw [h] at hhead; subst hhead
    right; simp

@[bitpoly] theorem encodeNatBitsFromLSB_bitPoly {m : ℕ} {fx : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) :
    BitPoly (fun v => encodeNatBitsFromLSB (fx v)) := by
  unfold encodeNatBitsFromLSB
  exact encodeStrippedNatBits_bitPoly (BitPoly.reverse (stripLeadingFalse_bitPoly (BitPoly.reverse hx)))

/-- Canonical `Smale5.encodeIntBits` computed from a signed word `s`. -/
def encodeIntBitsFromSigned (s : List Bool) : List Bool :=
  match signedIsZeroBits s with
  | true :: _ => [false, true, true]
  | _ =>
    let neg : Bool := match s with | true :: _ => true | _ => false
    neg :: encodeNatBitsFromLSB s.tail

theorem encodeIntBitsFromSigned_eq (s : List Bool) :
    encodeIntBitsFromSigned s = Smale5.encodeIntBits (signedBitsVal s) := by
  unfold encodeIntBitsFromSigned
  rw [signedIsZeroBits_eq]
  split_ifs with h0
  · rw [h0]
    simp [Smale5.encodeIntBits, Smale5.encodeNatBits]
  · cases s with
    | nil =>
      exfalso; apply h0; simp [signedBitsVal, Binary.value]
    | cons b bs =>
      have hpos : 0 < Binary.value bs := by
        by_contra hle
        have hz : Binary.value bs = 0 := by omega
        apply h0
        cases b <;> simp [signedBitsVal, hz]
      cases b with
      | false =>
        have hlt : ¬ ((Binary.value bs : ℤ) < 0) := by omega
        simp only [List.tail_cons, signedBitsVal, Smale5.encodeIntBits, Int.natAbs_natCast,
          encodeNatBitsFromLSB_eq]
        congr 1
      | true =>
        have hlt : -(Binary.value bs : ℤ) < 0 := by omega
        simp only [List.tail_cons, signedBitsVal, Smale5.encodeIntBits, Int.natAbs_neg,
          Int.natAbs_natCast, encodeNatBitsFromLSB_eq]
        congr 1; exact (decide_eq_true_eq.mpr hlt).symm

@[bitpoly] theorem encodeIntBitsFromSigned_bitPoly {m : ℕ} {fs : (Fin m → List Bool) → List Bool}
    (hs : BitPoly fs) :
    BitPoly (fun v => encodeIntBitsFromSigned (fs v)) := by
  have hz := signedIsZeroBits_bitPoly hs
  have hmag := encodeNatBitsFromLSB_bitPoly (BitPoly.tail hs)
  have hF := BitPoly.cons false hmag
  have hT := BitPoly.cons true hmag
  have hnonz := BitPoly.cond hs hF hF hT
  refine (BitPoly.cond hz hnonz hnonz (BitPoly.const [false, true, true])).of_eq fun v => ?_
  unfold encodeIntBitsFromSigned
  cases signedIsZeroBits (fs v) with
  | nil => cases fs v with | nil => rfl | cons b _ => cases b <;> rfl
  | cons c _ =>
    cases c with
    | false => cases fs v with | nil => rfl | cons b _ => cases b <;> rfl
    | true => rfl

/-- Unary `choose(u.length, 2)`. -/
def unaryChoose2 (u : List Bool) : List Bool :=
  List.replicate (u.length.choose 2) true

theorem unaryChoose2_length (u : List Bool) :
    (unaryChoose2 u).length = u.length * (u.length - 1) / 2 := by
  simp [unaryChoose2, Nat.choose_two_right]

/-- Number of triangular coefficients `(d + 1) * (d + 2) / 2` in unary. -/
def triNumUnary (dU : List Bool) : List Bool :=
  unaryChoose2 (true :: true :: dU)

theorem triNumUnary_length (dU : List Bool) :
    (triNumUnary dU).length = (dU.length + 1) * (dU.length + 2) / 2 := by
  unfold triNumUnary
  rw [unaryChoose2_length]
  simp only [List.length_cons]
  have h : (dU.length + 1 + 1) * (dU.length + 1) = (dU.length + 1) * (dU.length + 2) := by ring
  simpa using congrArg (· / 2) h

@[bitpoly] theorem triNumUnary_bitPoly {m : ℕ} {fd : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) :
    BitPoly (fun v => triNumUnary (fd v)) :=
  BitPoly.unaryChoose2 (BitPoly.cons true (BitPoly.cons true hd))

/-- Re-encode a dense bivariate polynomial from unary degree `dU`, unary word width `wU`,
and packed signed-word table `table`. -/
def reencodeDenseFromTable (dU wU table : List Bool) : List Bool :=
  encodeNatBitsFromLSB (encodeNatUnary dU) ++
    concatRows (fun idxU => encodeIntBitsFromSigned (sliceAt wU table idxU)) (triNumUnary dU)

@[bitpoly] theorem reencodeDenseFromTable_bitPoly {m : ℕ}
    {fd fw ft : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (ht : BitPoly ft) :
    BitPoly (fun v => reencodeDenseFromTable (fd v) (fw v) (ft v)) := by
  unfold reencodeDenseFromTable
  have h1 := encodeNatBitsFromLSB_bitPoly (BitPoly.encodeNatUnary hd)
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      encodeIntBitsFromSigned (sliceAt (fw (Fin.tail u)) (ft (Fin.tail u)) (u 0))) := by
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have ht' := BitPoly.comp ht (fun i => BitPoly.proj i.succ)
    exact encodeIntBitsFromSigned_bitPoly (sliceAt_bitPoly hw' ht' (BitPoly.proj 0))
  exact BitPoly.append h1 (concatRows_bitPoly hrow (triNumUnary_bitPoly hd))

/-- Check that either `d = 0` or at least one top-degree coefficient `(i, d - i)` is nonzero. -/
def topRowNonzero (dU wU table : List Bool) : List Bool :=
  boolOr (unaryEq dU [])
    (existsRange (fun iU =>
      boolNot (signedIsZeroBits (sliceAt wU table (unaryChoose2 (true :: dU) ++ iU))))
      (true :: dU))

@[bitpoly] theorem topRowNonzero_bitPoly {m : ℕ}
    {fd fw ft : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (ht : BitPoly ft) :
    BitPoly (fun v => topRowNonzero (fd v) (fw v) (ft v)) := by
  unfold topRowNonzero
  have h1 := BitPoly.unaryEq hd (BitPoly.nil (m := m))
  have hpred : BitPoly (fun u : Fin (m + 1) → List Bool =>
      boolNot (signedIsZeroBits (sliceAt (fw (Fin.tail u)) (ft (Fin.tail u))
        (unaryChoose2 (true :: fd (Fin.tail u)) ++ u 0)))) := by
    have hd' := BitPoly.comp hd (fun i => BitPoly.proj i.succ)
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have ht' := BitPoly.comp ht (fun i => BitPoly.proj i.succ)
    exact BitPoly.boolNot (signedIsZeroBits_bitPoly
      (sliceAt_bitPoly hw' ht' (BitPoly.append (BitPoly.unaryChoose2 (BitPoly.cons true hd')) (BitPoly.proj 0))))
  exact BitPoly.boolOr h1 (existsRange_bitPoly hpred (BitPoly.cons true hd))

/-- Extract the coefficient list from a packed fixed-width signed-word table. -/
def coeffsFromTable (count W : ℕ) (table : List Bool) : List ℤ :=
  (List.range count).map (fun idx =>
    signedBitsVal (sliceAt (List.replicate W true) table (List.replicate idx true)))

/-- Reconstruct the `IntBivPoly` represented by `(d, W, table)`. -/
noncomputable def polyFromTable (d W : ℕ) (table : List Bool) : IntBivPoly :=
  Smale5.polyFromPairs ((Smale5.triCoords d).zip (coeffsFromTable ((d + 1) * (d + 2) / 2) W table))

theorem concatRows_eq_flatMap_range (rowFn : List Bool → List Bool) (rows : List Bool)
    (hdep : ∀ u v : List Bool, u.length = v.length → rowFn u = rowFn v) :
    concatRows rowFn rows = (List.range rows.length).flatMap (fun k => rowFn (List.replicate k true)) := by
  induction rows with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    simp only [concatRows, List.length_cons, List.range_succ, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ih]
    congr 1
    exact hdep cs (List.replicate cs.length true) (by simp)

theorem sliceAt_length_dep (w1 w2 arr i1 i2 : List Bool)
    (hw : w1.length = w2.length) (hi : i1.length = i2.length) :
    sliceAt w1 arr i1 = sliceAt w2 arr i2 := by
  simp [sliceAt, hw, hi]

theorem reencodeDenseFromTable_eq (dU wU table : List Bool) :
    reencodeDenseFromTable dU wU table =
      Smale5.encodeNatBits dU.length ++
        Smale5.encodeIntList (coeffsFromTable ((dU.length + 1) * (dU.length + 2) / 2) wU.length table) := by
  unfold reencodeDenseFromTable
  congr 1
  · rw [encodeNatBitsFromLSB_eq]
    -- Binary.value (encodeNatUnary dU) = dU.length
    have hval : Binary.value (encodeNatUnary dU) = dU.length := by
      induction dU with
      | nil => simp [encodeNatUnary, Binary.value]
      | cons _ tl ih =>
        simp only [encodeNatUnary, List.length_cons]
        have hsucc : ∀ ds : List Bool, Binary.value (binSucc ds) = Binary.value ds + 1 := by
          intro ds
          induction ds with
          | nil => simp [binSucc, Binary.value]
          | cons b bs ihb =>
            cases b with
            | false => simp [binSucc, Binary.value]; omega
            | true => simp [binSucc, Binary.value, ihb]; omega
        rw [hsucc, ih]
    rw [hval]
  · rw [concatRows_eq_flatMap_range]
    · rw [triNumUnary_length]
      unfold Smale5.encodeIntList coeffsFromTable
      rw [List.flatMap_map]
      congr 1; funext k
      rw [encodeIntBitsFromSigned_eq]
      rw [sliceAt_length_dep wU (List.replicate wU.length true) table _ _ (by simp) rfl]
    · intro u v huv
      rw [sliceAt_length_dep wU wU table u v rfl huv]

/-- Key soundness bridge: if `reencodeDenseFromTable dU wU table = x` and
`topRowNonzero dU wU table = [true]`, then `decodeDense x = some (polyFromTable dU.length wU.length table)`
and `x = encodeDense (polyFromTable dU.length wU.length table)`. -/
theorem reencodeDense_sound (dU wU table x : List Bool)
    (heq : reencodeDenseFromTable dU wU table = x)
    (htop : topRowNonzero dU wU table = [true]) :
    Smale5.decodeDense x = some (polyFromTable dU.length wU.length table) ∧
    x = Smale5.encodeDense (polyFromTable dU.length wU.length table) := by
  set d := dU.length
  set W := wU.length
  set cs := coeffsFromTable ((d + 1) * (d + 2) / 2) W table
  have hcs_len : cs.length = (d + 1) * (d + 2) / 2 := by simp [cs, coeffsFromTable]
  have hx : x = Smale5.encodeNatBits d ++ Smale5.encodeIntList cs := by
    rw [← heq, reencodeDenseFromTable_eq]
  -- Show d = 0 ∨ ∃ p ∈ (triCoords d).zip cs, p.1.1 + p.1.2 = d ∧ p.2 ≠ 0
  have htop_cond : d = 0 ∨ ∃ i ≤ d, cs[(d * (d + 1) / 2) + i]?.getD 0 ≠ 0 := by
    unfold topRowNonzero at htop
    rw [unaryEq_eq, existsRange_eq] at htop
    · by_cases hd0 : dU.length = 0
      · left; exact hd0
      · right
        have hne : ¬ (dU.length = ([] : List Bool).length) := by simpa using hd0
        simp only [hne, ↓reduceIte, boolOr] at htop
        split_ifs at htop with hex
        · obtain ⟨i, hi, hit⟩ := hex
          simp only [List.length_cons] at hi
          refine ⟨i, by omega, ?_⟩
          have hidx_len : (unaryChoose2 (true :: dU) ++ List.replicate i true).length = d * (d + 1) / 2 + i := by
            rw [List.length_append, unaryChoose2_length, List.length_cons, List.length_replicate]
            simp only [d, Nat.add_sub_cancel]; rw [Nat.mul_comm]
          have hidx_lt : d * (d + 1) / 2 + i < (d + 1) * (d + 2) / 2 := by
            have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
              have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
              rw [h1, Nat.add_mul_div_left _ _ (by decide)]
            omega
          have hget : cs[d * (d + 1) / 2 + i]?.getD 0 =
              signedBitsVal (sliceAt wU table (unaryChoose2 (true :: dU) ++ List.replicate i true)) := by
            simp only [cs, coeffsFromTable, List.getElem?_map, List.getElem?_range hidx_lt,
              Option.map_some, Option.getD_some]
            congr 1
            exact sliceAt_length_dep (List.replicate W true) wU table _ _ (by simp [W]) (by simp [hidx_len])
          rw [hget]
          intro hzero
          rw [signedIsZeroBits_eq, if_pos hzero] at hit
          simp [boolNot, isBitTrue] at hit
    · intro u v huv
      have hsl := sliceAt_length_dep wU wU table (unaryChoose2 (true :: dU) ++ u)
        (unaryChoose2 (true :: dU) ++ v) rfl (by simp [huv])
      rw [hsl]
  have htri_len : ∀ k : ℕ, (Smale5.triCoords k).length = (k + 1) * (k + 2) / 2 := by
    intro k
    induction k with
    | zero => simp [Smale5.triCoords]
    | succ m ihm =>
      unfold Smale5.triCoords at ihm ⊢
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ihm, List.length_map, List.length_range]
      have h1 : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
  have htri_nodup : (Smale5.triCoords d).Nodup := by
    unfold Smale5.triCoords
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => (List.nodup_range).map (fun a b hab => (Prod.mk.inj hab).1),
      (List.nodup_range).pairwise_of_forall_ne (fun k₁ _ k₂ _ hne p hp₁ hp₂ => by
        simp only [List.mem_map, List.mem_range] at hp₁ hp₂
        rcases hp₁ with ⟨i₁, hi₁, rfl⟩
        rcases hp₂ with ⟨i₂, hi₂, hEq⟩
        have h1 : i₂ = i₁ := (Prod.mk.inj hEq).1
        have h2 : k₂ - i₂ = k₁ - i₁ := (Prod.mk.inj hEq).2
        omega)⟩
  have hcoeff_zip : ∀ (ps : List ((ℕ × ℕ) × ℤ)), (ps.map Prod.fst).Nodup →
      ∀ (i j : ℕ), (Smale5.polyFromPairs ps).coeff (Smale5.monomialExp i j) =
        match ps.find? (fun p => decide (p.1 = (i, j))) with
        | some p => p.2
        | none => 0 := by
    intro ps
    induction ps with
    | nil => intro _ _ _; simp [Smale5.polyFromPairs]
    | cons p tl ih =>
      intro hnd i j
      have hnd_tl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hp_not : p.1 ∉ tl.map Prod.fst := (List.nodup_cons.mp hnd).1
      change (MvPolynomial.monomial (Smale5.monomialExp p.1.1 p.1.2) p.2 + Smale5.polyFromPairs tl).coeff (Smale5.monomialExp i j) = _
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, List.find?_cons]
      have hmon : Smale5.monomialExp p.1.1 p.1.2 = Smale5.monomialExp i j ↔ p.1 = (i, j) := by
        constructor
        · intro h
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
          have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) h
          simp [Smale5.monomialExp] at h0 h1
          exact Prod.ext h0 h1
        · intro h; rw [h]
      by_cases hpe : p.1 = (i, j)
      · have htl_none : tl.find? (fun q => decide (q.1 = (i, j))) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simp only [decide_eq_true_eq]
          intro hqeq
          apply hp_not
          rw [hpe, ← hqeq]
          exact List.mem_map_of_mem hq
        rw [ih hnd_tl i j, htl_none]
        simp [hmon.mpr hpe, hpe]
      · rw [if_neg (mt hmon.mp hpe), zero_add, ih hnd_tl i j]
        simp [hpe]
  have hzip_fst : ((Smale5.triCoords d).zip cs).map Prod.fst = Smale5.triCoords d :=
    List.map_fst_zip (by rw [htri_len d, hcs_len])
  have hzip_nodup : (((Smale5.triCoords d).zip cs).map Prod.fst).Nodup := by
    rw [hzip_fst]; exact htri_nodup
  -- Prove (polyFromTable d W table).totalDegree = d
  have hdeg_le : (polyFromTable d W table).totalDegree ≤ d := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have hcoeff_ne : (polyFromTable d W table).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have heeq : e = Smale5.monomialExp (e 0) (e 1) := by
      ext k; fin_cases k <;> simp [Smale5.monomialExp]
    rw [heeq, polyFromTable, hcoeff_zip _ hzip_nodup] at hcoeff_ne
    cases hfind : ((Smale5.triCoords d).zip cs).find? (fun p => decide (p.1 = (e 0, e 1))) with
    | none => rw [hfind] at hcoeff_ne; exact absurd rfl hcoeff_ne
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = (e 0, e 1) := by simpa using List.find?_some hfind
      have hfst_mem : (e 0, e 1) ∈ Smale5.triCoords d := by
        rw [← hp_eq, ← hzip_fst]; exact List.mem_map_of_mem hp_mem
      unfold Smale5.triCoords at hfst_mem
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hfst_mem
      rcases hfst_mem with ⟨k, hk, i', hi', hEq⟩
      rcases Prod.mk.inj hEq with ⟨h0, h1⟩
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
  have hdeg_eq : (polyFromTable d W table).totalDegree = d := by
    rcases htop_cond with hd0 | ⟨i, hi, hne⟩
    · omega
    · apply le_antisymm hdeg_le
      have hidx_lt : d * (d + 1) / 2 + i < (d + 1) * (d + 2) / 2 := by
        have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
        have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
          rw [h1, Nat.add_mul_div_left _ _ (by decide)]
        omega
      have hcoord : (Smale5.triCoords d)[d * (d + 1) / 2 + i]'(by rw [htri_len]; omega) = (i, d - i) := by
        have hsplit : Smale5.triCoords d =
            (List.range d).flatMap (fun m => (List.range (m + 1)).map (fun j => (j, m - j))) ++
            (List.range (d + 1)).map (fun j => (j, d - j)) := by
          unfold Smale5.triCoords
          nth_rw 1 [List.range_succ]; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hpref_len : ((List.range d).flatMap (fun m => (List.range (m + 1)).map (fun j => (j, m - j)))).length =
            d * (d + 1) / 2 := by
          clear hdeg_le hzip_nodup hzip_fst htri_nodup hne hi hidx_lt hx hcs_len cs
          induction d with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ihk, List.length_map, List.length_range]
            have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by decide)]
        have hget_app : (Smale5.triCoords d)[d * (d + 1) / 2 + i]'(by rw [htri_len]; omega) =
            ((List.range (d + 1)).map (fun j => (j, d - j)))[i]'(by simp; omega) := by
          simp only [hsplit]
          rw [List.getElem_append_right (by omega)]
          simp [hpref_len]
        rw [hget_app]; simp
      have hcoeff_ne : (polyFromTable d W table).coeff (Smale5.monomialExp i (d - i)) ≠ 0 := by
        rw [polyFromTable, hcoeff_zip _ hzip_nodup]
        have hziplen : ((Smale5.triCoords d).zip cs).length = (d + 1) * (d + 2) / 2 := by
          rw [List.length_zip, htri_len d, hcs_len, min_self]
        have hmem_zip : ((i, d - i), cs[d * (d + 1) / 2 + i]'(by omega)) ∈ (Smale5.triCoords d).zip cs := by
          have := List.getElem_mem (l := (Smale5.triCoords d).zip cs) (n := d * (d + 1) / 2 + i) (by omega)
          rw [List.getElem_zip, hcoord] at this
          exact this
        cases hfind : ((Smale5.triCoords d).zip cs).find? (fun p => decide (p.1 = (i, d - i))) with
        | none =>
          have := (List.find?_eq_none.mp hfind) _ hmem_zip
          simp at this
        | some p =>
          have hp_mem := List.mem_of_find?_eq_some hfind
          have hp_eq : p.1 = (i, d - i) := by simpa using List.find?_some hfind
          have hpeq : p = ((i, d - i), cs[d * (d + 1) / 2 + i]'(by omega)) := by
            -- The first coordinates are distinct, so each exponent pair occurs at most once.
            obtain ⟨idx1, hidx1, rfl⟩ := List.getElem_of_mem hp_mem
            obtain ⟨idx2, hidx2, h2eq⟩ := List.getElem_of_mem hmem_zip
            have h12 : idx1 = idx2 := by
              have hnod := List.nodup_iff_injective_getElem.mp hzip_nodup
              have hi1' : idx1 < (((Smale5.triCoords d).zip cs).map Prod.fst).length := by
                rw [List.length_map]; exact hidx1
              have hi2' : idx2 < (((Smale5.triCoords d).zip cs).map Prod.fst).length := by
                rw [List.length_map]; exact hidx2
              have hf1 : (((Smale5.triCoords d).zip cs).map Prod.fst)[(⟨idx1, hi1'⟩ : Fin _).val] =
                  (((Smale5.triCoords d).zip cs).map Prod.fst)[(⟨idx2, hi2'⟩ : Fin _).val] := by
                simp only [List.getElem_map, hp_eq, h2eq]
              exact congrArg Fin.val (hnod hf1)
            subst h12; exact h2eq
          rw [hpeq]
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hne
          exact hne
      have hsupp : Smale5.monomialExp i (d - i) ∈ (polyFromTable d W table).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff_ne
      have hle := MvPolynomial.le_totalDegree hsupp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      simp only [Smale5.monomialExp, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at hle
      omega
  -- Prove decodeDense x = some (polyFromTable d W table)
  have hdec : Smale5.decodeDense x = some (polyFromTable d W table) := by
    unfold Smale5.decodeDense
    rw [hx, Smale5.decodeNatBits_encodeNatBits]
    dsimp only
    rw [htri_len d, ← hcs_len]
    have hdecL := Smale5.decodeIntList_encodeIntList cs []
    rw [List.append_nil] at hdecL
    rw [hdecL]
    dsimp only
    change (if (polyFromTable d W table).totalDegree = d then some (polyFromTable d W table) else none) = _
    rw [if_pos hdeg_eq]
  refine ⟨hdec, ?_⟩
  -- Also x = encodeDense (polyFromTable d W table)
  unfold Smale5.encodeDense
  rw [hdeg_eq, hx]
  congr 2
  apply List.ext_getElem (by simp [htri_len d, hcs_len])
  intro idx h1 h2
  rw [List.getElem_map]
  unfold Smale5.coeffIJ polyFromTable
  rw [hcoeff_zip _ hzip_nodup]
  have hidx_tri : idx < (Smale5.triCoords d).length := by simpa using h2
  have hmem_zip : ((Smale5.triCoords d)[idx]'hidx_tri, cs[idx]'h1) ∈ (Smale5.triCoords d).zip cs := by
    have := List.getElem_mem (l := (Smale5.triCoords d).zip cs) (n := idx) (by rw [List.length_zip]; omega)
    rwa [List.getElem_zip] at this
  cases hfind : ((Smale5.triCoords d).zip cs).find? (fun p => decide (p.1 = (Smale5.triCoords d)[idx]'hidx_tri)) with
  | none =>
    have := (List.find?_eq_none.mp hfind) _ hmem_zip
    simp at this
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = (Smale5.triCoords d)[idx]'hidx_tri := by simpa using List.find?_some hfind
    obtain ⟨idx1, hidx1, rfl⟩ := List.getElem_of_mem hp_mem
    have h12 : idx1 = idx := by
      have hnod := List.nodup_iff_injective_getElem.mp hzip_nodup
      have hi1' : idx1 < (((Smale5.triCoords d).zip cs).map Prod.fst).length := by
        rw [List.length_map]; exact hidx1
      have hi2' : idx < (((Smale5.triCoords d).zip cs).map Prod.fst).length := by
        rw [List.length_map, List.length_zip]; omega
      have hf1 : (((Smale5.triCoords d).zip cs).map Prod.fst)[(⟨idx1, hi1'⟩ : Fin _).val] =
          (((Smale5.triCoords d).zip cs).map Prod.fst)[(⟨idx, hi2'⟩ : Fin _).val] := by
        simp only [List.getElem_map, List.getElem_zip]; simpa using hp_eq
      exact congrArg Fin.val (hnod hf1)
    subst h12
    simp [List.getElem_zip]

/-! ### 4. Univariate and bivariate polynomial evaluation in `BitPoly` -/

/-- Evaluate univariate polynomial `∑_{i=0}^{mU.length} coeffs[i] * x^i` in `BitPoly`. -/
def evalPoly1Bits (mU wU coeffs xWord : List Bool) : List Bool :=
  sumSignedRange (fun iU => signedMulBits (sliceAt wU coeffs iU) (signedPow xWord iU)) (true :: mU)

theorem evalPoly1Bits_val (mU wU coeffs xWord : List Bool) :
    signedBitsVal (evalPoly1Bits mU wU coeffs xWord) =
      ∑ i ∈ Finset.range (mU.length + 1),
        signedBitsVal (sliceAt wU coeffs (List.replicate i true)) * (signedBitsVal xWord) ^ i := by
  unfold evalPoly1Bits
  rw [sumSignedRange_val]
  · simp only [List.length_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [signedMulBits_val, signedPow_val, List.length_replicate]
  · intro u v huv
    rw [signedMulBits_val, signedMulBits_val, signedPow_val, signedPow_val, huv,
      sliceAt_length_dep wU wU coeffs u v rfl huv]

@[bitpoly] theorem evalPoly1Bits_bitPoly {m : ℕ}
    {fm fw fc fx : (Fin m → List Bool) → List Bool}
    (hm : BitPoly fm) (hw : BitPoly fw) (hc : BitPoly fc) (hx : BitPoly fx) :
    BitPoly (fun v => evalPoly1Bits (fm v) (fw v) (fc v) (fx v)) := by
  unfold evalPoly1Bits
  have hterm : BitPoly (fun u : Fin (m + 1) → List Bool =>
      signedMulBits (sliceAt (fw (Fin.tail u)) (fc (Fin.tail u)) (u 0))
        (signedPow (fx (Fin.tail u)) (u 0))) := by
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have hc' := BitPoly.comp hc (fun i => BitPoly.proj i.succ)
    have hx' := BitPoly.comp hx (fun i => BitPoly.proj i.succ)
    exact signedMulBits_bitPoly (sliceAt_bitPoly hw' hc' (BitPoly.proj 0))
      (signedPow_bitPoly hx' (BitPoly.proj 0))
  exact sumSignedRange_bitPoly hterm (BitPoly.cons true hm)

/-- Evaluate one homogeneous row `k` of a triangular bivariate table:
`∑_{i=0}^{k} table[choose2(k+1) + i] * x^i * y^(k-i)`. -/
def evalTriRowBits (kU wU table xWord yWord : List Bool) : List Bool :=
  sumSignedRange (fun iU =>
    signedMulBits (sliceAt wU table (unaryChoose2 (true :: kU) ++ iU))
      (signedMulBits (signedPow xWord iU) (signedPow yWord (kU.drop iU.length))))
    (true :: kU)

@[bitpoly] theorem evalTriRowBits_bitPoly {m : ℕ}
    {fk fw ft fx fy : (Fin m → List Bool) → List Bool}
    (hk : BitPoly fk) (hw : BitPoly fw) (ht : BitPoly ft) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => evalTriRowBits (fk v) (fw v) (ft v) (fx v) (fy v)) := by
  unfold evalTriRowBits
  have hterm : BitPoly (fun u : Fin (m + 1) → List Bool =>
      signedMulBits (sliceAt (fw (Fin.tail u)) (ft (Fin.tail u)) (unaryChoose2 (true :: fk (Fin.tail u)) ++ u 0))
        (signedMulBits (signedPow (fx (Fin.tail u)) (u 0))
          (signedPow (fy (Fin.tail u)) ((fk (Fin.tail u)).drop (u 0).length)))) := by
    have hk' := BitPoly.comp hk (fun i => BitPoly.proj i.succ)
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have ht' := BitPoly.comp ht (fun i => BitPoly.proj i.succ)
    have hx' := BitPoly.comp hx (fun i => BitPoly.proj i.succ)
    have hy' := BitPoly.comp hy (fun i => BitPoly.proj i.succ)
    exact signedMulBits_bitPoly
      (sliceAt_bitPoly hw' ht' (BitPoly.append (BitPoly.unaryChoose2 (BitPoly.cons true hk')) (BitPoly.proj 0)))
      (signedMulBits_bitPoly (signedPow_bitPoly hx' (BitPoly.proj 0))
        (signedPow_bitPoly hy' (BitPoly.drop (BitPoly.proj 0) hk')))
  exact sumSignedRange_bitPoly hterm (BitPoly.cons true hk)

/-- Evaluate a dense triangular bivariate polynomial `(dU, wU, table)` at `(xWord, yWord)`. -/
def evalPoly2Bits (dU wU table xWord yWord : List Bool) : List Bool :=
  sumSignedRange (fun kU => evalTriRowBits kU wU table xWord yWord) (true :: dU)

@[bitpoly] theorem evalPoly2Bits_bitPoly {m : ℕ}
    {fd fw ft fx fy : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (ht : BitPoly ft) (hx : BitPoly fx) (hy : BitPoly fy) :
    BitPoly (fun v => evalPoly2Bits (fd v) (fw v) (ft v) (fx v) (fy v)) := by
  unfold evalPoly2Bits
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      evalTriRowBits (u 0) (fw (Fin.tail u)) (ft (Fin.tail u)) (fx (Fin.tail u)) (fy (Fin.tail u))) := by
    have hw' := BitPoly.comp hw (fun i => BitPoly.proj i.succ)
    have ht' := BitPoly.comp ht (fun i => BitPoly.proj i.succ)
    have hx' := BitPoly.comp hx (fun i => BitPoly.proj i.succ)
    have hy' := BitPoly.comp hy (fun i => BitPoly.proj i.succ)
    exact evalTriRowBits_bitPoly (BitPoly.proj 0) hw' ht' hx' hy'
  exact sumSignedRange_bitPoly hrow (BitPoly.cons true hd)

/-- Exact semantic agreement: `signedBitsVal (evalPoly2Bits dU wU table xWord yWord)` equals
`Smale5.evalInt (polyFromTable dU.length wU.length table) (signedBitsVal xWord) (signedBitsVal yWord)`. -/
theorem evalPoly2Bits_val (dU wU table xWord yWord : List Bool) :
    signedBitsVal (evalPoly2Bits dU wU table xWord yWord) =
      Smale5.evalInt (polyFromTable dU.length wU.length table) (signedBitsVal xWord) (signedBitsVal yWord) := by
  set d := dU.length
  set W := wU.length
  set x := signedBitsVal xWord
  set y := signedBitsVal yWord
  -- Evaluate the polynomial as a sum over its coefficient list.
  have heval_pairs : ∀ ps : List ((ℕ × ℕ) × ℤ),
      Smale5.evalInt (Smale5.polyFromPairs ps) x y =
        (ps.map (fun p => p.2 * x ^ p.1.1 * y ^ p.1.2)).sum := by
    intro ps
    induction ps with
    | nil => simp [Smale5.polyFromPairs, Smale5.evalInt]
    | cons p tl ih =>
      simp only [Smale5.polyFromPairs, List.foldr_cons, Smale5.evalInt, map_add,
        MvPolynomial.eval_monomial, Smale5.monomialExp, List.map_cons, List.sum_cons]
      rw [← ih]
      congr 1
      have hprod : (Finsupp.prod (Finsupp.single (0 : Fin 2) p.1.1 + Finsupp.single (1 : Fin 2) p.1.2)
          fun v e => ![x, y] v ^ e) = x ^ p.1.1 * y ^ p.1.2 := by
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        simp [Finsupp.prod_single_index]
      rw [hprod]; ring
  rw [polyFromTable, heval_pairs]
  -- Evaluate LHS as double sum over k = 0..d, i = 0..k
  have hlhs : signedBitsVal (evalPoly2Bits dU wU table xWord yWord) =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
        signedBitsVal (sliceAt (List.replicate W true) table (List.replicate (k * (k + 1) / 2 + i) true)) *
          x ^ i * y ^ (k - i) := by
    unfold evalPoly2Bits
    rw [sumSignedRange_val]
    · simp only [List.length_cons, d]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold evalTriRowBits
      rw [sumSignedRange_val]
      · simp only [List.length_cons, List.length_replicate]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [signedMulBits_val, signedMulBits_val, signedPow_val, signedPow_val,
          List.length_replicate, List.length_drop, List.length_replicate]
        have hidx : (unaryChoose2 (true :: List.replicate k true) ++ List.replicate i true).length =
            k * (k + 1) / 2 + i := by
          rw [List.length_append, unaryChoose2_length, List.length_cons, List.length_replicate,
            List.length_replicate, Nat.add_sub_cancel, Nat.mul_comm]
        have hsl := sliceAt_length_dep wU (List.replicate W true) table
          (unaryChoose2 (true :: List.replicate k true) ++ List.replicate i true)
          (List.replicate (k * (k + 1) / 2 + i) true) (by simp [W]) (by simp [hidx])
        rw [hsl]; ring
      · intro u v huv
        have hsl := sliceAt_length_dep wU wU table
          (unaryChoose2 (true :: List.replicate k true) ++ u)
          (unaryChoose2 (true :: List.replicate k true) ++ v) rfl (by simp [huv])
        simp only [signedMulBits_val, signedPow_val, List.length_drop, huv, hsl]
    · intro u v huv
      unfold evalTriRowBits
      rw [sumSignedRange_val, sumSignedRange_val]
      · simp only [List.length_cons, huv]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsl := sliceAt_length_dep wU wU table
          (unaryChoose2 (true :: u) ++ List.replicate i true)
          (unaryChoose2 (true :: v) ++ List.replicate i true) rfl (by simp [unaryChoose2_length, huv])
        simp only [signedMulBits_val, signedPow_val, List.length_drop, huv, hsl]
      · intro a b hab
        have hsl := sliceAt_length_dep wU wU table
          (unaryChoose2 (true :: v) ++ a) (unaryChoose2 (true :: v) ++ b) rfl (by simp [hab])
        simp only [signedMulBits_val, signedPow_val, List.length_drop, hab, hsl]
      · intro a b hab
        have hsl := sliceAt_length_dep wU wU table
          (unaryChoose2 (true :: u) ++ a) (unaryChoose2 (true :: u) ++ b) rfl (by simp [hab])
        simp only [signedMulBits_val, signedPow_val, List.length_drop, hab, hsl]
  rw [hlhs]
  -- Match RHS list sum with the same double sum by induction on d
  clear hlhs heval_pairs
  induction d with
  | zero =>
    simp [Smale5.triCoords, coeffsFromTable]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have htri : Smale5.triCoords (k + 1) = Smale5.triCoords k ++
        (List.range (k + 2)).map (fun i => (i, k + 1 - i)) := by
      unfold Smale5.triCoords
      nth_rw 1 [List.range_succ]; rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hcnt : (k + 2) * (k + 3) / 2 = (k + 1) * (k + 2) / 2 + (k + 2) := by
      have h1 : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    have hcs : coeffsFromTable ((k + 2) * (k + 3) / 2) W table =
        coeffsFromTable ((k + 1) * (k + 2) / 2) W table ++
        (List.range (k + 2)).map (fun i =>
          signedBitsVal (sliceAt (List.replicate W true) table (List.replicate ((k + 1) * (k + 2) / 2 + i) true))) := by
      unfold coeffsFromTable
      rw [hcnt, List.range_add, List.map_append, List.map_map]
      rfl
    have hzip : (Smale5.triCoords (k + 1)).zip (coeffsFromTable ((k + 2) * (k + 3) / 2) W table) =
        (Smale5.triCoords k).zip (coeffsFromTable ((k + 1) * (k + 2) / 2) W table) ++
        ((List.range (k + 2)).map (fun i => (i, k + 1 - i))).zip
          ((List.range (k + 2)).map (fun i =>
            signedBitsVal (sliceAt (List.replicate W true) table (List.replicate ((k + 1) * (k + 2) / 2 + i) true)))) := by
      rw [htri, hcs, List.zip_append]
      have htl : ∀ m : ℕ, (Smale5.triCoords m).length = (m + 1) * (m + 2) / 2 := by
        intro m; induction m with
        | zero => simp [Smale5.triCoords]
        | succ j ihj =>
          unfold Smale5.triCoords at ihj ⊢
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, ihj, List.length_map, List.length_range]
          have h1 : (j + 2) * (j + 3) = (j + 1) * (j + 2) + 2 * (j + 2) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      simp [htl, coeffsFromTable]
    rw [hzip, List.map_append, List.sum_append]
    congr 1
    rw [List.zip_map, List.map_map]
    have hzip_self : ∀ n : ℕ, (List.range n).zip (List.range n) = (List.range n).map (fun i => (i, i)) := by
      intro n
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hzip_self, List.map_map, ← List.sum_toFinset _ (List.nodup_range)]
    rw [List.toFinset_range]
    rfl

/-! ### 5. Univariate range-vanishing and bivariate grid-vanishing soundness over `ℤ` -/

/-- A univariate integer polynomial of degree `≤ D` vanishing on `0, 1, ..., D` is identically zero. -/
theorem poly1_eq_zero_of_eval_range (p : Polynomial ℤ) (D : ℕ)
    (hdeg : p.natDegree ≤ D)
    (heval : ∀ t : ℕ, t ≤ D → p.eval (t : ℤ) = 0) :
    p = 0 := by
  by_contra hp
  have hsub : (Finset.range (D + 1)).image (fun t : ℕ => (t : ℤ)) ⊆ p.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact heval t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  have hcard1 : D + 1 ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun t : ℕ => (t : ℤ)) := fun _ _ h => Int.ofNat.inj h
    have himg : ((Finset.range (D + 1)).image (fun t : ℕ => (t : ℤ))).card = D + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    rw [← himg]
    exact Finset.card_le_card hsub
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  omega

/-- A bivariate integer polynomial of total degree `≤ N` vanishing on `{0, ..., N}²` is zero. -/
theorem poly2_eq_zero_of_eval_grid (F : IntBivPoly) (N : ℕ)
    (hdeg : F.totalDegree ≤ N)
    (heval : ∀ u v : ℕ, u ≤ N → v ≤ N → Smale5.evalInt F u v = 0) :
    F = 0 := by
  -- For fixed v, the polynomial in X has degree at most N and vanishes on the entire grid.
  -- Repeat the argument in the other variable.
  have hcoeff_zero : ∀ s : Fin 2 →₀ ℕ, F.coeff s = 0 := by
    -- Express F via `MvPolynomial.optionEquivLeft` or direct finsum over `i`:
    -- For any fixed v : ℤ, define p_v(X) = ∑_{i ≤ N} (∑_{j ≤ N} F.coeff(i,j) v^j) X^i
    have hslice : ∀ v : ℕ, v ≤ N →
        (∑ i ∈ Finset.range (N + 1),
          Polynomial.monomial i (∑ j ∈ Finset.range (N + 1), F.coeff (Smale5.monomialExp i j) * (v : ℤ) ^ j)) = 0 := by
      intro v hv
      apply poly1_eq_zero_of_eval_range _ N
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le N, fun i hi => ?_⟩
        exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      · intro u hu
        rw [Polynomial.eval_finset_sum]
        have hsum : (∑ i ∈ Finset.range (N + 1),
            (Polynomial.monomial i (∑ j ∈ Finset.range (N + 1),
              F.coeff (Smale5.monomialExp i j) * (v : ℤ) ^ j)).eval (u : ℤ)) = Smale5.evalInt F u v := by
          simp only [Polynomial.eval_monomial, Finset.sum_mul]
          rw [Smale5.evalInt, MvPolynomial.eval_eq']
          symm
          have hsupp : F.support ⊆ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image
              (fun p : ℕ × ℕ => Smale5.monomialExp p.1 p.2) := by
            intro s hs
            rw [Finset.mem_image]
            have htot : s 0 + s 1 ≤ N := by
              have h1 := MvPolynomial.le_totalDegree hs
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
              omega
            refine ⟨(s 0, s 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, ?_⟩
            ext k; fin_cases k <;> simp [Smale5.monomialExp]
          rw [Finset.sum_subset hsupp]
          · have hinj : Function.Injective (fun p : ℕ × ℕ => Smale5.monomialExp p.1 p.2) := by
              intro p q hpq
              have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hpq
              have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hpq
              simp [Smale5.monomialExp] at h0 h1
              exact Prod.ext h0 h1
            rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_product]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.prod_univ_two, Smale5.monomialExp, Finsupp.add_apply,
              Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            ring
          · intro s _ hs
            rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
        rw [hsum]
        exact heval u v hu hv
    intro s
    by_cases htot : s 0 + s 1 ≤ N
    · have hi : s 0 ≤ N := by omega
      have hj : s 1 ≤ N := by omega
      have hpoly_y : (∑ j ∈ Finset.range (N + 1),
          Polynomial.monomial j (F.coeff (Smale5.monomialExp (s 0) j))) = 0 := by
        apply poly1_eq_zero_of_eval_range _ N
        · refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le N, fun j hjm => ?_⟩
          exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjm))
        · intro v hv
          rw [Polynomial.eval_finset_sum]
          simp only [Polynomial.eval_monomial]
          have hcoef := congrArg (fun p : Polynomial ℤ => p.coeff (s 0)) (hslice v hv)
          rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hcoef
          simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
            show s 0 < N + 1 by omega, ↓reduceIte] at hcoef
          exact hcoef
      have hcoef_j := congrArg (fun p : Polynomial ℤ => p.coeff (s 1)) hpoly_y
      rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hcoef_j
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
        show s 1 < N + 1 by omega, ↓reduceIte] at hcoef_j
      have hseq : Smale5.monomialExp (s 0) (s 1) = s := by
        ext k; fin_cases k <;> simp [Smale5.monomialExp]
      rwa [hseq] at hcoef_j
    · by_contra hne
      have hs : s ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
      have h1 := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
      omega
  ext s
  simp [hcoeff_zero s]

end Smale5.Machine
