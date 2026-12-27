/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.BezoutDivisibility
import Smale5.Machine.PolyEvalBitPoly
import Smale5.Machine.FinTM2Bridge

/-! # Point and affine-line certificates

The point verifier checks a proposed integer zero. The affine-line verifier checks a
nonconstant polynomial family of zeros.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### Helper: fixed-width signed encoding of integers and tables -/

/-- Canonical LSB-first binary representation of `n : ℕ` (empty for `0`). -/
def natToLSB (n : ℕ) : List Bool :=
  if _h : n = 0 then []
  else decide (n % 2 = 1) :: natToLSB (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

theorem natToLSB_value (n : ℕ) : Binary.value (natToLSB n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToLSB
    split_ifs with h0
    · subst h0; simp [Binary.value]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      simp only [Binary.value, ih (n / 2) hlt]
      by_cases hmod : n % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

theorem natToLSB_length (n : ℕ) : (natToLSB n).length = n.size := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToLSB
    split_ifs with h0
    · subst h0; simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      simp only [List.length_cons, ih (n / 2) hlt]
      have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
        by_cases hmod : n % 2 = 1 <;> simp [Nat.bit, hmod] <;> omega
      have hsb := Nat.size_bit (b := decide (n % 2 = 1)) (n := n / 2) (by rw [hbit]; exact h0)
      rw [hbit] at hsb; omega

/-- Fixed-width signed word of exact length `W + 1` representing `a : ℤ` (valid when `a.natAbs.size ≤ W`). -/
def intToSignedWord (W : ℕ) (a : ℤ) : List Bool :=
  padSigned (List.replicate W true) (decide (a < 0) :: natToLSB a.natAbs)

theorem intToSignedWord_length (W : ℕ) (a : ℤ) :
    (intToSignedWord W a).length = W + 1 := by
  unfold intToSignedWord
  rw [padSigned_length, List.length_replicate]

theorem intToSignedWord_val (W : ℕ) (a : ℤ) (hW : a.natAbs.size ≤ W) :
    signedBitsVal (intToSignedWord W a) = a := by
  unfold intToSignedWord
  rw [padSigned_val _ _ (by simp [natToLSB_length, hW])]
  by_cases hneg : a < 0
  · simp only [decide_eq_true hneg, signedBitsVal, natToLSB_value]; omega
  · simp only [decide_eq_false hneg, signedBitsVal, natToLSB_value]; omega

/-- Pack a list of integers into a fixed-width table of width `W + 1` per entry. -/
def packSignedTable (W : ℕ) (cs : List ℤ) : List Bool :=
  cs.flatMap (intToSignedWord W)

theorem packSignedTable_length (W : ℕ) (cs : List ℤ) :
    (packSignedTable W cs).length = cs.length * (W + 1) := by
  induction cs with
  | nil => simp [packSignedTable]
  | cons a tl ih =>
    simp only [packSignedTable, List.flatMap_cons, List.length_append, intToSignedWord_length,
      List.length_cons, Nat.succ_mul]
    rw [← packSignedTable, ih]; omega

theorem sliceAt_packSignedTable (W : ℕ) (cs : List ℤ) (idx : ℕ) (hidx : idx < cs.length) :
    sliceAt (List.replicate (W + 1) true) (packSignedTable W cs) (List.replicate idx true) =
      intToSignedWord W (cs[idx]'hidx) := by
  induction cs generalizing idx with
  | nil => simp at hidx
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [sliceAt, packSignedTable, List.flatMap_cons, List.length_replicate,
        zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by rw [intToSignedWord_length]),
        List.take_of_length_le (by rw [intToSignedWord_length])]
      rfl
    | succ k =>
      have hk : k < tl.length := by simpa using hidx
      have hsub := ih k hk
      simp only [sliceAt, packSignedTable, List.flatMap_cons, List.length_replicate] at hsub ⊢
      have hmul : (k + 1) * (W + 1) = (W + 1) + k * (W + 1) := by ring
      have hdrop : (intToSignedWord W a ++ List.flatMap (intToSignedWord W) tl).drop (W + 1) =
          List.flatMap (intToSignedWord W) tl := by
        rw [List.drop_append_of_le_length (by rw [intToSignedWord_length]),
          List.drop_of_length_le (by rw [intToSignedWord_length]), List.nil_append]
      rw [hmul, ← List.drop_drop, hdrop]
      exact hsub

/-- Pack `f : IntBivPoly` into a fixed-width triangular table with word width `W + 1`. -/
noncomputable def packDenseTable (W : ℕ) (f : IntBivPoly) : List Bool :=
  packSignedTable W ((Smale5.triCoords f.totalDegree).map (fun p => Smale5.coeffIJ f p.1 p.2))

theorem packDenseTable_reencode (W : ℕ) (f : IntBivPoly)
    (hW : ∀ p ∈ Smale5.triCoords f.totalDegree, (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ W) :
    reencodeDenseFromTable (List.replicate f.totalDegree true) (List.replicate (W + 1) true)
      (packDenseTable W f) = Smale5.encodeDense f := by
  rw [reencodeDenseFromTable_eq, List.length_replicate, List.length_replicate]
  unfold Smale5.encodeDense
  congr 2
  have htri_len : (Smale5.triCoords f.totalDegree).length =
      (f.totalDegree + 1) * (f.totalDegree + 2) / 2 := by
    generalize f.totalDegree = k
    induction k with
    | zero => simp [Smale5.triCoords]
    | succ m ihm =>
      unfold Smale5.triCoords at ihm ⊢
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, ihm, List.length_map, List.length_range]
      have h1 : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
  apply List.ext_getElem (by simp [coeffsFromTable, htri_len])
  intro idx h1 h2
  simp only [coeffsFromTable, List.getElem_map, List.getElem_range]
  unfold packDenseTable
  have hidx_map : idx < ((Smale5.triCoords f.totalDegree).map (fun p => Smale5.coeffIJ f p.1 p.2)).length := h2
  rw [sliceAt_packSignedTable W _ idx hidx_map]
  simp only [List.getElem_map]
  exact intToSignedWord_val W _ (hW _ (List.getElem_mem _))

theorem packDenseTable_topRowNonzero (W : ℕ) (f : IntBivPoly)
    (hW : ∀ p ∈ Smale5.triCoords f.totalDegree, (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ W) :
    topRowNonzero (List.replicate f.totalDegree true) (List.replicate (W + 1) true)
      (packDenseTable W f) = [true] := by
  unfold topRowNonzero
  rw [unaryEq_eq]
  by_cases hd0 : f.totalDegree = 0
  · simp [hd0, boolOr]
  · have hne : ¬ (List.replicate f.totalDegree true).length = ([] : List Bool).length := by
      simp [hd0]
    rw [if_neg hne]
    change boolOr [] (existsRange _ _) = [true]
    rw [existsRange_eq]
    · -- Since f.totalDegree > 0, there exists e ∈ f.support with e 0 + e 1 = f.totalDegree
      have hsupp_ne : f.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hf0 : f = 0 := MvPolynomial.support_eq_empty.mp hempty
        rw [hf0, MvPolynomial.totalDegree_zero] at hd0
        exact hd0 rfl
      obtain ⟨e, he_mem, he_max⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne
        (fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k)
      have he_deg : e 0 + e 1 = f.totalDegree := by
        have h1 : f.totalDegree = e.sum (fun _ k => k) := he_max
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
        omega
      have hex : ∃ k < (true :: List.replicate f.totalDegree true).length,
          isBitTrue (boolNot (signedIsZeroBits (sliceAt (List.replicate (W + 1) true)
            (packDenseTable W f) (unaryChoose2 (true :: List.replicate f.totalDegree true) ++
              List.replicate k true)))) = true := by
        refine ⟨e 0, by simp; omega, ?_⟩
        set d := f.totalDegree
        have htri_len : (Smale5.triCoords d).length = (d + 1) * (d + 2) / 2 := by
          have hall : ∀ k : ℕ, (Smale5.triCoords k).length = (k + 1) * (k + 2) / 2 := by
            intro k; induction k with
            | zero => simp [Smale5.triCoords]
            | succ m ihm =>
              unfold Smale5.triCoords at ihm ⊢
              rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.length_append, ihm, List.length_map, List.length_range]
              have h1 : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
              rw [h1, Nat.add_mul_div_left _ _ (by decide)]
          exact hall d
        have hidx_len : (unaryChoose2 (true :: List.replicate d true) ++ List.replicate (e 0) true).length =
            d * (d + 1) / 2 + e 0 := by
          rw [List.length_append, unaryChoose2_length, List.length_cons, List.length_replicate,
            List.length_replicate, Nat.add_sub_cancel, Nat.mul_comm]
        have hidx_lt : d * (d + 1) / 2 + e 0 < (Smale5.triCoords d).length := by
          rw [htri_len]
          have h1 : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
          have htri : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by
            rw [h1, Nat.add_mul_div_left _ _ (by decide)]
          omega
        rw [sliceAt_length_dep _ _ _ _ (List.replicate (d * (d + 1) / 2 + e 0) true) rfl (by simp [hidx_len])]
        unfold packDenseTable
        rw [sliceAt_packSignedTable W _ (d * (d + 1) / 2 + e 0) (by simp; exact hidx_lt)]
        simp only [List.getElem_map]
        rw [signedIsZeroBits_eq, intToSignedWord_val W _ (hW _ (List.getElem_mem _))]
        have hcoord : (Smale5.triCoords d)[d * (d + 1) / 2 + e 0]'hidx_lt = (e 0, e 1) := by
          have hsplit : Smale5.triCoords d =
              (List.range d).flatMap (fun m => (List.range (m + 1)).map (fun j => (j, m - j))) ++
              (List.range (d + 1)).map (fun j => (j, d - j)) := by
            unfold Smale5.triCoords
            nth_rw 1 [List.range_succ]
            rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hpref_len : ((List.range d).flatMap (fun m => (List.range (m + 1)).map (fun j => (j, m - j)))).length =
              d * (d + 1) / 2 := by
            have hall : ∀ k : ℕ, ((List.range k).flatMap (fun m => (List.range (m + 1)).map (fun j => (j, m - j)))).length =
                k * (k + 1) / 2 := by
              intro k; induction k with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, List.length_append, ihm, List.length_map, List.length_range]
                have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
                rw [h1, Nat.add_mul_div_left _ _ (by decide)]
            exact hall d
          have hget : (Smale5.triCoords d)[d * (d + 1) / 2 + e 0]'hidx_lt =
              ((List.range (d + 1)).map (fun j => (j, d - j)))[e 0]'(by simp; omega) := by
            simp only [hsplit]
            rw [List.getElem_append_right (by omega)]
            simp [hpref_len]
          rw [hget]; simp only [List.getElem_map, List.getElem_range]
          exact Prod.ext rfl (by omega)
        rw [hcoord]
        have hne_coeff : Smale5.coeffIJ f (e 0) (e 1) ≠ 0 := by
          unfold Smale5.coeffIJ
          have heeq : Smale5.monomialExp (e 0) (e 1) = e := by
            ext k; fin_cases k <;> simp [Smale5.monomialExp]
          rw [heeq]
          exact MvPolynomial.mem_support_iff.mp he_mem
        rw [if_neg hne_coeff]; rfl
      rw [if_pos hex]; rfl
    · intro u v huv
      have hsl := sliceAt_length_dep (List.replicate (W + 1) true) (List.replicate (W + 1) true)
        (packDenseTable W f) (unaryChoose2 (true :: List.replicate f.totalDegree true) ++ u)
        (unaryChoose2 (true :: List.replicate f.totalDegree true) ++ v) rfl (by simp [huv])
      rw [hsl]

/-! ### 1. Short-point certificate verifier in `BitPoly` -/

/-- Witness layout for a short-point certificate:
`packPair dU (packPair wU (packPair table (packPair x0 y0)))`. -/
def pointVerifyBitsRaw (x w : List Bool) : List Bool :=
  let dU := unpackFst w
  let r1 := unpackSnd w
  let wU := unpackFst r1
  let r2 := unpackSnd r1
  let table := unpackFst r2
  let r3 := unpackSnd r2
  let x0 := unpackFst r3
  let y0 := unpackSnd r3
  boolAnd (bitsEq (reencodeDenseFromTable dU wU table) x)
    (boolAnd (topRowNonzero dU wU table)
      (signedIsZeroBits (evalPoly2Bits dU wU table x0 y0)))

def pointVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (pointVerifyBitsRaw x w)

theorem pointVerifyBitsRaw_bitPoly {m : ℕ} {fx fw : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hw : BitPoly fw) :
    BitPoly (fun v => pointVerifyBitsRaw (fx v) (fw v)) := by
  unfold pointVerifyBitsRaw
  have hd := BitPoly.unpackFst hw
  have hr1 := BitPoly.unpackSnd hw
  have hwU := BitPoly.unpackFst hr1
  have hr2 := BitPoly.unpackSnd hr1
  have htab := BitPoly.unpackFst hr2
  have hr3 := BitPoly.unpackSnd hr2
  have hx0 := BitPoly.unpackFst hr3
  have hy0 := BitPoly.unpackSnd hr3
  exact BitPoly.boolAnd (bitsEq_bitPoly (reencodeDenseFromTable_bitPoly hd hwU htab) hx)
    (BitPoly.boolAnd (topRowNonzero_bitPoly hd hwU htab)
      (signedIsZeroBits_bitPoly (evalPoly2Bits_bitPoly hd hwU htab hx0 hy0)))

private theorem topRowNonzero_eq_true_of_isBitTrue (dU wU table : List Bool)
    (h : isBitTrue (topRowNonzero dU wU table) = true) :
    topRowNonzero dU wU table = [true] := by
  unfold topRowNonzero at h ⊢
  rw [unaryEq_eq] at h ⊢
  split_ifs at h ⊢
  · rfl
  · have hdep : ∀ u v : List Bool, u.length = v.length →
        isBitTrue (boolNot (signedIsZeroBits (sliceAt wU table (unaryChoose2 (true :: dU) ++ u)))) =
        isBitTrue (boolNot (signedIsZeroBits (sliceAt wU table (unaryChoose2 (true :: dU) ++ v)))) := by
      intro u v huv
      rw [sliceAt_length_dep wU wU table (unaryChoose2 (true :: dU) ++ u)
        (unaryChoose2 (true :: dU) ++ v) rfl (by simp [huv])]
    rw [existsRange_eq _ _ hdep] at h ⊢
    split_ifs at h ⊢
    · rfl
    · simp [boolOr, isBitTrue] at h

private theorem eval_compPoly_eq (f : IntBivPoly) (P Q : Polynomial ℤ) (t : ℤ) :
    (MvPolynomial.eval₂ Polynomial.C ![P, Q] f).eval t = Smale5.evalInt f (P.eval t) (Q.eval t) := by
  unfold Smale5.evalInt
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  change MvPolynomial.eval₂ ((Polynomial.evalRingHom t).comp Polynomial.C) _ f =
    MvPolynomial.eval₂ (RingHom.id ℤ) _ f
  congr 1
  · ext c; simp
  · funext k; fin_cases k <;> simp

/-- Soundness of `pointVerifyBits`: any accepted witness proves `Smale5.FeasibilityLang x`. -/
theorem pointVerifyBits_sound (x w : List Bool) (h : pointVerifyBits x w = true) :
    Smale5.FeasibilityLang x := by
  unfold pointVerifyBits pointVerifyBitsRaw at h
  set dU := unpackFst w
  set r1 := unpackSnd w
  set wU := unpackFst r1
  set r2 := unpackSnd r1
  set table := unpackFst r2
  set r3 := unpackSnd r2
  set x0 := unpackFst r3
  set y0 := unpackSnd r3
  have hboolAnd_split : ∀ a b : List Bool, isBitTrue (boolAnd a b) = true →
      isBitTrue a = true ∧ isBitTrue b = true := by
    intro a b hab
    cases a with
    | nil => simp [boolAnd, isBitTrue] at hab
    | cons u _ =>
      cases u with
      | false => simp [boolAnd, isBitTrue] at hab
      | true =>
        cases b with
        | nil => simp [boolAnd, isBitTrue] at hab
        | cons v _ =>
          cases v with
          | false => simp [boolAnd, isBitTrue] at hab
          | true => exact ⟨rfl, rfl⟩
  obtain ⟨h1, hrest⟩ := hboolAnd_split _ _ h
  obtain ⟨h2, h3⟩ := hboolAnd_split _ _ hrest
  rw [bitsEq_eq] at h1
  have heq : reencodeDenseFromTable dU wU table = x := by
    by_contra hne; rw [if_neg hne] at h1; cases h1
  have htop : topRowNonzero dU wU table = [true] :=
    topRowNonzero_eq_true_of_isBitTrue dU wU table h2
  obtain ⟨hdec, _⟩ := reencodeDense_sound dU wU table x heq htop
  rw [signedIsZeroBits_eq] at h3
  have heval0 : signedBitsVal (evalPoly2Bits dU wU table x0 y0) = 0 := by
    by_contra hne; rw [if_neg hne] at h3; cases h3
  rw [evalPoly2Bits_val] at heval0
  exact ⟨polyFromTable dU.length wU.length table, hdec, ⟨(signedBitsVal x0, signedBitsVal y0), heval0⟩⟩

/-- Construct a witness for `pointVerifyBits` from `f` and an integer zero `(x0, y0)`. -/
noncomputable def encodePointWitness (f : IntBivPoly) (x0 y0 : ℤ) : List Bool :=
  let W := (Smale5.encodeDense f).length
  let dU := List.replicate f.totalDegree true
  let wU := List.replicate (W + 1) true
  let table := packDenseTable W f
  let wx := intToSignedWord x0.natAbs.size x0
  let wy := intToSignedWord y0.natAbs.size y0
  packPair dU (packPair wU (packPair table (packPair wx wy)))

/-- Every coefficient of `f` has `natAbs.size ≤ (encodeDense f).length`. -/
theorem coeffIJ_size_le_encodeDense_length (f : IntBivPoly)
    (p : ℕ × ℕ) (hp : p ∈ Smale5.triCoords f.totalDegree) :
    (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ (Smale5.encodeDense f).length := by
  unfold Smale5.encodeDense
  rw [List.length_append]
  have hmem : Smale5.coeffIJ f p.1 p.2 ∈ (Smale5.triCoords f.totalDegree).map (fun q => Smale5.coeffIJ f q.1 q.2) :=
    List.mem_map_of_mem hp
  have hle : (Smale5.encodeIntBits (Smale5.coeffIJ f p.1 p.2)).length ≤
      (Smale5.encodeIntList ((Smale5.triCoords f.totalDegree).map (fun q => Smale5.coeffIJ f q.1 q.2))).length := by
    generalize (Smale5.triCoords f.totalDegree).map (fun q => Smale5.coeffIJ f q.1 q.2) = cs at hmem ⊢
    induction cs with
    | nil => cases hmem
    | cons a tl ih =>
      simp only [Smale5.encodeIntList, List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp hmem with rfl | htl
      · omega
      · have := ih htl; unfold Smale5.encodeIntList at this; omega
  rw [Smale5.encodeIntBits_length] at hle
  omega

/-- `f.totalDegree ≤ (encodeDense f).length`. -/
theorem totalDegree_le_encodeDense_length (f : IntBivPoly) :
    f.totalDegree ≤ (Smale5.encodeDense f).length := by
  have h1 : Smale5.denseSize f ≤ (Smale5.encodeDense f).length :=
    Smale5.denseSize_le_encodeDense_length f
  have h2 : f.totalDegree ≤ (f.totalDegree + 1) * (f.totalDegree + 2) / 2 := by
    have hmul : 2 * f.totalDegree ≤ (f.totalDegree + 1) * (f.totalDegree + 2) := by nlinarith
    omega
  have h3 : (Finset.range (f.totalDegree + 1)).sum (fun k => k + 1) ≤ Smale5.denseSize f := by
    unfold Smale5.denseSize
    refine Finset.sum_le_sum fun k _ => ?_
    calc k + 1 = ∑ _i ∈ Finset.range (k + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), (1 + (Smale5.coeffIJ f i (k - i)).natAbs.size) :=
        Finset.sum_le_sum fun i _ => by omega
  have hsum_eq : ∀ d : ℕ, (Finset.range (d + 1)).sum (fun k => k + 1) = (d + 1) * (d + 2) / 2 := by
    intro d
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
  rw [hsum_eq] at h3
  omega

theorem pointVerifyBits_encodePointWitness (f : IntBivPoly) (x0 y0 : ℤ)
    (heval : Smale5.evalInt f x0 y0 = 0) :
    pointVerifyBits (Smale5.encodeDense f) (encodePointWitness f x0 y0) = true := by
  unfold pointVerifyBits pointVerifyBitsRaw encodePointWitness
  simp only [unpackFst_packPair, unpackSnd_packPair]
  set W := (Smale5.encodeDense f).length
  have hW : ∀ p ∈ Smale5.triCoords f.totalDegree, (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ W :=
    coeffIJ_size_le_encodeDense_length f
  have hre := packDenseTable_reencode W f hW
  have htop := packDenseTable_topRowNonzero W f hW
  obtain ⟨hdec, _⟩ := reencodeDense_sound _ _ _ _ hre htop
  have hf_eq : polyFromTable f.totalDegree (W + 1) (packDenseTable W f) = f := by
    have h1 := Smale5.decodeDense_encodeDense f
    rw [h1] at hdec
    simp only [List.length_replicate] at hdec
    exact Option.some.inj hdec.symm
  rw [hre, bitsEq_eq, if_pos rfl, htop, signedIsZeroBits_eq, evalPoly2Bits_val]
  simp only [List.length_replicate]
  rw [hf_eq, intToSignedWord_val _ _ le_rfl, intToSignedWord_val _ _ le_rfl, heval, if_pos rfl]
  rfl

theorem encodePointWitness_length_le (f : IntBivPoly) (x0 y0 : ℤ) :
    (encodePointWitness f x0 y0).length ≤
      4 * ((Smale5.encodeDense f).length + 1) ^ 3 + 2 * x0.natAbs.size + y0.natAbs.size + 20 := by
  unfold encodePointWitness
  set n := (Smale5.encodeDense f).length
  have hd : f.totalDegree ≤ n := totalDegree_le_encodeDense_length f
  have hpack_len : ∀ a b : List Bool, (packPair a b).length = 2 * a.length + 1 + b.length := by
    intro a b; unfold packPair; simp; omega
  have htri_len : ((Smale5.triCoords f.totalDegree).map (fun p => Smale5.coeffIJ f p.1 p.2)).length ≤
      (n + 1) ^ 2 := by
    rw [List.length_map]
    have htl : (Smale5.triCoords f.totalDegree).length = (f.totalDegree + 1) * (f.totalDegree + 2) / 2 := by
      generalize f.totalDegree = k
      induction k with
      | zero => simp [Smale5.triCoords]
      | succ m ihm =>
        unfold Smale5.triCoords at ihm ⊢
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, ihm, List.length_map, List.length_range]
        have h1 : (m + 2) * (m + 3) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    rw [htl]
    have hle : (f.totalDegree + 1) * (f.totalDegree + 2) ≤ 2 * (n + 1) ^ 2 := by nlinarith
    omega
  have htab_len : (packDenseTable n f).length ≤ (n + 1) ^ 2 * (n + 1) := by
    unfold packDenseTable
    rw [packSignedTable_length]
    exact Nat.mul_le_mul_right (n + 1) htri_len
  simp only [hpack_len, List.length_replicate, intToSignedWord_length]
  nlinarith

/-! ### 2. Affine-line certificate verifier in `BitPoly` -/

/-- Reconstruct a univariate `Polynomial ℤ` from a packed fixed-width signed coefficient array. -/
noncomputable def poly1FromTable (m W : ℕ) (coeffs : List Bool) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.monomial i (signedBitsVal (sliceAt (List.replicate W true) coeffs (List.replicate i true)))

theorem poly1FromTable_natDegree_le (m W : ℕ) (coeffs : List Bool) :
    (poly1FromTable m W coeffs).natDegree ≤ m := by
  unfold poly1FromTable
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun i hi => ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem poly1FromTable_eval (mU wU coeffs xWord : List Bool) :
    (poly1FromTable mU.length wU.length coeffs).eval (signedBitsVal xWord) =
      signedBitsVal (evalPoly1Bits mU wU coeffs xWord) := by
  unfold poly1FromTable
  rw [Polynomial.eval_finsetSum, evalPoly1Bits_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial]
  rw [sliceAt_length_dep (List.replicate wU.length true) wU coeffs _ _ (by simp) rfl]

/-- Unary multiplication: list of `a.length * b.length` `true` bits. -/
def unaryMul (a b : List Bool) : List Bool :=
  List.replicate (a.length * b.length) true

theorem unaryMul_bitPoly {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (ha : BitPoly fa) (hb : BitPoly fb) :
    BitPoly (fun v => unaryMul (fa v) (fb v)) :=
  BitPoly.unaryMul ha hb

/-- Witness layout for an affine-line certificate:
`packPair dU (packPair wU (packPair table (packPair mU (packPair pCoeffs qCoeffs))))`. -/
def affineLineVerifyBitsRaw (x w : List Bool) : List Bool :=
  let dU := unpackFst w
  let r1 := unpackSnd w
  let wU := unpackFst r1
  let r2 := unpackSnd r1
  let table := unpackFst r2
  let r3 := unpackSnd r2
  let mU := unpackFst r3
  let r4 := unpackSnd r3
  let pCoeffs := unpackFst r4
  let qCoeffs := unpackSnd r4
  let nonConst := existsRange (fun iU =>
    boolOr (boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: iU))))
           (boolNot (signedIsZeroBits (sliceAt wU qCoeffs (true :: iU))))) mU
  let vanishes := forallRange (fun tU =>
    let tWord := false :: encodeNatUnary tU
    signedIsZeroBits (evalPoly2Bits dU wU table
      (evalPoly1Bits mU wU pCoeffs tWord)
      (evalPoly1Bits mU wU qCoeffs tWord))) (true :: unaryMul dU mU)
  boolAnd (bitsEq (reencodeDenseFromTable dU wU table) x)
    (boolAnd (topRowNonzero dU wU table)
      (boolAnd nonConst vanishes))

def affineLineVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (affineLineVerifyBitsRaw x w)

theorem affineLineVerifyBitsRaw_bitPoly {m : ℕ} {fx fw : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hw : BitPoly fw) :
    BitPoly (fun v => affineLineVerifyBitsRaw (fx v) (fw v)) := by
  unfold affineLineVerifyBitsRaw
  have hd := BitPoly.unpackFst hw
  have hr1 := BitPoly.unpackSnd hw
  have hwU := BitPoly.unpackFst hr1
  have hr2 := BitPoly.unpackSnd hr1
  have htab := BitPoly.unpackFst hr2
  have hr3 := BitPoly.unpackSnd hr2
  have hmU := BitPoly.unpackFst hr3
  have hr4 := BitPoly.unpackSnd hr3
  have hp := BitPoly.unpackFst hr4
  have hq := BitPoly.unpackSnd hr4
  have hncPred : BitPoly (fun u : Fin (m + 1) → List Bool =>
      boolOr (boolNot (signedIsZeroBits (sliceAt (unpackFst (unpackSnd (fw (Fin.tail u))))
        (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))) (true :: u 0))))
        (boolNot (signedIsZeroBits (sliceAt (unpackFst (unpackSnd (fw (Fin.tail u))))
        (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))) (true :: u 0))))) := by
    have hwU' := BitPoly.comp hwU (fun i => BitPoly.proj i.succ)
    have hp' := BitPoly.comp hp (fun i => BitPoly.proj i.succ)
    have hq' := BitPoly.comp hq (fun i => BitPoly.proj i.succ)
    exact BitPoly.boolOr
      (BitPoly.boolNot (signedIsZeroBits_bitPoly (sliceAt_bitPoly hwU' hp' (BitPoly.cons true (BitPoly.proj 0)))))
      (BitPoly.boolNot (signedIsZeroBits_bitPoly (sliceAt_bitPoly hwU' hq' (BitPoly.cons true (BitPoly.proj 0)))))
  have hnc := existsRange_bitPoly hncPred hmU
  have hvanPred : BitPoly (fun u : Fin (m + 1) → List Bool =>
      let tWord := false :: encodeNatUnary (u 0)
      signedIsZeroBits (evalPoly2Bits (unpackFst (fw (Fin.tail u)))
        (unpackFst (unpackSnd (fw (Fin.tail u))))
        (unpackFst (unpackSnd (unpackSnd (fw (Fin.tail u)))))
        (evalPoly1Bits (unpackFst (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))
          (unpackFst (unpackSnd (fw (Fin.tail u))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))) tWord)
        (evalPoly1Bits (unpackFst (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))
          (unpackFst (unpackSnd (fw (Fin.tail u))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (fw (Fin.tail u))))))) tWord))) := by
    have hd' := BitPoly.comp hd (fun i => BitPoly.proj i.succ)
    have hwU' := BitPoly.comp hwU (fun i => BitPoly.proj i.succ)
    have htab' := BitPoly.comp htab (fun i => BitPoly.proj i.succ)
    have hmU' := BitPoly.comp hmU (fun i => BitPoly.proj i.succ)
    have hp' := BitPoly.comp hp (fun i => BitPoly.proj i.succ)
    have hq' := BitPoly.comp hq (fun i => BitPoly.proj i.succ)
    have htW := BitPoly.cons false (BitPoly.encodeNatUnary (BitPoly.proj (0 : Fin (m + 1))))
    exact signedIsZeroBits_bitPoly (evalPoly2Bits_bitPoly hd' hwU' htab'
      (evalPoly1Bits_bitPoly hmU' hwU' hp' htW)
      (evalPoly1Bits_bitPoly hmU' hwU' hq' htW))
  have hvan := forallRange_bitPoly hvanPred (BitPoly.cons true (unaryMul_bitPoly hd hmU))
  exact BitPoly.boolAnd (bitsEq_bitPoly (reencodeDenseFromTable_bitPoly hd hwU htab) hx)
    (BitPoly.boolAnd (topRowNonzero_bitPoly hd hwU htab) (BitPoly.boolAnd hnc hvan))

private theorem signedBitsVal_encodeNatUnary (tU : List Bool) :
    signedBitsVal (false :: encodeNatUnary tU) = (tU.length : ℤ) := by
  simp only [signedBitsVal]
  congr 1
  induction tU with
  | nil => simp [encodeNatUnary, Binary.value]
  | cons _ tl ih =>
    simp only [encodeNatUnary, List.length_cons]
    have hsucc : ∀ ds : List Bool, Binary.value (binSucc ds) = Binary.value ds + 1 := by
      intro ds; induction ds with
      | nil => simp [binSucc, Binary.value]
      | cons b bs ihb =>
        cases b with
        | false => simp [binSucc, Binary.value]; omega
        | true => simp [binSucc, Binary.value, ihb]; omega
    rw [hsucc, ih]

/-- Soundness of `affineLineVerifyBits`: any accepted witness proves `Smale5.InfinitudeLang x`. -/
theorem affineLineVerifyBits_sound (x w : List Bool) (h : affineLineVerifyBits x w = true) :
    Smale5.InfinitudeLang x := by
  unfold affineLineVerifyBits affineLineVerifyBitsRaw at h
  set dU := unpackFst w
  set r1 := unpackSnd w
  set wU := unpackFst r1
  set r2 := unpackSnd r1
  set table := unpackFst r2
  set r3 := unpackSnd r2
  set mU := unpackFst r3
  set r4 := unpackSnd r3
  set pCoeffs := unpackFst r4
  set qCoeffs := unpackSnd r4
  -- Extract the 4 boolean conjuncts
  have hboolAnd_split : ∀ a b : List Bool, isBitTrue (boolAnd a b) = true →
      isBitTrue a = true ∧ isBitTrue b = true := by
    intro a b hab
    cases a with
    | nil => simp [boolAnd, isBitTrue] at hab
    | cons x _ =>
      cases x with
      | false => simp [boolAnd, isBitTrue] at hab
      | true =>
        cases b with
        | nil => simp [boolAnd, isBitTrue] at hab
        | cons y _ =>
          cases y with
          | false => simp [boolAnd, isBitTrue] at hab
          | true => exact ⟨rfl, rfl⟩
  obtain ⟨h1, hrest1⟩ := hboolAnd_split _ _ h
  obtain ⟨h2, hrest2⟩ := hboolAnd_split _ _ hrest1
  obtain ⟨h3, h4⟩ := hboolAnd_split _ _ hrest2
  -- 1. Re-encoding matches x
  rw [bitsEq_eq] at h1
  have heq : reencodeDenseFromTable dU wU table = x := by
    by_contra hne; rw [if_neg hne] at h1; cases h1
  have htop : topRowNonzero dU wU table = [true] :=
    topRowNonzero_eq_true_of_isBitTrue dU wU table h2
  obtain ⟨hdec, _⟩ := reencodeDense_sound dU wU table x heq htop
  set f := polyFromTable dU.length wU.length table
  set P := poly1FromTable mU.length wU.length pCoeffs
  set Q := poly1FromTable mU.length wU.length qCoeffs
  -- 2. Non-constancy of (P, Q)
  have hnc : P.natDegree ≠ 0 ∨ Q.natDegree ≠ 0 := by
    rw [existsRange_eq] at h3
    · split_ifs at h3 with hex
      · obtain ⟨k, hk, hkt⟩ := hex
        have hk' : k < mU.length := hk
        have hnz : signedBitsVal (sliceAt wU pCoeffs (true :: List.replicate k true)) ≠ 0 ∨
            signedBitsVal (sliceAt wU qCoeffs (true :: List.replicate k true)) ≠ 0 := by
          by_contra hboth
          push_neg at hboth
          rw [signedIsZeroBits_eq, if_pos hboth.1, signedIsZeroBits_eq, if_pos hboth.2] at hkt
          simp [boolNot, boolOr, isBitTrue] at hkt
        have hcoeff_eq : ∀ cs : List Bool,
            (poly1FromTable mU.length wU.length cs).coeff (k + 1) =
              signedBitsVal (sliceAt wU cs (true :: List.replicate k true)) := by
          intro cs
          unfold poly1FromTable
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
          rw [if_pos (by omega)]
          exact congrArg signedBitsVal
            (sliceAt_length_dep (List.replicate wU.length true) wU cs
              (List.replicate (k + 1) true) (true :: List.replicate k true) (by simp) (by simp))
        rcases hnz with hp | hq
        · left
          intro hdeg0
          have hc0 : P.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hcoeff_eq pCoeffs] at hc0
          exact hp hc0
        · right
          intro hdeg0
          have hc0 : Q.coeff (k + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hcoeff_eq qCoeffs] at hc0
          exact hq hc0
      · simp [isBitTrue] at h3
    · intro u v huv
      have hp1 := sliceAt_length_dep wU wU pCoeffs (true :: u) (true :: v) rfl (by simp [huv])
      have hq1 := sliceAt_length_dep wU wU qCoeffs (true :: u) (true :: v) rfl (by simp [huv])
      rw [hp1, hq1]
  -- 3. Polynomial identity f(P(T), Q(T)) = 0 via range vanishing on 0..d*m
  set compPoly : Polynomial ℤ := MvPolynomial.eval₂ Polynomial.C ![P, Q] f
  have hcomp_deg : compPoly.natDegree ≤ dU.length * mU.length := by
    have hfdeg : f.totalDegree = dU.length := by
      unfold Smale5.decodeDense at hdec
      -- Directly from decodeDense: if f.totalDegree = d then some f else none
      have hre2 := Smale5.decodeDense_encodeDense f
      -- Every monomial has degree at most the length of the unary degree field.
      have hle : f.totalDegree ≤ dU.length := by
        -- From `reencodeDense_sound` / `decodeDense`:
        -- `decodeDense (encodeDense f) = some f` and `decodeDense x = some f`
        have hx := (reencodeDense_sound dU wU table x heq htop).2
        unfold Smale5.encodeDense at hx
        have h1 := congrArg Smale5.decodeNatBits hx
        rw [Smale5.decodeNatBits_encodeNatBits] at h1
        rw [← heq, reencodeDenseFromTable_eq, Smale5.decodeNatBits_encodeNatBits] at h1
        exact le_of_eq (Prod.mk.inj (Option.some.inj h1)).1.symm
      exact hle.antisymm (by
        have hx := (reencodeDense_sound dU wU table x heq htop).2
        unfold Smale5.encodeDense at hx
        have h1 := congrArg Smale5.decodeNatBits hx
        rw [Smale5.decodeNatBits_encodeNatBits, ← heq, reencodeDenseFromTable_eq,
          Smale5.decodeNatBits_encodeNatBits] at h1
        exact le_of_eq (Prod.mk.inj (Option.some.inj h1)).1)
    rw [show compPoly = MvPolynomial.eval₂ Polynomial.C ![P, Q] f from rfl, MvPolynomial.eval₂_eq']
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun e he => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    have hprod_deg : (∏ i : Fin 2, (![P, Q] i) ^ (e i)).natDegree ≤ (e 0 + e 1) * mU.length := by
      rw [Fin.prod_univ_two]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hP := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (e 0) (poly1FromTable_natDegree_le mU.length wU.length pCoeffs))
      have hQ := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (e 1) (poly1FromTable_natDegree_le mU.length wU.length qCoeffs))
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hP hQ ⊢
      nlinarith
    have he_le : e 0 + e 1 ≤ dU.length := by
      have h1 := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
      omega
    exact hprod_deg.trans (Nat.mul_le_mul_right mU.length he_le)
  have hcomp_eval : ∀ t : ℕ, t ≤ dU.length * mU.length → compPoly.eval (t : ℤ) = 0 := by
    have h4' : isBitTrue (forallRange (fun tU =>
        let tWord := false :: encodeNatUnary tU
        signedIsZeroBits (evalPoly2Bits dU wU table
          (evalPoly1Bits mU wU pCoeffs tWord)
          (evalPoly1Bits mU wU qCoeffs tWord))) (true :: unaryMul dU mU)) = true := h4
    rw [forallRange_eq] at h4'
    · split_ifs at h4' with hall
      · intro t ht
        have hmul_len : (true :: unaryMul dU mU).length = dU.length * mU.length + 1 := by
          simp [unaryMul]
        have ht_ok := hall t (by omega)
        rw [signedIsZeroBits_eq] at ht_ok
        have hval0 : signedBitsVal (evalPoly2Bits dU wU table
            (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary (List.replicate t true)))
            (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary (List.replicate t true)))) = 0 := by
          by_contra hne; rw [if_neg hne] at ht_ok; cases ht_ok
        rw [evalPoly2Bits_val, ← poly1FromTable_eval, ← poly1FromTable_eval,
          signedBitsVal_encodeNatUnary, List.length_replicate] at hval0
        rw [eval_compPoly_eq]; exact hval0
      · simp [isBitTrue] at h4'
    · intro u v huv
      have htu : signedBitsVal (false :: encodeNatUnary u) = signedBitsVal (false :: encodeNatUnary v) := by
        rw [signedBitsVal_encodeNatUnary, signedBitsVal_encodeNatUnary, huv]
      have hev1 : signedBitsVal (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary u)) =
          signedBitsVal (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary v)) := by
        rw [← poly1FromTable_eval, ← poly1FromTable_eval, htu]
      have hev2 : signedBitsVal (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary u)) =
          signedBitsVal (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary v)) := by
        rw [← poly1FromTable_eval, ← poly1FromTable_eval, htu]
      rw [signedIsZeroBits_eq, signedIsZeroBits_eq, evalPoly2Bits_val, evalPoly2Bits_val, hev1, hev2]
  have hcomp_zero : compPoly = 0 := poly1_eq_zero_of_eval_range compPoly (dU.length * mU.length) hcomp_deg hcomp_eval
  have hall_int : ∀ t : ℤ, Smale5.evalInt f (P.eval t) (Q.eval t) = 0 := by
    intro t
    rw [← eval_compPoly_eq]
    change compPoly.eval t = 0
    rw [hcomp_zero, Polynomial.eval_zero]
  have hnc1 : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree := hnc.imp (by omega) (by omega)
  exact ⟨f, hdec, Smale5.affineLine_cert_implies_infinite f P Q hnc1 hall_int⟩

theorem affineLineVerifyBits_sound_feasibility (x w : List Bool) (h : affineLineVerifyBits x w = true) :
    Smale5.FeasibilityLang x := by
  obtain ⟨f, hdec, hinf⟩ := affineLineVerifyBits_sound x w h
  exact ⟨f, hdec, hinf.nonempty⟩

end Smale5.Machine
