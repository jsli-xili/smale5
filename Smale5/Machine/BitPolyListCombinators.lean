/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
-- Based on MMN/BitPolyGraphRestore.lean from Jiashuo Li’s matching-mimicking-networks (Apache 2.0).

import Smale5.Machine.BitPolyCombinators

/-! # Counting bits and concatenating lists of rows -/

namespace Smale5.Machine
namespace BitPolyAlgebra

/-- Count the number of `true` bits in `xs` as a unary list of `true`s. -/
def countTrue : List Bool → List Bool
  | [] => []
  | false :: xs => countTrue xs
  | true :: xs => true :: countTrue xs

theorem countTrue_length (xs : List Bool) : (countTrue xs).length = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [countTrue, List.count_cons, ih]

theorem countTrue_length_le (xs : List Bool) : (countTrue xs).length ≤ xs.length := by
  rw [countTrue_length]
  exact List.count_le_length

private theorem countTrue_eq_recBits (xs : List Bool) :
    recBits (fun _ : Fin 0 → List Bool => [])
      (fun w : Fin 2 → List Bool => w 1)
      (fun w : Fin 2 → List Bool => true :: w 1)
      xs ![] = countTrue xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change recBits _ _ _ bs ![] = countTrue bs
      exact ih
    | true =>
      change true :: recBits _ _ _ bs ![] = true :: countTrue bs
      rw [ih]

theorem countTrue_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyAlgebra.countTrue (f v)) := by
  have hcore : BitPoly (fun v : Fin 1 → List Bool => BitPolyAlgebra.countTrue (v 0)) := by
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => w 1)
          (fun w : Fin 2 → List Bool => true :: w 1)
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0))
        (BitPoly.proj 1) (BitPoly.cons true (BitPoly.proj 1))
      intro clock v
      have hv : v = ![] := Subsingleton.elim _ _
      subst hv
      rw [countTrue_eq_recBits]
      have h := countTrue_length_le clock
      simp only [pow_one, one_mul]
      omega
    refine hrec.of_eq fun v => ?_
    have hv : Fin.tail v = ![] := Subsingleton.elim _ _
    rw [hv, countTrue_eq_recBits]
  exact (BitPoly.comp1 hcore hf).of_eq fun _ => rfl



/-- Build a length-`cols.length` bitvector `[pred 0, pred 1, ..., pred (cols.length - 1)]`
by reversing the accumulation from `recBits`. -/
def buildRowAux (pred : List Bool → Bool) : List Bool → List Bool
  | [] => []
  | _ :: cs => pred cs :: buildRowAux pred cs

theorem buildRowAux_length (pred : List Bool → Bool) (cols : List Bool) :
    (buildRowAux pred cols).length = cols.length := by
  induction cols with
  | nil => rfl
  | cons _ cs ih => simp [buildRowAux, ih]

/-- Build `[pred 0, ..., pred (cols.length - 1)]` in ascending index order. -/
def buildRow (pred : List Bool → Bool) (cols : List Bool) : List Bool :=
  (buildRowAux pred cols).reverse

theorem buildRow_length (pred : List Bool → Bool) (cols : List Bool) :
    (buildRow pred cols).length = cols.length := by
  simp [buildRow, buildRowAux_length]

theorem buildRow_bitPoly {m : ℕ}
    {fpred : (Fin (m + 1) → List Bool) → List Bool}
    {fcols : (Fin m → List Bool) → List Bool}
    (hpred : BitPoly fpred) (hcols : BitPoly fcols) :
    BitPoly (fun v =>
      BitPolyAlgebra.buildRow (fun i_u => match fpred (Fin.cons i_u v) with | true :: _ => true | _ => false) (fcols v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
      | true :: _ => true :: w 1
      | _ => false :: w 1) := by
    have hp : BitPoly (fun w : Fin (m + 2) → List Bool => fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hpred (hs := fun i w => match i with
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
    refine (BitPoly.cond hp (BitPoly.cons false (BitPoly.proj 1))
      (BitPoly.cons false (BitPoly.proj 1)) (BitPoly.cons true (BitPoly.proj 1))).of_eq fun w => ?_
    cases fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := m)) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        (fun w : Fin (m + 2) → List Bool =>
          match fpred (Fin.cons (w 0) (Fin.tail (Fin.tail w))) with
          | true :: _ => true :: w 1
          | _ => false :: w 1)
        clock env = buildRowAux (fun i_u => match fpred (Fin.cons i_u env) with | true :: _ => true | _ => false) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change (match fpred (Fin.cons cs env) with | true :: _ => true :: recBits _ _ _ cs env | _ => false :: recBits _ _ _ cs env) = _
           rw [ih]; dsimp only [buildRowAux]; cases fpred (Fin.cons cs env) with
           | nil => rfl
           | cons c _ => cases c <;> rfl)
    rw [hEq, buildRowAux_length]
    simp only [pow_one, one_mul]; omega
  have hcomp := BitPoly.reverse (BitPoly.comp hrec (hs := fun i (v : Fin m → List Bool) => (Fin.cons (fcols v) v : Fin (m + 1) → List Bool) i) (fun i => by
      cases i using Fin.cases with
      | zero => exact hcols
      | succ j => exact BitPoly.proj j))
  refine hcomp.of_eq fun v => ?_
  unfold BitPolyAlgebra.buildRow
  congr 1
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize fcols v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change (match fpred (Fin.cons cs v) with | true :: _ => true :: recBits _ _ _ cs v | _ => false :: recBits _ _ _ cs v) = _
       rw [ih]; dsimp only [buildRowAux]; cases fpred (Fin.cons cs v) with
       | nil => rfl
       | cons c _ => cases c <;> rfl)

/-- Concatenate row-valued functions `rowFn 0 ++ rowFn 1 ++ ... ++ rowFn (rows.length - 1)`. -/
def concatRows (rowFn : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | _ :: cs => concatRows rowFn cs ++ rowFn cs

theorem concatRows_length_le (rowFn : List Bool → List Bool) (rows : List Bool) (B : ℕ)
    (hB : ∀ c, c.length ≤ rows.length → (rowFn c).length ≤ B) :
    (concatRows rowFn rows).length ≤ rows.length * B := by
  induction rows with
  | nil => simp [concatRows]
  | cons _ cs ih =>
    rw [concatRows, List.length_append]
    have h1 := ih (fun c hc => hB c (Nat.le_succ_of_le hc))
    have h2 := hB cs (Nat.le_succ _)
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem concatRows_bitPoly {m : ℕ}
    {frow : (Fin (m + 1) → List Bool) → List Bool}
    {frows : (Fin m → List Bool) → List Bool}
    (hrow : BitPoly frow) (hrows : BitPoly frows) :
    BitPoly (fun v => BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u v)) (frows v)) := by
  obtain ⟨Cr, Dr, hrlen⟩ := BitPoly.length_poly hrow
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
    have hr : BitPoly (fun w : Fin (m + 2) → List Bool => frow (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) := by
      refine (BitPoly.comp hrow (hs := fun i w => match i with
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
    exact BitPoly.append (BitPoly.proj 1) hr
  have hrec : BitPoly (fun u : Fin (m + 1) → List Bool =>
      recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (u 0) (Fin.tail u)) := by
    apply BitPoly.boundedRec Cr (Dr + 1) (BitPoly.nil (m := m)) hstep hstep
    intro clock env
    have hEq : recBits (fun _ : Fin m → List Bool => [])
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        (fun w : Fin (m + 2) → List Bool => w 1 ++ frow (Fin.cons (w 0) (Fin.tail (Fin.tail w))))
        clock env = BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u env)) clock := by
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        cases b <;>
          (change recBits _ _ _ cs env ++ frow (Fin.cons cs env) = _
           rw [ih, BitPolyAlgebra.concatRows])
    rw [hEq]
    let B := Cr * (clock.length + tupleLen env + 1) ^ Dr
    have hB : ∀ c, c.length ≤ clock.length → (frow (Fin.cons c env)).length ≤ B := by
      intro c hc
      have h1 := hrlen (Fin.cons c env)
      have ht : tupleLen (Fin.cons c env) = c.length + tupleLen env := tupleLen_cons c env
      rw [ht] at h1
      exact h1.trans (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_left (by omega) Dr))
    have hcat := concatRows_length_le (fun i_u => frow (Fin.cons i_u env)) clock B hB
    calc
      (BitPolyAlgebra.concatRows (fun i_u => frow (Fin.cons i_u env)) clock).length
          ≤ clock.length * B := hcat
      _ ≤ (clock.length + tupleLen env + 1) * (Cr * (clock.length + tupleLen env + 1) ^ Dr) :=
        Nat.mul_le_mul (by omega) le_rfl
      _ = Cr * (clock.length + tupleLen env + 1) ^ (Dr + 1) := by rw [pow_succ]; ring
  have hcomp := BitPoly.comp hrec (hs := fun i (v : Fin m → List Bool) => (Fin.cons (frows v) v : Fin (m + 1) → List Bool) i) (fun i => by
      cases i using Fin.cases with
      | zero => exact hrows
      | succ j => exact BitPoly.proj j)
  refine hcomp.of_eq fun v => ?_
  simp only [Fin.cons_zero, Fin.tail_cons]
  generalize frows v = clock
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change recBits _ _ _ cs v ++ frow (Fin.cons cs v) = _
       rw [ih, BitPolyAlgebra.concatRows])

end BitPolyAlgebra
end Smale5.Machine
