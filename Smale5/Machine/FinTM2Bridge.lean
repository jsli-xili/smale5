/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
-- Based on MMN/BitStackToFinTM2.lean from Jiashuo Li’s matching-mimicking-networks (Apache 2.0).

import Smale5.Definitions
import Smale5.Machine.BitPolySoundness
import Smale5.Machine.BitPolyCombinators

/-! # Finite-alphabet Turing machines

The compilation of bitstring functions gives Mathlib Turing.FinTM2 machines with
explicit time bounds. The input pair encodes the instance and its certificate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitStackTM BitPolyAlgebra

/-- Bundle `toFinTM2 M` as a `Smale5.FiniteAlphabetMachine` with finite alphabets on all stacks. -/
def toFiniteAlphabetMachine (M : BitStackMachine) : Smale5.FiniteAlphabetMachine where
  tm := toFinTM2 M
  finiteStackAlphabet := fun _ => inferInstance
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- Machine simulation. every `CleanPolyTM f` is realized in polynomial
`Turing.TM2OutputsInTime` steps by a `Smale5.FiniteAlphabetMachine`. -/
theorem cleanPolyTM_to_polyBitTM2 {f : List Bool → List Bool} (hf : CleanPolyTM f) :
    ∃ (M : Smale5.FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f x).map M.outputAlphabet.invFun))
          T) := by
  obtain ⟨M, C, D, hM⟩ := cleanPolyTM_to_finTM2 hf
  refine ⟨toFiniteAlphabetMachine M, C, D, fun x T hT => ?_⟩
  simpa [toFiniteAlphabetMachine, Equiv.refl] using hM x T hT

/-- Cobham soundness for `Smale5.FiniteAlphabetMachine`:
every unary `BitPoly` function is realized in polynomial `Turing.TM2OutputsInTime`
steps by a finite-alphabet Mathlib `Turing.FinTM2`. -/
theorem bitPoly_soundness_unconditional
    {f : (Fin 1 → List Bool) → List Bool} (hf : BitPoly f) :
    ∃ (M : Smale5.FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f ![x]).map M.outputAlphabet.invFun))
          T) :=
  cleanPolyTM_to_polyBitTM2 (BitPoly.toCleanPolyTM_unary cleanPolyTMClosures hf)

/-! ### Self-delimiting pairing inverse `unpairBits` -/

/-- Parse leading unary `true` run followed by `false` separator. -/
def stripUnaryPrefix : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest =>
      match stripUnaryPrefix rest with
      | some (n, rem) => some (n + 1, rem)
      | none => none
  | [] => none

private theorem stripUnaryPrefix_replicate (n : ℕ) (rest : List Bool) :
    stripUnaryPrefix (List.replicate n true ++ false :: rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, stripUnaryPrefix, ih]

/-- Inverse of `Smale5.pairBits`: recovers `(x, w)` from `pairBits x w`. -/
def unpairBits (bs : List Bool) : Option (List Bool × List Bool) :=
  match stripUnaryPrefix bs with
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none
  | none => none

theorem unpairBits_pairBits (x w : List Bool) :
    unpairBits (Smale5.pairBits x w) = some (x, w) := by
  unfold Smale5.pairBits unpairBits
  rw [List.append_assoc, List.append_assoc]
  change (match stripUnaryPrefix (List.replicate x.length true ++ false :: (x ++ w)) with
    | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none
    | none => none) = some (x, w)
  rw [stripUnaryPrefix_replicate]
  simp [List.take_append_of_le_length, List.drop_append_of_le_length]

/-- Length of `Smale5.pairBits x w`: `2 * x.length + 1 + w.length`. -/
theorem pairBits_length (x w : List Bool) :
    (Smale5.pairBits x w).length = 2 * x.length + 1 + w.length := by
  unfold Smale5.pairBits
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

private theorem pairBits_time_bound (C D : ℕ) (x w : List Bool) :
    C * ((Smale5.pairBits x w).length + 1) ^ D ≤
      C * 3 ^ D * (x.length + w.length + 1) ^ D := by
  have hlen : (Smale5.pairBits x w).length + 1 ≤ 3 * (x.length + w.length + 1) := by
    rw [pairBits_length]; omega
  have hpow : ((Smale5.pairBits x w).length + 1) ^ D ≤
      3 ^ D * (x.length + w.length + 1) ^ D := by
    calc ((Smale5.pairBits x w).length + 1) ^ D
        ≤ (3 * (x.length + w.length + 1)) ^ D := Nat.pow_le_pow_left hlen D
      _ = 3 ^ D * (x.length + w.length + 1) ^ D := Nat.mul_pow 3 _ D
  calc C * ((Smale5.pairBits x w).length + 1) ^ D
      ≤ C * (3 ^ D * (x.length + w.length + 1) ^ D) := Nat.mul_le_mul_left C hpow
    _ = C * 3 ^ D * (x.length + w.length + 1) ^ D := (Nat.mul_assoc _ _ _).symm

/-- Any `BitPoly` verifier returning `[V x w]` on `pairBits x w`, together with
polynomial-size witness completeness and soundness, places a language `L` in `Smale5.InNP`. -/
theorem inNP_of_bitPoly_verifier
    (L : List Bool → Prop)
    (V : List Bool → List Bool → Bool)
    (hV_poly : BitPoly (fun v : Fin 1 → List Bool =>
      match unpairBits (v 0) with
      | some (x, w) => [V x w]
      | none => [false]))
    (Cw Dw : ℕ)
    (h_complete : ∀ x, L x → ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ V x w = true)
    (h_sound : ∀ x w, V x w = true → L x) :
    Smale5.InNP L := by
  obtain ⟨M, C, D, hM⟩ := bitPoly_soundness_unconditional hV_poly
  refine ⟨M, Cw, Dw, C * 3 ^ D, D, V, ?_, ?_⟩
  · intro x w
    have hrun := hM (Smale5.pairBits x w) (C * 3 ^ D * (x.length + w.length + 1) ^ D)
      (pairBits_time_bound C D x w)
    have hunp : unpairBits (Smale5.pairBits x w) = some (x, w) := unpairBits_pairBits x w
    simpa [Smale5.MachineDecidesInTime, hunp] using hrun
  · intro x
    exact ⟨h_complete x, fun ⟨w, _, hVw⟩ => h_sound x w hVw⟩

/-- Any `BitPoly` verifier returning `[V x w]` on `pairBits x w`, together with
soundness on all inputs and polynomial-size witness completeness on the promise `P`,
places `(P, L)` in `Smale5.InPromiseNP`. -/
theorem inPromiseNP_of_bitPoly_verifier
    (P L : List Bool → Prop)
    (V : List Bool → List Bool → Bool)
    (hV_poly : BitPoly (fun v : Fin 1 → List Bool =>
      match unpairBits (v 0) with
      | some (x, w) => [V x w]
      | none => [false]))
    (Cw Dw : ℕ)
    (h_sound : ∀ x w, V x w = true → L x)
    (h_complete : ∀ x, P x → L x → ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ V x w = true) :
    Smale5.InPromiseNP P L := by
  obtain ⟨M, C, D, hM⟩ := bitPoly_soundness_unconditional hV_poly
  refine ⟨M, Cw, Dw, C * 3 ^ D, D, V, ?_, h_sound, h_complete⟩
  intro x w
  have hrun := hM (Smale5.pairBits x w) (C * 3 ^ D * (x.length + w.length + 1) ^ D)
    (pairBits_time_bound C D x w)
  have hunp : unpairBits (Smale5.pairBits x w) = some (x, w) := unpairBits_pairBits x w
  simpa [Smale5.MachineDecidesInTime, hunp] using hrun

end Smale5.Machine
