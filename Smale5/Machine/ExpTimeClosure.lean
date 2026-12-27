/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Machine.FinTM2Bridge
import Mathlib.Tactic.DeriveFintype

/-! # Deterministic search over bounded witnesses

Given a polynomial-time verifier and a polynomial witness bound, enumerate all
admissible bit strings. The resulting deterministic machine runs in time exponential in
a polynomial in the input length.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitStackTM BitPolyAlgebra

/-! ### 1. Bijective base-2 enumeration of all bitstrings -/

/-- Canonical successor in bijective base-2 order (`[] → [false] → [true] → [false, false] → ...`). -/
def nextBits : List Bool → List Bool
  | [] => [false]
  | false :: t => true :: t
  | true :: t => false :: nextBits t

/-- Bijective base-2 rank of a bitstring (`[] ↦ 0, [false] ↦ 1, [true] ↦ 2, ...`). -/
def bitsRank : List Bool → ℕ
  | [] => 0
  | false :: t => 1 + 2 * bitsRank t
  | true :: t => 2 + 2 * bitsRank t

theorem bitsRank_nextBits (w : List Bool) :
    bitsRank (nextBits w) = bitsRank w + 1 := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | false => simp [nextBits, bitsRank]; omega
    | true => simp [nextBits, bitsRank, ih]; omega

theorem bitsRank_lt_pow_length (w : List Bool) :
    bitsRank w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [bitsRank]
  | cons b t ih =>
    cases b <;> simp only [bitsRank, List.length_cons, pow_succ] <;> omega

theorem pow_length_le_bitsRank (w : List Bool) :
    2 ^ w.length ≤ bitsRank w + 1 := by
  induction w with
  | nil => simp [bitsRank]
  | cons b t ih =>
    cases b <;> simp only [bitsRank, List.length_cons, pow_succ] <;> omega

theorem length_le_iff_bitsRank_lt (w : List Bool) (B : ℕ) :
    w.length ≤ B ↔ bitsRank w + 1 < 2 ^ (B + 1) := by
  constructor
  · intro h
    calc bitsRank w + 1
        < 2 ^ (w.length + 1) := bitsRank_lt_pow_length w
      _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h)
  · intro h
    by_contra hgt
    have hge : B + 1 ≤ w.length := by omega
    have hpow : 2 ^ (B + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hge
    have hlb := pow_length_le_bitsRank w
    omega

theorem bitsRank_injective : Function.Injective bitsRank := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b t => cases b <;> simp [bitsRank] at h <;> omega
  | cons a t ih =>
    cases v with
    | nil => cases a <;> simp [bitsRank] at h
    | cons b s =>
      cases a <;> cases b <;> simp [bitsRank] at h
      · exact congrArg (false :: ·) (ih (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by omega))

/-- Iterated `nextBits` visits every bitstring of rank `k` at step `k`. -/
theorem iterate_nextBits_rank (k : ℕ) :
    bitsRank (nextBits^[k] []) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', bitsRank_nextBits, ih]

theorem exists_iterate_nextBits_eq (w : List Bool) :
    nextBits^[bitsRank w] [] = w :=
  bitsRank_injective (iterate_nextBits_rank (bitsRank w))

/-- Length of `nextBits w` is at most `w.length + 1`. -/
theorem nextBits_length_le (w : List Bool) :
    (nextBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [nextBits]
  | cons b t ih =>
    cases b with
    | false => simp [nextBits]
    | true => simp [nextBits]; omega

/-! ### 2. `BitPoly` unary polynomial bound `List.replicate (C * (x.length + 1)^D) true` -/

/-- For any fixed `C, D : ℕ`, the unary bound `List.replicate (C * (x.length + 1)^D) true`
belongs to `BitPoly`. -/
theorem bitPoly_unary_poly_bound (C D : ℕ) :
    BitPoly (fun v : Fin 1 → List Bool => List.replicate (C * ((v 0).length + 1) ^ D) true) := by
  have h1 : BitPoly (fun v : Fin 1 → List Bool => true :: v 0) :=
    BitPoly.cons true (BitPoly.proj 0)
  have hpow : BitPoly (fun v : Fin 1 → List Bool => List.replicate ((true :: v 0).length ^ D) true) :=
    BitPoly.unaryPow D h1
  have hmul := BitPoly.unaryMul (BitPoly.const (m := 1) (List.replicate C true)) hpow
  exact hmul.of_eq fun v => by
    simp only [List.length_replicate, List.length_cons]

/-! ### 3. Deterministic exponential-time enumerator `BitStackMachine` -/

section Enumerator

variable (M_B M_V : BitStackMachine)

/-- Stack indices for the deterministic exponential-time enumerator machine. -/
inductive EnumK (K_B K_V : Type) : Type
  | inStk   -- original input stack `k₀`
  | outStk  -- final output stack `k₁`
  | xStk    -- preserved copy of `x`
  | bStk    -- preserved unary bound `replicate B true`
  | wStk    -- current candidate witness `w`
  | t1      -- scratch stack 1
  | t2      -- scratch stack 2
  | subB (k : K_B)
  | subV (k : K_V)
  deriving DecidableEq

instance instFintypeEnumK {K_B K_V : Type} [Fintype K_B] [Fintype K_V] :
    Fintype (EnumK K_B K_V) :=
  Fintype.ofEquiv (Fin 7 ⊕ (K_B ⊕ K_V))
    { toFun := fun
        | .inl ⟨0, _⟩ => .inStk
        | .inl ⟨1, _⟩ => .outStk
        | .inl ⟨2, _⟩ => .xStk
        | .inl ⟨3, _⟩ => .bStk
        | .inl ⟨4, _⟩ => .wStk
        | .inl ⟨5, _⟩ => .t1
        | .inl ⟨6, _⟩ => .t2
        | .inl ⟨n + 7, h⟩ => absurd h (by omega)
        | .inr (.inl k) => .subB k
        | .inr (.inr k) => .subV k
      invFun := fun
        | .inStk => .inl ⟨0, by decide⟩
        | .outStk => .inl ⟨1, by decide⟩
        | .xStk => .inl ⟨2, by decide⟩
        | .bStk => .inl ⟨3, by decide⟩
        | .wStk => .inl ⟨4, by decide⟩
        | .t1 => .inl ⟨5, by decide⟩
        | .t2 => .inl ⟨6, by decide⟩
        | .subB k => .inr (.inl k)
        | .subV k => .inr (.inr k)
      left_inv := fun s => by
        rcases s with x | (k | k)
        · fin_cases x <;> rfl
        · rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Control labels for the deterministic exponential-time enumerator machine. -/
inductive EnumL (Λ_B Λ_V : Type) : Type
  | initCopy1     -- inStk -> t1 (reversing)
  | initCopy2     -- t1 -> xStk & subB k₀ (restoring order)
  | enterB        -- load M_B.initVar and jump to subB M_B.main
  | runB (l : Λ_B)
  | moveB1        -- subB k₁ -> t1
  | moveB2        -- t1 -> bStk
  -- Main enumeration loop: build `pairBits x w` on `subV k₀`
  | buildW1       -- wStk -> t1
  | buildW2       -- t1 -> wStk & subV k₀
  | buildX1       -- xStk -> t1
  | buildX2       -- t1 -> xStk & subV k₀
  | pushSep       -- push `false` onto subV k₀
  | buildU1       -- xStk -> t1, pushing `true` onto subV k₀ for each bit
  | buildU2       -- t1 -> xStk
  | enterV        -- load M_V.initVar and jump to subV M_V.main
  | runV (l : Λ_V)
  | checkV        -- inspect subV k₁; if true goto acceptClean, else drain and increment w
  | drainVOut     -- drain remaining bits of subV k₁
  -- Increment `wStk` in bijective base-2 order (`nextBits`)
  | incScan       -- pop leading `true`s from wStk, pushing `false`s to t1
  | incRestore    -- pop t1 back onto wStk
  -- Compare `wStk.length ≤ bStk.length`
  | cmpLoop       -- pop wStk -> t1; if empty -> cmpRestoreLe; else pop bStk -> t2; if empty -> cmpRestoreGt
  | cmpPopB       -- second half of cmpLoop
  | cmpRestoreLeW -- t1 -> wStk
  | cmpRestoreLeB -- t2 -> bStk -> buildW1
  | cmpRestoreGtW -- t1 -> wStk
  | cmpRestoreGtB -- t2 -> bStk -> rejectHalt
  | acceptHalt    -- push `true` onto outStk and goto cleanX
  | rejectHalt    -- push `false` onto outStk and goto cleanX
  | cleanX        -- drain xStk -> cleanB
  | cleanB        -- drain bStk -> cleanW
  | cleanW        -- drain wStk -> haltFinal
  | haltFinal     -- halt cleanly with only outStk non-empty

instance instFintypeEnumL {Λ_B Λ_V : Type} [Fintype Λ_B] [Fintype Λ_V] :
    Fintype (EnumL Λ_B Λ_V) :=
  Fintype.ofEquiv (Fin 29 ⊕ (Λ_B ⊕ Λ_V))
    { toFun := fun
        | .inl ⟨0, _⟩ => .initCopy1
        | .inl ⟨1, _⟩ => .initCopy2
        | .inl ⟨2, _⟩ => .enterB
        | .inl ⟨3, _⟩ => .moveB1
        | .inl ⟨4, _⟩ => .moveB2
        | .inl ⟨5, _⟩ => .buildW1
        | .inl ⟨6, _⟩ => .buildW2
        | .inl ⟨7, _⟩ => .buildX1
        | .inl ⟨8, _⟩ => .buildX2
        | .inl ⟨9, _⟩ => .pushSep
        | .inl ⟨10, _⟩ => .buildU1
        | .inl ⟨11, _⟩ => .buildU2
        | .inl ⟨12, _⟩ => .enterV
        | .inl ⟨13, _⟩ => .checkV
        | .inl ⟨14, _⟩ => .drainVOut
        | .inl ⟨15, _⟩ => .incScan
        | .inl ⟨16, _⟩ => .incRestore
        | .inl ⟨17, _⟩ => .cmpLoop
        | .inl ⟨18, _⟩ => .cmpPopB
        | .inl ⟨19, _⟩ => .cmpRestoreLeW
        | .inl ⟨20, _⟩ => .cmpRestoreLeB
        | .inl ⟨21, _⟩ => .cmpRestoreGtW
        | .inl ⟨22, _⟩ => .cmpRestoreGtB
        | .inl ⟨23, _⟩ => .acceptHalt
        | .inl ⟨24, _⟩ => .rejectHalt
        | .inl ⟨25, _⟩ => .cleanX
        | .inl ⟨26, _⟩ => .cleanB
        | .inl ⟨27, _⟩ => .cleanW
        | .inl ⟨28, _⟩ => .haltFinal
        | .inl ⟨n + 29, h⟩ => absurd h (by omega)
        | .inr (.inl l) => .runB l
        | .inr (.inr l) => .runV l
      invFun := fun
        | .initCopy1 => .inl ⟨0, by decide⟩
        | .initCopy2 => .inl ⟨1, by decide⟩
        | .enterB => .inl ⟨2, by decide⟩
        | .moveB1 => .inl ⟨3, by decide⟩
        | .moveB2 => .inl ⟨4, by decide⟩
        | .buildW1 => .inl ⟨5, by decide⟩
        | .buildW2 => .inl ⟨6, by decide⟩
        | .buildX1 => .inl ⟨7, by decide⟩
        | .buildX2 => .inl ⟨8, by decide⟩
        | .pushSep => .inl ⟨9, by decide⟩
        | .buildU1 => .inl ⟨10, by decide⟩
        | .buildU2 => .inl ⟨11, by decide⟩
        | .enterV => .inl ⟨12, by decide⟩
        | .checkV => .inl ⟨13, by decide⟩
        | .drainVOut => .inl ⟨14, by decide⟩
        | .incScan => .inl ⟨15, by decide⟩
        | .incRestore => .inl ⟨16, by decide⟩
        | .cmpLoop => .inl ⟨17, by decide⟩
        | .cmpPopB => .inl ⟨18, by decide⟩
        | .cmpRestoreLeW => .inl ⟨19, by decide⟩
        | .cmpRestoreLeB => .inl ⟨20, by decide⟩
        | .cmpRestoreGtW => .inl ⟨21, by decide⟩
        | .cmpRestoreGtB => .inl ⟨22, by decide⟩
        | .acceptHalt => .inl ⟨23, by decide⟩
        | .rejectHalt => .inl ⟨24, by decide⟩
        | .cleanX => .inl ⟨25, by decide⟩
        | .cleanB => .inl ⟨26, by decide⟩
        | .cleanW => .inl ⟨27, by decide⟩
        | .haltFinal => .inl ⟨28, by decide⟩
        | .runB l => .inr (.inl l)
        | .runV l => .inr (.inr l)
      left_inv := fun s => by
        rcases s with x | (l | l)
        · fin_cases x <;> rfl
        · rfl
        · rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Finite internal register state for the enumerator machine. -/
inductive EnumS (σ_B σ_V : Type) : Type
  | host (o : Option Bool)
  | subB (s : σ_B)
  | subV (s : σ_V)

instance instFintypeEnumS {σ_B σ_V : Type} [Fintype σ_B] [Fintype σ_V] :
    Fintype (EnumS σ_B σ_V) :=
  Fintype.ofEquiv (Option Bool ⊕ (σ_B ⊕ σ_V))
    { toFun := fun
        | .inl o => .host o
        | .inr (.inl s) => .subB s
        | .inr (.inr s) => .subV s
      invFun := fun
        | .host o => .inl o
        | .subB s => .inr (.inl s)
        | .subV s => .inr (.inr s)
      left_inv := fun s => by rcases s with o | (s | s) <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def getOpt {σ_B σ_V : Type} : EnumS σ_B σ_V → Option Bool
  | .host o => o
  | _ => none

private def isSomeHost {σ_B σ_V : Type} (s : EnumS σ_B σ_V) : Bool :=
  (getOpt s).isSome

private def getBitHost {σ_B σ_V : Type} (s : EnumS σ_B σ_V) : Bool :=
  (getOpt s).getD false

private def setOptHost {σ_B σ_V : Type} (_ : EnumS σ_B σ_V) (o : Option Bool) : EnumS σ_B σ_V :=
  .host o

private def projB {σ_B σ_V : Type} (d : σ_B) : EnumS σ_B σ_V → σ_B
  | .subB s => s
  | _ => d

private def projV {σ_B σ_V : Type} (d : σ_V) : EnumS σ_B σ_V → σ_V
  | .subV s => s
  | _ => d

/-- Program of the deterministic exponential-time enumerator machine. -/
def enumProg : EnumL M_B.Λ M_V.Λ → Stmt (EnumK M_B.K M_V.K) (EnumL M_B.Λ M_V.Λ) (EnumS M_B.σ M_V.σ)
  | .initCopy1 =>
      revMoveStmt .inStk .t1 .initCopy1 .initCopy2 setOptHost isSomeHost getBitHost
  | .initCopy2 =>
      revDupStmt .t1 .xStk (.subB M_B.k₀) .initCopy2 .enterB setOptHost isSomeHost getBitHost
  | .enterB =>
      .load (fun _ => .subB M_B.initVar) (.goto fun _ => .runB M_B.main)
  | .runB l =>
      liftStmt EnumK.subB EnumL.runB EnumS.subB (projB M_B.initVar) .moveB1 (M_B.prog l)
  | .moveB1 =>
      revMoveStmt (.subB M_B.k₁) .t1 .moveB1 .moveB2 setOptHost isSomeHost getBitHost
  | .moveB2 =>
      revMoveStmt .t1 .bStk .moveB2 .buildW1 setOptHost isSomeHost getBitHost
  | .buildW1 =>
      revMoveStmt .wStk .t1 .buildW1 .buildW2 setOptHost isSomeHost getBitHost
  | .buildW2 =>
      revDupStmt .t1 .wStk (.subV M_V.k₀) .buildW2 .buildX1 setOptHost isSomeHost getBitHost
  | .buildX1 =>
      revMoveStmt .xStk .t1 .buildX1 .buildX2 setOptHost isSomeHost getBitHost
  | .buildX2 =>
      revDupStmt .t1 .xStk (.subV M_V.k₀) .buildX2 .pushSep setOptHost isSomeHost getBitHost
  | .pushSep =>
      .push (.subV M_V.k₀) (fun _ => false) (.goto fun _ => .buildU1)
  | .buildU1 =>
      .pop .xStk setOptHost
        (.branch isSomeHost
          (.push .t1 getBitHost (.push (.subV M_V.k₀) (fun _ => true) (.goto fun _ => .buildU1)))
          (.goto fun _ => .buildU2))
  | .buildU2 =>
      revMoveStmt .t1 .xStk .buildU2 .enterV setOptHost isSomeHost getBitHost
  | .enterV =>
      .load (fun _ => .subV M_V.initVar) (.goto fun _ => .runV M_V.main)
  | .runV l =>
      liftStmt EnumK.subV EnumL.runV EnumS.subV (projV M_V.initVar) .checkV (M_V.prog l)
  | .checkV =>
      .pop (.subV M_V.k₁) setOptHost
        (.branch getBitHost (.goto fun _ => .acceptHalt) (.goto fun _ => .drainVOut))
  | .drainVOut =>
      drainStmt (.subV M_V.k₁) .drainVOut .incScan setOptHost isSomeHost
  | .incScan =>
      .pop .wStk setOptHost
        (.branch isSomeHost
          (.branch getBitHost
            (.push .t1 (fun _ => false) (.goto fun _ => .incScan))
            (.push .wStk (fun _ => true) (.goto fun _ => .incRestore)))
          (.push .wStk (fun _ => false) (.goto fun _ => .incRestore)))
  | .incRestore =>
      revMoveStmt .t1 .wStk .incRestore .cmpLoop setOptHost isSomeHost getBitHost
  | .cmpLoop =>
      .pop .wStk setOptHost
        (.branch isSomeHost
          (.push .t1 getBitHost (.goto fun _ => .cmpPopB))
          (.goto fun _ => .cmpRestoreLeW))
  | .cmpPopB =>
      .pop .bStk setOptHost
        (.branch isSomeHost
          (.push .t2 getBitHost (.goto fun _ => .cmpLoop))
          (.goto fun _ => .cmpRestoreGtW))
  | .cmpRestoreLeW =>
      revMoveStmt .t1 .wStk .cmpRestoreLeW .cmpRestoreLeB setOptHost isSomeHost getBitHost
  | .cmpRestoreLeB =>
      revMoveStmt .t2 .bStk .cmpRestoreLeB .buildW1 setOptHost isSomeHost getBitHost
  | .cmpRestoreGtW =>
      revMoveStmt .t1 .wStk .cmpRestoreGtW .cmpRestoreGtB setOptHost isSomeHost getBitHost
  | .cmpRestoreGtB =>
      revMoveStmt .t2 .bStk .cmpRestoreGtB .rejectHalt setOptHost isSomeHost getBitHost
  | .acceptHalt =>
      .push .outStk (fun _ => true) (.goto fun _ => .cleanX)
  | .rejectHalt =>
      .push .outStk (fun _ => false) (.goto fun _ => .cleanX)
  | .cleanX =>
      drainStmt .xStk .cleanX .cleanB setOptHost isSomeHost
  | .cleanB =>
      drainStmt .bStk .cleanB .cleanW setOptHost isSomeHost
  | .cleanW =>
      drainStmt .wStk .cleanW .haltFinal setOptHost isSomeHost
  | .haltFinal =>
      .halt

/-- The deterministic exponential-time enumerator bundled as a `BitStackMachine`. -/
def enumMachine : BitStackMachine where
  K := EnumK M_B.K M_V.K
  k₀ := .inStk
  k₁ := .outStk
  k_ne := fun h => by cases h
  Λ := EnumL M_B.Λ M_V.Λ
  main := .initCopy1
  σ := EnumS M_B.σ M_V.σ
  initVar := .host none
  prog := enumProg M_B M_V

end Enumerator

/-! ### 4. Step-by-step execution lemmas for `enumMachine` -/

section EnumExecution

variable (M_B M_V : BitStackMachine)

/-- Canonical clean stack state during the enumeration loop:
`xStk = x`, `bStk = b`, `wStk = w`, and all other stacks empty. -/
def loopStk (x b w : List Bool) : EnumK M_B.K M_V.K → List Bool
  | .xStk => x
  | .bStk => b
  | .wStk => w
  | _ => []

private theorem buildU1_runN (rem acc sub : List Bool) (v : EnumS M_B.σ M_V.σ)
    (S : EnumK M_B.K M_V.K → List Bool)
    (hX : S .xStk = rem) (hT : S .t1 = acc) (hV : S (.subV M_V.k₀) = sub) :
    ∃ v', runN (enumProg M_B M_V) (rem.length + 1) ⟨some .buildU1, v, S⟩ =
      ⟨some .buildU2, v',
        Function.update
          (Function.update
            (Function.update S .xStk [])
            .t1 (rem.reverse ++ acc))
          (.subV M_V.k₀) (List.replicate rem.length true ++ sub)⟩ := by
  induction rem generalizing acc sub v S with
  | nil =>
    refine ⟨.host none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some]
    simp only [enumProg, stepAux, hX, List.head?_nil, List.tail_nil, setOptHost, isSomeHost,
      getOpt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, runN_zero, List.reverse_nil,
      List.nil_append, List.replicate_zero]
    congr 1
    funext k
    cases k with
    | xStk => simp [hX]
    | t1 => simp [hT]
    | subV j =>
      by_cases hj : j = M_V.k₀
      · subst hj; simp [hV]
      · simp [Function.update_of_ne (show EnumK.subV j ≠ .subV M_V.k₀ from fun h => hj (EnumK.subV.inj h))]
    | _ => simp
  | cons a tl ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some]
    simp only [enumProg, stepAux, hX, List.head?_cons, List.tail_cons, setOptHost, isSomeHost,
      getOpt, Option.isSome_some, ↓reduceIte, getBitHost, Option.getD_some]
    set S1 := Function.update
      (Function.update (Function.update S .xStk tl) .t1 (a :: acc))
      (.subV M_V.k₀) (true :: sub)
    have hS1_eq :
        Function.update
          (Function.update (Function.update S .xStk tl) .t1 (a :: S .t1))
          (.subV M_V.k₀) (true :: S (.subV M_V.k₀)) = S1 := by
      simp [S1, hT, hV]
    have hstep_stk :
        Function.update
          (Function.update (Function.update S .xStk tl) .t1 (a :: (Function.update S .xStk tl) .t1))
          (.subV M_V.k₀)
          (true :: (Function.update (Function.update S .xStk tl) .t1
            (a :: (Function.update S .xStk tl) .t1)) (.subV M_V.k₀)) = S1 := by
      simp [S1, hT, hV]
    rw [hstep_stk]
    obtain ⟨v', hv'⟩ := ih (a :: acc) (true :: sub) (.host (some a)) S1
      (by simp [S1]) (by simp [S1]) (by simp [S1])
    refine ⟨v', ?_⟩
    rw [hv']
    congr 1
    funext k
    cases k with
    | xStk => simp [S1]
    | t1 => simp [S1, List.reverse_cons, List.append_assoc]
    | subV j =>
      by_cases hj : j = M_V.k₀
      · subst hj
        simp [S1, List.replicate_succ', List.append_assoc]
      · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₀ :=
          fun h => hj (EnumK.subV.inj h)
        simp [S1, Function.update_of_ne hne]
    | _ => simp [S1]

/-- Clean wrapper for `incScan → cmpLoop` starting with empty `t1`. -/
theorem inc_to_cmpLoop (w : List Bool) (v : EnumS M_B.σ M_V.σ)
    (S : EnumK M_B.K M_V.K → List Bool)
    (hW : S .wStk = w) (hT : S .t1 = []) :
    ∃ (t : ℕ) (v' : EnumS M_B.σ M_V.σ),
      t ≤ 2 * w.length + 2 ∧
      runN (enumProg M_B M_V) t ⟨some .incScan, v, S⟩ =
        ⟨some .cmpLoop, v', Function.update S .wStk (nextBits w)⟩ := by
  -- Direct induction without dead branch
  suffices h : ∀ (u acc : List Bool) (v0 : EnumS M_B.σ M_V.σ)
      (S0 : EnumK M_B.K M_V.K → List Bool),
      S0 .wStk = u → S0 .t1 = acc →
      ∃ (t : ℕ) (v' : EnumS M_B.σ M_V.σ),
        t ≤ 2 * u.length + acc.length + 2 ∧
        runN (enumProg M_B M_V) t ⟨some .incScan, v0, S0⟩ =
          ⟨some .cmpLoop, v',
            Function.update (Function.update S0 .wStk (acc.reverse ++ nextBits u)) .t1 []⟩ by
    obtain ⟨t, v', ht, hrun⟩ := h w [] v S hW hT
    refine ⟨t, v', by simpa using ht, ?_⟩
    rw [hrun]
    congr 1
    funext k
    cases k with
    | wStk => simp
    | t1 => simp [hT]
    | _ => simp
  intro u
  induction u with
  | nil =>
    intro acc v0 S0 hU hA
    have h1 : runN (enumProg M_B M_V) 1 ⟨some .incScan, v0, S0⟩ =
        ⟨some .incRestore, .host none, Function.update S0 .wStk [false]⟩ := by
      rw [runN_step_some, runN_zero]
      simp [enumProg, stepAux, hU, setOptHost, isSomeHost, getOpt, Function.update_idem]
    obtain ⟨v2, hv2⟩ := revMove_runN (enumProg M_B M_V) .t1 .wStk (fun h => by cases h) .incRestore .cmpLoop
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
      (.host none) (Function.update S0 .wStk [false])
    refine ⟨1 + (acc.length + 1), v2, by simp; omega, ?_⟩
    rw [runN_add, h1]
    have ht1 : (Function.update S0 .wStk [false]) .t1 = acc := by simp [hA]
    rw [← ht1, hv2]
    congr 1
    funext k
    cases k with
    | wStk => simp [nextBits, ht1]
    | t1 => simp
    | _ => simp
  | cons b tl ih =>
    intro acc v0 S0 hU hA
    cases b with
    | false =>
      have h1 : runN (enumProg M_B M_V) 1 ⟨some .incScan, v0, S0⟩ =
          ⟨some .incRestore, .host (some false), Function.update S0 .wStk (true :: tl)⟩ := by
        rw [runN_step_some, runN_zero]
        simp [enumProg, stepAux, hU, setOptHost, isSomeHost, getOpt, getBitHost, Function.update_idem]
      obtain ⟨v2, hv2⟩ := revMove_runN (enumProg M_B M_V) .t1 .wStk (fun h => by cases h) .incRestore .cmpLoop
        setOptHost isSomeHost getBitHost
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
        (.host (some false)) (Function.update S0 .wStk (true :: tl))
      refine ⟨1 + (acc.length + 1), v2, by simp; omega, ?_⟩
      rw [runN_add, h1]
      have ht1 : (Function.update S0 .wStk (true :: tl)) .t1 = acc := by simp [hA]
      rw [← ht1, hv2]
      congr 1
      funext k
      cases k with
      | wStk => simp [nextBits, ht1]
      | t1 => simp
      | _ => simp
    | true =>
      set S1 := Function.update (Function.update S0 .wStk tl) .t1 (false :: acc)
      have h1 : runN (enumProg M_B M_V) 1 ⟨some .incScan, v0, S0⟩ =
          ⟨some .incScan, .host (some true), S1⟩ := by
        rw [runN_step_some, runN_zero]
        simp [enumProg, stepAux, hU, hA, setOptHost, isSomeHost, getOpt, getBitHost, S1]
      obtain ⟨t', v'', ht', hrun'⟩ := ih (false :: acc) (.host (some true)) S1 (by simp [S1]) (by simp [S1])
      refine ⟨1 + t', v'', by simp at ht' ⊢; omega, ?_⟩
      rw [runN_add, h1, hrun']
      congr 1
      funext k
      cases k with
      | wStk => simp [S1, nextBits, List.reverse_cons, List.append_assoc]
      | t1 => simp [S1]
      | _ => simp [S1]

/-- Exact execution of `cmpLoop`: compares `|wStk| ≤ |bStk|`, restoring both `wStk` and `bStk`
and jumping to `buildW1` if `|w| ≤ |b|`, or to `rejectHalt` if `|w| > |b|`. -/
theorem cmp_runN (w b : List Bool) (v : EnumS M_B.σ M_V.σ)
    (S : EnumK M_B.K M_V.K → List Bool)
    (hW : S .wStk = w) (hB : S .bStk = b) (hT1 : S .t1 = []) (hT2 : S .t2 = []) :
    ∃ (t : ℕ) (v' : EnumS M_B.σ M_V.σ),
      t ≤ 4 * w.length + 5 ∧
      runN (enumProg M_B M_V) t ⟨some .cmpLoop, v, S⟩ =
        ⟨some (if w.length ≤ b.length then .buildW1 else .rejectHalt), v', S⟩ := by
  suffices h : ∀ (wu bu a1 a2 : List Bool) (v0 : EnumS M_B.σ M_V.σ)
      (S0 : EnumK M_B.K M_V.K → List Bool),
      S0 .wStk = wu → S0 .bStk = bu → S0 .t1 = a1 → S0 .t2 = a2 →
      ∃ (t : ℕ) (v' : EnumS M_B.σ M_V.σ),
        t ≤ 4 * wu.length + a1.length + a2.length + 5 ∧
        runN (enumProg M_B M_V) t ⟨some .cmpLoop, v0, S0⟩ =
          ⟨some (if wu.length ≤ bu.length then .buildW1 else .rejectHalt), v',
            Function.update
              (Function.update
                (Function.update
                  (Function.update S0 .wStk (a1.reverse ++ wu))
                  .bStk (a2.reverse ++ bu))
                .t1 [])
              .t2 []⟩ by
    obtain ⟨t, v', ht, hrun⟩ := h w b [] [] v S hW hB hT1 hT2
    refine ⟨t, v', by simpa using ht, ?_⟩
    rw [hrun]
    congr 1
    funext k
    cases k with
    | wStk => simp [hW]
    | bStk => simp [hB]
    | t1 => simp [hT1]
    | t2 => simp [hT2]
    | _ => simp
  intro wu
  induction wu with
  | nil =>
    intro bu a1 a2 v0 S0 hU hBu hA1 hA2
    have h1 : runN (enumProg M_B M_V) 1 ⟨some .cmpLoop, v0, S0⟩ =
        ⟨some .cmpRestoreLeW, .host none, S0⟩ := by
      rw [runN_step_some, runN_zero]
      simp [enumProg, stepAux, hU, setOptHost, isSomeHost, getOpt]
    obtain ⟨v2, hv2⟩ := revMove_runN (enumProg M_B M_V) .t1 .wStk (fun h => by cases h) .cmpRestoreLeW .cmpRestoreLeB
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
      (.host none) S0
    set S1 := Function.update (Function.update S0 .t1 []) .wStk (a1.reverse ++ [])
    have hS1 : Function.update (Function.update S0 .t1 []) .wStk ((S0 .t1).reverse ++ S0 .wStk) = S1 := by
      simp [S1, hA1, hU]
    obtain ⟨v3, hv3⟩ := revMove_runN (enumProg M_B M_V) .t2 .bStk (fun h => by cases h) .cmpRestoreLeB .buildW1
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
      v2 S1
    refine ⟨1 + (a1.length + 1) + (a2.length + 1), v3, by simp; omega, ?_⟩
    rw [runN_add _ (1 + (a1.length + 1)) (a2.length + 1), runN_add _ 1 (a1.length + 1), h1]
    have ha1 : (S0 .t1).length = a1.length := by rw [hA1]
    rw [← ha1, hv2, hS1]
    have ha2 : (S1 .t2).length = a2.length := by simp [S1, hA2]
    rw [← ha2, hv3]
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte]
    congr 1
    funext k
    cases k with
    | wStk => simp [S1]
    | bStk => simp [S1, hBu, hA2]
    | t1 => simp [S1]
    | t2 => simp [S1]
    | _ => simp [S1]
  | cons a tl ih =>
    intro bu a1 a2 v0 S0 hU hBu hA1 hA2
    set S1 := Function.update (Function.update S0 .wStk tl) .t1 (a :: a1)
    have h1 : runN (enumProg M_B M_V) 1 ⟨some .cmpLoop, v0, S0⟩ =
        ⟨some .cmpPopB, .host (some a), S1⟩ := by
      rw [runN_step_some, runN_zero]
      simp [enumProg, stepAux, hU, hA1, setOptHost, isSomeHost, getOpt, getBitHost, S1]
    cases bu with
    | nil =>
      have h2 : runN (enumProg M_B M_V) 1 ⟨some .cmpPopB, .host (some a), S1⟩ =
          ⟨some .cmpRestoreGtW, .host none, S1⟩ := by
        rw [runN_step_some, runN_zero]
        simp [enumProg, stepAux, S1, hBu, setOptHost, isSomeHost, getOpt]
      obtain ⟨v2, hv2⟩ := revMove_runN (enumProg M_B M_V) .t1 .wStk (fun h => by cases h) .cmpRestoreGtW .cmpRestoreGtB
        setOptHost isSomeHost getBitHost
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
        (.host none) S1
      set S2 := Function.update (Function.update S1 .t1 []) .wStk ((a :: a1).reverse ++ tl)
      have hS2 : Function.update (Function.update S1 .t1 []) .wStk ((S1 .t1).reverse ++ S1 .wStk) = S2 := by
        simp [S2, S1]
      obtain ⟨v3, hv3⟩ := revMove_runN (enumProg M_B M_V) .t2 .bStk (fun h => by cases h) .cmpRestoreGtB .rejectHalt
        setOptHost isSomeHost getBitHost
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
        v2 S2
      refine ⟨1 + 1 + ((a :: a1).length + 1) + (a2.length + 1), v3, by simp; omega, ?_⟩
      rw [runN_add _ (1 + 1 + ((a :: a1).length + 1)) (a2.length + 1),
        runN_add _ (1 + 1) ((a :: a1).length + 1), runN_add _ 1 1, h1, h2]
      have ha1 : (S1 .t1).length = (a :: a1).length := by simp [S1]
      rw [← ha1, hv2, hS2]
      have ha2 : (S2 .t2).length = a2.length := by simp [S2, S1, hA2]
      rw [← ha2, hv3]
      simp only [List.length_cons, List.length_nil, Nat.not_succ_le_zero, ↓reduceIte]
      congr 1
      funext k
      cases k with
      | wStk => simp [S2, S1, List.reverse_cons, List.append_assoc]
      | bStk => simp [S2, S1, hBu, hA2]
      | t1 => simp [S2, S1]
      | t2 => simp [S2, S1]
      | _ => simp [S2, S1]
    | cons b btl =>
      set S2 := Function.update (Function.update S1 .bStk btl) .t2 (b :: a2)
      have h2 : runN (enumProg M_B M_V) 1 ⟨some .cmpPopB, .host (some a), S1⟩ =
          ⟨some .cmpLoop, .host (some b), S2⟩ := by
        rw [runN_step_some, runN_zero]
        simp [enumProg, stepAux, S1, hBu, hA2, setOptHost, isSomeHost, getOpt, getBitHost, S2]
      obtain ⟨t', v', ht', hrun'⟩ := ih btl (a :: a1) (b :: a2) (.host (some b)) S2
        (by simp [S2, S1]) (by simp [S2]) (by simp [S2, S1]) (by simp [S2])
      refine ⟨1 + 1 + t', v', by simp at ht' ⊢; omega, ?_⟩
      rw [runN_add, runN_add, h1, h2, hrun']
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      congr 1
      funext k
      cases k with
      | wStk => simp [S2, S1, List.reverse_cons, List.append_assoc]
      | bStk => simp [S2, S1, List.reverse_cons, List.append_assoc]
      | t1 => simp [S2, S1]
      | t2 => simp [S2, S1]
      | _ => simp [S2, S1]


/-- Clean halting from `cleanX` on `Function.update (loopStk M_B M_V x b w) .outStk out`:
drains `xStk`, `bStk`, `wStk` and halts with only `outStk = out` non-empty. -/
theorem clean_halt_runN (x b w out : List Bool) (v : EnumS M_B.σ M_V.σ) :
    ∃ (v' : EnumS M_B.σ M_V.σ),
      runN (enumProg M_B M_V) ((x.length + 1) + (b.length + 1) + (w.length + 1) + 1)
        ⟨some .cleanX, v, Function.update (loopStk M_B M_V x b w) .outStk out⟩ =
      ⟨none, v', Function.update (fun _ => []) .outStk out⟩ := by
  set S0 := Function.update (loopStk M_B M_V x b w) .outStk out
  obtain ⟨v1, hv1⟩ := drain_runN (enumProg M_B M_V) .xStk .cleanX .cleanB
    setOptHost isSomeHost (fun _ => rfl) (fun _ _ => rfl) rfl v S0
  set S1 := Function.update S0 .xStk []
  obtain ⟨v2, hv2⟩ := drain_runN (enumProg M_B M_V) .bStk .cleanB .cleanW
    setOptHost isSomeHost (fun _ => rfl) (fun _ _ => rfl) rfl v1 S1
  set S2 := Function.update S1 .bStk []
  obtain ⟨v3, hv3⟩ := drain_runN (enumProg M_B M_V) .wStk .cleanW .haltFinal
    setOptHost isSomeHost (fun _ => rfl) (fun _ _ => rfl) rfl v2 S2
  set S3 := Function.update S2 .wStk []
  refine ⟨v3, ?_⟩
  have hx : (S0 .xStk).length = x.length := by simp [S0, loopStk]
  have hb : (S1 .bStk).length = b.length := by simp [S1, S0, loopStk]
  have hw : (S2 .wStk).length = w.length := by simp [S2, S1, S0, loopStk]
  rw [runN_add _ ((x.length + 1) + (b.length + 1) + (w.length + 1)) 1]
  rw [runN_add _ ((x.length + 1) + (b.length + 1)) (w.length + 1)]
  rw [runN_add _ (x.length + 1) (b.length + 1)]
  rw [← hx, hv1, ← hb, hv2, ← hw, hv3]
  rw [runN_step_some, runN_zero]
  simp only [enumProg, stepAux]
  congr 1
  funext k
  cases k <;> simp [S3, S2, S1, S0, loopStk]

end EnumExecution

/-! ### 5. `inExpTime_of_bitPoly_verifier` -/

/-- Auxiliary exponential arithmetic bound: `a * 2^b ≤ 2^(a + b)`. -/
private theorem mul_two_pow_le_two_pow_add (a b : ℕ) :
    a * 2 ^ b ≤ 2 ^ (a + b) := by
  have ha : a ≤ 2 ^ a := Nat.le_of_lt Nat.lt_two_pow_self
  calc a * 2 ^ b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (a + b) := (Nat.pow_add 2 a b).symm

/-- Every language `L` decided by a `BitPoly` NP verifier with polynomial witness bound
belongs to `Smale5.InExpTime` on a fixed finite-alphabet `Turing.FinTM2`. -/
theorem inExpTime_of_bitPoly_verifier
    (L : List Bool → Prop)
    (V : List Bool → List Bool → Bool)
    (hV_poly : BitPoly (fun v : Fin 1 → List Bool =>
      match unpairBits (v 0) with
      | some (x, w) => [V x w]
      | none => [false]))
    (Cw Dw : ℕ)
    (h_complete : ∀ x, L x → ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ V x w = true)
    (h_sound : ∀ x w, V x w = true → L x) :
    Smale5.InExpTime L := by
  -- 1. Obtain CleanPolyTM machines M_B (computes unary bound B) and M_V (computes V)
  have hB_clean : CleanPolyTM (fun x => List.replicate (Cw * (x.length + 1) ^ Dw) true) :=
    BitPoly.toCleanPolyTM_unary cleanPolyTMClosures (bitPoly_unary_poly_bound Cw Dw)
  have hV_clean : CleanPolyTM (fun s =>
      match unpairBits s with | some (x, w) => [V x w] | none => [false]) :=
    BitPoly.toCleanPolyTM_unary cleanPolyTMClosures hV_poly
  obtain ⟨M_B, CB, DB, hMB⟩ := hB_clean
  obtain ⟨M_V, CV, DV, hMV⟩ := hV_clean
  -- 2. Define the deterministic decision function `dec x`
  let Bfn : List Bool → ℕ := fun x => Cw * (x.length + 1) ^ Dw
  let dec : List Bool → Bool := fun x =>
    (List.range (2 ^ (Bfn x + 1) - 1)).any (fun k => V x (nextBits^[k] []))
  have hdec_iff : ∀ x, L x ↔ dec x = true := by
    intro x
    simp only [dec, List.any_eq_true, List.mem_range]
    constructor
    · intro hLx
      obtain ⟨w, hwlen, hVw⟩ := h_complete x hLx
      have hrank : bitsRank w + 1 < 2 ^ (Bfn x + 1) :=
        (length_le_iff_bitsRank_lt w (Bfn x)).mp hwlen
      refine ⟨bitsRank w, by omega, ?_⟩
      rwa [exists_iterate_nextBits_eq]
    · rintro ⟨k, _, hVk⟩
      exact h_sound x (nextBits^[k] []) hVk
  -- 3. Prove single-iteration behavior of `enumMachine M_B M_V` from `buildW1`
  have hiter : ∀ (x w : List Bool) (v : EnumS M_B.σ M_V.σ),
      let b := List.replicate (Bfn x) true
      ∃ (t : ℕ) (v' : EnumS M_B.σ M_V.σ),
        t ≤ 7 * x.length + 10 * w.length + Bfn x + CV * (2 * x.length + w.length + 2) ^ DV + 40 ∧
        (if V x w = true then
          runN (enumProg M_B M_V) t ⟨some .buildW1, v, loopStk M_B M_V x b w⟩ =
            ⟨none, v', Function.update (fun _ => []) .outStk [true]⟩
        else
          if (nextBits w).length ≤ Bfn x then
            runN (enumProg M_B M_V) t ⟨some .buildW1, v, loopStk M_B M_V x b w⟩ =
              ⟨some .buildW1, v', loopStk M_B M_V x b (nextBits w)⟩
          else
            runN (enumProg M_B M_V) t ⟨some .buildW1, v, loopStk M_B M_V x b w⟩ =
              ⟨none, v', Function.update (fun _ => []) .outStk [false]⟩) := by
    intro x w v
    dsimp only
    set b := List.replicate (Bfn x) true
    set S0 := loopStk M_B M_V x b w
    obtain ⟨v1, hv1⟩ := revMove_runN (enumProg M_B M_V) .wStk .t1 (fun h => by cases h) .buildW1 .buildW2
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v S0
    set S1 := Function.update (Function.update S0 .wStk []) .t1 w.reverse
    have hS1 : Function.update (Function.update S0 .wStk []) .t1 ((S0 .wStk).reverse ++ S0 .t1) = S1 := by
      simp [S1, S0, loopStk]
    obtain ⟨v2, hv2⟩ := revDup_runN (enumProg M_B M_V) .t1 .wStk (.subV M_V.k₀) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) .buildW2 .buildX1
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S1
    set S2 := Function.update S0 (.subV M_V.k₀) w
    have hS2 : Function.update (Function.update (Function.update S1 .t1 []) .wStk ((S1 .t1).reverse ++ S1 .wStk))
        (.subV M_V.k₀) ((S1 .t1).reverse ++ S1 (.subV M_V.k₀)) = S2 := by
      funext k; cases k with
      | wStk => simp [S2, S1, S0, loopStk]
      | t1 => simp [S2, S1, S0, loopStk]
      | subV j =>
        by_cases hj : j = M_V.k₀
        · subst hj; simp [S2, S1, S0, loopStk]
        · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₀ := fun h => hj (EnumK.subV.inj h)
          simp [S2, S1, S0, loopStk, Function.update_of_ne hne]
      | _ => simp [S2, S1, S0, loopStk]
    obtain ⟨v3, hv3⟩ := revMove_runN (enumProg M_B M_V) .xStk .t1 (fun h => by cases h) .buildX1 .buildX2
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v2 S2
    set S3 := Function.update (Function.update S2 .xStk []) .t1 x.reverse
    have hS3 : Function.update (Function.update S2 .xStk []) .t1 ((S2 .xStk).reverse ++ S2 .t1) = S3 := by
      simp [S3, S2, S0, loopStk]
    obtain ⟨v4, hv4⟩ := revDup_runN (enumProg M_B M_V) .t1 .xStk (.subV M_V.k₀) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) .buildX2 .pushSep
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v3 S3
    set S4 := Function.update S0 (.subV M_V.k₀) (x ++ w)
    have hS4 : Function.update (Function.update (Function.update S3 .t1 []) .xStk ((S3 .t1).reverse ++ S3 .xStk))
        (.subV M_V.k₀) ((S3 .t1).reverse ++ S3 (.subV M_V.k₀)) = S4 := by
      funext k; cases k with
      | xStk => simp [S4, S3, S2, S0, loopStk]
      | t1 => simp [S4, S3, S2, S0, loopStk]
      | subV j =>
        by_cases hj : j = M_V.k₀
        · subst hj; simp [S4, S3, S2, S0, loopStk]
        · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₀ := fun h => hj (EnumK.subV.inj h)
          simp [S4, S3, S2, S0, loopStk, Function.update_of_ne hne]
      | _ => simp [S4, S3, S2, S0, loopStk]
    set S5 := Function.update S0 (.subV M_V.k₀) (false :: (x ++ w))
    have h5 : runN (enumProg M_B M_V) 1 ⟨some .pushSep, v4, S4⟩ = ⟨some .buildU1, v4, S5⟩ := by
      rw [runN_step_some, runN_zero]
      simp [enumProg, stepAux, S4, S5, Function.update_idem]
    obtain ⟨v6, hv6⟩ := buildU1_runN M_B M_V x [] (false :: (x ++ w)) v4 S5
      (by simp [S5, S0, loopStk]) (by simp [S5, S0, loopStk]) (by simp [S5])
    set S6 := Function.update (Function.update (Function.update S5 .xStk []) .t1 (x.reverse ++ []))
      (.subV M_V.k₀) (List.replicate x.length true ++ false :: (x ++ w))
    obtain ⟨v7, hv7⟩ := revMove_runN (enumProg M_B M_V) .t1 .xStk (fun h => by cases h) .buildU2 .enterV
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v6 S6
    set S7 := Function.update S0 (.subV M_V.k₀) (Smale5.pairBits x w)
    have hS7 : Function.update (Function.update S6 .t1 []) .xStk ((S6 .t1).reverse ++ S6 .xStk) = S7 := by
      funext k; cases k with
      | xStk => simp [S7, S6, S5, S0, loopStk]
      | t1 => simp [S7, S6, S5, S0, loopStk]
      | subV j =>
        by_cases hj : j = M_V.k₀
        · subst hj
          simp [S7, S6, S5, S0, loopStk, Smale5.pairBits, List.append_assoc]
        · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₀ := fun h => hj (EnumK.subV.inj h)
          simp [S7, S6, S5, S0, loopStk, Function.update_of_ne hne]
      | _ => simp [S7, S6, S5, S0, loopStk]
    have h8 : runN (enumProg M_B M_V) 1 ⟨some .enterV, v7, S7⟩ =
        ⟨some (.runV M_V.main), .subV M_V.initVar, S7⟩ := by
      rw [runN_step_some, runN_zero]; rfl
    obtain ⟨tV_raw, htV_raw, hV_none, hV_out, hV_clean_stk⟩ := hMV (Smale5.pairBits x w)
    obtain ⟨tV, htV_le, hV_exact⟩ := exists_haltsExact M_V.prog hV_none
    have hmatchV : ∀ k : M_V.K, S7 (.subV k) = (initCfg M_V (Smale5.pairBits x w)).stk k := by
      intro k
      by_cases hk : k = M_V.k₀
      · subst hk; simp [S7, initCfg]
      · have hne : (EnumK.subV k : EnumK M_B.K M_V.K) ≠ .subV M_V.k₀ := fun h => hk (EnumK.subV.inj h)
        simp [S7, S0, loopStk, initCfg, Function.update_of_ne hne, Function.update_of_ne hk]
    have hembedV := embed_runN M_V.prog (enumProg M_B M_V)
      EnumK.subV (fun _ _ h => EnumK.subV.inj h)
      EnumL.runV EnumS.subV (projV M_V.initVar) (fun _ => rfl)
      .checkV (fun _ => rfl) hV_exact S7 hmatchV
    set cV_end := runN M_V.prog tV_raw (initCfg M_V (Smale5.pairBits x w))
    set rV := runN (enumProg M_B M_V) tV ⟨some (.runV M_V.main), .subV M_V.initVar, S7⟩
    have hrV_stk : rV.stk = Function.update S0 (.subV M_V.k₁) [V x w] := by
      funext k
      cases k with
      | subV j =>
        rw [hembedV.2.2.1 j]
        by_cases hj : j = M_V.k₁
        · subst hj
          simp [hV_out, unpairBits_pairBits]
        · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₁ := fun h => hj (EnumK.subV.inj h)
          rw [Function.update_of_ne hne]
          simpa [S0, loopStk] using hV_clean_stk j hj
      | inStk => rw [hembedV.2.2.2 .inStk (fun _ h => by cases h)]; simp [S7]
      | outStk => rw [hembedV.2.2.2 .outStk (fun _ h => by cases h)]; simp [S7]
      | xStk => rw [hembedV.2.2.2 .xStk (fun _ h => by cases h)]; simp [S7]
      | bStk => rw [hembedV.2.2.2 .bStk (fun _ h => by cases h)]; simp [S7]
      | wStk => rw [hembedV.2.2.2 .wStk (fun _ h => by cases h)]; simp [S7]
      | t1 => rw [hembedV.2.2.2 .t1 (fun _ h => by cases h)]; simp [S7]
      | t2 => rw [hembedV.2.2.2 .t2 (fun _ h => by cases h)]; simp [S7]
      | subB j => rw [hembedV.2.2.2 (.subB j) (fun _ h => by cases h)]; simp [S7]
    have hrV_eq : rV = ⟨some .checkV, EnumS.subV cV_end.var, Function.update S0 (.subV M_V.k₁) [V x w]⟩ := by
      rcases h : rV with ⟨l, vv, ss⟩
      have hl : l = some .checkV := by simpa [h] using hembedV.1
      have hvv : vv = EnumS.subV cV_end.var := by simpa [h] using hembedV.2.1
      have hss : ss = Function.update S0 (.subV M_V.k₁) [V x w] := by simpa [h] using hrV_stk
      subst hl; subst hvv; subst hss; rfl
    have htV_bound : tV ≤ CV * (2 * x.length + w.length + 2) ^ DV := by
      have hpl : (Smale5.pairBits x w).length + 1 = 2 * x.length + w.length + 2 := by
        rw [pairBits_length]; omega
      rw [hpl] at htV_raw
      exact htV_le.trans htV_raw
    set tPrefix := (w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1) + 1 +
        (x.length + 1) + (x.length + 1) + 1 + tV
    have hPrefix : runN (enumProg M_B M_V) tPrefix ⟨some .buildW1, v, S0⟩ =
        ⟨some .checkV, EnumS.subV cV_end.var, Function.update S0 (.subV M_V.k₁) [V x w]⟩ := by
      have hs1 : runN (enumProg M_B M_V) (w.length + 1) ⟨some .buildW1, v, S0⟩ = ⟨some .buildW2, v1, S1⟩ := by
        have hw0 : (S0 .wStk).length = w.length := by simp [S0, loopStk]
        rw [← hw0, hv1, hS1]
      have hs2 : runN (enumProg M_B M_V) (w.length + 1) ⟨some .buildW2, v1, S1⟩ = ⟨some .buildX1, v2, S2⟩ := by
        have hw1 : (S1 .t1).length = w.length := by simp [S1]
        rw [← hw1, hv2, hS2]
      have hs3 : runN (enumProg M_B M_V) (x.length + 1) ⟨some .buildX1, v2, S2⟩ = ⟨some .buildX2, v3, S3⟩ := by
        have hx2 : (S2 .xStk).length = x.length := by simp [S2, S0, loopStk]
        rw [← hx2, hv3, hS3]
      have hs4 : runN (enumProg M_B M_V) (x.length + 1) ⟨some .buildX2, v3, S3⟩ = ⟨some .pushSep, v4, S4⟩ := by
        have hx3 : (S3 .t1).length = x.length := by simp [S3]
        rw [← hx3, hv4, hS4]
      have hs7 : runN (enumProg M_B M_V) (x.length + 1) ⟨some .buildU2, v6, S6⟩ = ⟨some .enterV, v7, S7⟩ := by
        have hx6 : (S6 .t1).length = x.length := by simp [S6]
        rw [← hx6, hv7, hS7]
      simp only [tPrefix]
      rw [runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1) + 1 + (x.length + 1) + (x.length + 1) + 1) tV,
        runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1) + 1 + (x.length + 1) + (x.length + 1)) 1,
        runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1) + 1 + (x.length + 1)) (x.length + 1),
        runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1) + 1) (x.length + 1),
        runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1) + (x.length + 1)) 1,
        runN_add _ ((w.length + 1) + (w.length + 1) + (x.length + 1)) (x.length + 1),
        runN_add _ ((w.length + 1) + (w.length + 1)) (x.length + 1),
        runN_add _ (w.length + 1) (w.length + 1),
        hs1, hs2, hs3, hs4, h5, hv6, hs7, h8]
      exact hrV_eq
    have hblen : b.length = Bfn x := List.length_replicate
    cases hVw : V x w with
    | true =>
      have hchk : runN (enumProg M_B M_V) 2
          ⟨some .checkV, EnumS.subV cV_end.var, Function.update S0 (.subV M_V.k₁) [true]⟩ =
          ⟨some .cleanX, .host (some true), Function.update S0 .outStk [true]⟩ := by
        rw [runN_step_some]
        simp only [enumProg, stepAux, Function.update_self, List.head?_cons, List.tail_cons,
          setOptHost, getBitHost, getOpt, Option.getD_some, ↓reduceIte]
        rw [runN_step_some, runN_zero]
        simp only [enumProg, stepAux, Function.update_self]
        congr 1
        funext k
        cases k with
        | outStk => simp [S0, loopStk]
        | subV j =>
          by_cases hj : j = M_V.k₁
          · subst hj; simp [S0, loopStk]
          · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₁ := fun h => hj (EnumK.subV.inj h)
            simp [Function.update_of_ne hne]
        | _ => simp
      obtain ⟨vEnd, hvEnd⟩ := clean_halt_runN M_B M_V x b w [true] (.host (some true))
      refine ⟨tPrefix + 2 + ((x.length + 1) + (b.length + 1) + (w.length + 1) + 1), vEnd,
        by simp only [tPrefix, hblen]; omega, ?_⟩
      simp only [↓reduceIte]
      rw [runN_add _ (tPrefix + 2) ((x.length + 1) + (b.length + 1) + (w.length + 1) + 1),
        runN_add _ tPrefix 2, hPrefix, hVw, hchk]
      exact hvEnd
    | false =>
      have hchk : runN (enumProg M_B M_V) 2
          ⟨some .checkV, EnumS.subV cV_end.var, Function.update S0 (.subV M_V.k₁) [false]⟩ =
          ⟨some .incScan, .host none, S0⟩ := by
        rw [runN_step_some]
        simp only [enumProg, stepAux, Function.update_self, List.head?_cons, List.tail_cons,
          setOptHost, getBitHost, getOpt, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
        rw [runN_step_some, runN_zero]
        simp only [enumProg, stepAux, drainStmt, Function.update_self, List.head?_nil,
          List.tail_nil, setOptHost, isSomeHost, getOpt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext k
        cases k with
        | subV j =>
          by_cases hj : j = M_V.k₁
          · subst hj; simp [S0, loopStk]
          · have hne : (EnumK.subV j : EnumK M_B.K M_V.K) ≠ .subV M_V.k₁ := fun h => hj (EnumK.subV.inj h)
            simp [Function.update_of_ne hne]
        | _ => simp
      obtain ⟨tInc, vInc, htInc, hInc⟩ := inc_to_cmpLoop M_B M_V w (.host none) S0
        (by simp [S0, loopStk]) (by simp [S0, loopStk])
      have hS_next : Function.update S0 .wStk (nextBits w) = loopStk M_B M_V x b (nextBits w) := by
        funext k; cases k <;> simp [S0, loopStk]
      obtain ⟨tCmp, vCmp, htCmp, hCmp⟩ := cmp_runN M_B M_V (nextBits w) b vInc
        (loopStk M_B M_V x b (nextBits w))
        (by simp [loopStk]) (by simp [loopStk]) (by simp [loopStk]) (by simp [loopStk])
      have hnw_len : (nextBits w).length ≤ w.length + 1 := nextBits_length_le w
      by_cases hle : (nextBits w).length ≤ Bfn x
      · refine ⟨tPrefix + 2 + tInc + tCmp, vCmp, by simp only [tPrefix]; omega, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hle]
        rw [runN_add _ (tPrefix + 2 + tInc) tCmp, runN_add _ (tPrefix + 2) tInc,
          runN_add _ tPrefix 2, hPrefix, hVw, hchk, hInc, hS_next, hCmp]
        simp [hblen, hle]
      · have hrej : runN (enumProg M_B M_V) 1
            ⟨some .rejectHalt, vCmp, loopStk M_B M_V x b (nextBits w)⟩ =
            ⟨some .cleanX, vCmp, Function.update (loopStk M_B M_V x b (nextBits w)) .outStk [false]⟩ := by
          rw [runN_step_some, runN_zero]
          simp [enumProg, stepAux, loopStk]
        obtain ⟨vEnd, hvEnd⟩ := clean_halt_runN M_B M_V x b (nextBits w) [false] vCmp
        refine ⟨tPrefix + 2 + tInc + tCmp + 1 +
            ((x.length + 1) + (b.length + 1) + ((nextBits w).length + 1) + 1), vEnd,
          by simp only [tPrefix, hblen]; omega, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hle]
        rw [runN_add _ (tPrefix + 2 + tInc + tCmp + 1)
            ((x.length + 1) + (b.length + 1) + ((nextBits w).length + 1) + 1),
          runN_add _ (tPrefix + 2 + tInc + tCmp) 1,
          runN_add _ (tPrefix + 2 + tInc) tCmp,
          runN_add _ (tPrefix + 2) tInc,
          runN_add _ tPrefix 2, hPrefix, hVw, hchk, hInc, hS_next, hCmp]
        simp only [hblen, hle, ↓reduceIte]
        rw [hrej, ← hblen]
        exact hvEnd
  -- 4. Induct over remaining ranks from `k` to `2^(Bfn x + 1) - 1`
  have hloop : ∀ (x : List Bool) (rem : ℕ) (k : ℕ) (v : EnumS M_B.σ M_V.σ),
      k + rem = 2 ^ (Bfn x + 1) - 1 →
      1 ≤ rem →
      let stepCap := 7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40
      let b := List.replicate (Bfn x) true
      ∃ (t : ℕ) (vEnd : EnumS M_B.σ M_V.σ),
        t ≤ rem * stepCap ∧
        runN (enumProg M_B M_V) t ⟨some .buildW1, v, loopStk M_B M_V x b (nextBits^[k] [])⟩ =
          ⟨none, vEnd, Function.update (fun _ => []) .outStk
            [(List.range rem).any (fun j => V x (nextBits^[k + j] []))]⟩ := by
    intro x rem
    induction rem with
    | zero => intro _ _ _ h1; omega
    | succ r ih =>
      intro k v hsum _
      dsimp only
      set w := nextBits^[k] []
      have hw_rank : bitsRank w = k := iterate_nextBits_rank k
      have hw_len : w.length ≤ Bfn x := by
        rw [length_le_iff_bitsRank_lt, hw_rank]
        have hpos : 1 ≤ 2 ^ (Bfn x + 1) := Nat.one_le_pow _ 2 (by decide)
        omega
      obtain ⟨t1, v1, ht1, hstep⟩ := hiter x w v
      have ht1_cap : t1 ≤ 7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40 := by
        have hpow : (2 * x.length + w.length + 2) ^ DV ≤ (2 * x.length + Bfn x + 2) ^ DV :=
          Nat.pow_le_pow_left (by omega) DV
        have hmul : CV * (2 * x.length + w.length + 2) ^ DV ≤
            CV * (2 * x.length + Bfn x + 2) ^ DV := Nat.mul_le_mul_left CV hpow
        omega
      have hrange_any : (List.range (r + 1)).any (fun j => V x (nextBits^[k + j] [])) =
          (V x w || (List.range r).any (fun j => V x (nextBits^[(k + 1) + j] []))) := by
        rw [List.range_succ_eq_map, List.any_cons, List.any_map]
        simp only [Nat.add_zero, Function.comp_def, w]
        congr 2
        funext j
        congr 2
        omega
      cases hVw : V x w with
      | true =>
        simp only [hVw, ↓reduceIte] at hstep
        refine ⟨t1, v1, ?_, ?_⟩
        · calc t1
              ≤ 1 * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) := by
                simpa using ht1_cap
            _ ≤ (r + 1) * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) :=
                Nat.mul_le_mul_right _ (by omega)
        · rw [hrange_any, hVw, Bool.true_or]
          exact hstep
      | false =>
        simp only [hVw, Bool.false_eq_true, ↓reduceIte] at hstep
        have hnext_eq : nextBits w = nextBits^[k + 1] [] := (Function.iterate_succ_apply' nextBits k []).symm
        cases r with
        | zero =>
          have hgt : ¬ (nextBits w).length ≤ Bfn x := by
            rw [length_le_iff_bitsRank_lt, bitsRank_nextBits, hw_rank]
            have hpos : 1 ≤ 2 ^ (Bfn x + 1) := Nat.one_le_pow _ 2 (by decide)
            omega
          simp only [hgt, ↓reduceIte] at hstep
          refine ⟨t1, v1, by simpa using ht1_cap, ?_⟩
          rw [hrange_any, hVw]
          simpa using hstep
        | succ r' =>
          have hle_next : (nextBits w).length ≤ Bfn x := by
            rw [length_le_iff_bitsRank_lt, bitsRank_nextBits, hw_rank]
            have hpos : 1 ≤ 2 ^ (Bfn x + 1) := Nat.one_le_pow _ 2 (by decide)
            omega
          simp only [hle_next, ↓reduceIte] at hstep
          obtain ⟨t2, v2, ht2, hrun2⟩ := ih (k + 1) v1 (by omega) (by omega)
          refine ⟨t1 + t2, v2, ?_, ?_⟩
          · calc t1 + t2
                ≤ (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) +
                    (r' + 1) * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) :=
                  Nat.add_le_add ht1_cap ht2
              _ = (r' + 1 + 1) * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) := by
                  ring
          · rw [runN_add, hstep, hnext_eq, hrun2, hrange_any, hVw, Bool.false_or]
  -- 5. Combine initialization (`initCopy1 → buildW1`) with `hloop`
  have htotal : ∀ x : List Bool,
      let stepCap := 7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40
      ∃ (t : ℕ) (vEnd : EnumS M_B.σ M_V.σ),
        t ≤ 2 * x.length + 2 * Bfn x + CB * (x.length + 1) ^ DB + 10 +
            2 ^ (Bfn x + 1) * stepCap ∧
        runN (enumProg M_B M_V) t (initCfg (enumMachine M_B M_V) x) =
          ⟨none, vEnd, Function.update (fun _ => []) .outStk [dec x]⟩ := by
    intro x
    dsimp only
    set S0 : EnumK M_B.K M_V.K → List Bool := Function.update (fun _ => []) .inStk x
    obtain ⟨v1, hv1⟩ := revMove_runN (enumProg M_B M_V) .inStk .t1 (fun h => by cases h) .initCopy1 .initCopy2
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (.host none) S0
    set S1 := Function.update (Function.update S0 .inStk []) .t1 x.reverse
    have hS1 : Function.update (Function.update S0 .inStk []) .t1 ((S0 .inStk).reverse ++ S0 .t1) = S1 := by
      simp [S1, S0, initCfg, enumMachine]
    obtain ⟨v2, hv2⟩ := revDup_runN (enumProg M_B M_V) .t1 .xStk (.subB M_B.k₀) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) .initCopy2 .enterB
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S1
    set S2 := Function.update (Function.update (fun _ : EnumK M_B.K M_V.K => ([] : List Bool)) .xStk x)
      (.subB M_B.k₀) x
    have hS2 : Function.update (Function.update (Function.update S1 .t1 []) .xStk ((S1 .t1).reverse ++ S1 .xStk))
        (.subB M_B.k₀) ((S1 .t1).reverse ++ S1 (.subB M_B.k₀)) = S2 := by
      funext k; cases k with
      | inStk => simp [S2, S1, S0, initCfg, enumMachine]
      | xStk => simp [S2, S1, S0, initCfg, enumMachine]
      | t1 => simp [S2, S1, S0, initCfg, enumMachine]
      | subB j =>
        by_cases hj : j = M_B.k₀
        · subst hj; simp [S2, S1, S0, initCfg, enumMachine]
        · have hne : (EnumK.subB j : EnumK M_B.K M_V.K) ≠ .subB M_B.k₀ := fun h => hj (EnumK.subB.inj h)
          simp [S2, S1, S0, initCfg, enumMachine, Function.update_of_ne hne]
      | _ => simp [S2, S1, S0, initCfg, enumMachine]
    have h3 : runN (enumProg M_B M_V) 1 ⟨some .enterB, v2, S2⟩ =
        ⟨some (.runB M_B.main), .subB M_B.initVar, S2⟩ := by
      rw [runN_step_some, runN_zero]; rfl
    obtain ⟨tB_raw, htB_raw, hB_none, hB_out, hB_clean_stk⟩ := hMB x
    obtain ⟨tB, htB_le, hB_exact⟩ := exists_haltsExact M_B.prog hB_none
    have hmatchB : ∀ k : M_B.K, S2 (.subB k) = (initCfg M_B x).stk k := by
      intro k
      by_cases hk : k = M_B.k₀
      · subst hk; simp [S2, initCfg]
      · have hne : (EnumK.subB k : EnumK M_B.K M_V.K) ≠ .subB M_B.k₀ := fun h => hk (EnumK.subB.inj h)
        simp [S2, initCfg, Function.update_of_ne hne, Function.update_of_ne hk]
    have hembedB := embed_runN M_B.prog (enumProg M_B M_V)
      EnumK.subB (fun _ _ h => EnumK.subB.inj h)
      EnumL.runB EnumS.subB (projB M_B.initVar) (fun _ => rfl)
      .moveB1 (fun _ => rfl) hB_exact S2 hmatchB
    set cB_end := runN M_B.prog tB_raw (initCfg M_B x)
    set rB := runN (enumProg M_B M_V) tB ⟨some (.runB M_B.main), .subB M_B.initVar, S2⟩
    set b := List.replicate (Bfn x) true
    set S3 := Function.update (Function.update (fun _ : EnumK M_B.K M_V.K => ([] : List Bool)) .xStk x)
      (.subB M_B.k₁) b
    have hrB_stk : rB.stk = S3 := by
      funext k
      cases k with
      | subB j =>
        rw [hembedB.2.2.1 j]
        by_cases hj : j = M_B.k₁
        · subst hj; simpa [S3, b, Bfn] using hB_out
        · have hne : (EnumK.subB j : EnumK M_B.K M_V.K) ≠ .subB M_B.k₁ := fun h => hj (EnumK.subB.inj h)
          rw [show S3 (.subB j) = [] by simp [S3, Function.update_of_ne hne]]
          exact hB_clean_stk j hj
      | xStk =>
        rw [hembedB.2.2.2 .xStk (fun _ h => by cases h)]
        simp [S2, S3]
      | inStk => rw [hembedB.2.2.2 .inStk (fun _ h => by cases h)]; simp [S2, S3]
      | outStk => rw [hembedB.2.2.2 .outStk (fun _ h => by cases h)]; simp [S2, S3]
      | bStk => rw [hembedB.2.2.2 .bStk (fun _ h => by cases h)]; simp [S2, S3]
      | wStk => rw [hembedB.2.2.2 .wStk (fun _ h => by cases h)]; simp [S2, S3]
      | t1 => rw [hembedB.2.2.2 .t1 (fun _ h => by cases h)]; simp [S2, S3]
      | t2 => rw [hembedB.2.2.2 .t2 (fun _ h => by cases h)]; simp [S2, S3]
      | subV j => rw [hembedB.2.2.2 (.subV j) (fun _ h => by cases h)]; simp [S2, S3]
    have hrB_eq : rB = ⟨some .moveB1, EnumS.subB cB_end.var, S3⟩ := by
      rcases h : rB with ⟨l, vv, ss⟩
      have hl : l = some .moveB1 := by simpa [h] using hembedB.1
      have hvv : vv = EnumS.subB cB_end.var := by simpa [h] using hembedB.2.1
      have hss : ss = S3 := by simpa [h] using hrB_stk
      subst hl; subst hvv; subst hss; rfl
    obtain ⟨v4, hv4⟩ := revMove_runN (enumProg M_B M_V) (.subB M_B.k₁) .t1 (fun h => by cases h) .moveB1 .moveB2
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (EnumS.subB cB_end.var) S3
    set S4 := Function.update (Function.update S3 (.subB M_B.k₁) []) .t1 b.reverse
    have hS4 : Function.update (Function.update S3 (.subB M_B.k₁) []) .t1 ((S3 (.subB M_B.k₁)).reverse ++ S3 .t1) = S4 := by
      simp [S4, S3]
    obtain ⟨v5, hv5⟩ := revMove_runN (enumProg M_B M_V) .t1 .bStk (fun h => by cases h) .moveB2 .buildW1
      setOptHost isSomeHost getBitHost
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v4 S4
    have hS5 : Function.update (Function.update S4 .t1 []) .bStk ((S4 .t1).reverse ++ S4 .bStk) =
        loopStk M_B M_V x b [] := by
      funext k; cases k with
      | xStk => simp [S4, S3, loopStk]
      | bStk => simp [S4, S3, loopStk]
      | t1 => simp [S4, S3, loopStk]
      | subB j =>
        by_cases hj : j = M_B.k₁
        · subst hj; simp [S4, S3, loopStk]
        · have hne : (EnumK.subB j : EnumK M_B.K M_V.K) ≠ .subB M_B.k₁ := fun h => hj (EnumK.subB.inj h)
          simp [S4, S3, loopStk, Function.update_of_ne hne]
      | _ => simp [S4, S3, loopStk]
    have hpow_ge : 2 ≤ 2 ^ (Bfn x + 1) := by
      have : 1 ≤ 2 ^ Bfn x := Nat.one_le_pow _ 2 (by decide)
      rw [pow_succ]; omega
    obtain ⟨tLoop, vEnd, htLoop, hrunLoop⟩ :=
      hloop x (2 ^ (Bfn x + 1) - 1) 0 v5 (by omega) (by omega)
    set tInit := (x.length + 1) + (x.length + 1) + 1 + tB + (b.length + 1) + (b.length + 1)
    refine ⟨tInit + tLoop, vEnd, ?_, ?_⟩
    · have htB' : tB ≤ CB * (x.length + 1) ^ DB := htB_le.trans htB_raw
      have hbl : b.length = Bfn x := List.length_replicate
      have hmul : (2 ^ (Bfn x + 1) - 1) * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) ≤
          2 ^ (Bfn x + 1) * (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      simp only [tInit, hbl]
      omega
    · change runN (enumProg M_B M_V) (tInit + tLoop) ⟨some .initCopy1, .host none, S0⟩ = _
      rw [runN_add]
      have hInit : runN (enumProg M_B M_V) tInit ⟨some .initCopy1, .host none, S0⟩ =
          ⟨some .buildW1, v5, loopStk M_B M_V x b []⟩ := by
        have hi1 : runN (enumProg M_B M_V) (x.length + 1) ⟨some .initCopy1, .host none, S0⟩ = ⟨some .initCopy2, v1, S1⟩ := by
          have hx0 : (S0 .inStk).length = x.length := by simp [S0]
          rw [← hx0, hv1, hS1]
        have hi2 : runN (enumProg M_B M_V) (x.length + 1) ⟨some .initCopy2, v1, S1⟩ = ⟨some .enterB, v2, S2⟩ := by
          have hx1 : (S1 .t1).length = x.length := by simp [S1]
          rw [← hx1, hv2, hS2]
        have hi4 : runN (enumProg M_B M_V) (b.length + 1) ⟨some .moveB1, EnumS.subB cB_end.var, S3⟩ = ⟨some .moveB2, v4, S4⟩ := by
          have hb3 : (S3 (.subB M_B.k₁)).length = b.length := by simp [S3]
          rw [← hb3, hv4, hS4]
        have hi5 : runN (enumProg M_B M_V) (b.length + 1) ⟨some .moveB2, v4, S4⟩ = ⟨some .buildW1, v5, loopStk M_B M_V x b []⟩ := by
          have hb4 : (S4 .t1).length = b.length := by simp [S4]
          rw [← hb4, hv5, hS5]
        simp only [tInit]
        rw [runN_add _ ((x.length + 1) + (x.length + 1) + 1 + tB + (b.length + 1)) (b.length + 1),
          runN_add _ ((x.length + 1) + (x.length + 1) + 1 + tB) (b.length + 1),
          runN_add _ ((x.length + 1) + (x.length + 1) + 1) tB,
          runN_add _ ((x.length + 1) + (x.length + 1)) 1,
          runN_add _ (x.length + 1) (x.length + 1),
          hi1, hi2, h3]
        change runN (enumProg M_B M_V) (b.length + 1) (runN (enumProg M_B M_V) (b.length + 1) rB) = _
        rw [hrB_eq, hi4, hi5]
      rw [hInit]
      simpa [dec] using hrunLoop
  -- 6. Bound total steps by `2 ^ (C_exp * (x.length + 1) ^ D_exp)` and convert to `Turing.TM2OutputsInTime`
  let Dw1 := max Dw 1
  let D_exp := max DB (max (Dw1 * DV) Dw1)
  let C_exp := CB + 14 * Cw + CV * (Cw + 2) ^ DV + 60
  refine ⟨toFiniteAlphabetMachine (enumMachine M_B M_V), C_exp, D_exp, dec, ?_, hdec_iff⟩
  intro x
  set n := x.length + 1
  have hn1 : 1 ≤ n := Nat.succ_pos _
  have hDw1_ge1 : 1 ≤ Dw1 := le_max_right _ _
  have hDw_le_Dw1 : Dw ≤ Dw1 := le_max_left _ _
  have hDw1_le_Dexp : Dw1 ≤ D_exp := (le_max_right _ _).trans (le_max_right _ _)
  have hDB_le_Dexp : DB ≤ D_exp := le_max_left _ _
  have hDw1DV_le_Dexp : Dw1 * DV ≤ D_exp := (le_max_left _ _).trans (le_max_right _ _)
  have hn_le_Dw1 : n ≤ n ^ Dw1 := by
    calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ Dw1 := Nat.pow_le_pow_right hn1 hDw1_ge1
  have hn_le_Dexp : n ≤ n ^ D_exp := hn_le_Dw1.trans (Nat.pow_le_pow_right hn1 hDw1_le_Dexp)
  have h1_le_Dexp : 1 ≤ n ^ D_exp := Nat.one_le_pow D_exp n hn1
  have hB_le_Dw1 : Bfn x ≤ Cw * n ^ Dw1 :=
    Nat.mul_le_mul_left Cw (Nat.pow_le_pow_right hn1 hDw_le_Dw1)
  have hB_le_Dexp : Bfn x ≤ Cw * n ^ D_exp :=
    hB_le_Dw1.trans (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_right hn1 hDw1_le_Dexp))
  have hVarg : 2 * x.length + Bfn x + 2 ≤ (Cw + 2) * n ^ Dw1 := by
    have h2n : 2 * x.length + 2 = 2 * n := by omega
    rw [show 2 * x.length + Bfn x + 2 = 2 * n + Bfn x by omega]
    calc 2 * n + Bfn x ≤ 2 * n ^ Dw1 + Cw * n ^ Dw1 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hn_le_Dw1) hB_le_Dw1
      _ = (Cw + 2) * n ^ Dw1 := by ring
  have hVpow : CV * (2 * x.length + Bfn x + 2) ^ DV ≤ CV * (Cw + 2) ^ DV * n ^ D_exp := by
    calc CV * (2 * x.length + Bfn x + 2) ^ DV
        ≤ CV * ((Cw + 2) * n ^ Dw1) ^ DV := Nat.mul_le_mul_left CV (Nat.pow_le_pow_left hVarg DV)
      _ = CV * ((Cw + 2) ^ DV * (n ^ Dw1) ^ DV) := by rw [Nat.mul_pow]
      _ = CV * (Cw + 2) ^ DV * n ^ (Dw1 * DV) := by rw [← pow_mul, Nat.mul_assoc]
      _ ≤ CV * (Cw + 2) ^ DV * n ^ D_exp :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hDw1DV_le_Dexp)
  have hDB_pow : CB * n ^ DB ≤ CB * n ^ D_exp :=
    Nat.mul_le_mul_left CB (Nat.pow_le_pow_right hn1 hDB_le_Dexp)
  obtain ⟨t, vEnd, ht, hrun⟩ := htotal x
  have hpoly_le : (2 * x.length + 2 * Bfn x + CB * n ^ DB + 10) +
      (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) ≤
      (CB + 13 * Cw + CV * (Cw + 2) ^ DV + 59) * n ^ D_exp := by
    have hx_le : x.length ≤ n ^ D_exp := (Nat.le_succ _).trans hn_le_Dexp
    have h50 : 50 ≤ 50 * n ^ D_exp := by nlinarith
    have h9x : 9 * x.length ≤ 9 * n ^ D_exp := Nat.mul_le_mul_left 9 hx_le
    have h13B : 13 * Bfn x ≤ 13 * Cw * n ^ D_exp := by
      calc 13 * Bfn x ≤ 13 * (Cw * n ^ D_exp) := Nat.mul_le_mul_left 13 hB_le_Dexp
        _ = 13 * Cw * n ^ D_exp := (Nat.mul_assoc _ _ _).symm
    have hsum :
        (2 * x.length + 2 * Bfn x + CB * n ^ DB + 10) +
          (7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40) =
        9 * x.length + 13 * Bfn x + CB * n ^ DB + CV * (2 * x.length + Bfn x + 2) ^ DV + 50 := by
      omega
    rw [hsum]
    have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h9x h13B) hDB_pow) hVpow) h50
    calc 9 * x.length + 13 * Bfn x + CB * n ^ DB + CV * (2 * x.length + Bfn x + 2) ^ DV + 50
        ≤ 9 * n ^ D_exp + 13 * Cw * n ^ D_exp + CB * n ^ D_exp +
            CV * (Cw + 2) ^ DV * n ^ D_exp + 50 * n ^ D_exp := hcomb
      _ = (CB + 13 * Cw + CV * (Cw + 2) ^ DV + 59) * n ^ D_exp := by ring
  have ht_exp : t ≤ 2 ^ (C_exp * n ^ D_exp) := by
    set A := 2 * x.length + 2 * Bfn x + CB * n ^ DB + 10
    set S := 7 * x.length + 11 * Bfn x + CV * (2 * x.length + Bfn x + 2) ^ DV + 40
    have h1 : t ≤ (A + S) * 2 ^ (Bfn x + 1) := by
      have hpow1 : 1 ≤ 2 ^ (Bfn x + 1) := Nat.one_le_pow _ 2 (by decide)
      have hA : A ≤ A * 2 ^ (Bfn x + 1) := Nat.le_mul_of_pos_right A hpow1
      have hmul : A + 2 ^ (Bfn x + 1) * S ≤ (A + S) * 2 ^ (Bfn x + 1) := by
        rw [Nat.add_mul, Nat.mul_comm S]
        exact Nat.add_le_add_right hA _
      exact ht.trans hmul
    have h2 : (A + S) * 2 ^ (Bfn x + 1) ≤ 2 ^ ((A + S) + (Bfn x + 1)) :=
      mul_two_pow_le_two_pow_add (A + S) (Bfn x + 1)
    have h3 : (A + S) + (Bfn x + 1) ≤ C_exp * n ^ D_exp := by
      have hsum : (A + S) + (Bfn x + 1) ≤
          (CB + 13 * Cw + CV * (Cw + 2) ^ DV + 59) * n ^ D_exp + (Cw * n ^ D_exp + 1 * n ^ D_exp) := by
        exact Nat.add_le_add hpoly_le (Nat.add_le_add hB_le_Dexp (by simpa using h1_le_Dexp))
      calc (A + S) + (Bfn x + 1)
          ≤ (CB + 13 * Cw + CV * (Cw + 2) ^ DV + 59) * n ^ D_exp + (Cw * n ^ D_exp + 1 * n ^ D_exp) := hsum
        _ = C_exp * n ^ D_exp := by simp only [C_exp]; ring
    exact h1.trans (h2.trans (Nat.pow_le_pow_right (by decide) h3))
  have hclean_run : Nonempty (Turing.TM2OutputsInTime (toFinTM2 (enumMachine M_B M_V)) x
      (some [dec x]) (2 ^ (C_exp * n ^ D_exp))) :=
    clean_halt_to_tm2OutputsInTime (enumMachine M_B M_V) x [dec x] t (2 ^ (C_exp * n ^ D_exp))
      ht_exp
      (by change (runN (enumProg M_B M_V) t (initCfg (enumMachine M_B M_V) x)).l = none; rw [hrun])
      (by change (runN (enumProg M_B M_V) t (initCfg (enumMachine M_B M_V) x)).stk .outStk = [dec x]; rw [hrun]; simp)
      (by intro k hk; change (runN (enumProg M_B M_V) t (initCfg (enumMachine M_B M_V) x)).stk k = []; rw [hrun]; simp [enumMachine] at hk; simp [Function.update_of_ne hk])
  simpa [Smale5.MachineDecidesInTime, toFiniteAlphabetMachine, Equiv.refl, n] using hclean_run

end Smale5.Machine
