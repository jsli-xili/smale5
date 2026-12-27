import Smale5.Machine.PolyEvalBitPoly

/-! # Checking dense polynomial encodings

The syntax check parses a degree and a triangular coefficient list. Its Boolean result
is computed by a polynomial-time bitstring function.
-/

set_option autoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. 9-state DFA scanning `encodeIntList` tokens -/

/-- States of the left-to-right DFA validating canonical `encodeIntBits` streams:
- `0` (`START`): expecting sign bit of next integer (accepting state)
- `1` (`SIGN_POS`): saw `+` sign (`false`)
- `2` (`SIGN_NEG`): saw `-` sign (`true`)
- `3` (`DIG_ANY`): saw `false` of a digit pair, expecting digit bit
- `4` (`AFTER_ZERO`): last digit was `0`, cannot terminate yet
- `5` (`AFTER_ONE`): last digit was `1`, may terminate or continue
- `6` (`TERM_ZERO`): saw first `true` of terminator for `0`
- `7` (`TERM_NZ`): saw first `true` of terminator for nonzero integer
- `8` (`DEAD`): malformed stream -/
def dfaStepState (st : ℕ) (b : Bool) : ℕ :=
  match st, b with
  | 0, false => 1
  | 0, true => 2
  | 1, false => 3
  | 1, true => 6
  | 2, false => 3
  | 2, true => 8
  | 3, false => 4
  | 3, true => 5
  | 4, false => 3
  | 4, true => 8
  | 5, false => 3
  | 5, true => 7
  | 6, true => 0
  | 6, false => 8
  | 7, true => 0
  | 7, false => 8
  | _, _ => 8

/-- Token bit emitted by the DFA when completing an integer token (in state `6` or `7` on `true`). -/
def dfaStepEmit (st : ℕ) (b : Bool) : Option Bool :=
  match st, b with
  | 6, true => some false
  | 7, true => some true
  | _, _ => none

/-- Run the DFA over a bit list from state `st` and token-flag accumulator `toks` (stored in reverse). -/
def dfaRun (st : ℕ) (toks : List Bool) : List Bool → ℕ × List Bool
  | [] => (st, toks)
  | b :: rest =>
      let st' := dfaStepState st b
      let toks' := match dfaStepEmit st b with
        | some flag => flag :: toks
        | none => toks
      dfaRun st' toks' rest

theorem dfaRun_append (st : ℕ) (toks xs ys : List Bool) :
    dfaRun st toks (xs ++ ys) =
      let r := dfaRun st toks xs
      dfaRun r.1 r.2 ys := by
  induction xs generalizing st toks with
  | nil => rfl
  | cons b tl ih => exact ih _ _

/-- Bit-encoded state (4 bits, LSB-first) prepended to `toks`. -/
def encDfaState (st : ℕ) : List Bool :=
  [decide (st % 2 = 1), decide ((st / 2) % 2 = 1),
   decide ((st / 4) % 2 = 1), decide ((st / 8) % 2 = 1)]

def decDfaState : List Bool → ℕ
  | b0 :: b1 :: b2 :: b3 :: _ =>
      (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
      4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0)
  | _ => 8

theorem decDfaState_encDfaState (st : ℕ) (h : st < 16) (rest : List Bool) :
    decDfaState (encDfaState st ++ rest) = st := by
  have : st = 0 ∨ st = 1 ∨ st = 2 ∨ st = 3 ∨ st = 4 ∨ st = 5 ∨ st = 6 ∨ st = 7 ∨
         st = 8 ∨ st = 9 ∨ st = 10 ∨ st = 11 ∨ st = 12 ∨ st = 13 ∨ st = 14 ∨ st = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Single DFA step on the bit-encoded `(state4 ++ toks)` representation. -/
def dfaBitStep (b : Bool) (acc : List Bool) : List Bool :=
  let st := decDfaState acc
  let toks := acc.drop 4
  let st' := dfaStepState st b
  let toks' := match dfaStepEmit st b with
    | some flag => flag :: toks
    | none => toks
  encDfaState st' ++ toks'

private theorem dfaBitStep_bitPoly (b : Bool) :
    BitPoly (fun v : Fin 1 → List Bool => dfaBitStep b (v 0)) := by
  have hdrop4 : BitPoly (fun v : Fin 1 → List Bool => (v 0).drop 4) := by
    have h1 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail) := BitPoly.tail (BitPoly.proj 0)
    have h2 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail.tail) := BitPoly.tail h1
    have h3 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail.tail.tail) := BitPoly.tail h2
    have h4 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail.tail.tail.tail) := BitPoly.tail h3
    refine h4.of_eq fun v => ?_
    cases hv : v 0 with
    | nil => rfl
    | cons a0 r0 => cases r0 with
      | nil => rfl
      | cons a1 r1 => cases r1 with
        | nil => rfl
        | cons a2 r2 => cases r2 with
          | nil => rfl
          | cons a3 r3 => rfl
  have hleaf : ∀ st : ℕ, BitPoly (fun v : Fin 1 → List Bool =>
      encDfaState (dfaStepState st b) ++
        match dfaStepEmit st b with
        | some flag => flag :: (v 0).drop 4
        | none => (v 0).drop 4) := by
    intro st
    cases he : dfaStepEmit st b with
    | none => exact BitPoly.append (BitPoly.const _) hdrop4
    | some flag => exact BitPoly.append (BitPoly.const _) (BitPoly.cons flag hdrop4)
  have hdead := hleaf 8
  have ht1 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail) := BitPoly.tail (BitPoly.proj 0)
  have ht2 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail.tail) := BitPoly.tail ht1
  have ht3 : BitPoly (fun v : Fin 1 → List Bool => (v 0).tail.tail.tail) := BitPoly.tail ht2
  let mkB3 (b0 b1 b2 : Bool) : BitPoly (fun v : Fin 1 → List Bool =>
      match (v 0).tail.tail.tail with
      | [] => encDfaState (dfaStepState 8 b) ++ (match dfaStepEmit 8 b with | some f => f :: (v 0).drop 4 | none => (v 0).drop 4)
      | false :: _ =>
          let st := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0)
          encDfaState (dfaStepState st b) ++ (match dfaStepEmit st b with | some f => f :: (v 0).drop 4 | none => (v 0).drop 4)
      | true :: _ =>
          let st := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) + 8
          encDfaState (dfaStepState st b) ++ (match dfaStepEmit st b with | some f => f :: (v 0).drop 4 | none => (v 0).drop 4)) :=
    BitPoly.cond ht3 hdead (hleaf _) (hleaf _)
  let mkB2 (b0 b1 : Bool) := BitPoly.cond ht2 hdead (mkB3 b0 b1 false) (mkB3 b0 b1 true)
  let mkB1 (b0 : Bool) := BitPoly.cond ht1 hdead (mkB2 b0 false) (mkB2 b0 true)
  let top := BitPoly.cond (BitPoly.proj 0) hdead (mkB1 false) (mkB1 true)
  refine top.of_eq fun v => ?_
  unfold dfaBitStep decDfaState
  cases hv : v 0 with
  | nil => rfl
  | cons a0 r0 => cases r0 with
    | nil => cases a0 <;> rfl
    | cons a1 r1 => cases r1 with
      | nil => cases a0 <;> cases a1 <;> rfl
      | cons a2 r2 => cases r2 with
        | nil => cases a0 <;> cases a1 <;> cases a2 <;> rfl
        | cons a3 r3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

/-- Run the DFA over `xs` (by recursing on `reverseBits xs` so bits are processed left-to-right). -/
def dfaRunBitsAux : List Bool → List Bool
  | [] => encDfaState 0
  | b :: rest => dfaBitStep b (dfaRunBitsAux rest)

theorem dfaRunBitsAux_eq (xs : List Bool) :
    dfaRunBitsAux xs.reverse =
      let r := dfaRun 0 [] xs
      encDfaState r.1 ++ r.2 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton pref b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [dfaRunBitsAux, ih, dfaRun_append]
    unfold dfaBitStep
    have hlt : ∀ (s : ℕ) (t l : List Bool), s < 16 → (dfaRun s t l).1 < 16 := by
      intro s t l
      induction l generalizing s t with
      | nil => intro hs; exact hs
      | cons c cl ihl =>
        intro hs
        apply ihl
        cases c <;> (unfold dfaStepState; split <;> omega)
    have hst : (dfaRun 0 [] pref).1 < 16 := hlt 0 [] pref (by omega)
    rw [decDfaState_encDfaState _ hst]
    have hdrop : (encDfaState (dfaRun 0 [] pref).1 ++ (dfaRun 0 [] pref).2).drop 4 = (dfaRun 0 [] pref).2 := by
      simp [encDfaState]
    rw [hdrop]
    rfl

theorem dfaRunBitsAux_length (xs : List Bool) :
    (dfaRunBitsAux xs).length ≤ xs.length + 4 := by
  induction xs with
  | nil => simp [dfaRunBitsAux, encDfaState]
  | cons b tl ih =>
    simp only [dfaRunBitsAux, dfaBitStep, List.length_append, encDfaState, List.length_cons,
      List.length_nil, List.length_drop]
    cases dfaStepEmit (decDfaState (dfaRunBitsAux tl)) b <;> simp <;> omega

theorem dfaRunBitsAux_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => dfaRunBitsAux (f v)) := by
  let base : (Fin 0 → List Bool) → List Bool := fun _ => encDfaState 0
  let step0 : (Fin 2 → List Bool) → List Bool := fun v => dfaBitStep false (v 1)
  let step1 : (Fin 2 → List Bool) → List Bool := fun v => dfaBitStep true (v 1)
  have hrec : ∀ xs (v : Fin 0 → List Bool), recBits base step0 step1 xs v = dfaRunBitsAux xs := by
    intro xs v
    induction xs with
    | nil => rfl
    | cons b tl ih => cases b <;> simp [recBits, step0, step1, dfaRunBitsAux, ih]
  have hs0 : BitPoly step0 :=
    (BitPoly.comp1 (dfaBitStep_bitPoly false) (BitPoly.proj 1)).of_eq fun _ => rfl
  have hs1 : BitPoly step1 :=
    (BitPoly.comp1 (dfaBitStep_bitPoly true) (BitPoly.proj 1)).of_eq fun _ => rfl
  have h1 : BitPoly (fun v : Fin 1 → List Bool => dfaRunBitsAux (v 0)) := by
    have hmem : BitPoly (fun v : Fin 1 → List Bool => recBits base step0 step1 (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 5 1 (BitPoly.const (encDfaState 0)) hs0 hs1
      intro clock v
      rw [hrec]
      have hlen := dfaRunBitsAux_length clock
      simp only [pow_one]
      omega
    exact hmem.of_eq fun v => hrec (v 0) (Fin.tail v)
  exact (BitPoly.comp1 h1 hf).of_eq fun _ => rfl

def dfaRunBits (xs : List Bool) : List Bool :=
  dfaRunBitsAux xs.reverse

theorem dfaRunBits_eq (xs : List Bool) :
    dfaRunBits xs = encDfaState (dfaRun 0 [] xs).1 ++ (dfaRun 0 [] xs).2 := by
  exact dfaRunBitsAux_eq xs

theorem dfaRunBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => dfaRunBits (f v)) :=
  dfaRunBitsAux_bitPoly (BitPoly.reverse hf)

/-! ### 2. Soundness and Completeness of the DFA with respect to `decodeIntList` -/

private theorem dfaRun_dead (toks xs : List Bool) :
    (dfaRun 8 toks xs).1 = 8 := by
  induction xs generalizing toks with
  | nil => rfl
  | cons b tl ih =>
    simp only [dfaRun, dfaStepState, dfaStepEmit]
    exact ih toks

private theorem decodeNatBits_eq_encodeNatBits :
    ∀ (xs : List Bool) (n : ℕ) (rem : List Bool),
      Smale5.decodeNatBits xs = some (n, rem) →
      xs = Smale5.encodeNatBits n ++ rem := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    intro n rem hdec
    cases xs with
    | nil => simp [Smale5.decodeNatBits] at hdec
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [Smale5.decodeNatBits] at hdec
      | cons b2 r2 =>
        cases b1 with
        | true =>
          cases b2 with
          | false => simp [Smale5.decodeNatBits] at hdec
          | true =>
            simp only [Smale5.decodeNatBits, Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl⟩
            simp [Smale5.encodeNatBits]
        | false =>
          simp only [Smale5.decodeNatBits] at hdec
          cases hsub : Smale5.decodeNatBits r2 with
          | none => rw [hsub] at hdec; simp at hdec
          | some qr =>
            rcases qr with ⟨q, rem'⟩
            rw [hsub] at hdec
            dsimp only at hdec
            by_cases hbad : q = 0 ∧ b2 = false
            · rw [if_pos hbad] at hdec; cases hdec
            rw [if_neg hbad] at hdec
            simp only [Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl⟩
            have hlt : r2.length < m := by simp at hlen; omega
            have hr2 := ih r2.length hlt r2 rfl q rem' hsub
            have hnz : 2 * q + (if b2 then 1 else 0) ≠ 0 := by
              cases b2 <;> simp at hbad ⊢ <;> omega
            have hdiv : (2 * q + (if b2 then 1 else 0)) / 2 = q := by
              cases b2 <;> simp <;> omega
            have hmod : decide ((2 * q + (if b2 then 1 else 0)) % 2 = 1) = b2 := by
              cases b2 <;> simp
            conv_rhs => unfold Smale5.encodeNatBits
            rw [dif_neg hnz, hdiv, hmod]
            simp only [List.cons_append, List.nil_append, hr2]

private theorem decodeIntBits_eq_encodeIntBits (xs : List Bool) (a : ℤ) (rem : List Bool)
    (hdec : Smale5.decodeIntBits xs = some (a, rem)) :
    xs = Smale5.encodeIntBits a ++ rem := by
  cases xs with
  | nil => simp [Smale5.decodeIntBits] at hdec
  | cons neg rest =>
    simp only [Smale5.decodeIntBits] at hdec
    cases hsub : Smale5.decodeNatBits rest with
    | none => rw [hsub] at hdec; simp at hdec
    | some nr =>
      rcases nr with ⟨n, rem'⟩
      rw [hsub] at hdec
      dsimp only at hdec
      by_cases hbad : neg = true ∧ n = 0
      · rw [if_pos hbad] at hdec; cases hdec
      rw [if_neg hbad] at hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      have hrest := decodeNatBits_eq_encodeNatBits rest n rem' hsub
      unfold Smale5.encodeIntBits
      cases neg with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
        have hnn : ¬ ((n : ℤ) < 0) := by omega
        simp [hnn, hrest]
      | true =>
        have hn0 : n ≠ 0 := by intro h0; exact hbad ⟨rfl, h0⟩
        simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
        have hlt : -(n : ℤ) < 0 := by omega
        rw [decide_eq_true_eq.mpr hlt, hrest]; rfl

private theorem dfaRun_encodeNatBits_nz (n : ℕ) (hn : n ≠ 0) :
    ∀ (st : ℕ), (st = 1 ∨ st = 2 ∨ st = 4 ∨ st = 5) →
      ∀ (toks : List Bool), dfaRun st toks (Smale5.encodeNatBits n) = (0, true :: toks) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro st hst toks
    unfold Smale5.encodeNatBits
    rw [dif_neg hn]
    have hstep : dfaStepState st false = 3 ∧ dfaStepEmit st false = none := by
      rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
    simp only [List.cons_append, List.nil_append, dfaRun, hstep.1, hstep.2]
    by_cases hq : n / 2 = 0
    · have hn1 : n = 1 := by omega
      subst hn1
      have h0 : Smale5.encodeNatBits (1 / 2) = [true, true] := by simp [Smale5.encodeNatBits]
      rw [h0]
      change dfaRun (dfaStepState 3 true) _ [true, true] = (0, true :: toks)
      rfl
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      cases hb : decide (n % 2 = 1) with
      | false => exact ih (n / 2) hlt hq 4 (Or.inr (Or.inr (Or.inl rfl))) toks
      | true => exact ih (n / 2) hlt hq 5 (Or.inr (Or.inr (Or.inr rfl))) toks

private theorem dfaRun_encodeIntBits (a : ℤ) (toks : List Bool) :
    dfaRun 0 toks (Smale5.encodeIntBits a) = (0, decide (a ≠ 0) :: toks) := by
  unfold Smale5.encodeIntBits
  by_cases ha : a = 0
  · subst ha; simp [Smale5.encodeNatBits, dfaRun, dfaStepState, dfaStepEmit]
  · have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
    simp only [decide_eq_true_eq.mpr ha]
    cases hneg : decide (a < 0) with
    | false => exact dfaRun_encodeNatBits_nz a.natAbs hna 1 (Or.inl rfl) toks
    | true => exact dfaRun_encodeNatBits_nz a.natAbs hna 2 (Or.inr (Or.inl rfl)) toks

theorem dfaRun_of_decodeIntList (k : ℕ) (xs : List Bool) (cs : List ℤ)
    (hdec : Smale5.decodeIntList k xs = some (cs, [])) :
    dfaRun 0 [] xs = (0, (cs.map (fun c => decide (c ≠ 0))).reverse) ∧ cs.length = k := by
  have hgen : ∀ (k : ℕ) (xs : List Bool) (cs : List ℤ) (toks : List Bool),
      Smale5.decodeIntList k xs = some (cs, []) →
      dfaRun 0 toks xs = (0, (cs.map (fun c => decide (c ≠ 0))).reverse ++ toks) ∧ cs.length = k := by
    intro k
    induction k with
    | zero =>
      intro xs cs toks h
      simp only [Smale5.decodeIntList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [dfaRun]
    | succ k ih =>
      intro xs cs toks h
      simp only [Smale5.decodeIntList] at h
      cases h1 : Smale5.decodeIntBits xs with
      | none => rw [h1] at h; simp at h
      | some ar =>
        rcases ar with ⟨a, rem1⟩
        rw [h1] at h
        dsimp only at h
        cases h2 : Smale5.decodeIntList k rem1 with
        | none => rw [h2] at h; simp at h
        | some cr =>
          rcases cr with ⟨tl, rem2⟩
          rw [h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hxs := decodeIntBits_eq_encodeIntBits xs a rem1 h1
          rw [hxs, dfaRun_append, dfaRun_encodeIntBits]
          obtain ⟨hd, hlen⟩ := ih rem1 tl (decide (a ≠ 0) :: toks) h2
          refine ⟨?_, by simp [hlen]⟩
          rw [hd]
          simp [List.append_assoc]
  simpa using hgen k xs cs [] hdec

/-- Backward direction from state `3` (`DIG_ANY`) after seeing the opening `false` of a digit pair. -/
private theorem decodeNatBits_of_dfaRun_3 :
    ∀ (xs : List Bool) (toks : List Bool),
      (dfaRun 3 toks xs).1 = 0 →
      ∃ (n : ℕ) (rem : List Bool),
        n ≠ 0 ∧ rem.length < xs.length ∧
        Smale5.decodeNatBits (false :: xs) = some (n, rem) ∧
        dfaRun 3 toks xs = dfaRun 0 (true :: toks) rem := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    intro toks h0
    cases xs with
    | nil => simp [dfaRun] at h0
    | cons b r1 =>
      cases r1 with
      | nil => cases b <;> simp [dfaRun, dfaStepState] at h0
      | cons c r2 =>
        cases c with
        | true =>
          cases b with
          | false =>
            have hdead : (dfaRun 8 toks r2).1 = 8 := dfaRun_dead toks r2
            simp only [dfaRun, dfaStepState, dfaStepEmit] at h0
            omega
          | true =>
            cases r2 with
            | nil => change (dfaRun 7 toks []).1 = 0 at h0; simp [dfaRun] at h0
            | cons d r3 =>
              cases d with
              | false =>
                have hdead : (dfaRun 8 toks r3).1 = 8 := dfaRun_dead toks r3
                simp only [dfaRun, dfaStepState, dfaStepEmit] at h0
                omega
              | true =>
                refine ⟨1, r3, by omega, (by simp [← hlen]; omega), ?_, ?_⟩
                · change Smale5.decodeNatBits (false :: true :: true :: true :: r3) = some (1, r3)
                  simp [Smale5.decodeNatBits]
                · simp [dfaRun, dfaStepState, dfaStepEmit]
        | false =>
          have hstep : dfaRun 3 toks (b :: false :: r2) = dfaRun 3 toks r2 := by
            cases b <;> rfl
          rw [hstep] at h0 ⊢
          have hlt : r2.length < m := by simp at hlen; omega
          obtain ⟨q, rem, hqnz, hremlt, hdecq, hrunq⟩ := ih r2.length hlt r2 rfl toks h0
          refine ⟨2 * q + (if b then 1 else 0), rem, by omega, (by omega), ?_, hrunq⟩
          have hnbad : ¬ (q = 0 ∧ b = false) := by intro ⟨hq0, _⟩; exact hqnz hq0
          have : Smale5.decodeNatBits (false :: b :: false :: r2) =
              match Smale5.decodeNatBits (false :: r2) with
              | some (q, rem) => if q = 0 ∧ b = false then none else some (2 * q + (if b then 1 else 0), rem)
              | none => none := rfl
          rw [this, hdecq]
          simp [hnbad]

/-- Backward direction: if `dfaRun 0 [] xs = (0, toks)`, then `xs` decodes cleanly via
`decodeIntList toks.length xs = some (cs, [])` with matching nonzero flags. -/
theorem decodeIntList_of_dfaRun (xs toks : List Bool)
    (h : dfaRun 0 [] xs = (0, toks)) :
    ∃ cs : List ℤ,
      cs.length = toks.length ∧
      Smale5.decodeIntList toks.length xs = some (cs, []) ∧
      toks = (cs.map (fun c => decide (c ≠ 0))).reverse := by
  have hgen : ∀ (n : ℕ) (xs acc toks : List Bool), xs.length ≤ n →
      dfaRun 0 acc xs = (0, toks) →
      ∃ cs : List ℤ,
        Smale5.decodeIntList cs.length xs = some (cs, []) ∧
        toks = (cs.map (fun c => decide (c ≠ 0))).reverse ++ acc := by
    intro n
    induction n with
    | zero =>
      intro xs acc toks hle hrun
      cases xs with
      | nil =>
        simp only [dfaRun, Prod.mk.injEq] at hrun
        exact ⟨[], by simp [Smale5.decodeIntList], hrun.2.symm⟩
      | cons _ _ => simp at hle
    | succ n ih =>
      intro xs acc toks hle hrun
      cases xs with
      | nil =>
        simp only [dfaRun, Prod.mk.injEq] at hrun
        exact ⟨[], by simp [Smale5.decodeIntList], hrun.2.symm⟩
      | cons s r1 =>
        cases r1 with
        | nil => cases s <;> simp [dfaRun, dfaStepState] at hrun
        | cons b1 r2 =>
          cases b1 with
          | true =>
            cases s with
            | true =>
              have hdead := dfaRun_dead acc r2
              have hst : (dfaRun 0 acc (true :: true :: r2)).1 = 0 := by rw [hrun]
              simp only [dfaRun, dfaStepState, dfaStepEmit] at hst
              omega
            | false =>
              cases r2 with
              | nil => simp [dfaRun, dfaStepState] at hrun
              | cons b2 r3 =>
                cases b2 with
                | false =>
                  have hdead := dfaRun_dead acc r3
                  have hst : (dfaRun 0 acc (false :: true :: false :: r3)).1 = 0 := by rw [hrun]
                  simp only [dfaRun, dfaStepState, dfaStepEmit] at hst
                  omega
                | true =>
                  have hrun' : dfaRun 0 (false :: acc) r3 = (0, toks) := hrun
                  obtain ⟨tl, hdec, htoks⟩ := ih r3 (false :: acc) toks (by simp at hle; omega) hrun'
                  refine ⟨0 :: tl, ?_, ?_⟩
                  · simp [Smale5.decodeIntList, Smale5.decodeIntBits, Smale5.decodeNatBits, hdec]
                  · simpa [List.append_assoc] using htoks
          | false =>
            have hstep : dfaRun 0 acc (s :: false :: r2) = dfaRun 3 acc r2 := by
              cases s <;> rfl
            rw [hstep] at hrun
            have h0 : (dfaRun 3 acc r2).1 = 0 := by rw [hrun]
            obtain ⟨q, rem, hqnz, hremlt, hdecq, hrunq⟩ := decodeNatBits_of_dfaRun_3 r2 acc h0
            rw [hrunq] at hrun
            obtain ⟨tl, hdec, htoks⟩ := ih rem (true :: acc) toks (by simp at hle; omega) hrun
            let a : ℤ := if s then -(q : ℤ) else (q : ℤ)
            have ha_nz : a ≠ 0 := by
              cases s <;> simp [a] <;> omega
            refine ⟨a :: tl, ?_, ?_⟩
            · simp only [List.length_cons, Smale5.decodeIntList, Smale5.decodeIntBits, hdecq]
              have hnbad : ¬ (s = true ∧ q = 0) := by intro ⟨_, hq0⟩; exact hqnz hq0
              simp [hnbad, a, hdec]
            · rw [htoks]; simp [ha_nz, List.append_assoc]
  obtain ⟨cs, hdec, htoks⟩ := hgen xs.length xs [] toks le_rfl h
  have hlen : cs.length = toks.length := by
    rw [htoks]; simp
  refine ⟨cs, hlen, ?_, by simpa using htoks⟩
  rwa [← hlen]

/-! ### 3. `isValidDenseBits`: `BitPoly` syntax checker for `decodeDense` -/

/-- Check if `x` is a valid canonical dense encoding of degree `d = dU.length`. -/
def isValidDenseAtDeg (x dU : List Bool) : List Bool :=
  let dPref := encodeNatBitsFromLSB (encodeNatUnary dU)
  let prefOk := boolAnd (unaryLe dPref x) (bitsEq (x.take dPref.length) dPref)
  let rem1 := x.drop dPref.length
  let dfaOut := dfaRunBits rem1
  let stateOk := bitsEq (dfaOut.take 4) (encDfaState 0)
  let toksRev := dfaOut.drop 4
  let numCoeffsU := unaryChoose2 (true :: true :: dU)
  let lenOk := unaryEq toksRev numCoeffsU
  -- Since `toksRev` is in reverse order, the top row (last `d + 1` coefficients) is the first `d + 1` bits.
  let topNonzero :=
    boolOr (unaryEq dU [])
      (boolNot (unaryEq (countTrue (toksRev.take (true :: dU).length)) []))
  boolAnd prefOk (boolAnd stateOk (boolAnd lenOk topNonzero))

/-- Deterministic `BitPoly` syntax checker for `(Smale5.decodeDense x).isSome`. -/
def isValidDenseBits (x : List Bool) : List Bool :=
  existsRange (fun dU => isValidDenseAtDeg x dU) (true :: x)

theorem isValidDenseAtDeg_bitPoly :
    BitPoly (fun v : Fin 2 → List Bool => isValidDenseAtDeg (v 0) (v 1)) := by
  unfold isValidDenseAtDeg
  have hdPref : BitPoly (fun v : Fin 2 → List Bool => encodeNatBitsFromLSB (encodeNatUnary (v 1))) :=
    encodeNatBitsFromLSB_bitPoly (BitPoly.encodeNatUnary (BitPoly.proj 1))
  have hprefOk : BitPoly (fun v : Fin 2 → List Bool =>
      boolAnd (unaryLe (encodeNatBitsFromLSB (encodeNatUnary (v 1))) (v 0))
        (bitsEq ((v 0).take (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)
          (encodeNatBitsFromLSB (encodeNatUnary (v 1))))) :=
    BitPoly.boolAnd (BitPoly.unaryLe hdPref (BitPoly.proj 0))
      (bitsEq_bitPoly (BitPoly.take hdPref (BitPoly.proj 0)) hdPref)
  have hrem1 : BitPoly (fun v : Fin 2 → List Bool =>
      (v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length) :=
    BitPoly.drop hdPref (BitPoly.proj 0)
  have hdfa : BitPoly (fun v : Fin 2 → List Bool =>
      dfaRunBits ((v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)) :=
    dfaRunBits_bitPoly hrem1
  have hstOk : BitPoly (fun v : Fin 2 → List Bool =>
      bitsEq ((dfaRunBits ((v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)).take 4)
        (encDfaState 0)) :=
    bitsEq_bitPoly ((BitPoly.take (BitPoly.const [true, true, true, true]) hdfa).of_eq fun _ => rfl)
      (BitPoly.const (encDfaState 0))
  have htoks : BitPoly (fun v : Fin 2 → List Bool =>
      (dfaRunBits ((v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)).drop 4) :=
    (BitPoly.drop (BitPoly.const [true, true, true, true]) hdfa).of_eq fun _ => rfl
  have hnumC : BitPoly (fun v : Fin 2 → List Bool => unaryChoose2 (true :: true :: v 1)) :=
    BitPoly.unaryChoose2 (BitPoly.cons true (BitPoly.cons true (BitPoly.proj 1)))
  have hlenOk : BitPoly (fun v : Fin 2 → List Bool =>
      unaryEq ((dfaRunBits ((v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)).drop 4)
        (unaryChoose2 (true :: true :: v 1))) :=
    BitPoly.unaryEq htoks hnumC
  have htop : BitPoly (fun v : Fin 2 → List Bool =>
      boolOr (unaryEq (v 1) [])
        (boolNot (unaryEq (countTrue (((dfaRunBits ((v 0).drop (encodeNatBitsFromLSB (encodeNatUnary (v 1))).length)).drop 4).take (true :: v 1).length)) []))) :=
    BitPoly.boolOr (BitPoly.unaryEq (BitPoly.proj 1) (BitPoly.const []))
      (BitPoly.boolNot (BitPoly.unaryEq
        (countTrue_bitPoly (BitPoly.take (BitPoly.cons true (BitPoly.proj 1)) htoks))
        (BitPoly.const [])))
  exact BitPoly.boolAnd hprefOk (BitPoly.boolAnd hstOk (BitPoly.boolAnd hlenOk htop))

theorem isValidDenseBits_bitPoly {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => isValidDenseBits (f v)) := by
  have h1 : BitPoly (fun v : Fin 1 → List Bool => isValidDenseBits (v 0)) := by
    unfold isValidDenseBits
    have hsw : BitPoly (fun v : Fin 2 → List Bool => isValidDenseAtDeg (v 1) (v 0)) := by
      have hg : ∀ i : Fin 2, BitPoly (fun v : Fin 2 → List Bool => ![v 1, v 0] i) := fun i => by
        fin_cases i
        · exact BitPoly.proj 1
        · exact BitPoly.proj 0
      exact (BitPoly.comp isValidDenseAtDeg_bitPoly hg).of_eq fun _ => rfl
    exact (existsRange_bitPoly hsw (BitPoly.cons true (BitPoly.proj 0))).of_eq fun _ => rfl
  exact (BitPoly.comp1 h1 hf).of_eq fun _ => rfl

private theorem triCoords_length_eq (d : ℕ) :
    (Smale5.triCoords d).length = (d + 1) * (d + 2) / 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold Smale5.triCoords at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    have : (d + 1) * (d + 2) / 2 + (d + 2) = (d + 2) * (d + 3) / 2 := by
      have h1 : (d + 1) * (d + 2) + 2 * (d + 2) = (d + 2) * (d + 3) := by ring
      omega
    exact this

private theorem polyFromPairs_totalDegree_eq_iff (d : ℕ) (cs : List ℤ)
    (hlen : cs.length = (Smale5.triCoords d).length) :
    (Smale5.polyFromPairs ((Smale5.triCoords d).zip cs)).totalDegree = d ↔
      (d = 0 ∨ ∃ c ∈ cs.drop (d * (d + 1) / 2), c ≠ 0) := by
  set coords := Smale5.triCoords d
  set f := Smale5.polyFromPairs (coords.zip cs)
  have hnodup : coords.Nodup := by
    unfold coords Smale5.triCoords
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => (List.nodup_range).map (fun a b hab => (Prod.mk.inj hab).1), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    intro p hp1 hp2
    simp only [List.mem_map, List.mem_range] at hp1 hp2
    rcases hp1 with ⟨a1, ha1, rfl⟩
    rcases hp2 with ⟨a2, ha2, hpair⟩
    have h1 : a2 = a1 := (Prod.mk.inj hpair).1
    have h2 : j - a2 = i - a1 := (Prod.mk.inj hpair).2
    omega
  have hcoeff_at : ∀ idx (hidx : idx < coords.length),
      f.coeff (Smale5.monomialExp coords[idx].1 coords[idx].2) = cs[idx]'(by omega) := by
    -- Prove generally for any nodup list of pairs `ps`
    have hgen : ∀ (ps : List ((ℕ × ℕ) × ℤ)), (ps.map Prod.fst).Nodup →
        ∀ (p : (ℕ × ℕ) × ℤ), p ∈ ps →
          (Smale5.polyFromPairs ps).coeff (Smale5.monomialExp p.1.1 p.1.2) = p.2 := by
      intro ps
      induction ps with
      | nil => intro _ _ hp; simp at hp
      | cons hd tl ih =>
        intro hnd p hp
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp hp with heq | hmem
        · subst heq
          have htl0 : (Smale5.polyFromPairs tl).coeff (Smale5.monomialExp p.1.1 p.1.2) = 0 := by
            have hzero : ∀ (qs : List ((ℕ × ℕ) × ℤ)) (q : ℕ × ℕ),
                q ∉ qs.map Prod.fst →
                (Smale5.polyFromPairs qs).coeff (Smale5.monomialExp q.1 q.2) = 0 := by
              intro qs q hq
              induction qs with
              | nil => simp [Smale5.polyFromPairs]
              | cons r rs ihr =>
                simp only [List.map_cons, List.mem_cons, not_or] at hq
                have hne : Smale5.monomialExp r.1.1 r.1.2 ≠ Smale5.monomialExp q.1 q.2 := by
                  intro heq2
                  apply hq.1
                  have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq2
                  have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq2
                  simp [Smale5.monomialExp] at h0 h1
                  ext <;> omega
                change (MvPolynomial.monomial (Smale5.monomialExp r.1.1 r.1.2) r.2 + Smale5.polyFromPairs rs).coeff (Smale5.monomialExp q.1 q.2) = 0
                rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ihr hq.2, if_neg hne, add_zero]
            exact hzero tl p.1 hnd.1
          change (MvPolynomial.monomial (Smale5.monomialExp p.1.1 p.1.2) p.2 + Smale5.polyFromPairs tl).coeff (Smale5.monomialExp p.1.1 p.1.2) = p.2
          rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, htl0, if_pos rfl, add_zero]
        · have hne : Smale5.monomialExp hd.1.1 hd.1.2 ≠ Smale5.monomialExp p.1.1 p.1.2 := by
            intro heq
            have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
            have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
            simp [Smale5.monomialExp] at h0 h1
            have hp_eq : hd.1 = p.1 := by ext <;> omega
            rw [hp_eq] at hnd
            exact hnd.1 (List.mem_map.mpr ⟨p, hmem, rfl⟩)
          change (MvPolynomial.monomial (Smale5.monomialExp hd.1.1 hd.1.2) hd.2 + Smale5.polyFromPairs tl).coeff (Smale5.monomialExp p.1.1 p.1.2) = p.2
          rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, if_neg hne, zero_add]
          exact ih hnd.2 p hmem
    intro idx hidx
    have hmap : ((coords.zip cs).map Prod.fst) = coords := by
      rw [List.map_fst_zip (by omega)]
    have hmem : (coords[idx], cs[idx]'(by omega)) ∈ coords.zip cs := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [hlen, hidx], ?_⟩
      simp
    exact hgen (coords.zip cs) (by rw [hmap]; exact hnodup) _ hmem
  have hle_d : f.totalDegree ≤ d := by
    have hgen : ∀ (ps : List ((ℕ × ℕ) × ℤ)), (∀ p ∈ ps, p.1.1 + p.1.2 ≤ d) →
        (Smale5.polyFromPairs ps).totalDegree ≤ d := by
      intro ps
      induction ps with
      | nil => intro _; simp [Smale5.polyFromPairs]
      | cons hd tl ih =>
        intro hp
        simp only [Smale5.polyFromPairs, List.foldr_cons]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        simp [Smale5.monomialExp]
        exact hp hd (List.mem_cons_self ..)
    refine hgen (coords.zip cs) fun p hp => ?_
    have hmem : p.1 ∈ Smale5.triCoords d := (List.of_mem_zip hp).1
    unfold Smale5.triCoords at hmem
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
    obtain ⟨k, hk, i, hi, hpair⟩ := hmem
    have h1 : p.1.1 = i := by rw [← hpair]
    have h2 : p.1.2 = k - i := by rw [← hpair]
    omega
  constructor
  · intro hdeg
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · right
      have hne0 : f ≠ 0 := by
        intro hf0; rw [hf0, MvPolynomial.totalDegree_zero] at hdeg; omega
      have hsup : ∃ e ∈ f.support, e 0 + e 1 = d := by
        have htd : f.totalDegree = f.support.sup (fun s => s.sum fun _ e => e) := rfl
        have hnonempty : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hne0
        obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup f.support hnonempty (fun s => s.sum fun _ e => e)
        refine ⟨e, he, ?_⟩
        rw [← htd, hdeg] at hmax
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hmax
        omega
      obtain ⟨e, he, hsum⟩ := hsup
      have he_mem : (e 0, e 1) ∈ coords := by
        unfold coords Smale5.triCoords
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨d, Nat.lt_succ_self d, e 0, by omega, by ext <;> simp <;> omega⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp he_mem
      have hidx_ge : d * (d + 1) / 2 ≤ idx := by
        -- The first `d * (d + 1) / 2` elements of `triCoords d` are `triCoords (d - 1)`,
        -- all of which have `i + j ≤ d - 1`.
        have hsplit : Smale5.triCoords d = Smale5.triCoords (d - 1) ++
            (List.range (d + 1)).map (fun i => (i, d - i)) := by
          unfold Smale5.triCoords
          have hds : d + 1 = (d - 1 + 1) + 1 := by omega
          conv_lhs => rw [hds, List.range_succ, List.flatMap_append]
          simp [show d - 1 + 1 = d by omega]
        by_contra hlt
        have hlt' : idx < (Smale5.triCoords (d - 1)).length := by
          rw [triCoords_length_eq]
          have h1 : d - 1 + 1 = d := by omega
          have h2 : d - 1 + 2 = d + 1 := by omega
          rw [h1, h2]
          omega
        have hmem_prev : coords[idx] ∈ Smale5.triCoords (d - 1) := by
          have : coords[idx] = (Smale5.triCoords (d - 1))[idx]'hlt' := by
            simp only [coords, hsplit, List.getElem_append_left hlt']
          rw [this]
          exact List.getElem_mem hlt'
        rw [hget] at hmem_prev
        unfold Smale5.triCoords at hmem_prev
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem_prev
        obtain ⟨k, hk, i, hi, hpair⟩ := hmem_prev
        have h1 : e 0 = i := (Prod.mk.inj hpair).1.symm
        have h2 : e 1 = k - i := (Prod.mk.inj hpair).2.symm
        omega
      refine ⟨cs[idx]'(by omega), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        refine ⟨idx - d * (d + 1) / 2, by simp; omega, ?_⟩
        simp [show d * (d + 1) / 2 + (idx - d * (d + 1) / 2) = idx by omega]
      · have hce := hcoeff_at idx hidx
        have hexp : Smale5.monomialExp coords[idx].1 coords[idx].2 = e := by
          rw [hget]
          ext k; fin_cases k <;> simp [Smale5.monomialExp]
        rw [hexp] at hce
        rw [← hce]
        exact MvPolynomial.mem_support_iff.mp he
  · rintro (rfl | ⟨c, hc, hcnz⟩)
    · omega
    · obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hc
      simp only [List.length_drop, List.getElem_drop] at hj hget
      set idx := d * (d + 1) / 2 + j
      have hidx : idx < coords.length := by omega
      have hsum_idx : coords[idx].1 + coords[idx].2 = d := by
        by_cases hd0 : d = 0
        · subst hd0
          have hidx0 : idx = 0 := by simp [coords, Smale5.triCoords] at hidx; omega
          simp [hidx0, coords, Smale5.triCoords]
        · have hsplit : Smale5.triCoords d = Smale5.triCoords (d - 1) ++
              (List.range (d + 1)).map (fun i => (i, d - i)) := by
            unfold Smale5.triCoords
            have hds : d + 1 = (d - 1 + 1) + 1 := by omega
            conv_lhs => rw [hds, List.range_succ, List.flatMap_append]
            simp [show d - 1 + 1 = d by omega]
          have hprev_len : (Smale5.triCoords (d - 1)).length = d * (d + 1) / 2 := by
            rw [triCoords_length_eq]
            have h1 : d - 1 + 1 = d := by omega
            have h2 : d - 1 + 2 = d + 1 := by omega
            rw [h1, h2]
          have hge : (Smale5.triCoords (d - 1)).length ≤ idx := by omega
          have h1 : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 2) / 2 := by
            have : d * (d + 1) + 2 * (d + 1) = (d + 1) * (d + 2) := by ring
            omega
          have hlen_d : coords.length = (d + 1) * (d + 2) / 2 := triCoords_length_eq d
          have hval : coords[idx] = ((List.range (d + 1)).map (fun i => (i, d - i)))[idx - (Smale5.triCoords (d - 1)).length]'(by
              simp; omega) := by
            simp only [coords, hsplit, List.getElem_append_right hge]
          rw [hval]
          simp only [List.getElem_map, List.getElem_range]
          omega
      have hcoeff_nz : f.coeff (Smale5.monomialExp coords[idx].1 coords[idx].2) ≠ 0 := by
        rw [hcoeff_at idx hidx, hget]
        exact hcnz
      have hge_d : d ≤ f.totalDegree := by
        have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_nz)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
        simp [Smale5.monomialExp] at h1
        omega
      omega

private theorem isBitTrue_boolAnd_split (a b : List Bool)
    (h : isBitTrue (boolAnd a b) = true) :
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

private theorem isBitTrue_boolOr_split (a b : List Bool)
    (h : isBitTrue (boolOr a b) = true) :
    isBitTrue a = true ∨ isBitTrue b = true := by
  cases a with
  | nil =>
    right
    cases b with
    | nil => simp [boolOr, isBitTrue] at h
    | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢
  | cons x _ =>
    cases x with
    | true => left; rfl
    | false =>
      right
      cases b with
      | nil => simp [boolOr, isBitTrue] at h
      | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢

private theorem value_encodeNatUnary (u : List Bool) :
    Binary.value (encodeNatUnary u) = u.length := by
  induction u with
  | nil => simp [encodeNatUnary, Binary.value]
  | cons _ tl ih =>
    simp only [encodeNatUnary, List.length_cons]
    have hsucc : ∀ ds : List Bool, Binary.value (binSucc ds) = Binary.value ds + 1 := by
      intro ds; induction ds with
      | nil => simp [binSucc, Binary.value]
      | cons b bs ihb => cases b <;> simp [binSucc, Binary.value, ihb] <;> omega
    rw [hsucc, ih]

theorem isValidDenseBits_iff (x : List Bool) :
    isBitTrue (isValidDenseBits x) = true ↔ (Smale5.decodeDense x).isSome = true := by
  unfold isValidDenseBits
  have hdep : ∀ u v : List Bool, u.length = v.length →
      isBitTrue (isValidDenseAtDeg x u) = isBitTrue (isValidDenseAtDeg x v) := by
    intro u v huv
    unfold isValidDenseAtDeg
    have henc : encodeNatUnary u = encodeNatUnary v := by
      have : ∀ (a b : List Bool), a.length = b.length → encodeNatUnary a = encodeNatUnary b := by
        intro a b hab
        rw [encodeNatUnary_eq, encodeNatUnary_eq, hab]
      exact this u v huv
    have hch : (unaryChoose2 (true :: true :: u)).length = (unaryChoose2 (true :: true :: v)).length := by
      simp [unaryChoose2_length, huv]
    rw [henc]
    have hlen_eq : unaryEq ((dfaRunBits (x.drop (encodeNatBitsFromLSB (encodeNatUnary v)).length)).drop 4)
        (unaryChoose2 (true :: true :: u)) =
      unaryEq ((dfaRunBits (x.drop (encodeNatBitsFromLSB (encodeNatUnary v)).length)).drop 4)
        (unaryChoose2 (true :: true :: v)) := by
      rw [unaryEq_eq, unaryEq_eq, hch]
    have hu0 : unaryEq u [] = unaryEq v [] := by rw [unaryEq_eq, unaryEq_eq, huv]
    dsimp only
    rw [hlen_eq, hu0]
    simp only [List.length_cons, huv]
  rw [existsRange_eq _ _ hdep]
  split_ifs with hex
  · simp only [isBitTrue, true_iff]
    obtain ⟨d, hdlt, hok⟩ := hex
    unfold isValidDenseAtDeg at hok
    rw [encodeNatBitsFromLSB_eq, value_encodeNatUnary, List.length_replicate] at hok
    obtain ⟨hpref, hr1⟩ := isBitTrue_boolAnd_split _ _ hok
    obtain ⟨hst, hr2⟩ := isBitTrue_boolAnd_split _ _ hr1
    obtain ⟨hlen, htop⟩ := isBitTrue_boolAnd_split _ _ hr2
    obtain ⟨hle, heqp⟩ := isBitTrue_boolAnd_split _ _ hpref
    rw [unaryLe_eq] at hle
    rw [bitsEq_eq] at heqp
    have hx_split : x = Smale5.encodeNatBits d ++ x.drop (Smale5.encodeNatBits d).length := by
      have htake_eq : x.take (Smale5.encodeNatBits d).length = Smale5.encodeNatBits d := by
        by_contra hne
        rw [if_neg hne] at heqp
        simp [isBitTrue] at heqp
      conv_lhs => rw [← List.take_append_drop (Smale5.encodeNatBits d).length x, htake_eq]
    set rem1 := x.drop (Smale5.encodeNatBits d).length
    rw [dfaRunBits_eq] at hst hlen htop
    have hst0 : (dfaRun 0 [] rem1).1 = 0 := by
      have htk : (encDfaState (dfaRun 0 [] rem1).1 ++ (dfaRun 0 [] rem1).2).take 4 =
          encDfaState (dfaRun 0 [] rem1).1 := by
        simp [encDfaState]
      rw [htk, bitsEq_eq] at hst
      have heq_st : encDfaState (dfaRun 0 [] rem1).1 = encDfaState 0 := by
        by_contra hne; rw [if_neg hne] at hst; simp [isBitTrue] at hst
      have hlt16 : ∀ (s : ℕ) (t l : List Bool), s < 16 → (dfaRun s t l).1 < 16 := by
        intro s t l
        induction l generalizing s t with
        | nil => intro hs; exact hs
        | cons c cl ihl => intro hs; apply ihl; cases c <;> (unfold dfaStepState; split <;> omega)
      have h1 := decDfaState_encDfaState (dfaRun 0 [] rem1).1 (hlt16 0 [] rem1 (by omega)) []
      rw [heq_st] at h1
      simpa [decDfaState, encDfaState] using h1.symm
    have hdrop4 : (encDfaState (dfaRun 0 [] rem1).1 ++ (dfaRun 0 [] rem1).2).drop 4 = (dfaRun 0 [] rem1).2 := by
      simp [encDfaState]
    rw [hdrop4] at hlen htop
    have hdfa_eq : dfaRun 0 [] rem1 = (0, (dfaRun 0 [] rem1).2) := Prod.ext hst0 rfl
    obtain ⟨cs, hcslen, hdecList, htoks_eq⟩ := decodeIntList_of_dfaRun rem1 (dfaRun 0 [] rem1).2 hdfa_eq
    have hlen_eq : (dfaRun 0 [] rem1).2.length = (d + 1) * (d + 2) / 2 := by
      rw [unaryEq_eq] at hlen
      have heq : (dfaRun 0 [] rem1).2.length = (unaryChoose2 (true :: true :: List.replicate d true)).length := by
        by_contra hne; rw [if_neg hne] at hlen; simp [isBitTrue] at hlen
      rw [heq, unaryChoose2_length]
      simp
      have : (d + 2) * (d + 1) = (d + 1) * (d + 2) := Nat.mul_comm _ _
      rw [this]
    have hcoords_len : (Smale5.triCoords d).length = (d + 1) * (d + 2) / 2 := triCoords_length_eq d
    unfold Smale5.decodeDense
    rw [hx_split, Smale5.decodeNatBits_encodeNatBits]
    dsimp only
    rw [hcoords_len, ← hlen_eq, hdecList]
    have hdeg : (Smale5.polyFromPairs ((Smale5.triCoords d).zip cs)).totalDegree = d := by
      rw [polyFromPairs_totalDegree_eq_iff d cs (by omega)]
      rcases isBitTrue_boolOr_split _ _ htop with hd0 | hnz
      · left
        rw [unaryEq_eq] at hd0
        by_contra hne
        rw [if_neg (by simp; omega)] at hd0
        simp [isBitTrue] at hd0
      · right
        rw [unaryEq_eq] at hnz
        have hcnt_pos : (countTrue ((dfaRun 0 [] rem1).2.take (true :: List.replicate d true).length)).length ≠ 0 := by
          intro h0
          have hlen0 : (countTrue ((dfaRun 0 [] rem1).2.take (true :: List.replicate d true).length)).length = ([] : List Bool).length := h0
          rw [if_pos hlen0] at hnz
          simp [boolNot, isBitTrue] at hnz
        rw [countTrue_length] at hcnt_pos
        have hex_true : true ∈ (dfaRun 0 [] rem1).2.take (d + 1) := by
          simp only [List.length_cons, List.length_replicate] at hcnt_pos
          exact List.count_pos_iff.mp (Nat.pos_of_ne_zero hcnt_pos)
        rw [htoks_eq] at hex_true
        -- First `d + 1` elements of `L.reverse` are the reverse of the last `d + 1` elements of `L`.
        have hmem_drop : true ∈ (cs.map (fun c => decide (c ≠ 0))).drop (d * (d + 1) / 2) := by
          have h1 : (cs.map (fun c => decide (c ≠ 0))).length = d * (d + 1) / 2 + (d + 1) := by
            have hmul : d * (d + 1) + 2 * (d + 1) = (d + 1) * (d + 2) := by ring
            simp; omega
          have hrev_take : ∀ (L : List Bool) (a b : ℕ), L.length = a + b →
              (L.reverse).take b = (L.drop a).reverse := by
            intro L a b hL
            have hsp : L = L.take a ++ L.drop a := (List.take_append_drop a L).symm
            conv_lhs => rw [hsp, List.reverse_append]
            rw [List.take_append_of_le_length (by simp; omega)]
            have : (L.drop a).reverse.length = b := by simp; omega
            rw [← this, List.take_length]
          rw [hrev_take _ (d * (d + 1) / 2) (d + 1) h1] at hex_true
          exact List.mem_reverse.mp hex_true
        rw [← List.map_drop] at hmem_drop
        obtain ⟨c, hc, hcnz⟩ := List.mem_map.mp hmem_drop
        exact ⟨c, hc, by simpa using hcnz⟩
    simp [hdeg]
  · simp only [isBitTrue, false_iff, Bool.not_eq_true]
    cases hdec : Smale5.decodeDense x with
    | none => rfl
    | some f =>
      exfalso
      apply hex
      unfold Smale5.decodeDense at hdec
      cases hnat : Smale5.decodeNatBits x with
      | none => rw [hnat] at hdec; simp at hdec
      | some dr =>
        rcases dr with ⟨d, rem1⟩
        rw [hnat] at hdec
        dsimp only at hdec
        cases hlist : Smale5.decodeIntList (Smale5.triCoords d).length rem1 with
        | none => rw [hlist] at hdec; simp at hdec
        | some cr =>
          rcases cr with ⟨cs, rem2⟩
          rw [hlist] at hdec
          cases rem2 with
          | cons _ _ => simp at hdec
          | nil =>
            dsimp only at hdec
            split_ifs at hdec with hdeg
            have hx_eq := decodeNatBits_eq_encodeNatBits x d rem1 hnat
            obtain ⟨hdfa, hcs_len⟩ := dfaRun_of_decodeIntList (Smale5.triCoords d).length rem1 cs hlist
            have hd_le : d ≤ x.length := by
              -- Every int in `cs` takes at least 3 bits, and `cs.length = (d+1)*(d+2)/2 ≥ d + 1`
              have hrem1_ge : cs.length ≤ rem1.length := by
                have hgen : ∀ k l (ys : List ℤ), Smale5.decodeIntList k l = some (ys, []) → ys.length ≤ l.length := by
                  intro k
                  induction k with
                  | zero => intro l ys h; simp [Smale5.decodeIntList] at h; rcases h with ⟨rfl, rfl⟩; simp
                  | succ k ih =>
                    intro l ys h
                    simp only [Smale5.decodeIntList] at h
                    cases h1 : Smale5.decodeIntBits l with
                    | none => rw [h1] at h; simp at h
                    | some ar =>
                      rcases ar with ⟨a, r1⟩; rw [h1] at h; dsimp only at h
                      cases h2 : Smale5.decodeIntList k r1 with
                      | none => rw [h2] at h; simp at h
                      | some br =>
                        rcases br with ⟨tl, r2⟩; rw [h2] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have hl := decodeIntBits_eq_encodeIntBits l a r1 h1
                        have hih := ih r1 tl h2
                        rw [hl, List.length_append]
                        have hpos : 1 ≤ (Smale5.encodeIntBits a).length := by simp [Smale5.encodeIntBits]
                        simp; omega
                exact hgen _ _ _ hlist
              have hcl := triCoords_length_eq d
              have hge_d : d ≤ (d + 1) * (d + 2) / 2 := by
                have : 2 * d ≤ (d + 1) * (d + 2) := by nlinarith
                omega
              have hxlen : x.length = (Smale5.encodeNatBits d).length + rem1.length := by
                rw [hx_eq, List.length_append]
              omega
            refine ⟨d, by simp; omega, ?_⟩
            unfold isValidDenseAtDeg
            rw [encodeNatBitsFromLSB_eq, value_encodeNatUnary, List.length_replicate]
            have hdrop_eq : x.drop (Smale5.encodeNatBits d).length = rem1 := by
              simp [hx_eq]
            have htake_eq : x.take (Smale5.encodeNatBits d).length = Smale5.encodeNatBits d := by
              simp [hx_eq]
            have hle_pref : (Smale5.encodeNatBits d).length ≤ x.length := by
              rw [hx_eq, List.length_append]; omega
            dsimp only
            rw [hdrop_eq, htake_eq, dfaRunBits_eq, hdfa]
            have hdrop4 : (encDfaState 0 ++ (cs.map (fun c => decide (c ≠ 0))).reverse).drop 4 =
                (cs.map (fun c => decide (c ≠ 0))).reverse := by
              simp [encDfaState]
            have htk4 : (encDfaState 0 ++ (cs.map (fun c => decide (c ≠ 0))).reverse).take 4 =
                encDfaState 0 := by
              simp [encDfaState]
            rw [hdrop4, htk4]
            have hlen_ok : (cs.map (fun c => decide (c ≠ 0))).reverse.length =
                (unaryChoose2 (true :: true :: List.replicate d true)).length := by
              rw [unaryChoose2_length]
              simp [hcs_len, triCoords_length_eq]
              have : (d + 2) * (d + 1) = (d + 1) * (d + 2) := Nat.mul_comm _ _
              rw [this]
            have htop_ok : isBitTrue (boolOr (unaryEq (List.replicate d true) [])
                (boolNot (unaryEq (countTrue (((cs.map (fun c => decide (c ≠ 0))).reverse).take (true :: List.replicate d true).length)) []))) = true := by
              rcases (polyFromPairs_totalDegree_eq_iff d cs hcs_len).mp hdeg with rfl | ⟨c, hc, hcnz⟩
              · simp [unaryEq_eq, boolOr, isBitTrue]
              · have h1 : (cs.map (fun c => decide (c ≠ 0))).length = d * (d + 1) / 2 + (d + 1) := by
                  have hmul : d * (d + 1) + 2 * (d + 1) = (d + 1) * (d + 2) := by ring
                  simp [hcs_len, triCoords_length_eq]; omega
                have hrev_take : ((cs.map (fun c => decide (c ≠ 0))).reverse).take (d + 1) =
                    ((cs.map (fun c => decide (c ≠ 0))).drop (d * (d + 1) / 2)).reverse := by
                  have hsp : cs.map (fun c => decide (c ≠ 0)) =
                      (cs.map (fun c => decide (c ≠ 0))).take (d * (d + 1) / 2) ++
                      (cs.map (fun c => decide (c ≠ 0))).drop (d * (d + 1) / 2) :=
                    (List.take_append_drop _ _).symm
                  have hlen_drop : ((cs.map (fun c => decide (c ≠ 0))).drop (d * (d + 1) / 2)).reverse.length = d + 1 := by
                    simp only [List.length_reverse, List.length_drop, h1]; omega
                  conv_lhs => rw [hsp, List.reverse_append]
                  rw [List.take_append_of_le_length (by omega)]
                  exact List.take_of_length_le (by omega)
                have hmem_t : true ∈ ((cs.map (fun c => decide (c ≠ 0))).reverse).take (d + 1) := by
                  rw [hrev_take, List.mem_reverse, ← List.map_drop]
                  exact List.mem_map.mpr ⟨c, hc, decide_eq_true_eq.mpr hcnz⟩
                have hcnt_pos : 0 < (countTrue (((cs.map (fun c => decide (c ≠ 0))).reverse).take (true :: List.replicate d true).length)).length := by
                  rw [countTrue_length]
                  simp only [List.length_cons, List.length_replicate]
                  exact List.count_pos_iff.mpr hmem_t
                rw [unaryEq_eq, unaryEq_eq]
                have hne0 : (countTrue (((cs.map (fun c => decide (c ≠ 0))).reverse).take (true :: List.replicate d true).length)).length ≠ ([] : List Bool).length := by rw [List.length_nil]; omega
                rw [if_neg hne0]
                split_ifs <;> simp [boolNot, boolOr, isBitTrue]
            rw [unaryLe_eq, bitsEq_eq, bitsEq_eq, unaryEq_eq]
            simp only [hle_pref, ↓reduceIte, hlen_ok]
            cases htop_v : boolOr (unaryEq (List.replicate d true) [])
                (boolNot (unaryEq (countTrue (((cs.map (fun c => decide (c ≠ 0))).reverse).take (true :: List.replicate d true).length)) [])) with
            | nil => rw [htop_v] at htop_ok; simp [isBitTrue] at htop_ok
            | cons b bs =>
              cases b with
              | false => rw [htop_v] at htop_ok; simp [isBitTrue] at htop_ok
              | true => simp [boolAnd, isBitTrue]

end Smale5.Machine
