import Smale5.Machine.FinTM2Bridge
import Smale5.Machine.ExpTimeClosure
import Smale5.Machine.PointAffineVerifier
import Smale5.Machine.PellVerifier
import Smale5.Machine.DenseSyntaxBitPoly

/-! # Bitstring verifiers and their machine bounds

The verifier constructions give finite-alphabet machines. Soundness and completeness
transfer the certificate length bounds to the corresponding complexity classes.
-/

set_option autoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Universal `unpairBits` bridge into `BitPoly` -/

private theorem leadingTrues_le_length (bs : List Bool) :
    (leadingTrues bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [leadingTrues]
  | cons b tl ih =>
    cases b <;> simp [leadingTrues] <;> omega

private theorem stripUnaryPrefix_of_leadingTrues (bs : List Bool) :
    (leadingTrues bs).length < bs.length →
      stripUnaryPrefix bs = some ((leadingTrues bs).length, bs.drop ((leadingTrues bs).length + 1)) := by
  induction bs with
  | nil => simp [leadingTrues]
  | cons b tl ih =>
    cases b with
    | false =>
      intro _
      simp [leadingTrues, stripUnaryPrefix]
    | true =>
      intro hlt
      simp only [leadingTrues, List.length_cons] at hlt ⊢
      have htl : (leadingTrues tl).length < tl.length := by omega
      simp [stripUnaryPrefix, ih htl]

private theorem stripUnaryPrefix_eq_none_of_leadingTrues (bs : List Bool) :
    (leadingTrues bs).length = bs.length →
      stripUnaryPrefix bs = none := by
  induction bs with
  | nil => intro _; rfl
  | cons b tl ih =>
    cases b with
    | false => simp [leadingTrues]
    | true =>
      intro heq
      simp only [leadingTrues, List.length_cons] at heq
      simp [stripUnaryPrefix, ih (by omega)]

/-- `unpairBits bs` succeeds iff `2 * (leadingTrues bs).length + 1 ≤ bs.length`, in which case
it returns `some (unpackFst bs, unpackSnd bs)`. -/
theorem unpairBits_eq_ite_unpack (bs : List Bool) :
    unpairBits bs =
      if 2 * (leadingTrues bs).length + 1 ≤ bs.length then
        some (unpackFst bs, unpackSnd bs)
      else none := by
  unfold unpairBits unpackFst unpackSnd
  have hle := leadingTrues_le_length bs
  by_cases hlt : (leadingTrues bs).length < bs.length
  · rw [stripUnaryPrefix_of_leadingTrues bs hlt]
    dsimp only
    have hcond : ((leadingTrues bs).length ≤ (bs.drop ((leadingTrues bs).length + 1)).length) ↔
        (2 * (leadingTrues bs).length + 1 ≤ bs.length) := by
      simp only [List.length_drop]
      omega
    by_cases h : 2 * (leadingTrues bs).length + 1 ≤ bs.length
    · rw [if_pos (hcond.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]
  · have heq : (leadingTrues bs).length = bs.length := by omega
    rw [stripUnaryPrefix_eq_none_of_leadingTrues bs heq, if_neg (by omega)]

/-- Normalize any `BitPoly` bitstring predicate to `[isBitTrue (f v)]` in `BitPoly`. -/
theorem BitPoly.asBoolBit {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => [isBitTrue (f v)]) := by
  have hbr : BitPoly (fun v =>
      match f v with
      | [] => [false]
      | false :: _ => [false]
      | true :: _ => [true]) :=
    BitPoly.cond hf (BitPoly.const [false]) (BitPoly.const [false]) (BitPoly.const [true])
  refine hbr.of_eq fun v => ?_
  cases h : f v with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Universal bridge: any 2-argument `BitPoly` raw verifier `rawV x w` yields a 1-argument
`BitPoly` verifier on `unpairBits (v 0)` returning `[isBitTrue (rawV x w)]` or `[false]`. -/
theorem bitPoly_unpair_verifier
    (rawV : List Bool → List Bool → List Bool)
    (hraw : BitPoly (fun v : Fin 2 → List Bool => rawV (v 0) (v 1))) :
    BitPoly (fun v : Fin 1 → List Bool =>
      match unpairBits (v 0) with
      | some (x, w) => [isBitTrue (rawV x w)]
      | none => [false]) := by
  have hvalid : BitPoly (fun v : Fin 1 → List Bool =>
      unaryLe (true :: (leadingTrues (v 0) ++ leadingTrues (v 0))) (v 0)) := by
    refine BitPoly.unaryLe ?_ (BitPoly.proj 0)
    exact BitPoly.cons true (BitPoly.append (BitPoly.leadingTrues (BitPoly.proj 0))
      (BitPoly.leadingTrues (BitPoly.proj 0)))
  have hrun : BitPoly (fun v : Fin 1 → List Bool =>
      [isBitTrue (rawV (unpackFst (v 0)) (unpackSnd (v 0)))]) := by
    have hcomp : BitPoly (fun v : Fin 1 → List Bool => rawV (unpackFst (v 0)) (unpackSnd (v 0))) := by
      have hg : ∀ i : Fin 2, BitPoly (fun v : Fin 1 → List Bool =>
          ![unpackFst (v 0), unpackSnd (v 0)] i) := fun i => by
        fin_cases i
        · exact BitPoly.unpackFst (BitPoly.proj 0)
        · exact BitPoly.unpackSnd (BitPoly.proj 0)
      exact (BitPoly.comp hraw hg).of_eq fun _ => rfl
    exact BitPoly.asBoolBit hcomp
  have hcomb : BitPoly (fun v : Fin 1 → List Bool =>
      match unaryLe (true :: (leadingTrues (v 0) ++ leadingTrues (v 0))) (v 0) with
      | [] => [false]
      | false :: _ => [false]
      | true :: _ => [isBitTrue (rawV (unpackFst (v 0)) (unpackSnd (v 0)))]) :=
    BitPoly.cond hvalid (BitPoly.const [false]) (BitPoly.const [false]) hrun
  refine hcomb.of_eq fun v => ?_
  rw [unpairBits_eq_ite_unpack, unaryLe_eq]
  have hlen : (true :: (leadingTrues (v 0) ++ leadingTrues (v 0))).length =
      2 * (leadingTrues (v 0)).length + 1 := by
    simp; omega
  rw [hlen]
  split_ifs <;> rfl

/-! ### 2. Infinitude Verifier (`affineLineVerifyBits` ∨ `pellConicVerifyBits`) -/

/-- Raw `BitPoly` verifier for `InfinitudeLang`:
- tag `false :: payload` → affine line parametrization (`affineLineVerifyBitsRaw`),
- tag `true :: payload` → Pell conic parametrization (`pellConicVerifyBitsRaw`). -/
def infinitudeVerifyBitsRaw (x w : List Bool) : List Bool :=
  match w with
  | [] => [false]
  | false :: payload => affineLineVerifyBitsRaw x payload
  | true :: payload => pellConicVerifyBitsRaw x payload

def infinitudeVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (infinitudeVerifyBitsRaw x w)

theorem infinitudeVerifyBitsRaw_bitPoly :
    BitPoly (fun v : Fin 2 → List Bool => infinitudeVerifyBitsRaw (v 0) (v 1)) := by
  have h0 : BitPoly (fun v : Fin 2 → List Bool => affineLineVerifyBitsRaw (v 0) (v 1).tail) :=
    affineLineVerifyBitsRaw_bitPoly (BitPoly.proj 0) (BitPoly.tail (BitPoly.proj 1))
  have h1 : BitPoly (fun v : Fin 2 → List Bool => pellConicVerifyBitsRaw (v 0) (v 1).tail) :=
    pellConicVerifyBitsRaw_bitPoly (BitPoly.proj 0) (BitPoly.tail (BitPoly.proj 1))
  refine (BitPoly.cond (BitPoly.proj 1) (BitPoly.const [false]) h0 h1).of_eq fun v => ?_
  cases hv : v 1 with
  | nil => rfl
  | cons b tl => cases b <;> rfl

theorem infinitudeVerifyBits_sound (x w : List Bool)
    (h : infinitudeVerifyBits x w = true) :
    Smale5.InfinitudeLang x := by
  unfold infinitudeVerifyBits infinitudeVerifyBitsRaw at h
  cases w with
  | nil => simp [isBitTrue] at h
  | cons b payload =>
    cases b with
    | false => exact affineLineVerifyBits_sound x payload h
    | true => exact pellConicVerifyBits_sound x payload h

theorem infinitudeVerifyBits_sound_feasibility (x w : List Bool)
    (h : infinitudeVerifyBits x w = true) :
    Smale5.FeasibilityLang x := by
  obtain ⟨f, hdec, hinf⟩ := infinitudeVerifyBits_sound x w h
  obtain ⟨p, hp⟩ := hinf.nonempty
  exact ⟨f, hdec, ⟨p, hp⟩⟩

/-! ### 3. Finitude Complement Verifier (`¬ decodeDense.isSome` ∨ `InfinitudeLang`) -/

/-- Raw `BitPoly` verifier for `¬ FinitudeLang`:
- tag `false :: _` → `x` is malformed (`decodeDense x = none`),
- tag `true :: payload` → `InfinitudeLang x` (`infinitudeVerifyBitsRaw`). -/
def finitudeCompVerifyBitsRaw (x w : List Bool) : List Bool :=
  match w with
  | [] => [false]
  | false :: _ => boolNot (isValidDenseBits x)
  | true :: payload => infinitudeVerifyBitsRaw x payload

def finitudeCompVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (finitudeCompVerifyBitsRaw x w)

theorem finitudeCompVerifyBitsRaw_bitPoly :
    BitPoly (fun v : Fin 2 → List Bool => finitudeCompVerifyBitsRaw (v 0) (v 1)) := by
  have hg : ∀ i : Fin 2, BitPoly (fun v : Fin 2 → List Bool => ![v 0, (v 1).tail] i) := fun i => by
    fin_cases i
    · exact BitPoly.proj 0
    · exact BitPoly.tail (BitPoly.proj 1)
  have h0 : BitPoly (fun v : Fin 2 → List Bool => boolNot (isValidDenseBits (v 0))) :=
    BitPoly.boolNot (isValidDenseBits_bitPoly (BitPoly.proj 0))
  have h1 : BitPoly (fun v : Fin 2 → List Bool => infinitudeVerifyBitsRaw (v 0) (v 1).tail) :=
    (BitPoly.comp infinitudeVerifyBitsRaw_bitPoly hg).of_eq fun _ => rfl
  refine (BitPoly.cond (BitPoly.proj 1) (BitPoly.const [false]) h0 h1).of_eq fun v => ?_
  cases hv : v 1 with
  | nil => rfl
  | cons b tl => cases b <;> rfl

theorem finitudeCompVerifyBits_sound (x w : List Bool)
    (h : finitudeCompVerifyBits x w = true) :
    ¬ Smale5.FinitudeLang x := by
  unfold finitudeCompVerifyBits finitudeCompVerifyBitsRaw at h
  cases w with
  | nil => simp [isBitTrue] at h
  | cons b payload =>
    cases b with
    | false =>
      rintro ⟨f, hdec, _⟩
      have hvalid : isBitTrue (isValidDenseBits x) = true :=
        (isValidDenseBits_iff x).mpr (by simp [hdec])
      cases hv : isValidDenseBits x with
      | nil => simp [hv, isBitTrue] at hvalid
      | cons c cs =>
        cases c with
        | false => simp [hv, isBitTrue] at hvalid
        | true => simp [hv, boolNot, isBitTrue] at h
    | true =>
      obtain ⟨f, hdec, hinf⟩ := infinitudeVerifyBits_sound x payload h
      rintro ⟨g, hdecg, hfin⟩
      rw [hdec] at hdecg
      cases hdecg
      exact hinf hfin

/-! ### 4. Feasibility Verifier (`pointVerifyBits` ∨ `infinitudeVerifyBits`) -/

/-- Raw `BitPoly` verifier for `FeasibilityLang`:
- tag `false :: payload` → explicit integer point `(x, y)` (`pointVerifyBitsRaw`),
- tag `true :: payload` → infinitude certificate (`infinitudeVerifyBitsRaw`). -/
def feasibilityVerifyBitsRaw (x w : List Bool) : List Bool :=
  match w with
  | [] => [false]
  | false :: payload => pointVerifyBitsRaw x payload
  | true :: payload => infinitudeVerifyBitsRaw x payload

def feasibilityVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (feasibilityVerifyBitsRaw x w)

theorem feasibilityVerifyBitsRaw_bitPoly :
    BitPoly (fun v : Fin 2 → List Bool => feasibilityVerifyBitsRaw (v 0) (v 1)) := by
  have hg : ∀ i : Fin 2, BitPoly (fun v : Fin 2 → List Bool => ![v 0, (v 1).tail] i) := fun i => by
    fin_cases i
    · exact BitPoly.proj 0
    · exact BitPoly.tail (BitPoly.proj 1)
  have h0 : BitPoly (fun v : Fin 2 → List Bool => pointVerifyBitsRaw (v 0) (v 1).tail) :=
    pointVerifyBitsRaw_bitPoly (BitPoly.proj 0) (BitPoly.tail (BitPoly.proj 1))
  have h1 : BitPoly (fun v : Fin 2 → List Bool => infinitudeVerifyBitsRaw (v 0) (v 1).tail) :=
    (BitPoly.comp infinitudeVerifyBitsRaw_bitPoly hg).of_eq fun _ => rfl
  refine (BitPoly.cond (BitPoly.proj 1) (BitPoly.const [false]) h0 h1).of_eq fun v => ?_
  cases hv : v 1 with
  | nil => rfl
  | cons b tl => cases b <;> rfl

theorem feasibilityVerifyBits_sound (x w : List Bool)
    (h : feasibilityVerifyBits x w = true) :
    Smale5.FeasibilityLang x := by
  unfold feasibilityVerifyBits feasibilityVerifyBitsRaw at h
  cases w with
  | nil => simp [isBitTrue] at h
  | cons b payload =>
    cases b with
    | false => exact pointVerifyBits_sound x payload h
    | true => exact infinitudeVerifyBits_sound_feasibility x payload h

/-! ### 5. Master `Turing.FinTM2` Complexity Theorems -/

/-- Theorem 1 (part 1): `InNP InfinitudeLang` from polynomial-size witness completeness for
`infinitudeVerifyBits`. -/
theorem inNP_infinitude_of_witness_completeness
    (Cw Dw : ℕ)
    (h_complete : ∀ x, Smale5.InfinitudeLang x →
      ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ infinitudeVerifyBits x w = true) :
    Smale5.InNP Smale5.InfinitudeLang :=
  inNP_of_bitPoly_verifier
    Smale5.InfinitudeLang
    infinitudeVerifyBits
    (bitPoly_unpair_verifier infinitudeVerifyBitsRaw infinitudeVerifyBitsRaw_bitPoly)
    Cw Dw h_complete infinitudeVerifyBits_sound

/-- Theorem 1 (part 2): `InCoNP FinitudeLang` from polynomial-size witness completeness for
`infinitudeVerifyBits`. -/
theorem inCoNP_finitude_of_witness_completeness
    (Cw Dw : ℕ)
    (h_complete : ∀ x, Smale5.InfinitudeLang x →
      ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ infinitudeVerifyBits x w = true) :
    Smale5.InCoNP Smale5.FinitudeLang := by
  refine inNP_of_bitPoly_verifier
    (fun x => ¬ Smale5.FinitudeLang x)
    finitudeCompVerifyBits
    (bitPoly_unpair_verifier finitudeCompVerifyBitsRaw finitudeCompVerifyBitsRaw_bitPoly)
    (Cw + 1) Dw ?_ finitudeCompVerifyBits_sound
  intro x hnotfin
  cases hdec : Smale5.decodeDense x with
  | none =>
    refine ⟨[false], ?_, ?_⟩
    · have hpow : 1 ≤ (x.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
      simp only [List.length_singleton]
      nlinarith
    · unfold finitudeCompVerifyBits finitudeCompVerifyBitsRaw
      have hnv : isBitTrue (isValidDenseBits x) ≠ true := by
        intro ht
        have := (isValidDenseBits_iff x).mp ht
        simp [hdec] at this
      cases hv : isValidDenseBits x with
      | nil => simp [boolNot, isBitTrue]
      | cons c cs =>
        cases c with
        | false => simp [boolNot, isBitTrue]
        | true => exfalso; exact hnv (by simp [hv, isBitTrue])
  | some f =>
    have hinf : Smale5.HasInfinitelyManyIntZeros f := by
      intro hfin
      exact hnotfin ⟨f, hdec, hfin⟩
    obtain ⟨w, hwlen, hwok⟩ := h_complete x ⟨f, hdec, hinf⟩
    refine ⟨true :: w, ?_, hwok⟩
    have hpow : 1 ≤ (x.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
    simp only [List.length_cons]
    nlinarith

/-- Theorem 2: `InPromiseNP NonhyperbolicPromise FeasibilityLang` from polynomial-size witness
completeness for `feasibilityVerifyBits` on the nonhyperbolic promise. -/
theorem inPromiseNP_nonhyperbolic_of_witness_completeness
    (Cw Dw : ℕ)
    (h_complete : ∀ x, Smale5.NonhyperbolicPromise x → Smale5.FeasibilityLang x →
      ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ feasibilityVerifyBits x w = true) :
    Smale5.InPromiseNP Smale5.NonhyperbolicPromise Smale5.FeasibilityLang :=
  inPromiseNP_of_bitPoly_verifier
    Smale5.NonhyperbolicPromise
    Smale5.FeasibilityLang
    feasibilityVerifyBits
    (bitPoly_unpair_verifier feasibilityVerifyBitsRaw feasibilityVerifyBitsRaw_bitPoly)
    Cw Dw feasibilityVerifyBits_sound h_complete

/-- Corollary 3 (part 1): `InNP FeasibilityLang` from polynomial-size witness completeness for
`feasibilityVerifyBits`. -/
theorem inNP_feasibility_of_witness_completeness
    (Cw Dw : ℕ)
    (h_complete : ∀ x, Smale5.FeasibilityLang x →
      ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ feasibilityVerifyBits x w = true) :
    Smale5.InNP Smale5.FeasibilityLang :=
  inNP_of_bitPoly_verifier
    Smale5.FeasibilityLang
    feasibilityVerifyBits
    (bitPoly_unpair_verifier feasibilityVerifyBitsRaw feasibilityVerifyBitsRaw_bitPoly)
    Cw Dw h_complete feasibilityVerifyBits_sound

/-- Corollary 3 (part 2): `InExpTime FeasibilityLang` (`2^{poly(|x|)}` deterministic bit-time)
from polynomial-size witness completeness for `feasibilityVerifyBits`. -/
theorem inExpTime_feasibility_of_witness_completeness
    (Cw Dw : ℕ)
    (h_complete : ∀ x, Smale5.FeasibilityLang x →
      ∃ w, w.length ≤ Cw * (x.length + 1) ^ Dw ∧ feasibilityVerifyBits x w = true) :
    Smale5.InExpTime Smale5.FeasibilityLang :=
  inExpTime_of_bitPoly_verifier
    Smale5.FeasibilityLang
    feasibilityVerifyBits
    (bitPoly_unpair_verifier feasibilityVerifyBitsRaw feasibilityVerifyBitsRaw_bitPoly)
    Cw Dw h_complete feasibilityVerifyBits_sound

end Smale5.Machine
