import Smale5.Machine.WitnessEncoders

/-! # Encoding Pell and Lagarias certificates

Fixed-width bit fields encode the polynomial data and the nodes of the Lagarias graph.
The bounds depend on the degrees, entry widths and number of nodes.
-/

set_option autoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Mathematical data structures for Lagarias DAGs and Pell conic witnesses -/

/-- A single node's step witness in a Lagarias form-residue DAG. -/
structure LagariasStepData where
  tag : ℤ
  p1 : ℕ
  p2 : ℕ
  f1 : ℤ
  f2 : ℤ
  f3 : ℤ
  f4 : ℤ
  f5 : ℤ
  f6 : ℤ
  f7 : ℤ
  f8 : ℤ
  f9 : ℤ
  f10 : ℤ
  f11 : ℤ
  f12 : ℤ
  f13 : ℤ

def LagariasStepData.toWords (s : LagariasStepData) : List ℤ :=
  [s.tag, s.f1, s.f2, s.f3, s.f4, s.f5, s.f6, s.f7, s.f8, s.f9, s.f10, s.f11, s.f12, s.f13]

def formResStateToWords (st : Smale5.FormResState) : List ℤ :=
  [st.a, st.beta, st.c, st.uBar, st.vBar, st.rBar, st.sBar]

/-- Bit-size bound for all integer entries in a `FormResState`. -/
def formResStateWidth (st : Smale5.FormResState) : ℕ :=
  (formResStateToWords st).map (fun z => z.natAbs.size) |>.foldr max 1

/-- Bit-size bound for all integer entries in a `LagariasStepData`. -/
def lagariasStepWidth (s : LagariasStepData) : ℕ :=
  (s.toWords.map (fun z => z.natAbs.size)).foldr max 1

/-- Mathematical validity of a single Lagarias DAG step at node `i`. -/
def LagariasStepValid (D M : ℤ) (nodes : List Smale5.FormResState) (i : ℕ)
    (st : Smale5.FormResState) (step : LagariasStepData) : Prop :=
  (step.tag = 0 ∧
    st.a = 1 ∧ st.beta = 0 ∧ st.c = -D ∧
    st.uBar = 1 ∧ st.vBar = 0 ∧ st.rBar = 0 ∧ st.sBar = 1) ∨
  (step.tag = 1 ∧ step.p1 < i ∧
    ∃ st1, nodes[step.p1]? = some st1 ∧
      let t11 := step.f1; let t12 := step.f2; let t21 := step.f3; let t22 := step.f4
      let qu := step.f5; let qv := step.f6; let qr := step.f7; let qs := step.f8
      t11 * t22 - t12 * t21 = 1 ∧
      st.a = st1.a * (t11 * t11) + 2 * (st1.beta * (t11 * t21)) + st1.c * (t21 * t21) ∧
      st.beta = st1.a * (t11 * t12) + st1.beta * (t11 * t22 + t12 * t21) + st1.c * (t21 * t22) ∧
      st.c = st1.a * (t12 * t12) + 2 * (st1.beta * (t12 * t22)) + st1.c * (t22 * t22) ∧
      M * qu = (t11 * st1.uBar + t21 * st1.rBar) - st.uBar ∧
      M * qv = (t11 * st1.vBar + t21 * st1.sBar) - st.vBar ∧
      M * qr = (t12 * st1.uBar + t22 * st1.rBar) - st.rBar ∧
      M * qs = (t12 * st1.vBar + t22 * st1.sBar) - st.sBar) ∨
  (step.tag = 2 ∧ step.p1 < i ∧ step.p2 < i ∧
    ∃ st1 st2, nodes[step.p1]? = some st1 ∧ nodes[step.p2]? = some st2 ∧
      let g := step.f1; let gInv := step.f2; let qgInv := step.f3
      let w1 := step.f4; let w2 := step.f5; let w3 := step.f6
      let qa1 := step.f7; let qa2 := step.f8; let qb12 := step.f9
      let qu3 := step.f10; let qv3 := step.f11; let qr3 := step.f12; let qs3 := step.f13
      g ≠ 0 ∧ st.a ≠ 0 ∧
      M * qgInv = g * gInv - 1 ∧
      w1 * st1.a + w2 * st2.a + w3 * (st1.beta + st2.beta) = g ∧
      g * qa1 = st1.a ∧ g * qa2 = st2.a ∧ g * qb12 = st1.beta + st2.beta ∧
      g * g * st.a = st1.a * st2.a ∧
      g * st.beta = w1 * st1.a * st2.beta + w2 * st2.a * st1.beta + w3 * (st1.beta * st2.beta + D) ∧
      st.a * st.c = st.beta * st.beta - D ∧
      M * qu3 = gInv * (st1.uBar * st2.uBar + D * (st1.vBar * st2.vBar)) - st.uBar ∧
      M * qv3 = gInv * (st1.uBar * st2.vBar + st1.vBar * st2.uBar) - st.vBar ∧
      M * qr3 = (w1 * (st1.uBar * st2.rBar + D * (st1.vBar * st2.sBar)) +
                 w2 * (st1.rBar * st2.uBar + D * (st1.sBar * st2.vBar)) +
                 w3 * (st1.rBar * st2.rBar + D * (st1.sBar * st2.sBar))) - st.rBar ∧
      M * qs3 = (w1 * (st1.uBar * st2.sBar + st1.vBar * st2.rBar) +
                 w2 * (st1.rBar * st2.vBar + st1.sBar * st2.uBar) +
                 w3 * (st1.rBar * st2.sBar + st1.sBar * st2.rBar)) - st.sBar)

/-- Complete mathematical witness for a Lagarias form-residue DAG certifying solvability of
`(M * z + a)² - D * (M * w + b)² = lam`. -/
structure LagariasDagData (D M a b lam : ℤ) where
  dagLen : ℕ
  nodes : List Smale5.FormResState
  steps : List LagariasStepData
  g0 : ℤ
  qa : ℤ
  qb : ℤ
  hnodes_len : nodes.length = dagLen + 1
  hsteps_len : steps.length = dagLen + 1
  hsteps_valid : ∀ i (hi : i < dagLen + 1),
    LagariasStepValid D M nodes i (nodes[i]'(by omega)) (steps[i]'(by omega))
  hfin_lam : g0 * g0 * (nodes[dagLen]'(by omega)).a = lam
  hfin_a : M * qa = g0 * (nodes[dagLen]'(by omega)).uBar - a
  hfin_b : M * qb = g0 * (nodes[dagLen]'(by omega)).vBar - b

/-- Maximum bit-width needed to encode all integer entries of a `LagariasDagData`. -/
def LagariasDagData.maxWidth {D M a b lam : ℤ} (dag : LagariasDagData D M a b lam) : ℕ :=
  let nw := (dag.nodes.map formResStateWidth).foldr max 1
  let sw := (dag.steps.map lagariasStepWidth).foldr max 1
  max nw (max sw (max dag.g0.natAbs.size (max dag.qa.natAbs.size (max dag.qb.natAbs.size 2))))

/-- Encode a parent pointer `p ≤ L` as a fixed-width `L`-bit block with `p` leading `true`s. -/
def encodeParentRow (L p : ℕ) : List Bool :=
  List.replicate (min p L) true ++ List.replicate (L - min p L) false

theorem encodeParentRow_length (L p : ℕ) : (encodeParentRow L p).length = L := by
  unfold encodeParentRow; simp

theorem encodeParentRow_countTrue (L p : ℕ) (hp : p ≤ L) :
    (countTrue (encodeParentRow L p)).length = p := by
  rw [countTrue_length]
  unfold encodeParentRow
  rw [Nat.min_eq_left hp, List.count_append, List.count_replicate_self, List.count_replicate]
  simp

/-- Encode a `LagariasDagData` into the bitstring expected by `lagariasDagVerifyBitsRaw`. -/
def encodeLagariasDagWitness {D M a b lam : ℤ} (W : ℕ) (dag : LagariasDagData D M a b lam) : List Bool :=
  let dagLenU := List.replicate dag.dagLen true
  let states := packSignedTable W (dag.nodes.flatMap formResStateToWords)
  let steps := packSignedTable W (dag.steps.flatMap LagariasStepData.toWords)
  let p1Tab := dag.steps.flatMap (fun s => encodeParentRow dag.dagLen s.p1)
  let p2Tab := dag.steps.flatMap (fun s => encodeParentRow dag.dagLen s.p2)
  let g0W := intToSignedWord W dag.g0
  let qaW := intToSignedWord W dag.qa
  let qbW := intToSignedWord W dag.qb
  packPair dagLenU (packPair states (packPair steps (packPair p1Tab (packPair p2Tab (packPair g0W (packPair qaW qbW))))))

private theorem sliceAt_flatMap_fixed {α : Type} (L : ℕ) (xs : List α) (f : α → List Bool)
    (hflen : ∀ x ∈ xs, (f x).length = L) (i : ℕ) (hi : i < xs.length) :
    sliceAt (List.replicate L true) (xs.flatMap f) (List.replicate i true) = f (xs[i]'hi) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    have hhd : (f hd).length = L := hflen hd (List.mem_cons_self ..)
    cases i with
    | zero =>
      unfold sliceAt
      simp [hhd]
    | succ k =>
      have hk : k < tl.length := by simp at hi; omega
      have hsub := ih (fun x hx => hflen x (List.mem_cons_of_mem _ hx)) k hk
      unfold sliceAt at hsub ⊢
      simp only [List.length_replicate, List.flatMap_cons, List.getElem_cons_succ] at hsub ⊢
      have hdrop : (f hd ++ tl.flatMap f).drop ((k + 1) * L) = (tl.flatMap f).drop (k * L) := by
        rw [Nat.succ_mul, Nat.add_comm, List.drop_append, List.drop_eq_nil_of_le (by rw [hhd]; omega), List.nil_append, hhd, Nat.add_sub_cancel_left]
      rw [hdrop]
      exact hsub

private theorem boolAnd_isBitTrue (a b : List Bool)
    (ha : isBitTrue a = true) (hb : isBitTrue b = true) :
    isBitTrue (boolAnd a b) = true := by
  cases a with
  | nil => simp [isBitTrue] at ha
  | cons x _ =>
    cases x with
    | false => simp [isBitTrue] at ha
    | true =>
      cases b with
      | nil => simp [isBitTrue] at hb
      | cons y _ =>
        cases y with
        | false => simp [isBitTrue] at hb
        | true => rfl

private theorem boolOr_isBitTrue_left (a b : List Bool) (ha : isBitTrue a = true) :
    isBitTrue (boolOr a b) = true := by
  cases a with
  | nil => simp [isBitTrue] at ha
  | cons x _ =>
    cases x with
    | false => simp [isBitTrue] at ha
    | true => rfl

private theorem boolOr_isBitTrue_right (a b : List Bool) (hb : isBitTrue b = true) :
    isBitTrue (boolOr a b) = true := by
  cases a with
  | nil =>
    cases b with
    | nil => simp [isBitTrue] at hb
    | cons y _ => cases y <;> simp [boolOr, isBitTrue] at hb ⊢
  | cons x _ =>
    cases x with
    | true => rfl
    | false =>
      cases b with
      | nil => simp [isBitTrue] at hb
      | cons y _ => cases y <;> simp [boolOr, isBitTrue] at hb ⊢

private theorem signedEqBits_true_of_eq (x y : List Bool)
    (h : signedBitsVal x = signedBitsVal y) :
    isBitTrue (signedEqBits x y) = true := by
  rw [signedEqBits_eq, if_pos h]; rfl

private theorem signedDvdCheck_true_of_eq (m x q : List Bool)
    (h : signedBitsVal m * signedBitsVal q = signedBitsVal x) :
    isBitTrue (signedDvdCheck m x q) = true := by
  unfold signedDvdCheck
  exact signedEqBits_true_of_eq _ _ (by rw [signedMulBits_val]; exact h.symm)

private theorem le_foldr_max_mem {a : ℕ} {l : List ℕ} {init : ℕ} (h : a ∈ l) :
    a ≤ l.foldr max init := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem flatMap_getElem_fixed {α β : Type} (c : ℕ) (xs : List α) (f : α → List β)
    (hflen : ∀ x ∈ xs, (f x).length = c) (i k : ℕ) (hi : i < xs.length) (hk : k < c) :
    (xs.flatMap f)[i * c + k]'(by
      have hlen : (xs.flatMap f).length = xs.length * c := by
        clear hi
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons,
            hflen hd (List.mem_cons_self ..), ih (fun x hx => hflen x (List.mem_cons_of_mem _ hx)),
            Nat.succ_mul, Nat.add_comm]
      rw [hlen]
      have h1 : (i + 1) * c ≤ xs.length * c := Nat.mul_le_mul_right c hi
      have h2 : i * c + k < (i + 1) * c := by rw [Nat.succ_mul]; omega
      omega) = (f (xs[i]'hi))[k]'(by rw [hflen _ (List.getElem_mem hi)]; exact hk) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    have hhd : (f hd).length = c := hflen hd (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ j =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hj : j < tl.length := by simp at hi; omega
      rw [List.getElem_append_right (by rw [hhd, Nat.succ_mul]; omega)]
      have hsub : (j + 1) * c + k - (f hd).length = j * c + k := by rw [hhd, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih (fun x hx => hflen x (List.mem_cons_of_mem _ hx)) j hj

theorem lagariasDagVerifyBits_encodeLagariasDagWitness
    {D M a b lam : ℤ} (W : ℕ) (dag : LagariasDagData D M a b lam)
    (DWord MWord aWord bWord lamWord : List Bool)
    (hD : signedBitsVal DWord = D) (hM : signedBitsVal MWord = M)
    (ha : signedBitsVal aWord = a) (hb : signedBitsVal bWord = b)
    (hlam : signedBitsVal lamWord = lam)
    (hW : dag.maxWidth ≤ W) :
    lagariasDagVerifyBits (List.replicate (W + 1) true) DWord MWord aWord bWord lamWord
      (encodeLagariasDagWitness W dag) = true := by
  unfold lagariasDagVerifyBits lagariasDagVerifyBitsRaw encodeLagariasDagWitness
  simp only [unpackFst_packPair, unpackSnd_packPair]
  set wU := List.replicate (W + 1) true
  set dagLenU := List.replicate dag.dagLen true
  set stateWords := dag.nodes.flatMap formResStateToWords
  set stepWords := dag.steps.flatMap LagariasStepData.toWords
  set states := packSignedTable W stateWords
  set steps := packSignedTable W stepWords
  set p1Tab := dag.steps.flatMap (fun s => encodeParentRow dag.dagLen s.p1)
  set p2Tab := dag.steps.flatMap (fun s => encodeParentRow dag.dagLen s.p2)
  set g0W := intToSignedWord W dag.g0
  set qaW := intToSignedWord W dag.qa
  set qbW := intToSignedWord W dag.qb
  -- Width bounds for all entries
  have hW_node : ∀ i (hi : i < dag.nodes.length) (k : ℕ) (hk : k < 7),
      ((formResStateToWords (dag.nodes[i]'hi))[k]'(by simp [formResStateToWords]; omega)).natAbs.size ≤ W := by
    intro i hi k hk
    have hmem_st : dag.nodes[i]'hi ∈ dag.nodes := List.getElem_mem hi
    have h1 : ((formResStateToWords (dag.nodes[i]'hi))[k]'(by simp [formResStateToWords]; omega)).natAbs.size ≤
        formResStateWidth (dag.nodes[i]'hi) :=
      le_foldr_max_mem (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    have h2 : formResStateWidth (dag.nodes[i]'hi) ≤ (dag.nodes.map formResStateWidth).foldr max 1 :=
      le_foldr_max_mem (List.mem_map.mpr ⟨_, hmem_st, rfl⟩)
    have h3 : (dag.nodes.map formResStateWidth).foldr max 1 ≤ dag.maxWidth := le_max_left _ _
    omega
  have hW_step : ∀ i (hi : i < dag.steps.length) (k : ℕ) (hk : k < 14),
      (((dag.steps[i]'hi).toWords)[k]'(by simp [LagariasStepData.toWords]; omega)).natAbs.size ≤ W := by
    intro i hi k hk
    have hmem_sp : dag.steps[i]'hi ∈ dag.steps := List.getElem_mem hi
    have h1 : (((dag.steps[i]'hi).toWords)[k]'(by simp [LagariasStepData.toWords]; omega)).natAbs.size ≤
        lagariasStepWidth (dag.steps[i]'hi) :=
      le_foldr_max_mem (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    have h2 : lagariasStepWidth (dag.steps[i]'hi) ≤ (dag.steps.map lagariasStepWidth).foldr max 1 :=
      le_foldr_max_mem (List.mem_map.mpr ⟨_, hmem_sp, rfl⟩)
    have h3 : (dag.steps.map lagariasStepWidth).foldr max 1 ≤ dag.maxWidth :=
      (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hW_g0 : dag.g0.natAbs.size ≤ W := by
    have : dag.g0.natAbs.size ≤ dag.maxWidth :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hW_qa : dag.qa.natAbs.size ≤ W := by
    have : dag.qa.natAbs.size ≤ dag.maxWidth :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    omega
  have hW_qb : dag.qb.natAbs.size ≤ W := by
    have : dag.qb.natAbs.size ≤ dag.maxWidth :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    omega
  -- Extraction lemmas for `stateField` and `stepField`
  have hstate_val : ∀ (i : ℕ) (hi : i < dag.nodes.length) (k : ℕ) (hk : k < 7),
      signedBitsVal (stateField wU states (List.replicate i true) k) =
        (formResStateToWords (dag.nodes[i]'hi))[k]'(by simp [formResStateToWords]; omega) := by
    intro i hi k hk
    unfold stateField
    have hlen_st : stateWords.length = dag.nodes.length * 7 := by
      have h7 : ∀ x ∈ dag.nodes, (formResStateToWords x).length = 7 := fun _ _ => rfl
      have hgen : ∀ l : List Smale5.FormResState, (l.flatMap formResStateToWords).length = l.length * 7 := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih => simp [formResStateToWords, ih]; ring
      exact hgen dag.nodes
    have hidx : i * 7 + k < stateWords.length := by
      rw [hlen_st]; have : (i + 1) * 7 ≤ dag.nodes.length * 7 := Nat.mul_le_mul_right 7 hi; omega
    have hdep := sliceAt_length_dep wU wU states
      (unaryMul (List.replicate 7 true) (List.replicate i true) ++ List.replicate k true)
      (List.replicate (i * 7 + k) true) rfl (by simp [unaryMul]; omega)
    rw [hdep, sliceAt_packSignedTable W stateWords (i * 7 + k) hidx]
    have hget := flatMap_getElem_fixed 7 dag.nodes formResStateToWords (fun _ _ => rfl) i k hi hk
    simp only [stateWords] at hget ⊢
    rw [hget]
    exact intToSignedWord_val W _ (hW_node i hi k hk)
  have hstep_val : ∀ (i : ℕ) (hi : i < dag.steps.length) (k : ℕ) (hk : k < 14),
      signedBitsVal (stepField wU steps (List.replicate i true) k) =
        ((dag.steps[i]'hi).toWords)[k]'(by simp [LagariasStepData.toWords]; omega) := by
    intro i hi k hk
    unfold stepField
    have hlen_sp : stepWords.length = dag.steps.length * 14 := by
      have hgen : ∀ l : List LagariasStepData, (l.flatMap LagariasStepData.toWords).length = l.length * 14 := by
        intro l; induction l with
        | nil => simp
        | cons hd tl ih => simp [LagariasStepData.toWords, ih]; ring
      exact hgen dag.steps
    have hidx : i * 14 + k < stepWords.length := by
      rw [hlen_sp]; have : (i + 1) * 14 ≤ dag.steps.length * 14 := Nat.mul_le_mul_right 14 hi; omega
    have hdep := sliceAt_length_dep wU wU steps
      (unaryMul (List.replicate 14 true) (List.replicate i true) ++ List.replicate k true)
      (List.replicate (i * 14 + k) true) rfl (by simp [unaryMul]; omega)
    rw [hdep, sliceAt_packSignedTable W stepWords (i * 14 + k) hidx]
    have hget := flatMap_getElem_fixed 14 dag.steps LagariasStepData.toWords (fun _ _ => rfl) i k hi hk
    simp only [stepWords] at hget ⊢
    rw [hget]
    exact intToSignedWord_val W _ (hW_step i hi k hk)
  have hp1_len : ∀ i (hi : i < dag.steps.length), (dag.steps[i]'hi).p1 ≤ dag.dagLen →
      (countTrue (sliceAt dagLenU p1Tab (List.replicate i true))).length = (dag.steps[i]'hi).p1 := by
    intro i hi hle
    rw [sliceAt_flatMap_fixed dag.dagLen dag.steps _ (fun x _ => encodeParentRow_length _ _) i hi]
    exact encodeParentRow_countTrue dag.dagLen _ hle
  have hp2_len : ∀ i (hi : i < dag.steps.length), (dag.steps[i]'hi).p2 ≤ dag.dagLen →
      (countTrue (sliceAt dagLenU p2Tab (List.replicate i true))).length = (dag.steps[i]'hi).p2 := by
    intro i hi hle
    rw [sliceAt_flatMap_fixed dag.dagLen dag.steps _ (fun x _ => encodeParentRow_length _ _) i hi]
    exact encodeParentRow_countTrue dag.dagLen _ hle
  -- 1. All nodes check
  have hall_nodes : isBitTrue (forallRange (fun iU =>
      let tag := stepField wU steps iU 0
      let p1U := countTrue (sliceAt dagLenU p1Tab iU)
      let p2U := countTrue (sliceAt dagLenU p2Tab iU)
      boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states iU))
        (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps iU p1U))
                (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps iU p1U p2U))))
      (true :: dagLenU)) = true := by
    have hdep : ∀ u v : List Bool, u.length = v.length →
        isBitTrue (let tag := stepField wU steps u 0
          let p1U := countTrue (sliceAt dagLenU p1Tab u)
          let p2U := countTrue (sliceAt dagLenU p2Tab u)
          boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states u))
            (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps u p1U))
                    (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps u p1U p2U)))) =
        isBitTrue (let tag := stepField wU steps v 0
          let p1U := countTrue (sliceAt dagLenU p1Tab v)
          let p2U := countTrue (sliceAt dagLenU p2Tab v)
          boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states v))
            (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps v p1U))
                    (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps v p1U p2U)))) := by
      intro u v huv
      have hst_eq : ∀ k, stateField wU states u k = stateField wU states v k :=
        fun k => stateField_length_dep wU states u v k huv
      have hsp_eq : ∀ k, stepField wU steps u k = stepField wU steps v k :=
        fun k => stepField_length_dep wU steps u v k huv
      have hp1_eq : sliceAt dagLenU p1Tab u = sliceAt dagLenU p1Tab v :=
        sliceAt_length_dep dagLenU dagLenU p1Tab u v rfl huv
      have hp2_eq : sliceAt dagLenU p2Tab u = sliceAt dagLenU p2Tab v :=
        sliceAt_length_dep dagLenU dagLenU p2Tab u v rfl huv
      have hbase_eq : lagariasBaseCheck wU DWord states u = lagariasBaseCheck wU DWord states v := by
        unfold lagariasBaseCheck; simp only [hst_eq]
      have hunim_eq : lagariasUnimCheck wU MWord states steps u (countTrue (sliceAt dagLenU p1Tab u)) =
          lagariasUnimCheck wU MWord states steps v (countTrue (sliceAt dagLenU p1Tab v)) := by
        unfold lagariasUnimCheck; simp only [hst_eq, hsp_eq, hp1_eq]
        have : unaryLt (countTrue (sliceAt dagLenU p1Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p1Tab v)) v := by
          rw [unaryLt_eq, unaryLt_eq, huv]
        rw [this]
      have hcomp_eq : lagariasCompCheck wU DWord MWord states steps u (countTrue (sliceAt dagLenU p1Tab u)) (countTrue (sliceAt dagLenU p2Tab u)) =
          lagariasCompCheck wU DWord MWord states steps v (countTrue (sliceAt dagLenU p1Tab v)) (countTrue (sliceAt dagLenU p2Tab v)) := by
        unfold lagariasCompCheck; simp only [hst_eq, hsp_eq, hp1_eq, hp2_eq]
        have h1 : unaryLt (countTrue (sliceAt dagLenU p1Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p1Tab v)) v := by
          rw [unaryLt_eq, unaryLt_eq, huv]
        have h2 : unaryLt (countTrue (sliceAt dagLenU p2Tab v)) u = unaryLt (countTrue (sliceAt dagLenU p2Tab v)) v := by
          rw [unaryLt_eq, unaryLt_eq, huv]
        rw [h1, h2]
      dsimp only
      rw [hsp_eq 0, hbase_eq, hunim_eq, hcomp_eq]
    rw [forallRange_eq _ _ hdep]
    have hall : ∀ i < (true :: dagLenU).length,
        isBitTrue (let tag := stepField wU steps (List.replicate i true) 0
          let p1U := countTrue (sliceAt dagLenU p1Tab (List.replicate i true))
          let p2U := countTrue (sliceAt dagLenU p2Tab (List.replicate i true))
          boolOr (boolAnd (signedEqBits tag signedZeroWord) (lagariasBaseCheck wU DWord states (List.replicate i true)))
            (boolOr (boolAnd (signedEqBits tag signedOneWord) (lagariasUnimCheck wU MWord states steps (List.replicate i true) p1U))
                    (boolAnd (signedEqBits tag signedTwoWord) (lagariasCompCheck wU DWord MWord states steps (List.replicate i true) p1U p2U)))) = true := by
      intro i hi_lt
      have hi : i < dag.dagLen + 1 := by simp [dagLenU] at hi_lt; omega
      have hin : i < dag.nodes.length := by rw [dag.hnodes_len]; exact hi
      have his : i < dag.steps.length := by rw [dag.hsteps_len]; exact hi
      have hvalid := dag.hsteps_valid i hi
      set st := dag.nodes[i]'hin
      set sp := dag.steps[i]'his
      have hst0 := hstate_val i hin 0 (by omega)
      have hst1 := hstate_val i hin 1 (by omega)
      have hst2 := hstate_val i hin 2 (by omega)
      have hst3 := hstate_val i hin 3 (by omega)
      have hst4 := hstate_val i hin 4 (by omega)
      have hst5 := hstate_val i hin 5 (by omega)
      have hst6 := hstate_val i hin 6 (by omega)
      have hsp0 := hstep_val i his 0 (by omega)
      rcases hvalid with ⟨htag, ha0, hb0, hc0, hu0, hv0, hr0, hs0⟩ |
                         ⟨htag, hp1lt, st1, hst1_eq, hdet, ha2, hb2, hc2, hqu, hqv, hqr, hqs⟩ |
                         ⟨htag, hp1lt, hp2lt, st1, st2, hst1_eq, hst2_eq, hgnz, ha3nz, hginv, hbez,
                          hqa1, hqa2, hqb12, ha3, hb3, hc3, hqu3, hqv3, hqr3, hqs3⟩
      · -- Base step (`tag = 0`)
        apply boolOr_isBitTrue_left
        apply boolAnd_isBitTrue
        · exact signedEqBits_true_of_eq _ _ (by rw [hsp0, signedZeroWord_val]; change sp.tag = 0; exact htag)
        · unfold lagariasBaseCheck
          refine boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst0, signedOneWord_val]; change st.a = 1; exact ha0))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst1, signedZeroWord_val]; change st.beta = 0; exact hb0))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst2, signedNegBits_val, hD]; change st.c = -D; exact hc0))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst3, signedOneWord_val]; change st.uBar = 1; exact hu0))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst4, signedZeroWord_val]; change st.vBar = 0; exact hv0))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by rw [hst5, signedZeroWord_val]; change st.rBar = 0; exact hr0))
              (signedEqBits_true_of_eq _ _ (by rw [hst6, signedOneWord_val]; change st.sBar = 1; exact hs0)))))))
      · -- Unimodular step (`tag = 1`)
        apply boolOr_isBitTrue_right
        apply boolOr_isBitTrue_left
        apply boolAnd_isBitTrue
        · exact signedEqBits_true_of_eq _ _ (by rw [hsp0, signedOneWord_val]; change sp.tag = 1; exact htag)
        · have hp1n : sp.p1 < dag.nodes.length := by rw [dag.hnodes_len]; omega
          have hst1_def : dag.nodes[sp.p1]'hp1n = st1 := by
            have := List.getElem?_eq_getElem hp1n
            rw [this] at hst1_eq
            exact Option.some.inj hst1_eq
          set p1U := countTrue (sliceAt dagLenU p1Tab (List.replicate i true))
          have hp1U_len : p1U.length = sp.p1 := hp1_len i his (by change sp.p1 ≤ dag.dagLen; omega)
          have hsf1 : ∀ k (hk : k < 7), signedBitsVal (stateField wU states p1U k) =
              (formResStateToWords st1)[k]'(by simp [formResStateToWords]; omega) := by
            intro k hk
            rw [stateField_length_dep wU states p1U (List.replicate sp.p1 true) k (by simp [hp1U_len]),
                hstate_val sp.p1 hp1n k hk, hst1_def]
          have hsp_k : ∀ k (hk : k < 14), signedBitsVal (stepField wU steps (List.replicate i true) k) =
              (sp.toWords)[k]'(by simp [LagariasStepData.toWords]; omega) := hstep_val i his
          unfold lagariasUnimCheck
          have hp1_ok : isBitTrue (unaryLt p1U (List.replicate i true)) = true := by
            rw [unaryLt_eq, if_pos (by simp [hp1U_len]; omega)]; rfl
          refine boolAnd_isBitTrue _ _ hp1_ok
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedSubBits_val, signedMulBits_val, hsp_k 1 (by omega), hsp_k 2 (by omega),
                hsp_k 3 (by omega), hsp_k 4 (by omega), LagariasStepData.toWords, signedOneWord_val]; exact hdet))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedAddBits_val, signedMulBits_val, hst0, hsf1 0 (by omega), hsf1 1 (by omega),
                hsf1 2 (by omega), hsp_k 1 (by omega), hsp_k 3 (by omega), formResStateToWords,
                LagariasStepData.toWords, signedTwoWord_val]; exact ha2))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedAddBits_val, signedMulBits_val, hst1, hsf1 0 (by omega), hsf1 1 (by omega),
                hsf1 2 (by omega), hsp_k 1 (by omega), hsp_k 2 (by omega), hsp_k 3 (by omega), hsp_k 4 (by omega),
                formResStateToWords, LagariasStepData.toWords]; exact hb2))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedAddBits_val, signedMulBits_val, hst2, hsf1 0 (by omega), hsf1 1 (by omega),
                hsf1 2 (by omega), hsp_k 2 (by omega), hsp_k 4 (by omega), formResStateToWords,
                LagariasStepData.toWords, signedTwoWord_val]; exact hc2))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val, hst3, hsf1 3 (by omega),
                hsf1 5 (by omega), hsp_k 1 (by omega), hsp_k 3 (by omega), hsp_k 5 (by omega),
                formResStateToWords, LagariasStepData.toWords]; dsimp; rw [hqu]; ring))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val, hst4, hsf1 4 (by omega),
                hsf1 6 (by omega), hsp_k 1 (by omega), hsp_k 3 (by omega), hsp_k 6 (by omega),
                formResStateToWords, LagariasStepData.toWords]; dsimp; rw [hqv]; ring))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val, hst5, hsf1 3 (by omega),
                hsf1 5 (by omega), hsp_k 2 (by omega), hsp_k 4 (by omega), hsp_k 7 (by omega),
                formResStateToWords, LagariasStepData.toWords]; dsimp; rw [hqr]; ring))
              (signedDvdCheck_true_of_eq _ _ _ (by
                simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val, hst6, hsf1 4 (by omega),
                  hsf1 6 (by omega), hsp_k 2 (by omega), hsp_k 4 (by omega), hsp_k 8 (by omega),
                  formResStateToWords, LagariasStepData.toWords]; dsimp; rw [hqs]; ring)))))))))
      · -- Compose step (`tag = 2`)
        apply boolOr_isBitTrue_right
        apply boolOr_isBitTrue_right
        apply boolAnd_isBitTrue
        · exact signedEqBits_true_of_eq _ _ (by rw [hsp0, signedTwoWord_val]; change sp.tag = 2; exact htag)
        · have hp1n : sp.p1 < dag.nodes.length := by rw [dag.hnodes_len]; omega
          have hp2n : sp.p2 < dag.nodes.length := by rw [dag.hnodes_len]; omega
          have hst1_def : dag.nodes[sp.p1]'hp1n = st1 := Option.some.inj (by rw [← List.getElem?_eq_getElem hp1n]; exact hst1_eq)
          have hst2_def : dag.nodes[sp.p2]'hp2n = st2 := Option.some.inj (by rw [← List.getElem?_eq_getElem hp2n]; exact hst2_eq)
          set p1U := countTrue (sliceAt dagLenU p1Tab (List.replicate i true))
          set p2U := countTrue (sliceAt dagLenU p2Tab (List.replicate i true))
          have hp1U_len : p1U.length = sp.p1 := hp1_len i his (by change sp.p1 ≤ dag.dagLen; omega)
          have hp2U_len : p2U.length = sp.p2 := hp2_len i his (by change sp.p2 ≤ dag.dagLen; omega)
          have hsf1 : ∀ k (hk : k < 7), signedBitsVal (stateField wU states p1U k) =
              (formResStateToWords st1)[k]'(by simp [formResStateToWords]; omega) := by
            intro k hk
            rw [stateField_length_dep wU states p1U (List.replicate sp.p1 true) k (by simp [hp1U_len]),
                hstate_val sp.p1 hp1n k hk, hst1_def]
          have hsf2 : ∀ k (hk : k < 7), signedBitsVal (stateField wU states p2U k) =
              (formResStateToWords st2)[k]'(by simp [formResStateToWords]; omega) := by
            intro k hk
            rw [stateField_length_dep wU states p2U (List.replicate sp.p2 true) k (by simp [hp2U_len]),
                hstate_val sp.p2 hp2n k hk, hst2_def]
          have hsp_k : ∀ k (hk : k < 14), signedBitsVal (stepField wU steps (List.replicate i true) k) =
              (sp.toWords)[k]'(by simp [LagariasStepData.toWords]; omega) := hstep_val i his
          unfold lagariasCompCheck
          have hpOk : isBitTrue (boolAnd (unaryLt p1U (List.replicate i true)) (unaryLt p2U (List.replicate i true))) = true :=
            boolAnd_isBitTrue _ _ (by rw [unaryLt_eq, if_pos (by simp [hp1U_len]; omega)]; rfl)
              (by rw [unaryLt_eq, if_pos (by simp [hp2U_len]; omega)]; rfl)
          have hnzOk : isBitTrue (boolAnd (boolNot (signedIsZeroBits (stepField wU steps (List.replicate i true) 1)))
              (boolNot (signedIsZeroBits (stateField wU states (List.replicate i true) 0)))) = true :=
            boolAnd_isBitTrue _ _
              (by rw [signedIsZeroBits_eq, hsp_k 1 (by omega)]; simp [LagariasStepData.toWords, hgnz, boolNot, isBitTrue])
              (by rw [signedIsZeroBits_eq, hst0]; change isBitTrue (boolNot (if st.a = 0 then [true] else [])) = true; rw [if_neg ha3nz]; rfl)
          refine boolAnd_isBitTrue _ _ hpOk
            (boolAnd_isBitTrue _ _ hnzOk
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, signedSubBits_val, signedMulBits_val, hsp_k 1 (by omega), hsp_k 2 (by omega),
                hsp_k 3 (by omega), LagariasStepData.toWords, signedOneWord_val]; exact hginv))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedAddBits_val, signedMulBits_val, hsf1 0 (by omega), hsf2 0 (by omega),
                hsf1 1 (by omega), hsf2 1 (by omega), hsp_k 1 (by omega), hsp_k 4 (by omega),
                hsp_k 5 (by omega), hsp_k 6 (by omega), formResStateToWords, LagariasStepData.toWords]; exact hbez))
            (boolAnd_isBitTrue _ _ (boolAnd_isBitTrue _ _
              (signedDvdCheck_true_of_eq _ _ _ (by
                simp only [hsp_k 1 (by omega), hsp_k 7 (by omega), hsf1 0 (by omega),
                  formResStateToWords, LagariasStepData.toWords]; exact hqa1))
              (boolAnd_isBitTrue _ _
                (signedDvdCheck_true_of_eq _ _ _ (by
                  simp only [hsp_k 1 (by omega), hsp_k 8 (by omega), hsf2 0 (by omega),
                    formResStateToWords, LagariasStepData.toWords]; exact hqa2))
                (signedDvdCheck_true_of_eq _ _ _ (by
                  simp only [signedAddBits_val, hsp_k 1 (by omega), hsp_k 9 (by omega),
                    hsf1 1 (by omega), hsf2 1 (by omega), formResStateToWords, LagariasStepData.toWords]; exact hqb12))))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [signedMulBits_val, hsp_k 1 (by omega), hst0, hsf1 0 (by omega), hsf2 0 (by omega),
                formResStateToWords, LagariasStepData.toWords]; exact ha3))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [hD, signedAddBits_val, signedMulBits_val, hsp_k 1 (by omega), hst1,
                hsp_k 4 (by omega), hsp_k 5 (by omega), hsp_k 6 (by omega),
                hsf1 0 (by omega), hsf2 0 (by omega), hsf1 1 (by omega), hsf2 1 (by omega),
                formResStateToWords, LagariasStepData.toWords]; exact hb3))
            (boolAnd_isBitTrue _ _ (signedEqBits_true_of_eq _ _ (by
              simp only [hD, signedSubBits_val, signedMulBits_val, hst0, hst1, hst2,
                formResStateToWords]; exact hc3))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, hD, signedSubBits_val, signedAddBits_val, signedMulBits_val,
                hsp_k 2 (by omega), hsp_k 10 (by omega), hst3, hsf1 3 (by omega), hsf2 3 (by omega),
                hsf1 4 (by omega), hsf2 4 (by omega), formResStateToWords, LagariasStepData.toWords]; exact hqu3))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val,
                hsp_k 2 (by omega), hsp_k 11 (by omega), hst4, hsf1 3 (by omega), hsf2 3 (by omega),
                hsf1 4 (by omega), hsf2 4 (by omega), formResStateToWords, LagariasStepData.toWords]; exact hqv3))
            (boolAnd_isBitTrue _ _ (signedDvdCheck_true_of_eq _ _ _ (by
              simp only [hM, hD, signedSubBits_val, signedAddBits_val, signedMulBits_val,
                hsp_k 4 (by omega), hsp_k 5 (by omega), hsp_k 6 (by omega), hsp_k 12 (by omega), hst5,
                hsf1 3 (by omega), hsf2 3 (by omega), hsf1 4 (by omega), hsf2 4 (by omega),
                hsf1 5 (by omega), hsf2 5 (by omega), hsf1 6 (by omega), hsf2 6 (by omega),
                formResStateToWords, LagariasStepData.toWords]; exact hqr3))
              (signedDvdCheck_true_of_eq _ _ _ (by
                simp only [hM, signedSubBits_val, signedAddBits_val, signedMulBits_val,
                  hsp_k 4 (by omega), hsp_k 5 (by omega), hsp_k 6 (by omega), hsp_k 13 (by omega), hst6,
                  hsf1 3 (by omega), hsf2 3 (by omega), hsf1 4 (by omega), hsf2 4 (by omega),
                  hsf1 5 (by omega), hsf2 5 (by omega), hsf1 6 (by omega), hsf2 6 (by omega),
                  formResStateToWords, LagariasStepData.toWords]; exact hqs3))))))))))))
    rw [if_pos hall]
    rfl
  -- 2. Final checks on node `dagLen`
  have hlast_lt : dag.dagLen < dag.nodes.length := by rw [dag.hnodes_len]; omega
  have hfin_lam_ok : isBitTrue (signedEqBits (signedMulBits (signedMulBits g0W g0W)
      (stateField wU states dagLenU 0)) lamWord) = true := by
    apply signedEqBits_true_of_eq
    rw [signedMulBits_val, signedMulBits_val, intToSignedWord_val W _ hW_g0,
        hstate_val dag.dagLen hlast_lt 0 (by omega), hlam]
    exact dag.hfin_lam
  have hfin_a_ok : isBitTrue (signedDvdCheck MWord
      (signedSubBits (signedMulBits g0W (stateField wU states dagLenU 3)) aWord) qaW) = true := by
    apply signedDvdCheck_true_of_eq
    rw [hM, intToSignedWord_val W _ hW_qa, signedSubBits_val, signedMulBits_val,
        intToSignedWord_val W _ hW_g0, hstate_val dag.dagLen hlast_lt 3 (by omega), ha]
    exact dag.hfin_a
  have hfin_b_ok : isBitTrue (signedDvdCheck MWord
      (signedSubBits (signedMulBits g0W (stateField wU states dagLenU 4)) bWord) qbW) = true := by
    apply signedDvdCheck_true_of_eq
    rw [hM, intToSignedWord_val W _ hW_qb, signedSubBits_val, signedMulBits_val,
        intToSignedWord_val W _ hW_g0, hstate_val dag.dagLen hlast_lt 4 (by omega), hb]
    exact dag.hfin_b
  exact boolAnd_isBitTrue _ _ hall_nodes
    (boolAnd_isBitTrue _ _ hfin_lam_ok (boolAnd_isBitTrue _ _ hfin_a_ok hfin_b_ok))


private theorem flatMap_length_fixed {α β : Type} (c : ℕ) (xs : List α) (f : α → List β)
    (hflen : ∀ x ∈ xs, (f x).length = c) :
    (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons,
      hflen hd (List.mem_cons_self ..), ih (fun x hx => hflen x (List.mem_cons_of_mem _ hx)),
      Nat.succ_mul, Nat.add_comm]

/-- Polynomial length bound for an encoded Lagarias DAG witness. -/
theorem encodeLagariasDagWitness_length_le {D M a b lam : ℤ} (W : ℕ)
    (dag : LagariasDagData D M a b lam) :
    (encodeLagariasDagWitness W dag).length ≤
      64 * (dag.dagLen + 1) * (W + 1) + 8 * (dag.dagLen + 1) * dag.dagLen + 32 := by
  unfold encodeLagariasDagWitness
  dsimp only
  simp only [packPair_length, List.length_replicate, intToSignedWord_length, packSignedTable_length,
    flatMap_length_fixed 7 dag.nodes formResStateToWords (fun _ _ => rfl),
    flatMap_length_fixed 14 dag.steps LagariasStepData.toWords (fun _ _ => rfl),
    flatMap_length_fixed dag.dagLen dag.steps (fun s => encodeParentRow dag.dagLen s.p1)
      (fun _ _ => encodeParentRow_length _ _),
    flatMap_length_fixed dag.dagLen dag.steps (fun s => encodeParentRow dag.dagLen s.p2)
      (fun _ _ => encodeParentRow_length _ _),
    dag.hnodes_len, dag.hsteps_len]
  nlinarith

/-! ### 2. Full Pell Conic Witness Data and Encoder -/

/-- Mathematical certificate data for a Section 3 Pell conic witness on `f ∈ ℤ[X, Y]`. -/
structure PellWitnessData (f : IntBivPoly) where
  D : ℤ
  q : ℤ
  M : ℤ
  a : ℤ
  b : ℤ
  lam : ℤ
  hD_pos : 0 < D
  hq_lo : q ^ 2 < D
  hq_hi : D < (q + 1) ^ 2
  hM_pos : 0 < M
  hlam_ne : lam ≠ 0
  m : ℕ
  P : IntBivPoly
  Q : IntBivPoly
  hP_deg : P.totalDegree ≤ m
  hQ_deg : Q.totalDegree ≤ m
  c : ℤ
  hc_ne : c ≠ 0
  hDeg : ℕ
  H : IntBivPoly
  hH_deg : H.totalDegree ≤ hDeg
  hdiv : ∀ z w : ℤ,
    c * Smale5.evalInt f (Smale5.evalInt P z w) (Smale5.evalInt Q z w) =
      ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * Smale5.evalInt H z w
  pickQ : Bool
  scale : ℤ
  hscale_ne : scale ≠ 0
  hpDeg : ℕ
  HP : IntBivPoly
  hHP_deg : HP.totalDegree ≤ hpDeg
  rDeg : ℕ
  A0 : Polynomial ℤ
  A1 : Polynomial ℤ
  hA0_deg : A0.natDegree ≤ rDeg
  hA1_deg : A1.natDegree ≤ rDeg
  hnc : 1 ≤ A0.natDegree ∨ A1 ≠ 0
  hrem : ∀ z w : ℤ,
    scale * Smale5.evalInt (if pickQ then Q else P) z w =
      ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * Smale5.evalInt HP z w +
        A0.eval w + (M * z + a) * A1.eval w
  dag : LagariasDagData D M a b lam

/-- Shared signed bit-width sufficient for every integer in `f` and `pw`. -/
noncomputable def PellWitnessData.width {f : IntBivPoly} (pw : PellWitnessData f) : ℕ :=
  let scalarW :=
    max pw.D.natAbs.size (max pw.q.natAbs.size (max pw.M.natAbs.size
    (max pw.a.natAbs.size (max pw.b.natAbs.size (max pw.lam.natAbs.size
    (max pw.c.natAbs.size pw.scale.natAbs.size))))))
  let polyW :=
    max (poly2BitWidth pw.m pw.P) (max (poly2BitWidth pw.m pw.Q)
    (max (poly2BitWidth pw.hDeg pw.H) (max (poly2BitWidth pw.hpDeg pw.HP)
    (max (poly1BitWidth pw.rDeg pw.A0) (poly1BitWidth pw.rDeg pw.A1)))))
  max (Smale5.encodeDense f).length (max scalarW (max polyW pw.dag.maxWidth))

/-- Encode a `PellWitnessData f` into the bitstring expected by `pellConicVerifyBits`. -/
noncomputable def encodePellWitness (f : IntBivPoly) (pw : PellWitnessData f) : List Bool :=
  let d := f.totalDegree
  let W := pw.width
  let dU := List.replicate d true
  let wU := List.replicate (W + 1) true
  let table := packDenseTable W f
  let DWord := intToSignedWord W pw.D
  let qWord := intToSignedWord W pw.q
  let MWord := intToSignedWord W pw.M
  let aWord := intToSignedWord W pw.a
  let bWord := intToSignedWord W pw.b
  let lamWord := intToSignedWord W pw.lam
  let headBlock := packPair dU (packPair wU (packPair table (packPair DWord
    (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord)))))))
  let mU := List.replicate pw.m true
  let pTable := packPoly2Table pw.m W pw.P
  let qTable := packPoly2Table pw.m W pw.Q
  let cWord := intToSignedWord W pw.c
  let hDegU := List.replicate pw.hDeg true
  let hTable := packPoly2Table pw.hDeg W pw.H
  let paramBlock := packPair mU (packPair pTable (packPair qTable
    (packPair cWord (packPair hDegU hTable))))
  let pickQBits : List Bool := if pw.pickQ then [true] else []
  let scaleWord := intToSignedWord W pw.scale
  let hpDegU := List.replicate pw.hpDeg true
  let hpTable := packPoly2Table pw.hpDeg W pw.HP
  let rDegU := List.replicate pw.rDeg true
  let a0Coeffs := packPoly1Table pw.rDeg W pw.A0
  let a1Coeffs := packPoly1Table pw.rDeg W pw.A1
  let remBlock := packPair pickQBits (packPair scaleWord (packPair hpDegU
    (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs)))))
  let dagW := encodeLagariasDagWitness W pw.dag
  packPair headBlock (packPair paramBlock (packPair remBlock dagW))

private theorem signedBitsVal_encodeNatUnary_enc (tU : List Bool) :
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

private theorem pellDivGridCheck_of_eval_eq
    (dU wU table DWord MWord aWord bWord lamWord mU pTable qTable cWord hDegU hTable : List Bool)
    (f P Q H : IntBivPoly) (D M a b lam c : ℤ)
    (hf : polyFromTable dU.length wU.length table = f)
    (hP : polyFromTable mU.length wU.length pTable = P)
    (hQ : polyFromTable mU.length wU.length qTable = Q)
    (hH : polyFromTable hDegU.length wU.length hTable = H)
    (hD : signedBitsVal DWord = D) (hM : signedBitsVal MWord = M)
    (ha : signedBitsVal aWord = a) (hb : signedBitsVal bWord = b)
    (hlam : signedBitsVal lamWord = lam) (hc : signedBitsVal cWord = c)
    (hdiv : ∀ z w : ℤ, c * Smale5.evalInt f (Smale5.evalInt P z w) (Smale5.evalInt Q z w) =
      ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * Smale5.evalInt H z w) :
    isBitTrue (pellDivGridCheck dU wU table DWord MWord aWord bWord lamWord
      mU pTable qTable cWord hDegU hTable) = true := by
  unfold pellDivGridCheck
  set boundU := true :: (unaryMul dU mU ++ hDegU ++ [true, true])
  have hdep_in : ∀ zWord : List Bool, ∀ u1 u2 : List Bool, u1.length = u2.length →
      isBitTrue (signedEqBits
        (signedMulBits cWord (evalPoly2Bits dU wU table
          (evalPoly2Bits mU wU pTable zWord (false :: encodeNatUnary u1))
          (evalPoly2Bits mU wU qTable zWord (false :: encodeNatUnary u1))))
        (signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord (false :: encodeNatUnary u1))
          (evalPoly2Bits hDegU wU hTable zWord (false :: encodeNatUnary u1)))) =
      isBitTrue (signedEqBits
        (signedMulBits cWord (evalPoly2Bits dU wU table
          (evalPoly2Bits mU wU pTable zWord (false :: encodeNatUnary u2))
          (evalPoly2Bits mU wU qTable zWord (false :: encodeNatUnary u2))))
        (signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord (false :: encodeNatUnary u2))
          (evalPoly2Bits hDegU wU hTable zWord (false :: encodeNatUnary u2)))) := by
    intro zWord u1 u2 hu12
    have hw_eq : signedBitsVal (false :: encodeNatUnary u1) = signedBitsVal (false :: encodeNatUnary u2) := by
      rw [signedBitsVal_encodeNatUnary_enc, signedBitsVal_encodeNatUnary_enc, hu12]
    rw [signedEqBits_eq, signedEqBits_eq]
    simp only [signedMulBits_val, evalPoly2Bits_val, evalRBits_val, hw_eq]
  have hdep_out : ∀ u1 u2 : List Bool, u1.length = u2.length →
      isBitTrue (forallRange (fun wIdxU =>
        signedEqBits
          (signedMulBits cWord (evalPoly2Bits dU wU table
            (evalPoly2Bits mU wU pTable (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU))
            (evalPoly2Bits mU wU qTable (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU))))
          (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU))
            (evalPoly2Bits hDegU wU hTable (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU)))) boundU) =
      isBitTrue (forallRange (fun wIdxU =>
        signedEqBits
          (signedMulBits cWord (evalPoly2Bits dU wU table
            (evalPoly2Bits mU wU pTable (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU))
            (evalPoly2Bits mU wU qTable (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU))))
          (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU))
            (evalPoly2Bits hDegU wU hTable (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU)))) boundU) := by
    intro u1 u2 hu12
    have hz_eq : signedBitsVal (false :: encodeNatUnary u1) = signedBitsVal (false :: encodeNatUnary u2) := by
      rw [signedBitsVal_encodeNatUnary_enc, signedBitsVal_encodeNatUnary_enc, hu12]
    rw [forallRange_eq _ _ (hdep_in _), forallRange_eq _ _ (hdep_in _)]
    congr 1
    refine if_congr (forall_congr' fun k => forall_congr' fun _ => ?_) rfl rfl
    rw [signedEqBits_eq, signedEqBits_eq]
    simp only [signedMulBits_val, evalPoly2Bits_val, evalRBits_val, hz_eq]
  rw [forallRange_eq _ _ hdep_out]
  have hall : ∀ z < boundU.length, isBitTrue (forallRange (fun wIdxU =>
      signedEqBits
        (signedMulBits cWord (evalPoly2Bits dU wU table
          (evalPoly2Bits mU wU pTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU))
          (evalPoly2Bits mU wU qTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU))))
        (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU))
          (evalPoly2Bits hDegU wU hTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU)))) boundU) = true := by
    intro z _
    rw [forallRange_eq _ _ (hdep_in _)]
    have hall_w : ∀ wIdx < boundU.length, isBitTrue (signedEqBits
        (signedMulBits cWord (evalPoly2Bits dU wU table
          (evalPoly2Bits mU wU pTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true)))
          (evalPoly2Bits mU wU qTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true)))))
        (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true)))
          (evalPoly2Bits hDegU wU hTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true))))) = true := by
      intro wIdx _
      apply signedEqBits_true_of_eq
      simp only [signedMulBits_val, evalPoly2Bits_val, evalRBits_val,
        signedBitsVal_encodeNatUnary_enc, List.length_replicate,
        hc, hD, hM, ha, hb, hlam, hf, hP, hQ, hH]
      exact hdiv (z : ℤ) (wIdx : ℤ)
    rw [if_pos hall_w]; rfl
  rw [if_pos hall]; rfl

private theorem pellPseudoRemGridCheck_of_eval_eq
    (W : ℕ) (DWord MWord aWord bWord lamWord mU tTable scaleWord hpDegU hpTable : List Bool)
    (rDeg : ℕ) (T HP : IntBivPoly) (A0 A1 : Polynomial ℤ) (D M a b lam scale : ℤ)
    (hT : polyFromTable mU.length (W + 1) tTable = T)
    (hHP : polyFromTable hpDegU.length (W + 1) hpTable = HP)
    (hA0_deg : A0.natDegree ≤ rDeg) (hA1_deg : A1.natDegree ≤ rDeg)
    (hA0_W : ∀ k ≤ rDeg, (A0.coeff k).natAbs.size ≤ W)
    (hA1_W : ∀ k ≤ rDeg, (A1.coeff k).natAbs.size ≤ W)
    (hD : signedBitsVal DWord = D) (hM : signedBitsVal MWord = M)
    (ha : signedBitsVal aWord = a) (hb : signedBitsVal bWord = b)
    (hlam : signedBitsVal lamWord = lam) (hscale : signedBitsVal scaleWord = scale)
    (hnc : 1 ≤ A0.natDegree ∨ A1 ≠ 0)
    (hremT : ∀ z w : ℤ, scale * Smale5.evalInt T z w =
      ((M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam) * Smale5.evalInt HP z w +
        A0.eval w + (M * z + a) * A1.eval w) :
    isBitTrue (pellPseudoRemGridCheck (List.replicate (W + 1) true) DWord MWord aWord bWord lamWord
      mU tTable scaleWord hpDegU hpTable (List.replicate rDeg true)
      (packPoly1Table rDeg W A0) (packPoly1Table rDeg W A1)) = true := by
  set wU := List.replicate (W + 1) true
  set rDegU := List.replicate rDeg true
  set a0Coeffs := packPoly1Table rDeg W A0
  set a1Coeffs := packPoly1Table rDeg W A1
  have hA0_eq : poly1FromTable rDeg (W + 1) a0Coeffs = A0 :=
    poly1FromTable_packPoly1Table rDeg W A0 hA0_deg hA0_W
  have hA1_eq : poly1FromTable rDeg (W + 1) a1Coeffs = A1 :=
    poly1FromTable_packPoly1Table rDeg W A1 hA1_deg hA1_W
  unfold pellPseudoRemGridCheck
  apply boolAnd_isBitTrue
  · set boundU := true :: (mU ++ hpDegU ++ rDegU ++ [true, true, true])
    have hdep_in : ∀ zWord : List Bool, ∀ u1 u2 : List Bool, u1.length = u2.length →
        isBitTrue (signedEqBits
          (signedMulBits scaleWord (evalPoly2Bits mU wU tTable zWord (false :: encodeNatUnary u1)))
          (signedAddBits
            (signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord (false :: encodeNatUnary u1))
              (evalPoly2Bits hpDegU wU hpTable zWord (false :: encodeNatUnary u1)))
            (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary u1))
              (signedMulBits (signedAddBits (signedMulBits MWord zWord) aWord)
                (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary u1)))))) =
        isBitTrue (signedEqBits
          (signedMulBits scaleWord (evalPoly2Bits mU wU tTable zWord (false :: encodeNatUnary u2)))
          (signedAddBits
            (signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord (false :: encodeNatUnary u2))
              (evalPoly2Bits hpDegU wU hpTable zWord (false :: encodeNatUnary u2)))
            (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary u2))
              (signedMulBits (signedAddBits (signedMulBits MWord zWord) aWord)
                (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary u2)))))) := by
      intro zWord u1 u2 hu12
      have hw_eq : signedBitsVal (false :: encodeNatUnary u1) = signedBitsVal (false :: encodeNatUnary u2) := by
        rw [signedBitsVal_encodeNatUnary_enc, signedBitsVal_encodeNatUnary_enc, hu12]
      rw [signedEqBits_eq, signedEqBits_eq]
      simp only [signedMulBits_val, signedAddBits_val, evalPoly2Bits_val, evalRBits_val,
        ← poly1FromTable_eval, hw_eq]
    have hdep_out : ∀ u1 u2 : List Bool, u1.length = u2.length →
        isBitTrue (forallRange (fun wIdxU =>
          signedEqBits
            (signedMulBits scaleWord (evalPoly2Bits mU wU tTable (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU)))
            (signedAddBits
              (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU))
                (evalPoly2Bits hpDegU wU hpTable (false :: encodeNatUnary u1) (false :: encodeNatUnary wIdxU)))
              (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary wIdxU))
                (signedMulBits (signedAddBits (signedMulBits MWord (false :: encodeNatUnary u1)) aWord)
                  (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary wIdxU)))))) boundU) =
        isBitTrue (forallRange (fun wIdxU =>
          signedEqBits
            (signedMulBits scaleWord (evalPoly2Bits mU wU tTable (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU)))
            (signedAddBits
              (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU))
                (evalPoly2Bits hpDegU wU hpTable (false :: encodeNatUnary u2) (false :: encodeNatUnary wIdxU)))
              (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary wIdxU))
                (signedMulBits (signedAddBits (signedMulBits MWord (false :: encodeNatUnary u2)) aWord)
                  (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary wIdxU)))))) boundU) := by
      intro u1 u2 hu12
      have hz_eq : signedBitsVal (false :: encodeNatUnary u1) = signedBitsVal (false :: encodeNatUnary u2) := by
        rw [signedBitsVal_encodeNatUnary_enc, signedBitsVal_encodeNatUnary_enc, hu12]
      rw [forallRange_eq _ _ (hdep_in _), forallRange_eq _ _ (hdep_in _)]
      congr 1
      refine if_congr (forall_congr' fun k => forall_congr' fun _ => ?_) rfl rfl
      rw [signedEqBits_eq, signedEqBits_eq]
      simp only [signedMulBits_val, signedAddBits_val, evalPoly2Bits_val, evalRBits_val, hz_eq]
    rw [forallRange_eq _ _ hdep_out]
    have hall : ∀ z < boundU.length, isBitTrue (forallRange (fun wIdxU =>
        signedEqBits
          (signedMulBits scaleWord (evalPoly2Bits mU wU tTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU)))
          (signedAddBits
            (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU))
              (evalPoly2Bits hpDegU wU hpTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary wIdxU)))
            (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary wIdxU))
              (signedMulBits (signedAddBits (signedMulBits MWord (false :: encodeNatUnary (List.replicate z true))) aWord)
                (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary wIdxU)))))) boundU) = true := by
      intro z _
      rw [forallRange_eq _ _ (hdep_in _)]
      have hall_w : ∀ wIdx < boundU.length, isBitTrue (signedEqBits
          (signedMulBits scaleWord (evalPoly2Bits mU wU tTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true))))
          (signedAddBits
            (signedMulBits (evalRBits DWord MWord aWord bWord lamWord (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true)))
              (evalPoly2Bits hpDegU wU hpTable (false :: encodeNatUnary (List.replicate z true)) (false :: encodeNatUnary (List.replicate wIdx true))))
            (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs (false :: encodeNatUnary (List.replicate wIdx true)))
              (signedMulBits (signedAddBits (signedMulBits MWord (false :: encodeNatUnary (List.replicate z true))) aWord)
                (evalPoly1Bits rDegU wU a1Coeffs (false :: encodeNatUnary (List.replicate wIdx true))))))) = true := by
        intro wIdx _
        apply signedEqBits_true_of_eq
        simp only [signedMulBits_val, signedAddBits_val, evalPoly2Bits_val, evalRBits_val,
          ← poly1FromTable_eval, signedBitsVal_encodeNatUnary_enc, List.length_replicate,
          wU, rDegU, hscale, hD, hM, ha, hb, hlam, hT, hHP, hA0_eq, hA1_eq]
        linarith [hremT (z : ℤ) (wIdx : ℤ)]
      rw [if_pos hall_w]; rfl
    rw [if_pos hall]; rfl
  · rcases hnc with hA0_pos | hA1_ne
    · apply boolOr_isBitTrue_left
      have hdep : ∀ u v : List Bool, u.length = v.length →
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: u)))) =
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: v)))) := by
        intro u v huv
        rw [sliceAt_length_dep wU wU a0Coeffs (true :: u) (true :: v) rfl (by simp [huv])]
      rw [existsRange_eq _ _ hdep]
      have hex : ∃ k < rDegU.length,
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: List.replicate k true)))) = true := by
        refine ⟨A0.natDegree - 1, by simp only [rDegU, List.length_replicate]; omega, ?_⟩
        have hidx : A0.natDegree < ((List.range (rDeg + 1)).map (fun k => A0.coeff k)).length := by
          simp only [List.length_map, List.length_range]; omega
        have hsl : sliceAt wU a0Coeffs (true :: List.replicate (A0.natDegree - 1) true) =
            intToSignedWord W (((List.range (rDeg + 1)).map (fun k => A0.coeff k))[A0.natDegree]'hidx) := by
          have hrep : (true :: List.replicate (A0.natDegree - 1) true).length =
              (List.replicate A0.natDegree true).length := by simp; omega
          rw [sliceAt_length_dep wU wU a0Coeffs _ (List.replicate A0.natDegree true) rfl hrep]
          exact sliceAt_packSignedTable W _ A0.natDegree hidx
        rw [hsl, signedIsZeroBits_eq, intToSignedWord_val W _ (by
          simp only [List.getElem_map, List.getElem_range]
          exact hA0_W A0.natDegree hA0_deg)]
        simp only [List.getElem_map, List.getElem_range]
        have hne : A0.coeff A0.natDegree ≠ 0 := by
          intro h0
          have hA00 : A0 = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
          rw [hA00, Polynomial.natDegree_zero] at hA0_pos
          omega
        rw [if_neg hne]; rfl
      rw [if_pos hex]; rfl
    · apply boolOr_isBitTrue_right
      have hdep : ∀ u v : List Bool, u.length = v.length →
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a1Coeffs u))) =
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a1Coeffs v))) := by
        intro u v huv
        rw [sliceAt_length_dep wU wU a1Coeffs u v rfl huv]
      rw [existsRange_eq _ _ hdep]
      have hex : ∃ k < (true :: rDegU).length,
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a1Coeffs (List.replicate k true)))) = true := by
        refine ⟨A1.natDegree, by simp only [rDegU, List.length_cons, List.length_replicate]; omega, ?_⟩
        have hidx : A1.natDegree < ((List.range (rDeg + 1)).map (fun k => A1.coeff k)).length := by
          simp only [List.length_map, List.length_range]; omega
        have hsl : sliceAt wU a1Coeffs (List.replicate A1.natDegree true) =
            intToSignedWord W (((List.range (rDeg + 1)).map (fun k => A1.coeff k))[A1.natDegree]'hidx) :=
          sliceAt_packSignedTable W _ A1.natDegree hidx
        rw [hsl, signedIsZeroBits_eq, intToSignedWord_val W _ (by
          simp only [List.getElem_map, List.getElem_range]
          exact hA1_W A1.natDegree hA1_deg)]
        simp only [List.getElem_map, List.getElem_range]
        have hne : A1.coeff A1.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA1_ne
        rw [if_neg hne]; rfl
      rw [if_pos hex]; rfl

private theorem pellConicVerifyBitsRaw_unpack
    (x dU wU table DWord qWord MWord aWord bWord lamWord
     mU pTable qTable cWord hDegU hTable
     pickQBits scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs dagW : List Bool) :
    pellConicVerifyBitsRaw x
      (packPair (packPair dU (packPair wU (packPair table (packPair DWord
        (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord))))))))
      (packPair (packPair mU (packPair pTable (packPair qTable
        (packPair cWord (packPair hDegU hTable)))))
      (packPair (packPair pickQBits (packPair scaleWord (packPair hpDegU
        (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs))))))
      dagW))) =
    boolAnd (boolAnd (bitsEq (reencodeDenseFromTable dU wU table) x) (topRowNonzero dU wU table))
      (boolAnd (boolAnd (signedPosBits DWord)
        (boolAnd (signedLtBits (signedMulBits qWord qWord) DWord)
        (boolAnd (signedLtBits DWord (signedMulBits (signedAddBits qWord signedOneWord) (signedAddBits qWord signedOneWord)))
        (boolAnd (signedPosBits MWord)
        (boolAnd (boolNot (signedIsZeroBits lamWord))
        (boolAnd (boolNot (signedIsZeroBits cWord))
                 (boolNot (signedIsZeroBits scaleWord))))))))
      (boolAnd (pellDivGridCheck dU wU table DWord MWord aWord bWord lamWord
          mU pTable qTable cWord hDegU hTable)
      (boolAnd (match pickQBits with
          | true :: _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
              mU qTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs
          | _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
              mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs)
        (lagariasDagVerifyBitsRaw wU DWord MWord aWord bWord lamWord dagW)))) := by
  unfold pellConicVerifyBitsRaw
  extract_lets headBlock rMain1 paramBlock rMain2 remBlock dagW'
    dU' h1 wU' h2 table' h3 DWord' h4 qWord' h5 MWord' h6 aWord' h7 bWord' lamWord'
    mU' p1 pTable' p2 qTable' p3 cWord' p4 hDegU' hTable'
    pickQ' rb1 scaleWord' rb2 hpDegU' rb3 hpTable' rb4 rDegU' rb5 a0Coeffs' a1Coeffs'
    encOk qPlus1 paramOk divOk remOk dagOk
  have e_head : headBlock = packPair dU (packPair wU (packPair table (packPair DWord
      (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord))))))) := unpackFst_packPair _ _
  have e_rm1 : rMain1 = packPair (packPair mU (packPair pTable (packPair qTable
      (packPair cWord (packPair hDegU hTable)))))
      (packPair (packPair pickQBits (packPair scaleWord (packPair hpDegU
        (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs)))))) dagW) := unpackSnd_packPair _ _
  have e_param : paramBlock = packPair mU (packPair pTable (packPair qTable
      (packPair cWord (packPair hDegU hTable)))) := by rw [show paramBlock = unpackFst rMain1 from rfl, e_rm1, unpackFst_packPair]
  have e_rm2 : rMain2 = packPair (packPair pickQBits (packPair scaleWord (packPair hpDegU
      (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs)))))) dagW := by
    rw [show rMain2 = unpackSnd rMain1 from rfl, e_rm1, unpackSnd_packPair]
  have e_rem : remBlock = packPair pickQBits (packPair scaleWord (packPair hpDegU
      (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs))))) := by
    rw [show remBlock = unpackFst rMain2 from rfl, e_rm2, unpackFst_packPair]
  have e_dag : dagW' = dagW := by rw [show dagW' = unpackSnd rMain2 from rfl, e_rm2, unpackSnd_packPair]
  -- headBlock fields
  have e_dU : dU' = dU := by rw [show dU' = unpackFst headBlock from rfl, e_head, unpackFst_packPair]
  have e_h1 : h1 = packPair wU (packPair table (packPair DWord (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord)))))) := by
    rw [show h1 = unpackSnd headBlock from rfl, e_head, unpackSnd_packPair]
  have e_wU : wU' = wU := by rw [show wU' = unpackFst h1 from rfl, e_h1, unpackFst_packPair]
  have e_h2 : h2 = packPair table (packPair DWord (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord))))) := by
    rw [show h2 = unpackSnd h1 from rfl, e_h1, unpackSnd_packPair]
  have e_tab : table' = table := by rw [show table' = unpackFst h2 from rfl, e_h2, unpackFst_packPair]
  have e_h3 : h3 = packPair DWord (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord)))) := by
    rw [show h3 = unpackSnd h2 from rfl, e_h2, unpackSnd_packPair]
  have e_D : DWord' = DWord := by rw [show DWord' = unpackFst h3 from rfl, e_h3, unpackFst_packPair]
  have e_h4 : h4 = packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord))) := by
    rw [show h4 = unpackSnd h3 from rfl, e_h3, unpackSnd_packPair]
  have e_q : qWord' = qWord := by rw [show qWord' = unpackFst h4 from rfl, e_h4, unpackFst_packPair]
  have e_h5 : h5 = packPair MWord (packPair aWord (packPair bWord lamWord)) := by
    rw [show h5 = unpackSnd h4 from rfl, e_h4, unpackSnd_packPair]
  have e_M : MWord' = MWord := by rw [show MWord' = unpackFst h5 from rfl, e_h5, unpackFst_packPair]
  have e_h6 : h6 = packPair aWord (packPair bWord lamWord) := by
    rw [show h6 = unpackSnd h5 from rfl, e_h5, unpackSnd_packPair]
  have e_a : aWord' = aWord := by rw [show aWord' = unpackFst h6 from rfl, e_h6, unpackFst_packPair]
  have e_h7 : h7 = packPair bWord lamWord := by
    rw [show h7 = unpackSnd h6 from rfl, e_h6, unpackSnd_packPair]
  have e_b : bWord' = bWord := by rw [show bWord' = unpackFst h7 from rfl, e_h7, unpackFst_packPair]
  have e_lam : lamWord' = lamWord := by rw [show lamWord' = unpackSnd h7 from rfl, e_h7, unpackSnd_packPair]
  -- paramBlock fields
  have e_mU : mU' = mU := by rw [show mU' = unpackFst paramBlock from rfl, e_param, unpackFst_packPair]
  have e_p1 : p1 = packPair pTable (packPair qTable (packPair cWord (packPair hDegU hTable))) := by
    rw [show p1 = unpackSnd paramBlock from rfl, e_param, unpackSnd_packPair]
  have e_pT : pTable' = pTable := by rw [show pTable' = unpackFst p1 from rfl, e_p1, unpackFst_packPair]
  have e_p2 : p2 = packPair qTable (packPair cWord (packPair hDegU hTable)) := by
    rw [show p2 = unpackSnd p1 from rfl, e_p1, unpackSnd_packPair]
  have e_qT : qTable' = qTable := by rw [show qTable' = unpackFst p2 from rfl, e_p2, unpackFst_packPair]
  have e_p3 : p3 = packPair cWord (packPair hDegU hTable) := by
    rw [show p3 = unpackSnd p2 from rfl, e_p2, unpackSnd_packPair]
  have e_c : cWord' = cWord := by rw [show cWord' = unpackFst p3 from rfl, e_p3, unpackFst_packPair]
  have e_p4 : p4 = packPair hDegU hTable := by
    rw [show p4 = unpackSnd p3 from rfl, e_p3, unpackSnd_packPair]
  have e_hD : hDegU' = hDegU := by rw [show hDegU' = unpackFst p4 from rfl, e_p4, unpackFst_packPair]
  have e_hT : hTable' = hTable := by rw [show hTable' = unpackSnd p4 from rfl, e_p4, unpackSnd_packPair]
  -- remBlock fields
  have e_pick : pickQ' = pickQBits := by rw [show pickQ' = unpackFst remBlock from rfl, e_rem, unpackFst_packPair]
  have e_rb1 : rb1 = packPair scaleWord (packPair hpDegU (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs)))) := by
    rw [show rb1 = unpackSnd remBlock from rfl, e_rem, unpackSnd_packPair]
  have e_sc : scaleWord' = scaleWord := by rw [show scaleWord' = unpackFst rb1 from rfl, e_rb1, unpackFst_packPair]
  have e_rb2 : rb2 = packPair hpDegU (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs))) := by
    rw [show rb2 = unpackSnd rb1 from rfl, e_rb1, unpackSnd_packPair]
  have e_hpD : hpDegU' = hpDegU := by rw [show hpDegU' = unpackFst rb2 from rfl, e_rb2, unpackFst_packPair]
  have e_rb3 : rb3 = packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs)) := by
    rw [show rb3 = unpackSnd rb2 from rfl, e_rb2, unpackSnd_packPair]
  have e_hpT : hpTable' = hpTable := by rw [show hpTable' = unpackFst rb3 from rfl, e_rb3, unpackFst_packPair]
  have e_rb4 : rb4 = packPair rDegU (packPair a0Coeffs a1Coeffs) := by
    rw [show rb4 = unpackSnd rb3 from rfl, e_rb3, unpackSnd_packPair]
  have e_rD : rDegU' = rDegU := by rw [show rDegU' = unpackFst rb4 from rfl, e_rb4, unpackFst_packPair]
  have e_rb5 : rb5 = packPair a0Coeffs a1Coeffs := by
    rw [show rb5 = unpackSnd rb4 from rfl, e_rb4, unpackSnd_packPair]
  have e_a0 : a0Coeffs' = a0Coeffs := by rw [show a0Coeffs' = unpackFst rb5 from rfl, e_rb5, unpackFst_packPair]
  have e_a1 : a1Coeffs' = a1Coeffs := by rw [show a1Coeffs' = unpackSnd rb5 from rfl, e_rb5, unpackSnd_packPair]
  dsimp only [encOk, qPlus1, paramOk, divOk, remOk, dagOk]
  rw [e_dU, e_wU, e_tab, e_D, e_q, e_M, e_a, e_b, e_lam,
      e_mU, e_pT, e_qT, e_c, e_hD, e_hT,
      e_pick, e_sc, e_hpD, e_hpT, e_rD, e_a0, e_a1, e_dag]
  cases pickQBits <;> rfl

/-- Completeness of `pellConicVerifyBits` on `encodePellWitness`. -/
theorem pellConicVerifyBits_encodePellWitness (f : IntBivPoly) (pw : PellWitnessData f) :
    pellConicVerifyBits (Smale5.encodeDense f) (encodePellWitness f pw) = true := by
  unfold pellConicVerifyBits encodePellWitness
  extract_lets d W dU wU table DWord qWord MWord aWord bWord lamWord headBlock
    mU pTable qTable cWord hDegU hTable paramBlock
    pickQBits scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs remBlock dagW
  change isBitTrue (pellConicVerifyBitsRaw (Smale5.encodeDense f)
    (packPair (packPair dU (packPair wU (packPair table (packPair DWord
      (packPair qWord (packPair MWord (packPair aWord (packPair bWord lamWord))))))))
    (packPair (packPair mU (packPair pTable (packPair qTable
      (packPair cWord (packPair hDegU hTable)))))
    (packPair (packPair pickQBits (packPair scaleWord (packPair hpDegU
      (packPair hpTable (packPair rDegU (packPair a0Coeffs a1Coeffs))))))
    dagW)))) = true
  rw [pellConicVerifyBitsRaw_unpack]
  have hWf_len : (Smale5.encodeDense f).length ≤ W := le_max_left _ _
  have hWf_tri : ∀ p ∈ Smale5.triCoords d, (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ W :=
    fun p hp => (coeffIJ_size_le_encodeDense_length f p hp).trans hWf_len
  have hWf : ∀ i j, i + j ≤ d → (Smale5.coeffIJ f i j).natAbs.size ≤ W := by
    intro i j hij
    refine hWf_tri (i, j) ?_
    unfold Smale5.triCoords
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i + j, by omega, i, by omega, by ext <;> simp⟩
  have hWsc : max pw.D.natAbs.size (max pw.q.natAbs.size (max pw.M.natAbs.size
      (max pw.a.natAbs.size (max pw.b.natAbs.size (max pw.lam.natAbs.size
      (max pw.c.natAbs.size pw.scale.natAbs.size)))))) ≤ W :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hWpoly : max (poly2BitWidth pw.m pw.P) (max (poly2BitWidth pw.m pw.Q)
      (max (poly2BitWidth pw.hDeg pw.H) (max (poly2BitWidth pw.hpDeg pw.HP)
      (max (poly1BitWidth pw.rDeg pw.A0) (poly1BitWidth pw.rDeg pw.A1))))) ≤ W :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hWdag : pw.dag.maxWidth ≤ W :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hD : signedBitsVal DWord = pw.D := intToSignedWord_val W pw.D ((le_max_left _ _).trans hWsc)
  have hq : signedBitsVal qWord = pw.q := intToSignedWord_val W pw.q (((le_max_left _ _).trans (le_max_right _ _)).trans hWsc)
  have hM : signedBitsVal MWord = pw.M := intToSignedWord_val W pw.M (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hWsc)
  have ha : signedBitsVal aWord = pw.a := intToSignedWord_val W pw.a (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hWsc)
  have hb : signedBitsVal bWord = pw.b := intToSignedWord_val W pw.b (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans hWsc)
  have hlam : signedBitsVal lamWord = pw.lam := intToSignedWord_val W pw.lam (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hWsc)
  have hc : signedBitsVal cWord = pw.c := intToSignedWord_val W pw.c (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hWsc)
  have hscale : signedBitsVal scaleWord = pw.scale := intToSignedWord_val W pw.scale (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))).trans hWsc)
  have hf_eq : polyFromTable dU.length wU.length table = f := by
    simp only [dU, wU, List.length_replicate]
    exact polyFromTable_packPoly2Table d W f (le_refl d) hWf
  have hP_eq : polyFromTable mU.length wU.length pTable = pw.P := by
    simp only [mU, wU, List.length_replicate]
    exact polyFromTable_packPoly2Table pw.m W pw.P pw.hP_deg (fun i j hij =>
      (poly2_coeff_size_le_bitWidth pw.m i j pw.P hij).trans ((le_max_left _ _).trans hWpoly))
  have hQ_eq : polyFromTable mU.length wU.length qTable = pw.Q := by
    simp only [mU, wU, List.length_replicate]
    exact polyFromTable_packPoly2Table pw.m W pw.Q pw.hQ_deg (fun i j hij =>
      (poly2_coeff_size_le_bitWidth pw.m i j pw.Q hij).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans hWpoly))
  have hH_eq : polyFromTable hDegU.length wU.length hTable = pw.H := by
    simp only [hDegU, wU, List.length_replicate]
    exact polyFromTable_packPoly2Table pw.hDeg W pw.H pw.hH_deg (fun i j hij =>
      (poly2_coeff_size_le_bitWidth pw.hDeg i j pw.H hij).trans
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hWpoly))
  have hHP_eq : polyFromTable hpDegU.length wU.length hpTable = pw.HP := by
    simp only [hpDegU, wU, List.length_replicate]
    exact polyFromTable_packPoly2Table pw.hpDeg W pw.HP pw.hHP_deg (fun i j hij =>
      (poly2_coeff_size_le_bitWidth pw.hpDeg i j pw.HP hij).trans
        (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hWpoly))
  have hA0_W : ∀ k ≤ pw.rDeg, (pw.A0.coeff k).natAbs.size ≤ W := fun k hk =>
    (poly1_coeff_size_le_bitWidth pw.rDeg k pw.A0 hk).trans
      (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hWpoly)
  have hA1_W : ∀ k ≤ pw.rDeg, (pw.A1.coeff k).natAbs.size ≤ W := fun k hk =>
    (poly1_coeff_size_le_bitWidth pw.rDeg k pw.A1 hk).trans
      (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hWpoly)
  have hencOk : isBitTrue (boolAnd (bitsEq (reencodeDenseFromTable dU wU table) (Smale5.encodeDense f))
      (topRowNonzero dU wU table)) = true := by
    apply boolAnd_isBitTrue
    · rw [bitsEq_eq, packDenseTable_reencode W f hWf_tri]; simp [isBitTrue]
    · rw [packDenseTable_topRowNonzero W f hWf_tri]; rfl
  have hparamOk : isBitTrue (boolAnd (signedPosBits DWord)
      (boolAnd (signedLtBits (signedMulBits qWord qWord) DWord)
      (boolAnd (signedLtBits DWord (signedMulBits (signedAddBits qWord signedOneWord) (signedAddBits qWord signedOneWord)))
      (boolAnd (signedPosBits MWord)
      (boolAnd (boolNot (signedIsZeroBits lamWord))
      (boolAnd (boolNot (signedIsZeroBits cWord))
               (boolNot (signedIsZeroBits scaleWord)))))))) = true := by
    have h1 : isBitTrue (signedPosBits DWord) = true := by
      rw [signedPosBits_eq, hD, if_pos pw.hD_pos]; rfl
    have h2 : isBitTrue (signedLtBits (signedMulBits qWord qWord) DWord) = true := by
      rw [signedLtBits_eq, signedMulBits_val, hq, hD, if_pos (by nlinarith [pw.hq_lo])]; rfl
    have h3 : isBitTrue (signedLtBits DWord (signedMulBits (signedAddBits qWord signedOneWord)
        (signedAddBits qWord signedOneWord))) = true := by
      rw [signedLtBits_eq, signedMulBits_val, signedAddBits_val, hq, signedOneWord_val, hD,
          if_pos (by nlinarith [pw.hq_hi])]; rfl
    have h4 : isBitTrue (signedPosBits MWord) = true := by
      rw [signedPosBits_eq, hM, if_pos pw.hM_pos]; rfl
    have h5 : isBitTrue (boolNot (signedIsZeroBits lamWord)) = true := by
      rw [signedIsZeroBits_eq, hlam, if_neg pw.hlam_ne]; rfl
    have h6 : isBitTrue (boolNot (signedIsZeroBits cWord)) = true := by
      rw [signedIsZeroBits_eq, hc, if_neg pw.hc_ne]; rfl
    have h7 : isBitTrue (boolNot (signedIsZeroBits scaleWord)) = true := by
      rw [signedIsZeroBits_eq, hscale, if_neg pw.hscale_ne]; rfl
    exact boolAnd_isBitTrue _ _ h1 (boolAnd_isBitTrue _ _ h2 (boolAnd_isBitTrue _ _ h3
      (boolAnd_isBitTrue _ _ h4 (boolAnd_isBitTrue _ _ h5 (boolAnd_isBitTrue _ _ h6 h7)))))
  have hdivOk := pellDivGridCheck_of_eval_eq dU wU table DWord MWord aWord bWord lamWord
    mU pTable qTable cWord hDegU hTable f pw.P pw.Q pw.H pw.D pw.M pw.a pw.b pw.lam pw.c
    hf_eq hP_eq hQ_eq hH_eq hD hM ha hb hlam hc pw.hdiv
  have hremOk : isBitTrue (match (if pw.pickQ then [true] else []) with
      | true :: _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
          mU qTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs
      | _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
          mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs) = true := by
    cases hpq : pw.pickQ with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact pellPseudoRemGridCheck_of_eval_eq W DWord MWord aWord bWord lamWord mU pTable
        scaleWord hpDegU hpTable pw.rDeg pw.P pw.HP pw.A0 pw.A1 pw.D pw.M pw.a pw.b pw.lam pw.scale
        (by simpa [wU] using hP_eq) (by simpa [wU] using hHP_eq) pw.hA0_deg pw.hA1_deg hA0_W hA1_W
        hD hM ha hb hlam hscale pw.hnc (by simpa [hpq] using pw.hrem)
    | true =>
      simp only [↓reduceIte]
      exact pellPseudoRemGridCheck_of_eval_eq W DWord MWord aWord bWord lamWord mU qTable
        scaleWord hpDegU hpTable pw.rDeg pw.Q pw.HP pw.A0 pw.A1 pw.D pw.M pw.a pw.b pw.lam pw.scale
        (by simpa [wU] using hQ_eq) (by simpa [wU] using hHP_eq) pw.hA0_deg pw.hA1_deg hA0_W hA1_W
        hD hM ha hb hlam hscale pw.hnc (by simpa [hpq] using pw.hrem)
  have hdagOk : isBitTrue (lagariasDagVerifyBitsRaw wU DWord MWord aWord bWord lamWord
      (encodeLagariasDagWitness W pw.dag)) = true :=
    lagariasDagVerifyBits_encodeLagariasDagWitness W pw.dag DWord MWord aWord bWord lamWord
      hD hM ha hb hlam hWdag
  exact boolAnd_isBitTrue _ _ hencOk
    (boolAnd_isBitTrue _ _ hparamOk
    (boolAnd_isBitTrue _ _ hdivOk
    (boolAnd_isBitTrue _ _ hremOk hdagOk)))

/-- Polynomial length bound for an encoded Pell conic witness. -/
theorem encodePellWitness_length_le (f : IntBivPoly) (pw : PellWitnessData f) :
    (encodePellWitness f pw).length ≤
      4 * ((f.totalDegree + 1) * (f.totalDegree + 2) +
           2 * (pw.m + 1) * (pw.m + 2) +
           (pw.hDeg + 1) * (pw.hDeg + 2) +
           (pw.hpDeg + 1) * (pw.hpDeg + 2) +
           2 * (pw.rDeg + 1) +
           16 * (pw.dag.dagLen + 1) + 20) * (pw.width + 1) +
      8 * (pw.dag.dagLen + 1) * pw.dag.dagLen +
      4 * (f.totalDegree + pw.m + pw.hDeg + pw.hpDeg + pw.rDeg) + 128 := by
  unfold encodePellWitness
  dsimp only
  have htab_eq : packDenseTable pw.width f = packPoly2Table f.totalDegree pw.width f := rfl
  have htab_le : (packDenseTable pw.width f).length ≤ (f.totalDegree + 1) * (f.totalDegree + 2) * (pw.width + 1) := by
    rw [htab_eq, packPoly2Table_length]
    exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hp_le : (packPoly2Table pw.m pw.width pw.P).length ≤ (pw.m + 1) * (pw.m + 2) * (pw.width + 1) := by
    rw [packPoly2Table_length]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hq_le : (packPoly2Table pw.m pw.width pw.Q).length ≤ (pw.m + 1) * (pw.m + 2) * (pw.width + 1) := by
    rw [packPoly2Table_length]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hh_le : (packPoly2Table pw.hDeg pw.width pw.H).length ≤ (pw.hDeg + 1) * (pw.hDeg + 2) * (pw.width + 1) := by
    rw [packPoly2Table_length]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hhp_le : (packPoly2Table pw.hpDeg pw.width pw.HP).length ≤ (pw.hpDeg + 1) * (pw.hpDeg + 2) * (pw.width + 1) := by
    rw [packPoly2Table_length]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have hdag_le := encodeLagariasDagWitness_length_le pw.width pw.dag
  have hpick_le : (if pw.pickQ then [true] else ([] : List Bool)).length ≤ 1 := by
    cases pw.pickQ <;> simp
  simp only [packPair_length, List.length_replicate, intToSignedWord_length, packPoly1Table_length]
  nlinarith

end Smale5.Machine
