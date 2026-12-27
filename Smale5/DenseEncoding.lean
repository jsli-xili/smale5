/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions

/-! # Dense binary encoding

The input lists all coefficients up to the total degree, including zeros. The decoder
checks the degree and rejects noncanonical encodings. The round-trip and length bounds
relate bit strings to the paper's size measure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5

/-! ### Prefix-free canonical binary encoding for `ℕ` and `ℤ` -/

/-- Prefix-free LSB-first encoding of `n : ℕ`:
each binary digit `b` is written as `[false, b]`, terminated by `[true, true]`. -/
def encodeNatBits (n : ℕ) : List Bool :=
  if _h : n = 0 then
    [true, true]
  else
    [false, decide (n % 2 = 1)] ++ encodeNatBits (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Canonical decoder for `encodeNatBits`, rejecting leading zeros and malformed streams. -/
def decodeNatBits : List Bool → Option (ℕ × List Bool)
  | true :: true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatBits rest with
      | some (q, rem) =>
          if q = 0 ∧ b = false then none
          else some (2 * q + (if b then 1 else 0), rem)
      | none => none
  | _ => none

theorem decodeNatBits_encodeNatBits (n : ℕ) (rest : List Bool) :
    decodeNatBits (encodeNatBits n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold encodeNatBits
    split_ifs with h0
    · subst h0
      simp [decodeNatBits]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      simp only [List.cons_append, List.nil_append, decodeNatBits]
      rw [ih (n / 2) hlt]
      have hne : ¬ (n / 2 = 0 ∧ decide (n % 2 = 1) = false) := by
        rintro ⟨hq, hb⟩
        have hmod0 : n % 2 = 0 := by
          have : n % 2 ≠ 1 := by simpa using hb
          omega
        omega
      simp only [hne, ↓reduceIte]
      congr 2
      by_cases hmod : n % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega

theorem encodeNatBits_length (n : ℕ) :
    (encodeNatBits n).length = 2 * n.size + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold encodeNatBits
    split_ifs with h0
    · subst h0
      simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by decide)
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [ih (n / 2) hlt]
      have hsize : n.size = (n / 2).size + 1 := by
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          by_cases hmod : n % 2 = 1
          · simp [Nat.bit, hmod]; omega
          · simp [Nat.bit, hmod]; omega
        have hsb := Nat.size_bit (b := decide (n % 2 = 1)) (n := n / 2) (by rw [hbit]; exact h0)
        rw [hbit] at hsb
        exact hsb
      omega

/-- Prefix-free canonical encoding of `a : ℤ`: sign bit (`true` iff `a < 0`) followed by
`encodeNatBits a.natAbs`. -/
def encodeIntBits (a : ℤ) : List Bool :=
  decide (a < 0) :: encodeNatBits a.natAbs

/-- Canonical decoder for `encodeIntBits`, rejecting `-0`. -/
def decodeIntBits : List Bool → Option (ℤ × List Bool)
  | neg :: rest =>
      match decodeNatBits rest with
      | some (n, rem) =>
          if neg = true ∧ n = 0 then none
          else some (if neg then -(n : ℤ) else (n : ℤ), rem)
      | none => none
  | [] => none

theorem decodeIntBits_encodeIntBits (a : ℤ) (rest : List Bool) :
    decodeIntBits (encodeIntBits a ++ rest) = some (a, rest) := by
  unfold encodeIntBits
  simp only [List.cons_append, decodeIntBits]
  rw [decodeNatBits_encodeNatBits]
  by_cases hneg : a < 0
  · have hna : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_lt hneg)
    simp only [decide_eq_true_eq.mpr hneg, hna, and_false, ↓reduceIte]
    congr 2
    omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, false_and, ↓reduceIte]
    congr 2
    omega

theorem encodeIntBits_length (a : ℤ) :
    (encodeIntBits a).length = 2 * a.natAbs.size + 3 := by
  unfold encodeIntBits
  simp [encodeNatBits_length]

/-! ### Triangular total-degree coordinate order and dense polynomial encoding -/

/-- Coordinates `(i, k - i)` for `0 ≤ k ≤ d` and `0 ≤ i ≤ k`, in total-degree order. -/
def triCoords (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d + 1)).flatMap (fun k => (List.range (k + 1)).map (fun i => (i, k - i)))

/-- Encode a list of integer coefficients sequentially. -/
def encodeIntList (cs : List ℤ) : List Bool :=
  cs.flatMap encodeIntBits

/-- Decode exactly `m` signed integers from a bit stream. -/
def decodeIntList : ℕ → List Bool → Option (List ℤ × List Bool)
  | 0, bits => some ([], bits)
  | m + 1, bits =>
      match decodeIntBits bits with
      | some (a, rem1) =>
          match decodeIntList m rem1 with
          | some (as, rem2) => some (a :: as, rem2)
          | none => none
      | none => none

theorem decodeIntList_encodeIntList (cs : List ℤ) (rest : List Bool) :
    decodeIntList cs.length (encodeIntList cs ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => simp [encodeIntList, decodeIntList]
  | cons a tl ih =>
    simp only [List.length_cons, encodeIntList, List.flatMap_cons, List.append_assoc, decodeIntList]
    rw [decodeIntBits_encodeIntBits]
    change (match decodeIntList tl.length (encodeIntList tl ++ rest) with
      | some (as, rem2) => some (a :: as, rem2)
      | none => none) = some (a :: tl, rest)
    rw [ih]

/-- Build an `IntBivPoly` from a list of `((i, j), c)` pairs. -/
noncomputable def polyFromPairs (ps : List ((ℕ × ℕ) × ℤ)) : IntBivPoly :=
  ps.foldr (fun p acc => MvPolynomial.monomial (monomialExp p.1.1 p.1.2) p.2 + acc) 0

/-- Canonical dense total-degree triangular binary encoding of `f ∈ ℤ[X, Y]`. -/
noncomputable def encodeDense (f : IntBivPoly) : List Bool :=
  let d := f.totalDegree
  encodeNatBits d ++ encodeIntList ((triCoords d).map (fun p => coeffIJ f p.1 p.2))

/-- Total canonical decoder for dense bivariate integer polynomials.
Rejects malformed streams, trailing bits, and non-canonical padded degrees. -/
noncomputable def decodeDense (bits : List Bool) : Option IntBivPoly :=
  match decodeNatBits bits with
  | some (d, rem1) =>
      let coords := triCoords d
      match decodeIntList coords.length rem1 with
      | some (cs, []) =>
          let f := polyFromPairs (coords.zip cs)
          if f.totalDegree = d then some f else none
      | _ => none
  | none => none

private theorem triCoords_nodup (d : ℕ) : (triCoords d).Nodup := by
  unfold triCoords
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro k _
    exact (List.nodup_range).map (fun a b hab => (Prod.mk.inj hab).1)
  · exact (List.nodup_range).pairwise_of_forall_ne (fun k₁ _ k₂ _ hne => by
      intro p hp₁ hp₂
      simp only [List.mem_map, List.mem_range] at hp₁ hp₂
      rcases hp₁ with ⟨i₁, hi₁, rfl⟩
      rcases hp₂ with ⟨i₂, hi₂, hEq⟩
      have h1 : i₂ = i₁ := (Prod.mk.inj hEq).1
      have h2 : k₂ - i₂ = k₁ - i₁ := (Prod.mk.inj hEq).2
      omega)

private theorem mem_triCoords_iff (d i j : ℕ) :
    (i, j) ∈ triCoords d ↔ i + j ≤ d := by
  unfold triCoords
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨k, hk, i', hi', hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    omega
  · intro hij
    refine ⟨i + j, by omega, i, by omega, ?_⟩
    exact Prod.ext rfl (by omega)

private theorem coeff_polyFromPairs_of_nodup
    (coords : List (ℕ × ℕ)) (hnd : coords.Nodup) (f : IntBivPoly) (e : Fin 2 →₀ ℕ) :
    (polyFromPairs (coords.zip (coords.map (fun p => coeffIJ f p.1 p.2)))).coeff e =
      if (e 0, e 1) ∈ coords then f.coeff e else 0 := by
  induction coords with
  | nil =>
    simp [polyFromPairs]
  | cons p tl ih =>
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hp_not : p ∉ tl := (List.nodup_cons.mp hnd).1
    simp only [List.map_cons, List.zip_cons_cons, polyFromPairs, List.foldr_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_monomial]
    have hrest := ih hnd_tl
    change (if monomialExp p.1 p.2 = e then coeffIJ f p.1 p.2 else 0) +
      (polyFromPairs (tl.zip (tl.map (fun q => coeffIJ f q.1 q.2)))).coeff e =
      if (e 0, e 1) ∈ p :: tl then f.coeff e else 0
    rw [hrest]
    have heq : monomialExp p.1 p.2 = e ↔ (e 0, e 1) = p := by
      constructor
      · intro h
        have h0 : (monomialExp p.1 p.2) 0 = e 0 := congrArg (fun g => g 0) h
        have h1 : (monomialExp p.1 p.2) 1 = e 1 := congrArg (fun g => g 1) h
        simp [monomialExp] at h0 h1
        exact Prod.ext h0.symm h1.symm
      · intro h
        ext x
        fin_cases x
        · simp [monomialExp, (Prod.mk.inj h).1]
        · simp [monomialExp, (Prod.mk.inj h).2]
    by_cases hpe : (e 0, e 1) = p
    · have hm : monomialExp p.1 p.2 = e := heq.mpr hpe
      simp [hm, hpe, hp_not, coeffIJ]
    · have hm : monomialExp p.1 p.2 ≠ e := mt heq.mp hpe
      simp [hm, hpe]

private theorem polyFromPairs_triCoords_eq (f : IntBivPoly) :
    polyFromPairs ((triCoords f.totalDegree).zip
      ((triCoords f.totalDegree).map (fun p => coeffIJ f p.1 p.2))) = f := by
  ext e
  rw [coeff_polyFromPairs_of_nodup (triCoords f.totalDegree) (triCoords_nodup f.totalDegree) f e]
  by_cases hmem : (e 0, e 1) ∈ triCoords f.totalDegree
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    by_contra hne
    have hsupp : e ∈ f.support := MvPolynomial.mem_support_iff.mpr (Ne.symm hne)
    have hdeg : e.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hsupp
    have hsum : e.sum (fun _ k => k) = e 0 + e 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [Fin.sum_univ_two]
    rw [hsum] at hdeg
    exact hmem ((mem_triCoords_iff f.totalDegree (e 0) (e 1)).mpr hdeg)

/-- Round-trip correctness of canonical dense encoding for all `f ∈ ℤ[X, Y]`. -/
theorem decodeDense_encodeDense (f : IntBivPoly) :
    decodeDense (encodeDense f) = some f := by
  unfold encodeDense decodeDense
  rw [decodeNatBits_encodeNatBits]
  simp only []
  have hlen : ((triCoords f.totalDegree).map (fun p => coeffIJ f p.1 p.2)).length =
      (triCoords f.totalDegree).length := List.length_map _
  rw [← hlen]
  have hdec := decodeIntList_encodeIntList ((triCoords f.totalDegree).map (fun p => coeffIJ f p.1 p.2)) []
  rw [List.append_nil] at hdec
  rw [hdec]
  simp [polyFromPairs_triCoords_eq]

/-- `encodeDense` is injective on `ℤ[X, Y]`. -/
theorem encodeDense_injective : Function.Injective encodeDense := by
  intro f g h
  have := congrArg decodeDense h
  rw [decodeDense_encodeDense, decodeDense_encodeDense] at this
  exact Option.some.inj this

/-! ### Linear equivalence between `(encodeDense f).length` and `denseSize f` -/

private theorem length_encodeIntList_eq (cs : List ℤ) :
    (encodeIntList cs).length = (cs.map (fun a => 2 * a.natAbs.size + 3)).sum := by
  induction cs with
  | nil => simp [encodeIntList]
  | cons a tl _ =>
    simp [encodeIntList, List.flatMap_cons, encodeIntBits_length]

private theorem list_sum_flatMap {α : Type} (l : List α) (h : α → List ℕ) :
    (l.flatMap h).sum = (l.map (fun x => (h x).sum)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_map_range_sum (n : ℕ) (h : ℕ → ℕ) :
    ((List.range n).map h).sum = ∑ k ∈ Finset.range n, h k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem sum_triCoords_eq (d : ℕ) (g : ℕ × ℕ → ℕ) :
    ((triCoords d).map g).sum =
      ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1), g (i, k - i) := by
  unfold triCoords
  rw [List.map_flatMap, list_sum_flatMap, list_map_range_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [List.map_map, list_map_range_sum]
  rfl

/-- Lower bound: the dense binary encoding length is at least `denseSize f`. -/
theorem denseSize_le_encodeDense_length (f : IntBivPoly) :
    denseSize f ≤ (encodeDense f).length := by
  unfold encodeDense denseSize
  rw [List.length_append, encodeNatBits_length, length_encodeIntList_eq, List.map_map]
  have hsum := sum_triCoords_eq f.totalDegree (fun p => 2 * (coeffIJ f p.1 p.2).natAbs.size + 3)
  change (∑ k ∈ Finset.range (f.totalDegree + 1),
    ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size)) ≤
    2 * f.totalDegree.size + 2 +
      ((triCoords f.totalDegree).map (fun p => 2 * (coeffIJ f p.1 p.2).natAbs.size + 3)).sum
  rw [hsum]
  dsimp only
  have hle :
      (∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size)) ≤
      (∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (2 * (coeffIJ f i (k - i)).natAbs.size + 3)) := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
    omega
  omega

/-- Upper bound: `(encodeDense f).length ≤ 5 * denseSize f + 2`, proving exact linear
(hence polynomial) equivalence with `s(f)`. -/
theorem encodeDense_length_le_denseSize (f : IntBivPoly) :
    (encodeDense f).length ≤ 5 * denseSize f + 2 := by
  unfold encodeDense denseSize
  rw [List.length_append, encodeNatBits_length, length_encodeIntList_eq, List.map_map]
  have hsum := sum_triCoords_eq f.totalDegree (fun p => 2 * (coeffIJ f p.1 p.2).natAbs.size + 3)
  change 2 * f.totalDegree.size + 2 +
    ((triCoords f.totalDegree).map (fun p => 2 * (coeffIJ f p.1 p.2).natAbs.size + 3)).sum ≤
    5 * (∑ k ∈ Finset.range (f.totalDegree + 1),
      ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size)) + 2
  rw [hsum]
  dsimp only
  have h1 :
      (∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (2 * (coeffIJ f i (k - i)).natAbs.size + 3)) ≤
      3 * (∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    omega
  have hd_le_size : f.totalDegree.size ≤ f.totalDegree + 1 := by
    have : f.totalDegree.size ≤ f.totalDegree := Nat.size_le.mpr (Nat.lt_two_pow_self)
    omega
  have hd_le_dense : f.totalDegree + 1 ≤
      ∑ k ∈ Finset.range (f.totalDegree + 1),
        ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size) := by
    calc
      f.totalDegree + 1 = ∑ _k ∈ Finset.range (f.totalDegree + 1), 1 := by simp
      _ ≤ ∑ k ∈ Finset.range (f.totalDegree + 1),
            ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ f i (k - i)).natAbs.size) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
          have := Finset.single_le_sum
            (f := fun i => 1 + (coeffIJ f i (k - i)).natAbs.size)
            (fun _ _ => Nat.zero_le _) h0
          omega
  omega

/-! ### Edge-case sanity checks -/

theorem decodeDense_nil : decodeDense [] = none := by
  simp [decodeDense, decodeNatBits]

theorem decodeDense_zero : decodeDense (encodeDense 0) = some 0 :=
  decodeDense_encodeDense 0

theorem decodeDense_const (c : ℤ) : decodeDense (encodeDense (MvPolynomial.C c)) = some (MvPolynomial.C c) :=
  decodeDense_encodeDense (MvPolynomial.C c)

theorem decodeDense_padded_zero_rejected :
    decodeDense (encodeNatBits 1 ++ encodeIntList [0, 0, 0]) = none := by
  unfold decodeDense
  rw [decodeNatBits_encodeNatBits]
  simp only []
  have hlen : (triCoords 1).length = ([0, 0, 0] : List ℤ).length := by decide
  rw [hlen]
  have hdec := decodeIntList_encodeIntList [0, 0, 0] []
  rw [List.append_nil] at hdec
  rw [hdec]
  have htri : triCoords 1 = [(0, 0), (0, 1), (1, 0)] := by decide
  have hzero : polyFromPairs ((triCoords 1).zip [0, 0, 0]) = 0 := by
    rw [htri]
    simp [polyFromPairs]
  simp [hzero]

/-! ### Formal languages for Theorems 1, 2, and Corollary 3 -/

/-- The language of densely encoded `f ∈ ℤ[X, Y]` with infinitely many integer zeros. -/
def InfinitudeLang : List Bool → Prop :=
  fun x => ∃ f : IntBivPoly, decodeDense x = some f ∧ HasInfinitelyManyIntZeros f

/-- The language of densely encoded `f ∈ ℤ[X, Y]` with finitely many integer zeros. -/
def FinitudeLang : List Bool → Prop :=
  fun x => ∃ f : IntBivPoly, decodeDense x = some f ∧ HasFinitelyManyIntZeros f

/-- The language of densely encoded `f ∈ ℤ[X, Y]` having at least one integer zero. -/
def FeasibilityLang : List Bool → Prop :=
  fun x => ∃ f : IntBivPoly, decodeDense x = some f ∧ HasIntZero f

/-- The promise set for Theorem 2: densely encoded `f ∈ ℤ[X, Y]` that are absolutely
irreducible and nonhyperbolic (`2g - 2 + r ≤ 0`). -/
def NonhyperbolicPromise : List Bool → Prop :=
  fun x => ∃ f : IntBivPoly, decodeDense x = some f ∧ IsAbsIrreducible f ∧ IsNonhyperbolic f

end Smale5
