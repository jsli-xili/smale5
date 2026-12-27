import Smale5.Machine.MachineVerifiers

/-! # Encoding mathematical witnesses

The encoders produce the bit strings used by the point, affine-line, Pell and Lagarias
verifiers.
-/

set_option autoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Bit-width helpers for univariate and bivariate polynomials -/

/-- Maximum coefficient bit-size of a univariate polynomial `P ∈ ℤ[t]` up to degree `m`. -/
def poly1BitWidth (m : ℕ) (P : Polynomial ℤ) : ℕ :=
  ((List.range (m + 1)).map (fun k => (P.coeff k).natAbs.size)).foldr max 1

private theorem le_foldr_max_of_mem {a : ℕ} {l : List ℕ} {init : ℕ} (h : a ∈ l) :
    a ≤ l.foldr max init := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

theorem poly1_coeff_size_le_bitWidth (m k : ℕ) (P : Polynomial ℤ) (hk : k ≤ m) :
    (P.coeff k).natAbs.size ≤ poly1BitWidth m P := by
  unfold poly1BitWidth
  apply le_foldr_max_of_mem
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-- Maximum coefficient bit-size of a bivariate polynomial `P ∈ ℤ[X, Y]` up to total degree `m`. -/
noncomputable def poly2BitWidth (m : ℕ) (P : IntBivPoly) : ℕ :=
  ((Smale5.triCoords m).map (fun p => (Smale5.coeffIJ P p.1 p.2).natAbs.size)).foldr max 1

theorem poly2_coeff_size_le_bitWidth (m i j : ℕ) (P : IntBivPoly) (hij : i + j ≤ m) :
    (Smale5.coeffIJ P i j).natAbs.size ≤ poly2BitWidth m P := by
  unfold poly2BitWidth
  apply le_foldr_max_of_mem
  refine List.mem_map.mpr ⟨(i, j), ?_, rfl⟩
  unfold Smale5.triCoords
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨i + j, by omega, i, by omega, by ext <;> simp⟩

/-- Pack a univariate polynomial `P ∈ ℤ[t]` of degree `≤ m` into a fixed-width signed table. -/
def packPoly1Table (m W : ℕ) (P : Polynomial ℤ) : List Bool :=
  packSignedTable W ((List.range (m + 1)).map (fun k => P.coeff k))

theorem packPoly1Table_length (m W : ℕ) (P : Polynomial ℤ) :
    (packPoly1Table m W P).length = (m + 1) * (W + 1) := by
  unfold packPoly1Table
  rw [packSignedTable_length, List.length_map, List.length_range]

theorem poly1FromTable_packPoly1Table (m W : ℕ) (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ m) (hW : ∀ k ≤ m, (P.coeff k).natAbs.size ≤ W) :
    poly1FromTable m (W + 1) (packPoly1Table m W P) = P := by
  ext k
  unfold poly1FromTable packPoly1Table
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hk
  · have hidx : k < ((List.range (m + 1)).map (fun k => P.coeff k)).length := by simp; omega
    have hslice := sliceAt_packSignedTable W ((List.range (m + 1)).map (fun k => P.coeff k)) k hidx
    rw [hslice]
    simp only [List.getElem_map, List.getElem_range]
    exact intToSignedWord_val W (P.coeff k) (hW k (by omega))
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Pack a bivariate polynomial `P ∈ ℤ[X, Y]` of total degree `≤ m` into a fixed-width signed table. -/
noncomputable def packPoly2Table (m W : ℕ) (P : IntBivPoly) : List Bool :=
  packSignedTable W ((Smale5.triCoords m).map (fun p => Smale5.coeffIJ P p.1 p.2))

theorem packPoly2Table_length (m W : ℕ) (P : IntBivPoly) :
    (packPoly2Table m W P).length = ((m + 1) * (m + 2) / 2) * (W + 1) := by
  unfold packPoly2Table
  rw [packSignedTable_length, List.length_map]
  have hlen : (Smale5.triCoords m).length = (m + 1) * (m + 2) / 2 := by
    induction m with
    | zero => rfl
    | succ d ih =>
      unfold Smale5.triCoords at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      have : (d + 1) * (d + 2) + 2 * (d + 2) = (d + 1 + 1) * (d + 1 + 2) := by ring
      omega
  rw [hlen]

theorem polyFromTable_packPoly2Table (m W : ℕ) (P : IntBivPoly)
    (hdeg : P.totalDegree ≤ m) (hW : ∀ i j, i + j ≤ m → (Smale5.coeffIJ P i j).natAbs.size ≤ W) :
    polyFromTable m (W + 1) (packPoly2Table m W P) = P := by
  -- First show `coeffsFromTable ((m+1)*(m+2)/2) W (packPoly2Table m W P) = (triCoords m).map coeffIJ`
  have hlen : (Smale5.triCoords m).length = (m + 1) * (m + 2) / 2 := by
    clear hdeg hW
    induction m with
    | zero => rfl
    | succ d ih =>
      unfold Smale5.triCoords at ih ⊢
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      have : (d + 1) * (d + 2) + 2 * (d + 2) = (d + 1 + 1) * (d + 1 + 2) := by ring
      omega
  set cs := (Smale5.triCoords m).map (fun p => Smale5.coeffIJ P p.1 p.2)
  have hcs_eq : coeffsFromTable ((m + 1) * (m + 2) / 2) (W + 1) (packPoly2Table m W P) = cs := by
    apply List.ext_getElem
    · simp [coeffsFromTable, cs, hlen]
    · intro k hk1 hk2
      simp only [coeffsFromTable, List.getElem_map, List.getElem_range]
      have hidx : k < cs.length := by simp [cs, hlen] at hk2 ⊢; exact hk2
      rw [packPoly2Table, sliceAt_packSignedTable W cs k hidx]
      have htk : k < (Smale5.triCoords m).length := by simpa [cs] using hidx
      have hmem : (Smale5.triCoords m)[k]'htk ∈ Smale5.triCoords m := List.getElem_mem htk
      have hsum : (Smale5.triCoords m)[k].1 + (Smale5.triCoords m)[k].2 ≤ m := by
        unfold Smale5.triCoords at hmem
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
        obtain ⟨s, hs, i, hi, hp⟩ := hmem
        have h1 : (Smale5.triCoords m)[k].1 = i := (Prod.mk.inj hp).1.symm
        have h2 : (Smale5.triCoords m)[k].2 = s - i := (Prod.mk.inj hp).2.symm
        omega
      have hget : cs[k]'hidx = Smale5.coeffIJ P (Smale5.triCoords m)[k].1 (Smale5.triCoords m)[k].2 := by
        simp [cs]
      rw [hget]
      exact intToSignedWord_val W _ (hW _ _ hsum)
  unfold polyFromTable
  rw [hcs_eq]
  -- Prove `polyFromPairs ((triCoords m).zip cs) = P`
  ext e
  have hgen : ∀ (coords : List (ℕ × ℕ)), coords.Nodup →
      (Smale5.polyFromPairs (coords.zip (coords.map (fun p => Smale5.coeffIJ P p.1 p.2)))).coeff e =
        if (e 0, e 1) ∈ coords then P.coeff e else 0 := by
    intro coords
    induction coords with
    | nil => intro _; simp [Smale5.polyFromPairs]
    | cons hd tl ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      change (MvPolynomial.monomial (Smale5.monomialExp hd.1 hd.2) (Smale5.coeffIJ P hd.1 hd.2) +
        Smale5.polyFromPairs (tl.zip (tl.map (fun p => Smale5.coeffIJ P p.1 p.2)))).coeff e = _
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, ih hnd.2]
      by_cases he : Smale5.monomialExp hd.1 hd.2 = e
      · have hhd : (e 0, e 1) = hd := by
          rw [← he]; apply Prod.ext <;> simp [Smale5.monomialExp]
        have hnot : (e 0, e 1) ∉ tl := hhd ▸ hnd.1
        simp [he, hnot, hhd, Smale5.coeffIJ, hnd.1]
      · have hne : (e 0, e 1) ≠ hd := by
          intro heq
          apply he
          ext k; fin_cases k <;> simp [Smale5.monomialExp, ← heq]
        simp [he, hne]
  have hnodup : (Smale5.triCoords m).Nodup := by
    unfold Smale5.triCoords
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
  rw [hgen (Smale5.triCoords m) hnodup]
  by_cases hmem : (e 0, e 1) ∈ Smale5.triCoords m
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    symm
    by_contra hnz
    have hle := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    apply hmem
    unfold Smale5.triCoords
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨e 0 + e 1, by omega, e 0, by omega, by ext <;> simp⟩

/-! ### 2. Affine-line witness encoder and acceptance theorem -/

private theorem boolAnd_true_of_isBitTrue (a b : List Bool)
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

/-- Encode an affine-line parametrization `(P, Q)` of `f` into a witness for `affineLineVerifyBits`. -/
noncomputable def encodeAffineLineWitness (f : IntBivPoly) (P Q : Polynomial ℤ) : List Bool :=
  let d := f.totalDegree
  let m := max P.natDegree Q.natDegree
  let W := max (Smale5.encodeDense f).length (max (poly1BitWidth m P) (poly1BitWidth m Q))
  let dU := List.replicate d true
  let wU := List.replicate (W + 1) true
  let table := packDenseTable W f
  let mU := List.replicate m true
  let pCoeffs := packPoly1Table m W P
  let qCoeffs := packPoly1Table m W Q
  packPair dU (packPair wU (packPair table (packPair mU (packPair pCoeffs qCoeffs))))

theorem affineLineVerifyBits_encodeAffineLineWitness (f : IntBivPoly) (P Q : Polynomial ℤ)
    (hnonConst : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree)
    (hvanish : ∀ t : ℤ, Smale5.evalInt f (P.eval t) (Q.eval t) = 0) :
    affineLineVerifyBits (Smale5.encodeDense f) (encodeAffineLineWitness f P Q) = true := by
  unfold affineLineVerifyBits affineLineVerifyBitsRaw encodeAffineLineWitness
  simp only [unpackFst_packPair, unpackSnd_packPair]
  set d := f.totalDegree
  set m := max P.natDegree Q.natDegree
  set W := max (Smale5.encodeDense f).length (max (poly1BitWidth m P) (poly1BitWidth m Q))
  set dU := List.replicate d true
  set wU := List.replicate (W + 1) true
  set table := packDenseTable W f
  set mU := List.replicate m true
  set pCoeffs := packPoly1Table m W P
  set qCoeffs := packPoly1Table m W Q
  have hWf_tri : ∀ p ∈ Smale5.triCoords d, (Smale5.coeffIJ f p.1 p.2).natAbs.size ≤ W :=
    fun p hp => (coeffIJ_size_le_encodeDense_length f p hp).trans (le_max_left _ _)
  have hWf : ∀ i j, i + j ≤ d → (Smale5.coeffIJ f i j).natAbs.size ≤ W := by
    intro i j hij
    refine hWf_tri (i, j) ?_
    unfold Smale5.triCoords
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i + j, by omega, i, by omega, by ext <;> simp⟩
  have hWP : ∀ k ≤ m, (P.coeff k).natAbs.size ≤ W :=
    fun k hk => (poly1_coeff_size_le_bitWidth m k P hk).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hWQ : ∀ k ≤ m, (Q.coeff k).natAbs.size ≤ W :=
    fun k hk => (poly1_coeff_size_le_bitWidth m k Q hk).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- 1. Re-encoding matches `encodeDense f`
  have henc : isBitTrue (bitsEq (reencodeDenseFromTable dU wU table) (Smale5.encodeDense f)) = true := by
    rw [bitsEq_eq, packDenseTable_reencode W f hWf_tri]
    simp [isBitTrue]
  -- 2. Top row nonzero
  have htop : isBitTrue (topRowNonzero dU wU table) = true := by
    rw [packDenseTable_topRowNonzero W f hWf_tri]
    rfl
  -- 3. Non-constancy check
  have hnc : isBitTrue (existsRange (fun iU =>
      boolOr (boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: iU))))
             (boolNot (signedIsZeroBits (sliceAt wU qCoeffs (true :: iU))))) mU) = true := by
    have hdep : ∀ u v : List Bool, u.length = v.length →
        isBitTrue (boolOr (boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: u))))
                          (boolNot (signedIsZeroBits (sliceAt wU qCoeffs (true :: u))))) =
        isBitTrue (boolOr (boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: v))))
                          (boolNot (signedIsZeroBits (sliceAt wU qCoeffs (true :: v))))) := by
      intro u v huv
      rw [sliceAt_length_dep wU wU pCoeffs (true :: u) (true :: v) rfl (by simp [huv]),
          sliceAt_length_dep wU wU qCoeffs (true :: u) (true :: v) rfl (by simp [huv])]
    rw [existsRange_eq _ _ hdep]
    have hex : ∃ k < mU.length, isBitTrue
        (boolOr (boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: List.replicate k true))))
                (boolNot (signedIsZeroBits (sliceAt wU qCoeffs (true :: List.replicate k true))))) = true := by
      rcases hnonConst with hP | hQ
      · refine ⟨P.natDegree - 1, by simp [mU, m]; omega, ?_⟩
        have hidx : P.natDegree < ((List.range (m + 1)).map (fun k => P.coeff k)).length := by
          simp only [List.length_map, List.length_range, m]; omega
        have hsl : sliceAt wU pCoeffs (true :: List.replicate (P.natDegree - 1) true) =
            intToSignedWord W (P.coeff P.natDegree) := by
          have h1 := sliceAt_length_dep wU (List.replicate (W + 1) true) pCoeffs
            (true :: List.replicate (P.natDegree - 1) true) (List.replicate P.natDegree true) rfl (by simp; omega)
          rw [h1]
          have h2 := sliceAt_packSignedTable W ((List.range (m + 1)).map (fun k => P.coeff k)) P.natDegree hidx
          simpa [pCoeffs, packPoly1Table] using h2
        rw [hsl, signedIsZeroBits_eq, intToSignedWord_val W _ (hWP P.natDegree (by omega))]
        have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hP; omega)
        rw [if_neg hlc]
        rfl
      · refine ⟨Q.natDegree - 1, by simp [mU, m]; omega, ?_⟩
        have hidx : Q.natDegree < ((List.range (m + 1)).map (fun k => Q.coeff k)).length := by
          simp only [List.length_map, List.length_range, m]; omega
        have hsl : sliceAt wU qCoeffs (true :: List.replicate (Q.natDegree - 1) true) =
            intToSignedWord W (Q.coeff Q.natDegree) := by
          have h1 := sliceAt_length_dep wU (List.replicate (W + 1) true) qCoeffs
            (true :: List.replicate (Q.natDegree - 1) true) (List.replicate Q.natDegree true) rfl (by simp; omega)
          rw [h1]
          have h2 := sliceAt_packSignedTable W ((List.range (m + 1)).map (fun k => Q.coeff k)) Q.natDegree hidx
          simpa [qCoeffs, packPoly1Table] using h2
        rw [hsl, signedIsZeroBits_eq (intToSignedWord W _), intToSignedWord_val W _ (hWQ Q.natDegree (by omega))]
        have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hQ; omega)
        rw [if_neg hlc]
        cases boolNot (signedIsZeroBits (sliceAt wU pCoeffs (true :: List.replicate (Q.natDegree - 1) true))) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
    rw [if_pos hex]
    rfl
  -- 4. Vanishing check on `0, ..., d * m`
  have hvan : isBitTrue (forallRange (fun tU =>
      let tWord := false :: encodeNatUnary tU
      signedIsZeroBits (evalPoly2Bits dU wU table
        (evalPoly1Bits mU wU pCoeffs tWord)
        (evalPoly1Bits mU wU qCoeffs tWord))) (true :: unaryMul dU mU)) = true := by
    have hval_u : ∀ u : List Bool, signedBitsVal (false :: encodeNatUnary u) = (u.length : ℤ) := by
      intro u
      simp only [signedBitsVal]
      congr 1
      induction u with
      | nil => simp [encodeNatUnary, Binary.value]
      | cons _ tl ih =>
        simp only [encodeNatUnary, List.length_cons]
        have hsucc : ∀ ds : List Bool, Binary.value (binSucc ds) = Binary.value ds + 1 := by
          intro ds; induction ds with
          | nil => simp [binSucc, Binary.value]
          | cons b bs ihb => cases b <;> simp [binSucc, Binary.value, ihb] <;> omega
        rw [hsucc, ih]
    have hdep : ∀ u v : List Bool, u.length = v.length →
        isBitTrue (signedIsZeroBits (evalPoly2Bits dU wU table
          (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary u))
          (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary u)))) =
        isBitTrue (signedIsZeroBits (evalPoly2Bits dU wU table
          (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary v))
          (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary v)))) := by
      intro u v huv
      rw [signedIsZeroBits_eq, signedIsZeroBits_eq, evalPoly2Bits_val, evalPoly2Bits_val,
        ← poly1FromTable_eval, ← poly1FromTable_eval, ← poly1FromTable_eval, ← poly1FromTable_eval,
        hval_u u, hval_u v, huv]
    rw [forallRange_eq _ _ hdep]
    have hall : ∀ k < (true :: unaryMul dU mU).length,
        isBitTrue (signedIsZeroBits (evalPoly2Bits dU wU table
          (evalPoly1Bits mU wU pCoeffs (false :: encodeNatUnary (List.replicate k true)))
          (evalPoly1Bits mU wU qCoeffs (false :: encodeNatUnary (List.replicate k true))))) = true := by
      intro k _
      rw [signedIsZeroBits_eq, evalPoly2Bits_val, ← poly1FromTable_eval, ← poly1FromTable_eval,
        hval_u, List.length_replicate]
      have hf_eq : polyFromTable d (W + 1) table = f :=
        polyFromTable_packPoly2Table d W f le_rfl hWf
      have hP_eq : poly1FromTable m (W + 1) pCoeffs = P :=
        poly1FromTable_packPoly1Table m W P (le_max_left _ _) hWP
      have hQ_eq : poly1FromTable m (W + 1) qCoeffs = Q :=
        poly1FromTable_packPoly1Table m W Q (le_max_right _ _) hWQ
      simp only [dU, wU, mU, List.length_replicate, hf_eq, hP_eq, hQ_eq, hvanish (k : ℤ)]
      rfl
    rw [if_pos hall]
    rfl
  exact boolAnd_true_of_isBitTrue _ _ henc
    (boolAnd_true_of_isBitTrue _ _ htop (boolAnd_true_of_isBitTrue _ _ hnc hvan))

theorem encodeAffineLineWitness_length_le (f : IntBivPoly) (P Q : Polynomial ℤ) :
    let m := max P.natDegree Q.natDegree
    let W := max (Smale5.encodeDense f).length (max (poly1BitWidth m P) (poly1BitWidth m Q))
    (encodeAffineLineWitness f P Q).length ≤
      2 * (Smale5.encodeDense f).length + 2 * W +
      2 * ((Smale5.encodeDense f).length + 1) * ((Smale5.encodeDense f).length + 2) * (W + 1) +
      2 * m + 4 * (m + 1) * (W + 1) + 14 := by
  intro m W
  unfold encodeAffineLineWitness
  simp only [packPair_length, List.length_replicate, packDenseTable, packPoly1Table_length]
  have hd : f.totalDegree ≤ (Smale5.encodeDense f).length := totalDegree_le_encodeDense_length f
  have htab : (packSignedTable W ((Smale5.triCoords f.totalDegree).map (fun p => Smale5.coeffIJ f p.1 p.2))).length ≤
      (f.totalDegree + 1) * (f.totalDegree + 2) * (W + 1) := by
    rw [packSignedTable_length, List.length_map]
    have htc : (Smale5.triCoords f.totalDegree).length = (f.totalDegree + 1) * (f.totalDegree + 2) / 2 := by
      induction f.totalDegree with
      | zero => rfl
      | succ d ih =>
        unfold Smale5.triCoords at ih ⊢
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
        have : (d + 1) * (d + 2) + 2 * (d + 2) = (d + 1 + 1) * (d + 1 + 2) := by ring
        omega
    rw [htc]
    exact Nat.mul_le_mul_right (W + 1) (Nat.div_le_self _ 2)
  have htab2 : (f.totalDegree + 1) * (f.totalDegree + 2) * (W + 1) ≤
      ((Smale5.encodeDense f).length + 1) * ((Smale5.encodeDense f).length + 2) * (W + 1) :=
    Nat.mul_le_mul_right (W + 1) (Nat.mul_le_mul (Nat.add_le_add_right hd 1) (Nat.add_le_add_right hd 2))
  dsimp only [m, W] at htab htab2 ⊢
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at htab htab2 ⊢
  omega

end Smale5.Machine
