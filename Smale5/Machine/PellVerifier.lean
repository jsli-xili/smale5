/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Arithmetic.PellCertificate
import Smale5.Machine.LagariasBitPoly
import Mathlib.NumberTheory.Pell

/-! # Checking a Pell certificate

The verifier checks the Pell conic, the congruence data and the polynomial identity. A
valid certificate yields infinitely many integer points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Smale5.Machine

open BitPolyAlgebra Binary BitPolyArith

/-! ### 1. Local helpers -/

private theorem isBitTrue_boolAnd_split (a b : List Bool) (h : isBitTrue (boolAnd a b) = true) :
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

private theorem isBitTrue_boolOr_split (a b : List Bool) (h : isBitTrue (boolOr a b) = true) :
    isBitTrue a = true ∨ isBitTrue b = true := by
  cases a with
  | nil =>
    right
    cases b with
    | nil => simp [boolOr, isBitTrue] at h
    | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢
  | cons x _ =>
    cases x with
    | false =>
      right
      cases b with
      | nil => simp [boolOr, isBitTrue] at h
      | cons y _ => cases y <;> simp [boolOr, isBitTrue] at h ⊢
    | true => left; rfl

private theorem signedEqBits_true_iff (x y : List Bool) :
    isBitTrue (signedEqBits x y) = true ↔ signedBitsVal x = signedBitsVal y := by
  rw [signedEqBits_eq]
  split_ifs with h <;> simp [isBitTrue, h]

private theorem signedPosBits_true_iff (x : List Bool) :
    isBitTrue (signedPosBits x) = true ↔ 0 < signedBitsVal x := by
  rw [signedPosBits_eq]
  split_ifs with h <;> simp [isBitTrue, h]

private theorem signedLtBits_true_iff (x y : List Bool) :
    isBitTrue (signedLtBits x y) = true ↔ signedBitsVal x < signedBitsVal y := by
  rw [signedLtBits_eq]
  split_ifs with h <;> simp [isBitTrue, h]

private theorem signedNeZero_of_not_isZero (x : List Bool)
    (h : isBitTrue (boolNot (signedIsZeroBits x)) = true) :
    signedBitsVal x ≠ 0 := by
  intro h0
  rw [signedIsZeroBits_eq, if_pos h0] at h
  simp [boolNot, isBitTrue] at h

private theorem totalDegree_C_mul_le (c : ℤ) (p : IntBivPoly) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C]; omega)

private theorem signedBitsVal_encodeNatUnary_local (tU : List Bool) :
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

private theorem topRowNonzero_eq_true (dU wU table : List Bool)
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

private theorem not_isSquare_of_sq_lt_lt_succ_sq {D q : ℤ}
    (h1 : q ^ 2 < D) (h2 : D < (q + 1) ^ 2) : ¬ IsSquare D := by
  rintro ⟨r, hr⟩
  have hsq : D = r ^ 2 := by rw [hr, sq]
  have hr2 : q ^ 2 < r ^ 2 ∧ r ^ 2 < (q + 1) ^ 2 := ⟨hsq ▸ h1, hsq ▸ h2⟩
  have habs : |q| < |r| ∨ r ^ 2 ≤ q ^ 2 := by
    by_cases h : |q| < |r|
    · left; exact h
    · right
      have hle : |r| ≤ |q| := not_lt.mp h
      nlinarith [sq_abs r, sq_abs q, abs_nonneg r, abs_nonneg q]
  have hqnn : 0 ≤ q := by
    by_contra hlt
    have hqneg : q ≤ -1 := by omega
    have hDpos : 0 < D := by nlinarith
    have hq1 : (q + 1) ^ 2 ≤ q ^ 2 := by nlinarith
    omega
  have hrabs_gt : q < |r| := by
    rcases habs with hlt | hle
    · rwa [abs_of_nonneg hqnn] at hlt
    · omega
  have hrabs_ge : q + 1 ≤ |r| := by omega
  have hsq_ge : (q + 1) ^ 2 ≤ r ^ 2 := by
    have : (q + 1) ^ 2 ≤ |r| ^ 2 := by nlinarith
    rwa [sq_abs] at this
  omega

private theorem polyFromPairs_totalDegree_le (d : ℕ) (ps : List ((ℕ × ℕ) × ℤ))
    (h : ∀ p ∈ ps, p.1.1 + p.1.2 ≤ d) :
    (Smale5.polyFromPairs ps).totalDegree ≤ d := by
  induction ps with
  | nil => simp [Smale5.polyFromPairs]
  | cons hd tl ih =>
    simp only [Smale5.polyFromPairs, List.foldr_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih (fun p hp => h p (List.mem_cons_of_mem _ hp))))
    have hhd := h hd (List.mem_cons_self ..)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    simp [Smale5.monomialExp]
    omega

/-- Total degree of `polyFromTable d w table` is at most `d`. -/
private theorem polyFromTable_totalDegree_le (d w : ℕ) (table : List Bool) :
    (polyFromTable d w table).totalDegree ≤ d := by
  unfold polyFromTable
  refine polyFromPairs_totalDegree_le d _ ?_
  intro p hp
  have hmem : p.1 ∈ Smale5.triCoords d := (List.of_mem_zip hp).1
  unfold Smale5.triCoords at hmem
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hmem
  obtain ⟨k, hk, i, hi, hpair⟩ := hmem
  have h1 : p.1.1 = i := by rw [← hpair]
  have h2 : p.1.2 = k - i := by rw [← hpair]
  omega

/-- Bivariate composition evaluation: `evalInt (eval₂ C ![P, Q] f) z w = evalInt f (evalInt P z w) (evalInt Q z w)`. -/
private theorem evalInt_bivCompose (f P Q : IntBivPoly) (z w : ℤ) :
    Smale5.evalInt (MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f) z w =
      Smale5.evalInt f (Smale5.evalInt P z w) (Smale5.evalInt Q z w) := by
  unfold Smale5.evalInt
  change (MvPolynomial.eval₂Hom (RingHom.id ℤ) ![z, w]) (MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f) =
    MvPolynomial.eval₂ (RingHom.id ℤ) ![MvPolynomial.eval ![z, w] P, MvPolynomial.eval ![z, w] Q] f
  rw [MvPolynomial.hom_eval₂]
  congr 1
  · ext c; simp
  · funext k; fin_cases k <;> rfl

/-- Total degree of `eval₂ C ![P, Q] f` is at most `d * m` when `f.totalDegree ≤ d` and `P, Q` have degree `≤ m`. -/
private theorem totalDegree_bivCompose_le (f P Q : IntBivPoly) (d m : ℕ)
    (hf : f.totalDegree ≤ d) (hP : P.totalDegree ≤ m) (hQ : Q.totalDegree ≤ m) :
    (MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f).totalDegree ≤ d * m := by
  rw [MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro e he
  refine (totalDegree_C_mul_le _ _).trans ?_
  have hprod : (∏ i : Fin 2, (![P, Q] i) ^ (e i)).totalDegree ≤ (e 0 + e 1) * m := by
    rw [Fin.prod_univ_two]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (MvPolynomial.totalDegree_pow P (e 0)).trans (Nat.mul_le_mul_left (e 0) hP)
    have h2 := (MvPolynomial.totalDegree_pow Q (e 1)).trans (Nat.mul_le_mul_left (e 1) hQ)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
    nlinarith
  have he_le : e 0 + e 1 ≤ d := by
    have h1 := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h1
    omega
  exact hprod.trans (Nat.mul_le_mul_right m he_le)

/-- Bivariate Pell conic polynomial `R(Z, W) = (M*Z + a)² - D*(M*W + b)² - lam`. -/
noncomputable def pellConicPoly (D M a b lam : ℤ) : IntBivPoly :=
  (MvPolynomial.C M * Smale5.varX + MvPolynomial.C a) ^ 2 -
    MvPolynomial.C D * (MvPolynomial.C M * Smale5.varY + MvPolynomial.C b) ^ 2 -
    MvPolynomial.C lam

private theorem evalInt_pellConicPoly (D M a b lam z w : ℤ) :
    Smale5.evalInt (pellConicPoly D M a b lam) z w =
      (M * z + a) ^ 2 - D * (M * w + b) ^ 2 - lam := by
  unfold pellConicPoly Smale5.evalInt Smale5.varX Smale5.varY
  simp [map_sub, map_add, map_mul, map_pow]

private theorem totalDegree_pellConicPoly_le (D M a b lam : ℤ) :
    (pellConicPoly D M a b lam).totalDegree ≤ 2 := by
  unfold pellConicPoly Smale5.varX Smale5.varY
  have hX : (MvPolynomial.C M * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (totalDegree_C_mul_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hY : (MvPolynomial.C M * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C b).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (totalDegree_C_mul_le _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hX2 : ((MvPolynomial.C M * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a) ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
  have hY2 : (MvPolynomial.C D * (MvPolynomial.C M * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C b) ^ 2).totalDegree ≤ 2 :=
    (totalDegree_C_mul_le _ _).trans ((MvPolynomial.totalDegree_pow _ 2).trans (by omega))
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hX2 hY2)

/-- Lift a univariate polynomial `A ∈ ℤ[W]` to `IntBivPoly` in the second variable `varY`. -/
noncomputable def liftPolyY (A : Polynomial ℤ) : IntBivPoly :=
  Polynomial.aeval Smale5.varY A

private theorem evalInt_liftPolyY (A : Polynomial ℤ) (z w : ℤ) :
    Smale5.evalInt (liftPolyY A) z w = A.eval w := by
  unfold liftPolyY Smale5.evalInt Smale5.varY
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n c => simp [map_mul, map_pow, Polynomial.aeval_monomial]

private theorem totalDegree_liftPolyY_le (A : Polynomial ℤ) :
    (liftPolyY A).totalDegree ≤ A.natDegree := by
  unfold liftPolyY Smale5.varY
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro i hi
  have hi_le : i ≤ A.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  refine (totalDegree_C_mul_le _ _).trans ?_
  exact (MvPolynomial.totalDegree_pow _ i).trans (by simp; omega)

/-! ### 2. `evalRBits` and grid checks in `BitPoly` -/

/-- Evaluate `R(z, w) = (M*z + a)² - D*(M*w + b)² - lam` on signed bitstrings. -/
def evalRBits (DWord MWord aWord bWord lamWord zWord wWord : List Bool) : List Bool :=
  let mz := signedAddBits (signedMulBits MWord zWord) aWord
  let mw := signedAddBits (signedMulBits MWord wWord) bWord
  signedSubBits
    (signedSubBits (signedMulBits mz mz) (signedMulBits DWord (signedMulBits mw mw)))
    lamWord

theorem evalRBits_val (DWord MWord aWord bWord lamWord zWord wWord : List Bool) :
    signedBitsVal (evalRBits DWord MWord aWord bWord lamWord zWord wWord) =
      (signedBitsVal MWord * signedBitsVal zWord + signedBitsVal aWord) ^ 2 -
        signedBitsVal DWord * (signedBitsVal MWord * signedBitsVal wWord + signedBitsVal bWord) ^ 2 -
        signedBitsVal lamWord := by
  unfold evalRBits
  simp only [signedSubBits_val, signedMulBits_val, signedAddBits_val]
  ring

theorem evalRBits_bitPoly {m : ℕ}
    {fD fM fa fb flam fz fw : (Fin m → List Bool) → List Bool}
    (hD : BitPoly fD) (hM : BitPoly fM) (ha : BitPoly fa) (hb : BitPoly fb)
    (hlam : BitPoly flam) (hz : BitPoly fz) (hw : BitPoly fw) :
    BitPoly (fun v => evalRBits (fD v) (fM v) (fa v) (fb v) (flam v) (fz v) (fw v)) := by
  unfold evalRBits
  have hmz := signedAddBits_bitPoly (signedMulBits_bitPoly hM hz) ha
  have hmw := signedAddBits_bitPoly (signedMulBits_bitPoly hM hw) hb
  exact signedSubBits_bitPoly
    (signedSubBits_bitPoly (signedMulBits_bitPoly hmz hmz)
      (signedMulBits_bitPoly hD (signedMulBits_bitPoly hmw hmw)))
    hlam

/-- 2D grid divisibility check: verifies `c * f(P(z, w), Q(z, w)) = R(z, w) * H(z, w)`
on `{0, ..., d*m + hDeg + 2}²`. -/
def pellDivGridCheck (dU wU table DWord MWord aWord bWord lamWord
    mU pTable qTable cWord hDegU hTable : List Bool) : List Bool :=
  let boundU := true :: (unaryMul dU mU ++ hDegU ++ [true, true])
  forallRange (fun zU =>
    let zWord := false :: encodeNatUnary zU
    forallRange (fun wIdxU =>
      let wWord := false :: encodeNatUnary wIdxU
      let pVal := evalPoly2Bits mU wU pTable zWord wWord
      let qVal := evalPoly2Bits mU wU qTable zWord wWord
      let lhs := signedMulBits cWord (evalPoly2Bits dU wU table pVal qVal)
      let rhs := signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord wWord)
        (evalPoly2Bits hDegU wU hTable zWord wWord)
      signedEqBits lhs rhs) boundU) boundU

theorem pellDivGridCheck_bitPoly {m : ℕ}
    {fd fw ftab fD fM fa fb flam fmU fp fq fc fhD fhT : (Fin m → List Bool) → List Bool}
    (hd : BitPoly fd) (hw : BitPoly fw) (htab : BitPoly ftab)
    (hD : BitPoly fD) (hM : BitPoly fM) (ha : BitPoly fa) (hb : BitPoly fb) (hlam : BitPoly flam)
    (hmU : BitPoly fmU) (hp : BitPoly fp) (hq : BitPoly fq)
    (hc : BitPoly fc) (hhD : BitPoly fhD) (hhT : BitPoly fhT) :
    BitPoly (fun v => pellDivGridCheck (fd v) (fw v) (ftab v) (fD v) (fM v) (fa v) (fb v) (flam v)
      (fmU v) (fp v) (fq v) (fc v) (fhD v) (fhT v)) := by
  unfold pellDivGridCheck
  have hbound : BitPoly (fun v => true :: (unaryMul (fd v) (fmU v) ++ fhD v ++ [true, true])) :=
    BitPoly.cons true (BitPoly.append (BitPoly.append (unaryMul_bitPoly hd hmU) hhD) (BitPoly.const [true, true]))
  have hinner : BitPoly (fun u : Fin (m + 1) → List Bool =>
      let v := Fin.tail u
      let zWord := false :: encodeNatUnary (u 0)
      let boundU := true :: (unaryMul (fd v) (fmU v) ++ fhD v ++ [true, true])
      forallRange (fun wIdxU =>
        let wWord := false :: encodeNatUnary wIdxU
        let pVal := evalPoly2Bits (fmU v) (fw v) (fp v) zWord wWord
        let qVal := evalPoly2Bits (fmU v) (fw v) (fq v) zWord wWord
        let lhs := signedMulBits (fc v) (evalPoly2Bits (fd v) (fw v) (ftab v) pVal qVal)
        let rhs := signedMulBits (evalRBits (fD v) (fM v) (fa v) (fb v) (flam v) zWord wWord)
          (evalPoly2Bits (fhD v) (fw v) (fhT v) zWord wWord)
        signedEqBits lhs rhs) boundU) := by
    have hpred : BitPoly (fun t : Fin (m + 2) → List Bool =>
        let v := Fin.tail (Fin.tail t)
        let zWord := false :: encodeNatUnary (t 1)
        let wWord := false :: encodeNatUnary (t 0)
        let pVal := evalPoly2Bits (fmU v) (fw v) (fp v) zWord wWord
        let qVal := evalPoly2Bits (fmU v) (fw v) (fq v) zWord wWord
        let lhs := signedMulBits (fc v) (evalPoly2Bits (fd v) (fw v) (ftab v) pVal qVal)
        let rhs := signedMulBits (evalRBits (fD v) (fM v) (fa v) (fb v) (flam v) zWord wWord)
          (evalPoly2Bits (fhD v) (fw v) (fhT v) zWord wWord)
        signedEqBits lhs rhs) := by
      have lift2 : ∀ {f : (Fin m → List Bool) → List Bool}, BitPoly f →
          BitPoly (fun t : Fin (m + 2) → List Bool => f (Fin.tail (Fin.tail t))) :=
        fun hf => BitPoly.comp hf (fun i => BitPoly.proj i.succ.succ)
      have hzW := BitPoly.cons false (BitPoly.encodeNatUnary (BitPoly.proj (1 : Fin (m + 2))))
      have hwW := BitPoly.cons false (BitPoly.encodeNatUnary (BitPoly.proj (0 : Fin (m + 2))))
      have hpVal := evalPoly2Bits_bitPoly (lift2 hmU) (lift2 hw) (lift2 hp) hzW hwW
      have hqVal := evalPoly2Bits_bitPoly (lift2 hmU) (lift2 hw) (lift2 hq) hzW hwW
      have hlhs := signedMulBits_bitPoly (lift2 hc)
        (evalPoly2Bits_bitPoly (lift2 hd) (lift2 hw) (lift2 htab) hpVal hqVal)
      have hrhs := signedMulBits_bitPoly
        (evalRBits_bitPoly (lift2 hD) (lift2 hM) (lift2 ha) (lift2 hb) (lift2 hlam) hzW hwW)
        (evalPoly2Bits_bitPoly (lift2 hhD) (lift2 hw) (lift2 hhT) hzW hwW)
      exact signedEqBits_bitPoly hlhs hrhs
    exact forallRange_bitPoly hpred (BitPoly.comp hbound (fun i => BitPoly.proj i.succ))
  exact forallRange_bitPoly hinner hbound

theorem pellDivGridCheck_sound (dU wU table DWord MWord aWord bWord lamWord
    mU pTable qTable cWord hDegU hTable : List Bool)
    (hc_ne : signedBitsVal cWord ≠ 0)
    (h : isBitTrue (pellDivGridCheck dU wU table DWord MWord aWord bWord lamWord
      mU pTable qTable cWord hDegU hTable) = true) :
    ∀ z w : ℤ,
      (signedBitsVal MWord * z + signedBitsVal aWord) ^ 2 -
        signedBitsVal DWord * (signedBitsVal MWord * w + signedBitsVal bWord) ^ 2 =
        signedBitsVal lamWord →
      Smale5.evalInt (polyFromTable dU.length wU.length table)
        (Smale5.evalInt (polyFromTable mU.length wU.length pTable) z w)
        (Smale5.evalInt (polyFromTable mU.length wU.length qTable) z w) = 0 := by
  set f := polyFromTable dU.length wU.length table
  set P := polyFromTable mU.length wU.length pTable
  set Q := polyFromTable mU.length wU.length qTable
  set H := polyFromTable hDegU.length wU.length hTable
  set R := pellConicPoly (signedBitsVal DWord) (signedBitsVal MWord)
    (signedBitsVal aWord) (signedBitsVal bWord) (signedBitsVal lamWord)
  set F : IntBivPoly := MvPolynomial.C (signedBitsVal cWord) * MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f - R * H
  set N : ℕ := dU.length * mU.length + hDegU.length + 2
  have hdegF : F.totalDegree ≤ N := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_C_mul_le _ _).trans ?_
      have h1 := totalDegree_bivCompose_le f P Q dU.length mU.length
        (polyFromTable_totalDegree_le _ _ _) (polyFromTable_totalDegree_le _ _ _) (polyFromTable_totalDegree_le _ _ _)
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hR : R.totalDegree ≤ 2 := totalDegree_pellConicPoly_le (signedBitsVal DWord) (signedBitsVal MWord)
        (signedBitsVal aWord) (signedBitsVal bWord) (signedBitsVal lamWord)
      have hH : H.totalDegree ≤ hDegU.length := polyFromTable_totalDegree_le hDegU.length wU.length hTable
      omega
  have hgrid : ∀ u v : ℕ, u ≤ N → v ≤ N → Smale5.evalInt F u v = 0 := by
    unfold pellDivGridCheck at h
    set boundU := true :: (unaryMul dU mU ++ hDegU ++ [true, true])
    have hblen : boundU.length = N + 1 := by simp [boundU, unaryMul, N]; omega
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
        rw [signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local, hu12]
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
        rw [signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local, hu12]
      rw [forallRange_eq _ _ (hdep_in _), forallRange_eq _ _ (hdep_in _)]
      congr 1
      refine if_congr (forall_congr' fun k => forall_congr' fun _ => ?_) rfl rfl
      rw [signedEqBits_eq, signedEqBits_eq]
      simp only [signedMulBits_val, evalPoly2Bits_val, evalRBits_val, hz_eq]
    rw [forallRange_eq _ _ hdep_out] at h
    split_ifs at h with hall_z
    · intro u v hu hv
      have hz_ok := hall_z u (by omega)
      rw [forallRange_eq _ _ (hdep_in _)] at hz_ok
      split_ifs at hz_ok with hall_w
      · have hzw := hall_w v (by omega)
        rw [signedEqBits_true_iff, signedMulBits_val, signedMulBits_val, evalPoly2Bits_val,
          evalPoly2Bits_val, evalPoly2Bits_val, evalPoly2Bits_val, evalRBits_val,
          signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local,
          List.length_replicate, List.length_replicate] at hzw
        change Smale5.evalInt (MvPolynomial.C (signedBitsVal cWord) * MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f - R * H) u v = 0
        have hev : Smale5.evalInt (MvPolynomial.C (signedBitsVal cWord) * MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f - R * H) u v =
            signedBitsVal cWord * Smale5.evalInt f (Smale5.evalInt P u v) (Smale5.evalInt Q u v) -
            Smale5.evalInt R u v * Smale5.evalInt H u v := by
          rw [show Smale5.evalInt (MvPolynomial.C (signedBitsVal cWord) * MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f - R * H) u v =
              signedBitsVal cWord * Smale5.evalInt (MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f) u v -
              Smale5.evalInt R u v * Smale5.evalInt H u v by
            unfold Smale5.evalInt; simp [map_sub, map_mul]]
          rw [evalInt_bivCompose]
        rw [hev, evalInt_pellConicPoly]
        linarith [hzw]
      · simp [isBitTrue] at hz_ok
    · simp [isBitTrue] at h
  have hF0 : F = 0 := poly2_eq_zero_of_eval_grid F N hdegF hgrid
  intro z w hR0
  have h0 : Smale5.evalInt F z w = 0 := by rw [hF0]; unfold Smale5.evalInt; simp
  have hev : Smale5.evalInt F z w =
      signedBitsVal cWord * Smale5.evalInt f (Smale5.evalInt P z w) (Smale5.evalInt Q z w) -
      Smale5.evalInt R z w * Smale5.evalInt H z w := by
    dsimp only [F]
    rw [show Smale5.evalInt (MvPolynomial.C (signedBitsVal cWord) * MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f - R * H) z w =
        signedBitsVal cWord * Smale5.evalInt (MvPolynomial.eval₂ MvPolynomial.C ![P, Q] f) z w -
        Smale5.evalInt R z w * Smale5.evalInt H z w by
      unfold Smale5.evalInt; simp [map_sub, map_mul]]
    rw [evalInt_bivCompose]
  rw [hev, evalInt_pellConicPoly, show (signedBitsVal MWord * z + signedBitsVal aWord) ^ 2 -
    signedBitsVal DWord * (signedBitsVal MWord * w + signedBitsVal bWord) ^ 2 - signedBitsVal lamWord = 0 by linarith,
    zero_mul, sub_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left hc_ne

/-- 2D grid pseudo-remainder check: verifies
`scale * T(z, w) = R(z, w) * H_P(z, w) + A₀(w) + (M*z + a) * A₁(w)` on `{0, ..., m + hpDeg + rDeg + 3}²`
and `1 ≤ A₀.natDegree ∨ A₁ ≠ 0`. -/
def pellPseudoRemGridCheck (wU DWord MWord aWord bWord lamWord
    mU tTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs : List Bool) : List Bool :=
  let boundU := true :: (mU ++ hpDegU ++ rDegU ++ [true, true, true])
  let gridOk := forallRange (fun zU =>
    let zWord := false :: encodeNatUnary zU
    let mzWord := signedAddBits (signedMulBits MWord zWord) aWord
    forallRange (fun wIdxU =>
      let wWord := false :: encodeNatUnary wIdxU
      let lhs := signedMulBits scaleWord (evalPoly2Bits mU wU tTable zWord wWord)
      let rhs := signedAddBits
        (signedMulBits (evalRBits DWord MWord aWord bWord lamWord zWord wWord)
          (evalPoly2Bits hpDegU wU hpTable zWord wWord))
        (signedAddBits (evalPoly1Bits rDegU wU a0Coeffs wWord)
          (signedMulBits mzWord (evalPoly1Bits rDegU wU a1Coeffs wWord)))
      signedEqBits lhs rhs) boundU) boundU
  let a0NonConst := existsRange (fun iU =>
    boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: iU)))) rDegU
  let a1NonZero := existsRange (fun iU =>
    boolNot (signedIsZeroBits (sliceAt wU a1Coeffs iU))) (true :: rDegU)
  boolAnd gridOk (boolOr a0NonConst a1NonZero)

theorem pellPseudoRemGridCheck_bitPoly {m : ℕ}
    {fw fD fM fa fb flam fmU ft fsc fhpD fhpT frD fa0 fa1 : (Fin m → List Bool) → List Bool}
    (hw : BitPoly fw) (hD : BitPoly fD) (hM : BitPoly fM) (ha : BitPoly fa) (hb : BitPoly fb)
    (hlam : BitPoly flam) (hmU : BitPoly fmU) (ht : BitPoly ft) (hsc : BitPoly fsc)
    (hhpD : BitPoly fhpD) (hhpT : BitPoly fhpT) (hrD : BitPoly frD) (ha0 : BitPoly fa0) (ha1 : BitPoly fa1) :
    BitPoly (fun v => pellPseudoRemGridCheck (fw v) (fD v) (fM v) (fa v) (fb v) (flam v)
      (fmU v) (ft v) (fsc v) (fhpD v) (fhpT v) (frD v) (fa0 v) (fa1 v)) := by
  unfold pellPseudoRemGridCheck
  have hbound : BitPoly (fun v => true :: (fmU v ++ fhpD v ++ frD v ++ [true, true, true])) :=
    BitPoly.cons true (BitPoly.append (BitPoly.append (BitPoly.append hmU hhpD) hrD) (BitPoly.const [true, true, true]))
  have hinner : BitPoly (fun u : Fin (m + 1) → List Bool =>
      let v := Fin.tail u
      let zWord := false :: encodeNatUnary (u 0)
      let mzWord := signedAddBits (signedMulBits (fM v) zWord) (fa v)
      let boundU := true :: (fmU v ++ fhpD v ++ frD v ++ [true, true, true])
      forallRange (fun wIdxU =>
        let wWord := false :: encodeNatUnary wIdxU
        let lhs := signedMulBits (fsc v) (evalPoly2Bits (fmU v) (fw v) (ft v) zWord wWord)
        let rhs := signedAddBits
          (signedMulBits (evalRBits (fD v) (fM v) (fa v) (fb v) (flam v) zWord wWord)
            (evalPoly2Bits (fhpD v) (fw v) (fhpT v) zWord wWord))
          (signedAddBits (evalPoly1Bits (frD v) (fw v) (fa0 v) wWord)
            (signedMulBits mzWord (evalPoly1Bits (frD v) (fw v) (fa1 v) wWord)))
        signedEqBits lhs rhs) boundU) := by
    have hpred : BitPoly (fun t : Fin (m + 2) → List Bool =>
        let v := Fin.tail (Fin.tail t)
        let zWord := false :: encodeNatUnary (t 1)
        let mzWord := signedAddBits (signedMulBits (fM v) zWord) (fa v)
        let wWord := false :: encodeNatUnary (t 0)
        let lhs := signedMulBits (fsc v) (evalPoly2Bits (fmU v) (fw v) (ft v) zWord wWord)
        let rhs := signedAddBits
          (signedMulBits (evalRBits (fD v) (fM v) (fa v) (fb v) (flam v) zWord wWord)
            (evalPoly2Bits (fhpD v) (fw v) (fhpT v) zWord wWord))
          (signedAddBits (evalPoly1Bits (frD v) (fw v) (fa0 v) wWord)
            (signedMulBits mzWord (evalPoly1Bits (frD v) (fw v) (fa1 v) wWord)))
        signedEqBits lhs rhs) := by
      have lift2 : ∀ {f : (Fin m → List Bool) → List Bool}, BitPoly f →
          BitPoly (fun t : Fin (m + 2) → List Bool => f (Fin.tail (Fin.tail t))) :=
        fun hf => BitPoly.comp hf (fun i => BitPoly.proj i.succ.succ)
      have hzW := BitPoly.cons false (BitPoly.encodeNatUnary (BitPoly.proj (1 : Fin (m + 2))))
      have hwW := BitPoly.cons false (BitPoly.encodeNatUnary (BitPoly.proj (0 : Fin (m + 2))))
      have hmzW := signedAddBits_bitPoly (signedMulBits_bitPoly (lift2 hM) hzW) (lift2 ha)
      have hlhs := signedMulBits_bitPoly (lift2 hsc)
        (evalPoly2Bits_bitPoly (lift2 hmU) (lift2 hw) (lift2 ht) hzW hwW)
      have hrhs := signedAddBits_bitPoly
        (signedMulBits_bitPoly
          (evalRBits_bitPoly (lift2 hD) (lift2 hM) (lift2 ha) (lift2 hb) (lift2 hlam) hzW hwW)
          (evalPoly2Bits_bitPoly (lift2 hhpD) (lift2 hw) (lift2 hhpT) hzW hwW))
        (signedAddBits_bitPoly
          (evalPoly1Bits_bitPoly (lift2 hrD) (lift2 hw) (lift2 ha0) hwW)
          (signedMulBits_bitPoly hmzW (evalPoly1Bits_bitPoly (lift2 hrD) (lift2 hw) (lift2 ha1) hwW)))
      exact signedEqBits_bitPoly hlhs hrhs
    exact forallRange_bitPoly hpred (BitPoly.comp hbound (fun i => BitPoly.proj i.succ))
  have hgrid := forallRange_bitPoly hinner hbound
  have ha0nc := existsRange_bitPoly
    (BitPoly.boolNot (signedIsZeroBits_bitPoly
      (sliceAt_bitPoly (BitPoly.comp hw (fun i => BitPoly.proj i.succ))
        (BitPoly.comp ha0 (fun i => BitPoly.proj i.succ))
        (BitPoly.cons true (BitPoly.proj (0 : Fin (m + 1))))))) hrD
  have ha1nz := existsRange_bitPoly
    (BitPoly.boolNot (signedIsZeroBits_bitPoly
      (sliceAt_bitPoly (BitPoly.comp hw (fun i => BitPoly.proj i.succ))
        (BitPoly.comp ha1 (fun i => BitPoly.proj i.succ))
        (BitPoly.proj (0 : Fin (m + 1)))))) (BitPoly.cons true hrD)
  exact BitPoly.boolAnd hgrid (BitPoly.boolOr ha0nc ha1nz)

theorem pellPseudoRemGridCheck_sound (wU DWord MWord aWord bWord lamWord
    mU tTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs : List Bool)
    (h : isBitTrue (pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
      mU tTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs) = true) :
    (1 ≤ (poly1FromTable rDegU.length wU.length a0Coeffs).natDegree ∨
      poly1FromTable rDegU.length wU.length a1Coeffs ≠ 0) ∧
    (∀ z w : ℤ,
      (signedBitsVal MWord * z + signedBitsVal aWord) ^ 2 -
        signedBitsVal DWord * (signedBitsVal MWord * w + signedBitsVal bWord) ^ 2 =
        signedBitsVal lamWord →
      signedBitsVal scaleWord * Smale5.evalInt (polyFromTable mU.length wU.length tTable) z w =
        (poly1FromTable rDegU.length wU.length a0Coeffs).eval w +
        (signedBitsVal MWord * z + signedBitsVal aWord) *
          (poly1FromTable rDegU.length wU.length a1Coeffs).eval w) := by
  unfold pellPseudoRemGridCheck at h
  obtain ⟨hgrid, hnc⟩ := isBitTrue_boolAnd_split _ _ h
  set T := polyFromTable mU.length wU.length tTable
  set HP := polyFromTable hpDegU.length wU.length hpTable
  set A0 := poly1FromTable rDegU.length wU.length a0Coeffs
  set A1 := poly1FromTable rDegU.length wU.length a1Coeffs
  set R := pellConicPoly (signedBitsVal DWord) (signedBitsVal MWord)
    (signedBitsVal aWord) (signedBitsVal bWord) (signedBitsVal lamWord)
  constructor
  · -- Non-constancy of (A0, A1)
    rcases isBitTrue_boolOr_split _ _ hnc with ha0 | ha1
    · left
      have hdep : ∀ u v : List Bool, u.length = v.length →
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: u)))) =
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a0Coeffs (true :: v)))) := by
        intro u v huv
        rw [sliceAt_length_dep wU wU a0Coeffs (true :: u) (true :: v) rfl (by simp [huv])]
      rw [existsRange_eq _ _ hdep] at ha0
      split_ifs at ha0 with hex
      · obtain ⟨k, hk, hkt⟩ := hex
        have hnz := signedNeZero_of_not_isZero _ hkt
        have hcoeff : A0.coeff (k + 1) = signedBitsVal (sliceAt wU a0Coeffs (true :: List.replicate k true)) := by
          unfold A0 poly1FromTable
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
          rw [if_pos (by omega)]
          exact congrArg signedBitsVal
            (sliceAt_length_dep (List.replicate wU.length true) wU a0Coeffs
              (List.replicate (k + 1) true) (true :: List.replicate k true) (by simp) (by simp))
        have hdeg_ge : k + 1 ≤ A0.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hnz)
        omega
      · simp [isBitTrue] at ha0
    · right
      have hdep : ∀ u v : List Bool, u.length = v.length →
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a1Coeffs u))) =
          isBitTrue (boolNot (signedIsZeroBits (sliceAt wU a1Coeffs v))) := by
        intro u v huv
        rw [sliceAt_length_dep wU wU a1Coeffs u v rfl huv]
      rw [existsRange_eq _ _ hdep] at ha1
      split_ifs at ha1 with hex
      · obtain ⟨k, hk, hkt⟩ := hex
        have hnz := signedNeZero_of_not_isZero _ hkt
        have hk' : k < rDegU.length + 1 := by simpa using hk
        have hcoeff : A1.coeff k = signedBitsVal (sliceAt wU a1Coeffs (List.replicate k true)) := by
          unfold A1 poly1FromTable
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
          rw [if_pos hk']
          exact congrArg signedBitsVal
            (sliceAt_length_dep (List.replicate wU.length true) wU a1Coeffs _ _ (by simp) rfl)
        intro hA10
        rw [hA10, Polynomial.coeff_zero] at hcoeff
        exact hnz hcoeff.symm
      · simp [isBitTrue] at ha1
  · -- Polynomial identity on the grid
    set MZ : IntBivPoly := MvPolynomial.C (signedBitsVal MWord) * Smale5.varX + MvPolynomial.C (signedBitsVal aWord)
    set F : IntBivPoly := MvPolynomial.C (signedBitsVal scaleWord) * T -
      (R * HP + (liftPolyY A0 + MZ * liftPolyY A1))
    set N : ℕ := mU.length + hpDegU.length + rDegU.length + 3
    have hdegF : F.totalDegree ≤ N := by
      have hT : T.totalDegree ≤ mU.length := polyFromTable_totalDegree_le mU.length wU.length tTable
      have hR : R.totalDegree ≤ 2 := totalDegree_pellConicPoly_le (signedBitsVal DWord) (signedBitsVal MWord)
        (signedBitsVal aWord) (signedBitsVal bWord) (signedBitsVal lamWord)
      have hHP : HP.totalDegree ≤ hpDegU.length := polyFromTable_totalDegree_le hpDegU.length wU.length hpTable
      have hA0 : (liftPolyY A0).totalDegree ≤ rDegU.length :=
        (totalDegree_liftPolyY_le A0).trans (poly1FromTable_natDegree_le rDegU.length wU.length a0Coeffs)
      have hA1 : (liftPolyY A1).totalDegree ≤ rDegU.length :=
        (totalDegree_liftPolyY_le A1).trans (poly1FromTable_natDegree_le rDegU.length wU.length a1Coeffs)
      have hMZ : MZ.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        exact (totalDegree_C_mul_le _ _).trans (by simp [Smale5.varX, MvPolynomial.totalDegree_X])
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_C_mul_le _ _).trans (by omega)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) ?_)
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hgrid_ev : ∀ u v : ℕ, u ≤ N → v ≤ N → Smale5.evalInt F u v = 0 := by
      set boundU := true :: (mU ++ hpDegU ++ rDegU ++ [true, true, true])
      have hblen : boundU.length = N + 1 := by simp [boundU, N]; omega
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
          rw [signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local, hu12]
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
          rw [signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local, hu12]
        rw [forallRange_eq _ _ (hdep_in _), forallRange_eq _ _ (hdep_in _)]
        congr 1
        refine if_congr (forall_congr' fun k => forall_congr' fun _ => ?_) rfl rfl
        rw [signedEqBits_eq, signedEqBits_eq]
        simp only [signedMulBits_val, signedAddBits_val, evalPoly2Bits_val, evalRBits_val, hz_eq]
      rw [forallRange_eq _ _ hdep_out] at hgrid
      split_ifs at hgrid with hall_z
      · intro u v hu hv
        have hz_ok := hall_z u (by omega)
        rw [forallRange_eq _ _ (hdep_in _)] at hz_ok
        split_ifs at hz_ok with hall_w
        · have hzw := hall_w v (by omega)
          rw [signedEqBits_true_iff, signedMulBits_val, signedAddBits_val, signedMulBits_val,
            signedAddBits_val, signedMulBits_val, signedAddBits_val, signedMulBits_val,
            evalPoly2Bits_val, evalPoly2Bits_val, evalRBits_val,
            ← poly1FromTable_eval, ← poly1FromTable_eval,
            signedBitsVal_encodeNatUnary_local, signedBitsVal_encodeNatUnary_local,
            List.length_replicate, List.length_replicate] at hzw
          have hev : Smale5.evalInt F (u : ℤ) (v : ℤ) =
              signedBitsVal scaleWord * Smale5.evalInt T (u : ℤ) (v : ℤ) -
              (Smale5.evalInt R (u : ℤ) (v : ℤ) * Smale5.evalInt HP (u : ℤ) (v : ℤ) +
                (A0.eval (v : ℤ) + (signedBitsVal MWord * (u : ℤ) + signedBitsVal aWord) * A1.eval (v : ℤ))) := by
            dsimp only [F, MZ]
            have h1 : Smale5.evalInt (MvPolynomial.C (signedBitsVal scaleWord) * T -
                (R * HP + (liftPolyY A0 + (MvPolynomial.C (signedBitsVal MWord) * Smale5.varX + MvPolynomial.C (signedBitsVal aWord)) * liftPolyY A1))) u v =
                signedBitsVal scaleWord * Smale5.evalInt T u v -
                (Smale5.evalInt R u v * Smale5.evalInt HP u v +
                  (Smale5.evalInt (liftPolyY A0) u v + (signedBitsVal MWord * u + signedBitsVal aWord) * Smale5.evalInt (liftPolyY A1) u v)) := by
              unfold Smale5.evalInt Smale5.varX; simp [map_sub, map_add, map_mul]
            rw [h1, evalInt_liftPolyY, evalInt_liftPolyY]
          rw [hev, evalInt_pellConicPoly]
          linarith [hzw]
        · simp [isBitTrue] at hz_ok
      · simp [isBitTrue] at hgrid
    have hF0 : F = 0 := poly2_eq_zero_of_eval_grid F N hdegF hgrid_ev
    intro z w hR0
    have h0 : Smale5.evalInt F z w = 0 := by rw [hF0]; unfold Smale5.evalInt; simp
    have hev : Smale5.evalInt F z w =
        signedBitsVal scaleWord * Smale5.evalInt T z w -
        (Smale5.evalInt R z w * Smale5.evalInt HP z w +
          (A0.eval w + (signedBitsVal MWord * z + signedBitsVal aWord) * A1.eval w)) := by
      dsimp only [F, MZ]
      have h1 : Smale5.evalInt (MvPolynomial.C (signedBitsVal scaleWord) * T -
          (R * HP + (liftPolyY A0 + (MvPolynomial.C (signedBitsVal MWord) * Smale5.varX + MvPolynomial.C (signedBitsVal aWord)) * liftPolyY A1))) z w =
          signedBitsVal scaleWord * Smale5.evalInt T z w -
          (Smale5.evalInt R z w * Smale5.evalInt HP z w +
            (Smale5.evalInt (liftPolyY A0) z w + (signedBitsVal MWord * z + signedBitsVal aWord) * Smale5.evalInt (liftPolyY A1) z w)) := by
        unfold Smale5.evalInt Smale5.varX; simp [map_sub, map_add, map_mul]
      rw [h1, evalInt_liftPolyY, evalInt_liftPolyY]
    rw [hev, evalInt_pellConicPoly, show (signedBitsVal MWord * z + signedBitsVal aWord) ^ 2 -
      signedBitsVal DWord * (signedBitsVal MWord * w + signedBitsVal bWord) ^ 2 - signedBitsVal lamWord = 0 by linarith,
      zero_mul, zero_add] at h0
    linarith [h0]

/-! ### 3. Full Pell conic `BitPoly` verifier and soundness -/

/-- Witness layout for `pellConicVerifyBits`:
`packPair headBlock (packPair paramBlock (packPair remBlock dagW))` where:
- `headBlock` = `(dU, wU, table, DWord, qWord, MWord, aWord, bWord, lamWord)`
- `paramBlock` = `(mU, pTable, qTable, cWord, hDegU, hTable)`
- `remBlock` = `(pickQ, scaleWord, hpDegU, hpTable, rDegU, a0Coeffs, a1Coeffs)`
- `dagW` = Lagarias DAG witness. -/
def pellConicVerifyBitsRaw (x w : List Bool) : List Bool :=
  let headBlock := unpackFst w
  let rMain1 := unpackSnd w
  let paramBlock := unpackFst rMain1
  let rMain2 := unpackSnd rMain1
  let remBlock := unpackFst rMain2
  let dagW := unpackSnd rMain2
  -- Unpack headBlock
  let dU := unpackFst headBlock
  let h1 := unpackSnd headBlock
  let wU := unpackFst h1
  let h2 := unpackSnd h1
  let table := unpackFst h2
  let h3 := unpackSnd h2
  let DWord := unpackFst h3
  let h4 := unpackSnd h3
  let qWord := unpackFst h4
  let h5 := unpackSnd h4
  let MWord := unpackFst h5
  let h6 := unpackSnd h5
  let aWord := unpackFst h6
  let h7 := unpackSnd h6
  let bWord := unpackFst h7
  let lamWord := unpackSnd h7
  -- Unpack paramBlock
  let mU := unpackFst paramBlock
  let p1 := unpackSnd paramBlock
  let pTable := unpackFst p1
  let p2 := unpackSnd p1
  let qTable := unpackFst p2
  let p3 := unpackSnd p2
  let cWord := unpackFst p3
  let p4 := unpackSnd p3
  let hDegU := unpackFst p4
  let hTable := unpackSnd p4
  -- Unpack remBlock
  let pickQ := unpackFst remBlock
  let rb1 := unpackSnd remBlock
  let scaleWord := unpackFst rb1
  let rb2 := unpackSnd rb1
  let hpDegU := unpackFst rb2
  let rb3 := unpackSnd rb2
  let hpTable := unpackFst rb3
  let rb4 := unpackSnd rb3
  let rDegU := unpackFst rb4
  let rb5 := unpackSnd rb4
  let a0Coeffs := unpackFst rb5
  let a1Coeffs := unpackSnd rb5
  -- Checks
  let encOk := boolAnd (bitsEq (reencodeDenseFromTable dU wU table) x) (topRowNonzero dU wU table)
  let qPlus1 := signedAddBits qWord signedOneWord
  let paramOk := boolAnd (signedPosBits DWord)
    (boolAnd (signedLtBits (signedMulBits qWord qWord) DWord)
    (boolAnd (signedLtBits DWord (signedMulBits qPlus1 qPlus1))
    (boolAnd (signedPosBits MWord)
    (boolAnd (boolNot (signedIsZeroBits lamWord))
    (boolAnd (boolNot (signedIsZeroBits cWord))
             (boolNot (signedIsZeroBits scaleWord)))))))
  let divOk := pellDivGridCheck dU wU table DWord MWord aWord bWord lamWord
    mU pTable qTable cWord hDegU hTable
  let remOk := match pickQ with
    | true :: _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
        mU qTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs
    | _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
        mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs
  let dagOk := lagariasDagVerifyBitsRaw wU DWord MWord aWord bWord lamWord dagW
  boolAnd encOk (boolAnd paramOk (boolAnd divOk (boolAnd remOk dagOk)))

def pellConicVerifyBits (x w : List Bool) : Bool :=
  isBitTrue (pellConicVerifyBitsRaw x w)

theorem pellConicVerifyBitsRaw_bitPoly {m : ℕ} {fx fw : (Fin m → List Bool) → List Bool}
    (hx : BitPoly fx) (hw : BitPoly fw) :
    BitPoly (fun v => pellConicVerifyBitsRaw (fx v) (fw v)) := by
  unfold pellConicVerifyBitsRaw
  have hHead := BitPoly.unpackFst hw
  have hMain1 := BitPoly.unpackSnd hw
  have hParam := BitPoly.unpackFst hMain1
  have hMain2 := BitPoly.unpackSnd hMain1
  have hRem := BitPoly.unpackFst hMain2
  have hDag := BitPoly.unpackSnd hMain2
  -- headBlock
  have hd := BitPoly.unpackFst hHead
  have hh1 := BitPoly.unpackSnd hHead
  have hwU := BitPoly.unpackFst hh1
  have hh2 := BitPoly.unpackSnd hh1
  have htab := BitPoly.unpackFst hh2
  have hh3 := BitPoly.unpackSnd hh2
  have hD := BitPoly.unpackFst hh3
  have hh4 := BitPoly.unpackSnd hh3
  have hq := BitPoly.unpackFst hh4
  have hh5 := BitPoly.unpackSnd hh4
  have hM := BitPoly.unpackFst hh5
  have hh6 := BitPoly.unpackSnd hh5
  have ha := BitPoly.unpackFst hh6
  have hh7 := BitPoly.unpackSnd hh6
  have hb := BitPoly.unpackFst hh7
  have hlam := BitPoly.unpackSnd hh7
  -- paramBlock
  have hmU := BitPoly.unpackFst hParam
  have hp1 := BitPoly.unpackSnd hParam
  have hpT := BitPoly.unpackFst hp1
  have hp2 := BitPoly.unpackSnd hp1
  have hqT := BitPoly.unpackFst hp2
  have hp3 := BitPoly.unpackSnd hp2
  have hc := BitPoly.unpackFst hp3
  have hp4 := BitPoly.unpackSnd hp3
  have hhD := BitPoly.unpackFst hp4
  have hhT := BitPoly.unpackSnd hp4
  -- remBlock
  have hpick := BitPoly.unpackFst hRem
  have hrb1 := BitPoly.unpackSnd hRem
  have hsc := BitPoly.unpackFst hrb1
  have hrb2 := BitPoly.unpackSnd hrb1
  have hhpD := BitPoly.unpackFst hrb2
  have hrb3 := BitPoly.unpackSnd hrb2
  have hhpT := BitPoly.unpackFst hrb3
  have hrb4 := BitPoly.unpackSnd hrb3
  have hrD := BitPoly.unpackFst hrb4
  have hrb5 := BitPoly.unpackSnd hrb4
  have ha0 := BitPoly.unpackFst hrb5
  have ha1 := BitPoly.unpackSnd hrb5
  -- Combine
  have hencOk := BitPoly.boolAnd (bitsEq_bitPoly (reencodeDenseFromTable_bitPoly hd hwU htab) hx)
    (topRowNonzero_bitPoly hd hwU htab)
  have hqP1 := signedAddBits_bitPoly hq (BitPoly.const signedOneWord)
  have hparamOk := BitPoly.boolAnd (signedPosBits_bitPoly hD)
    (BitPoly.boolAnd (signedLtBits_bitPoly (signedMulBits_bitPoly hq hq) hD)
    (BitPoly.boolAnd (signedLtBits_bitPoly hD (signedMulBits_bitPoly hqP1 hqP1))
    (BitPoly.boolAnd (signedPosBits_bitPoly hM)
    (BitPoly.boolAnd (BitPoly.boolNot (signedIsZeroBits_bitPoly hlam))
    (BitPoly.boolAnd (BitPoly.boolNot (signedIsZeroBits_bitPoly hc))
      (BitPoly.boolNot (signedIsZeroBits_bitPoly hsc)))))))
  have hdivOk := pellDivGridCheck_bitPoly hd hwU htab hD hM ha hb hlam hmU hpT hqT hc hhD hhT
  have hremP := pellPseudoRemGridCheck_bitPoly hwU hD hM ha hb hlam hmU hpT hsc hhpD hhpT hrD ha0 ha1
  have hremQ := pellPseudoRemGridCheck_bitPoly hwU hD hM ha hb hlam hmU hqT hsc hhpD hhpT hrD ha0 ha1
  have hremOk : BitPoly (fun v =>
      match unpackFst (unpackFst (unpackSnd (unpackSnd (fw v)))) with
      | true :: _ => pellPseudoRemGridCheck (unpackFst (unpackSnd (unpackFst (fw v))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v)))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))))
          (unpackFst (unpackFst (unpackSnd (fw v))))
          (unpackFst (unpackSnd (unpackSnd (unpackFst (unpackSnd (fw v))))))
          (unpackFst (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))
          (unpackFst (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v)))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v)))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))))))
      | _ => pellPseudoRemGridCheck (unpackFst (unpackSnd (unpackFst (fw v))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v)))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (fw v))))))))))
          (unpackFst (unpackFst (unpackSnd (fw v))))
          (unpackFst (unpackSnd (unpackFst (unpackSnd (fw v)))))
          (unpackFst (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))
          (unpackFst (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v)))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v)))))))))
          (unpackFst (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v))))))))))
          (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackSnd (unpackFst (unpackSnd (unpackSnd (fw v)))))))))) ) := by
    refine BitPoly.of_eq (BitPoly.cond hpick hremP hremP hremQ) fun v => ?_
    cases unpackFst (unpackFst (unpackSnd (unpackSnd (fw v)))) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hdagOk := lagariasDagVerifyBitsRaw_bitPoly hwU hD hM ha hb hlam hDag
  exact BitPoly.boolAnd hencOk (BitPoly.boolAnd hparamOk (BitPoly.boolAnd hdivOk (BitPoly.boolAnd hremOk hdagOk)))

/-- Soundness of `pellConicVerifyBits`: any accepted witness proves `Smale5.InfinitudeLang x`. -/
theorem pellConicVerifyBits_sound (x w : List Bool) (h : pellConicVerifyBits x w = true) :
    Smale5.InfinitudeLang x := by
  unfold pellConicVerifyBits pellConicVerifyBitsRaw at h
  set headBlock := unpackFst w
  set rMain1 := unpackSnd w
  set paramBlock := unpackFst rMain1
  set rMain2 := unpackSnd rMain1
  set remBlock := unpackFst rMain2
  set dagW := unpackSnd rMain2
  set dU := unpackFst headBlock
  set h1 := unpackSnd headBlock
  set wU := unpackFst h1
  set h2 := unpackSnd h1
  set table := unpackFst h2
  set h3 := unpackSnd h2
  set DWord := unpackFst h3
  set h4 := unpackSnd h3
  set qWord := unpackFst h4
  set h5 := unpackSnd h4
  set MWord := unpackFst h5
  set h6 := unpackSnd h5
  set aWord := unpackFst h6
  set h7 := unpackSnd h6
  set bWord := unpackFst h7
  set lamWord := unpackSnd h7
  set mU := unpackFst paramBlock
  set p1 := unpackSnd paramBlock
  set pTable := unpackFst p1
  set p2 := unpackSnd p1
  set qTable := unpackFst p2
  set p3 := unpackSnd p2
  set cWord := unpackFst p3
  set p4 := unpackSnd p3
  set hDegU := unpackFst p4
  set hTable := unpackSnd p4
  set pickQ := unpackFst remBlock
  set rb1 := unpackSnd remBlock
  set scaleWord := unpackFst rb1
  set rb2 := unpackSnd rb1
  set hpDegU := unpackFst rb2
  set rb3 := unpackSnd rb2
  set hpTable := unpackFst rb3
  set rb4 := unpackSnd rb3
  set rDegU := unpackFst rb4
  set rb5 := unpackSnd rb4
  set a0Coeffs := unpackFst rb5
  set a1Coeffs := unpackSnd rb5
  obtain ⟨hencOk, hrest1⟩ := isBitTrue_boolAnd_split _ _ h
  obtain ⟨hparamOk, hrest2⟩ := isBitTrue_boolAnd_split _ _ hrest1
  obtain ⟨hdivOk, hrest3⟩ := isBitTrue_boolAnd_split _ _ hrest2
  obtain ⟨hremOk, hdagOk⟩ := isBitTrue_boolAnd_split _ _ hrest3
  -- 1. Re-encoding matches x
  obtain ⟨heqBits, htopBits⟩ := isBitTrue_boolAnd_split _ _ hencOk
  rw [bitsEq_eq] at heqBits
  have heq : reencodeDenseFromTable dU wU table = x := by
    by_contra hne; rw [ite_eq_right (fun h' => absurd h' hne)] at heqBits; cases heqBits
  have htop : topRowNonzero dU wU table = [true] := topRowNonzero_eq_true dU wU table htopBits
  obtain ⟨hdec, _⟩ := reencodeDense_sound dU wU table x heq htop
  -- 2. Parameter inequalities
  obtain ⟨hDposB, hp1'⟩ := isBitTrue_boolAnd_split _ _ hparamOk
  obtain ⟨hqLoB, hp2'⟩ := isBitTrue_boolAnd_split _ _ hp1'
  obtain ⟨hqHiB, hp3'⟩ := isBitTrue_boolAnd_split _ _ hp2'
  obtain ⟨hMposB, hp4'⟩ := isBitTrue_boolAnd_split _ _ hp3'
  obtain ⟨hlamNzB, hp5'⟩ := isBitTrue_boolAnd_split _ _ hp4'
  obtain ⟨hcNzB, hscNzB⟩ := isBitTrue_boolAnd_split _ _ hp5'
  have hDpos : 0 < signedBitsVal DWord := (signedPosBits_true_iff _).mp hDposB
  have hqLo : signedBitsVal qWord ^ 2 < signedBitsVal DWord := by
    have := (signedLtBits_true_iff _ _).mp hqLoB
    rw [signedMulBits_val] at this; linarith [sq (signedBitsVal qWord)]
  have hqHi : signedBitsVal DWord < (signedBitsVal qWord + 1) ^ 2 := by
    have := (signedLtBits_true_iff _ _).mp hqHiB
    rw [signedMulBits_val, signedAddBits_val, signedOneWord_val] at this
    linarith [sq (signedBitsVal qWord + 1)]
  have hDnsq : ¬ IsSquare (signedBitsVal DWord) := not_isSquare_of_sq_lt_lt_succ_sq hqLo hqHi
  have hMpos : 0 < signedBitsVal MWord := (signedPosBits_true_iff _).mp hMposB
  have hlamNz : signedBitsVal lamWord ≠ 0 := signedNeZero_of_not_isZero _ hlamNzB
  have hcNz : signedBitsVal cWord ≠ 0 := signedNeZero_of_not_isZero _ hcNzB
  have hscNz : signedBitsVal scaleWord ≠ 0 := signedNeZero_of_not_isZero _ hscNzB
  -- Lift M to ℕ
  set Mnat : ℕ := (signedBitsVal MWord).toNat
  have hMnat_eq : (Mnat : ℤ) = signedBitsVal MWord := Int.toNat_of_nonneg (by omega)
  have hMnat_ge1 : 1 ≤ Mnat := by omega
  -- 3. Non-trivial Pell unit from Mathlib
  have hPellUnit : ∃ r s : ℤ, 1 ≤ r ∧ 1 ≤ s ∧ r ^ 2 - signedBitsVal DWord * s ^ 2 = 1 := by
    obtain ⟨sol, hx1, hy0⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hDpos hDnsq
    exact ⟨sol.x, sol.y, by omega, by omega, sol.prop⟩
  obtain ⟨r, s, hr, hs, hunit⟩ := hPellUnit
  -- 4. Base solution from Lagarias DAG
  obtain ⟨z0, w0, hbase⟩ := lagariasDagVerifyBits_sound wU DWord MWord aWord bWord lamWord dagW hdagOk
  -- 5. Divisibility from grid check
  have hdiv := pellDivGridCheck_sound dU wU table DWord MWord aWord bWord lamWord
    mU pTable qTable cWord hDegU hTable hcNz hdivOk
  -- 6. Pseudo-remainder non-constancy from grid check
  have hrem_either :
      (1 ≤ (poly1FromTable rDegU.length wU.length a0Coeffs).natDegree ∨
        poly1FromTable rDegU.length wU.length a1Coeffs ≠ 0) ∧
      ((∀ z w : ℤ, ((Mnat : ℤ) * z + signedBitsVal aWord) ^ 2 -
            signedBitsVal DWord * ((Mnat : ℤ) * w + signedBitsVal bWord) ^ 2 = signedBitsVal lamWord →
          signedBitsVal scaleWord * Smale5.evalInt (polyFromTable mU.length wU.length pTable) z w =
            (poly1FromTable rDegU.length wU.length a0Coeffs).eval w +
            ((Mnat : ℤ) * z + signedBitsVal aWord) *
              (poly1FromTable rDegU.length wU.length a1Coeffs).eval w) ∨
       (∀ z w : ℤ, ((Mnat : ℤ) * z + signedBitsVal aWord) ^ 2 -
            signedBitsVal DWord * ((Mnat : ℤ) * w + signedBitsVal bWord) ^ 2 = signedBitsVal lamWord →
          signedBitsVal scaleWord * Smale5.evalInt (polyFromTable mU.length wU.length qTable) z w =
            (poly1FromTable rDegU.length wU.length a0Coeffs).eval w +
            ((Mnat : ℤ) * z + signedBitsVal aWord) *
              (poly1FromTable rDegU.length wU.length a1Coeffs).eval w)) := by
    have hremOk' : isBitTrue (match pickQ with
      | true :: _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
          mU qTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs
      | _ => pellPseudoRemGridCheck wU DWord MWord aWord bWord lamWord
          mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs) = true := hremOk
    cases hpk : pickQ with
    | nil =>
      rw [hpk] at hremOk'
      obtain ⟨hnc, hpr⟩ := pellPseudoRemGridCheck_sound wU DWord MWord aWord bWord lamWord
        mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs hremOk'
      exact ⟨hnc, Or.inl (fun z w hR => by rw [hMnat_eq] at hR ⊢; exact hpr z w hR)⟩
    | cons b bs =>
      cases b with
      | false =>
        rw [hpk] at hremOk'
        obtain ⟨hnc, hpr⟩ := pellPseudoRemGridCheck_sound wU DWord MWord aWord bWord lamWord
          mU pTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs hremOk'
        exact ⟨hnc, Or.inl (fun z w hR => by rw [hMnat_eq] at hR ⊢; exact hpr z w hR)⟩
      | true =>
        rw [hpk] at hremOk'
        obtain ⟨hnc, hqr⟩ := pellPseudoRemGridCheck_sound wU DWord MWord aWord bWord lamWord
          mU qTable scaleWord hpDegU hpTable rDegU a0Coeffs a1Coeffs hremOk'
        exact ⟨hnc, Or.inr (fun z w hR => by rw [hMnat_eq] at hR ⊢; exact hqr z w hR)⟩
  -- 7. Apply Section 3 Pell conic soundness
  refine ⟨polyFromTable dU.length wU.length table, hdec, ?_⟩
  exact Smale5.pellConic_pseudoDiv_cert_sound
    (polyFromTable dU.length wU.length table)
    (polyFromTable mU.length wU.length pTable)
    (polyFromTable mU.length wU.length qTable)
    (signedBitsVal DWord) r s (signedBitsVal lamWord)
    (signedBitsVal aWord) (signedBitsVal bWord) z0 w0 (signedBitsVal scaleWord) Mnat
    (poly1FromTable rDegU.length wU.length a0Coeffs)
    (poly1FromTable rDegU.length wU.length a1Coeffs)
    hDpos hDnsq hr hs hunit hlamNz hMnat_ge1 hscNz
    (by rw [hMnat_eq]; exact hbase)
    (fun z w hR => by rw [hMnat_eq] at hR; exact hdiv z w hR)
    hrem_either.1 hrem_either.2

theorem pellConicVerifyBits_sound_feasibility (x w : List Bool) (h : pellConicVerifyBits x w = true) :
    Smale5.FeasibilityLang x := by
  obtain ⟨f, hdec, hinf⟩ := pellConicVerifyBits_sound x w h
  exact ⟨f, hdec, hinf.nonempty⟩

end Smale5.Machine
