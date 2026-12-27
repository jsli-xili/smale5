/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Smale5.Local.GeneralRootAndODEBounds
import Smale5.Series.DeflationDiskNorm
import Smale5.Series.RescaleCorner
import Smale5.Series.DiscriminantTail

/-! # Valuations on power series

The coefficient Gauss valuation allows the estimates for a polynomial equation to be
applied to its formal roots.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

local instance {L : Type*} [Field L] (V : ValuationSubring L) :
    IsLocalRing V.toSubring := V.isLocalRing

open Polynomial

/-- The natural embedding of `A⟦T⟧` into `K⸨T⸩`, induced by an injective coefficient map
`A → K`. -/
def powerSeriesToLaurentSeries
    {A K : Type*} [CommRing A] [Field K] (ι : A →+* K) :
    PowerSeries A →+* LaurentSeries K :=
  (algebraMap (PowerSeries K) (LaurentSeries K)).comp (PowerSeries.map ι)

/-- Coefficientwise injectivity followed by the localization embedding into Laurent series. -/
theorem powerSeriesToLaurentSeries_injective
    {A K : Type*} [CommRing A] [Field K] (ι : A →+* K)
    (hι : Function.Injective ι) :
    Function.Injective (powerSeriesToLaurentSeries ι) := by
  exact (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp
    (PowerSeries.map_injective ι hι)

/-- Turn a coefficient family `c j k` into a polynomial in `Y` with coefficients in `R⟦T⟧`.
The `j`-th coefficient is the full formal series `∑ₖ c j k T^k`. -/
noncomputable def powerSeriesBivPoly {R : Type*} [CommRing R]
    (c : ℕ → ℕ → R) (d : ℕ) : Polynomial (PowerSeries R) :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.monomial j (PowerSeries.mk (c j))

lemma powerSeriesBivPoly_coeff {R : Type*} [CommRing R]
    (c : ℕ → ℕ → R) (d j : ℕ) :
    (powerSeriesBivPoly c d).coeff j =
      if j ≤ d then PowerSeries.mk (c j) else 0 := by
  simp only [powerSeriesBivPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi
    have hi_lt : i < d + 1 := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

lemma powerSeriesBivPoly_natDegree_le {R : Type*} [CommRing R]
    (c : ℕ → ℕ → R) (d : ℕ) :
    (powerSeriesBivPoly c d).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [powerSeriesBivPoly_coeff, ite_eq_right (by omega)]

lemma powerSeriesBivPoly_natDegree_eq {R : Type*} [CommRing R] [Nontrivial R]
    {c : ℕ → ℕ → R} {d : ℕ} (hc : IsMonicSeries c d) :
    (powerSeriesBivPoly c d).natDegree = d := by
  have htop : (powerSeriesBivPoly c d).coeff d = 1 := by
    rw [powerSeriesBivPoly_coeff, ite_eq_left le_rfl]
    ext k
    simp [PowerSeries.coeff_mk, hc.1 k]
  refine le_antisymm (powerSeriesBivPoly_natDegree_le c d)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [htop]
  exact one_ne_zero

lemma powerSeriesBivPoly_monic {R : Type*} [CommRing R] [Nontrivial R]
    {c : ℕ → ℕ → R} {d : ℕ} (hc : IsMonicSeries c d) :
    (powerSeriesBivPoly c d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff,
    powerSeriesBivPoly_natDegree_eq hc]
  have htop : (powerSeriesBivPoly c d).coeff d = 1 := by
    rw [powerSeriesBivPoly_coeff, ite_eq_left le_rfl]
    ext k
    simp [PowerSeries.coeff_mk, hc.1 k]
  exact htop

lemma powerSeriesBivPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : ℕ → ℕ → R) (d : ℕ) :
    (powerSeriesBivPoly c d).map (PowerSeries.map f) =
      powerSeriesBivPoly (fun j k => f (c j k)) d := by
  ext j : 1
  rw [Polynomial.coeff_map, powerSeriesBivPoly_coeff, powerSeriesBivPoly_coeff]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, ite_eq_left hj]
    apply PowerSeries.ext
    intro k
    simp [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  · rw [ite_eq_right hj, ite_eq_right hj]
    simp

lemma powerSeriesBivPoly_eval_coeff_eq_cauchy
    {R : Type*} [CommRing R] {c : ℕ → ℕ → R} {y : ℕ → R} {d n : ℕ}
    (hc : IsMonicSeries c d) :
    PowerSeries.coeff n ((powerSeriesBivPoly c d).eval (PowerSeries.mk y)) =
      cauchyPow y d n +
        ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) n := by
  have hpow_coeff : ∀ j n,
      PowerSeries.coeff n ((PowerSeries.mk y) ^ j) = cauchyPow y j n := by
    intro j
    induction j with
    | zero =>
        intro n
        simp [cauchyPow]
    | succ j ih =>
        intro n
        rw [pow_succ, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => PowerSeries.coeff a ((PowerSeries.mk y) ^ j) *
              PowerSeries.coeff b (PowerSeries.mk y)) n,
          cauchyPow_succ_apply, cauchyMul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i, PowerSeries.coeff_mk]
  have hmul_coeff : ∀ j,
      PowerSeries.coeff n (PowerSeries.mk (c j) * (PowerSeries.mk y) ^ j) =
        cauchyMul (c j) (cauchyPow y j) n := by
    intro j
    rw [PowerSeries.coeff_mul, cauchyMul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (PowerSeries.mk (c j)) *
          PowerSeries.coeff b ((PowerSeries.mk y) ^ j)) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [PowerSeries.coeff_mk, hpow_coeff]
  have htopSeries : PowerSeries.mk (c d) = 1 := by
    apply PowerSeries.ext
    intro k
    simp [PowerSeries.coeff_mk, hc.1 k]
  have htop :
      PowerSeries.coeff n ((powerSeriesBivPoly c d).coeff d * (PowerSeries.mk y) ^ d) =
        cauchyPow y d n := by
    rw [powerSeriesBivPoly_coeff, ite_eq_left le_rfl, htopSeries, one_mul, hpow_coeff]
  have hlow :
      (∑ j ∈ Finset.range d,
        PowerSeries.coeff n ((powerSeriesBivPoly c d).coeff j * (PowerSeries.mk y) ^ j)) =
        ∑ j ∈ Finset.range d, cauchyMul (c j) (cauchyPow y j) n := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ d := le_of_lt (Finset.mem_range.mp hj)
    rw [powerSeriesBivPoly_coeff, ite_eq_left hjd, hmul_coeff]
  rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (powerSeriesBivPoly_natDegree_le c d)), map_sum,
    Finset.sum_range_succ, hlow, htop, add_comm]

/-- The exact truncation-root condition implies that the full power-series polynomial
annihilates the full formal root. -/
theorem powerSeriesBivPoly_eval_eq_zero_of_bivTrunc_root
    {R : Type*} [CommRing R] {c : ℕ → ℕ → R} {y : ℕ → R} {d : ℕ}
    (hc : IsMonicSeries c d)
    (hroot : ∀ M, (Polynomial.X : Polynomial R) ^ M ∣
      (bivTrunc c M d).eval (seqTrunc y M)) :
    (powerSeriesBivPoly c d).eval (PowerSeries.mk y) = 0 := by
  apply PowerSeries.ext
  intro n
  have hzero :
      ((bivTrunc c (n + 1) d).eval (seqTrunc y (n + 1))).coeff n = 0 :=
    (Polynomial.X_pow_dvd_iff.mp (hroot (n + 1))) n (by omega)
  rw [bivTrunc_eval_coeff_eq_cauchy_ddn hc] at hzero
  rw [powerSeriesBivPoly_eval_coeff_eq_cauchy hc]
  exact hzero

/--
**Coefficient-Gauss valuation extension for a monic formal-series root.**

Let `A` be a local domain embedded in a field `K`.  The prime of `A⟦T⟧` is the kernel of
coefficientwise reduction to `ResidueField A`.  Localizing the image at this prime keeps `T`
invertible.  Every actual Laurent-series root of a monic polynomial over `A⟦T⟧` is integral
over the resulting dominating valuation subring, hence belongs to it.

The returned map `fV` records the embedding of the entire coefficient power-series ring into
that valuation subring.  Its constant restriction is local, and `fV X` is a unit.  Thus the
induced residue-field map on constants and the nonzero residue of `T` are both available for
subsequent residue-factor arguments.
-/
theorem exists_coefficient_gauss_valuation_subring_of_monic_root
    {A K : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] [Field K]
    (ι : A →+* K) (hι : Function.Injective ι)
    {P : Polynomial (PowerSeries A)} {y : LaurentSeries K}
    (hPmon : P.Monic) (hPdeg : P.natDegree ≠ 0)
    (hroot : (P.map (powerSeriesToLaurentSeries ι)).eval y = 0) :
    ∃ V : ValuationSubring (LaurentSeries K),
      y ∈ V.toSubring ∧
      ∃ fV : PowerSeries A →+* V.toSubring,
        (algebraMap V.toSubring (LaurentSeries K)).comp fV =
          powerSeriesToLaurentSeries ι ∧
        IsLocalHom (fV.comp PowerSeries.C) ∧
        IsUnit (fV PowerSeries.X) ∧
        (∀ z, PowerSeries.map (IsLocalRing.residue A) z = 0 →
          fV z ∈ IsLocalRing.maximalIdeal V.toSubring) ∧
        (∀ z, PowerSeries.map (IsLocalRing.residue A) z ≠ 0 →
          IsUnit (fV z)) := by
  classical
  let f : PowerSeries A →+* LaurentSeries K := powerSeriesToLaurentSeries ι
  have hf : Function.Injective f := powerSeriesToLaurentSeries_injective ι hι
  let S : Subring (LaurentSeries K) := f.range
  let e : PowerSeries A ≃+* S :=
    RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let q : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  let g : S →+* PowerSeries (IsLocalRing.ResidueField A) :=
    (PowerSeries.map q).comp e.symm.toRingHom
  let p : Ideal S := RingHom.ker g
  have hp : p.IsPrime := RingHom.ker_isPrime g
  letI : p.IsPrime := hp
  let R₀ : LocalSubring (LaurentSeries K) := LocalSubring.ofPrime S p
  let iSR₀ : S →+* R₀.toSubring := algebraMap S R₀.toSubring
  let fR₀ : PowerSeries A →+* R₀.toSubring := iSR₀.comp e
  let constR₀ : A →+* R₀.toSubring := fR₀.comp PowerSeries.C
  have hconstR₀ : IsLocalHom constR₀ := by
    refine ((IsLocalRing.local_hom_TFAE constR₀).out 4 1).mp ?_
    intro a ha
    have hqa : q a = 0 := (IsLocalRing.residue_eq_zero_iff a).2 ha
    have hpa : e (PowerSeries.C a) ∈ p := by
      change g (e (PowerSeries.C a)) = 0
      simp [g, hqa]
    change iSR₀ (e (PowerSeries.C a)) ∈ IsLocalRing.maximalIdeal R₀.toSubring
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀.toSubring p
      (e (PowerSeries.C a))).2 hpa
  obtain ⟨V, hV, hVlocal⟩ :=
    IsLocalRing.exists_factor_valuationRing
      (R₀.toSubring.subtype : R₀.toSubring →+* LaurentSeries K)
  let iR₀V : R₀.toSubring →+* V.toSubring :=
    (R₀.toSubring.subtype : R₀.toSubring →+* LaurentSeries K).codRestrict V.toSubring hV
  let fV : PowerSeries A →+* V.toSubring := iR₀V.comp fR₀
  have hconstV : IsLocalHom (fV.comp PowerSeries.C) := by
    have hconstV_eq : fV.comp PowerSeries.C = iR₀V.comp constR₀ := by
      ext a
      rfl
    rw [hconstV_eq]
    letI : IsLocalHom constR₀ := hconstR₀
    letI : IsLocalHom iR₀V := hVlocal
    infer_instance
  have hXnotp : e PowerSeries.X ∉ p := by
    intro h
    have hzero : (PowerSeries.map q) PowerSeries.X = 0 := by
      change g (e PowerSeries.X) = 0 at h
      simpa [g] using h
    simpa using hzero
  have hXunitR₀ : IsUnit (fR₀ PowerSeries.X) := by
    have h := (IsLocalization.AtPrime.isUnit_to_map_iff R₀.toSubring p
      (e PowerSeries.X)).2 hXnotp
    exact h
  have hXunitV : IsUnit (fV PowerSeries.X) :=
    RingHom.isUnit_map iR₀V hXunitR₀
  have hkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z = 0 →
      fV z ∈ IsLocalRing.maximalIdeal V.toSubring := by
    intro z hz
    have hpz : e z ∈ p := by
      change g (e z) = 0
      simpa [g] using hz
    have hmemR₀ : fR₀ z ∈ IsLocalRing.maximalIdeal R₀.toSubring := by
      change iSR₀ (e z) ∈ IsLocalRing.maximalIdeal R₀.toSubring
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀.toSubring p (e z)).2 hpz
    letI : IsLocalHom iR₀V := hVlocal
    exact map_nonunit iR₀V (fR₀ z) hmemR₀
  have hnotkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z ≠ 0 →
      IsUnit (fV z) := by
    intro z hz
    have hpz : e z ∉ p := by
      intro hpz
      apply hz
      change g (e z) = 0 at hpz
      simpa [g] using hpz
    have hunitR₀ : IsUnit (fR₀ z) := by
      have h := (IsLocalization.AtPrime.isUnit_to_map_iff R₀.toSubring p (e z)).2 hpz
      exact h
    exact RingHom.isUnit_map iR₀V hunitR₀
  have hcomp :
      (algebraMap V.toSubring (LaurentSeries K)).comp fV = f := by
    ext z
    rfl
  have hfV : Function.Injective fV := by
    intro x z hxz
    apply hf
    have h := congrArg (algebraMap V.toSubring (LaurentSeries K)) hxz
    change ((algebraMap V.toSubring (LaurentSeries K)).comp fV) x =
      ((algebraMap V.toSubring (LaurentSeries K)).comp fV) z at h
    rwa [hcomp] at h
  have hdegV : (P.map fV).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_map_eq_of_injective hfV]
    exact hPdeg
  have hrootV : ((P.map fV).map (algebraMap V.toSubring (LaurentSeries K))).eval y = 0 := by
    rw [Polynomial.map_map, hcomp]
    exact hroot
  have hrootV' : Polynomial.aeval y (P.map fV) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hrootV]
  have hyint : IsIntegral V.toSubring y := ⟨P.map fV, hPmon.map fV, hrootV'⟩
  have hyV : y ∈ V.toSubring := by
    letI : IsFractionRing V.toSubring (LaurentSeries K) := inferInstanceAs (IsFractionRing V (LaurentSeries K))
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hyint
    have heq : (z : LaurentSeries K) = y := hz
    rw [← heq]
    exact z.property
  exact ⟨V, hyV, fV, hcomp, hconstV, hXunitV, hkerV, hnotkerV⟩

/--
If the coefficient tail of a power series lies in the maximal ideal of `A`, then its image
in a dominating coefficient-Gauss valuation ring is determined by the finite truncation.
The variable is evaluated at the residue of `T`, which is allowed to be nonzero because the
localization was taken at the coefficient-reduction prime rather than at `(m,T)`.
-/
theorem residue_powerSeries_eq_trunc_eval_of_tail_mem_maximalIdeal
    {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (V : ValuationSubring L) (fV : PowerSeries A →+* V.toSubring)
    (hkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z = 0 →
      fV z ∈ IsLocalRing.maximalIdeal V.toSubring)
    (g : PowerSeries A) (n : ℕ)
    (htail : ∀ k, n ≤ k → PowerSeries.coeff k g ∈ IsLocalRing.maximalIdeal A) :
    IsLocalRing.residue V.toSubring (fV g) =
      (PowerSeries.trunc n g).eval₂
        ((IsLocalRing.residue V.toSubring).comp (fV.comp PowerSeries.C))
        (IsLocalRing.residue V.toSubring (fV PowerSeries.X)) := by
  let ψ : PowerSeries A →+* IsLocalRing.ResidueField V.toSubring :=
    (IsLocalRing.residue V.toSubring).comp fV
  let qE : A →+* IsLocalRing.ResidueField V.toSubring := ψ.comp PowerSeries.C
  let tE : IsLocalRing.ResidueField V.toSubring := ψ PowerSeries.X
  let tail : PowerSeries A := PowerSeries.mk fun i => PowerSeries.coeff (i + n) g
  have htailKer : PowerSeries.map (IsLocalRing.residue A) tail = 0 := by
    apply PowerSeries.ext
    intro i
    have hi : IsLocalRing.residue A (PowerSeries.coeff (i + n) g) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 (htail (i + n) (by omega))
    simpa [tail, PowerSeries.coeff_map, PowerSeries.coeff_mk] using hi
  have htailV : fV tail ∈ IsLocalRing.maximalIdeal V.toSubring := hkerV tail htailKer
  have htailRes : ψ tail = 0 := by
    change IsLocalRing.residue V.toSubring (fV tail) = 0
    exact (IsLocalRing.residue_eq_zero_iff (fV tail)).2 htailV
  have htrunc : ψ (PowerSeries.trunc n g : PowerSeries A) =
      (PowerSeries.trunc n g).eval₂ qE tE := by
    change (ψ.comp Polynomial.coeToPowerSeries.ringHom) _ =
      (Polynomial.eval₂RingHom qE tE) _
    suffices h : ψ.comp Polynomial.coeToPowerSeries.ringHom =
        Polynomial.eval₂RingHom qE tE by rw [h]
    apply Polynomial.ringHom_ext
    · intro a
      simp [qE]
    · simp [tE]
  calc
    IsLocalRing.residue V.toSubring (fV g) = ψ g := rfl
    _ = ψ (tail * PowerSeries.X ^ n + (PowerSeries.trunc n g : PowerSeries A)) := by
      exact congrArg ψ (PowerSeries.eq_shift_mul_X_pow_add_trunc n g)
    _ = ψ tail * ψ PowerSeries.X ^ n + ψ (PowerSeries.trunc n g : PowerSeries A) := by
      simp [map_add, map_mul]
    _ = (PowerSeries.trunc n g).eval₂ qE tE := by
      rw [htailRes, zero_mul, zero_add, htrunc]

/--
For a strict unit-leading corner model, each full coefficient series has a residue determined
by the explicit finite truncation at `d * a + 1`.  This is the exact finite-to-residue bridge
needed to identify the reduction of the full bivariate power-series polynomial with the
stabilized polynomial `Gbar`.
-/
theorem cornerCoefficientSeries_residue_eq_trunc_eval
    {d : ℕ} (M : StrictUnitLeadingCornerModel d)
    (V : ValuationSubring (LaurentSeries M.L))
    (fV : PowerSeries ((M.w.valuation M.L).valuationSubring) →+* V.toSubring)
    (hkerV : ∀ z, PowerSeries.map
      (IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)) z = 0 →
      fV z ∈ IsLocalRing.maximalIdeal V.toSubring)
    (j : ℕ) :
    IsLocalRing.residue V.toSubring
      (fV (PowerSeries.mk fun k =>
        (⟨M.c₁ j k,
          (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.c₁ j k)).2
            (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring))) =
      (PowerSeries.trunc (d * M.a + 1)
        (PowerSeries.mk fun k =>
          (⟨M.c₁ j k,
            (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.c₁ j k)).2
              (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring))).eval₂
        ((IsLocalRing.residue V.toSubring).comp
          (fV.comp PowerSeries.C))
        (IsLocalRing.residue V.toSubring (fV PowerSeries.X)) := by
  let v := M.w.valuation M.L
  let A := v.valuationSubring
  let g : PowerSeries A := PowerSeries.mk fun k =>
    (⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff v (M.c₁ j k)).2
      (M.hc₁_val j k)⟩ : A)
  have htail : ∀ k, d * M.a + 1 ≤ k →
      PowerSeries.coeff k g ∈ IsLocalRing.maximalIdeal A := by
    intro k hk
    have hval : v (M.c₁ j k) < 1 :=
      (cornerModel_all_coeffs_eventuallyValLt_one_explicit M) j k (by omega)
    have hmem : (⟨M.c₁ j k,
        (Valuation.mem_valuationSubring_iff v (M.c₁ j k)).2 (M.hc₁_val j k)⟩ : A) ∈
          IsLocalRing.maximalIdeal A :=
      (Valuation.mem_maximalIdeal_iff _ v).2 hval
    simpa [g, PowerSeries.coeff_mk] using hmem
  simpa [v, A, g] using
    residue_powerSeries_eq_trunc_eval_of_tail_mem_maximalIdeal
      V fV hkerV g (d * M.a + 1) htail

/-! ### Full coefficient-residue embedding

The coefficientwise reduction map is surjective; the two
localization criteria give exactly its kernel after mapping into the residue field.
This constructs the full Laurent-series embedding, not merely an embedding of
polynomials or rational functions.
-/

theorem exists_residueLaurentSeries_embedding
    {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (V : ValuationSubring L) (fV : PowerSeries A →+* V.toSubring)
    (hkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z = 0 →
      fV z ∈ IsLocalRing.maximalIdeal V.toSubring)
    (hnotkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z ≠ 0 → IsUnit (fV z)) :
    ∃ σ : LaurentSeries (IsLocalRing.ResidueField A) →+*
        IsLocalRing.ResidueField V.toSubring,
      ∀ z : PowerSeries A,
        σ (algebraMap (PowerSeries (IsLocalRing.ResidueField A))
          (LaurentSeries (IsLocalRing.ResidueField A))
          (PowerSeries.map (IsLocalRing.residue A) z)) =
          IsLocalRing.residue V.toSubring (fV z) := by
  classical
  let κ := IsLocalRing.ResidueField A
  let E := IsLocalRing.ResidueField V.toSubring
  let q : PowerSeries A →+* PowerSeries κ := PowerSeries.map (IsLocalRing.residue A)
  let ψ : PowerSeries A →+* E := (IsLocalRing.residue V.toSubring).comp fV
  have hq : Function.Surjective q :=
    PowerSeries.map_surjective _ IsLocalRing.residue_surjective
  have hzero : ∀ z, q z = 0 → ψ z = 0 := by
    intro z hz
    exact (IsLocalRing.residue_eq_zero_iff (fV z)).2 (hkerV z hz)
  have hnonzero : ∀ z, q z ≠ 0 → ψ z ≠ 0 := by
    intro z hz
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (fV z)).2 (hnotkerV z hz)
  have hdesc : ∀ x y, q x = q y → ψ x = ψ y := by
    intro x y hxy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hzero (x - y) (by rw [map_sub, hxy, sub_self])
  let lift : PowerSeries κ → PowerSeries A := fun z => Classical.choose (hq z)
  have hlift : ∀ z, q (lift z) = z := fun z => Classical.choose_spec (hq z)
  let j : PowerSeries κ →+* E :=
    { toFun := fun z => ψ (lift z)
      map_zero' := by
        calc
          ψ (lift 0) = ψ 0 := hdesc _ _ (by rw [hlift, map_zero])
          _ = 0 := map_zero ψ
      map_one' := by
        calc
          ψ (lift 1) = ψ 1 := hdesc _ _ (by rw [hlift, map_one])
          _ = 1 := map_one ψ
      map_add' := by
        intro x y
        calc
          ψ (lift (x + y)) = ψ (lift x + lift y) :=
            hdesc _ _ (by simp only [hlift, map_add])
          _ = ψ (lift x) + ψ (lift y) := map_add ψ _ _
      map_mul' := by
        intro x y
        calc
          ψ (lift (x * y)) = ψ (lift x * lift y) :=
            hdesc _ _ (by simp only [hlift, map_mul])
          _ = ψ (lift x) * ψ (lift y) := map_mul ψ _ _ }
  have hjq : ∀ z, j (q z) = ψ z := by
    intro z
    change ψ (lift (q z)) = ψ z
    exact hdesc _ _ (hlift (q z))
  have hjinj : Function.Injective j := by
    intro x y hxy
    by_contra hne
    have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hqne : q (lift (x - y)) ≠ 0 := by rw [hlift]; exact hxy0
    have hψne := hnonzero (lift (x - y)) hqne
    apply hψne
    change j (x - y) = 0
    rw [map_sub, hxy, sub_self]
  let σ : LaurentSeries κ →+* E := IsFractionRing.lift hjinj
  refine ⟨σ, ?_⟩
  intro z
  change σ (algebraMap (PowerSeries κ) (LaurentSeries κ) (q z)) = ψ z
  rw [show σ (algebraMap (PowerSeries κ) (LaurentSeries κ) (q z)) = j (q z) from
    IsFractionRing.lift_algebraMap hjinj (q z), hjq]

/-- The full Laurent embedding agrees with the polynomial evaluation map. -/
theorem residueLaurentSeries_embedding_polynomial_compat
    {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (V : ValuationSubring L) (fV : PowerSeries A →+* V.toSubring)
    (qV : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField V.toSubring)
    (σ : LaurentSeries (IsLocalRing.ResidueField A) →+* IsLocalRing.ResidueField V.toSubring)
    (hqE : (IsLocalRing.residue V.toSubring).comp (fV.comp PowerSeries.C) =
      qV.comp (IsLocalRing.residue A))
    (hσ : ∀ z : PowerSeries A,
      σ (algebraMap (PowerSeries (IsLocalRing.ResidueField A))
        (LaurentSeries (IsLocalRing.ResidueField A))
        (PowerSeries.map (IsLocalRing.residue A) z)) =
        IsLocalRing.residue V.toSubring (fV z)) :
    Polynomial.eval₂RingHom qV (IsLocalRing.residue V.toSubring (fV PowerSeries.X)) =
      σ.comp ((algebraMap (PowerSeries (IsLocalRing.ResidueField A))
        (LaurentSeries (IsLocalRing.ResidueField A))).comp Polynomial.coeToPowerSeries.ringHom) := by
  let κ := IsLocalRing.ResidueField A
  let E := IsLocalRing.ResidueField V.toSubring
  let i : PowerSeries κ →+* E :=
    σ.comp (algebraMap (PowerSeries κ) (LaurentSeries κ))
  let t := IsLocalRing.residue V.toSubring (fV PowerSeries.X)
  have hC : ∀ a : κ, i (PowerSeries.C a) = qV a := by
    intro a
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (R := A) a
    have h := hσ (PowerSeries.C b)
    rw [PowerSeries.map_C, hb] at h
    change i (PowerSeries.C a) = _ at h
    have hb' := DFunLike.congr_fun hqE b
    change IsLocalRing.residue V.toSubring (fV (PowerSeries.C b)) =
      qV (IsLocalRing.residue A b) at hb'
    rw [hb] at hb'
    exact h.trans hb'
  have hX : i PowerSeries.X = t := by
    have h := hσ PowerSeries.X
    rw [PowerSeries.map_X] at h
    exact h
  change Polynomial.eval₂RingHom qV t = i.comp Polynomial.coeToPowerSeries.ringHom
  apply RingHom.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      change (Polynomial.eval₂RingHom qV t) (Polynomial.C a * Polynomial.X ^ n) =
        i (Polynomial.coeToPowerSeries.ringHom (Polynomial.C a * Polynomial.X ^ n))
      simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X, hC, hX]

/-- Evaluation is injective at the residue of the series variable, by
restriction of the Laurent-series embedding. Arbitrary evaluation points would
not suffice, since evaluation at zero kills the nonzero polynomial X. -/
theorem residuePolynomialEvalRingHom_injective
    {A L : Type*} [CommRing A] [IsLocalRing A] [Field L]
    (V : ValuationSubring L) (fV : PowerSeries A →+* V.toSubring)
    (qV : IsLocalRing.ResidueField A →+* IsLocalRing.ResidueField V.toSubring)
    (hqE : (IsLocalRing.residue V.toSubring).comp (fV.comp PowerSeries.C) =
      qV.comp (IsLocalRing.residue A))
    (hkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z = 0 →
      fV z ∈ IsLocalRing.maximalIdeal V.toSubring)
    (hnotkerV : ∀ z, PowerSeries.map (IsLocalRing.residue A) z ≠ 0 → IsUnit (fV z)) :
    Function.Injective (Polynomial.eval₂RingHom qV (IsLocalRing.residue V.toSubring (fV PowerSeries.X))) := by
  obtain ⟨σ, hσ⟩ := exists_residueLaurentSeries_embedding V fV hkerV hnotkerV
  rw [residueLaurentSeries_embedding_polynomial_compat V fV qV σ hqE hσ]
  intro x y hxy
  apply Polynomial.coe_injective (IsLocalRing.ResidueField A)
  apply IsFractionRing.injective (PowerSeries (IsLocalRing.ResidueField A))
    (LaurentSeries (IsLocalRing.ResidueField A))
  exact σ.injective hxy

/--
**Extension of the coefficient Gauss valuation for a strict unit-leading corner model.**

The truncation-level root data `M.hroot₁` is first upgraded to an exact root equation in
`PowerSeries M.L`.  The coefficient family is then lifted to the valuation subring of the
chosen finite place.  Applying the preceding local-subring/valuation-ring argument places the
given formal root in a valuation subring in which the coefficient map is local and `T` remains
a unit.

No coefficientwise integrality of `M.y₁` is assumed or concluded.
-/
theorem exists_corner_root_coefficient_gauss_valuation
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) :
    ∃ V : ValuationSubring (LaurentSeries M.L),
      (PowerSeries.mk M.y₁ : LaurentSeries M.L) ∈ V.toSubring ∧
      ∃ fV : PowerSeries ((M.w.valuation M.L).valuationSubring) →+* V.toSubring,
        (algebraMap V.toSubring (LaurentSeries M.L)).comp fV =
          powerSeriesToLaurentSeries ((M.w.valuation M.L).valuationSubring.subtype) ∧
        IsLocalHom (fV.comp PowerSeries.C) ∧
        IsUnit (fV PowerSeries.X) ∧
        (∀ z, PowerSeries.map
          (IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)) z = 0 →
          fV z ∈ IsLocalRing.maximalIdeal V.toSubring) ∧
        (∀ z, PowerSeries.map
          (IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)) z ≠ 0 →
          IsUnit (fV z)) := by
  let v : Valuation M.L (WithZero (Multiplicative ℤ)) := M.w.valuation M.L
  let A := v.valuationSubring
  let cA : ℕ → ℕ → A := fun j k =>
    ⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff v (M.c₁ j k)).2 (M.hc₁_val j k)⟩
  have hcA : IsMonicSeries cA d := by
    constructor
    · intro k
      apply Subtype.ext
      have h := M.hc₁_mon.1 k
      by_cases hk : k = 0
      · rw [ite_eq_left hk] at h ⊢
        exact h
      · rw [ite_eq_right hk] at h ⊢
        exact h
    · intro j hj k
      apply Subtype.ext
      exact M.hc₁_mon.2 j hj k
  let PA : Polynomial (PowerSeries A) := powerSeriesBivPoly cA d
  have hPAmon : PA.Monic := powerSeriesBivPoly_monic hcA
  have hd : 1 ≤ d := le_trans M.hb M.hbd
  have hPAdeg : PA.natDegree ≠ 0 := by
    rw [powerSeriesBivPoly_natDegree_eq hcA]
    exact Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hrootPS : (powerSeriesBivPoly M.c₁ d).eval (PowerSeries.mk M.y₁) = 0 :=
    powerSeriesBivPoly_eval_eq_zero_of_bivTrunc_root M.hc₁_mon M.hroot₁
  have hmapPA : PA.map (PowerSeries.map A.subtype) = powerSeriesBivPoly M.c₁ d := by
    simpa [PA, cA] using powerSeriesBivPoly_map A.subtype cA d
  have hrootL :
      (PA.map (powerSeriesToLaurentSeries A.subtype)).eval
        (algebraMap (PowerSeries M.L) (LaurentSeries M.L) (PowerSeries.mk M.y₁)) = 0 := by
    unfold powerSeriesToLaurentSeries
    rw [← Polynomial.map_map, Polynomial.eval_map_apply, hmapPA]
    rw [hrootPS, map_zero]
  exact exists_coefficient_gauss_valuation_subring_of_monic_root
    (A := A) (K := M.L) A.subtype Subtype.val_injective hPAmon hPAdeg hrootL

/-- Reduction of the given root solves the stabilized bivariate equation.
The valuation makes the parameter a unit, so the residue of the parameter
is nonzero. The argument does not require coefficientwise integrality of
the root. -/
theorem exists_corner_actual_residue_root
    {d : ℕ} (M : StrictUnitLeadingCornerModel d) :
    ∃ Gbar : Polynomial (Polynomial
        (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring))),
      (∀ j k, (Gbar.coeff j).coeff k =
        if j ≤ d ∧ k < d * M.a + 1 then
          IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)
            (⟨M.c₁ j k,
              (Valuation.mem_valuationSubring_iff (M.w.valuation M.L) (M.c₁ j k)).2
                (M.hc₁_val j k)⟩ : (M.w.valuation M.L).valuationSubring)
        else 0) ∧
      (∀ k, IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)
          (⟨seriesDiscCoeff M.c₁ d k,
            (Valuation.mem_valuationSubring_iff (M.w.valuation M.L)
              (seriesDiscCoeff M.c₁ d k)).2
              (val_seriesDiscCoeff_le_one (M.w.valuation M.L) M.hc₁_val d k)⟩ :
              (M.w.valuation M.L).valuationSubring) =
        (Gbar.resultant Gbar.derivative d (d - 1)).coeff k) ∧
      ∃ V : ValuationSubring (LaurentSeries M.L),
        ∃ ρ : Polynomial (IsLocalRing.ResidueField
            ((M.w.valuation M.L).valuationSubring)) →+*
            IsLocalRing.ResidueField V.toSubring,
        ∃ α : IsLocalRing.ResidueField V.toSubring,
          ρ Polynomial.X ≠ 0 ∧ Function.Injective ρ ∧
            (Gbar.map ρ).eval α = 0 ∧
            ∃ σ : LaurentSeries (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring)) →+*
                IsLocalRing.ResidueField V.toSubring,
              ρ = σ.comp ((algebraMap
                (PowerSeries (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring)))
                (LaurentSeries (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring)))).comp
                Polynomial.coeToPowerSeries.ringHom) ∧
              ∃ yV : V.toSubring,
                (yV : LaurentSeries M.L) = algebraMap (PowerSeries M.L) (LaurentSeries M.L)
                  (PowerSeries.mk M.y₁) ∧
                α = IsLocalRing.residue V.toSubring yV ∧
                ∃ fV : PowerSeries ((M.w.valuation M.L).valuationSubring) →+* V.toSubring,
                  (algebraMap V.toSubring (LaurentSeries M.L)).comp fV =
                    powerSeriesToLaurentSeries ((M.w.valuation M.L).valuationSubring).subtype ∧
                  ∀ z, σ (algebraMap
                    (PowerSeries (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring)))
                    (LaurentSeries (IsLocalRing.ResidueField ((M.w.valuation M.L).valuationSubring)))
                    (PowerSeries.map (IsLocalRing.residue ((M.w.valuation M.L).valuationSubring)) z)) =
                    IsLocalRing.residue V.toSubring (fV z) := by
  let v : Valuation M.L (WithZero (Multiplicative ℤ)) := M.w.valuation M.L
  let A := v.valuationSubring
  let κ := IsLocalRing.ResidueField A
  let qA : A →+* κ := IsLocalRing.residue A
  let cA : ℕ → ℕ → A := fun j k =>
    ⟨M.c₁ j k, (Valuation.mem_valuationSubring_iff v (M.c₁ j k)).2 (M.hc₁_val j k)⟩
  let N : ℕ := d * M.a
  obtain ⟨Gbar, hGcoeff, hΔcoeff⟩ :=
    exists_residueBivPolynomial_seriesDiscCoeff_of_fixed_tail (d := d) v N M.hc₁_val
      (cornerModel_all_coeffs_eventuallyValLt_one_explicit M)
  obtain ⟨V, hyV, fV, hcomp, hconstV, hXunitV, hkerV, hnotkerV⟩ :=
    exists_corner_root_coefficient_gauss_valuation M
  let resV : V.toSubring →+* IsLocalRing.ResidueField V.toSubring :=
    IsLocalRing.residue V.toSubring
  let constV : A →+* V.toSubring := fV.comp PowerSeries.C
  letI : IsLocalHom constV := hconstV
  let qV : κ →+* IsLocalRing.ResidueField V.toSubring :=
    IsLocalRing.ResidueField.map constV
  let qE : A →+* IsLocalRing.ResidueField V.toSubring := resV.comp constV
  let tE : IsLocalRing.ResidueField V.toSubring := resV (fV PowerSeries.X)
  let yL : LaurentSeries M.L :=
    algebraMap (PowerSeries M.L) (LaurentSeries M.L) (PowerSeries.mk M.y₁)
  let yV : V.toSubring := ⟨yL, hyV⟩
  let α : IsLocalRing.ResidueField V.toSubring := resV yV
  let ρ : Polynomial κ →+* IsLocalRing.ResidueField V.toSubring :=
    Polynomial.eval₂RingHom qV tE
  have hqE : qE = qV.comp qA := by
    ext a
    exact (IsLocalRing.ResidueField.map_residue constV a).symm
  let gA : ℕ → PowerSeries A := fun j => PowerSeries.mk (cA j)
  let PA : Polynomial (PowerSeries A) := powerSeriesBivPoly cA d
  have hcA : IsMonicSeries cA d := by
    constructor
    · intro k
      apply Subtype.ext
      have h := M.hc₁_mon.1 k
      by_cases hk : k = 0
      · rw [ite_eq_left hk] at h ⊢
        exact h
      · rw [ite_eq_right hk] at h ⊢
        exact h
    · intro j hj k
      apply Subtype.ext
      exact M.hc₁_mon.2 j hj k
  have hrootPS : (powerSeriesBivPoly M.c₁ d).eval (PowerSeries.mk M.y₁) = 0 :=
    powerSeriesBivPoly_eval_eq_zero_of_bivTrunc_root M.hc₁_mon M.hroot₁
  have hmapPA : PA.map (PowerSeries.map A.subtype) = powerSeriesBivPoly M.c₁ d := by
    simpa [PA, cA] using powerSeriesBivPoly_map A.subtype cA d
  have hrootL : (PA.map (powerSeriesToLaurentSeries A.subtype)).eval yL = 0 := by
    unfold yL powerSeriesToLaurentSeries
    rw [← Polynomial.map_map, Polynomial.eval_map_apply, hmapPA]
    rw [hrootPS, map_zero]
  let PV : Polynomial V.toSubring := PA.map fV
  have hrootV_ambient :
      (PV.map (algebraMap V.toSubring (LaurentSeries M.L))).eval yL = 0 := by
    rw [Polynomial.map_map, hcomp]
    exact hrootL
  have hrootV : PV.eval yV = 0 := by
    apply V.toSubring.subtype_injective
    rw [map_zero, ← Polynomial.eval_map_apply]
    exact hrootV_ambient
  have hrootE' : (PV.map resV).eval α = 0 := by
    have h := congrArg resV hrootV
    simpa [α, Polynomial.eval_map_apply] using h
  have hmapPE : (PV.map resV) = PA.map (resV.comp fV) := by
    dsimp [PV]
    rw [Polynomial.map_map]
  have hrootE : (PA.map (resV.comp fV)).eval α = 0 := by
    rw [← hmapPE]
    exact hrootE'
  have hseriesEval : ∀ j, resV (fV (gA j)) =
      (PowerSeries.trunc (N + 1) (gA j)).eval₂ qE tE := by
    intro j
    simpa [N, gA, cA, v, A, qE, resV, constV, tE] using
      cornerCoefficientSeries_residue_eq_trunc_eval M V fV hkerV j
  have htruncMap : ∀ j, j ≤ d →
      (PowerSeries.trunc (N + 1) (gA j)).map qA = Gbar.coeff j := by
    intro j hj
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc, hGcoeff j k]
    by_cases hk : k < N + 1
    · simp [hj, hk, gA, cA, qA, A]
    · simp [hj, hk]
  have hcoeffEq : ∀ j, (PA.map (resV.comp fV)).coeff j = (Gbar.map ρ).coeff j := by
    intro j
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    by_cases hj : j ≤ d
    · have hPAj : PA.coeff j = gA j := by
        unfold PA
        rw [powerSeriesBivPoly_coeff, ite_eq_left hj]
      have hEval :
          (PowerSeries.trunc (N + 1) (gA j)).eval₂ qE tE =
            (Gbar.coeff j).eval₂ qV tE := by
        calc
          (PowerSeries.trunc (N + 1) (gA j)).eval₂ qE tE =
              (PowerSeries.trunc (N + 1) (gA j)).eval₂ (qV.comp qA) tE := by rw [hqE]
          _ = ((PowerSeries.trunc (N + 1) (gA j)).map qA).eval₂ qV tE := by
              symm
              exact Polynomial.eval₂_map (f := qA) qV tE
          _ = (Gbar.coeff j).eval₂ qV tE := by rw [htruncMap j hj]
      change (resV.comp fV) (PA.coeff j) = ρ (Gbar.coeff j)
      rw [hPAj, RingHom.comp_apply, hseriesEval j, hEval]
      rfl
    · have hPAzero : PA.coeff j = 0 := by
        unfold PA
        rw [powerSeriesBivPoly_coeff, ite_eq_right hj]
      have hGzero : Gbar.coeff j = 0 := by
        apply Polynomial.ext
        intro k
        rw [hGcoeff j k]
        simp [hj]
      rw [hPAzero, hGzero]
      simp
  have hPEq : PA.map (resV.comp fV) = Gbar.map ρ := by
    apply Polynomial.ext
    intro j
    exact hcoeffEq j
  have hrootGbar : (Gbar.map ρ).eval α = 0 := by
    rw [← hPEq]
    exact hrootE
  have htE : tE ≠ 0 := by
    intro ht
    have hmem : fV PowerSeries.X ∈ IsLocalRing.maximalIdeal V.toSubring :=
      (IsLocalRing.residue_eq_zero_iff _).1 ht
    exact (IsLocalRing.notMem_maximalIdeal.mpr hXunitV) hmem
  have hρX : ρ Polynomial.X ≠ 0 := by
    simpa [ρ, tE] using htE
  have hρinj : Function.Injective ρ := by
    simpa [ρ] using
      residuePolynomialEvalRingHom_injective V fV qV hqE hkerV hnotkerV
  obtain ⟨σ, hσ⟩ := exists_residueLaurentSeries_embedding V fV hkerV hnotkerV
  have hρσ := residueLaurentSeries_embedding_polynomial_compat V fV qV σ hqE hσ
  exact ⟨Gbar, hGcoeff, hΔcoeff, V, ρ, α, hρX, hρinj, hrootGbar,
    σ, hρσ, yV, rfl, rfl, fV, hcomp, hσ⟩

/-! ### The second, T-adic residue

The valuation used to obtain the actual coefficient residue has `T` a unit.
The valuation in this theorem is a different valuation: it dominates the local
ring of power series in `T`. It therefore makes `T` a nonunit. Keeping these
two rings separate is necessary for the later ramification argument. -/

theorem exists_tAdic_valuation_specialization_of_monic_root
    {κ E : Type*} [Field κ] [Field E]
    (f : PowerSeries κ →+* E) {P : Polynomial (PowerSeries κ)} {α : E}
    (hmon : P.Monic) (hroot : (P.map f).eval α = 0) :
    ∃ (W : ValuationSubring E) (g : PowerSeries κ →+* W.toSubring)
      (aW : W.toSubring),
      (algebraMap W.toSubring E).comp g = f ∧ IsLocalHom g ∧
      (aW : E) = α ∧
      IsLocalRing.residue W.toSubring (g PowerSeries.X) = 0 ∧
      let r : κ →+* IsLocalRing.ResidueField W.toSubring :=
        (IsLocalRing.residue W.toSubring).comp (g.comp PowerSeries.C)
      ((P.map PowerSeries.constantCoeff).map r).eval
        (IsLocalRing.residue W.toSubring aW) = 0 := by
  obtain ⟨W, hw, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : PowerSeries κ →+* W.toSubring := f.codRestrict W.toSubring hw
  have hcomp : (algebraMap W.toSubring E).comp g = f := by
    apply RingHom.ext
    intro z
    rfl
  have hrootW : Polynomial.aeval α (P.map g) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, hcomp]
    exact hroot
  have hint : IsIntegral W.toSubring α := ⟨P.map g, hmon.map g, hrootW⟩
  letI : IsFractionRing W.toSubring E := inferInstanceAs (IsFractionRing W E)
  obtain ⟨aW, haW⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  let ψ : W.toSubring →+* IsLocalRing.ResidueField W.toSubring :=
    IsLocalRing.residue W.toSubring
  letI : IsLocalHom g := hlocal
  have hXnonunit : ¬ IsUnit (PowerSeries.X : PowerSeries κ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hXnonunitW : ¬ IsUnit (g PowerSeries.X) :=
    fun h => hXnonunit (isUnit_of_map_unit g PowerSeries.X h)
  have hXzero : ψ (g PowerSeries.X) = 0 := by
    by_contra hnz
    exact hXnonunitW ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hnz)
  let r : κ →+* IsLocalRing.ResidueField W.toSubring := ψ.comp (g.comp PowerSeries.C)
  have hred : ψ.comp g = r.comp PowerSeries.constantCoeff := by
    apply RingHom.ext
    intro z
    have heq := congrArg (fun z' : PowerSeries κ => ψ (g z'))
      (PowerSeries.sub_const_eq_shift_mul_X z)
    simp only [map_sub, map_mul, hXzero, mul_zero] at heq
    exact sub_eq_zero.mp heq
  have haWroot : (P.map g).eval aW = 0 := by
    apply IsFractionRing.injective W.toSubring E
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hcomp, haW]
    exact hroot
  have hres := congrArg ψ haWroot
  rw [← Polynomial.eval_map_apply, map_zero, Polynomial.map_map, hred] at hres
  refine ⟨W, g, aW, hcomp, hlocal, haW, hXzero, ?_⟩
  dsimp only
  rw [Polynomial.map_map]
  exact hres


end Smale5
