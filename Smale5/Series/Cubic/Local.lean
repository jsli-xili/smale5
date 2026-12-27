/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Cubic.Disk
import Smale5.Series.Cubic.Rigidity

/-! # Reduction of the scaled cubic identity at a zero of the linear coefficient -/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicDisk
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {P Q : K[X]}

def disc (P Q : K[X]) : K[X] := C (4 : K) * P^3 + C (27 : K) * Q^2

lemma disc_eval (p q : K[X]) (x : K) :
    (disc p q).eval x = 4 * (p.eval x)^3 + 27 * (q.eval x)^2 := by
  simp [disc]

def liftPoly (hp : Bounded v P) : Polynomial v.valuationSubring :=
  ∑ i ∈ Finset.range (P.natDegree + 1), monomial i
    (⟨P.coeff i, (Valuation.mem_valuationSubring_iff v _).mpr (hp i)⟩ : v.valuationSubring)

theorem liftPoly_coeff (hp : Bounded v P) (i : ℕ) :
    v.valuationSubring.subtype ((liftPoly v hp).coeff i) = P.coeff i := by
  rw [liftPoly, finsetSum_coeff]
  by_cases hi : i < P.natDegree + 1
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), coeff_monomial, ite_eq_left rfl]
    · rfl
    · intro j _ hj
      rw [coeff_monomial, ite_eq_right hj]
  · rw [Finset.sum_eq_zero, map_zero, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    intro j hj
    have := Finset.mem_range.mp hj
    rw [coeff_monomial, ite_eq_right (by omega)]

theorem liftPoly_map (hp : Bounded v P) :
    (liftPoly v hp).map v.valuationSubring.subtype = P := by
  ext i
  rw [coeff_map, liftPoly_coeff]

lemma no_reduced_constant (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hp : Bounded v P) (hq : Bounded v Q)
    (hp0 : P.eval 0 = 0) (hq0 : Q.eval 0 = 1)
    (hs : ∀ i, 0 < i → v ((disc P Q).coeff i) < 1)
    (hu : HasUnit v P ∨ HasUnit v Q) : False := by
  let A := v.valuationSubring
  let k := IsLocalRing.ResidueField A
  let r : A →+* k := IsLocalRing.residue A
  let p := liftPoly v hp
  let q := liftPoly v hq
  have cast_ne (n : ℕ) (hn : v n = 1) : (n : k) ≠ 0 := by
    have ht : r n ≠ 0 := by
      intro hz
      have h := (Valuation.mem_maximalIdeal_iff _ v).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)
      change v (A.subtype n) < 1 at h
      rw [map_natCast, hn] at h
      exact lt_irrefl _ h
    simpa using ht
  have h2' : (2 : k) ≠ 0 := by simpa using cast_ne 2 (by simpa using h2)
  have h3' : (3 : k) ≠ 0 := by simpa using cast_ne 3 (by simpa using h3)
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2^2 by norm_num]; exact pow_ne_zero _ h2'
  have h27 : (27 : k) ≠ 0 := by
    rw [show (27 : k) = 3^3 by norm_num]; exact pow_ne_zero _ h3'
  let D : Polynomial A := C 4 * p^3 + C 27 * q^2
  have hm : D.map A.subtype = disc P Q := by
    unfold D p q disc
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, A,
      liftPoly_map]
    rw [map_ofNat v.valuationSubring.subtype, map_ofNat v.valuationSubring.subtype]
  have hD : D.map r = C (27 : k) := by
    ext i
    rw [coeff_map, coeff_C]
    have h := congrArg (fun f : K[X] => f.coeff i) hm
    change (D.map A.subtype).coeff i = (disc P Q).coeff i at h
    rw [coeff_map] at h
    by_cases hi : i = 0
    · subst i
      have hc : D.coeff 0 = 27 := by
        apply A.subtype_injective
        rw [h, coeff_zero_eq_eval_zero, disc_eval, hp0, hq0, map_ofNat]
        norm_num
      rw [hc, map_ofNat, ite_eq_left rfl]
    · rw [ite_eq_right hi]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply (Valuation.mem_maximalIdeal_iff _ v).mpr
      change v (A.subtype (D.coeff i)) < 1
      rw [h]
      exact hs i (Nat.pos_of_ne_zero hi)
  have hq1 : q.coeff 0 = 1 := by
    apply A.subtype_injective
    change A.subtype ((liftPoly v hq).coeff 0) = A.subtype 1
    rw [map_one, liftPoly_coeff, coeff_zero_eq_eval_zero, hq0]
  have hq' : (q.map r).eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero, coeff_map, hq1, map_one]; exact one_ne_zero
  have he : C (4 : k) * (p.map r)^3 + C (27 : k) * (q.map r)^2 = C (27 : k) * X^0 := by
    unfold D at hD
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hD
    rw [map_ofNat r, map_ofNat r] at hD
    rw [hD, pow_zero, mul_one]
  have hdeg := CubicRigidity.degree_sum_zero h2' h3' h4 h27 h27 (Or.inr hq') he
  have hpos : ∀ {f : K[X]} (hf : Bounded v f), HasUnit v f →
      0 < ((liftPoly v hf).map r).natDegree := by
    rintro f hf ⟨i,hi,hu⟩
    refine hi.trans_le (le_natDegree_of_ne_zero ?_)
    rw [coeff_map]
    intro hz
    have hl := (Valuation.mem_maximalIdeal_iff _ v).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)
    change v (v.valuationSubring.subtype ((liftPoly v hf).coeff i)) < 1 at hl
    rw [liftPoly_coeff, hu] at hl
    exact lt_irrefl _ hl
  rcases hu with hu | hu
  · have hh : 0 < (p.map r).natDegree := hpos hp hu
    omega
  · have hh : 0 < (q.map r).natDegree := hpos hq hu
    omega

end Smale5.CubicDisk
