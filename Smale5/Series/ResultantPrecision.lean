/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CornerDecay

/-!
# Stability of the truncated resultant at arbitrary precision

Reduce in the valuation ring modulo the ideal of elements of size strictly
less than ε. This quotient can have zero divisors. Only the functoriality
of the resultant for commutative rings is used.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.ResultantPrecision
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {ε : Γ} {d N : ℕ} {c : ℕ → ℕ → K}

def smallIdeal (he : 0 < ε) : Ideal v.valuationSubring where
  carrier := {x | v (x : K) < ε}
  zero_mem' := by change v 0 < ε; rwa [map_zero]
  add_mem' := fun {x y} hx hy => lt_of_le_of_lt (v.map_add _ _) (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change v ((x : K) * (y : K)) < ε
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right
      ((Valuation.mem_valuationSubring_iff v _).mp x.property) zero_le).trans_eq (one_mul _)) hy

def res {R : Type*} [CommRing R] (G : Polynomial (Polynomial R)) (d : ℕ) :=
  G.resultant G.derivative d (d-1)

lemma map_res {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (G : Polynomial (Polynomial R)) (i : ℕ) :
    f ((res G d).coeff i) = (res (mapBivPoly f G) d).coeff i := by
  rw [res, res, mapBivPoly_derivative, mapBivPoly_resultant, coeff_map]

theorem coeff_close (he : 0 < ε) (hc : ∀ j k, v (c j k) ≤ 1)
    (ht : ∀ j ≤ d, ∀ k ≥ N, v (c j k) < ε) (i : ℕ) :
    v ((res (bivTrunc c N d) d).coeff i - seriesDiscCoeff c d i) < ε := by
  let A := v.valuationSubring
  let I := smallIdeal v he
  let q := Ideal.Quotient.mk I
  let a : ℕ → ℕ → A := fun j k => ⟨c j k, (Valuation.mem_valuationSubring_iff v _).mpr (hc j k)⟩
  let G := fun n => bivTrunc a n d
  let M := N+i+1
  have stable : mapBivPoly q (G N) = mapBivPoly q (G M) := by
    ext j k
    unfold G
    rw [mapBivPoly_coeff, mapBivPoly_coeff, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    by_cases hj : j ≤ d
    · by_cases hk : k < N
      · rw [ite_eq_left ⟨hj,hk⟩, ite_eq_left ⟨hj,by unfold M; omega⟩]
      · have hz : q (a j k) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (ht j hj k (by omega))
        rw [ite_eq_right (fun h => hk h.2), map_zero]
        split
        · exact hz.symm
        · exact (map_zero q).symm
    · rw [ite_eq_right (fun h => hj h.1), ite_eq_right (fun h => hj h.1)]
  have heq : q ((res (G N) d).coeff i) = q ((res (G M) d).coeff i) := by
    rw [map_res, map_res, stable]
  have hmem : (res (G N) d).coeff i - (res (G M) d).coeff i ∈ I :=
    Ideal.Quotient.eq.mp heq
  have hlift (n : ℕ) : mapBivPoly A.subtype (G n) = bivTrunc c n d := by
    ext j k
    unfold G
    rw [mapBivPoly_coeff, bivTrunc_coeff_coeff, bivTrunc_coeff_coeff]
    split
    · rfl
    · exact map_zero _
  change v (A.subtype ((res (G N) d).coeff i - (res (G M) d).coeff i)) < ε at hmem
  rw [map_sub, map_res, map_res, hlift, hlift] at hmem
  rw [← seriesDiscCoeff_eq_trunc c (M := M) (by unfold M; omega : i < M)]
  exact hmem

theorem strict_trunc {ν : ℕ} (hc : ∀ j k, v (c j k) ≤ 1)
    (hs : StrictUnitLeading v (seriesDiscCoeff c d) ν) (hn : ν < N)
    (ht : ∀ j ≤ d, ∀ k ≥ N, v (c j k) < v (seriesDiscCoeff c d ν)) :
    StrictUnitLeading v (res (bivTrunc c N d) d).coeff ν := by
  have hlow (i : ℕ) (hi : i < N) : (res (bivTrunc c N d) d).coeff i =
      seriesDiscCoeff c d i := seriesDiscCoeff_eq_trunc c hi
  unfold StrictUnitLeading
  rw [hlow ν hn]
  refine ⟨hs.1, fun i hi => (hlow i (hi.trans hn)).trans (hs.2.1 i hi), ?_⟩
  intro i hi
  have he : 0 < v (seriesDiscCoeff c d ν) := zero_lt_iff.mpr (v.ne_zero_iff.mpr hs.1)
  have heq := coeff_close v he hc ht i
  have hb := lt_of_le_of_lt (v.map_add _ _) (max_lt heq (hs.2.2 i hi))
  rwa [sub_add_cancel] at hb


private lemma eventually_pow_small {r ε : WithZero (Multiplicative ℤ)}
    (hr : 0 < r) (hlt : r < 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ k > N, r^k < ε := by
  cases r with
  | zero => exact (lt_irrefl _ hr).elim
  | coe r =>
    cases ε with
    | zero => exact (lt_irrefl _ he).elim
    | coe t =>
      have hr' : Multiplicative.toAdd r < 0 := WithZero.coe_lt_coe.mp hlt
      refine ⟨(-Multiplicative.toAdd t).toNat, fun k hk => ?_⟩
      rw [← WithZero.coe_pow, WithZero.coe_lt_coe]
      change (k • Multiplicative.toAdd r) < Multiplicative.toAdd t
      rw [nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_left (show Multiplicative.toAdd r ≤ -1 by omega)
        (Int.natCast_nonneg k)
      omega

theorem geometric_tail {K : Type*} [Field K]
    {v : Valuation K (WithZero (Multiplicative ℤ))} {d : ℕ} {c : ℕ → ℕ → K}
    (h : GeometricBound v c d) {j : ℕ} (hj : j < d)
    {ε : WithZero (Multiplicative ℤ)} (he : 0 < ε) :
    ∃ N : ℕ, ∀ k > N, v (c j k) < ε := by
  obtain ⟨e, r, _, hr, hlt, hrow⟩ := h
  obtain ⟨B,hB,hb⟩ := hrow j hj
  obtain ⟨N,hN⟩ := eventually_pow_small hr hlt (div_pos (pow_pos he e) hB)
  refine ⟨N, fun k hk => ?_⟩
  have hh := (lt_div_iff₀ hB).mp (hN k hk)
  rw [mul_comm] at hh
  exact lt_of_not_ge (fun hge => (lt_of_le_of_lt (hb k) hh).not_ge (pow_le_pow_left' hge e))

end Smale5.ResultantPrecision
