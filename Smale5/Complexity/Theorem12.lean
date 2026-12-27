/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.Basic
import Smale5.Geometry.AbsIrredDescent
import Smale5.Complexity.SingularCompleteness

/-! # Infinitude and feasibility under a geometric promise

The parametrization hypothesis yields polynomial witnesses for infinitude and for
feasibility on the promised inputs. Finiteness on valid encodings is the complement of
infinitude.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Smale5.Machine

namespace Smale5

/-! ### 1. Canonicality of `decodeDense` (`decodeDense x = some f → x = encodeDense f`) -/

private lemma decodeNatBits_eq_some : ∀ (bits : List Bool) (n : ℕ) (rem : List Bool),
    decodeNatBits bits = some (n, rem) → bits = encodeNatBits n ++ rem
  | [], _, _, h => by simp [decodeNatBits] at h
  | [b], _, _, h => by cases b <;> simp [decodeNatBits] at h
  | true :: true :: rest, n, rem, h => by
    simp only [decodeNatBits, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [encodeNatBits.eq_def]
    rfl
  | true :: false :: rest, _, _, h => by simp [decodeNatBits] at h
  | false :: b :: rest, n, rem, h => by
    simp only [decodeNatBits] at h
    cases hrest : decodeNatBits rest with
    | none => simp [hrest] at h
    | some qr =>
      rcases qr with ⟨q, r⟩
      simp only [hrest] at h
      by_cases h0 : q = 0 ∧ b = false
      · simp [h0] at h
      · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih := decodeNatBits_eq_some rest q r hrest
        cases b with
        | false =>
          have hq : q ≠ 0 := fun hq => h0 ⟨hq, rfl⟩
          rw [encodeNatBits.eq_def]
          simp [hq, ih]
        | true =>
          have hdiv : (2 * q + 1) / 2 = q := by omega
          have hmod : (2 * q + 1) % 2 = 1 := by omega
          rw [encodeNatBits.eq_def]
          simp [hdiv, hmod, ih]

private lemma decodeIntBits_eq_some (bits : List Bool) (a : ℤ) (rem : List Bool)
    (h : decodeIntBits bits = some (a, rem)) :
    bits = encodeIntBits a ++ rem := by
  cases bits with
  | nil => simp [decodeIntBits] at h
  | cons neg rest =>
    simp only [decodeIntBits] at h
    cases hnat : decodeNatBits rest with
    | none => simp [hnat] at h
    | some nr =>
      rcases nr with ⟨n, r⟩
      simp only [hnat] at h
      by_cases h0 : neg = true ∧ n = 0
      · simp [h0] at h
      · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrest := decodeNatBits_eq_some rest n r hnat
        cases neg with
        | false =>
          have ha_nonneg : ¬ ((n : ℤ) < 0) := by omega
          simp [encodeIntBits, ha_nonneg, hrest]
        | true =>
          have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn => h0 ⟨rfl, hn⟩)
          simp [encodeIntBits, hn_pos, hrest]

private lemma decodeIntList_eq_some : ∀ (m : ℕ) (bits : List Bool) (cs : List ℤ) (rem : List Bool),
    decodeIntList m bits = some (cs, rem) →
      cs.length = m ∧ bits = encodeIntList cs ++ rem
  | 0, bits, cs, rem, h => by
    simp only [decodeIntList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [encodeIntList]
  | m + 1, bits, cs, rem, h => by
    simp only [decodeIntList] at h
    cases hint : decodeIntBits bits with
    | none => simp [hint] at h
    | some ar =>
      rcases ar with ⟨a, rem1⟩
      simp only [hint] at h
      cases htl : decodeIntList m rem1 with
      | none => simp [htl] at h
      | some tl =>
        rcases tl with ⟨as, rem2⟩
        simp only [htl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h1 := decodeIntBits_eq_some bits a rem1 hint
        obtain ⟨hlen, h2⟩ := decodeIntList_eq_some m rem1 as rem2 htl
        refine ⟨by simp [hlen], ?_⟩
        rw [h1, h2]
        simp [encodeIntList, List.append_assoc]

private lemma coeff_polyFromPairs_eq_zero_of_not_mem
    (coords : List (ℕ × ℕ)) (cs : List ℤ) (p : ℕ × ℕ) (hp : p ∉ coords) :
    coeffIJ (polyFromPairs (coords.zip cs)) p.1 p.2 = 0 := by
  induction coords generalizing cs with
  | nil => simp [polyFromPairs, coeffIJ]
  | cons q tl ih =>
    cases cs with
    | nil => simp [polyFromPairs, coeffIJ]
    | cons c ctl =>
      have hne : q ≠ p := fun h => hp (by simp [h])
      have hnot : p ∉ tl := fun h => hp (by simp [h])
      simp only [List.zip_cons_cons, polyFromPairs, List.foldr_cons, coeffIJ,
        AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_monomial]
      have hmon : monomialExp q.1 q.2 ≠ monomialExp p.1 p.2 := by
        intro heq
        have h0 := congrArg (fun e => e 0) heq
        have h1 := congrArg (fun e => e 1) heq
        simp [monomialExp] at h0 h1
        exact hne (Prod.ext h0 h1)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hmon), zero_add]
      exact ih ctl hnot

private lemma map_coeffIJ_polyFromPairs :
    ∀ (coords : List (ℕ × ℕ)) (cs : List ℤ),
      coords.Nodup → cs.length = coords.length →
      coords.map (fun p => coeffIJ (polyFromPairs (coords.zip cs)) p.1 p.2) = cs
  | [], [], _, _ => rfl
  | q :: tl, c :: ctl, hnd, hlen => by
    have hq_not : q ∉ tl := (List.nodup_cons.mp hnd).1
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hlen_tl : ctl.length = tl.length := by simpa using hlen
    have hpf : polyFromPairs ((q :: tl).zip (c :: ctl)) =
        MvPolynomial.monomial (monomialExp q.1 q.2) c + polyFromPairs (tl.zip ctl) := rfl
    rw [List.map_cons, hpf]
    congr 1
    · simp only [coeffIJ, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MvPolynomial.coeff_monomial, ↓reduceIte]
      have hz := coeff_polyFromPairs_eq_zero_of_not_mem tl ctl q hq_not
      simp only [coeffIJ] at hz
      rw [hz, add_zero]
    · have hmap : tl.map (fun p =>
          coeffIJ (MvPolynomial.monomial (monomialExp q.1 q.2) c + polyFromPairs (tl.zip ctl)) p.1 p.2) =
          tl.map (fun p => coeffIJ (polyFromPairs (tl.zip ctl)) p.1 p.2) := by
        apply List.map_congr_left
        intro p hp
        have hne : q ≠ p := fun h => hq_not (h ▸ hp)
        have hmon : monomialExp q.1 q.2 ≠ monomialExp p.1 p.2 := by
          intro heq
          have h0 := congrArg (fun e => e 0) heq
          have h1 := congrArg (fun e => e 1) heq
          simp [monomialExp] at h0 h1
          exact hne (Prod.ext h0 h1)
        simp only [coeffIJ, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
          MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h hmon), zero_add]
      rw [hmap]
      exact map_coeffIJ_polyFromPairs tl ctl hnd_tl hlen_tl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

private lemma triCoords_nodup' (d : ℕ) : (triCoords d).Nodup := by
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

/-- `decodeDense` is canonical: every bitstring `x` decoding to `f` equals `encodeDense f`. -/
theorem encodeDense_eq_of_decodeDense {x : List Bool} {f : IntBivPoly}
    (h : decodeDense x = some f) : x = encodeDense f := by
  unfold decodeDense at h
  cases hnat : decodeNatBits x with
  | none => simp [hnat] at h
  | some dr =>
    rcases dr with ⟨d, rem1⟩
    simp only [hnat] at h
    cases hlist : decodeIntList (triCoords d).length rem1 with
    | none => simp [hlist] at h
    | some cr =>
      rcases cr with ⟨cs, rem2⟩
      simp only [hlist] at h
      cases rem2 with
      | cons _ _ => simp at h
      | nil =>
        simp only at h
        split_ifs at h with hdeg
        · simp only [Option.some.injEq] at h
          subst h
          have hx := decodeNatBits_eq_some x d rem1 hnat
          obtain ⟨hclen, hrem1⟩ := decodeIntList_eq_some (triCoords d).length rem1 cs [] hlist
          have hcs := map_coeffIJ_polyFromPairs (triCoords d) cs (triCoords_nodup' d) hclen
          rw [hx, hrem1, List.append_nil]
          unfold encodeDense
          dsimp only
          rw [hdeg, hcs]

/-! ### 2. Polynomial Bounds for Factor Coefficients, Encoding Lengths, and Singular Points -/

lemma factor_maxCoeff2_size_le {g f : IntBivPoly} (hdvd : g ∣ f) (hf : f ≠ 0) :
    (maxCoeff2 g).size ≤ 16 * ((encodeDense f).length + 1) ^ 4 := by
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hd : f.totalDegree ≤ L := totalDegree_le_encodeDense_length f
  have hmf : (maxCoeff2 f).size ≤ L := maxCoeff2_size_le_encodeDense_length f
  set D := f.totalDegree * (f.totalDegree + 2)
  have hD_le : D + 1 ≤ N ^ 2 := by
    have : f.totalDegree * (f.totalDegree + 2) + 1 ≤ (L + 1) * (L + 1) := by nlinarith
    have : (L + 1) * (L + 1) = N ^ 2 := by ring
    omega
  have hcoeff_sz : ∀ e : Fin 2 →₀ ℕ, (g.coeff e).natAbs.size ≤ 16 * N ^ 4 := by
    intro e
    have hb : (g.coeff e).natAbs ≤ (D + 1) ^ 2 * (2 * D + 2) ^ (2 * D) * maxCoeff2 f :=
      bivariate_factor_coeff_bound hdvd hf e
    refine le_trans (Nat.size_le_size hb) ?_
    refine le_trans (nat_size_mul_le _ _) ?_
    refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
    have hs1 : ((D + 1) ^ 2).size ≤ 2 * (D + 1) + 1 := by
      have h1 := nat_size_pow_le (D + 1) 2
      have h2 := Nat.mul_le_mul_left 2 (nat_size_le_self (D + 1))
      omega
    have hs2 : ((2 * D + 2) ^ (2 * D)).size ≤ 2 * D * (2 * D + 2) + 1 := by
      have h1 := nat_size_pow_le (2 * D + 2) (2 * D)
      have h2 := Nat.mul_le_mul_left (2 * D) (nat_size_le_self (2 * D + 2))
      omega
    have hprod : 2 * D * (2 * D + 2) ≤ 4 * N ^ 4 := by
      have h1 : 2 * D ≤ 2 * N ^ 2 := by omega
      have h2 : 2 * D + 2 ≤ 2 * N ^ 2 := by omega
      have h3 := Nat.mul_le_mul h1 h2
      have h4 : (2 * N ^ 2) * (2 * N ^ 2) = 4 * N ^ 4 := by ring
      omega
    have hN2_le4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
    have hN1_le4 : N ≤ N ^ 4 := le_trans (by simp) (Nat.pow_le_pow_right hN1 (by norm_num : 1 ≤ 4))
    have h1_le4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
    omega
  unfold maxCoeff2
  by_cases hne : g.support.Nonempty
  · obtain ⟨e, _, hmax⟩ := Finset.exists_mem_eq_sup g.support hne (fun e => (g.coeff e).natAbs)
    rw [hmax]; exact hcoeff_sz e
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma encodeDense_factor_length_le {g f : IntBivPoly} (hdvd : g ∣ f) (hf : f ≠ 0) :
    (encodeDense g).length ≤ 100 * ((encodeDense f).length + 1) ^ 6 := by
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hdg : g.totalDegree ≤ L :=
    le_trans (totalDegree_le_of_dvd hdvd hf) (totalDegree_le_encodeDense_length f)
  have hmg : (maxCoeff2 g).size ≤ 16 * N ^ 4 := factor_maxCoeff2_size_le hdvd hf
  have hds : denseSize g ≤ 17 * N ^ 6 := by
    unfold denseSize
    have hinner : ∀ k ∈ Finset.range (g.totalDegree + 1),
        (∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ g i (k - i)).natAbs.size)) ≤
          N * (17 * N ^ 4) := by
      intro k hk
      have hk_le : k + 1 ≤ N := by rw [Finset.mem_range] at hk; omega
      have hterm : ∀ i ∈ Finset.range (k + 1),
          1 + (coeffIJ g i (k - i)).natAbs.size ≤ 17 * N ^ 4 := by
        intro i _
        have hle : (coeffIJ g i (k - i)).natAbs ≤ maxCoeff2 g := by
          unfold coeffIJ maxCoeff2
          by_cases hmem : monomialExp i (k - i) ∈ g.support
          · exact Finset.le_sup (f := fun e => (g.coeff e).natAbs) hmem
          · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
        have hsz : (coeffIJ g i (k - i)).natAbs.size ≤ 16 * N ^ 4 :=
          le_trans (Nat.size_le_size hle) hmg
        have h1_le : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
        omega
      calc ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ g i (k - i)).natAbs.size)
          ≤ ∑ _i ∈ Finset.range (k + 1), (17 * N ^ 4) := Finset.sum_le_sum hterm
        _ = (k + 1) * (17 * N ^ 4) := by simp
        _ ≤ N * (17 * N ^ 4) := Nat.mul_le_mul_right _ hk_le
    calc ∑ k ∈ Finset.range (g.totalDegree + 1),
            ∑ i ∈ Finset.range (k + 1), (1 + (coeffIJ g i (k - i)).natAbs.size)
        ≤ ∑ _k ∈ Finset.range (g.totalDegree + 1), (N * (17 * N ^ 4)) := Finset.sum_le_sum hinner
      _ = (g.totalDegree + 1) * (N * (17 * N ^ 4)) := by simp
      _ ≤ N * (N * (17 * N ^ 4)) := Nat.mul_le_mul_right _ (by omega)
      _ = 17 * N ^ 6 := by ring
  have hlen := encodeDense_length_le_denseSize g
  have h1_le : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
  omega

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) (le_trans ih (Nat.pow_le_pow_left (by omega) k))

lemma evalInt_eq_zero_of_dvd {g f : IntBivPoly} (hdvd : g ∣ f) {x y : ℤ}
    (hg0 : evalInt g x y = 0) : evalInt f x y = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  unfold evalInt at hg0 ⊢
  rw [map_mul, hg0, zero_mul]

lemma singular_zero_size_bound {g f : IntBivPoly} (hdvd : g ∣ f) (hf : f ≠ 0)
    (hirr : Irreducible (toQ g)) (hdx : 1 ≤ g.degreeOf 0) {a b : ℤ}
    (h0 : evalInt g a b = 0)
    (h1 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0) :
    ∃ x y : ℤ, evalInt f x y = 0 ∧
      x.natAbs.size ≤ 2000 * ((encodeDense f).length + 1) ^ 6 ∧
      y.natAbs.size ≤ 200 * ((encodeDense f).length + 1) ^ 5 := by
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hd : g.totalDegree ≤ L :=
    le_trans (totalDegree_le_of_dvd hdvd hf) (totalDegree_le_encodeDense_length f)
  have hmg : (maxCoeff2 g).size ≤ 16 * N ^ 4 := factor_maxCoeff2_size_le hdvd hf
  obtain ⟨x, y, hg0, hx_le, hy_le⟩ := exists_bounded_intZero_of_singular g hirr hdx h0 h1
  have hf0 : evalInt f x y = 0 := evalInt_eq_zero_of_dvd hdvd hg0
  set d := g.totalDegree
  have hd_le_N : d ≤ N := by omega
  have hN2_le5 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
  have h1_le5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N hN1
  set B_y := (2 * d * d + 1) * ((2 * d).factorial * (d + 1) ^ (2 * d) * (d * maxCoeff2 g) ^ (2 * d))
  have hBy_sz : B_y.size ≤ 200 * N ^ 5 := by
    refine le_trans (nat_size_mul_le _ _) ?_
    refine le_trans (Nat.add_le_add le_rfl (nat_size_mul_le _ _)) ?_
    refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add (nat_size_mul_le _ _) le_rfl)) ?_
    have hs1 : (2 * d * d + 1).size ≤ 2 * N ^ 2 + 1 := by
      refine le_trans (nat_size_le_self _) ?_
      have : 2 * d * d ≤ 2 * N ^ 2 := by nlinarith
      omega
    have hs2 : ((2 * d).factorial).size ≤ 6 * N ^ 2 + 1 := by
      have h1 := Nat.size_le_size (factorial_le_pow_self (2 * d))
      have h2 := nat_size_pow_le (2 * d + 1) (2 * d)
      have h3 := Nat.mul_le_mul_left (2 * d) (nat_size_le_self (2 * d + 1))
      have h4 : 2 * d * (2 * d + 1) ≤ 6 * N ^ 2 := by nlinarith
      omega
    have hs3 : ((d + 1) ^ (2 * d)).size ≤ 4 * N ^ 2 + 1 := by
      have h1 := nat_size_pow_le (d + 1) (2 * d)
      have h2 := Nat.mul_le_mul_left (2 * d) (nat_size_le_self (d + 1))
      have h3 : 2 * d * (d + 1) ≤ 4 * N ^ 2 := by nlinarith
      omega
    have hs4 : ((d * maxCoeff2 g) ^ (2 * d)).size ≤ 40 * N ^ 5 + 1 := by
      have h1 := nat_size_pow_le (d * maxCoeff2 g) (2 * d)
      have h2 := Nat.mul_le_mul_left (2 * d) (nat_size_mul_le d (maxCoeff2 g))
      have hd_sz : d.size ≤ N := le_trans (nat_size_le_self d) hd_le_N
      have hsum : d.size + (maxCoeff2 g).size ≤ 17 * N ^ 4 := by
        have : N ≤ N ^ 4 := le_trans (by simp) (Nat.pow_le_pow_right hN1 (by norm_num : 1 ≤ 4))
        omega
      have hmul := Nat.mul_le_mul (show 2 * d ≤ 2 * N by omega) hsum
      have heq : 2 * N * (17 * N ^ 4) = 34 * N ^ 5 := by ring
      omega
    omega
  have hy_sz : y.natAbs.size ≤ 200 * N ^ 5 := le_trans (Nat.size_le_size hy_le) hBy_sz
  have hx_sz : x.natAbs.size ≤ 2000 * N ^ 6 := by
    refine le_trans (Nat.size_le_size hx_le) ?_
    refine le_trans (nat_size_mul_le _ _) ?_
    refine le_trans (Nat.add_le_add (nat_size_mul_le _ _) le_rfl) ?_
    have hs1 : ((d + 1) ^ 2).size ≤ 2 * N + 1 := by
      have h1 := nat_size_pow_le (d + 1) 2
      have h2 := Nat.mul_le_mul_left 2 (le_trans (nat_size_le_self (d + 1)) (by omega : d + 1 ≤ N))
      omega
    have hs2 : ((B_y + 1) ^ d).size ≤ 203 * N ^ 6 := by
      have hadd : (B_y + 1).size ≤ 202 * N ^ 5 := by
        have h1 := nat_size_add_le B_y 1
        have h1s : (1 : ℕ).size = 1 := by decide
        have hmax : max B_y.size 1 ≤ 200 * N ^ 5 + 1 :=
          max_le (le_trans hBy_sz (by omega)) (by omega)
        omega
      have h1 := nat_size_pow_le (B_y + 1) d
      have hmul := Nat.mul_le_mul hd_le_N hadd
      have heq : N * (202 * N ^ 5) = 202 * N ^ 6 := by ring
      have h1_le6 : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
      omega
    have hN1_le6 : N ≤ N ^ 6 := le_trans (by simp) (Nat.pow_le_pow_right hN1 (by norm_num : 1 ≤ 6))
    have hN4_le6 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h1_le6 : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
    omega
  exact ⟨x, y, hf0, hx_sz, hy_sz⟩

/-! ### 3. Algebraic reductions (`toQ` partial derivatives and `IsAbsIrreducible`) -/

lemma eval_toQ_pderiv_eq (g : IntBivPoly) (i : Fin 2) (a b : ℤ) :
    MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv i (toQ g)) =
      (evalInt (MvPolynomial.pderiv i g) a b : ℚ) := by
  unfold toQ evalInt
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map]
  have h : (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![(a : ℚ), (b : ℚ)]) =
      (Int.castRingHom ℚ).comp (MvPolynomial.eval ![a, b]) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j; fin_cases j <;> simp
  exact RingHom.congr_fun h (MvPolynomial.pderiv i g)

lemma isNonsingularIntZero_iff_toQ (g : IntBivPoly) (a b : ℤ) :
    IsNonsingularIntZero g a b ↔
      evalInt g a b = 0 ∧
      (MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) ≠ 0 ∨
       MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) ≠ 0) := by
  unfold IsNonsingularIntZero
  simp [eval_toQ_pderiv_eq]

private lemma natDegree_eq_zero_of_isUnit_poly {R : Type*} [CommRing R] [IsDomain R]
    {p : Polynomial R} (hu : IsUnit p) : p.natDegree = 0 := by
  obtain ⟨u, hu_eq⟩ := hu
  have h1 : ((u : Polynomial R) * ↑u⁻¹).natDegree = 0 := by rw [u.mul_inv]; simp
  rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, hu_eq] at h1
  omega

private lemma degreeOf_zero_eq_zero_of_isUnit {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} (hu : IsUnit p) : p.degreeOf 0 = 0 := by
  have h1 : (MvPolynomial.finSuccEquiv K 1 p).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit_poly (hu.map (MvPolynomial.finSuccEquiv K 1).toRingHom)
  rw [← MvPolynomial.natDegree_finSuccEquiv]
  exact h1

private lemma isUnit_of_map_isUnit_Q (a : MvPolynomial (Fin 2) ℚ)
    (hu : IsUnit (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a)) :
    IsUnit a := by
  have hinj : Function.Injective (algebraMap ℚ AlgebraicNumbers) :=
    (algebraMap ℚ AlgebraicNumbers).injective
  have ha_ne : MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a ≠ 0 := hu.ne_zero
  have hd0_map : (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a).degreeOf 0 = 0 :=
    degreeOf_zero_eq_zero_of_isUnit hu
  have hd1_map : (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a).degreeOf 1 = 0 := by
    let sw := MvPolynomial.renameEquiv AlgebraicNumbers (Equiv.swap (0 : Fin 2) 1)
    have hsw : (sw (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a)).degreeOf 0 = 0 :=
      degreeOf_zero_eq_zero_of_isUnit (hu.map sw.toRingHom)
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Finset.sup_le
    intro e he
    have he' : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e ∈
        (sw (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a)).support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      have hcoeff : (sw (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a)).coeff
          (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) =
          (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a).coeff e := by
        simpa [sw] using MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Equiv.swap (0 : Fin 2) 1).injective (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a) e
      rw [hcoeff]
      exact he
    rw [MvPolynomial.degreeOf_eq_sup] at hsw
    have hle : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 0 ≤ 0 := by
      rw [← hsw]
      exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0) he'
    have hval : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) e) 0 = e 1 := by
      have h := Finsupp.mapDomain_equiv_apply (f := Equiv.swap (0 : Fin 2) 1) e 0
      simpa using h
    omega
  have htd : a.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have he' : e ∈ (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      intro h0
      exact MvPolynomial.mem_support_iff.mp he (hinj (by simpa using h0))
    rw [MvPolynomial.degreeOf_eq_sup] at hd0_map hd1_map
    have h0 : e 0 ≤ 0 := by rw [← hd0_map]; exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0) he'
    have h1 : e 1 ≤ 0 := by rw [← hd1_map]; exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 1) he'
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  have hc_eq : a = MvPolynomial.C (a.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
  have hc0 : a.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc_eq
    rw [hc_eq, map_zero] at ha_ne
    exact ha_ne rfl
  rw [hc_eq]
  exact (IsUnit.mk0 (a.coeff 0) hc0).map MvPolynomial.C

lemma irreducible_toQ_of_isAbsIrreducible {f : IntBivPoly} (habs : IsAbsIrreducible f) :
    Irreducible (toQ f) ∧ f ≠ 0 := by
  have hcomp : toAlgClosure f = MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) (toQ f) := by
    unfold toAlgClosure toQ
    rw [MvPolynomial.map_map]
    congr 1
  have hfne : f ≠ 0 := by
    intro h0; subst h0
    have : toAlgClosure 0 = 0 := map_zero _
    exact habs.ne_zero this
  refine ⟨⟨?_, ?_⟩, hfne⟩
  · intro hu
    exact habs.not_isUnit (hcomp ▸ hu.map (MvPolynomial.map (algebraMap ℚ AlgebraicNumbers)))
  · intro a b hab
    have hmul : toAlgClosure f =
        MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) a *
        MvPolynomial.map (algebraMap ℚ AlgebraicNumbers) b := by
      rw [hcomp, hab, map_mul]
    rcases habs.isUnit_or_isUnit hmul with hua | hub
    · exact Or.inl (isUnit_of_map_isUnit_Q a hua)
    · exact Or.inr (isUnit_of_map_isUnit_Q b hub)

/-! ### 4. Small Affine-Line Witness Helper and CanonicalParam Witness Bound Helper -/

lemma affineLineWitness_of_linear_const {f : IntBivPoly} {P Q : Polynomial ℤ}
    (hnc : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree)
    (hPd : P.natDegree ≤ 1) (hQd : Q.natDegree ≤ 1)
    (hvan : ∀ t : ℤ, evalInt f (P.eval t) (Q.eval t) = 0)
    {B : ℕ} (hB1 : 1 ≤ B) (hBP : ∀ k ≤ 1, (P.coeff k).natAbs.size ≤ B)
    (hBQ : ∀ k ≤ 1, (Q.coeff k).natAbs.size ≤ B) :
    let L := (encodeDense f).length
    let W := max L B
    (false :: encodeAffineLineWitness f P Q).length ≤
      2 * L + 2 * W + 2 * (L + 1) * (L + 2) * (W + 1) + 8 * (W + 1) + 17 ∧
    infinitudeVerifyBits (encodeDense f) (false :: encodeAffineLineWitness f P Q) = true := by
  intro L W
  have hacc : infinitudeVerifyBits (encodeDense f) (false :: encodeAffineLineWitness f P Q) = true :=
    affineLineVerifyBits_encodeAffineLineWitness f P Q hnc hvan
  refine ⟨?_, hacc⟩
  have hlen := encodeAffineLineWitness_length_le f P Q
  dsimp only at hlen
  set m := max P.natDegree Q.natDegree
  have hm : m ≤ 1 := max_le hPd hQd
  have hWP : poly1BitWidth m P ≤ B := by
    apply poly1BitWidth_le_of_bound m B P hB1
    intro k hk
    exact hBP k (le_trans hk hm)
  have hWQ : poly1BitWidth m Q ≤ B := by
    apply poly1BitWidth_le_of_bound m B Q hB1
    intro k hk
    exact hBQ k (le_trans hk hm)
  set W' := max L (max (poly1BitWidth m P) (poly1BitWidth m Q))
  have hW'_le : W' ≤ W := max_le (le_max_left _ _) (le_trans (max_le hWP hWQ) (le_max_right _ _))
  have h1 : 2 * (L + 1) * (L + 2) * (W' + 1) ≤ 2 * (L + 1) * (L + 2) * (W + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 4 * (m + 1) * (W' + 1) ≤ 8 * (W + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  change (encodeAffineLineWitness f P Q).length ≤
    2 * L + 2 * W' + 2 * (L + 1) * (L + 2) * (W' + 1) + 2 * m + 4 * (m + 1) * (W' + 1) + 14 at hlen
  simp only [List.length_cons]
  omega

lemma canonicalWitnessLengthBound_poly_of_factor {L S Cp Dp : ℕ}
    (hS : S ≤ Cp * (101 * (L + 1) ^ 6) ^ Dp) :
    canonicalWitnessLengthBound L S ≤
      100000000 * (Cp * 101 ^ Dp + 4) ^ 10 * (L + 1) ^ (60 * Dp + 10) := by
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hpow : (101 * N ^ 6) ^ Dp = 101 ^ Dp * N ^ (6 * Dp) := by
    rw [mul_pow, ← pow_mul]
  rw [hpow] at hS
  have hbase : L + S + 2 ≤ (Cp * 101 ^ Dp + 4) * N ^ (6 * Dp + 1) := by
    have h1 : N ^ (6 * Dp) ≤ N ^ (6 * Dp + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hN_le : N ≤ N ^ (6 * Dp + 1) := le_trans (by simp) (Nat.pow_le_pow_right hN1 (by omega : 1 ≤ 6 * Dp + 1))
    have h1_le : 1 ≤ N ^ (6 * Dp + 1) := Nat.one_le_pow _ _ hN1
    have hS' : S ≤ Cp * 101 ^ Dp * N ^ (6 * Dp + 1) :=
      le_trans hS (by rw [← mul_assoc]; exact Nat.mul_le_mul_left (Cp * 101 ^ Dp) h1)
    have hexp : (Cp * 101 ^ Dp + 4) * N ^ (6 * Dp + 1) =
        Cp * 101 ^ Dp * N ^ (6 * Dp + 1) + 4 * N ^ (6 * Dp + 1) := by ring
    omega
  unfold canonicalWitnessLengthBound
  have hp10 := Nat.pow_le_pow_left hbase 10
  rw [mul_pow, ← pow_mul] at hp10
  have heq : (6 * Dp + 1) * 10 = 60 * Dp + 10 := by ring
  rw [heq] at hp10
  calc 100000000 * (L + S + 2) ^ 10
      ≤ 100000000 * ((Cp * 101 ^ Dp + 4) ^ 10 * N ^ (60 * Dp + 10)) :=
        Nat.mul_le_mul_left _ hp10
    _ = 100000000 * (Cp * 101 ^ Dp + 4) ^ 10 * N ^ (60 * Dp + 10) := by ring

/-! ### 5. Theorem 1 (Infinitude in `NP`, Finitude in `coNP`) -/

/-- Uniform polynomial-size witness completeness for `infinitudeVerifyBits` under
`NonhyperbolicParamHyp`. -/
theorem infinitude_witness_completeness_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    ∃ Cw Dw : ℕ, ∀ x : List Bool, InfinitudeLang x →
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧
        infinitudeVerifyBits x w = true := by
  obtain ⟨Cp, Dp, hP⟩ := hParam
  refine ⟨100000000 * (Cp * 101 ^ Dp + 4) ^ 10, 60 * Dp + 10, ?_⟩
  intro x ⟨f, hdec, hinf⟩
  have hx_eq : x = encodeDense f := encodeDense_eq_of_decodeDense hdec
  rw [hx_eq]
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hpow_ge : ∀ a b : ℕ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
  have hC_ge : 100000000 ≤ 100000000 * (Cp * 101 ^ Dp + 4) ^ 10 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  by_cases hf0 : f = 0
  · subst hf0
    have ⟨hlen, hacc⟩ := affineLineWitness_of_linear_const (f := 0) (P := Polynomial.X) (Q := 0)
      (Or.inl (by simp)) (by simp) (by simp) (fun t => by simp [evalInt]) (B := 1) le_rfl
      (fun k _ => by rcases k with _ | _ | k <;> simp [Polynomial.coeff_X])
      (fun k _ => by simp)
    refine ⟨false :: encodeAffineLineWitness 0 Polynomial.X 0, ?_, hacc⟩
    have hW : max L 1 ≤ N := max_le (by omega) hN1
    have h1 : 2 * (L + 1) * (L + 2) * (max L 1 + 1) ≤ 8 * N ^ 3 := by
      have hm1 : 2 * (L + 1) * (L + 2) ≤ 4 * N ^ 2 := by
        have h := Nat.mul_le_mul (show 2 * (L + 1) ≤ 2 * N by omega) (show L + 2 ≤ 2 * N by omega)
        have heq : 2 * N * (2 * N) = 4 * N ^ 2 := by ring
        omega
      have hm2 := Nat.mul_le_mul hm1 (show max L 1 + 1 ≤ 2 * N by omega)
      have heq : 4 * N ^ 2 * (2 * N) = 8 * N ^ 3 := by ring
      omega
    have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
    have hN1_p : N ≤ N ^ (60 * Dp + 10) := le_trans (by simp) (hpow_ge 1 _ (by omega))
    have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
    have hbig : 2 * L + 2 * max L 1 + 2 * (L + 1) * (L + 2) * (max L 1 + 1) + 8 * (max L 1 + 1) + 17 ≤
        100 * N ^ (60 * Dp + 10) := by omega
    exact le_trans hlen (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
  · obtain ⟨g, hdvd, hirr, hgdeg, hgd_le, hginf, _⟩ := exists_irred_factor_of_infinite hf0 hinf
    have hgne : g ≠ 0 := by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hgdeg; omega
    have hmg_sz : (maxCoeff2 g).size ≤ 16 * N ^ 4 := factor_maxCoeff2_size_le hdvd hf0
    by_cases hdx : g.degreeOf 0 = 0
    · obtain ⟨⟨a, b⟩, hab⟩ := hginf.nonempty
      obtain ⟨hb_le, hline⟩ := exists_horizontal_line_of_degreeOf_zero g hgne hdx hab
      have hfline : ∀ t : ℤ, evalInt f t b = 0 := fun t => evalInt_eq_zero_of_dvd hdvd (hline t)
      have hb_sz : b.natAbs.size ≤ 20 * N ^ 4 := by
        refine le_trans (Nat.size_le_size hb_le) (le_trans (nat_size_mul_le _ _) ?_)
        have hd_sz : (g.totalDegree + 1).size ≤ N :=
          le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
        have hN_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
        omega
      have ⟨hlen, hacc⟩ := affineLineWitness_of_linear_const (f := f) (P := Polynomial.X) (Q := Polynomial.C b)
        (Or.inl (by simp)) (by simp) (by simp) (fun t => by simpa using hfline t) (B := 20 * N ^ 4)
        (by have : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1; omega)
        (fun k _ => by
          have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
          rcases k with _ | _ | k
          · simp [Polynomial.coeff_X]
          · simp [Polynomial.coeff_X]; omega
          · simp [Polynomial.coeff_X])
        (fun k _ => by cases k with | zero => simpa using hb_sz | succ k => rw [Polynomial.coeff_C_succ]; simp)
      refine ⟨false :: encodeAffineLineWitness f Polynomial.X (Polynomial.C b), ?_, hacc⟩
      have hN1_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
      have hW : max L (20 * N ^ 4) ≤ 20 * N ^ 4 := max_le (by omega) le_rfl
      have h1 : 2 * (L + 1) * (L + 2) * (max L (20 * N ^ 4) + 1) ≤ 100 * N ^ 6 := by
        have hW1 : max L (20 * N ^ 4) + 1 ≤ 21 * N ^ 4 := by
          have : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1; omega
        have hm1 : 2 * (L + 1) * (L + 2) ≤ 4 * N ^ 2 := by
          have h := Nat.mul_le_mul (show 2 * (L + 1) ≤ 2 * N by omega) (show L + 2 ≤ 2 * N by omega)
          have heq : 2 * N * (2 * N) = 4 * N ^ 2 := by ring
          omega
        have hm2 := Nat.mul_le_mul hm1 hW1
        have heq : 4 * N ^ 2 * (21 * N ^ 4) = 84 * N ^ 6 := by ring
        omega
      have hN6 : N ^ 6 ≤ N ^ (60 * Dp + 10) := hpow_ge 6 _ (by omega)
      have hN4 : N ^ 4 ≤ N ^ (60 * Dp + 10) := hpow_ge 4 _ (by omega)
      have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
      have hbig : 2 * L + 2 * max L (20 * N ^ 4) + 2 * (L + 1) * (L + 2) * (max L (20 * N ^ 4) + 1) +
          8 * (max L (20 * N ^ 4) + 1) + 17 ≤ 1000 * N ^ (60 * Dp + 10) := by omega
      exact le_trans hlen (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
    · by_cases hdy : g.degreeOf 1 = 0
      · obtain ⟨⟨a, b⟩, hab⟩ := hginf.nonempty
        obtain ⟨ha_le, hline⟩ := exists_vertical_line_of_degreeOf_zero g hgne hdy hab
        have hfline : ∀ t : ℤ, evalInt f a t = 0 := fun t => evalInt_eq_zero_of_dvd hdvd (hline t)
        have ha_sz : a.natAbs.size ≤ 20 * N ^ 4 := by
          refine le_trans (Nat.size_le_size ha_le) (le_trans (nat_size_mul_le _ _) ?_)
          have hd_sz : (g.totalDegree + 1).size ≤ N :=
            le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
          have hN_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
          omega
        have ⟨hlen, hacc⟩ := affineLineWitness_of_linear_const (f := f) (P := Polynomial.C a) (Q := Polynomial.X)
          (Or.inr (by simp)) (by simp) (by simp) (fun t => by simpa using hfline t) (B := 20 * N ^ 4)
          (by have : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1; omega)
          (fun k _ => by cases k with | zero => simpa using ha_sz | succ k => rw [Polynomial.coeff_C_succ]; simp)
          (fun k _ => by
            have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
            rcases k with _ | _ | k
            · simp [Polynomial.coeff_X]
            · simp [Polynomial.coeff_X]; omega
            · simp [Polynomial.coeff_X])
        refine ⟨false :: encodeAffineLineWitness f (Polynomial.C a) Polynomial.X, ?_, hacc⟩
        have hN1_le4 : N ≤ N ^ 4 := le_trans (by simp) (hpow_ge 1 4 (by norm_num))
        have hW : max L (20 * N ^ 4) ≤ 20 * N ^ 4 := max_le (by omega) le_rfl
        have h1 : 2 * (L + 1) * (L + 2) * (max L (20 * N ^ 4) + 1) ≤ 100 * N ^ 6 := by
          have hW1 : max L (20 * N ^ 4) + 1 ≤ 21 * N ^ 4 := by
            have : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1; omega
          have hm1 : 2 * (L + 1) * (L + 2) ≤ 4 * N ^ 2 := by
            have h := Nat.mul_le_mul (show 2 * (L + 1) ≤ 2 * N by omega) (show L + 2 ≤ 2 * N by omega)
            have heq : 2 * N * (2 * N) = 4 * N ^ 2 := by ring
            omega
          have hm2 := Nat.mul_le_mul hm1 hW1
          have heq : 4 * N ^ 2 * (21 * N ^ 4) = 84 * N ^ 6 := by ring
          omega
        have hN6 : N ^ 6 ≤ N ^ (60 * Dp + 10) := hpow_ge 6 _ (by omega)
        have hN4 : N ^ 4 ≤ N ^ (60 * Dp + 10) := hpow_ge 4 _ (by omega)
        have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
        have hbig : 2 * L + 2 * max L (20 * N ^ 4) + 2 * (L + 1) * (L + 2) * (max L (20 * N ^ 4) + 1) +
            8 * (max L (20 * N ^ 4) + 1) + 17 ≤ 1000 * N ^ (60 * Dp + 10) := by omega
        exact le_trans hlen (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
      · have hdx1 : 1 ≤ g.degreeOf 0 := Nat.pos_of_ne_zero hdx
        have hdy1 : 1 ≤ g.degreeOf 1 := Nat.pos_of_ne_zero hdy
        obtain ⟨⟨a₀, b₀, hg0, hnsQ⟩, habs⟩ := exists_nonsingular_intZero_of_infinite g hirr hdx1 hginf
        have hns0 : IsNonsingularIntZero g a₀ b₀ := (isNonsingularIntZero_iff_toQ g a₀ b₀).mpr ⟨hg0, hnsQ⟩
        obtain ⟨_, hqual, hcanon⟩ := hP g habs hdx1 hdy1
        have hnonhyp : IsNonhyperbolic g := hqual hginf
        obtain ⟨cp, hcp_sz, hcover⟩ := hcanon hnonhyp ⟨a₀, b₀, hns0⟩
        have hfin_sing := finite_singular_intZeros g hirr hdx1
        have hinf_ns : ({ p : ℤ × ℤ | IsNonsingularIntZero g p.1 p.2 }).Infinite := by
          have hsub : IntZeros g \ { p : ℤ × ℤ | evalInt g p.1 p.2 = 0 ∧
              MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 0 (toQ g)) = 0 ∧
              MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] (MvPolynomial.pderiv 1 (toQ g)) = 0 } ⊆
              { p : ℤ × ℤ | IsNonsingularIntZero g p.1 p.2 } := by
            intro p hp
            change IsNonsingularIntZero g p.1 p.2
            rw [isNonsingularIntZero_iff_toQ]
            refine ⟨hp.1, ?_⟩
            by_contra h
            push Not at h
            exact hp.2 ⟨hp.1, h.1, h.2⟩
          exact (hginf.sdiff hfin_sing).mono hsub
        have hinf_img : ({ p : ℤ × ℤ | ∃ u v : ℤ, IsCoprime u v ∧ evalInt cp.C u v ≠ 0 ∧
            evalInt cp.C u v ∣ evalInt cp.A u v ∧ evalInt cp.C u v ∣ evalInt cp.B u v ∧
            p.1 = evalInt cp.A u v / evalInt cp.C u v ∧
            p.2 = evalInt cp.B u v / evalInt cp.C u v }).Infinite :=
          hinf_ns.mono (fun p hp => hcover p.1 p.2 hp)
        obtain ⟨w, hw_len, hw_acc⟩ :=
          infinitude_witness_poly_of_canonicalParam hdvd cp hinf_img
        refine ⟨w, ?_, hw_acc⟩
        have hg_enc : (encodeDense g).length + 1 ≤ 101 * N ^ 6 := by
          have h1 : (encodeDense g).length ≤ 100 * N ^ 6 := encodeDense_factor_length_le hdvd hf0
          have h1_le : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
          omega
        have hS : cp.bitSize ≤ Cp * (101 * N ^ 6) ^ Dp :=
          le_trans hcp_sz (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hg_enc Dp))
        exact le_trans hw_len (canonicalWitnessLengthBound_poly_of_factor hS)

/-- **Theorem 1 (Part 1)**: `InNP InfinitudeLang` under `NonhyperbolicParamHyp`. -/
theorem theorem1_infinitude_inNP_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    InNP InfinitudeLang := by
  obtain ⟨Cw, Dw, hcomp⟩ := infinitude_witness_completeness_of_paramHyp hParam
  exact inNP_infinitude_of_witness_completeness Cw Dw hcomp

/-- **Theorem 1 (Part 2)**: `InCoNP` for finitude on valid dense encodings
under `NonhyperbolicParamHyp`. -/
theorem theorem1_finitude_valid_inCoNP_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    InCoNP (fun x => ∀ f : IntBivPoly, decodeDense x = some f → HasFinitelyManyIntZeros f) := by
  have hNP := theorem1_infinitude_inNP_of_paramHyp hParam
  have heq : (fun x => ¬ ∀ f : IntBivPoly, decodeDense x = some f → HasFinitelyManyIntZeros f) =
      InfinitudeLang := by
    funext x
    apply propext
    unfold InfinitudeLang
    constructor
    · intro h
      push Not at h
      rcases h with ⟨f, hdec, hnf⟩
      exact ⟨f, hdec, not_not.mp ((hasFinitelyManyIntZeros_iff_not_infinite f).not.mp hnf)⟩
    · rintro ⟨f, hdec, hinf⟩ hfor
      exact hinf (hfor f hdec)
  unfold InCoNP
  rw [heq]
  exact hNP

/-- **Theorem 1 (Strong Finitude Variant)**: `InCoNP FinitudeLang` under
`NonhyperbolicParamHyp`. -/
theorem theorem1_finitude_inCoNP_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    InCoNP FinitudeLang := by
  obtain ⟨Cw, Dw, hcomp⟩ := infinitude_witness_completeness_of_paramHyp hParam
  exact inCoNP_finitude_of_witness_completeness Cw Dw hcomp

/-! ### 6. Theorem 2 (Nonhyperbolic Feasibility in `promise-NP`) -/

/-- Uniform polynomial-size witness completeness for `feasibilityVerifyBits` on
`NonhyperbolicPromise` under `NonhyperbolicParamHyp`. -/
theorem nonhyperbolic_feasibility_witness_completeness_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    ∃ Cw Dw : ℕ, ∀ x : List Bool, NonhyperbolicPromise x → FeasibilityLang x →
      ∃ w : List Bool, w.length ≤ Cw * (x.length + 1) ^ Dw ∧
        feasibilityVerifyBits x w = true := by
  obtain ⟨Cp, Dp, hP⟩ := hParam
  refine ⟨100000000 * (Cp * 101 ^ Dp + 4) ^ 10, 60 * Dp + 10, ?_⟩
  intro x ⟨f, hdec, habs, hnonhyp⟩ ⟨f', hdec', hzero⟩
  rw [hdec] at hdec'
  cases Option.some.inj hdec'
  have hx_eq : x = encodeDense f := encodeDense_eq_of_decodeDense hdec
  rw [hx_eq]
  set L := (encodeDense f).length
  set N := L + 1
  have hN1 : 1 ≤ N := by omega
  have hpow_ge : ∀ a b : ℕ, a ≤ b → N ^ a ≤ N ^ b := fun a b hab => Nat.pow_le_pow_right hN1 hab
  have hC_ge : 100000000 ≤ 100000000 * (Cp * 101 ^ Dp + 4) ^ 10 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  obtain ⟨hirr, hfne⟩ := irreducible_toQ_of_isAbsIrreducible habs
  obtain ⟨⟨a, b⟩, hab⟩ := hzero
  by_cases hdx : f.degreeOf 0 = 0
  · obtain ⟨hb_le, hline⟩ := exists_horizontal_line_of_degreeOf_zero f hfne hdx hab
    have h0b : evalInt f 0 b = 0 := hline 0
    refine ⟨false :: encodePointWitness f 0 b, ?_, pointVerifyBits_encodePointWitness f 0 b h0b⟩
    have hb_sz : b.natAbs.size ≤ 2 * N := by
      refine le_trans (Nat.size_le_size hb_le) (le_trans (nat_size_mul_le _ _) ?_)
      have hd_sz : (f.totalDegree + 1).size ≤ N :=
        le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
      have hm_sz : (maxCoeff2 f).size ≤ L := maxCoeff2_size_le_encodeDense_length f
      omega
    have hpt : (encodePointWitness f 0 b).length ≤
        4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 20 := encodePointWitness_length_le f 0 b
    have h0s : (0 : ℤ).natAbs.size = 0 := by decide
    have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
    have hN1_p : N ≤ N ^ (60 * Dp + 10) := le_trans (by simp) (hpow_ge 1 _ (by omega))
    have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
    simp only [List.length_cons]
    have hbig : 4 * N ^ 3 + 2 * (0 : ℤ).natAbs.size + b.natAbs.size + 21 ≤
        100 * N ^ (60 * Dp + 10) := by omega
    exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
  · by_cases hdy : f.degreeOf 1 = 0
    · obtain ⟨ha_le, hline⟩ := exists_vertical_line_of_degreeOf_zero f hfne hdy hab
      have ha0 : evalInt f a 0 = 0 := hline 0
      refine ⟨false :: encodePointWitness f a 0, ?_, pointVerifyBits_encodePointWitness f a 0 ha0⟩
      have ha_sz : a.natAbs.size ≤ 2 * N := by
        refine le_trans (Nat.size_le_size ha_le) (le_trans (nat_size_mul_le _ _) ?_)
        have hd_sz : (f.totalDegree + 1).size ≤ N :=
          le_trans (nat_size_le_self _) (by have := totalDegree_le_encodeDense_length f; omega)
        have hm_sz : (maxCoeff2 f).size ≤ L := maxCoeff2_size_le_encodeDense_length f
        omega
      have hpt : (encodePointWitness f a 0).length ≤
          4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 20 := encodePointWitness_length_le f a 0
      have h0s : (0 : ℤ).natAbs.size = 0 := by decide
      have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
      have hN1_p : N ≤ N ^ (60 * Dp + 10) := le_trans (by simp) (hpow_ge 1 _ (by omega))
      have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
      simp only [List.length_cons]
      have hbig : 4 * N ^ 3 + 2 * a.natAbs.size + (0 : ℤ).natAbs.size + 21 ≤
          100 * N ^ (60 * Dp + 10) := by omega
      exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))
    · have hdx1 : 1 ≤ f.degreeOf 0 := Nat.pos_of_ne_zero hdx
      have hdy1 : 1 ≤ f.degreeOf 1 := Nat.pos_of_ne_zero hdy
      by_cases hns : IsNonsingularIntZero f a b
      · obtain ⟨_, _, hcanon⟩ := hP f habs hdx1 hdy1
        obtain ⟨cp, hcp_sz, hcover⟩ := hcanon hnonhyp ⟨a, b, hns⟩
        obtain ⟨u₀, v₀, hcop, hC0, hdivA, hdivB, _, _⟩ := hcover a b hns
        obtain ⟨w, hw_len, hw_acc⟩ :=
          feasibility_witness_poly_of_canonicalParam dvd_rfl cp hcop hC0 hdivA hdivB
        refine ⟨w, ?_, hw_acc⟩
        have hS : cp.bitSize ≤ Cp * (101 * N ^ 6) ^ Dp := by
          refine le_trans hcp_sz (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left ?_ Dp))
          have hN_le6 : N ≤ N ^ 6 := le_trans (by simp) (hpow_ge 1 6 (by norm_num))
          omega
        exact le_trans hw_len (canonicalWitnessLengthBound_poly_of_factor hS)
      · have hp0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] (MvPolynomial.pderiv 0 (toQ f)) = 0 := by
          by_contra hne
          exact hns ((isNonsingularIntZero_iff_toQ f a b).mpr ⟨hab, Or.inl hne⟩)
        obtain ⟨x₀, y₀, hf0, hx_sz, hy_sz⟩ :=
          singular_zero_size_bound dvd_rfl hfne hirr hdx1 hab hp0
        refine ⟨false :: encodePointWitness f x₀ y₀, ?_, pointVerifyBits_encodePointWitness f x₀ y₀ hf0⟩
        have hpt : (encodePointWitness f x₀ y₀).length ≤
            4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 20 := encodePointWitness_length_le f x₀ y₀
        have hx_sz' : x₀.natAbs.size ≤ 2000 * N ^ 6 := hx_sz
        have hy_sz' : y₀.natAbs.size ≤ 200 * N ^ 5 := hy_sz
        have hN6 : N ^ 6 ≤ N ^ (60 * Dp + 10) := hpow_ge 6 _ (by omega)
        have hN5 : N ^ 5 ≤ N ^ (60 * Dp + 10) := hpow_ge 5 _ (by omega)
        have hN3 : N ^ 3 ≤ N ^ (60 * Dp + 10) := hpow_ge 3 _ (by omega)
        have h1_p : 1 ≤ N ^ (60 * Dp + 10) := Nat.one_le_pow _ _ hN1
        simp only [List.length_cons]
        have hbig : 4 * N ^ 3 + 2 * x₀.natAbs.size + y₀.natAbs.size + 21 ≤
            10000 * N ^ (60 * Dp + 10) := by omega
        exact le_trans (by omega) (le_trans hbig (Nat.mul_le_mul_right _ (by omega)))

/-- **Theorem 2**: `InPromiseNP NonhyperbolicPromise FeasibilityLang`
under `NonhyperbolicParamHyp`. -/
theorem theorem2_nonhyperbolic_inPromiseNP_of_paramHyp (hParam : NonhyperbolicParamHyp) :
    InPromiseNP NonhyperbolicPromise FeasibilityLang := by
  obtain ⟨Cw, Dw, hcomp⟩ := nonhyperbolic_feasibility_witness_completeness_of_paramHyp hParam
  exact inPromiseNP_nonhyperbolic_of_witness_completeness Cw Dw hcomp

end Smale5
