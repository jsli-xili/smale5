/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.SubstitutionSize
import Smale5.Paper.Recovery

/-! # Substituting a nonconstant rational function in a nonzero relation -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K
private abbrev R := Polynomial ℤ

private def ι : R →+* L :=
  (algebraMap (Polynomial K) L).comp (Polynomial.mapRingHom (Int.castRingHom K))

private def atZ (z : L) : R →+* L := eval₂RingHom (Int.castRingHom L) z

private theorem atZ_inj {z : L} (ht : Transcendental K z) : Function.Injective (atZ z) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have he : aeval z (f.map (Int.castRingHom K)) = 0 := by
    have hc : (algebraMap K L).comp (Int.castRingHom K) = Int.castRingHom L := by ext; simp
    rw [aeval_def,eval₂_map,hc]
    exact hf
  by_contra hn
  exact ht ⟨_,(Polynomial.map_ne_zero_iff Int.cast_injective).mpr hn,he⟩

private theorem clear_eval {n : ℕ} (P Q f : R) (hQ : Q ≠ 0) (hf : f.natDegree ≤ n) :
    ι (clearCoeff n P Q f) = ι Q ^ n * atZ (ι P / ι Q) f := by
  have hn : ι Q ≠ 0 := rat_ne hQ
  have hz (a : ℤ) : ι (C a) = Int.castRingHom L a := by
    rw [show (C a : R) = (a : R) by simp,map_intCast,Int.coe_castRingHom]
  unfold clearCoeff atZ
  rw [map_sum,coe_eval₂RingHom,eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : ι Q ^ n = ι Q ^ i * ι Q ^ (n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [map_mul,hz,map_mul,map_pow,map_pow,div_pow,he]
  field_simp

private def cleared (n : ℕ) (P Q : R) (F : Polynomial R) : Polynomial R :=
  ∑ j ∈ Finset.range (F.natDegree+1), monomial j (clearCoeff n P Q (F.coeff j))

private theorem cleared_coeff (n : ℕ) (P Q : R) (F : Polynomial R) (j : ℕ) :
    (cleared n P Q F).coeff j = clearCoeff n P Q (F.coeff j) := by
  unfold cleared
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j)]
    have hz : clearCoeff n P Q 0 = 0 := by simp [clearCoeff]
    rw [hz]
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

theorem relation_after_substitution {n : ℕ} {x z : L} {F : Polynomial R}
    (hx : ∃ t, x = extendRat t) (ht : Transcendental K z) (hz : ShortFraction z n)
    (hne : F ≠ 0) (hd : F.natDegree ≤ n)
    (hc : ∀ i, (F.coeff i).natDegree ≤ n ∧ (maxCoeff1 (F.coeff i)).size ≤ n)
    (hon : F.eval₂ (eval₂RingHom (Int.castRingHom L) z) x = 0) :
    ShortRelation x (10*(n+1)^2) := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨P,Q,hQ,hp,hq,hP,hQ',rfl⟩ := hz
  let G := cleared n P Q F
  have hn : ι Q ≠ 0 := rat_ne hQ
  have he : G.map ι = C (ι Q ^ n) * F.map (atZ (ι P / ι Q)) := by
    ext j
    rw [coeff_C_mul,coeff_map,coeff_map,cleared_coeff,clear_eval P Q _ hQ (hc j).1]
  have hG : G ≠ 0 := by
    intro hg
    rw [hg,Polynomial.map_zero] at he
    exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hn))
      ((Polynomial.map_ne_zero_iff (atZ_inj ht)).mpr hne) he.symm
  have hr : aeval t G = 0 := by
    have hm : extendRat.comp (algebraMap R (FractionRing R)) = ι :=
      RingHom.ext fun p => extendRat_poly p
    apply extendRat.injective
    rw [map_zero,aeval_def,hom_eval₂,hm,eval₂_eq_eval_map,he,eval_mul,eval_map]
    exact mul_eq_zero_of_right _ hon
  refine ⟨t,G,rfl,hG,hr,?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hl : n ≤ 10*(n+1)^2 := by nlinarith only
    rw [cleared_coeff,coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j)]
    simp [clearCoeff]
  · intro j
    rw [cleared_coeff]
    obtain ⟨hdeg,hs⟩ := clearCoeff_bounds hp hq hP hQ' (hc j).2
    exact ⟨hdeg.trans (by nlinarith only),hs⟩

end Smale5.Paper
