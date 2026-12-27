/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.Affine
import Smale5.Paper.LinearFactor

/-! # Recovering the size of one coordinate from its defining relation

Here ℤ[T] is the coefficient ring and the outer variable denotes the
coordinate being recovered. The fraction field of ℤ[T] realizes ℚ(T).
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial IsFractionRing
private abbrev R := Polynomial ℤ
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private def incl : R →+* L :=
  (algebraMap (Polynomial K) L).comp (Polynomial.mapRingHom (Int.castRingHom K))

private theorem incl_inj : Function.Injective incl :=
  (RatFunc.algebraMap_injective K).comp (Polynomial.map_injective _ Int.cast_injective)

def extendRat : FractionRing (Polynomial ℤ) →+* RatFunc AlgebraicNumbers :=
  IsFractionRing.lift incl_inj

theorem extendRat_poly (P : R) :
    extendRat (algebraMap R (FractionRing R) P) = toRatFuncQbar P :=
  IsFractionRing.lift_algebraMap incl_inj P

/-- No bound on the rational function is part of this input. -/
def ShortRelation (x : RatFunc AlgebraicNumbers) (n : ℕ) : Prop :=
  ∃ (z : FractionRing (Polynomial ℤ)) (F : Polynomial (Polynomial ℤ)),
    x = extendRat z ∧ F ≠ 0 ∧ aeval z F = 0 ∧ F.natDegree ≤ n+1 ∧
    ∀ i, (F.coeff i).natDegree ≤ n ∧ (maxCoeff1 (F.coeff i)).size ≤ n

theorem factor_size {P Q : R} {n : ℕ} (hq : Q ≠ 0) (hd : P ∣ Q)
    (hdeg : Q.natDegree ≤ n) (hh : (maxCoeff1 Q).size ≤ n) :
    P.natDegree ≤ n ∧ (maxCoeff1 P).size ≤ 8*(n+1)^2 := by
  have hp : P ≠ 0 := by
    rintro rfl
    simp [hq] at hd
  refine ⟨(natDegree_le_of_dvd hd hq).trans hdeg,?_⟩
  have h : maxCoeff1 P ≤ (Q.natDegree+1)^2 *
      (2*Q.natDegree+2)^(2*Q.natDegree) * maxCoeff1 Q :=
    Finset.sup_le fun i _ => univariate_factor_coeff_bound hd hp hq i
  exact (Nat.size_le_size h).trans (cancel_size hdeg hh)

theorem ShortRelation.recover {x : L} {n : ℕ} (h : ShortRelation x n) :
    ShortFraction x (8*(n+1)^2) := by
  obtain ⟨z,F,rfl,hF,hz,_,hc⟩ := h
  have hle : n ≤ 8*(n+1)^2 := by nlinarith only
  have hd : (den R z : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (den R z).2
  obtain ⟨hdd,hdh⟩ := factor_size (leadingCoeff_ne_zero.mpr hF) (den_dvd_of_is_root hz)
    (hc F.natDegree).1 (hc F.natDegree).2
  have hn : (num R z).natDegree ≤ n ∧ (maxCoeff1 (num R z)).size ≤ 8*(n+1)^2 := by
    by_cases h0 : z = 0
    · rw [h0,num_zero,natDegree_zero,maxCoeff1_zero]
      exact ⟨Nat.zero_le _,by simp⟩
    exact factor_size (coeff_natTrailingDegree_ne_zero.mpr hF) (num_dvd_trailing h0 hz)
      (hc F.natTrailingDegree).1 (hc F.natTrailingDegree).2
  refine ⟨num R z,den R z,hd,hn.1.trans hle,hdd.trans hle,hn.2,hdh,?_⟩
  have he := congrArg extendRat (mk'_num_den' R z)
  rw [map_div₀,extendRat_poly,extendRat_poly] at he
  exact he.symm

theorem ShortFraction.relation {x : L} {n : ℕ} (h : ShortFraction x n) :
    ShortRelation x n := by
  obtain ⟨P,Q,hQ,hp,hq,hP',hQ',rfl⟩ := h
  let i := algebraMap R (FractionRing R)
  have hd : i Q ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective R (FractionRing R))).mpr hQ
  let F : Polynomial R := C Q * X - C P
  have coeff (k : ℕ) : F.coeff k =
      (if k = 1 then Q else 0) - (if k = 0 then P else 0) := by
    rw [show F = C Q * X - C P from rfl,coeff_sub,coeff_C_mul_X,coeff_C]
  have h1 : F.coeff 1 = Q := by simp [coeff]
  refine ⟨i P / i Q,F,?_,?_,?_,?_,?_⟩
  · rw [map_div₀,extendRat_poly,extendRat_poly]
  · intro h0
    exact hQ (by rw [← h1,h0,coeff_zero])
  · simp only [F,map_sub,map_mul,aeval_C,aeval_X]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ hd)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    simp [coeff,show k ≠ 1 by omega,show k ≠ 0 by omega]
  · intro k
    by_cases h : k = 1
    · subst k
      rw [h1]
      exact ⟨hq,hQ'⟩
    by_cases h' : k = 0
    · subst k
      simpa [coeff,maxCoeff1_neg,natDegree_neg] using And.intro hp hP'
    simp [coeff,h,h',maxCoeff1_zero]

end Smale5.Paper
