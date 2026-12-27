/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.MonomialRows
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Monomial-resultant rigidity in all tame degrees

If a depressed monic polynomial over k[T] has a visible lower term at
T = 0 and a nonzero monomial resultant, all rows are constant. Repeated
contraction in the parameter removes the positive characteristic ambiguity.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] {d n p : ℕ} {u : k}

lemma contract_monomial {D : k[X]} (hp : 0 < p) (hu : u ≠ 0)
    (h : expand k p D = C u * X^n) : D = C u * X^(n/p) := by
  have hd : p ∣ n := by
    by_contra hn
    have hc := congrArg (fun P : k[X] => P.coeff n) h
    rw [coeff_expand hp,ite_eq_right hn,coeff_C_mul_X_pow,ite_eq_left rfl] at hc
    exact hu hc.symm
  apply expand_injective (R := k) hp
  rw [h,map_mul,map_pow,expand_C,expand_X,← pow_mul,Nat.mul_div_cancel' hd]

variable [IsAlgClosed k] {F : Polynomial (Polynomial k)}

theorem monomial_rows_constant (hf : F.Monic) (hd : F.natDegree = d)
    (ht : F.coeff (d-1) = 0) (hb : ∃ j < d, (F.coeff j).coeff 0 ≠ 0)
    (hk : (d.factorial : k) ≠ 0) (hu : u ≠ 0) (hΔ : discrRes F d = C u * X^n)
    (j m : ℕ) (hm : 0 < m) : (F.coeff j).coeff m = 0 := by
  induction m using Nat.strong_induction_on generalizing F n with
  | h m ih =>
    by_contra hn
    have hc := row_cast_zero hf hd ht hb hk hu hΔ j m hn
    let p := ringChar k
    have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp hc
    have hp : p ≠ 0 := by
      intro he
      rw [he,zero_dvd_iff] at hdvd
      exact hm.ne' hdvd
    have hpos := Nat.pos_of_ne_zero hp
    have hprime := CharP.char_prime_of_ne_zero k hp
    let E := (expand k p).toRingHom
    have hi : Function.Injective E := expand_injective hpos
    have hLift : F ∈ Polynomial.lifts E := by
      rw [lifts_iff_coeff_lifts]
      intro l
      exact ⟨contract p (F.coeff l), expand_contract p
        (row_derivative_zero hf hd ht hb hk hu hΔ l) hp⟩
    obtain ⟨P,hP⟩ := (mem_lifts F).mp hLift
    have he (l : ℕ) : expand k p (P.coeff l) = F.coeff l := by
      rw [← hP,coeff_map]; rfl
    have hpmon := monic_of_injective hi (hP.symm ▸ hf : (P.map E).Monic)
    have hpd : P.natDegree = d := by rw [← hpmon.natDegree_map E,hP,hd]
    have hpt : P.coeff (d-1) = 0 := by
      apply hi
      rw [map_zero]
      exact (he _).trans ht
    have hpb : ∃ l < d, (P.coeff l).coeff 0 ≠ 0 := by
      obtain ⟨l,hl,hl'⟩ := hb
      refine ⟨l,hl,?_⟩
      rw [← he l,coeff_expand hpos,ite_eq_left (dvd_zero p),Nat.zero_div] at hl'
      exact hl'
    have hpm : discrRes P d = C u * X^(n/p) := by
      apply contract_monomial hpos hu
      change E (discrRes P d) = _
      rw [discrRes_map,hP,hΔ]
    have hl := Nat.div_lt_self hm hprime.one_lt
    have hm' : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hpos
    have hz := ih (m/p) hl hpmon hpd hpt hpb hpm hm'
    rw [← he j,coeff_expand hpos,ite_eq_left hdvd] at hn
    exact hn hz

end Smale5.TameBranches
