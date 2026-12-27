/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Center
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! # Visible coefficients survive centering the squarefree support -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] {F P : Polynomial (Polynomial k)} {d N : ℕ}

theorem centered_parameter (hp : P.Monic) (hd : 0 < P.natDegree)
    (hk : (P.natDegree : k) ≠ 0) : ∃ s, (taylor s P).coeff (P.natDegree-1) = 0 := by
  refine ⟨C (P.natDegree : k)⁻¹ * (-P.coeff (P.natDegree-1)), ?_⟩
  rw [shift_trace hp rfl hd,← mul_assoc,← map_natCast C,← map_mul,
      mul_inv_cancel₀ hk,map_one,one_mul,neg_add_cancel]

theorem shifted_divisor (s : k[X]) (hd : F ∣ P^N) : taylor s F ∣ (taylor s P)^N := by
  obtain ⟨g,hg⟩ := hd
  refine ⟨taylor s g,?_⟩
  rw [← taylor_pow,hg,taylor_mul]

theorem monic_pure_of_dvd {R : Type*} [CommRing R] [IsDomain R] {G : R[X]}
    (hm : G.Monic) (hd : G ∣ X^N) : G = X^G.natDegree := by
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow (prime_X (R := R)) N).mp hd
  have he := eq_of_monic_of_associated hm (monic_X_pow j) hj
  rw [he,natDegree_X_pow]

theorem nonpure_shift {f : k[X]} (hm : f.Monic) (hd : f.natDegree = d)
    (ht : f.coeff (d-1) = 0) (hk : (d : k) ≠ 0) (hb : ∃ i < d, f.coeff i ≠ 0)
    (x : k) (hdiv : taylor x f ∣ X^N) : False := by
  obtain ⟨i,hi,hb⟩ := hb
  have he := monic_pure_of_dvd (shift_monic hm x) hdiv
  rw [natDegree_taylor,hd] at he
  have hc := congrArg (fun p : k[X] => p.coeff (d-1)) he
  rw [shift_trace hm hd (by omega),ht,add_zero,coeff_X_pow,
    ite_eq_right (by omega)] at hc
  rw [(mul_eq_zero.mp hc).resolve_left hk, taylor_zero] at he
  exact hb (by rw [he,coeff_X_pow,ite_eq_right (by omega)])

theorem bottom_survives (hf : F.Monic) (hd : F.natDegree = d)
    (ht : F.coeff (d-1) = 0) (hk : (d : k) ≠ 0)
    (hb : ∃ i < d, (F.coeff i).coeff 0 ≠ 0)
    (hp : P.Monic) (hv : F ∣ P^N) (s : k[X]) :
    ∃ j < P.natDegree, ((taylor s P).coeff j).coeff 0 ≠ 0 := by
  let f := evalRingHom (0 : k)
  have he (Q : k[X]) : f Q = Q.coeff 0 := (coeff_zero_eq_eval_zero Q).symm
  by_contra! hz
  have hpoly : (taylor s P).map f = X^P.natDegree := by
    ext i
    rw [coeff_map,coeff_X_pow]
    rcases lt_trichotomy i P.natDegree with h | rfl | h
    · rw [he,hz i h,ite_eq_right (by omega)]
    · rw [coeff_taylor_natDegree,hp.leadingCoeff,map_one,ite_eq_left rfl]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor] : (taylor s P).natDegree < i),
        map_zero,ite_eq_right (by omega)]
  have h := map_dvd f (shifted_divisor s hv)
  rw [Polynomial.map_pow,hpoly,← pow_mul,map_taylor] at h
  apply nonpure_shift (hf.map f) ((hf.natDegree_map f).trans hd) _ hk _ (f s) h
  · rw [coeff_map,ht,map_zero]
  · simpa only [coeff_map,he] using hb

theorem divisor_constant [IsAlgClosed k] (hf : F.Monic)
    {p : k[X]} (hp : p.map C ≠ 0) (h : F ∣ p.map C) : F ∈ lifts C := by
  have hs := IsAlgClosed.splits p
  apply ((hs.map C).of_dvd hp h).mem_lift_of_roots_mem_range hf
  intro x hx
  have hh := Multiset.mem_of_le (roots.le_of_dvd hp h) hx
  rw [← roots_map_of_injective_of_card_eq_natDegree C_injective hs.natDegree_eq_card_roots.symm] at hh
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hh
  exact ⟨z,hz⟩

end Smale5.TameBranches
