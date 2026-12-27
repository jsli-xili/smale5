/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.CenteredSupport
import Smale5.Series.Tame.Radical

/-! # Descending constant rows from the centered divisor -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] [IsAlgClosed k]
    {F P : Polynomial (Polynomial k)} {d N : ℕ}

omit [IsAlgClosed k] in
theorem constant_rows_lift (hc : ∀ i j : ℕ, 0 < j → (P.coeff i).coeff j = 0) :
    P ∈ lifts C := by
  apply (lifts_iff_coeff_lifts P).mpr
  intro i
  refine ⟨(P.coeff i).coeff 0,?_⟩
  ext j
  rw [coeff_C]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [ite_eq_right hj.ne',hc i j hj]

theorem descend_constant (hf : F.Monic) (hd : F.natDegree = d) (hd0 : 0 < d)
    (ht : F.coeff (d-1) = 0) (hk : (d : k) ≠ 0) (hp : P.Monic)
    (hv : F ∣ P^N) (s : k[X]) (hc : taylor s P ∈ lifts C) :
    F ∈ lifts C := by
  obtain ⟨p,hp'⟩ := (mem_lifts _).mp hc
  have he : (p^N).map C = (taylor s P)^N := by rw [Polynomial.map_pow,hp']
  have hn : (p^N).map C ≠ 0 := he.trans_ne (pow_ne_zero _ (shift_monic hp s).ne_zero)
  have hl := divisor_constant (shift_monic hf s) hn (he.symm ▸ shifted_divisor s hv)
  obtain ⟨f,hf'⟩ := (mem_lifts _).mp hl
  have hh := congrArg (fun Q : Polynomial (Polynomial k) => Q.coeff (d-1)) hf'
  rw [coeff_map,shift_trace hf hd hd0,ht,add_zero] at hh
  have hs : C ((d : k)⁻¹ * f.coeff (d-1)) = s := by
    rw [map_mul,hh,← mul_assoc,← map_natCast C,← map_mul,inv_mul_cancel₀ hk,map_one,one_mul]
  apply (mem_lifts _).mpr
  refine ⟨taylor (-((d : k)⁻¹ * f.coeff (d-1))) f,?_⟩
  rw [map_taylor,hf',map_neg,hs,taylor_taylor,neg_add_cancel,taylor_zero]

theorem only_zero_root {p : k[X]} (hp : p ≠ 0)
    (h : ∀ x : k, x ≠ 0 → p.eval x ≠ 0) :
    p = C p.leadingCoeff * X^p.natDegree := by
  have hs := IsAlgClosed.splits p
  have he : p.roots.map (fun x => X - C x) =
      p.roots.map (fun _ => (X : k[X])) := by
    apply Multiset.map_congr rfl
    intro x hx
    have hz : x = 0 := by
      by_contra hn
      exact h x hn ((mem_roots hp).mp hx)
    simp [hz]
  exact hs.eq_prod_roots.trans (by rw [he,Multiset.map_const',Multiset.prod_replicate,
    hs.natDegree_eq_card_roots])

omit [IsAlgClosed k] in
theorem nonconstant_of_visible {i j : ℕ} (hj : 0 < j)
    (hn : (F.coeff i).coeff j ≠ 0) : F ∉ lifts C := by
  intro hl
  obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp hl i
  apply hn
  rw [← hx,coeff_C,ite_eq_right hj.ne']

end Smale5.TameBranches
