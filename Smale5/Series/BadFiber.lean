/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.LocalStability

/-! # A proper collision expressed at the origin by finite coefficient data -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : ℕ} {F : Polynomial (Polynomial K)}

structure BadFiber (F : Polynomial (Polynomial K)) (d : ℕ) : Prop where
  monic : F.Monic
  degree : F.natDegree = d
  integral : ∀ j n, v ((F.coeff j).coeff n) ≤ 1
  traceZero : F.coeff (d-1) = 0
  bottom : ∃ j < d, v ((F.coeff j).coeff 0) = 1
  nonzero : (discrRes F d).coeff 0 ≠ 0
  bound : ∀ n : ℕ, v ((discrRes F d).coeff n) ≤ v ((discrRes F d).coeff 0)
  drop : ∃ b : ℕ, (∀ i < b, ∀ n, v (((shiftRes F d).coeff i).coeff n) < 1) ∧
    (¬ ∀ n, v (((shiftRes F d).coeff b).coeff n) < 1) ∧
    v (((shiftRes F d).coeff b).coeff 0) < 1

lemma translate_small {P : K[X]} {x : K} (hx : v x ≤ 1)
    (h : ∀ n, v (P.coeff n) < 1) : ∀ n, v ((taylor x P).coeff n) < 1 := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image (Finset.range (P.natDegree+1))
    (fun j => v (P.coeff j)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hb (j : ℕ) : v (P.coeff j) ≤ v (P.coeff i) := by
    rcases lt_or_ge P.natDegree j with hh|hh
    · rw [coeff_eq_zero_of_natDegree_lt hh,map_zero]; exact zero_le
    · exact hm j (Finset.mem_range.mpr (by omega))
  exact fun n => (translate_bound v hb hx n).trans_lt (h i)

lemma translate_small_iff {P : K[X]} {x : K} (hx : v x ≤ 1) :
    (∀ n, v ((taylor x P).coeff n) < 1) ↔ ∀ n, v (P.coeff n) < 1 := by
  refine ⟨fun h => ?_,translate_small v hx⟩
  have hh := translate_small v (show v (-x) ≤ 1 by rw [Valuation.map_neg]; exact hx) h
  rwa [taylor_taylor, neg_add_cancel,taylor_zero] at hh

theorem bad_fiber_of_drop (hf : Visible v F d) (hb : GoodBoundary v F d)
    {x : K} (hx : v x = 1) (hu : HasLowerUnit v F d x) (h : DropsAt v F d x) :
    BadFiber v (F.map (taylorAlgHom x).toRingHom) d := by
  let f := (taylorAlgHom x).toRingHom
  have he (P : K[X]) : f P = taylor x P := rfl
  change BadFiber v (F.map f) d
  refine ⟨hf.monic.map _,(hf.monic.natDegree_map f).trans hf.degree,?_,?_,?_,?_,?_,?_⟩
  · intro j n
    rw [coeff_map,he]
    exact translate_bound v (hf.integral j) hx.le n
  · rw [coeff_map,hf.traceZero,map_zero]
  · obtain ⟨i,hi,hu⟩ := hu
    exact ⟨i,hi,by rw [coeff_map,he,taylor_coeff_zero,hu]⟩
  · rw [← discrRes_map,he,taylor_coeff_zero]
    exact (hb x hx).1
  · intro n
    rw [← discrRes_map,he,taylor_coeff_zero]
    exact translate_bound v (hb x hx).2 hx.le n
  · obtain ⟨b,hlo,hunit,hzero⟩ := h
    rw [← shiftRes_map]
    refine ⟨b,?_,?_,?_⟩
    · intro i hi
      rw [coeff_map,he]
      exact translate_small v hx.le (hlo i hi)
    · rw [coeff_map,he,translate_small_iff v hx.le]
      obtain ⟨j,hj⟩ := hunit
      exact fun hall => (hall j).ne hj
    · rwa [coeff_map,he,taylor_coeff_zero]

theorem bad_fiber_exists [CharZero K] [IsAlgClosed K] (hd : 2 ≤ d) (hf : Visible v F d)
    (hw : v (d.factorial : K) = 1) (hb : GoodBoundary v F d) :
    ∃ G : Polynomial (Polynomial K), BadFiber v G d := by
  obtain ⟨G,x,hG,hB,hx,hu,h⟩ := proper_collision v hd hf hw hb
  exact ⟨_,bad_fiber_of_drop v hG hB hx hu h⟩

theorem no_bad_fiber [CharZero K] (w : Valuation K (WithZero (Multiplicative ℤ)))
    (hr : IntegralAtUnit w d) (hf : BadFiber w F d) (hs : (F.map (evalRingHom 0)).Splits) : False := by
  obtain ⟨b,hlo,hu,hz⟩ := hf.drop
  exact stability_origin w hr hf.monic hf.degree hf.integral hf.traceZero hf.bottom
    ⟨hf.nonzero,hf.bound⟩ hs hlo hu hz

end Smale5.TameBranches
