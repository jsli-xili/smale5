/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Detecting variation of separated roots at a finite order

The roots here are finite jets in the ramified parameter. No separability
or distinctness of the entire list is required. The order of differentiation
is allowed to be a multiple of the residue characteristic.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.SeparatedJets
open Polynomial
variable {k : Type*} [Field k] {d B : ℕ}

def product (r : Fin d → k[X]) : Polynomial (Polynomial k) :=
  ∏ i, (X - C (r i))

lemma trace_eq (r : Fin d → k[X]) (hd : 0 < d) :
    (product r).coeff (d-1) = -∑ i, r i := by
  simpa [product] using prod_X_sub_C_coeff_card_pred Finset.univ r (by simpa using hd)

private lemma zero_of_common (r : Fin d → k[X]) (h : (d : k) ≠ 0)
    (ht : ∑ i, r i = 0) (n : ℕ) (i : Fin d)
    (hc : ∀ j, (r j).coeff n = (r i).coeff n) : (r i).coeff n = 0 := by
  have he := congrArg (fun p : k[X] => p.coeff n) ht
  simp only [finsetSum_coeff, coeff_zero] at he
  have heq : ∑ j, (r j).coeff n = ∑ _j : Fin d, (r i).coeff n :=
    Finset.sum_congr rfl (fun j _ => hc j)
  rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left h

private lemma separated (r : Fin d → k[X]) (h : (d : k) ≠ 0)
    (ht : ∑ i, r i = 0) (hb : ∃ j < d, ((product r).coeff j).coeff 0 ≠ 0) :
    ∃ i j, (r i).coeff 0 ≠ (r j).coeff 0 := by
  by_contra! hsame
  have hz (i : Fin d) : (r i).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact zero_of_common r h ht 0 i (fun j => hsame j i)
  have he : (product r).map (evalRingHom 0) = X^d := by
    simp [product, Polynomial.map_prod, hz]
  obtain ⟨j,hj,hne⟩ := hb
  apply hne
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom 0 ((product r).coeff j) = 0
  rw [← coeff_map, he, coeff_X_pow]
  simp [hj.ne]

theorem varying_pair (r : Fin d → k[X]) (h : (d : k) ≠ 0)
    (hdeg : ∀ i, (r i).natDegree ≤ B) (ht : ∑ i, r i = 0)
    (hb : ∃ j < d, ((product r).coeff j).coeff 0 ≠ 0)
    (hu : ∃ j n, 0 < n ∧ ((product r).coeff j).coeff n ≠ 0) :
    ∃ i j, (r i - r j).coeff 0 ≠ 0 ∧
      ∃ m, 0 < m ∧ m ≤ B ∧ (r i - r j).coeff m ≠ 0 := by
  obtain ⟨a,b,hab⟩ := separated r h ht hb
  by_contra! hbad
  have hsame (n : ℕ) (hn : 0 < n) (i j : Fin d)
      (hij : (r i).coeff 0 ≠ (r j).coeff 0) : (r i).coeff n = (r j).coeff n := by
    by_cases hle : n ≤ B
    · have he := hbad i j (by rw [coeff_sub]; exact sub_ne_zero.mpr hij) n hn hle
      rwa [coeff_sub, sub_eq_zero] at he
    · rw [coeff_eq_zero_of_natDegree_lt ((hdeg i).trans_lt (by omega : B < n)),
        coeff_eq_zero_of_natDegree_lt ((hdeg j).trans_lt (by omega : B < n))]
  have hc (i : Fin d) : r i = C ((r i).coeff 0) := by
    ext n
    rw [coeff_C]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right hn]
    have hn' := Nat.pos_of_ne_zero hn
    have ha (j : Fin d) : (r j).coeff n = (r a).coeff n := by
      by_cases hj : (r j).coeff 0 = (r a).coeff 0
      · exact (hsame n hn' j b (hj ▸ hab)).trans (hsame n hn' a b hab).symm
      exact hsame n hn' j a hj
    exact (ha i).trans (zero_of_common r h ht n a ha)
  let p : k[X] := ∏ i, (X - C ((r i).coeff 0))
  have he : product r = p.map C := by
    unfold product p
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [Polynomial.map_sub, map_X, map_C, ← hc i]
  obtain ⟨j,n,hn,hne⟩ := hu
  apply hne
  rw [he, coeff_map, coeff_C, ite_eq_right hn.ne']

/-- For the detected order the logarithmic Hasse derivative cannot agree
with a constant even to order m. This remains informative in characteristic p. -/
theorem hasse_witness {p : k[X]} {m : ℕ} (hm : 0 < m)
    (h0 : p.coeff 0 ≠ 0) (hp : p.coeff m ≠ 0) (c : k) :
    ∃ n ≤ m, (hasseDeriv m p * X^m).coeff n ≠ (C c * p).coeff n := by
  by_cases hc : c = 0
  · refine ⟨m,le_rfl,?_⟩
    simp [coeff_mul_X_pow', hasseDeriv_coeff, hc, hp]
  · refine ⟨0,hm.le,?_⟩
    simp [hm.ne, coeff_C_mul, hc, h0, zero_eq_mul]

end Smale5.SeparatedJets
