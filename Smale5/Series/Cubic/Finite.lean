/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Cubic.Local

/-!
# Excluding a small strictly dominant cubic discriminant on a closed disk

Choose a unit zero x of P, then scale P and Q by s² and s³ where s³ = Q(x).
A simultaneous contraction around x makes one reduction nonconstant but
keeps the reduced discriminant a nonzero constant. Cubic rigidity rules this out.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.CubicDisk
open Polynomial
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {P Q : K[X]}

def Peak (D : K[X]) (n : ℕ) : Prop :=
  0 < v (D.coeff n) ∧ v (D.coeff n) < 1 ∧ ∀ i, i ≠ n → v (D.coeff i) < v (D.coeff n)

private lemma sum_lt (s : Finset ℕ) (f : ℕ → K) {B : Γ} (hB : 0 < B)
    (hf : ∀ i ∈ s, v (f i) < B) : v (∑ i ∈ s, f i) < B := by
  induction s using Finset.induction_on with
  | empty => simp [hB]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma peak_eval {D : K[X]} {n : ℕ} (h : Peak v D n) {x : K} (hx : v x = 1) :
    v (D.eval x) = v (D.coeff n) := by
  have hn : D.coeff n ≠ 0 := v.ne_zero_iff.mp h.1.ne'
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hn))
  rw [eval_eq_sum_range, ← Finset.sum_erase_add _ _ hm]
  have he : v (D.coeff n * x^n) = v (D.coeff n) := by rw [map_mul, map_pow, hx, one_pow, mul_one]
  refine ((v.map_add_eq_of_lt_right ?_).trans he)
  rw [he]
  refine sum_lt v _ _ h.1 fun i hi => ?_
  rw [map_mul, map_pow, hx, one_pow, mul_one]
  exact h.2.2 i (Finset.mem_erase.mp hi).1

lemma peak_translate {D : K[X]} {n : ℕ} (h : Peak v D n) {x : K} (hx : v x = 1) (j : ℕ) :
    v ((D.comp (C x + X)).coeff j) ≤ v (D.coeff n) := by
  have hb : ∀ i, v ((C x + X).coeff i) ≤ 1 := by
    intro i
    rw [coeff_add, coeff_C, coeff_X]
    split_ifs <;> simp_all only [zero_add, add_zero, hx, map_zero, map_one, zero_le, le_refl] <;> omega
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  refine val_finset_sum_le v _ _ fun i _ => ?_
  rw [coeff_C_mul, map_mul]
  have hi : v (D.coeff i) ≤ v (D.coeff n) := by
    rcases eq_or_ne i n with rfl | hn
    · exact le_rfl
    · exact (h.2.2 i hn).le
  exact (mul_le_mul' hi (val_poly_pow_le_one v hb i j)).trans_eq (mul_one _)

def zoom (p : K[X]) (x s : K) (m : ℕ) : K[X] :=
  C (s⁻¹ ^ m) * p.comp (C x + X)

lemma zoom_eval (p : K[X]) (x s : K) (m : ℕ) (y : K) :
    (zoom p x s m).eval y = s⁻¹ ^ m * p.eval (x+y) := by simp [zoom]

lemma zoom_disc (p q : K[X]) (x s : K) :
    disc (zoom p x s 2) (zoom q x s 3) = zoom (disc p q) x s 6 := by
  simp only [disc, zoom, add_comp, C_mul_comp, pow_comp, map_pow]
  ring

lemma scale_disc (p q : K[X]) (z : K) :
    disc (polyScaleX z p) (polyScaleX z q) = polyScaleX z (disc p q) := by
  simp only [disc, map_add, map_mul, map_pow, map_ofNat]

theorem no_peak_closed [IsAlgClosed K] (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hp : Bounded v P) (hu : HasUnit v P) (hp0 : v (P.eval 0) = 1)
    {n : ℕ} (h : Peak v (disc P Q) n) : False := by
  obtain ⟨x, hpx, hx⟩ := disk_root_unit v hp hu hp0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (Q.eval x) (show 0 < 3 by decide)
  have he : v s ^ 6 = v ((disc P Q).coeff n) := by
    rw [← peak_eval v h hx, disc_eval, hpx, ← hs, zero_pow (by decide : 3 ≠ 0),
      mul_zero, zero_add, show (27 : K) = 3^3 by norm_num, map_mul,
      map_pow, h3, one_pow, one_mul, ← pow_mul, map_pow]
  have hsn : s ≠ 0 := by
    intro hz
    have := h.1
    rw [← he, hz, map_zero, zero_pow (by decide : 6 ≠ 0)] at this
    exact lt_irrefl _ this
  have hsmall : v s < 1 := by
    by_contra! hle
    exact (one_le_pow₀ hle (n := 6)).not_gt (he.trans_lt h.2.1)
  have hsinv : 1 < v s⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hsn)) |>.mpr hsmall
  let p := zoom P x s 2
  let q := zoom Q x s 3
  have h0p : p.eval 0 = 0 := by rw [show p = zoom P x s 2 from rfl, zoom_eval, add_zero, hpx, mul_zero]
  have h0q : q.eval 0 = 1 := by
    unfold q
    rw [zoom_eval, add_zero, ← hs, ← mul_pow, inv_mul_cancel₀ hsn, one_pow]
  have hlarge : 1 < v (p.eval (-x)) := by
    unfold p
    rw [zoom_eval, add_neg_cancel, map_mul, map_pow, hp0, mul_one]
    exact one_lt_pow₀ hsinv (by decide : 2 ≠ 0)
  let F : Bool → K[X] := fun j => if j then p else q
  have h0 : ∀ j, v ((F j).coeff 0) ≤ 1 := by
    intro j
    rw [coeff_zero_eq_eval_zero]
    cases j <;> simp [F, h0p, h0q]
  have hb : ∃ j i, 1 < v ((F j).coeff i) := by
    by_contra! hn
    exact hlarge.not_ge (eval_le v (P := p) (hn true) (by rw [Valuation.map_neg, hx]))
  obtain ⟨z, hz, _, hbd, j, hj⟩ := simultaneous_scale v F h0 hb
  have hpu : HasUnit v (polyScaleX z p) ∨ HasUnit v (polyScaleX z q) := by
    cases j
    · exact Or.inr hj
    · exact Or.inl hj
  refine no_reduced_constant v h2 h3 (P := polyScaleX z p) (Q := polyScaleX z q)
    (hbd true) (hbd false) ?_ ?_ ?_ hpu
  · rw [← coeff_zero_eq_eval_zero, polyScaleX_coeff, pow_zero, one_mul, coeff_zero_eq_eval_zero, h0p]
  · rw [← coeff_zero_eq_eval_zero, polyScaleX_coeff, pow_zero, one_mul, coeff_zero_eq_eval_zero, h0q]
  · intro i hi
    have hnorm : v ((disc p q).coeff i) ≤ 1 := by
      unfold p q
      rw [zoom_disc, zoom, coeff_C_mul, map_mul, map_pow, map_inv₀, inv_pow]
      refine (mul_le_mul_of_nonneg_left (peak_translate v h hx i) zero_le).trans ?_
      rw [← he, inv_mul_cancel₀ (pow_ne_zero _ (v.ne_zero_iff.mpr hsn))]
    rw [scale_disc, polyScaleX_coeff, map_mul, map_pow]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hnorm zero_le).trans_eq (mul_one _))
      (pow_lt_one₀ zero_le hz hi.ne')

end Smale5.CubicDisk
