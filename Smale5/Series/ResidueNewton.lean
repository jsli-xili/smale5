/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.SpecializationCluster
import Smale5.Series.UnitNewtonPolygon
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Newton face at the second residue

For a polynomial G(T,Y) of degree d in Y, the coefficient of Y^j after
substitution T = S^b and Y = S^a Z is divided by S^((d-j)a).
The support condition is used before cancelling powers. At S = 0 only
terms on the chosen face survive.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5
namespace ResidueNewton
open Polynomial
variable {κ A B : Type*} [Field κ] [CommRing A] [CommRing B]

def OnFace (G : Polynomial (Polynomial κ)) (d a b : ℕ) : Prop :=
  0 < b ∧
  (∀ j < d, ∀ k, b * k < (d - j) * a → (G.coeff j).coeff k = 0) ∧
  ∃ j < d, ∃ k, b * k = (d - j) * a ∧ (G.coeff j).coeff k ≠ 0

def scaledCoeff (f : κ →+* A) (s : A) (p : κ[X]) (b l : ℕ) : A :=
  ∑ k ∈ Finset.range (p.natDegree + 1), f (p.coeff k) * s ^ (b*k-l)

def scaled (f : κ →+* A) (s : A) (G : Polynomial (Polynomial κ)) (d a b : ℕ) : A[X] :=
  ∑ j ∈ Finset.range (d + 1), monomial j (scaledCoeff f s (G.coeff j) b ((d-j)*a))

lemma scaled_coeff (f : κ →+* A) (s : A) (G : Polynomial (Polynomial κ))
    (d a b j : ℕ) :
    (scaled f s G d a b).coeff j =
    if j ≤ d then scaledCoeff f s (G.coeff j) b ((d-j)*a) else 0 := by
  simp only [scaled, finsetSum_coeff, coeff_monomial]
  by_cases hj : j ≤ d
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi
    have := Finset.mem_range.mp hi
    simp [show i ≠ j by omega]

lemma scaled_monic_degree [Nontrivial A] (f : κ →+* A) (s : A)
    {G : Polynomial (Polynomial κ)} {d : ℕ} (hG : G.Monic) (hd : G.natDegree = d)
    (a b : ℕ) :
    (scaled f s G d a b).Monic ∧ (scaled f s G d a b).natDegree = d := by
  have htop : G.coeff d = 1 := hd ▸ hG.coeff_natDegree
  have htop' : (scaled f s G d a b).coeff d = 1 := by
    rw [scaled_coeff, ite_eq_left le_rfl, htop]
    simp [scaledCoeff]
  have hle : (scaled f s G d a b).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [scaled_coeff, ite_eq_right (not_le.mpr hj)]
  have heq := natDegree_eq_of_le_of_coeff_ne_zero hle (htop' ▸ one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, heq, htop'], heq⟩

lemma scaled_map (f : κ →+* A) (s : A) (g : A →+* B)
    (G : Polynomial (Polynomial κ)) (d a b : ℕ) :
    (scaled f s G d a b).map g = scaled (g.comp f) (g s) G d a b := by
  apply Polynomial.ext
  intro j
  rw [coeff_map, scaled_coeff, scaled_coeff]
  split <;> simp [scaledCoeff, map_sum]

lemma scaledCoeff_cancel (f : κ →+* A) (s : A) (p : κ[X]) {b l : ℕ}
    (h : ∀ k, b*k < l → p.coeff k = 0) :
    scaledCoeff f s p b l * s ^ l = p.eval₂ f (s ^ b) := by
  rw [scaledCoeff, Finset.sum_mul, eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_or_ge (b*k) l with hk | hk
  · simp [h k hk]
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk, pow_mul]

lemma scaled_eval (f : κ →+* A) (s z : A)
    {G : Polynomial (Polynomial κ)} {d a b : ℕ}
    (hd : G.natDegree = d) (hf : OnFace G d a b) :
    (scaled f s G d a b).eval z * s ^ (d*a) =
      G.eval₂ (eval₂RingHom f (s ^ b)) (z * s ^ a) := by
  have hle : (scaled f s G d a b).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [scaled_coeff, ite_eq_right (not_le.mpr hj)]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hle), Finset.sum_mul,
    eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd.le)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hbelow : ∀ k, b*k < (d-j)*a → (G.coeff j).coeff k = 0 := by
    rcases lt_or_eq_of_le hj' with hl | rfl
    · exact hf.2.1 j hl
    · simp
  rw [scaled_coeff, ite_eq_left hj', coe_eval₂RingHom,
    ← scaledCoeff_cancel f s (G.coeff j) hbelow, mul_pow, ← pow_mul]
  have hadd : d*a = (d-j)*a + a*j := by
    rw [mul_comm a j, ← add_mul, Nat.sub_add_cancel hj']
  rw [hadd, pow_add]
  ring

lemma face_not_pure {G : Polynomial (Polynomial κ)} {d a b : ℕ}
    (hf : OnFace G d a b) :
    scaled (RingHom.id κ) 0 G d a b ≠ X ^ d := by
  obtain ⟨hb, hbelow, j, hj, k, heq, hne⟩ := hf
  intro hpure
  have he := congrArg (fun p : κ[X] => p.coeff j) hpure
  change (scaled (RingHom.id κ) 0 G d a b).coeff j = (X ^ d : κ[X]).coeff j at he
  rw [scaled_coeff, ite_eq_left hj.le, coeff_X_pow] at he
  have hk : k ∈ Finset.range ((G.coeff j).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hne))
  rw [scaledCoeff, Finset.sum_eq_single_of_mem k hk] at he
  · simp [heq, hj.ne] at he
    exact hne he
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with hi | hi
    · have hlt : b*i < (d-j)*a := heq ▸ Nat.mul_lt_mul_of_pos_left hi hb
      simp [hbelow j hj i hlt]
    · have hlt : (d-j)*a < b*i := heq ▸ Nat.mul_lt_mul_of_pos_left hi hb
      simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']

end ResidueNewton
end Smale5
