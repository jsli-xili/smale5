/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.EulerFilter
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The loss in extracting a coefficient is polynomial in the degree -/
set_option autoImplicit false
namespace Smale5.WildBranches
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d p : ℕ}

lemma nat_size (j : ℕ) : v (j : K) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

lemma int_size (j : ℤ) : v (j : K) ≤ 1 := by
  rcases j with n|n
  · simpa using nat_size v n
  · rw [Int.cast_negSucc,Valuation.map_neg]
    exact nat_size v (n+1)

lemma coprime_unit {q : ℕ} (h : Nat.Coprime p q) (hp : v (p : K) < 1) :
    v (q : K) = 1 := by
  refine (nat_size v _).antisymm (le_of_not_gt fun hq => ?_)
  obtain ⟨a,b,he⟩ := Nat.isCoprime_iff_coprime.mpr h
  have he' := congrArg (Int.castRingHom K) he
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at he'
  have hl : v ((a : K)*p) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (int_size v a) zero_le).trans_eq
      (one_mul _)) hp
  have hr : v ((b : K)*q) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (int_size v b) zero_le).trans_eq
      (one_mul _)) hq
  have hh := lt_of_le_of_lt (v.map_add _ _) (max_lt hl hr)
  rw [he',map_one] at hh
  exact lt_irrefl _ hh

theorem factorial_floor (hp : p.Prime) (hpv : v (p : K) < 1) (hpd : p ≤ d) (m : ℕ) :
    v (d.factorial : K)^m ≤ v (m.factorial : K) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let t := padicValNat p m.factorial
  have hdiv : p^t ∣ m.factorial :=
    (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero m)).mpr le_rfl
  obtain ⟨q,hq⟩ := hdiv
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) (Nat.factorial_ne_zero m)
    change p ^ (t+1) ∣ _
    rw [hq,pow_succ]
    exact mul_dvd_mul (dvd_refl _) h)
  have hfd : v (d.factorial : K) ≤ v (p : K) := by
    obtain ⟨l,hl⟩ := Nat.dvd_factorial hp.pos hpd
    rw [hl,Nat.cast_mul,map_mul]
    exact (mul_le_mul_of_nonneg_left (nat_size v l) zero_le).trans_eq (mul_one _)
  have hqv : v (m.factorial : K) = v (p : K)^t := by
    conv_lhs => rw [hq,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,coprime_unit v hcop hpv,mul_one]
  rw [hqv]
  exact (pow_le_pow_left' hfd m).trans
    (pow_le_pow_of_le_one zero_le hpv.le (padicValNat_factorial_le p m))

theorem diagonal_floor (hp : p.Prime) (hpv : v (p : K) < 1) (hpd : p ≤ d) (n : ℕ) :
    v (d.factorial : K)^(d*d*n) ≤ v (diagonal d n : K) := by
  refine (pow_le_pow_of_le_one zero_le (nat_size v d.factorial) (cost_bound d n)).trans ?_
  rw [diagonal,cost,Nat.cast_prod,map_prod,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => factorial_floor v hp hpv hpd _)

end Smale5.WildBranches
