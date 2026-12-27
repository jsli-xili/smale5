/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Radical
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! # A monic separable divisor over the coefficient ring itself -/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
variable {k : Type*} [Field k] {d : ℕ}

theorem separable_part {F : Polynomial (Polynomial k)} (hf : F.Monic)
    (hd : F.natDegree = d) (hd0 : 0 < d) (hk : (d.factorial : k) ≠ 0) :
    ∃ P : Polynomial (Polynomial k), P.Monic ∧ 0 < P.natDegree ∧
      P.natDegree ≤ d ∧ P ∣ F ∧ (∃ n : ℕ, F ∣ P^n) ∧ discrRes P P.natDegree ≠ 0 := by
  let L := FractionRing k[X]
  let f := algebraMap k[X] L
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have hK : ((F.map f).natDegree.factorial : L) ≠ 0 := by
    rw [hf.natDegree_map,hd,← map_natCast f,← map_natCast C]
    exact (hi.ne (C_injective.ne hk)).trans_eq (by simp)
  obtain ⟨B,hbm,hbs,hbf,n,hn⟩ := separable_part_field (hf.map f) hK
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd L hf hbf
  rw [hbm.leadingCoeff,map_one,mul_one] at hP
  change P.map f = B at hP
  have hpm := monic_of_injective hi (hP.symm ▸ hbm : (P.map f).Monic)
  have hpf : P ∣ F := (map_dvd_map f hi hpm).mp (by rwa [hP])
  have hfp : F ∣ P^n := (map_dvd_map f hi hf).mp (by rwa [Polynomial.map_pow,hP])
  have hpd : P.natDegree ≤ d := (natDegree_le_of_dvd hpf hf.ne_zero).trans_eq hd
  have hpos : 0 < P.natDegree := by
    have h := natDegree_le_of_dvd hfp (pow_ne_zero n hpm.ne_zero)
    rw [natDegree_pow] at h
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle,mul_zero] at h
    omega
  refine ⟨P,hpm,hpos,hpd,hpf,⟨n,hfp⟩,?_⟩
  have hb : B.natDegree = P.natDegree := by rw [← hP,hpm.natDegree_map]
  have hbd := tame_derivative_degree hbm hb hpos
    (tame_cast (by rwa [hf.natDegree_map,hd] at hK : (d.factorial : L) ≠ 0) hpos hpd)
  intro he
  have hm := congrArg f he
  rw [map_zero,discrRes_map,hP,discrRes,← hbd.1,← hb] at hm
  exact resultant_ne_zero _ _ hbs hm

end Smale5.TameBranches
