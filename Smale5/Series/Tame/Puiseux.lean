/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Normalize
import Smale5.Series.Tame.Center
import Smale5.Series.Tame.Preparation

/-!
# A tame Puiseux root over an algebraically closed coefficient field

No hypothesis on the discriminant or distinctness of the roots is used.
The ramification index stays nonzero in the coefficient field.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.TameBranches
open Polynomial
open scoped PowerSeries
variable {k : Type*} [Field k] {d : ℕ} {f g : Polynomial (PowerSeries k)}

def HasTameRoot (f : Polynomial (PowerSeries k)) : Prop :=
  ∃ e : ℕ, ∃ he : e ≠ 0, (e : k) ≠ 0 ∧ ∃ x, (f.map (ram k he)).eval x = 0

lemma HasTameRoot.of_taylor (s : PowerSeries k) (h : HasTameRoot (taylor s f)) :
    HasTameRoot f := by
  obtain ⟨e,he,hk,x,hx⟩ := h
  rw [map_taylor,taylor_eval] at hx
  exact ⟨e,he,hk,_,hx⟩

lemma HasTameRoot.of_factor (hd : g ∣ f) (h : HasTameRoot g) : HasTameRoot f := by
  obtain ⟨w,rfl⟩ := hd
  obtain ⟨e,he,hk,x,hx⟩ := h
  exact ⟨e,he,hk,x,by rw [Polynomial.map_mul,eval_mul,hx,zero_mul]⟩

lemma HasTameRoot.of_scale {b : ℕ} {hb : b ≠ 0} (hk : (b : k) ≠ 0)
    {p q : Polynomial (PowerSeries k)}
    (h : (f.map (ram k hb)).comp p = q*g) (hg : HasTameRoot g) : HasTameRoot f := by
  obtain ⟨e,he,hke,x,hx⟩ := hg
  refine ⟨e*b,mul_ne_zero he hb,by rw [Nat.cast_mul]; exact mul_ne_zero hke hk,
    (p.map (ram k he)).eval x, ?_⟩
  rw [ram_mul he hb,← Polynomial.map_map,← eval_comp,← Polynomial.map_comp,h,
    Polynomial.map_mul,eval_mul,hx,mul_zero]

lemma tame_cast (h : (d.factorial : k) ≠ 0) {i : ℕ} (hi : 0 < i) (hle : i ≤ d) :
    (i : k) ≠ 0 := by
  obtain ⟨a,ha⟩ := Nat.dvd_factorial hi hle
  intro hz
  rw [ha,Nat.cast_mul,hz,zero_mul] at h
  exact h rfl

lemma tame_lower (h : (d.factorial : k) ≠ 0) {i : ℕ} (hle : i ≤ d) :
    (i.factorial : k) ≠ 0 := by
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial hle
  intro hz
  rw [ha,Nat.cast_mul,hz,zero_mul] at h
  exact h rfl

variable [IsAlgClosed k]

theorem root_after_ramification (hf : f.Monic) (hfd : f.natDegree = d)
    (hd : 0 < d) (hk : (d.factorial : k) ≠ 0) : HasTameRoot f := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    have hd' := tame_cast hk hd le_rfl
    obtain ⟨s,hs⟩ := center hf hfd hd hd'
    apply HasTameRoot.of_taylor s
    by_cases h0 : (taylor s f).coeff 0 = 0
    · refine ⟨1,one_ne_zero,by simp,0,?_⟩
      rw [← coeff_zero_eq_eval_zero,coeff_map,h0,map_zero]
    obtain ⟨a,g,hg,hgd,hgt,hgu,he⟩ := normalize (shift_monic hf s)
      ((natDegree_taylor _ _).trans hfd) hd hs h0
    apply HasTameRoot.of_scale hk he
    obtain ⟨x,hx,hb⟩ := shift_proper (hg.map PowerSeries.constantCoeff)
      ((hg.natDegree_map _).trans hgd) hd hd' (by rw [coeff_map,hgt,map_zero])
      (by simpa only [coeff_map] using hgu)
    apply HasTameRoot.of_taylor (PowerSeries.C x)
    obtain ⟨w,hw,hwp,hwlt,hdiv⟩ := smaller_factor (d := d) (taylor (PowerSeries.C x) g)
      (by rw [map_taylor, PowerSeries.constantCoeff_C]; exact hx)
      (by rw [map_taylor, PowerSeries.constantCoeff_C]; exact hb)
    exact HasTameRoot.of_factor hdiv (ih w.natDegree hwlt hw rfl hwp (tame_lower hk hwlt.le))

end Smale5.TameBranches
