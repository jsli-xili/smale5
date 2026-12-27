/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.ConicPoint
import Smale5.Geometry.AdjointToCanonicalParam

/-! # The conic step of Lemma 4, including geometric base points and a rational inverse -/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial
abbrev Triple := ℤ × ℤ × ℤ
private abbrev K := AlgebraicNumbers
private abbrev L := RatFunc K

private theorem eq_of_values (A B : IntBivPoly)
    (h : ∀ u v : ℤ, evalInt A u v = evalInt B u v) : A = B := by
  apply sub_eq_zero.mp
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  unfold evalInt
  rw [map_sub]
  exact sub_eq_zero.mpr (h u v)

theorem projection_agrees (a b c d e f : ℤ) (p l r : Triple) :
    conicProjectPoly a b c d e f p l r = conicProjectPolys a b c d e f p l r := by
  have he (u v : ℤ) := (evalInt_conicProjectPoly a b c d e f p l r u v).trans
    (evalInt_conicProjectPolys a b c d e f p l r u v).symm
  exact Prod.ext (eq_of_values _ _ fun u v => congrArg Prod.fst (he u v))
    (Prod.ext (eq_of_values _ _ fun u v => congrArg (fun t => t.2.1) (he u v))
      (eq_of_values _ _ fun u v => congrArg (fun t => t.2.2) (he u v)))

theorem smooth_of_det {a b c d e f : ℤ} {p : Triple}
    (hd : hessDet a b c d e f ≠ 0) (hn : p ≠ (0,0,0))
    (hp : ternaryQuad a b c d e f p = 0) :
    IsNonsingularConicPoint a b c d e f p := by
  refine ⟨hp,?_⟩
  by_contra! h
  obtain ⟨hx,hy,hz⟩ := h
  apply hn
  unfold hessDet at hd
  refine Prod.ext (mul_left_cancel₀ hd ?_) (Prod.ext (mul_left_cancel₀ hd ?_) (mul_left_cancel₀ hd ?_))
  · dsimp only
    linear_combination (4*c*f-e^2)*hx + (d*e-2*b*f)*hy + (b*e-2*c*d)*hz
  · dsimp only
    linear_combination (d*e-2*b*f)*hx + (4*a*f-d^2)*hy + (b*d-2*a*e)*hz
  · dsimp only
    linear_combination (b*e-2*c*d)*hx + (b*d-2*a*e)*hy + (4*a*c-b^2)*hz

private def overK (p : Triple) : K × K × K := (p.1,p.2.1,p.2.2)

theorem projection_free {a b c d e f : ℤ} {p : Triple}
    (hd : hessDet a b c d e f ≠ 0) (hn : p ≠ (0,0,0))
    (hp : ternaryQuad a b c d e f p = 0) :
    let (l,r) := conicDirectionBasis p
    let (A,B,C) := conicProjectPoly a b c d e f p l r
    ∀ u v : K, (u ≠ 0 ∨ v ≠ 0) →
      evalQbar A u v ≠ 0 ∨ evalQbar B u v ≠ 0 ∨ evalQbar C u v ≠ 0 := by
  let l := (conicDirectionBasis p).1
  let r := (conicDirectionBasis p).2
  have hdet : hessDet (a : K) b c d e f ≠ 0 := by
    unfold hessDet at hd ⊢
    exact_mod_cast hd
  have hP : ternaryQuadR (a : K) b c d e f (overK p) = 0 := by
    unfold ternaryQuad at hp
    simp only [ternaryQuadR,overK]
    exact_mod_cast hp
  have hb : (overK p).1 * ((overK l).2.1 * (overK r).2.2 - (overK l).2.2 * (overK r).2.1) -
      (overK p).2.1 * ((overK l).1 * (overK r).2.2 - (overK l).2.2 * (overK r).1) +
      (overK p).2.2 * ((overK l).1 * (overK r).2.1 - (overK l).2.1 * (overK r).1) ≠ 0 := by
    simp only [overK,l,r,conicDirectionBasis]
    split_ifs with h₁ h₂
    · simp [h₁]
    · simp [h₂]
    · have h₃ : p.2.2 ≠ 0 := fun h =>
        hn (Prod.ext (not_ne_iff.mp h₁) (Prod.ext (not_ne_iff.mp h₂) h))
      simp [h₃]
  intro u v huv
  have h := conicProject_ne_zero_over_domain hdet hP hb huv
  have he := eval_toAlgClosure_conicProjectPolys a b c d e f p l r u v
  change evalQbar (conicProjectPoly a b c d e f p l r).1 u v ≠ 0 ∨
    evalQbar (conicProjectPoly a b c d e f p l r).2.1 u v ≠ 0 ∨
    evalQbar (conicProjectPoly a b c d e f p l r).2.2 u v ≠ 0
  rw [projection_agrees]
  obtain ⟨ha,hb',hc⟩ := he
  rcases h with h | h | h
  · exact Or.inl (fun eq => h (ha.symm.trans eq))
  · exact Or.inr (Or.inl (fun eq => h (hb'.symm.trans eq)))
  · exact Or.inr (Or.inr (fun eq => h (hc.symm.trans eq)))

end Smale5.Paper
