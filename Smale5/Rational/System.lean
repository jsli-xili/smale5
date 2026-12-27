/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Rational.Divisor
import Smale5.Parametrization.InfinityDivisorParam

/-! # A uniform bound independent of the height of the rational lift
Specialize the estimates of AdjointBitSizePoly to a triple of forms.
Keep both degrees and coefficient bit lengths, before denominator reduction.
-/
set_option autoImplicit false
noncomputable section
namespace Smale5.Paper
open Polynomial

open Matrix
open scoped Classical
private abbrev QbarI := AlgebraicNumbers
private abbrev QbarFunI := RatFunc AlgebraicNumbers

def BoundedForms (g : IntBivPoly) (n : ℕ) : Prop :=
  ∃ (j H : ℕ) (_ : Forms g j H), j ≤ n ∧ H.size ≤ n

theorem bounded_of_budget {g : IntBivPoly} {j H n : ℕ} (p : Forms g j H)
    (h : canonicalParamBitSizeBoundArb j H ≤ n) : BoundedForms g n := by
  unfold canonicalParamBitSizeBoundArb at h
  exact ⟨j,H,p,by omega,by omega⟩

theorem bounded_of_matrix
    {g : IntBivPoly} {d m M H_A C_A e_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hH_A_size : H_A.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (hker_dim : 3 ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin (A_mat.map (Int.castRingHom ℚ)))))
    {x₀ y₀ : ℚ} (hg0 : MvPolynomial.eval ![x₀,y₀] (toQ g) = 0)
    {A B C D : Polynomial QbarI}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0) (hD_ne : D ≠ 0)
    (htrans : Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
        algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C]
      (toAlgClosure g) = 0)
    {t₀ : QbarI}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarI))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarI))
    (hD_t₀ : D.eval t₀ ≠ 0)
    (hD_deg : (d - 1) * m ≤ D.natDegree + 2)
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarI))) :
    BoundedForms g (adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10)) := by
  have hk_lt : d - 1 < d := by omega
  have h2k : d ≤ 2 * (d - 1) := by omega
  have hdeg_inv : d ≤ (d - 1) * m + 1 := by
    have : (d - 1) * 1 ≤ (d - 1) * m := Nat.mul_le_mul_left (d - 1) hm
    omega
  have hker3 : ∃ v : Fin 3 → Fin (ternMonoms (d - 1)).card → ℚ,
      LinearIndependent ℚ v ∧ ∀ i : Fin 3, A_mat.map (Int.castRingHom ℚ) *ᵥ v i = 0 :=
    exists_linIndep_kernel_of_finrank_ge A_mat hker_dim
  obtain ⟨N', p, _, hN'_le⟩ :=
    forms_of_matrix
      hg hdegX hdegY hnh hd (le_refl (maxCoeff2 g)) hk_lt h2k hm hdeg_inv
      A_mat hA_bound hker3 hg0
      hA_deg hB_deg hC_deg hC_ne hD_ne htrans hon
      hC_t₀ hx₀ hy₀ hD_t₀ hD_deg hker_dvd
  have hdL : d ≤ (encodeDense g).length + 1 := by
    have := Smale5.Machine.totalDegree_le_encodeDense_length g
    omega
  have hHF_size : (maxCoeff2 g).size ≤ (encodeDense g).length + 1 := by
    have := maxCoeff2_size_le_encodeDense_length g
    omega
  have hcollapse := canonicalParamBitSizeBoundArb_adjoint_le
    (d := d) (m := m) (HF := maxCoeff2 g) (H_A := H_A) (N' := N')
    (L := (encodeDense g).length + 1) (C_A := C_A) (e_A := e_A)
    hd3 hm hmd hdL hHF_size hH_A_size hN'_le
  exact bounded_of_budget p hcollapse

theorem bounded_of_full_divisor
    {g : IntBivPoly} {d m M H_A C_A e_A : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree = d) (hd3 : 3 ≤ d)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    {x₀ y₀ : ℚ} (hg0 : MvPolynomial.eval ![x₀,y₀] (toQ g) = 0)
    {A B C D_adj D_inf : Polynomial QbarI}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree = m)
    (hC_ne : C ≠ 0) (hD_adj_ne : D_adj ≠ 0) (hD_inf_ne : D_inf ≠ 0)
    (htrans : Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI A /
        algebraMap (Polynomial QbarI) QbarFunI C) ∨
      Transcendental QbarI (algebraMap (Polynomial QbarI) QbarFunI B /
        algebraMap (Polynomial QbarI) QbarFunI C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarI) QbarFunI A / algebraMap (Polynomial QbarI) QbarFunI C,
        algebraMap (Polynomial QbarI) QbarFunI B / algebraMap (Polynomial QbarI) QbarFunI C]
      (toAlgClosure g) = 0)
    {t₀ : QbarI}
    (hC_t₀ : C.eval t₀ ≠ 0)
    (hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarI))
    (hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarI))
    (hD_adj_t₀ : D_adj.eval t₀ ≠ 0)
    (hD_inf_t₀ : D_inf.eval t₀ ≠ 0)
    (hfull_deg : (d - 1) * m ≤ (D_adj * D_inf).natDegree + 2)
    (A_mat : Matrix (Fin M) (Fin (ternMonoms (d - 1)).card) ℤ)
    (hA_bound : ∀ i j, (A_mat i j).natAbs ≤ H_A)
    (hH_A_size : H_A.size ≤ C_A * ((encodeDense g).length + 1) ^ e_A)
    (hker_dim : 3 ≤ Module.finrank ℚ
      (LinearMap.ker (Matrix.mulVecLin (A_mat.map (Int.castRingHom ℚ)))))
    (hker_dvd : ∀ P : IntTernPoly, P.IsHomogeneous (d - 1) →
      A_mat *ᵥ vecOfTernPoly (d - 1) P = 0 →
      D_adj * D_inf ∣ MvPolynomial.aeval ![A, B, C] (P.map (Int.castRingHom QbarI))) :
    BoundedForms g (adjointPolyConst C_A * ((encodeDense g).length + 1) ^ (e_A + 10)) :=
  bounded_of_matrix
    hg hdegX hdegY hnh hd hd3 hm hmd
    A_mat hA_bound hH_A_size hker_dim hg0
    hA_deg hB_deg (le_of_eq hC_deg) hC_ne (mul_ne_zero hD_adj_ne hD_inf_ne)
    htrans hon hC_t₀ hx₀ hy₀
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hD_adj_t₀ hD_inf_t₀)
    hfull_deg hker_dvd

end Smale5.Paper
