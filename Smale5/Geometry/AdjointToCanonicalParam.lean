/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Parametrization.BirationalNonsingularSurj

/-! # Canonical parameters from adjoint forms

The conic relation and inverse identities establish nonconstancy and birationality. They
also give the data needed to recover points on the input curve.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Polynomial
open scoped Classical

private abbrev QbarA := AlgebraicNumbers
private abbrev QbarFunA := RatFunc AlgebraicNumbers

/-! ### 1. Homogeneous Dehomogenization and Linear Independence Modulo `g` -/

/-- Dehomogenize a ternary polynomial over `ℚ̄` by setting `X₂ = 1`. -/
def dehomog3 (P : MvPolynomial (Fin 3) QbarA) : MvPolynomial (Fin 2) QbarA :=
  MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), (1 : MvPolynomial (Fin 2) QbarA)] P

private lemma dehomog3_add (P Q : MvPolynomial (Fin 3) QbarA) :
    dehomog3 (P + Q) = dehomog3 P + dehomog3 Q := map_add _ P Q

private lemma dehomog3_sub (P Q : MvPolynomial (Fin 3) QbarA) :
    dehomog3 (P - Q) = dehomog3 P - dehomog3 Q := map_sub _ P Q

private lemma dehomog3_mul (P Q : MvPolynomial (Fin 3) QbarA) :
    dehomog3 (P * Q) = dehomog3 P * dehomog3 Q := map_mul _ P Q

private lemma dehomog3_C (r : QbarA) :
    dehomog3 (MvPolynomial.C r) = MvPolynomial.C r := by
  unfold dehomog3; rw [MvPolynomial.aeval_C]; rfl

private lemma evalQbar_intCast (P : IntBivPoly) (x y : ℤ) :
    evalQbar P (x : QbarA) (y : QbarA) = (evalInt P x y : QbarA) := by
  unfold evalQbar evalInt toAlgClosure
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  change MvPolynomial.eval₂ ((RingHom.id QbarA).comp (Int.castRingHom QbarA)) ![(x : QbarA), (y : QbarA)] P =
    (Int.castRingHom QbarA) (MvPolynomial.eval₂ (RingHom.id ℤ) ![x, y] P)
  rw [RingHom.id_comp, MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1; ext i; fin_cases i <;> rfl

private lemma dehomog3_homogBiv (g : IntBivPoly) {d : ℕ} (_hd : g.totalDegree ≤ d) :
    dehomog3 ((homogBiv g d).map (Int.castRingHom QbarA)) = toAlgClosure g := by
  unfold dehomog3 homogBiv toAlgClosure
  rw [map_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum g, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial]
  simp only [MvPolynomial.algebraMap_eq, Int.coe_castRingHom]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, monomialExp3_zero, monomialExp3_one, monomialExp3_two, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

private lemma dehomog3_totalDegree_le (P : MvPolynomial (Fin 3) QbarA) {k : ℕ}
    (hP : P.IsHomogeneous k) :
    (dehomog3 P).totalDegree ≤ k := by
  unfold dehomog3
  rw [MvPolynomial.as_sum P, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun e he => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow, mul_one]
  have hdeg : e 0 + e 1 + e 2 = k := by
    have hmem := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  calc (MvPolynomial.C (P.coeff e) * (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X (1 : Fin 2) ^ e 1)).totalDegree
      ≤ (MvPolynomial.C (P.coeff e)).totalDegree +
          (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X (1 : Fin 2) ^ e 1).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ((MvPolynomial.X (0 : Fin 2) ^ e 0).totalDegree + (MvPolynomial.X (1 : Fin 2) ^ e 1).totalDegree) := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) 0
    _ ≤ e 0 + e 1 := by
        rw [zero_add]
        exact Nat.add_le_add
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X]))
          (le_trans (MvPolynomial.totalDegree_pow _ _) (by simp [MvPolynomial.totalDegree_X]))
    _ ≤ k := by omega

private lemma eq_zero_of_dehomog3_eq_zero {P : MvPolynomial (Fin 3) QbarA} {k : ℕ}
    (hP : P.IsHomogeneous k) (h0 : dehomog3 P = 0) : P = 0 := by
  ext e
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases he : e ∈ P.support
  · have hdeg : e 0 + e 1 + e 2 = k := by
      have hmem := hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
    let e2 : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)
    have hcoeff : (dehomog3 P).coeff e2 = P.coeff e := by
      unfold dehomog3
      conv_lhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single e]
      · rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_pow, mul_one]
        have hmon : MvPolynomial.C (P.coeff e) *
            (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X (1 : Fin 2) ^ e 1) =
            MvPolynomial.monomial e2 (P.coeff e) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          simp [e2]
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro e' he' hne
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, one_pow, mul_one]
        let e2' : Fin 2 →₀ ℕ := Finsupp.single 0 (e' 0) + Finsupp.single 1 (e' 1)
        have hmon : MvPolynomial.C (P.coeff e') *
            (MvPolynomial.X (0 : Fin 2) ^ e' 0 * MvPolynomial.X (1 : Fin 2) ^ e' 1) =
            MvPolynomial.monomial e2' (P.coeff e') := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          simp [e2']
        rw [hmon, MvPolynomial.coeff_monomial]
        have hne2 : e2' ≠ e2 := by
          intro hEq
          apply hne
          have h0' : e' 0 = e 0 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq; simpa [e2', e2] using this
          have h1' : e' 1 = e 1 := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq; simpa [e2', e2] using this
          have hdeg' : e' 0 + e' 1 + e' 2 = k := by
            have hmem := hP (MvPolynomial.mem_support_iff.mp he')
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
          ext i; fin_cases i
          · exact h0'
          · exact h1'
          · change e' 2 = e 2; omega
        rw [ite_eq_right hne2]
      · intro hnot; exact absurd he hnot
    rw [← hcoeff, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · exact MvPolynomial.notMem_support_iff.mp he

private lemma totalDegree_toAlgClosure (g : IntBivPoly) :
    (toAlgClosure g).totalDegree = g.totalDegree := by
  unfold toAlgClosure MvPolynomial.totalDegree
  refine le_antisymm (Finset.sup_le fun e he => ?_) (Finset.sup_le fun e he => ?_)
  · have he' : e ∈ g.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [MvPolynomial.coeff_map] at he
      intro h0; exact he (by rw [h0, map_zero])
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) he'
  · have he' : e ∈ (MvPolynomial.map (Int.castRingHom QbarA) g).support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [MvPolynomial.coeff_map]
      exact Int.cast_ne_zero.mpr he
    exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) he'

/-- Linear independence over `ℚ` of three integer ternary polynomials lifts automatically to
linear independence over `ℚ̄`. -/
lemma linIndep_qbar_of_linIndep_rat {P : Fin 3 → IntTernPoly}
    (hli : LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ)))
    {c₀ c₁ c₂ : QbarA}
    (h0 : MvPolynomial.C c₀ * (P 0).map (Int.castRingHom QbarA) +
          MvPolynomial.C c₁ * (P 1).map (Int.castRingHom QbarA) +
          MvPolynomial.C c₂ * (P 2).map (Int.castRingHom QbarA) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  let b := Module.Basis.ofVectorSpace ℚ QbarA
  let c : Fin 3 → QbarA := ![c₀, c₁, c₂]
  have hcoord : ∀ ι_idx, ∀ i : Fin 3, b.repr (c i) ι_idx = 0 := by
    intro ι_idx
    have hsumQ : ∑ i : Fin 3, (b.repr (c i) ι_idx) • ((P i).map (Int.castRingHom ℚ)) = 0 := by
      ext e
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum]
      have he0 : (MvPolynomial.C c₀ * (P 0).map (Int.castRingHom QbarA) +
                  MvPolynomial.C c₁ * (P 1).map (Int.castRingHom QbarA) +
                  MvPolynomial.C c₂ * (P 2).map (Int.castRingHom QbarA)).coeff e = 0 := by
        rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, Int.coe_castRingHom] at he0
      have hlin := congrArg (fun x : QbarA => b.repr x ι_idx) he0
      rw [map_zero, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, Finsupp.zero_apply] at hlin
      have hsmul : ∀ (a : QbarA) (n : ℤ),
          b.repr (a * (n : QbarA)) ι_idx = (n : ℚ) * b.repr a ι_idx := by
        intro a n
        have h1 : a * (n : QbarA) = (n : ℚ) • a := by
          rw [Algebra.smul_def, mul_comm]; simp
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
      rw [hsmul, hsmul, hsmul] at hlin
      rw [Fin.sum_univ_three]
      simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_map,
        Int.coe_castRingHom, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linarith
    exact Fintype.linearIndependent_iff.mp hli (fun i => b.repr (c i) ι_idx) hsumQ
  have hci : ∀ i : Fin 3, c i = 0 := by
    intro i
    apply b.repr.injective
    ext ι_idx
    rw [map_zero, Finsupp.zero_apply]
    exact hcoord ι_idx i
  exact ⟨hci 0, hci 1, hci 2⟩

/-- If `P₀, P₁, P₂` are homogeneous of degree `k < g.totalDegree` and linearly independent over `ℚ`,
then they are linearly independent modulo `toAlgClosure g` over `ℚ̄`. -/
theorem linIndep_mod_g_of_linIndep_rat_lt_deg {g : IntBivPoly} {P : Fin 3 → IntTernPoly} {k : ℕ}
    (hk_lt : k < g.totalDegree)
    (hP_hom : ∀ i : Fin 3, (P i).IsHomogeneous k)
    (hli : LinearIndependent ℚ (fun i : Fin 3 => (P i).map (Int.castRingHom ℚ))) :
    ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * (P 0).map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * (P 1).map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * (P 2).map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  intro c₀ c₁ c₂ hdvd
  let L : MvPolynomial (Fin 3) QbarA :=
    MvPolynomial.C c₀ * (P 0).map (Int.castRingHom QbarA) +
    MvPolynomial.C c₁ * (P 1).map (Int.castRingHom QbarA) +
    MvPolynomial.C c₂ * (P 2).map (Int.castRingHom QbarA)
  have hL_hom : L.IsHomogeneous k := by
    have h0 := (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul ((hP_hom 0).map (Int.castRingHom QbarA))
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 3) c₁).mul ((hP_hom 1).map (Int.castRingHom QbarA))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul ((hP_hom 2).map (Int.castRingHom QbarA))
    simp only [zero_add] at h0 h1 h2
    exact (h0.add h1).add h2
  have hdehom_zero : dehomog3 L = 0 := by
    rcases hdvd with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · rw [hq, hq0, mul_zero]
    · exfalso
      have hdeg_L : (dehomog3 L).totalDegree ≤ k := dehomog3_totalDegree_le L hL_hom
      have hg_ne : toAlgClosure g ≠ 0 := by
        intro h0
        have : g.totalDegree = 0 := by rw [← totalDegree_toAlgClosure, h0, MvPolynomial.totalDegree_zero]
        omega
      have hdeg_mul : (toAlgClosure g).totalDegree ≤ (toAlgClosure g * q).totalDegree := by
        let df := (toAlgClosure g).totalDegree
        let dq := q.totalDegree
        have htop_f : (toAlgClosure g).homogeneousComponent df ≠ 0 := by
          intro h0
          have hsupp : (toAlgClosure g).support.Nonempty := MvPolynomial.support_nonempty.mpr hg_ne
          obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (toAlgClosure g).support
            (fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hsupp
          have he_deg : Finsupp.degree e = df := by
            apply le_antisymm
            · exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) he
            · exact Finset.sup_le fun s hs => hmax s hs
          have hc : ((toAlgClosure g).homogeneousComponent df).coeff e = (toAlgClosure g).coeff e := by
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left he_deg]
          rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact (MvPolynomial.mem_support_iff.mp he) hc.symm
        have htop_q : q.homogeneousComponent dq ≠ 0 := by
          intro h0
          have hsupp : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
          obtain ⟨e, he, hmax⟩ := Finset.exists_max_image q.support
            (fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) hsupp
          have he_deg : Finsupp.degree e = dq := by
            apply le_antisymm
            · exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n) he
            · exact Finset.sup_le fun s hs => hmax s hs
          have hc : (q.homogeneousComponent dq).coeff e = q.coeff e := by
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left he_deg]
          rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact (MvPolynomial.mem_support_iff.mp he) hc.symm
        have hprod_ne : (toAlgClosure g).homogeneousComponent df * q.homogeneousComponent dq ≠ 0 :=
          mul_ne_zero htop_f htop_q
        have hcomp_eq : (toAlgClosure g * q).homogeneousComponent (df + dq) =
            (toAlgClosure g).homogeneousComponent df * q.homogeneousComponent dq := by
          ext e
          rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
          by_cases hde : Finsupp.degree e = df + dq
          · rw [ite_eq_left hde]
            refine Finset.sum_congr rfl fun ⟨a, b⟩ hab => ?_
            rw [Finset.mem_antidiagonal] at hab
            have hsum_deg : Finsupp.degree a + Finsupp.degree b = df + dq := by
              rw [← map_add, hab, hde]
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
            by_cases ha : Finsupp.degree a = df
            · have hb : Finsupp.degree b = dq := by omega
              rw [ite_eq_left ha, ite_eq_left hb]
            · by_cases ha_gt : df < Finsupp.degree a
              · have hc0 : (toAlgClosure g).coeff a = 0 := by
                  by_contra hne
                  have hle : Finsupp.degree a ≤ df :=
                    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n)
                      (MvPolynomial.mem_support_iff.mpr hne)
                  omega
                rw [hc0, zero_mul, ite_eq_right ha, zero_mul]
              · have hb_gt : dq < Finsupp.degree b := by omega
                have hc0 : q.coeff b = 0 := by
                  by_contra hne
                  have hle : Finsupp.degree b ≤ dq :=
                    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ n => n)
                      (MvPolynomial.mem_support_iff.mpr hne)
                  omega
                rw [hc0, mul_zero, ite_eq_right (by omega : Finsupp.degree b ≠ dq), mul_zero]
          · rw [ite_eq_right hde]
            symm
            refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
            rw [Finset.mem_antidiagonal] at hab
            have hsum_deg : Finsupp.degree a + Finsupp.degree b ≠ df + dq := by
              rw [← map_add, hab]; exact hde
            rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
            by_cases ha : Finsupp.degree a = df
            · rw [ite_eq_right (by omega : Finsupp.degree b ≠ dq), mul_zero]
            · rw [ite_eq_right ha, zero_mul]
        have hcomp_ne : (toAlgClosure g * q).homogeneousComponent (df + dq) ≠ 0 := by
          rw [hcomp_eq]; exact hprod_ne
        by_contra hlt
        push Not at hlt
        have hlt2 : (toAlgClosure g * q).totalDegree < df + dq := by omega
        exact hcomp_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ hlt2)
      have hq' : dehomog3 L = toAlgClosure g * q := hq
      rw [← hq', totalDegree_toAlgClosure] at hdeg_mul
      omega
  have hL0 : L = 0 := eq_zero_of_dehomog3_eq_zero hL_hom hdehom_zero
  exact linIndep_qbar_of_linIndep_rat hli hL0

/-- Any bivariate integer polynomial that vanishes on all of `ℤ²` is identically zero. -/
private lemma int_poly_eq_zero_of_eval_eq_zero {p : Polynomial ℤ}
    (hp : ∀ x : ℤ, p.eval x = 0) : p = 0 := by
  by_contra hne
  have hsub : (Set.univ : Set ℤ) ⊆ (p.roots.toFinset : Set ℤ) := by
    intro x _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hp x
  exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)

theorem eq_zero_of_evalInt_eq_zero {F : IntBivPoly}
    (h0 : ∀ u v : ℤ, evalInt F u v = 0) : F = 0 := by
  let e1 := MvPolynomial.finSuccEquiv ℤ 1
  apply e1.injective
  rw [map_zero]
  refine Polynomial.ext fun n => ?_
  rw [Polynomial.coeff_zero]
  let P_n : MvPolynomial (Fin 1) ℤ := (e1 F).coeff n
  have hcoeff_ev : ∀ v : ℤ, MvPolynomial.eval ![v] P_n = 0 := by
    intro v
    have hpoly_u : ((e1 F).map (MvPolynomial.eval ![v])) = 0 := by
      apply int_poly_eq_zero_of_eval_eq_zero
      intro u
      rw [Polynomial.eval_map]
      have hev := MvPolynomial.eval_eq_eval_mv_eval' ![v] u F
      have hvec : Fin.cons u ![v] = ![u, v] := by ext i; fin_cases i <;> rfl
      rw [hvec] at hev
      have h1 : evalInt F u v = 0 := h0 u v
      unfold evalInt at h1
      rw [hev] at h1
      simpa [e1, Polynomial.eval₂_eq_eval_map] using h1
    have hc := congrArg (fun q : Polynomial ℤ => q.coeff n) hpoly_u
    simpa [P_n, Polynomial.coeff_map, Polynomial.coeff_zero] using hc
  let e1' := MvPolynomial.finSuccEquiv ℤ 0
  change P_n = 0
  apply e1'.injective
  rw [map_zero]
  refine Polynomial.ext fun m => ?_
  rw [Polynomial.coeff_zero]
  have hpoly_v : ((e1' P_n).map (MvPolynomial.eval (Fin.elim0))) = 0 := by
    apply int_poly_eq_zero_of_eval_eq_zero
    intro v
    rw [Polynomial.eval_map]
    have hev := MvPolynomial.eval_eq_eval_mv_eval' Fin.elim0 v P_n
    have hvec : Fin.cons v Fin.elim0 = ![v] := by ext i; fin_cases i; rfl
    rw [hvec] at hev
    have h1 := hcoeff_ev v
    rw [hev] at h1
    simpa [e1', Polynomial.eval₂_eq_eval_map] using h1
  have hc := congrArg (fun q : Polynomial ℤ => q.coeff m) hpoly_v
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
  have hinj : Function.Injective (MvPolynomial.eval (R := ℤ) (σ := Fin 0) Fin.elim0) := by
    intro a b hab
    ext s
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    have hev_eq : ∀ q : MvPolynomial (Fin 0) ℤ, MvPolynomial.eval Fin.elim0 q = q.coeff 0 := by
      intro q
      rw [MvPolynomial.eval_eq']
      by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ q.support
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro x _ hx; exact absurd (Subsingleton.elim x 0) hx
        · intro hnot; exact absurd h0s hnot
      · have hc0 : q.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0s
        rw [hc0]
        refine Finset.sum_eq_zero fun x hx => ?_
        exact absurd (Subsingleton.elim x 0 ▸ hx) h0s
    rw [← hev_eq a, ← hev_eq b]
    exact hab
  exact hinj (by simpa [map_zero] using hc)

/-- If `(ψ₀, ψ₁, ψ₂)` maps every integer zero of `ternaryQuad a b c d' e f` to a zero of `F`,
then the pullback of `F` along `(pullback3 ψ₀ U V W, pullback3 ψ₁ U V W, pullback3 ψ₂ U V W)`
is identically zero. -/
theorem pullback3_eq_zero_of_conic_map {F ψ₀ ψ₁ ψ₂ : IntTernPoly}
    {a b c d' e f : ℤ} {p : ℤ × ℤ × ℤ} (hp : ternaryQuad a b c d' e f p = 0)
    (hmap : ∀ x y z : ℤ, ternaryQuad a b c d' e f (x, y, z) = 0 →
      evalInt3 F (evalInt3 ψ₀ x y z) (evalInt3 ψ₁ x y z) (evalInt3 ψ₂ x y z) = 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    pullback3 F (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0 := by
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  dsimp only
  rw [hcp]
  dsimp only
  apply eq_zero_of_evalInt_eq_zero
  intro u v
  rw [evalInt_pullback3, evalInt_pullback3, evalInt_pullback3, evalInt_pullback3]
  apply hmap
  have hev := evalInt_conicProjectPoly a b c d' e f p w₁ w₂ u v
  rw [hcp] at hev
  dsimp only at hev
  have hU : evalInt U u v = (conicProject a b c d' e f p (u • w₁ + v • w₂)).1 :=
    congrArg Prod.fst hev
  have hV : evalInt V u v = (conicProject a b c d' e f p (u • w₁ + v • w₂)).2.1 :=
    congrArg (fun t => t.2.1) hev
  have hW : evalInt W u v = (conicProject a b c d' e f p (u • w₁ + v • w₂)).2.2 :=
    congrArg (fun t => t.2.2) hev
  rw [hU, hV, hW]
  exact ternaryQuad_conicProject a b c d' e f p (u • w₁ + v • w₂) hp

/-! ### 2. Nonsingularity of Every Point on the Image Conic -/

/-- Every nonzero binary quadratic form over the algebraically closed field `ℚ̄` factors into
two nonzero linear forms. -/
private lemma exists_binary_quad_factor_qbar (c e f : QbarA) (hne : c ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) :
    ∃ α₁ β₁ α₂ β₂ : QbarA,
      (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧ (α₂ ≠ 0 ∨ β₂ ≠ 0) ∧
      ∀ U T : MvPolynomial (Fin 2) QbarA,
        MvPolynomial.C c * (U * U) + MvPolynomial.C e * (U * T) + MvPolynomial.C f * (T * T) =
          (MvPolynomial.C α₁ * U + MvPolynomial.C β₁ * T) *
          (MvPolynomial.C α₂ * U + MvPolynomial.C β₂ * T) := by
  by_cases hc : c = 0
  · subst hc
    have hef : e ≠ 0 ∨ f ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    refine ⟨0, 1, e, f, Or.inr one_ne_zero, hef, fun U T => ?_⟩
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    ring
  · let q : Polynomial QbarA :=
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C e * Polynomial.X + Polynomial.C f
    have hdeg_q : q.degree ≠ 0 := by
      have hnd : q.natDegree = 2 := by
        have h1 : (Polynomial.C c * Polynomial.X ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul_X_pow 2 c hc]
        have h2 : (Polynomial.C e * Polynomial.X + Polynomial.C f).natDegree ≤ 1 := by
          refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have hq_eq : q = Polynomial.C c * Polynomial.X ^ 2 + (Polynomial.C e * Polynomial.X + Polynomial.C f) := by
          dsimp only [q]; ring
        rw [hq_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      have hq_ne : q ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hnd; omega
      rw [Polynomial.degree_eq_natDegree hq_ne, hnd]
      decide
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root q hdeg_q
    have hroot : c * r₁ ^ 2 + e * r₁ + f = 0 := by
      simpa [q, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] using hr₁
    let r₂ : QbarA := -(e / c) - r₁
    have hsum : c * (r₁ + r₂) = -e := by
      dsimp only [r₂]
      have : c * (e / c) = e := mul_div_cancel₀ e hc
      linear_combination -this
    have hprod : c * r₁ * r₂ = f := by
      dsimp only [r₂]
      have : c * (e / c) = e := mul_div_cancel₀ e hc
      linear_combination -hroot - r₁ * this
    refine ⟨c, -(c * r₁), 1, -r₂, Or.inl hc, Or.inl one_ne_zero, fun U T => ?_⟩
    have hC1 : (MvPolynomial.C (-(c * r₁)) : MvPolynomial (Fin 2) QbarA) = -MvPolynomial.C c * MvPolynomial.C r₁ := by
      rw [map_neg, map_mul]; ring
    have hC2 : (MvPolynomial.C (-r₂) : MvPolynomial (Fin 2) QbarA) = -MvPolynomial.C r₂ := map_neg _ _
    have hC_sum : (MvPolynomial.C e : MvPolynomial (Fin 2) QbarA) = -MvPolynomial.C c * MvPolynomial.C r₁ - MvPolynomial.C c * MvPolynomial.C r₂ := by
      have : e = -(c * r₁) - c * r₂ := by
        have h1 : -e = c * r₁ + c * r₂ := by rw [← hsum]; ring
        linear_combination -h1
      rw [this, map_sub, map_neg, map_mul, map_mul]; ring
    have hC_prod : (MvPolynomial.C f : MvPolynomial (Fin 2) QbarA) = MvPolynomial.C c * MvPolynomial.C r₁ * MvPolynomial.C r₂ := by
      rw [← hprod, map_mul, map_mul]
    rw [hC1, hC2, hC_sum, hC_prod, map_one]
    ring

/-- **Conic Nonsingularity**:
If `g ∈ ℤ[X, Y]` is absolutely irreducible (`d = g.totalDegree`), `(P₀, P₁, P₂)` are linearly
independent modulo `toAlgClosure g` over `ℚ̄`, and `Q(P₀, P₁, P₂) = homogBiv g d * R_Q` for a
nonzero ternary quadratic form `Q(X, Y, Z) = a X² + b X Y + c Y² + d' X Z + e Y Z + f Z²`, then
**every** nonzero integer zero `p ≠ (0, 0, 0)` of `Q` is automatically a nonsingular conic point. -/
theorem nonsingular_conicPoint_of_linIndep_mod_g
    {g : IntBivPoly} {d : ℕ} (hg : IsAbsIrreducible g) (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q : IntTernPoly}
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0) :
    IsNonsingularConicPoint a b c d' e f p := by
  refine ⟨hp_zero, ?_⟩
  rcases p with ⟨x₀, y₀, z₀⟩
  by_contra hsing
  push Not at hsing
  rcases hsing with ⟨hg0, hg1, hg2⟩
  -- Map `hQ_rel` to `MvPolynomial (Fin 2) QbarA` via `dehomog3 ∘ map`.
  let p₀ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₀.map (Int.castRingHom QbarA))
  let p₁ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₁.map (Int.castRingHom QbarA))
  let p₂ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₂.map (Int.castRingHom QbarA))
  have hg_prime : Prime (toAlgClosure g) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hQ_dvd : toAlgClosure g ∣
      (MvPolynomial.C (a : QbarA) * (p₀ * p₀) + MvPolynomial.C (b : QbarA) * (p₀ * p₁) +
       MvPolynomial.C (c : QbarA) * (p₁ * p₁) + MvPolynomial.C (d' : QbarA) * (p₀ * p₂) +
       MvPolynomial.C (e : QbarA) * (p₁ * p₂) + MvPolynomial.C (f : QbarA) * (p₂ * p₂)) := by
    have hmap := congrArg (fun P => dehomog3 (P.map (Int.castRingHom QbarA))) hQ_rel
    simp only [map_add, map_mul, dehomog3_add, dehomog3_mul, MvPolynomial.map_C,
      Int.coe_castRingHom, dehomog3_C, dehomog3_homogBiv g hd] at hmap
    exact ⟨dehomog3 (R_Q.map (Int.castRingHom QbarA)), hmap⟩
  have hli_p : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ (MvPolynomial.C c₀ * p₀ + MvPolynomial.C c₁ * p₁ + MvPolynomial.C c₂ * p₂) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hdvd
    apply hli_mod c₀ c₁ c₂
    simpa [dehomog3, p₀, p₁, p₂] using hdvd
  -- Cast gradient equations to `QbarA`.
  have hg0Q : (2 : QbarA) * a * x₀ + b * y₀ + d' * z₀ = 0 := by exact_mod_cast hg0
  have hg1Q : (b : QbarA) * x₀ + 2 * c * y₀ + e * z₀ = 0 := by exact_mod_cast hg1
  have hg2Q : (d' : QbarA) * x₀ + e * y₀ + 2 * f * z₀ = 0 := by exact_mod_cast hg2
  by_cases hx : x₀ ≠ 0
  · have hxQ : (x₀ : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hx
    have hcef : (c : QbarA) ≠ 0 ∨ (e : QbarA) ≠ 0 ∨ (f : QbarA) ≠ 0 := by
      by_contra h0
      push Not at h0
      rcases h0 with ⟨hc0, he0, hf0⟩
      have hb0 : (b : QbarA) = 0 := by
        have : (b : QbarA) * x₀ = 0 := by linear_combination hg1Q - 2 * y₀ * hc0 - z₀ * he0
        exact (mul_eq_zero.mp this).resolve_right hxQ
      have hd0 : (d' : QbarA) = 0 := by
        have : (d' : QbarA) * x₀ = 0 := by linear_combination hg2Q - y₀ * he0 - 2 * z₀ * hf0
        exact (mul_eq_zero.mp this).resolve_right hxQ
      have ha0 : (a : QbarA) = 0 := by
        have : (2 : QbarA) * a * x₀ = 0 := by linear_combination hg0Q - y₀ * hb0 - z₀ * hd0
        have h2a : (2 : QbarA) * a = 0 := (mul_eq_zero.mp this).resolve_right hxQ
        exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero
      have haZ : a = 0 := Int.cast_eq_zero.mp ha0
      have hbZ : b = 0 := Int.cast_eq_zero.mp hb0
      have hcZ : c = 0 := Int.cast_eq_zero.mp hc0
      have hdZ : d' = 0 := Int.cast_eq_zero.mp hd0
      have heZ : e = 0 := Int.cast_eq_zero.mp he0
      have hfZ : f = 0 := Int.cast_eq_zero.mp hf0
      rcases hQ_ne with h | h | h | h | h | h <;> contradiction
    obtain ⟨α₁, β₁, α₂, β₂, h1ne, h2ne, hfac⟩ := exists_binary_quad_factor_qbar c e f hcef
    let U : MvPolynomial (Fin 2) QbarA := MvPolynomial.C (x₀ : QbarA) * p₁ - MvPolynomial.C (y₀ : QbarA) * p₀
    let T : MvPolynomial (Fin 2) QbarA := MvPolynomial.C (x₀ : QbarA) * p₂ - MvPolynomial.C (z₀ : QbarA) * p₀
    have hquad_eq : MvPolynomial.C (2 * (x₀ : QbarA) ^ 2) *
        (MvPolynomial.C (a : QbarA) * (p₀ * p₀) + MvPolynomial.C (b : QbarA) * (p₀ * p₁) +
         MvPolynomial.C (c : QbarA) * (p₁ * p₁) + MvPolynomial.C (d' : QbarA) * (p₀ * p₂) +
         MvPolynomial.C (e : QbarA) * (p₁ * p₂) + MvPolynomial.C (f : QbarA) * (p₂ * p₂)) =
        MvPolynomial.C (2 : QbarA) *
          (MvPolynomial.C (c : QbarA) * (U * U) + MvPolynomial.C (e : QbarA) * (U * T) +
           MvPolynomial.C (f : QbarA) * (T * T)) := by
      have hC0 : (MvPolynomial.C ((2 : QbarA) * a * x₀ + b * y₀ + d' * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg0Q, map_zero]
      have hC1 : (MvPolynomial.C ((b : QbarA) * x₀ + 2 * c * y₀ + e * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg1Q, map_zero]
      have hC2 : (MvPolynomial.C ((d' : QbarA) * x₀ + e * y₀ + 2 * f * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg2Q, map_zero]
      simp only [map_add, map_mul, map_pow, map_ofNat] at hC0 hC1 hC2 ⊢
      dsimp only [U, T]
      linear_combination
        (MvPolynomial.C (x₀ : QbarA) * p₀ * p₀) * hC0 +
        (2 * MvPolynomial.C (x₀ : QbarA) * p₀ * p₁ - MvPolynomial.C (y₀ : QbarA) * p₀ * p₀) * hC1 +
        (2 * MvPolynomial.C (x₀ : QbarA) * p₀ * p₂ - MvPolynomial.C (z₀ : QbarA) * p₀ * p₀) * hC2
    have hdvd_prod : toAlgClosure g ∣
        (MvPolynomial.C α₁ * U + MvPolynomial.C β₁ * T) *
        (MvPolynomial.C α₂ * U + MvPolynomial.C β₂ * T) := by
      rw [← hfac U T]
      have h2_dvd : toAlgClosure g ∣ MvPolynomial.C (2 : QbarA) *
          (MvPolynomial.C (c : QbarA) * (U * U) + MvPolynomial.C (e : QbarA) * (U * T) +
           MvPolynomial.C (f : QbarA) * (T * T)) := by
        rw [← hquad_eq]; exact dvd_mul_of_dvd_right hQ_dvd _
      have h2_unit : IsUnit (MvPolynomial.C (2 : QbarA) : MvPolynomial (Fin 2) QbarA) :=
        IsUnit.map MvPolynomial.C (Ne.isUnit two_ne_zero)
      rcases h2_unit.exists_left_inv with ⟨u, hu⟩
      have := dvd_mul_of_dvd_right h2_dvd u
      rwa [← mul_assoc, hu, one_mul] at this
    rcases hg_prime.dvd_or_dvd hdvd_prod with hL1 | hL2
    · have hrew : MvPolynomial.C α₁ * U + MvPolynomial.C β₁ * T =
          MvPolynomial.C (-(α₁ * y₀ + β₁ * z₀)) * p₀ +
          MvPolynomial.C (α₁ * x₀) * p₁ + MvPolynomial.C (β₁ * x₀) * p₂ := by
        dsimp only [U, T]; simp only [map_neg, map_add, map_mul]; ring
      rw [hrew] at hL1
      rcases hli_p _ _ _ hL1 with ⟨_, hαx, hβx⟩
      rcases h1ne with hα | hβ
      · exact hα ((mul_eq_zero.mp hαx).resolve_right hxQ)
      · exact hβ ((mul_eq_zero.mp hβx).resolve_right hxQ)
    · have hrew : MvPolynomial.C α₂ * U + MvPolynomial.C β₂ * T =
          MvPolynomial.C (-(α₂ * y₀ + β₂ * z₀)) * p₀ +
          MvPolynomial.C (α₂ * x₀) * p₁ + MvPolynomial.C (β₂ * x₀) * p₂ := by
        dsimp only [U, T]; simp only [map_neg, map_add, map_mul]; ring
      rw [hrew] at hL2
      rcases hli_p _ _ _ hL2 with ⟨_, hαx, hβx⟩
      rcases h2ne with hα | hβ
      · exact hα ((mul_eq_zero.mp hαx).resolve_right hxQ)
      · exact hβ ((mul_eq_zero.mp hβx).resolve_right hxQ)
  · push Not at hx
    subst hx
    by_cases hy : y₀ ≠ 0
    · have hyQ : (y₀ : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hy
      have hadf : (a : QbarA) ≠ 0 ∨ (d' : QbarA) ≠ 0 ∨ (f : QbarA) ≠ 0 := by
        by_contra h0
        push Not at h0
        rcases h0 with ⟨ha0, hd0, hf0⟩
        have hb0 : (b : QbarA) = 0 := by
          have : (b : QbarA) * y₀ = 0 := by
            simp only [Int.cast_zero, mul_zero, zero_add] at hg0Q
            linear_combination hg0Q - z₀ * hd0
          exact (mul_eq_zero.mp this).resolve_right hyQ
        have he0 : (e : QbarA) = 0 := by
          have : (e : QbarA) * y₀ = 0 := by
            simp only [Int.cast_zero, mul_zero, zero_add] at hg2Q
            linear_combination hg2Q - 2 * z₀ * hf0
          exact (mul_eq_zero.mp this).resolve_right hyQ
        have hc0 : (c : QbarA) = 0 := by
          have : (2 : QbarA) * c * y₀ = 0 := by
            simp only [Int.cast_zero, mul_zero, zero_add] at hg1Q
            linear_combination hg1Q - z₀ * he0
          have h2c : (2 : QbarA) * c = 0 := (mul_eq_zero.mp this).resolve_right hyQ
          exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
        have haZ : a = 0 := Int.cast_eq_zero.mp ha0
        have hbZ : b = 0 := Int.cast_eq_zero.mp hb0
        have hcZ : c = 0 := Int.cast_eq_zero.mp hc0
        have hdZ : d' = 0 := Int.cast_eq_zero.mp hd0
        have heZ : e = 0 := Int.cast_eq_zero.mp he0
        have hfZ : f = 0 := Int.cast_eq_zero.mp hf0
        rcases hQ_ne with h | h | h | h | h | h <;> contradiction
      obtain ⟨α₁, β₁, α₂, β₂, h1ne, h2ne, hfac⟩ := exists_binary_quad_factor_qbar a d' f hadf
      let U : MvPolynomial (Fin 2) QbarA := MvPolynomial.C (y₀ : QbarA) * p₀
      let T : MvPolynomial (Fin 2) QbarA := MvPolynomial.C (y₀ : QbarA) * p₂ - MvPolynomial.C (z₀ : QbarA) * p₁
      have hquad_eq : MvPolynomial.C (2 * (y₀ : QbarA) ^ 2) *
          (MvPolynomial.C (a : QbarA) * (p₀ * p₀) + MvPolynomial.C (b : QbarA) * (p₀ * p₁) +
           MvPolynomial.C (c : QbarA) * (p₁ * p₁) + MvPolynomial.C (d' : QbarA) * (p₀ * p₂) +
           MvPolynomial.C (e : QbarA) * (p₁ * p₂) + MvPolynomial.C (f : QbarA) * (p₂ * p₂)) =
          MvPolynomial.C (2 : QbarA) *
            (MvPolynomial.C (a : QbarA) * (U * U) + MvPolynomial.C (d' : QbarA) * (U * T) +
             MvPolynomial.C (f : QbarA) * (T * T)) := by
        simp only [Int.cast_zero, mul_zero, zero_add] at hg0Q hg1Q hg2Q
        have hC0 : (MvPolynomial.C ((b : QbarA) * y₀ + d' * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg0Q, map_zero]
        have hC1 : (MvPolynomial.C ((2 : QbarA) * c * y₀ + e * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg1Q, map_zero]
        have hC2 : (MvPolynomial.C ((e : QbarA) * y₀ + 2 * f * z₀) : MvPolynomial (Fin 2) QbarA) = 0 := by rw [hg2Q, map_zero]
        simp only [map_add, map_mul, map_pow, map_ofNat] at hC0 hC1 hC2 ⊢
        dsimp only [U, T]
        linear_combination
          (2 * MvPolynomial.C (y₀ : QbarA) * p₀ * p₁) * hC0 +
          (MvPolynomial.C (y₀ : QbarA) * p₁ * p₁) * hC1 +
          (2 * MvPolynomial.C (y₀ : QbarA) * p₁ * p₂ - MvPolynomial.C (z₀ : QbarA) * p₁ * p₁) * hC2
      have hdvd_prod : toAlgClosure g ∣
          (MvPolynomial.C α₁ * U + MvPolynomial.C β₁ * T) *
          (MvPolynomial.C α₂ * U + MvPolynomial.C β₂ * T) := by
        rw [← hfac U T]
        have h2_dvd : toAlgClosure g ∣ MvPolynomial.C (2 : QbarA) *
            (MvPolynomial.C (a : QbarA) * (U * U) + MvPolynomial.C (d' : QbarA) * (U * T) +
             MvPolynomial.C (f : QbarA) * (T * T)) := by
          rw [← hquad_eq]; exact dvd_mul_of_dvd_right hQ_dvd _
        have h2_unit : IsUnit (MvPolynomial.C (2 : QbarA) : MvPolynomial (Fin 2) QbarA) :=
          IsUnit.map MvPolynomial.C (Ne.isUnit two_ne_zero)
        rcases h2_unit.exists_left_inv with ⟨u, hu⟩
        have := dvd_mul_of_dvd_right h2_dvd u
        rwa [← mul_assoc, hu, one_mul] at this
      rcases hg_prime.dvd_or_dvd hdvd_prod with hL1 | hL2
      · have hrew : MvPolynomial.C α₁ * U + MvPolynomial.C β₁ * T =
            MvPolynomial.C (α₁ * y₀) * p₀ +
            MvPolynomial.C (-(β₁ * z₀)) * p₁ + MvPolynomial.C (β₁ * y₀) * p₂ := by
          dsimp only [U, T]; simp only [map_neg, map_mul]; ring
        rw [hrew] at hL1
        rcases hli_p _ _ _ hL1 with ⟨hαy, _, hβy⟩
        rcases h1ne with hα | hβ
        · exact hα ((mul_eq_zero.mp hαy).resolve_right hyQ)
        · exact hβ ((mul_eq_zero.mp hβy).resolve_right hyQ)
      · have hrew : MvPolynomial.C α₂ * U + MvPolynomial.C β₂ * T =
            MvPolynomial.C (α₂ * y₀) * p₀ +
            MvPolynomial.C (-(β₂ * z₀)) * p₁ + MvPolynomial.C (β₂ * y₀) * p₂ := by
          dsimp only [U, T]; simp only [map_neg, map_mul]; ring
        rw [hrew] at hL2
        rcases hli_p _ _ _ hL2 with ⟨hαy, _, hβy⟩
        rcases h2ne with hα | hβ
        · exact hα ((mul_eq_zero.mp hαy).resolve_right hyQ)
        · exact hβ ((mul_eq_zero.mp hβy).resolve_right hyQ)
    · push Not at hy
      subst hy
      have hz : z₀ ≠ 0 := fun hz0 => hp_ne (by simp [hz0])
      have hzQ : (z₀ : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hz
      simp only [Int.cast_zero, mul_zero, zero_add] at hg0Q hg1Q hg2Q
      have hd0 : (d' : QbarA) = 0 := (mul_eq_zero.mp hg0Q).resolve_right hzQ
      have he0 : (e : QbarA) = 0 := (mul_eq_zero.mp hg1Q).resolve_right hzQ
      have hf0 : (f : QbarA) = 0 := by
        have h2f : (2 : QbarA) * f = 0 := (mul_eq_zero.mp hg2Q).resolve_right hzQ
        exact (mul_eq_zero.mp h2f).resolve_left two_ne_zero
      have habc : (a : QbarA) ≠ 0 ∨ (b : QbarA) ≠ 0 ∨ (c : QbarA) ≠ 0 := by
        by_contra h0
        push Not at h0
        rcases h0 with ⟨ha0, hb0, hc0⟩
        have haZ : a = 0 := Int.cast_eq_zero.mp ha0
        have hbZ : b = 0 := Int.cast_eq_zero.mp hb0
        have hcZ : c = 0 := Int.cast_eq_zero.mp hc0
        have hdZ : d' = 0 := Int.cast_eq_zero.mp hd0
        have heZ : e = 0 := Int.cast_eq_zero.mp he0
        have hfZ : f = 0 := Int.cast_eq_zero.mp hf0
        rcases hQ_ne with h | h | h | h | h | h <;> contradiction
      obtain ⟨α₁, β₁, α₂, β₂, h1ne, h2ne, hfac⟩ := exists_binary_quad_factor_qbar a b c habc
      have hdvd_prod : toAlgClosure g ∣
          (MvPolynomial.C α₁ * p₀ + MvPolynomial.C β₁ * p₁) *
          (MvPolynomial.C α₂ * p₀ + MvPolynomial.C β₂ * p₁) := by
        rw [← hfac p₀ p₁]
        simpa [hd0, he0, hf0] using hQ_dvd
      rcases hg_prime.dvd_or_dvd hdvd_prod with hL1 | hL2
      · have hL1' : toAlgClosure g ∣
            (MvPolynomial.C α₁ * p₀ + MvPolynomial.C β₁ * p₁ + MvPolynomial.C 0 * p₂) := by
          simpa using hL1
        rcases hli_p _ _ _ hL1' with ⟨hα, hβ, _⟩
        rcases h1ne with h | h <;> contradiction
      · have hL2' : toAlgClosure g ∣
            (MvPolynomial.C α₂ * p₀ + MvPolynomial.C β₂ * p₁ + MvPolynomial.C 0 * p₂) := by
          simpa using hL2
        rcases hli_p _ _ _ hL2' with ⟨hα, hβ, _⟩
        rcases h2ne with h | h <;> contradiction

/-! ### 3. Generic Conic Projection Identity over Any Commutative Ring -/

private lemma eval₂_conicProjectPoly_ring {R : Type*} [CommRing R]
    (a b c d' e f : ℤ) (p w₁ w₂ : ℤ × ℤ × ℤ) (u v : R) :
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    let cast : ℤ →+* R := Int.castRingHom R
    let _q_p : R := cast (ternaryQuad a b c d' e f p)
    let w1x : R := cast w₁.1; let w1y : R := cast w₁.2.1; let w1z : R := cast w₁.2.2
    let w2x : R := cast w₂.1; let w2y : R := cast w₂.2.1; let w2z : R := cast w₂.2.2
    let wx : R := u * w1x + v * w2x
    let wy : R := u * w1y + v * w2y
    let wz : R := u * w1z + v * w2z
    let Qw : R := cast a * wx * wx + cast b * wx * wy + cast c * wy * wy +
                  cast d' * wx * wz + cast e * wy * wz + cast f * wz * wz
    let Bpw : R := 2 * cast a * cast p.1 * wx + cast b * (cast p.1 * wy + cast p.2.1 * wx) +
                   2 * cast c * cast p.2.1 * wy + cast d' * (cast p.1 * wz + cast p.2.2 * wx) +
                   cast e * (cast p.2.1 * wz + cast p.2.2 * wy) + 2 * cast f * cast p.2.2 * wz
    MvPolynomial.eval₂ cast ![u, v] U = Qw * cast p.1 - Bpw * wx ∧
    MvPolynomial.eval₂ cast ![u, v] V = Qw * cast p.2.1 - Bpw * wy ∧
    MvPolynomial.eval₂ cast ![u, v] W = Qw * cast p.2.2 - Bpw * wz := by
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  dsimp only
  let q11 : ℤ := ternaryQuad a b c d' e f w₁
  let q22 : ℤ := ternaryQuad a b c d' e f w₂
  let q12 : ℤ := ternaryQuadPolar a b c d' e f w₁ w₂
  let L1 : ℤ := ternaryQuadPolar a b c d' e f p w₁
  let L2 : ℤ := ternaryQuadPolar a b c d' e f p w₂
  let mkQ (A B C : ℤ) : IntBivPoly :=
    MvPolynomial.C A * MvPolynomial.X 0 ^ 2 + MvPolynomial.C B * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C C * MvPolynomial.X 1 ^ 2
  have hU_eq : U = mkQ (q11 * p.1 - L1 * w₁.1) (q12 * p.1 - L1 * w₂.1 - L2 * w₁.1) (q22 * p.1 - L2 * w₂.1) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_evalInt_eq_zero
    intro u0 v0
    have hev0 := evalInt_conicProjectPoly a b c d' e f p w₁ w₂ u0 v0
    rw [hcp] at hev0; dsimp only at hev0
    have hev := congrArg Prod.fst hev0
    simp only [evalInt, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mkQ] at hev ⊢
    rw [hev]
    simp only [conicProject, ternaryQuad, ternaryQuadPolar, q11, q22, q12, L1, L2]
    ring
  have hV_eq : V = mkQ (q11 * p.2.1 - L1 * w₁.2.1) (q12 * p.2.1 - L1 * w₂.2.1 - L2 * w₁.2.1) (q22 * p.2.1 - L2 * w₂.2.1) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_evalInt_eq_zero
    intro u0 v0
    have hev0 := evalInt_conicProjectPoly a b c d' e f p w₁ w₂ u0 v0
    rw [hcp] at hev0; dsimp only at hev0
    have hev := congrArg (fun t => t.2.1) hev0
    simp only [evalInt, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mkQ] at hev ⊢
    rw [hev]
    simp only [conicProject, ternaryQuad, ternaryQuadPolar, q11, q22, q12, L1, L2]
    ring
  have hW_eq : W = mkQ (q11 * p.2.2 - L1 * w₁.2.2) (q12 * p.2.2 - L1 * w₂.2.2 - L2 * w₁.2.2) (q22 * p.2.2 - L2 * w₂.2.2) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_evalInt_eq_zero
    intro u0 v0
    have hev0 := evalInt_conicProjectPoly a b c d' e f p w₁ w₂ u0 v0
    rw [hcp] at hev0; dsimp only at hev0
    have hev := congrArg (fun t => t.2.2) hev0
    simp only [evalInt, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mkQ] at hev ⊢
    rw [hev]
    simp only [conicProject, ternaryQuad, ternaryQuadPolar, q11, q22, q12, L1, L2]
    ring
  rw [hU_eq, hV_eq, hW_eq]
  simp only [mkQ, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    q11, q22, q12, L1, L2, ternaryQuad, ternaryQuadPolar, Int.coe_castRingHom,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
  refine ⟨by ring, by ring, by ring⟩

/-- Exact algebraic inversion of `conicProjectPoly` over any commutative ring `R`:
given `p ≠ (0, 0, 0)` with `Q(p) = 0`, there exist explicit integer linear forms `(u_form, v_form)`
in `(X, Y, Z)` and a nonzero integer coordinate `p_c` such that for any `(X, Y, Z) ∈ R³`,
evaluating `(U, V, W)` at `(u, v)` equals `(-p_c * B_Q(p, (X, Y, Z))) * (X, Y, Z)` modulo `Q(X, Y, Z)`. -/
private lemma conicProjectPoly_eval_mod_Q {R : Type*} [CommRing R]
    (a b c d' e f : ℤ) (p : ℤ × ℤ × ℤ) (hp_ne : p ≠ (0, 0, 0))
    (hp : ternaryQuad a b c d' e f p = 0) (X Y Z : R)
    (hQ : (a : R) * X * X + (b : R) * X * Y + (c : R) * Y * Y +
          (d' : R) * X * Z + (e : R) * Y * Z + (f : R) * Z * Z = 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    let Bpq : R := 2 * (a : R) * (p.1 : R) * X + (b : R) * ((p.1 : R) * Y + (p.2.1 : R) * X) +
                   2 * (c : R) * (p.2.1 : R) * Y + (d' : R) * ((p.1 : R) * Z + (p.2.2 : R) * X) +
                   (e : R) * ((p.2.1 : R) * Z + (p.2.2 : R) * Y) + 2 * (f : R) * (p.2.2 : R) * Z
    let (u, v, pc) : R × R × ℤ :=
      if p.1 ≠ 0 then
        ((p.1 : R) * Y - (p.2.1 : R) * X, (p.1 : R) * Z - (p.2.2 : R) * X, p.1)
      else if p.2.1 ≠ 0 then
        ((p.2.1 : R) * X, (p.2.1 : R) * Z - (p.2.2 : R) * Y, p.2.1)
      else
        ((p.2.2 : R) * X, (p.2.2 : R) * Y, p.2.2)
    pc ≠ 0 ∧
    MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] U = -((pc : R) ^ 2 * Bpq) * X ∧
    MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] V = -((pc : R) ^ 2 * Bpq) * Y ∧
    MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] W = -((pc : R) ^ 2 * Bpq) * Z := by
  rcases p with ⟨x₀, y₀, z₀⟩
  have hpR : (a : R) * x₀ * x₀ + (b : R) * x₀ * y₀ + (c : R) * y₀ * y₀ +
      (d' : R) * x₀ * z₀ + (e : R) * y₀ * z₀ + (f : R) * z₀ * z₀ = 0 := by
    have h := congrArg (Int.castRingHom R) hp
    simp only [ternaryQuad, map_add, map_mul, map_pow, map_zero, Int.coe_castRingHom] at h
    linear_combination h
  unfold conicDirectionBasis
  by_cases hx : x₀ ≠ 0
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
    have hev := eval₂_conicProjectPoly_ring a b c d' e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1)
      ((x₀ : R) * Y - (y₀ : R) * X) ((x₀ : R) * Z - (z₀ : R) * X)
    rcases hcp : conicProjectPoly a b c d' e f (x₀, y₀, z₀) (0, 1, 0) (0, 0, 1) with ⟨U, V, W⟩
    rw [hcp] at hev
    dsimp only at hev ⊢
    rcases hev with ⟨hU, hV, hW⟩
    simp only [Int.coe_castRingHom, Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add,
      add_zero] at hU hV hW
    refine ⟨trivial, ?_, ?_, ?_⟩
    · linear_combination hU + (x₀ : R) * X * X * hpR + (x₀ : R) * (x₀ : R) * (x₀ : R) * hQ
    · linear_combination hV + (2 * X * (x₀ : R) * Y - X * X * (y₀ : R)) * hpR +
        (x₀ : R) * (x₀ : R) * (y₀ : R) * hQ
    · linear_combination hW + (2 * X * (x₀ : R) * Z - X * X * (z₀ : R)) * hpR +
        (x₀ : R) * (x₀ : R) * (z₀ : R) * hQ
  · push Not at hx
    subst hx
    by_cases hy : y₀ ≠ 0
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true]
      have hev := eval₂_conicProjectPoly_ring a b c d' e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1)
        ((y₀ : R) * X) ((y₀ : R) * Z - (z₀ : R) * Y)
      rcases hcp : conicProjectPoly a b c d' e f (0, y₀, z₀) (1, 0, 0) (0, 0, 1) with ⟨U, V, W⟩
      rw [hcp] at hev
      dsimp only at hev ⊢
      rcases hev with ⟨hU, hV, hW⟩
      simp only [Int.coe_castRingHom, Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add,
        add_zero] at hU hV hW hpR ⊢
      refine ⟨trivial, ?_, ?_, ?_⟩
      · linear_combination hU + (2 * Y * (y₀ : R) * X) * hpR
      · linear_combination hV + ((y₀ : R) * Y * Y) * hpR + (y₀ : R) * (y₀ : R) * (y₀ : R) * hQ
      · linear_combination hW + (2 * Y * (y₀ : R) * Z - Y * Y * (z₀ : R)) * hpR +
          (y₀ : R) * (y₀ : R) * (z₀ : R) * hQ
    · push Not at hy
      subst hy
      have hz : z₀ ≠ 0 := fun hz0 => hp_ne (by simp [hz0])
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      have hev := eval₂_conicProjectPoly_ring a b c d' e f (0, 0, z₀) (1, 0, 0) (0, 1, 0)
        ((z₀ : R) * X) ((z₀ : R) * Y)
      rcases hcp : conicProjectPoly a b c d' e f (0, 0, z₀) (1, 0, 0) (0, 1, 0) with ⟨U, V, W⟩
      rw [hcp] at hev
      dsimp only at hev ⊢
      rcases hev with ⟨hU, hV, hW⟩
      simp only [Int.coe_castRingHom, Int.cast_zero, Int.cast_one, mul_zero, mul_one, zero_add,
        add_zero] at hU hV hW hpR ⊢
      refine ⟨hz, ?_, ?_, ?_⟩
      · linear_combination hU + (2 * Z * (z₀ : R) * X) * hpR
      · linear_combination hV + (2 * Z * (z₀ : R) * Y) * hpR
      · linear_combination hW + ((z₀ : R) * Z * Z) * hpR + (z₀ : R) * (z₀ : R) * (z₀ : R) * hQ

private lemma eval₂_homog_scale_ring {R : Type*} [CommRing R]
    {L : IntTernPoly} {m : ℕ} (hL : L.IsHomogeneous m) (s X Y Z : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![s * X, s * Y, s * Z] L =
      s ^ m * MvPolynomial.eval₂ (Int.castRingHom R) ![X, Y, Z] L := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_pow]
  have hdeg : e 0 + e 1 + e 2 = m := by
    have hmem := hL (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hmem
  have hspow : s ^ e 0 * s ^ e 1 * s ^ e 2 = s ^ m := by
    rw [← pow_add, ← pow_add, hdeg]
  calc (Int.castRingHom R) (L.coeff e) * (s ^ e 0 * X ^ e 0 * (s ^ e 1 * Y ^ e 1) * (s ^ e 2 * Z ^ e 2))
      = (s ^ e 0 * s ^ e 1 * s ^ e 2) * ((Int.castRingHom R) (L.coeff e) * (X ^ e 0 * Y ^ e 1 * Z ^ e 2)) := by
          ring
    _ = s ^ m * ((Int.castRingHom R) (L.coeff e) * (X ^ e 0 * Y ^ e 1 * Z ^ e 2)) := by rw [hspow]

private lemma eval₂_pullback3_ring {R : Type*} [CommRing R]
    (L : IntTernPoly) (U V W : IntBivPoly) (u v : R) :
    MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] (pullback3 L U V W) =
      MvPolynomial.eval₂ (Int.castRingHom R)
        ![MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] U,
          MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] V,
          MvPolynomial.eval₂ (Int.castRingHom R) ![u, v] W] L := by
  unfold pullback3
  induction L using MvPolynomial.induction_on with
  | C n =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp only [map_mul, MvPolynomial.eval₂_mul, hp, MvPolynomial.aeval_X,
      MvPolynomial.eval₂_X] <;> rfl

private lemma dehomog3_compose3 (L P₀ P₁ P₂ : IntTernPoly) :
    dehomog3 ((compose3 L P₀ P₁ P₂).map (Int.castRingHom QbarA)) =
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarA))
        ![dehomog3 (P₀.map (Int.castRingHom QbarA)),
          dehomog3 (P₁.map (Int.castRingHom QbarA)),
          dehomog3 (P₂.map (Int.castRingHom QbarA))] L := by
  unfold compose3
  induction L using MvPolynomial.induction_on with
  | C n =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      Int.coe_castRingHom, dehomog3_C, MvPolynomial.eval₂_C]
    exact (map_intCast (MvPolynomial.C : QbarA →+* MvPolynomial (Fin 2) QbarA) n).symm
  | add p q hp hq =>
    simp only [map_add, dehomog3_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp only [map_mul, dehomog3_mul, MvPolynomial.eval₂_mul, hp,
      MvPolynomial.aeval_X, MvPolynomial.eval₂_X] <;> rfl

/-- If a homogeneous ternary form `L` vanishes on the conic parametrization `(U, V, W)`
(i.e. `pullback3 L U V W = 0`), then `toAlgClosure g` divides `dehomog3 (compose3 L P₀ P₁ P₂)`. -/
theorem dvd_compose3_of_pullback3_eq_zero
    {g : IntBivPoly} {d m : ℕ} (hg : IsAbsIrreducible g) (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q L : IntTernPoly} (hL_hom : L.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hpull0 :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 L U V W = 0) :
    toAlgClosure g ∣ dehomog3 ((compose3 L P₀ P₁ P₂).map (Int.castRingHom QbarA)) := by
  have hns : IsNonsingularConicPoint a b c d' e f p :=
    nonsingular_conicPoint_of_linIndep_mod_g hg hd hQ_ne hQ_rel hli_mod hp_ne hp_zero
  -- Work in the quotient ring `R = MvPolynomial (Fin 2) QbarA ⧸ Ideal.span {toAlgClosure g}`.
  let I : Ideal (MvPolynomial (Fin 2) QbarA) := Ideal.span {toAlgClosure g}
  let π : MvPolynomial (Fin 2) QbarA →+* (MvPolynomial (Fin 2) QbarA ⧸ I) := Ideal.Quotient.mk I
  let p₀ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₀.map (Int.castRingHom QbarA))
  let p₁ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₁.map (Int.castRingHom QbarA))
  let p₂ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₂.map (Int.castRingHom QbarA))
  have hQ_quot : (a : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀ * π p₀ +
      (b : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀ * π p₁ +
      (c : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁ * π p₁ +
      (d' : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀ * π p₂ +
      (e : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁ * π p₂ +
      (f : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ * π p₂ = 0 := by
    have hmap := congrArg (fun P => π (dehomog3 (P.map (Int.castRingHom QbarA)))) hQ_rel
    simp only [map_add, map_mul, dehomog3_add, dehomog3_mul, MvPolynomial.map_C,
      Int.coe_castRingHom, dehomog3_C, dehomog3_homogBiv g hd] at hmap
    have hg0 : π (toAlgClosure g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [hg0, zero_mul] at hmap
    have hπC : ∀ n : ℤ, π (MvPolynomial.C (n : QbarA)) = (n : MvPolynomial (Fin 2) QbarA ⧸ I) := by
      intro n; simp [map_intCast]
    simp only [hπC] at hmap
    linear_combination hmap
  have hcon := conicProjectPoly_eval_mod_Q a b c d' e f p hp_ne hp_zero (π p₀) (π p₁) (π p₂) hQ_quot
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hpull0 hcon
  dsimp only at hpull0 hcon
  rw [hcp] at hpull0 hcon
  dsimp only at hpull0 hcon
  set Bpq_poly : MvPolynomial (Fin 2) QbarA :=
    MvPolynomial.C ((2 * a * p.1 + b * p.2.1 + d' * p.2.2 : ℤ) : QbarA) * p₀ +
    MvPolynomial.C ((b * p.1 + 2 * c * p.2.1 + e * p.2.2 : ℤ) : QbarA) * p₁ +
    MvPolynomial.C ((d' * p.1 + e * p.2.1 + 2 * f * p.2.2 : ℤ) : QbarA) * p₂
  set uvpc :=
    if p.1 ≠ 0 then
      ((p.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁ - (p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀,
       (p.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ - (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀, p.1)
    else if p.2.1 ≠ 0 then
      ((p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀,
       (p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ - (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁, p.2.1)
    else
      ((p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀,
       (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁, p.2.2)
  rcases hcon with ⟨hpc_ne, hU_eq, hV_eq, hW_eq⟩
  -- Evaluate `pullback3 L U V W = 0` at `(uvpc.1, uvpc.2.1)` in the quotient ring.
  have hev0 : MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarA ⧸ I))
      ![uvpc.1, uvpc.2.1] (pullback3 L U V W) = 0 := by
    rw [hpull0, MvPolynomial.eval₂_zero]
  rw [eval₂_pullback3_ring, hU_eq, hV_eq, hW_eq, eval₂_homog_scale_ring hL_hom] at hev0
  have hBpq_eq : 2 * (a : MvPolynomial (Fin 2) QbarA ⧸ I) * (p.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀ +
      (b : MvPolynomial (Fin 2) QbarA ⧸ I) * ((p.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁ +
        (p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀) +
      2 * (c : MvPolynomial (Fin 2) QbarA ⧸ I) * (p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁ +
      (d' : MvPolynomial (Fin 2) QbarA ⧸ I) * ((p.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ +
        (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₀) +
      (e : MvPolynomial (Fin 2) QbarA ⧸ I) * ((p.2.1 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ +
        (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₁) +
      2 * (f : MvPolynomial (Fin 2) QbarA ⧸ I) * (p.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) * π p₂ =
      π Bpq_poly := by
    dsimp only [Bpq_poly]
    have hπC : ∀ n : ℤ, π (MvPolynomial.C (n : QbarA)) = (n : MvPolynomial (Fin 2) QbarA ⧸ I) := by
      intro n; simp [map_intCast]
    simp only [map_add, map_mul]
    rw [hπC, hπC, hπC]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  rw [hBpq_eq] at hev0
  have hev_L : MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) QbarA ⧸ I))
      ![π p₀, π p₁, π p₂] L =
      π (dehomog3 ((compose3 L P₀ P₁ P₂).map (Int.castRingHom QbarA))) := by
    rw [dehomog3_compose3]
    have hcomp : π.comp (Int.castRingHom (MvPolynomial (Fin 2) QbarA)) =
        Int.castRingHom (MvPolynomial (Fin 2) QbarA ⧸ I) := by
      apply RingHom.ext; intro n; simp
    rw [MvPolynomial.hom_eval₂, hcomp]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hev_L] at hev0
  have hprod_mem : (-(MvPolynomial.C (uvpc.2.2 : QbarA) ^ 2 * Bpq_poly)) ^ m *
      dehomog3 ((compose3 L P₀ P₁ P₂).map (Int.castRingHom QbarA)) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hπC : π (MvPolynomial.C (uvpc.2.2 : QbarA)) = (uvpc.2.2 : MvPolynomial (Fin 2) QbarA ⧸ I) := by
      simp [map_intCast]
    simpa [map_mul, map_pow, map_neg, hπC] using hev0
  have hprod_dvd : toAlgClosure g ∣
      (-(MvPolynomial.C (uvpc.2.2 : QbarA) ^ 2 * Bpq_poly)) ^ m *
      dehomog3 ((compose3 L P₀ P₁ P₂).map (Int.castRingHom QbarA)) :=
    Ideal.mem_span_singleton.mp hprod_mem
  have hg_prime : Prime (toAlgClosure g) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  rcases hg_prime.dvd_or_dvd hprod_dvd with hpow | hres
  · exfalso
    have hlin := hg_prime.dvd_of_dvd_pow hpow
    have hlin' : toAlgClosure g ∣ (-MvPolynomial.C (uvpc.2.2 : QbarA) ^ 2) * Bpq_poly := by
      simpa [neg_mul] using hlin
    have hpcQ : (uvpc.2.2 : QbarA) ≠ 0 := Int.cast_ne_zero.mpr hpc_ne
    have hunit : IsUnit (-MvPolynomial.C (uvpc.2.2 : QbarA) ^ 2 : MvPolynomial (Fin 2) QbarA) :=
      ((IsUnit.map MvPolynomial.C (Ne.isUnit hpcQ)).pow 2).neg
    rcases hunit.exists_left_inv with ⟨u, hu⟩
    have hB_dvd : toAlgClosure g ∣ Bpq_poly := by
      have := dvd_mul_of_dvd_right hlin' u
      rwa [← mul_assoc, hu, one_mul] at this
    have hB_dehom : Bpq_poly = dehomog3 (
        MvPolynomial.C ((2 * a * p.1 + b * p.2.1 + d' * p.2.2 : ℤ) : QbarA) * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C ((b * p.1 + 2 * c * p.2.1 + e * p.2.2 : ℤ) : QbarA) * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C ((d' * p.1 + e * p.2.1 + 2 * f * p.2.2 : ℤ) : QbarA) * P₂.map (Int.castRingHom QbarA)) := by
      simp [Bpq_poly, dehomog3, p₀, p₁, p₂]
    rw [hB_dehom] at hB_dvd
    rcases hli_mod _ _ _ hB_dvd with ⟨h0, h1, h2⟩
    rcases hns.2 with hg0 | hg1 | hg2
    · exact hg0 (Int.cast_eq_zero.mp h0)
    · exact hg1 (Int.cast_eq_zero.mp h1)
    · exact hg2 (Int.cast_eq_zero.mp h2)
  · exact hres

private lemma eval_bivEquivQbar_swap (x₀ y₀ : QbarA) (P : MvPolynomial (Fin 2) QbarA) :
    ((bivEquivQbar (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1) P)).map
      (Polynomial.evalRingHom x₀)).eval y₀ = MvPolynomial.eval ![x₀, y₀] P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, bivEquivQbar_C,
      Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    congr 1
    fin_cases i
    · change ((bivEquivQbar (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0))).map
        (Polynomial.evalRingHom x₀)).eval y₀ = MvPolynomial.eval ![x₀, y₀] (MvPolynomial.X 0)
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_left,
        bivEquivQbar_X1, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, MvPolynomial.eval_X, Matrix.cons_val_zero]
    · change ((bivEquivQbar (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 1))).map
        (Polynomial.evalRingHom x₀)).eval y₀ = MvPolynomial.eval ![x₀, y₀] (MvPolynomial.X 1)
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.swap_apply_right,
        bivEquivQbar_X0, Polynomial.map_X, Polynomial.eval_X, MvPolynomial.eval_X,
        Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Conversely, if `dehomog (pullback3 ψ U V W) ≠ 0` (for homogeneous `ψ` of degree `m`), then
`toAlgClosure g` does not divide `dehomog3 (compose3 ψ P₀ P₁ P₂)`. -/
theorem not_dvd_compose3_of_dehomog_pullback3_ne_zero
    {g : IntBivPoly} {d m : ℕ} (hg : IsAbsIrreducible g) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q ψ : IntTernPoly} (hψ_hom : ψ.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hC_ne :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ U V W) ≠ 0) :
    ¬ (toAlgClosure g ∣ dehomog3 ((compose3 ψ P₀ P₁ P₂).map (Int.castRingHom QbarA))) := by
  intro hdvd_ψ
  have hns : IsNonsingularConicPoint a b c d' e f p :=
    nonsingular_conicPoint_of_linIndep_mod_g hg hd hQ_ne hQ_rel hli_mod hp_ne hp_zero
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_ne; dsimp only at hC_ne; rw [hcp] at hC_ne; dsimp only at hC_ne
  let C : IntBivPoly := pullback3 ψ U V W
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hC_hom : C.IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ_hom hUVW.1 hUVW.2.1 hUVW.2.2
  let cQ : Polynomial QbarA := (dehomog C).map (Int.castRingHom QbarA)
  have hcQ_ne : cQ ≠ 0 := by
    intro h0; apply hC_ne
    exact Polynomial.map_injective (Int.castRingHom QbarA) Int.cast_injective (by simpa [cQ] using h0)
  let S_roots : Finset QbarA := cQ.roots.toFinset
  let p₀ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₀.map (Int.castRingHom QbarA))
  let p₁ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₁.map (Int.castRingHom QbarA))
  let p₂ : MvPolynomial (Fin 2) QbarA := dehomog3 (P₂.map (Int.castRingHom QbarA))
  have hli_p : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ (MvPolynomial.C c₀ * p₀ + MvPolynomial.C c₁ * p₁ + MvPolynomial.C c₂ * p₂) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hdvd; apply hli_mod c₀ c₁ c₂; simpa [dehomog3, p₀, p₁, p₂] using hdvd
  -- Build the linear forms `u_poly`, `v_poly`, and `Bpq_poly` in `(p₀, p₁, p₂)`.
  let u_poly : MvPolynomial (Fin 2) QbarA :=
    if p.1 ≠ 0 then MvPolynomial.C (p.1 : QbarA) * p₁ - MvPolynomial.C (p.2.1 : QbarA) * p₀
    else if p.2.1 ≠ 0 then MvPolynomial.C (p.2.1 : QbarA) * p₀
    else MvPolynomial.C (p.2.2 : QbarA) * p₀
  let v_poly : MvPolynomial (Fin 2) QbarA :=
    if p.1 ≠ 0 then MvPolynomial.C (p.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₀
    else if p.2.1 ≠ 0 then MvPolynomial.C (p.2.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₁
    else MvPolynomial.C (p.2.2 : QbarA) * p₁
  let Bpq_poly : MvPolynomial (Fin 2) QbarA :=
    MvPolynomial.C ((2 * a * p.1 + b * p.2.1 + d' * p.2.2 : ℤ) : QbarA) * p₀ +
    MvPolynomial.C ((b * p.1 + 2 * c * p.2.1 + e * p.2.2 : ℤ) : QbarA) * p₁ +
    MvPolynomial.C ((d' * p.1 + e * p.2.1 + 2 * f * p.2.2 : ℤ) : QbarA) * p₂
  have hndvd_v : ¬ (toAlgClosure g ∣ v_poly) := by
    intro hdvd
    dsimp only [v_poly] at hdvd
    by_cases hx : p.1 ≠ 0
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hdvd
      have hrew : MvPolynomial.C (p.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₀ =
          MvPolynomial.C (-(p.2.2 : QbarA)) * p₀ + MvPolynomial.C 0 * p₁ + MvPolynomial.C (p.1 : QbarA) * p₂ := by
        simp only [map_neg, map_zero, zero_mul, add_zero]; ring
      rw [hrew] at hdvd
      exact hx (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.2)
    · push Not at hx
      by_cases hy : p.2.1 ≠ 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true] at hdvd
        have hrew : MvPolynomial.C (p.2.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₁ =
            MvPolynomial.C 0 * p₀ + MvPolynomial.C (-(p.2.2 : QbarA)) * p₁ + MvPolynomial.C (p.2.1 : QbarA) * p₂ := by
          simp only [map_neg, map_zero, zero_mul, zero_add]; ring
        rw [hrew] at hdvd
        exact hy (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.2)
      · push Not at hy
        have hz : p.2.2 ≠ 0 := fun hz0 => hp_ne (Prod.ext hx (Prod.ext hy hz0))
        simp only [hx, hy, ne_eq, not_true_eq_false, ↓reduceIte] at hdvd
        have hrew : MvPolynomial.C (p.2.2 : QbarA) * p₁ =
            MvPolynomial.C 0 * p₀ + MvPolynomial.C (p.2.2 : QbarA) * p₁ + MvPolynomial.C 0 * p₂ := by
          simp only [map_zero, zero_mul, zero_add, add_zero]
        rw [hrew] at hdvd
        exact hz (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.1)
  have hndvd_B : ¬ (toAlgClosure g ∣ Bpq_poly) := by
    intro hdvd
    rcases hli_p _ _ _ hdvd with ⟨h0, h1, h2⟩
    rcases hns.2 with hg0 | hg1 | hg2
    · exact hg0 (Int.cast_eq_zero.mp h0)
    · exact hg1 (Int.cast_eq_zero.mp h1)
    · exact hg2 (Int.cast_eq_zero.mp h2)
  have hndvd_ut : ∀ t : QbarA, ¬ (toAlgClosure g ∣ (u_poly - MvPolynomial.C t * v_poly)) := by
    intro t hdvd
    dsimp only [u_poly, v_poly] at hdvd
    by_cases hx : p.1 ≠ 0
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hdvd
      have hrew : MvPolynomial.C (p.1 : QbarA) * p₁ - MvPolynomial.C (p.2.1 : QbarA) * p₀ -
            MvPolynomial.C t * (MvPolynomial.C (p.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₀) =
          MvPolynomial.C (t * p.2.2 - p.2.1) * p₀ + MvPolynomial.C (p.1 : QbarA) * p₁ +
            MvPolynomial.C (-(t * p.1)) * p₂ := by
        simp only [map_sub, map_neg, map_mul]; ring
      rw [hrew] at hdvd
      exact hx (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.1)
    · push Not at hx
      by_cases hy : p.2.1 ≠ 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true] at hdvd
        have hrew : MvPolynomial.C (p.2.1 : QbarA) * p₀ -
              MvPolynomial.C t * (MvPolynomial.C (p.2.1 : QbarA) * p₂ - MvPolynomial.C (p.2.2 : QbarA) * p₁) =
            MvPolynomial.C (p.2.1 : QbarA) * p₀ + MvPolynomial.C (t * p.2.2) * p₁ +
              MvPolynomial.C (-(t * p.2.1)) * p₂ := by
          simp only [map_neg, map_mul]; ring
        rw [hrew] at hdvd
        exact hy (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).1)
      · push Not at hy
        have hz : p.2.2 ≠ 0 := fun hz0 => hp_ne (Prod.ext hx (Prod.ext hy hz0))
        simp only [hx, hy, ne_eq, not_true_eq_false, ↓reduceIte] at hdvd
        have hrew : MvPolynomial.C (p.2.2 : QbarA) * p₀ - MvPolynomial.C t * (MvPolynomial.C (p.2.2 : QbarA) * p₁) =
            MvPolynomial.C (p.2.2 : QbarA) * p₀ + MvPolynomial.C (-(t * p.2.2)) * p₁ + MvPolynomial.C 0 * p₂ := by
          simp only [map_neg, map_mul, map_zero, zero_mul, add_zero]; ring
        rw [hrew] at hdvd
        exact hz (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).1)
  let Bad : MvPolynomial (Fin 2) QbarA :=
    v_poly * Bpq_poly * ∏ t ∈ S_roots, (u_poly - MvPolynomial.C t * v_poly)
  have hg_prime : Prime (toAlgClosure g) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hndvd_Bad : ¬ (toAlgClosure g ∣ Bad) := by
    intro hdvd
    rcases hg_prime.dvd_or_dvd hdvd with hvb | hprod
    · rcases hg_prime.dvd_or_dvd hvb with hv | hB
      · exact hndvd_v hv
      · exact hndvd_B hB
    · obtain ⟨t, _, ht⟩ := hg_prime.exists_mem_finset_dvd hprod
      exact hndvd_ut t ht
  obtain ⟨U_b, V_b, D, hD_ne, hbez⟩ := exists_elim_Y_of_not_dvd hg hdegY hndvd_Bad
  -- Pick `x₀ ∈ QbarA` where `D(x₀) ≠ 0` and the leading `Y`-coefficient of `g(x₀, Y)` is nonzero.
  let gY : Polynomial (Polynomial QbarA) :=
    (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1) |>.trans bivEquivQbar) (toAlgClosure g)
  have hgY_deg : 1 ≤ gY.natDegree := by
    -- `gY.natDegree = g.degreeOf 1 ≥ 1`
    have hswap : (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1) (toAlgClosure g)).degreeOf 0 =
        (toAlgClosure g).degreeOf 1 := by
      let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hσ_inv : ∀ m : Fin 2 →₀ ℕ, (m.mapDomain σ).mapDomain σ = m := by
        intro m; ext i
        have hcomp : σ ∘ σ = id := by ext j; fin_cases j <;> rfl
        have h1 := Finsupp.mapDomain_comp (f := σ) (g := σ) (v := m)
        rw [hcomp, Finsupp.mapDomain_id] at h1
        exact congrArg (fun f => f i) h1.symm
      have hcoeff : ∀ m : Fin 2 →₀ ℕ,
          (MvPolynomial.renameEquiv QbarA σ (toAlgClosure g)).coeff m =
            (toAlgClosure g).coeff (m.mapDomain σ) := by
        intro m
        change (MvPolynomial.rename σ (toAlgClosure g)).coeff m = _
        conv_lhs => rw [← hσ_inv m]
        exact MvPolynomial.coeff_rename_mapDomain σ σ.injective (toAlgClosure g) (m.mapDomain σ)
      simp only [MvPolynomial.degreeOf_eq_sup]
      apply le_antisymm
      · apply Finset.sup_le; intro m hm
        have hm' : m.mapDomain σ ∈ (toAlgClosure g).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢; rwa [hcoeff m] at hm
        have hval : m 0 = (m.mapDomain σ) 1 := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
          simp [σ]
        rw [hval]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
      · apply Finset.sup_le; intro m hm
        let m' := m.mapDomain σ
        have hm' : m' ∈ (MvPolynomial.renameEquiv QbarA σ (toAlgClosure g)).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [hcoeff m', hσ_inv m]; exact hm
        have hval : m 1 = m' 0 := by
          dsimp only [m']
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
          simp [σ]
        rw [hval]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
    have hdeg_toAlg : (toAlgClosure g).degreeOf 1 = g.degreeOf 1 := by
      unfold toAlgClosure
      simp only [MvPolynomial.degreeOf_eq_sup]
      apply le_antisymm
      · apply Finset.sup_le; intro m hm
        have hm' : m ∈ g.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          intro h0; exact hm (by rw [MvPolynomial.coeff_map, h0, map_zero])
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
      · apply Finset.sup_le; intro m hm
        have hm' : m ∈ (MvPolynomial.map (Int.castRingHom QbarA) g).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_map]; exact Int.cast_ne_zero.mpr hm
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
    dsimp only [gY]
    rw [AlgEquiv.trans_apply, natDegree_bivEquivQbar, hswap, hdeg_toAlg]
    exact hdegY
  have hgY_ne : gY ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hgY_deg; omega
  have hlc_ne : gY.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgY_ne
  let Avoid : Polynomial QbarA := D * gY.leadingCoeff
  have hAvoid_ne : Avoid ≠ 0 := mul_ne_zero hD_ne hlc_ne
  obtain ⟨x₀, hx₀_ne⟩ : ∃ x₀ : QbarA, Avoid.eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Set.univ : Set QbarA) ⊆ ↑Avoid.roots.toFinset := by
      intro x _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hAvoid_ne]
      exact hall x
    exact Set.infinite_univ (Avoid.roots.toFinset.finite_toSet.subset hsub)
  have hDx₀ : D.eval x₀ ≠ 0 := (mul_ne_zero_iff.mp (by simpa [Avoid] using hx₀_ne)).1
  have hlcx₀ : gY.leadingCoeff.eval x₀ ≠ 0 := (mul_ne_zero_iff.mp (by simpa [Avoid] using hx₀_ne)).2
  let gx₀ : Polynomial QbarA := gY.map (Polynomial.evalRingHom x₀)
  have hgx₀_deg : gx₀.degree ≠ 0 := by
    have hcoeff : gx₀.coeff gY.natDegree ≠ 0 := by
      rw [Polynomial.coeff_map]; exact hlcx₀
    have hle : gY.natDegree ≤ gx₀.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff
    have hne0 : gx₀ ≠ 0 := fun h0 => hcoeff (by rw [h0, Polynomial.coeff_zero])
    rw [Polynomial.degree_eq_natDegree hne0]
    intro h0
    have hnd0 : gx₀.natDegree = 0 := WithBot.coe_eq_coe.mp (by simpa using h0)
    omega
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root gx₀ hgx₀_deg
  have hg_xy : MvPolynomial.eval ![x₀, y₀] (toAlgClosure g) = 0 := by
    rw [← eval_bivEquivQbar_swap x₀ y₀ (toAlgClosure g)]
    exact hy₀
  have hBad_ne : MvPolynomial.eval ![x₀, y₀] Bad ≠ 0 := by
    have hev := congrArg (MvPolynomial.eval ![x₀, y₀]) hbez
    simp only [map_add, map_mul, hg_xy, mul_zero, zero_add] at hev
    have hD_ev : MvPolynomial.eval ![x₀, y₀] (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) D) = D.eval x₀ := by
      have h1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x₀, y₀]) (MvPolynomial.X (0 : Fin 2)) D
      simpa [MvPolynomial.aeval_eq_eval] using h1.symm
    rw [hD_ev] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact hDx₀ hev.symm
  -- Extract nonvanishing of `v_poly`, `Bpq_poly`, and `u_poly - t * v_poly` at `(x₀, y₀)`.
  have hv_ne : MvPolynomial.eval ![x₀, y₀] v_poly ≠ 0 := by
    intro h0; apply hBad_ne; simp [Bad, h0]
  have hB_ne : MvPolynomial.eval ![x₀, y₀] Bpq_poly ≠ 0 := by
    intro h0; apply hBad_ne; simp [Bad, h0]
  have hnot_root : MvPolynomial.eval ![x₀, y₀] u_poly / MvPolynomial.eval ![x₀, y₀] v_poly ∉ S_roots := by
    intro hmem
    apply hBad_ne
    dsimp only [Bad]
    rw [map_mul, map_mul, map_prod]
    have hfac0 : MvPolynomial.eval ![x₀, y₀]
        (u_poly - MvPolynomial.C (MvPolynomial.eval ![x₀, y₀] u_poly / MvPolynomial.eval ![x₀, y₀] v_poly) * v_poly) = 0 := by
      simp [div_mul_cancel₀ _ hv_ne]
    rw [Finset.prod_eq_zero hmem hfac0, mul_zero]
  -- Evaluate `Q(p₀(x₀,y₀), p₁(x₀,y₀), p₂(x₀,y₀)) = 0` and apply `conicProjectPoly_eval_mod_Q`.
  let q₀ : QbarA := MvPolynomial.eval ![x₀, y₀] p₀
  let q₁ : QbarA := MvPolynomial.eval ![x₀, y₀] p₁
  let q₂ : QbarA := MvPolynomial.eval ![x₀, y₀] p₂
  have hQ_q : (a : QbarA) * q₀ * q₀ + (b : QbarA) * q₀ * q₁ + (c : QbarA) * q₁ * q₁ +
      (d' : QbarA) * q₀ * q₂ + (e : QbarA) * q₁ * q₂ + (f : QbarA) * q₂ * q₂ = 0 := by
    have hmap := congrArg (fun P => MvPolynomial.eval ![x₀, y₀] (dehomog3 (P.map (Int.castRingHom QbarA)))) hQ_rel
    simp only [map_add, map_mul, dehomog3_add, dehomog3_mul, MvPolynomial.map_C,
      Int.coe_castRingHom, dehomog3_C, dehomog3_homogBiv g hd, MvPolynomial.eval_C,
      hg_xy, zero_mul] at hmap
    linear_combination hmap
  have hcon := conicProjectPoly_eval_mod_Q a b c d' e f p hp_ne hp_zero q₀ q₁ q₂ hQ_q
  rw [hdir] at hcon; dsimp only at hcon; rw [hcp] at hcon; dsimp only at hcon
  rcases hcon with ⟨hpc_ne, hU_eq, hV_eq, hW_eq⟩
  let u₀ : QbarA := MvPolynomial.eval ![x₀, y₀] u_poly
  let v₀ : QbarA := MvPolynomial.eval ![x₀, y₀] v_poly
  have hu₀_eq : u₀ = (if p.1 ≠ 0 then (p.1 : QbarA) * q₁ - (p.2.1 : QbarA) * q₀
      else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₀ else (p.2.2 : QbarA) * q₀) := by
    dsimp only [u₀, u_poly, q₀, q₁]; split_ifs <;> simp
  have hv₀_eq : v₀ = (if p.1 ≠ 0 then (p.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₀
      else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₁ else (p.2.2 : QbarA) * q₁) := by
    dsimp only [v₀, v_poly, q₀, q₁, q₂]; split_ifs <;> simp
  have hC_u0v0 : MvPolynomial.eval₂ (Int.castRingHom QbarA) ![u₀, v₀] C = 0 := by
    rw [hu₀_eq, hv₀_eq]
    dsimp only [C]
    have hU_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarA)
        ![if p.1 ≠ 0 then (p.1 : QbarA) * q₁ - (p.2.1 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₀ else (p.2.2 : QbarA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₁ else (p.2.2 : QbarA) * q₁] U =
        -((if p.1 ≠ 0 then (p.1 : QbarA) else if p.2.1 ≠ 0 then (p.2.1 : QbarA) else (p.2.2 : QbarA)) ^ 2 *
          (2 * (a : QbarA) * (p.1 : QbarA) * q₀ + (b : QbarA) * ((p.1 : QbarA) * q₁ + (p.2.1 : QbarA) * q₀) +
           2 * (c : QbarA) * (p.2.1 : QbarA) * q₁ + (d' : QbarA) * ((p.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₀) +
           (e : QbarA) * ((p.2.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₁) + 2 * (f : QbarA) * (p.2.2 : QbarA) * q₂)) * q₀ := by
      convert hU_eq using 2
      · ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
      · congr 2; split_ifs <;> rfl
    have hV_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarA)
        ![if p.1 ≠ 0 then (p.1 : QbarA) * q₁ - (p.2.1 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₀ else (p.2.2 : QbarA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₁ else (p.2.2 : QbarA) * q₁] V =
        -((if p.1 ≠ 0 then (p.1 : QbarA) else if p.2.1 ≠ 0 then (p.2.1 : QbarA) else (p.2.2 : QbarA)) ^ 2 *
          (2 * (a : QbarA) * (p.1 : QbarA) * q₀ + (b : QbarA) * ((p.1 : QbarA) * q₁ + (p.2.1 : QbarA) * q₀) +
           2 * (c : QbarA) * (p.2.1 : QbarA) * q₁ + (d' : QbarA) * ((p.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₀) +
           (e : QbarA) * ((p.2.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₁) + 2 * (f : QbarA) * (p.2.2 : QbarA) * q₂)) * q₁ := by
      convert hV_eq using 2
      · ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
      · congr 2; split_ifs <;> rfl
    have hW_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarA)
        ![if p.1 ≠ 0 then (p.1 : QbarA) * q₁ - (p.2.1 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₀ else (p.2.2 : QbarA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarA) * q₂ - (p.2.2 : QbarA) * q₁ else (p.2.2 : QbarA) * q₁] W =
        -((if p.1 ≠ 0 then (p.1 : QbarA) else if p.2.1 ≠ 0 then (p.2.1 : QbarA) else (p.2.2 : QbarA)) ^ 2 *
          (2 * (a : QbarA) * (p.1 : QbarA) * q₀ + (b : QbarA) * ((p.1 : QbarA) * q₁ + (p.2.1 : QbarA) * q₀) +
           2 * (c : QbarA) * (p.2.1 : QbarA) * q₁ + (d' : QbarA) * ((p.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₀) +
           (e : QbarA) * ((p.2.1 : QbarA) * q₂ + (p.2.2 : QbarA) * q₁) + 2 * (f : QbarA) * (p.2.2 : QbarA) * q₂)) * q₂ := by
      convert hW_eq using 2
      · ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
      · congr 2; split_ifs <;> rfl
    rw [eval₂_pullback3_ring, hU_eq', hV_eq', hW_eq', eval₂_homog_scale_ring hψ_hom]
    have hψ_q0 : MvPolynomial.eval₂ (Int.castRingHom QbarA) ![q₀, q₁, q₂] ψ = 0 := by
      have h1 : MvPolynomial.eval₂ (Int.castRingHom QbarA) ![q₀, q₁, q₂] ψ =
          MvPolynomial.eval ![x₀, y₀] (dehomog3 ((compose3 ψ P₀ P₁ P₂).map (Int.castRingHom QbarA))) := by
        rw [dehomog3_compose3]
        have hcomp : (MvPolynomial.eval ![x₀, y₀]).comp (Int.castRingHom (MvPolynomial (Fin 2) QbarA)) =
            Int.castRingHom QbarA := by
          apply RingHom.ext; intro n; simp
        rw [MvPolynomial.hom_eval₂, hcomp]
        congr 1; ext i; fin_cases i <;> rfl
      rw [h1]
      rcases hdvd_ψ with ⟨r, hr⟩
      rw [hr, map_mul, hg_xy, zero_mul]
    rw [hψ_q0, mul_zero]
  -- Deduce `cQ.eval (u₀ / v₀) = 0`, contradicting `u₀ / v₀ ∉ S_roots`.
  have hcQ_zero : cQ.eval (u₀ / v₀) = 0 := by
    have hscale : MvPolynomial.eval₂ (Int.castRingHom QbarA) ![u₀, v₀] C =
        v₀ ^ (2 * m) * cQ.eval (u₀ / v₀) := by
      have hdehom : cQ.eval (u₀ / v₀) = MvPolynomial.eval₂ (Int.castRingHom QbarA) ![u₀ / v₀, 1] C := by
        dsimp only [cQ]
        unfold dehomog
        have hcomp : (Polynomial.evalRingHom (u₀ / v₀)).comp
            ((Polynomial.mapRingHom (Int.castRingHom QbarA)).comp (Int.castRingHom ℤ[X])) =
            Int.castRingHom QbarA := by
          apply RingHom.ext; intro n; simp
        change Polynomial.evalRingHom (u₀ / v₀) (Polynomial.mapRingHom (Int.castRingHom QbarA)
          (MvPolynomial.eval₂ (Int.castRingHom ℤ[X]) ![Polynomial.X, 1] C)) = _
        rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hcomp]
        congr 1; ext i; fin_cases i <;> simp
      rw [hdehom]
      have hvec : ![u₀, v₀] = ![v₀ * (u₀ / v₀), v₀ * 1] := by
        ext i; fin_cases i
        · exact (mul_div_cancel₀ u₀ hv_ne).symm
        · exact (mul_one v₀).symm
      rw [hvec, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      have hdeg : e 0 + e 1 = 2 * m := by
        have hmem := hC_hom (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
      have hpow : v₀ ^ e 0 * v₀ ^ e 1 = v₀ ^ (2 * m) := by rw [← pow_add, hdeg]
      calc (Int.castRingHom QbarA) (C.coeff e) *
            (v₀ ^ e 0 * (u₀ / v₀) ^ e 0 * (v₀ ^ e 1 * 1 ^ e 1))
          = (v₀ ^ e 0 * v₀ ^ e 1) *
            ((Int.castRingHom QbarA) (C.coeff e) * ((u₀ / v₀) ^ e 0 * 1 ^ e 1)) := by ring
        _ = v₀ ^ (2 * m) *
            ((Int.castRingHom QbarA) (C.coeff e) * ((u₀ / v₀) ^ e 0 * 1 ^ e 1)) := by rw [hpow]
    rw [hscale] at hC_u0v0
    exact (mul_eq_zero.mp hC_u0v0).resolve_left (pow_ne_zero (2 * m) hv_ne)
  exact hnot_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hcQ_ne).mpr hcQ_zero))

/-! ### 4. Nonconstancy and Birationality from Step 3 + Step 3b -/

/-- **Nonconstancy**:
Given the Step 3 conic relation, Step 3b left-inverse identities, and `dehomog C ≠ 0`, the
pulled-back parametrization `(A/C, B/C)` is automatically nonconstant on integer points. -/
theorem nonconst_of_adjoint_birational_inverse
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (_hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hψ₀ : ψ₀.IsHomogeneous m) (_hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (_hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hC_dehomog :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ₂ U V W) ≠ 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    let A := pullback3 ψ₀ U V W
    let B := pullback3 ψ₁ U V W
    let C := pullback3 ψ₂ U V W
    ∃ u₁ v₁ u₂ v₂ : ℤ,
      evalInt C u₁ v₁ ≠ 0 ∧ evalInt C u₂ v₂ ≠ 0 ∧
      (evalInt A u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt A u₂ v₂ * evalInt C u₁ v₁ ∨
       evalInt B u₁ v₁ * evalInt C u₂ v₂ ≠ evalInt B u₂ v₂ * evalInt C u₁ v₁) := by
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_dehomog; dsimp only at hC_dehomog; rw [hcp] at hC_dehomog; dsimp only at hC_dehomog
  dsimp only
  rw [hcp]
  dsimp only
  let A := pullback3 ψ₀ U V W
  let B := pullback3 ψ₁ U V W
  let C := pullback3 ψ₂ U V W
  have hC_ne : C ≠ 0 := fun h0 => hC_dehomog (by change dehomog C = 0; rw [h0]; simp [dehomog])
  obtain ⟨u₂, v₂, hc₂_ne⟩ : ∃ u₂ v₂ : ℤ, evalInt C u₂ v₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hC_ne (eq_zero_of_evalInt_eq_zero hall)
  by_contra hconst
  push Not at hconst
  let a₂ : ℤ := evalInt A u₂ v₂
  let b₂ : ℤ := evalInt B u₂ v₂
  let c₂ : ℤ := evalInt C u₂ v₂
  have hAx_zero : pullback3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) U V W = 0 := by
    have hprod0 : C * pullback3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) U V W = 0 := by
      apply eq_zero_of_evalInt_eq_zero
      intro u₁ v₁
      rw [show evalInt (C * pullback3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) U V W) u₁ v₁ =
        evalInt C u₁ v₁ * evalInt (pullback3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) U V W) u₁ v₁ from
        map_mul _ _ _]
      rw [evalInt_pullback3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) U V W u₁ v₁]
      simp only [evalInt3, map_sub, map_mul, MvPolynomial.eval_C]
      have hA_ev : MvPolynomial.eval ![evalInt U u₁ v₁, evalInt V u₁ v₁, evalInt W u₁ v₁] ψ₀ = evalInt A u₁ v₁ :=
        (evalInt_pullback3 ψ₀ U V W u₁ v₁).symm
      have hC_ev : MvPolynomial.eval ![evalInt U u₁ v₁, evalInt V u₁ v₁, evalInt W u₁ v₁] ψ₂ = evalInt C u₁ v₁ :=
        (evalInt_pullback3 ψ₂ U V W u₁ v₁).symm
      rw [hA_ev, hC_ev]
      by_cases hc₁ : evalInt C u₁ v₁ = 0
      · rw [hc₁, zero_mul]
      · have h := (hconst u₁ v₁ u₂ v₂ hc₁ hc₂_ne).1
        have hsub : c₂ * evalInt A u₁ v₁ - a₂ * evalInt C u₁ v₁ = 0 := by linarith
        rw [hsub, mul_zero]
    exact (mul_eq_zero.mp hprod0).resolve_left hC_ne
  have hLx_hom : (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂).IsHomogeneous m := by
    have h0 := (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul hψ₀
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 3) a₂).mul hψ₂
    simp only [zero_add] at h0 h2
    exact h0.sub h2
  have hdvd_Lx : toAlgClosure g ∣
      dehomog3 ((compose3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) P₀ P₁ P₂).map (Int.castRingHom QbarA)) :=
    dvd_compose3_of_pullback3_eq_zero hg hd hLx_hom hQ_ne hQ_rel hli_mod hp_ne hp_zero
      (by rw [hdir]; dsimp only; rw [hcp]; exact hAx_zero)
  have hndvd_ψ₂ : ¬ (toAlgClosure g ∣ dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA))) :=
    not_dvd_compose3_of_dehomog_pullback3_ne_zero hg hdegY hd hψ₂ hQ_ne hQ_rel hli_mod hp_ne hp_zero
      (by rw [hdir]; dsimp only; rw [hcp]; exact hC_dehomog)
  -- Combine `hdvd_Lx` with `hinv0` to get `toAlgClosure g ∣ C c₂ * X 0 - C a₂`.
  have hdvd_lin : toAlgClosure g ∣
      dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA)) *
        (MvPolynomial.C (c₂ : QbarA) * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (a₂ : QbarA)) := by
    have hinv0_map := congrArg (fun P => dehomog3 (P.map (Int.castRingHom QbarA))) hinv0
    simp only [map_sub, map_mul, dehomog3_sub, dehomog3_mul, dehomog3_homogBiv g hd] at hinv0_map
    have hX2 : dehomog3 ((MvPolynomial.X (2 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) = 1 := by
      simp [dehomog3]
    have hX0 : dehomog3 ((MvPolynomial.X (0 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) =
        MvPolynomial.X (0 : Fin 2) := by
      simp [dehomog3]
    rw [hX2, hX0, mul_one] at hinv0_map
    have hLx_eq : dehomog3 ((compose3 (MvPolynomial.C c₂ * ψ₀ - MvPolynomial.C a₂ * ψ₂) P₀ P₁ P₂).map (Int.castRingHom QbarA)) =
        MvPolynomial.C (c₂ : QbarA) * dehomog3 ((compose3 ψ₀ P₀ P₁ P₂).map (Int.castRingHom QbarA)) -
        MvPolynomial.C (a₂ : QbarA) * dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA)) := by
      unfold compose3
      simp only [map_sub, map_mul, dehomog3_sub, dehomog3_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C, Int.coe_castRingHom, dehomog3_C]
    rw [hLx_eq] at hdvd_Lx
    have hdvd_inv0 : toAlgClosure g ∣
        (dehomog3 ((compose3 ψ₀ P₀ P₁ P₂).map (Int.castRingHom QbarA)) -
         dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA)) * MvPolynomial.X (0 : Fin 2)) :=
      ⟨dehomog3 (R₀.map (Int.castRingHom QbarA)), hinv0_map⟩
    have hident :
        dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA)) *
          (MvPolynomial.C (c₂ : QbarA) * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (a₂ : QbarA)) =
        (MvPolynomial.C (c₂ : QbarA) * dehomog3 ((compose3 ψ₀ P₀ P₁ P₂).map (Int.castRingHom QbarA)) -
         MvPolynomial.C (a₂ : QbarA) * dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA))) -
        MvPolynomial.C (c₂ : QbarA) *
          (dehomog3 ((compose3 ψ₀ P₀ P₁ P₂).map (Int.castRingHom QbarA)) -
           dehomog3 ((compose3 ψ₂ P₀ P₁ P₂).map (Int.castRingHom QbarA)) * MvPolynomial.X (0 : Fin 2)) := by
      ring
    rw [hident]
    exact dvd_sub hdvd_Lx (dvd_mul_of_dvd_right hdvd_inv0 _)
  have hg_prime : Prime (toAlgClosure g) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hdvd_X0 : toAlgClosure g ∣
      (MvPolynomial.C (c₂ : QbarA) * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (a₂ : QbarA)) :=
    (hg_prime.dvd_or_dvd hdvd_lin).resolve_left hndvd_ψ₂
  rcases hdvd_X0 with ⟨q, hq⟩
  have hlin_ne : MvPolynomial.C (c₂ : QbarA) * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (a₂ : QbarA) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin 2) QbarA => P.coeff (Finsupp.single 0 1)) h0
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hne0 : (Finsupp.single (0 : Fin 2) 1) ≠ 0 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    simp [hne0.symm] at hc
    exact hc₂_ne (Int.cast_eq_zero.mp hc)
  have hq_ne : q ≠ 0 := by intro h0; apply hlin_ne; rw [hq, h0, mul_zero]
  have hg_ne : toAlgClosure g ≠ 0 := hg.ne_zero
  -- Compare `degreeOf 1`: `deg_Y (g * q) ≥ deg_Y g ≥ 1`, while `deg_Y (c₂ * X₀ - a₂) = 0`.
  have hdegY_lin : (MvPolynomial.C (c₂ : QbarA) * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (a₂ : QbarA)).degreeOf 1 = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro e he
    rw [MvPolynomial.mem_support_iff] at he
    by_contra h1
    have hge : 1 ≤ e 1 := by omega
    apply he
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C]
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this; omega
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this; omega
    rw [ite_eq_right hne1, ite_eq_right hne0, mul_zero, sub_zero]
  have hdegY_g : 1 ≤ (toAlgClosure g).degreeOf 1 := by
    have h1 : (toAlgClosure g).degreeOf 1 = g.degreeOf 1 := by
      unfold toAlgClosure
      simp only [MvPolynomial.degreeOf_eq_sup]
      apply le_antisymm
      · apply Finset.sup_le; intro m hm
        have hm' : m ∈ g.support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          intro h0; exact hm (by rw [MvPolynomial.coeff_map, h0, map_zero])
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
      · apply Finset.sup_le; intro m hm
        have hm' : m ∈ (MvPolynomial.map (Int.castRingHom QbarA) g).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rw [MvPolynomial.coeff_map]; exact Int.cast_ne_zero.mpr hm
        exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
    omega
  -- Over an integral domain, `degreeOf 1 (f * q) = degreeOf 1 f + degreeOf 1 q` (via `bivEquivY`).
  let bivY := (MvPolynomial.renameEquiv QbarA (Equiv.swap (0 : Fin 2) 1)).trans bivEquivQbar
  have hdeg_bivY : ∀ P : MvPolynomial (Fin 2) QbarA, (bivY P).natDegree = P.degreeOf 1 := by
    intro P
    dsimp only [bivY]
    rw [AlgEquiv.trans_apply, natDegree_bivEquivQbar]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hσ_inv : ∀ m : Fin 2 →₀ ℕ, (m.mapDomain σ).mapDomain σ = m := by
      intro m; ext i
      have hcomp : σ ∘ σ = id := by ext j; fin_cases j <;> rfl
      have h1 := Finsupp.mapDomain_comp (f := σ) (g := σ) (v := m)
      rw [hcomp, Finsupp.mapDomain_id] at h1
      exact congrArg (fun f => f i) h1.symm
    have hcoeff : ∀ m : Fin 2 →₀ ℕ,
        (MvPolynomial.renameEquiv QbarA σ P).coeff m = P.coeff (m.mapDomain σ) := by
      intro m
      change (MvPolynomial.rename σ P).coeff m = P.coeff (m.mapDomain σ)
      conv_lhs => rw [← hσ_inv m]
      exact MvPolynomial.coeff_rename_mapDomain σ σ.injective P (m.mapDomain σ)
    simp only [MvPolynomial.degreeOf_eq_sup]
    apply le_antisymm
    · apply Finset.sup_le; intro m hm
      have hm' : m.mapDomain σ ∈ P.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢; rwa [hcoeff m] at hm
      have hval : m 0 = (m.mapDomain σ) 1 := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
        simp [σ]
      rw [hval]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 1) hm'
    · apply Finset.sup_le; intro m hm
      let m' := m.mapDomain σ
      have hm' : m' ∈ (MvPolynomial.renameEquiv QbarA σ P).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢; rw [hcoeff m', hσ_inv m]; exact hm
      have hval : m 1 = m' 0 := by
        dsimp only [m']
        rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two]
        simp [σ]
      rw [hval]; exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s 0) hm'
  have hbiv_g : bivY (toAlgClosure g) ≠ 0 := fun h0 => hg_ne (bivY.injective (by simpa using h0))
  have hbiv_q : bivY q ≠ 0 := fun h0 => hq_ne (bivY.injective (by simpa using h0))
  have hmul_deg : (toAlgClosure g * q).degreeOf 1 = (toAlgClosure g).degreeOf 1 + q.degreeOf 1 := by
    rw [← hdeg_bivY, map_mul, Polynomial.natDegree_mul hbiv_g hbiv_q, hdeg_bivY, hdeg_bivY]
  rw [← hq, hdegY_lin] at hmul_deg
  omega

set_option maxHeartbeats 400000 in
/-- **Birationality**:
Given the Step 3 conic relation, Step 3b left-inverse identities, `pullback3 (homogBiv g d) A B C = 0`,
and `dehomog C ≠ 0`, the pulled-back parametrization `(A/C, B/C)` automatically generates the full
rational function field `QbarFunA`:
  `IntermediateField.adjoin QbarA {A/C, B/C} = ⊤`. -/
theorem birational_of_adjoint_birational_inverse
    {g : IntBivPoly} {d m : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hd : g.totalDegree ≤ d)
    {P₀ P₁ P₂ R_Q ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hC_dehomog :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ₂ U V W) ≠ 0)
    (hpoly :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 (homogBiv g d) (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0) :
    let (w₁, w₂) := conicDirectionBasis p
    let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
    IntermediateField.adjoin QbarA
      ({toRatFuncQbar (dehomog (pullback3 ψ₀ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W)),
        toRatFuncQbar (dehomog (pullback3 ψ₁ U V W)) / toRatFuncQbar (dehomog (pullback3 ψ₂ U V W))} :
        Set QbarFunA) = ⊤ := by
  have hns : IsNonsingularConicPoint a b c d' e f p :=
    nonsingular_conicPoint_of_linIndep_mod_g hg hd hQ_ne hQ_rel hli_mod hp_ne hp_zero
  have hnonconst := nonconst_of_adjoint_birational_inverse hg hdegX hdegY hd hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_dehomog hpoly hnonconst
  dsimp only at hC_dehomog hpoly hnonconst ⊢
  rw [hcp] at hC_dehomog hpoly hnonconst
  dsimp only at hC_dehomog hpoly hnonconst ⊢
  let A := pullback3 ψ₀ U V W
  let B := pullback3 ψ₁ U V W
  let C := pullback3 ψ₂ U V W
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hA_hom : A.IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₀ hUVW.1 hUVW.2.1 hUVW.2.2
  have hB_hom : B.IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₁ hUVW.1 hUVW.2.1 hUVW.2.2
  have hC_hom : C.IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₂ hUVW.1 hUVW.2.1 hUVW.2.2
  let x : QbarFunA := toRatFuncQbar (dehomog A) / toRatFuncQbar (dehomog C)
  let y : QbarFunA := toRatFuncQbar (dehomog B) / toRatFuncQbar (dehomog C)
  let L : IntermediateField QbarA QbarFunA := IntermediateField.adjoin QbarA ({x, y} : Set QbarFunA)
  have hxL : x ∈ L := IntermediateField.subset_adjoin QbarA _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin QbarA _ (by simp)
  have hC_rf_ne : toRatFuncQbar (dehomog C) ≠ 0 := by
    unfold toRatFuncQbar
    have hmap : (dehomog C).map (Int.castRingHom QbarA) ≠ 0 := fun h0 =>
      hC_dehomog (Polynomial.map_injective (Int.castRingHom QbarA) Int.cast_injective (by simpa using h0))
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial QbarA) QbarFunA)).mpr hmap
  -- Step 1: `g(x, y) = 0` and `(x, y)` is transcendental over `QbarA`.
  have hon : MvPolynomial.aeval ![x, y] (toAlgClosure g) = 0 := by
    have hpow : (toRatFuncQbar (dehomog C)) ^ d * MvPolynomial.aeval ![x, y] (toAlgClosure g) =
        toRatFuncQbar (dehomog (pullback3 (homogBiv g d) A B C)) := by
      have h1 : ∀ P : IntTernPoly, toRatFuncQbar (dehomog (pullback3 P A B C)) =
          MvPolynomial.eval₂ (Int.castRingHom QbarFunA)
            ![toRatFuncQbar (dehomog A), toRatFuncQbar (dehomog B), toRatFuncQbar (dehomog C)] P := by
        intro P
        unfold toRatFuncQbar dehomog pullback3
        induction P using MvPolynomial.induction_on with
        | C n =>
          simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]
          simp [map_intCast]
        | add p q hp hq =>
          simp only [map_add, MvPolynomial.eval₂_add, Polynomial.map_add, hp, hq]
        | mul_X p i hp =>
          fin_cases i <;> simp only [map_mul, MvPolynomial.eval₂_mul, Polynomial.map_mul, hp,
            MvPolynomial.aeval_X, MvPolynomial.eval₂_X] <;> rfl
      rw [h1 (homogBiv g d)]
      have hvec : ![toRatFuncQbar (dehomog A), toRatFuncQbar (dehomog B), toRatFuncQbar (dehomog C)] =
          ![toRatFuncQbar (dehomog C) * x, toRatFuncQbar (dehomog C) * y, toRatFuncQbar (dehomog C) * 1] := by
        ext i; fin_cases i
        · exact (mul_div_cancel₀ _ hC_rf_ne).symm
        · exact (mul_div_cancel₀ _ hC_rf_ne).symm
        · exact (mul_one _).symm
      rw [hvec, eval₂_homog_scale_ring (isHomogeneous_homogBiv hd)]
      congr 1
      have hcomp : (MvPolynomial.aeval ![x, y]).toRingHom.comp (Int.castRingHom (MvPolynomial (Fin 2) QbarA)) =
          Int.castRingHom QbarFunA := by
        apply RingHom.ext; intro n; simp
      rw [← dehomog3_homogBiv g hd]
      unfold dehomog3
      have h2 : ∀ P : IntTernPoly,
          MvPolynomial.aeval ![x, y]
            (MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2), (1 : MvPolynomial (Fin 2) QbarA)]
              (P.map (Int.castRingHom QbarA))) =
          MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![x, y, 1] P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C n =>
          simp only [MvPolynomial.map_C, Int.coe_castRingHom, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_C]
          simp [map_intCast]
        | add p q hp hq =>
          simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, MvPolynomial.eval₂_mul, hp]
          congr 1
          fin_cases i <;> simp
      exact h2 (homogBiv g d)
    rw [hpoly] at hpow
    have h0 : toRatFuncQbar (dehomog (0 : IntBivPoly)) = 0 := by simp [toRatFuncQbar, dehomog]
    rw [h0] at hpow
    exact (mul_eq_zero.mp hpow).resolve_left (pow_ne_zero d hC_rf_ne)
  have htrans : Transcendental QbarA x ∨ Transcendental QbarA y := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hax, hay⟩
    -- Over algebraically closed `QbarA`, algebraic elements in `RatFunc QbarA` lie in `QbarA`.
    have hconst_of_alg : ∀ (F : IntBivPoly), F.IsHomogeneous (2 * m) →
        ¬ Transcendental QbarA (toRatFuncQbar (dehomog F) / toRatFuncQbar (dehomog C)) →
        ∃ c₀ : QbarA, ∀ u v : ℤ, evalQbar F (u : QbarA) (v : QbarA) = c₀ * evalQbar C (u : QbarA) (v : QbarA) := by
      intro F hF halg
      unfold Transcendental at halg
      push Not at halg
      rcases halg with ⟨P, hP_ne, hP0⟩
      -- Over `QbarA`, `P` splits into linear factors, so `z = F/C` equals a root `c₀ : QbarA`.
      have hroot : ∃ c₀ : QbarA, toRatFuncQbar (dehomog F) / toRatFuncQbar (dehomog C) = algebraMap QbarA QbarFunA c₀ := by
        induction hnd : P.natDegree generalizing P with
        | zero =>
          have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
          have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hP_eq, h0, map_zero])
          rw [hP_eq, Polynomial.aeval_C] at hP0
          exact absurd ((map_eq_zero_iff _ (algebraMap QbarA QbarFunA).injective).mp hP0) hc0
        | succ k ih =>
          have hdeg_ne : P.degree ≠ 0 := by
            rw [Polynomial.degree_eq_natDegree hP_ne, hnd]; exact by intro h0; exact Nat.succ_ne_zero k (Option.some.inj h0)
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
          obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
          rw [hPQ, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hP0
          rcases mul_eq_zero.mp hP0 with hlin | hQ0
          · exact ⟨r, sub_eq_zero.mp hlin⟩
          · have hQ_ne : Q ≠ 0 := fun h0 => hP_ne (by rw [hPQ, h0, mul_zero])
            have hQ_deg : Q.natDegree = k := by
              have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ_ne
              rw [← hPQ, hnd, Polynomial.natDegree_X_sub_C] at this
              omega
            exact ih Q hQ_ne hQ0 hQ_deg
      rcases hroot with ⟨c₀, hc₀⟩
      have hpoly_eq : (dehomog F).map (Int.castRingHom QbarA) =
          Polynomial.C c₀ * (dehomog C).map (Int.castRingHom QbarA) := by
        apply IsFractionRing.injective (Polynomial QbarA) QbarFunA
        rw [map_mul]
        change toRatFuncQbar (dehomog F) = algebraMap QbarA QbarFunA c₀ * toRatFuncQbar (dehomog C)
        rw [← hc₀, div_mul_cancel₀ _ hC_rf_ne]
      refine ⟨c₀, fun u v => ?_⟩
      by_cases hv : (v : QbarA) = 0
      · have hvZ : v = 0 := Int.cast_eq_zero.mp hv
        subst hvZ
        -- Homogeneity determines the value at infinity from the top coefficient.
        have hFC0 : toAlgClosure F - MvPolynomial.C c₀ * toAlgClosure C = 0 := by
          have hhom : (toAlgClosure F - MvPolynomial.C c₀ * toAlgClosure C).IsHomogeneous (2 * m) := by
            have h1 : (toAlgClosure F).IsHomogeneous (2 * m) := hF.map _
            have h2 : (MvPolynomial.C c₀ * toAlgClosure C).IsHomogeneous (2 * m) := by
              unfold toAlgClosure
              simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 2) c₀).mul (hC_hom.map (Int.castRingHom QbarA))
            exact h1.sub h2
          ext e
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_cases he : e ∈ (toAlgClosure F - MvPolynomial.C c₀ * toAlgClosure C).support
          · have hdeg : e 0 + e 1 = 2 * m := by
              have hmem := hhom (MvPolynomial.mem_support_iff.mp he)
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
            have hcoeff_dehom : ∀ (G : IntBivPoly), G.IsHomogeneous (2 * m) →
                ((dehomog G).map (Int.castRingHom QbarA)).coeff (e 0) = (toAlgClosure G).coeff e := by
              intro G hG
              rw [Polynomial.coeff_map, Int.coe_castRingHom]
              unfold dehomog toAlgClosure
              rw [MvPolynomial.coeff_map, Int.coe_castRingHom]
              congr 1
              rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
              rw [Finset.sum_eq_single e]
              · rw [Fin.prod_univ_two]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
                  Polynomial.coeff_C_mul_X_pow, ite_true]
              · intro e' he' hne
                rw [Fin.prod_univ_two]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
                  Polynomial.coeff_C_mul_X_pow]
                have hne0 : e' 0 ≠ e 0 := by
                  intro hEq
                  apply hne
                  have hdeg' : e' 0 + e' 1 = 2 * m := by
                    have hmem := hG (MvPolynomial.mem_support_iff.mp he')
                    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
                  ext i; fin_cases i
                  · exact hEq
                  · change e' 1 = e 1; omega
                rw [ite_eq_right hne0.symm]
              · intro hnot
                rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul, Polynomial.coeff_zero]
            have hc := congrArg (fun p : Polynomial QbarA => p.coeff (e 0)) hpoly_eq
            rw [Polynomial.coeff_C_mul, hcoeff_dehom F hF, hcoeff_dehom C hC_hom] at hc
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, hc, sub_self]
          · exact MvPolynomial.notMem_support_iff.mp he
        have hev := congrArg (MvPolynomial.aeval ![(u : QbarA), 0]) hFC0
        simp only [map_sub, map_mul, MvPolynomial.aeval_C, map_zero] at hev
        exact sub_eq_zero.mp (by simpa [evalQbar] using hev)
      · have hev_dehom : ∀ (G : IntBivPoly) (t : QbarA),
            ((dehomog G).map (Int.castRingHom QbarA)).eval t = evalQbar G t 1 := by
          intro G t
          unfold dehomog evalQbar toAlgClosure
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          have hcomp : (Polynomial.evalRingHom t).comp
              ((Polynomial.mapRingHom (Int.castRingHom QbarA)).comp (Int.castRingHom ℤ[X])) =
              Int.castRingHom QbarA := by
            apply RingHom.ext; intro n; simp
          change Polynomial.evalRingHom t (Polynomial.mapRingHom (Int.castRingHom QbarA)
            (MvPolynomial.eval₂ (Int.castRingHom ℤ[X]) ![Polynomial.X, 1] G)) = _
          rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hcomp]
          have hcomp2 : (algebraMap QbarA QbarA).comp (Int.castRingHom QbarA) = Int.castRingHom QbarA := by
            apply RingHom.ext; intro n; simp
          rw [hcomp2]
          congr 1; ext i; fin_cases i <;> simp
        have hscale : ∀ (G : IntBivPoly), G.IsHomogeneous (2 * m) →
            evalQbar G (u : QbarA) (v : QbarA) = (v : QbarA) ^ (2 * m) * evalQbar G ((u : QbarA) / (v : QbarA)) 1 := by
          intro G hG
          unfold evalQbar toAlgClosure
          have hvec : ![(u : QbarA), (v : QbarA)] = ![(v : QbarA) * ((u : QbarA) / (v : QbarA)), (v : QbarA) * 1] := by
            ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hv]
          rw [hvec, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
            MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e he
          rw [Fin.prod_univ_two, Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
          have hdeg : e 0 + e 1 = 2 * m := by
            have hmem := hG (MvPolynomial.mem_support_iff.mp he)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
          have hpow : (v : QbarA) ^ e 0 * (v : QbarA) ^ e 1 = (v : QbarA) ^ (2 * m) := by rw [← pow_add, hdeg]
          calc (algebraMap QbarA QbarA).comp (Int.castRingHom QbarA) (G.coeff e) *
                ((v : QbarA) ^ e 0 * ((u : QbarA) / (v : QbarA)) ^ e 0 * ((v : QbarA) ^ e 1 * 1 ^ e 1))
              = ((v : QbarA) ^ e 0 * (v : QbarA) ^ e 1) *
                ((algebraMap QbarA QbarA).comp (Int.castRingHom QbarA) (G.coeff e) *
                  (((u : QbarA) / (v : QbarA)) ^ e 0 * 1 ^ e 1)) := by ring
            _ = (v : QbarA) ^ (2 * m) *
                ((algebraMap QbarA QbarA).comp (Int.castRingHom QbarA) (G.coeff e) *
                  (((u : QbarA) / (v : QbarA)) ^ e 0 * 1 ^ e 1)) := by rw [hpow]
        have hev := congrArg (Polynomial.eval ((u : QbarA) / (v : QbarA))) hpoly_eq
        rw [Polynomial.eval_mul, Polynomial.eval_C, hev_dehom F, hev_dehom C] at hev
        rw [hscale F hF, hscale C hC_hom, hev]
        ring
    obtain ⟨cx, hcx⟩ := hconst_of_alg A hA_hom hax
    obtain ⟨cy, hcy⟩ := hconst_of_alg B hB_hom hay
    rcases hnonconst with ⟨u₁, v₁, u₂, v₂, _, _, hne⟩
    rcases hne with hneA | hneB
    · apply hneA
      apply Int.cast_injective (α := QbarA)
      simp only [Int.cast_mul, ← evalQbar_intCast]
      rw [hcx u₁ v₁, hcx u₂ v₂]; ring
    · apply hneB
      apply Int.cast_injective (α := QbarA)
      simp only [Int.cast_mul, ← evalQbar_intCast]
      rw [hcy u₁ v₁, hcy u₂ v₂]; ring
  have hker := ker_aeval_eq_span_of_isAbsIrreducible hg hdegX hdegY htrans hon
  -- Step 2: Evaluate `P₀, P₁, P₂` at `(x, y)` in `L ⊆ QbarFunA`.
  let p₀_poly : MvPolynomial (Fin 2) QbarA := dehomog3 (P₀.map (Int.castRingHom QbarA))
  let p₁_poly : MvPolynomial (Fin 2) QbarA := dehomog3 (P₁.map (Int.castRingHom QbarA))
  let p₂_poly : MvPolynomial (Fin 2) QbarA := dehomog3 (P₂.map (Int.castRingHom QbarA))
  let q₀ : QbarFunA := MvPolynomial.aeval ![x, y] p₀_poly
  let q₁ : QbarFunA := MvPolynomial.aeval ![x, y] p₁_poly
  let q₂ : QbarFunA := MvPolynomial.aeval ![x, y] p₂_poly
  have haeval_mem_L : ∀ P : MvPolynomial (Fin 2) QbarA, MvPolynomial.aeval ![x, y] P ∈ L := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact L.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      fin_cases i
      · exact L.mul_mem hp hxL
      · exact L.mul_mem hp hyL
  have hq₀L : q₀ ∈ L := haeval_mem_L p₀_poly
  have hq₁L : q₁ ∈ L := haeval_mem_L p₁_poly
  have hq₂L : q₂ ∈ L := haeval_mem_L p₂_poly
  have hQ_q : (a : QbarFunA) * q₀ * q₀ + (b : QbarFunA) * q₀ * q₁ + (c : QbarFunA) * q₁ * q₁ +
      (d' : QbarFunA) * q₀ * q₂ + (e : QbarFunA) * q₁ * q₂ + (f : QbarFunA) * q₂ * q₂ = 0 := by
    have hC_cast : ∀ n : ℤ, algebraMap QbarA QbarFunA (n : QbarA) = (n : QbarFunA) := by
      intro n; simp [map_intCast]
    have hmap := congrArg (fun P => MvPolynomial.aeval ![x, y] (dehomog3 (P.map (Int.castRingHom QbarA)))) hQ_rel
    simp only [map_add, map_mul, dehomog3_add, dehomog3_mul, MvPolynomial.map_C,
      Int.coe_castRingHom, dehomog3_C, dehomog3_homogBiv g hd, hon, zero_mul,
      MvPolynomial.aeval_C, hC_cast] at hmap
    linear_combination hmap
  have hcon := conicProjectPoly_eval_mod_Q a b c d' e f p hp_ne hp_zero q₀ q₁ q₂ hQ_q
  rw [hdir] at hcon; dsimp only at hcon; rw [hcp] at hcon; dsimp only at hcon
  rcases hcon with ⟨hpc_ne, hU_eq, hV_eq, hW_eq⟩
  let u_poly : MvPolynomial (Fin 2) QbarA :=
    if p.1 ≠ 0 then MvPolynomial.C (p.1 : QbarA) * p₁_poly - MvPolynomial.C (p.2.1 : QbarA) * p₀_poly
    else if p.2.1 ≠ 0 then MvPolynomial.C (p.2.1 : QbarA) * p₀_poly
    else MvPolynomial.C (p.2.2 : QbarA) * p₀_poly
  let v_poly : MvPolynomial (Fin 2) QbarA :=
    if p.1 ≠ 0 then MvPolynomial.C (p.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₀_poly
    else if p.2.1 ≠ 0 then MvPolynomial.C (p.2.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₁_poly
    else MvPolynomial.C (p.2.2 : QbarA) * p₁_poly
  let u_L : QbarFunA := MvPolynomial.aeval ![x, y] u_poly
  let v_L : QbarFunA := MvPolynomial.aeval ![x, y] v_poly
  have huL_mem : u_L ∈ L := haeval_mem_L u_poly
  have hvL_mem : v_L ∈ L := haeval_mem_L v_poly
  have hli_p : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ (MvPolynomial.C c₀ * p₀_poly + MvPolynomial.C c₁ * p₁_poly + MvPolynomial.C c₂ * p₂_poly) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hdvd; apply hli_mod c₀ c₁ c₂; simpa [dehomog3, p₀_poly, p₁_poly, p₂_poly] using hdvd
  have hvL_ne : v_L ≠ 0 := by
    intro h0
    have hmem : v_poly ∈ Ideal.span ({toAlgClosure g} : Set (MvPolynomial (Fin 2) QbarA)) := by
      rw [← hker]; exact h0
    have hdvd : toAlgClosure g ∣ v_poly := Ideal.mem_span_singleton.mp hmem
    dsimp only [v_poly] at hdvd
    by_cases hx : p.1 ≠ 0
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hdvd
      have hrew : MvPolynomial.C (p.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₀_poly =
          MvPolynomial.C (-(p.2.2 : QbarA)) * p₀_poly + MvPolynomial.C 0 * p₁_poly +
            MvPolynomial.C (p.1 : QbarA) * p₂_poly := by
        simp only [map_neg, map_zero, zero_mul, add_zero]; ring
      rw [hrew] at hdvd
      exact hx (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.2)
    · push Not at hx
      by_cases hy : p.2.1 ≠ 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true] at hdvd
        have hrew : MvPolynomial.C (p.2.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₁_poly =
            MvPolynomial.C 0 * p₀_poly + MvPolynomial.C (-(p.2.2 : QbarA)) * p₁_poly +
              MvPolynomial.C (p.2.1 : QbarA) * p₂_poly := by
          simp only [map_neg, map_zero, zero_mul, zero_add]; ring
        rw [hrew] at hdvd
        exact hy (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.2)
      · push Not at hy
        have hz : p.2.2 ≠ 0 := fun hz0 => hp_ne (Prod.ext hx (Prod.ext hy hz0))
        simp only [hx, hy, ne_eq, not_true_eq_false, ↓reduceIte] at hdvd
        have hrew : MvPolynomial.C (p.2.2 : QbarA) * p₁_poly =
            MvPolynomial.C 0 * p₀_poly + MvPolynomial.C (p.2.2 : QbarA) * p₁_poly +
              MvPolynomial.C 0 * p₂_poly := by
          simp only [map_zero, zero_mul, zero_add, add_zero]
        rw [hrew] at hdvd
        exact hz (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.1)
  -- Step 3: `s := u_L / v_L ∈ L` is transcendental over `QbarA`.
  let s : QbarFunA := u_L / v_L
  have hsL : s ∈ L := L.div_mem huL_mem hvL_mem
  have hs_ne_const : ∀ t : QbarA, s ≠ algebraMap QbarA QbarFunA t := by
    intro t hst
    have h0 : MvPolynomial.aeval ![x, y] (u_poly - MvPolynomial.C t * v_poly) = 0 := by
      simp only [map_sub, map_mul, MvPolynomial.aeval_C]
      change u_L - algebraMap QbarA QbarFunA t * v_L = 0
      rw [← hst, div_mul_cancel₀ _ hvL_ne, sub_self]
    have hmem : u_poly - MvPolynomial.C t * v_poly ∈
        Ideal.span ({toAlgClosure g} : Set (MvPolynomial (Fin 2) QbarA)) := by
      rw [← hker]; exact h0
    have hdvd : toAlgClosure g ∣ (u_poly - MvPolynomial.C t * v_poly) := Ideal.mem_span_singleton.mp hmem
    dsimp only [u_poly, v_poly] at hdvd
    by_cases hx : p.1 ≠ 0
    · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hdvd
      have hrew : MvPolynomial.C (p.1 : QbarA) * p₁_poly - MvPolynomial.C (p.2.1 : QbarA) * p₀_poly -
            MvPolynomial.C t * (MvPolynomial.C (p.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₀_poly) =
          MvPolynomial.C (t * p.2.2 - p.2.1) * p₀_poly + MvPolynomial.C (p.1 : QbarA) * p₁_poly +
            MvPolynomial.C (-(t * p.1)) * p₂_poly := by
        simp only [map_sub, map_neg, map_mul]; ring
      rw [hrew] at hdvd
      exact hx (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).2.1)
    · push Not at hx
      by_cases hy : p.2.1 ≠ 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true] at hdvd
        have hrew : MvPolynomial.C (p.2.1 : QbarA) * p₀_poly -
              MvPolynomial.C t * (MvPolynomial.C (p.2.1 : QbarA) * p₂_poly - MvPolynomial.C (p.2.2 : QbarA) * p₁_poly) =
            MvPolynomial.C (p.2.1 : QbarA) * p₀_poly + MvPolynomial.C (t * p.2.2) * p₁_poly +
              MvPolynomial.C (-(t * p.2.1)) * p₂_poly := by
          simp only [map_neg, map_mul]; ring
        rw [hrew] at hdvd
        exact hy (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).1)
      · push Not at hy
        have hz : p.2.2 ≠ 0 := fun hz0 => hp_ne (Prod.ext hx (Prod.ext hy hz0))
        simp only [hx, hy, ne_eq, not_true_eq_false, ↓reduceIte] at hdvd
        have hrew : MvPolynomial.C (p.2.2 : QbarA) * p₀_poly - MvPolynomial.C t * (MvPolynomial.C (p.2.2 : QbarA) * p₁_poly) =
            MvPolynomial.C (p.2.2 : QbarA) * p₀_poly + MvPolynomial.C (-(t * p.2.2)) * p₁_poly +
              MvPolynomial.C 0 * p₂_poly := by
          simp only [map_neg, map_mul, map_zero, zero_mul, add_zero]; ring
        rw [hrew] at hdvd
        exact hz (Int.cast_eq_zero.mp (hli_p _ _ _ hdvd).1)
  have hs_trans : ∀ P : Polynomial QbarA, P ≠ 0 → Polynomial.aeval s P ≠ 0 := by
    intro P hP_ne hP0
    induction hnd : P.natDegree generalizing P with
    | zero =>
      have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hnd
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hP_eq, h0, map_zero])
      rw [hP_eq, Polynomial.aeval_C] at hP0
      exact hc0 ((map_eq_zero_iff _ (algebraMap QbarA QbarFunA).injective).mp hP0)
    | succ k ih =>
      have hdeg_ne : P.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP_ne, hnd]; exact by intro h0; exact Nat.succ_ne_zero k (Option.some.inj h0)
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg_ne
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      rw [hPQ, map_mul, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hP0
      rcases mul_eq_zero.mp hP0 with hlin | hQ0
      · exact hs_ne_const r (sub_eq_zero.mp hlin)
      · have hQ_ne : Q ≠ 0 := fun h0 => hP_ne (by rw [hPQ, h0, mul_zero])
        have hQ_deg : Q.natDegree = k := by
          have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ_ne
          rw [← hPQ, hnd, Polynomial.natDegree_X_sub_C] at this
          omega
        exact ih Q hQ_ne hQ0 hQ_deg
  -- Step 4: Lift `Polynomial.aeval s` to a field endomorphism `σ : QbarFunA →+* QbarFunA`.
  let σ : QbarFunA →+* QbarFunA :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial QbarA)) (g := (Polynomial.aeval s).toRingHom)
      (fun ⟨d, hd⟩ => isUnit_iff_ne_zero.mpr (hs_trans d (nonZeroDivisors.ne_zero hd)))
  have hσ_poly : ∀ P : Polynomial QbarA,
      σ (algebraMap (Polynomial QbarA) QbarFunA P) = Polynomial.aeval s P := by
    intro P
    exact IsLocalization.lift_eq (M := nonZeroDivisors (Polynomial QbarA)) _ P
  have hσ_C : ∀ r : QbarA, σ (algebraMap QbarA QbarFunA r) = algebraMap QbarA QbarFunA r := by
    intro r
    have h1 : algebraMap QbarA QbarFunA r = algebraMap (Polynomial QbarA) QbarFunA (Polynomial.C r) :=
      IsScalarTower.algebraMap_apply QbarA (Polynomial QbarA) QbarFunA r
    conv_lhs => rw [h1]
    rw [hσ_poly, Polynomial.aeval_C]
  have hσ_X : σ (algebraMap (Polynomial QbarA) QbarFunA Polynomial.X) = s := by
    rw [hσ_poly, Polynomial.aeval_X]
  -- Step 5: Evaluate `σ(x) = x` and `σ(y) = y`.
  have huL_eq : u_L = (if p.1 ≠ 0 then (p.1 : QbarFunA) * q₁ - (p.2.1 : QbarFunA) * q₀
      else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₀ else (p.2.2 : QbarFunA) * q₀) := by
    dsimp only [u_L, u_poly, q₀, q₁]
    split_ifs <;> simp [map_sub, map_mul, map_intCast]
  have hvL_eq : v_L = (if p.1 ≠ 0 then (p.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₀
      else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₁ else (p.2.2 : QbarFunA) * q₁) := by
    dsimp only [v_L, v_poly, q₀, q₁, q₂]
    split_ifs <;> simp [map_sub, map_mul, map_intCast]
  let Bpq_L : QbarFunA :=
    2 * (a : QbarFunA) * (p.1 : QbarFunA) * q₀ + (b : QbarFunA) * ((p.1 : QbarFunA) * q₁ + (p.2.1 : QbarFunA) * q₀) +
    2 * (c : QbarFunA) * (p.2.1 : QbarFunA) * q₁ + (d' : QbarFunA) * ((p.1 : QbarFunA) * q₂ + (p.2.2 : QbarFunA) * q₀) +
    (e : QbarFunA) * ((p.2.1 : QbarFunA) * q₂ + (p.2.2 : QbarFunA) * q₁) + 2 * (f : QbarFunA) * (p.2.2 : QbarFunA) * q₂
  let pc_val : ℤ := if p.1 ≠ 0 then p.1 else if p.2.1 ≠ 0 then p.2.1 else p.2.2
  have hσ_pull : ∀ (ψ : IntTernPoly), ψ.IsHomogeneous m →
      v_L ^ (2 * m) * σ (toRatFuncQbar (dehomog (pullback3 ψ U V W))) =
        (-((pc_val : QbarFunA) ^ 2 * Bpq_L)) ^ m * MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ := by
    intro ψ hψ
    have hpull_hom : (pullback3 ψ U V W).IsHomogeneous (2 * m) := by
      simpa [mul_comm] using isHomogeneous_pullback3 hψ hUVW.1 hUVW.2.1 hUVW.2.2
    unfold toRatFuncQbar
    rw [hσ_poly]
    have haev_eq : Polynomial.aeval s ((dehomog (pullback3 ψ U V W)).map (Int.castRingHom QbarA)) =
        MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![s, 1] (pullback3 ψ U V W) := by
      unfold dehomog
      have hcomp : (Polynomial.aeval s).toRingHom.comp
          ((Polynomial.mapRingHom (Int.castRingHom QbarA)).comp (Int.castRingHom ℤ[X])) =
          Int.castRingHom QbarFunA := by
        apply RingHom.ext; intro n; simp
      change (Polynomial.aeval s).toRingHom (Polynomial.mapRingHom (Int.castRingHom QbarA)
        (MvPolynomial.eval₂ (Int.castRingHom ℤ[X]) ![Polynomial.X, 1] (pullback3 ψ U V W))) = _
      rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hcomp]
      congr 1; ext i; fin_cases i <;> simp
    rw [haev_eq]
    have hscale : v_L ^ (2 * m) * MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![s, 1] (pullback3 ψ U V W) =
        MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![u_L, v_L] (pullback3 ψ U V W) := by
      have hvec : ![u_L, v_L] = ![v_L * s, v_L * 1] := by
        ext i; fin_cases i
        · exact (mul_div_cancel₀ u_L hvL_ne).symm
        · exact (mul_one v_L).symm
      rw [hvec, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e he
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      have hdeg : e 0 + e 1 = 2 * m := by
        have hmem := hpull_hom (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hmem
      have hpow : v_L ^ e 0 * v_L ^ e 1 = v_L ^ (2 * m) := by rw [← pow_add, hdeg]
      calc v_L ^ (2 * m) * ((Int.castRingHom QbarFunA) ((pullback3 ψ U V W).coeff e) * (s ^ e 0 * 1 ^ e 1))
          = (v_L ^ e 0 * v_L ^ e 1) * ((Int.castRingHom QbarFunA) ((pullback3 ψ U V W).coeff e) * (s ^ e 0 * 1 ^ e 1)) := by
              rw [hpow]
        _ = (Int.castRingHom QbarFunA) ((pullback3 ψ U V W).coeff e) * (v_L ^ e 0 * s ^ e 0 * (v_L ^ e 1 * 1 ^ e 1)) := by
              ring
    rw [hscale, huL_eq, hvL_eq, eval₂_pullback3_ring]
    have hpc_eq : (if p.1 ≠ 0 then
          ((p.1 : QbarFunA) * q₁ - (p.2.1 : QbarFunA) * q₀, (p.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₀, p.1)
        else if p.2.1 ≠ 0 then
          ((p.2.1 : QbarFunA) * q₀, (p.2.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₁, p.2.1)
        else
          ((p.2.2 : QbarFunA) * q₀, (p.2.2 : QbarFunA) * q₁, p.2.2)).2.2 = pc_val := by
      dsimp only [pc_val]; split_ifs <;> rfl
    have hU_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarFunA)
        ![if p.1 ≠ 0 then (p.1 : QbarFunA) * q₁ - (p.2.1 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₀ else (p.2.2 : QbarFunA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₁ else (p.2.2 : QbarFunA) * q₁] U =
        -((pc_val : QbarFunA) ^ 2 * Bpq_L) * q₀ := by
      rw [← hpc_eq]; convert hU_eq using 2; ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
    have hV_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarFunA)
        ![if p.1 ≠ 0 then (p.1 : QbarFunA) * q₁ - (p.2.1 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₀ else (p.2.2 : QbarFunA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₁ else (p.2.2 : QbarFunA) * q₁] V =
        -((pc_val : QbarFunA) ^ 2 * Bpq_L) * q₁ := by
      rw [← hpc_eq]; convert hV_eq using 2; ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
    have hW_eq' : MvPolynomial.eval₂ (Int.castRingHom QbarFunA)
        ![if p.1 ≠ 0 then (p.1 : QbarFunA) * q₁ - (p.2.1 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₀ else (p.2.2 : QbarFunA) * q₀,
          if p.1 ≠ 0 then (p.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₀
          else if p.2.1 ≠ 0 then (p.2.1 : QbarFunA) * q₂ - (p.2.2 : QbarFunA) * q₁ else (p.2.2 : QbarFunA) * q₁] W =
        -((pc_val : QbarFunA) ^ 2 * Bpq_L) * q₂ := by
      rw [← hpc_eq]; convert hW_eq using 2; ext i; fin_cases i <;> (dsimp only; split_ifs <;> rfl)
    rw [hU_eq', hV_eq', hW_eq', eval₂_homog_scale_ring hψ]
  have hσC_ne : σ (toRatFuncQbar (dehomog C)) ≠ 0 := by
    unfold toRatFuncQbar
    rw [hσ_poly]
    apply hs_trans
    intro h0
    exact hC_dehomog (Polynomial.map_injective (Int.castRingHom QbarA) Int.cast_injective (by simpa using h0))
  have hψ_eval_eq : ∀ ψ : IntTernPoly,
      MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ =
        MvPolynomial.aeval ![x, y] (dehomog3 ((compose3 ψ P₀ P₁ P₂).map (Int.castRingHom QbarA))) := by
    intro ψ
    rw [dehomog3_compose3]
    have hcomp : (MvPolynomial.aeval ![x, y]).toRingHom.comp (Int.castRingHom (MvPolynomial (Fin 2) QbarA)) =
        Int.castRingHom QbarFunA := by
      apply RingHom.ext; intro n; simp
    change _ = (MvPolynomial.aeval ![x, y]).toRingHom _
    rw [MvPolynomial.hom_eval₂, hcomp]
    congr 1; ext i; fin_cases i <;> rfl
  have hinv0_q : MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₀ =
      MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₂ * x := by
    rw [hψ_eval_eq ψ₀, hψ_eval_eq ψ₂]
    have hmap := congrArg (fun P => MvPolynomial.aeval ![x, y] (dehomog3 (P.map (Int.castRingHom QbarA)))) hinv0
    simp only [map_sub, map_mul, dehomog3_sub, dehomog3_mul, dehomog3_homogBiv g hd, hon, zero_mul] at hmap
    have hX2 : dehomog3 ((MvPolynomial.X (2 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) = 1 := by
      simp [dehomog3]
    have hX0 : dehomog3 ((MvPolynomial.X (0 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) =
        MvPolynomial.X (0 : Fin 2) := by
      simp [dehomog3]
    rw [hX2, hX0, map_one, mul_one, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hmap
    exact sub_eq_zero.mp hmap
  have hinv1_q : MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₁ =
      MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₂ * y := by
    rw [hψ_eval_eq ψ₁, hψ_eval_eq ψ₂]
    have hmap := congrArg (fun P => MvPolynomial.aeval ![x, y] (dehomog3 (P.map (Int.castRingHom QbarA)))) hinv1
    simp only [map_sub, map_mul, dehomog3_sub, dehomog3_mul, dehomog3_homogBiv g hd, hon, zero_mul] at hmap
    have hX2 : dehomog3 ((MvPolynomial.X (2 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) = 1 := by
      simp [dehomog3]
    have hX1 : dehomog3 ((MvPolynomial.X (1 : Fin 3) : IntTernPoly).map (Int.castRingHom QbarA)) =
        MvPolynomial.X (1 : Fin 2) := by
      simp [dehomog3]
    rw [hX2, hX1, map_one, mul_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hmap
    exact sub_eq_zero.mp hmap
  have hσx : σ x = x := by
    dsimp only [x]
    rw [map_div₀]
    rw [div_eq_iff hσC_ne]
    apply mul_left_cancel₀ (pow_ne_zero (2 * m) hvL_ne)
    calc v_L ^ (2 * m) * σ (toRatFuncQbar (dehomog A))
        = (-((pc_val : QbarFunA) ^ 2 * Bpq_L)) ^ m *
            MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₀ := hσ_pull ψ₀ hψ₀
      _ = ((-((pc_val : QbarFunA) ^ 2 * Bpq_L)) ^ m *
            MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₂) * x := by
            rw [hinv0_q]; ring
      _ = (v_L ^ (2 * m) * σ (toRatFuncQbar (dehomog C))) * x := by rw [← hσ_pull ψ₂ hψ₂]
      _ = v_L ^ (2 * m) * (x * σ (toRatFuncQbar (dehomog C))) := by ring
  have hσy : σ y = y := by
    dsimp only [y]
    rw [map_div₀]
    rw [div_eq_iff hσC_ne]
    apply mul_left_cancel₀ (pow_ne_zero (2 * m) hvL_ne)
    calc v_L ^ (2 * m) * σ (toRatFuncQbar (dehomog B))
        = (-((pc_val : QbarFunA) ^ 2 * Bpq_L)) ^ m *
            MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₁ := hσ_pull ψ₁ hψ₁
      _ = ((-((pc_val : QbarFunA) ^ 2 * Bpq_L)) ^ m *
            MvPolynomial.eval₂ (Int.castRingHom QbarFunA) ![q₀, q₁, q₂] ψ₂) * y := by
            rw [hinv1_q]; ring
      _ = (v_L ^ (2 * m) * σ (toRatFuncQbar (dehomog C))) * y := by rw [← hσ_pull ψ₂ hψ₂]
      _ = v_L ^ (2 * m) * (y * σ (toRatFuncQbar (dehomog C))) := by ring
  -- Step 6: `σ` fixes all of `L`, hence `σ s = s = σ X`, so `X = s ∈ L`, hence `L = ⊤`.
  let Fix : IntermediateField QbarA QbarFunA :=
    { carrier := {z : QbarFunA | σ z = z}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_inv₀, ha]
      algebraMap_mem' := fun r => hσ_C r }
  have hL_le_Fix : L ≤ Fix := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact hσx
    · exact hσy
  have hσs : σ s = s := hL_le_Fix hsL
  have hX_eq_s : algebraMap (Polynomial QbarA) QbarFunA Polynomial.X = s :=
    σ.injective (hσ_X.trans hσs.symm)
  have hX_mem : algebraMap (Polynomial QbarA) QbarFunA Polynomial.X ∈ L := by
    rw [hX_eq_s]; exact hsL
  -- Every polynomial in `Polynomial QbarA` maps into `L`, hence all of `RatFunc QbarA` is in `L`.
  have hpoly_mem : ∀ P : Polynomial QbarA, algebraMap (Polynomial QbarA) QbarFunA P ∈ L := by
    intro P
    induction P using Polynomial.induction_on with
    | C r => exact L.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | monomial n r _ =>
      rw [map_mul, map_pow]
      exact L.mul_mem (L.algebraMap_mem r) (L.toSubalgebra.pow_mem hX_mem (n + 1))
  rw [hcp]
  dsimp only
  rw [eq_top_iff]
  intro z _
  obtain ⟨⟨num, den⟩, hz_eq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial QbarA)) z
  have hden_ne : algebraMap (Polynomial QbarA) QbarFunA den.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero den.2)
  have hz_div : z = algebraMap (Polynomial QbarA) QbarFunA num / algebraMap (Polynomial QbarA) QbarFunA den.1 :=
    eq_div_of_mul_eq hden_ne hz_eq
  rw [hz_div]
  exact L.div_mem (hpoly_mem num) (hpoly_mem den.1)

/-! ### 5. Canonical parametrization from the adjoint conic -/

/-- **Adjoint-Conic → Full `CanonicalParam g` Bridge**:
Given an absolutely irreducible nonhyperbolic curve `g ∈ ℤ[X, Y]` (`1 ≤ deg_X g`, `1 ≤ deg_Y g`,
`d = g.totalDegree`) and the outputs of Steps 3, 3b, and 4:
- Homogeneous degree-`k` adjoint forms `(P₀, P₁, P₂)` linearly independent modulo `g` over `ℚ̄`
  (automatic whenever `k < d` and linearly independent over `ℚ`, via
  `linIndep_mod_g_of_linIndep_rat_lt_deg`);
- Step 3 ternary conic `Q(P₀, P₁, P₂) = homogBiv g d * R_Q`;
- Step 3b homogeneous degree-`m` (`1 ≤ m`) birational inverse `(ψ₀, ψ₁, ψ₂)` satisfying
  `ψ₀(P) Z - ψ₂(P) X = F * R₀` and `ψ₁(P) Z - ψ₂(P) Y = F * R₁`;
- Step 4 small zero `p ≠ (0, 0, 0)` on `Q = 0` whose pulled-back parametrization
  `(A, B, C) = ψ(U, V, W)` has `dehomog C ≠ 0`, `pullback3 F A B C = 0`, and `maxCoeff2 ≤ H`;

produces a canonical parametrization `cp : CanonicalParam g` of degree `1 ≤ N' ≤ 2 * m` with
explicit polynomial bit-size bound and **full nonsingular integer-point surjectivity** (zero
exceptional points). -/
theorem canonicalParam_of_step3_step3b_step4
    {g : IntBivPoly} {d m H : ℕ}
    (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g) (hd : g.totalDegree ≤ d) (_hm : 1 ≤ m)
    {P₀ P₁ P₂ R_Q ψ₀ ψ₁ ψ₂ R₀ R₁ : IntTernPoly}
    (hψ₀ : ψ₀.IsHomogeneous m) (hψ₁ : ψ₁.IsHomogeneous m) (hψ₂ : ψ₂.IsHomogeneous m)
    {a b c d' e f : ℤ}
    (hQ_ne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d' ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0)
    (hQ_rel : MvPolynomial.C a * (P₀ * P₀) + MvPolynomial.C b * (P₀ * P₁) +
      MvPolynomial.C c * (P₁ * P₁) + MvPolynomial.C d' * (P₀ * P₂) +
      MvPolynomial.C e * (P₁ * P₂) + MvPolynomial.C f * (P₂ * P₂) = homogBiv g d * R_Q)
    (hli_mod : ∀ c₀ c₁ c₂ : QbarA,
      toAlgClosure g ∣ dehomog3 (MvPolynomial.C c₀ * P₀.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₁ * P₁.map (Int.castRingHom QbarA) +
        MvPolynomial.C c₂ * P₂.map (Int.castRingHom QbarA)) →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)
    (hinv0 : compose3 ψ₀ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 0 =
      homogBiv g d * R₀)
    (hinv1 : compose3 ψ₁ P₀ P₁ P₂ * MvPolynomial.X 2 - compose3 ψ₂ P₀ P₁ P₂ * MvPolynomial.X 1 =
      homogBiv g d * R₁)
    {p : ℤ × ℤ × ℤ} (hp_ne : p ≠ (0, 0, 0)) (hp_zero : ternaryQuad a b c d' e f p = 0)
    (hC_dehomog :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      dehomog (pullback3 ψ₂ U V W) ≠ 0)
    (hAH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₀ U V W) ≤ H)
    (hBH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₁ U V W) ≤ H)
    (hCH :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      maxCoeff2 (pullback3 ψ₂ U V W) ≤ H)
    (hpoly :
      let (w₁, w₂) := conicDirectionBasis p
      let (U, V, W) := conicProjectPoly a b c d' e f p w₁ w₂
      pullback3 (homogBiv g d) (pullback3 ψ₀ U V W) (pullback3 ψ₁ U V W) (pullback3 ψ₂ U V W) = 0) :
    let H' := (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H
    ∃ (N' : ℕ) (cp : CanonicalParam g),
      1 ≤ N' ∧ N' ≤ 2 * m ∧
      cp.bitSize ≤ canonicalParamBitSizeBoundArb N' H' ∧
      (∀ x y : ℤ, IsNonsingularIntZero g x y →
        ∃ u' v' : ℤ, IsCoprime u' v' ∧
          evalInt cp.C u' v' ≠ 0 ∧
          evalInt cp.C u' v' ∣ evalInt cp.A u' v' ∧
          evalInt cp.C u' v' ∣ evalInt cp.B u' v' ∧
          x = evalInt cp.A u' v' / evalInt cp.C u' v' ∧
          y = evalInt cp.B u' v' / evalInt cp.C u' v') := by
  have hnonconst := nonconst_of_adjoint_birational_inverse hg hdegX hdegY hd hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog
  have hbirat := birational_of_adjoint_birational_inverse hg hdegX hdegY hd hψ₀ hψ₁ hψ₂
    hQ_ne hQ_rel hli_mod hinv0 hinv1 hp_ne hp_zero hC_dehomog hpoly
  rcases hdir : conicDirectionBasis p with ⟨w₁, w₂⟩
  rcases hcp : conicProjectPoly a b c d' e f p w₁ w₂ with ⟨U, V, W⟩
  rw [hdir] at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  dsimp only at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  rw [hcp] at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  dsimp only at hC_dehomog hAH hBH hCH hpoly hnonconst hbirat
  have hUVW := isHomogeneous_conicProjectPoly a b c d' e f p w₁ w₂
  rw [hcp] at hUVW
  have hA_hom : (pullback3 ψ₀ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₀ hUVW.1 hUVW.2.1 hUVW.2.2
  have hB_hom : (pullback3 ψ₁ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₁ hUVW.1 hUVW.2.1 hUVW.2.2
  have hC_hom : (pullback3 ψ₂ U V W).IsHomogeneous (2 * m) := by
    simpa [mul_comm] using isHomogeneous_pullback3 hψ₂ hUVW.1 hUVW.2.1 hUVW.2.2
  obtain ⟨N', cp, hN'_pos, hN'_le, hbit, hsurj⟩ :=
    canonicalParam_of_birational_param_full hg hdegX hdegY hnh hd hA_hom hB_hom hC_hom
      hC_dehomog hAH hBH hCH hpoly hbirat hnonconst
  refine ⟨N', cp, hN'_pos, hN'_le, ?_, hsurj⟩
  have hH_eq : (2 * m + 1) ^ 2 * (2 * (2 * m) + 2) ^ (2 * (2 * m)) * H =
      (2 * m + 1) ^ 2 * (4 * m + 2) ^ (4 * m) * H := by
    congr 2; ring
  simpa [hH_eq] using hbit

end Smale5
