/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import Smale5.Definitions
import Smale5.DenseEncoding
import Smale5.Arithmetic.BezoutDivisibility
import Smale5.Arithmetic.FactorBounds
import Smale5.Arithmetic.PellCertificate
import Smale5.Arithmetic.FactorHeightBound
import Smale5.Complexity.SingularCompleteness
import Smale5.Arithmetic.PseudoDivision
import Smale5.Arithmetic.LagariasMain
import Smale5.Machine.MachineVerifiers
import Smale5.Machine.WitnessEncoders
import Smale5.Machine.PellWitnessEncoder

/-! # Certificates from a canonical parametrization

Each denominator type gives a bounded witness for the relevant decision problem. In the
real quadratic case the witness uses a Pell equation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Smale5

open Smale5.Machine Polynomial

/-! ### 2. Helper bounds for `congruence_lifting_poly` and bivariate evaluation -/

lemma natAbs_evalInt_le (A : IntBivPoly) (u v : ℤ) :
    (evalInt A u v).natAbs ≤
      (A.totalDegree + 1) ^ 2 * (max u.natAbs v.natAbs + 1) ^ A.totalDegree * maxCoeff2 A := by
  have hsum : evalInt A u v = ∑ e ∈ A.support, MvPolynomial.eval ![u, v] (MvPolynomial.monomial e (A.coeff e)) := by
    unfold evalInt
    conv_lhs => rw [A.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  have hgen : ∀ (s : Finset (Fin 2 →₀ ℕ)) (h : (Fin 2 →₀ ℕ) → ℤ),
      (∑ e ∈ s, h e).natAbs ≤ ∑ e ∈ s, (h e).natAbs := by
    intro s h
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  refine le_trans (hgen _ _) ?_
  have hcard : A.support.card ≤ (A.totalDegree + 1) ^ 2 := by
    have hsub : A.support.image (fun e : Fin 2 →₀ ℕ => (e 0, e 1)) ⊆
        Finset.range (A.totalDegree + 1) ×ˢ Finset.range (A.totalDegree + 1) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have hdeg := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun e : Fin 2 →₀ ℕ => (e 0, e 1)) (A.support : Set (Fin 2 →₀ ℕ)) := by
      intro e₁ _ e₂ _ heq
      ext i; fin_cases i
      · exact (Prod.mk.inj heq).1
      · exact (Prod.mk.inj heq).2
    calc A.support.card
        = (A.support.image (fun e : Fin 2 →₀ ℕ => (e 0, e 1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (A.totalDegree + 1) ×ˢ Finset.range (A.totalDegree + 1)).card :=
          Finset.card_le_card hsub
      _ = (A.totalDegree + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
  set B := max u.natAbs v.natAbs + 1
  have hterm : ∀ e ∈ A.support,
      (MvPolynomial.eval ![u, v] (MvPolynomial.monomial e (A.coeff e))).natAbs ≤
        B ^ A.totalDegree * maxCoeff2 A := by
    intro e he
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_comm]
    have hdeg := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    have hpow : u.natAbs ^ e 0 * v.natAbs ^ e 1 ≤ B ^ A.totalDegree := by
      calc u.natAbs ^ e 0 * v.natAbs ^ e 1
          ≤ B ^ e 0 * B ^ e 1 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (le_trans (le_max_left _ _) (Nat.le_succ _)) _)
              (Nat.pow_le_pow_left (le_trans (le_max_right _ _) (Nat.le_succ _)) _)
        _ = B ^ (e 0 + e 1) := (pow_add B _ _).symm
        _ ≤ B ^ A.totalDegree := Nat.pow_le_pow_right (by omega) hdeg
    exact Nat.mul_le_mul hpow (natAbs_coeff_le_maxCoeff2 A e)
  calc ∑ e ∈ A.support, (MvPolynomial.eval ![u, v] (MvPolynomial.monomial e (A.coeff e))).natAbs
      ≤ ∑ _e ∈ A.support, (B ^ A.totalDegree * maxCoeff2 A) := Finset.sum_le_sum hterm
    _ = A.support.card * (B ^ A.totalDegree * maxCoeff2 A) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (A.totalDegree + 1) ^ 2 * (B ^ A.totalDegree * maxCoeff2 A) := Nat.mul_le_mul_right _ hcard
    _ = (A.totalDegree + 1) ^ 2 * B ^ A.totalDegree * maxCoeff2 A := by ring
    _ = (A.totalDegree + 1) ^ 2 * B ^ A.totalDegree * maxCoeff2 A := by ring

lemma maxCoeff2_le_l1Norm (A : IntBivPoly) : maxCoeff2 A ≤ l1Norm A := by
  unfold maxCoeff2 l1Norm
  rw [Finset.sup_le_iff]
  intro e he
  exact Finset.single_le_sum (f := fun m => (A.coeff m).natAbs) (fun _ _ => Nat.zero_le _) he

lemma l1Norm_le_mul_maxCoeff2 (A : IntBivPoly) :
    l1Norm A ≤ (A.totalDegree + 1) ^ 2 * maxCoeff2 A := by
  unfold l1Norm
  have hcard : A.support.card ≤ (A.totalDegree + 1) ^ 2 := by
    have hsub : A.support.image (fun e : Fin 2 →₀ ℕ => (e 0, e 1)) ⊆
        Finset.range (A.totalDegree + 1) ×ˢ Finset.range (A.totalDegree + 1) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have hdeg := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    have hinj : Set.InjOn (fun e : Fin 2 →₀ ℕ => (e 0, e 1)) (A.support : Set (Fin 2 →₀ ℕ)) := by
      intro e₁ _ e₂ _ heq
      ext i; fin_cases i
      · exact (Prod.mk.inj heq).1
      · exact (Prod.mk.inj heq).2
    calc A.support.card
        = (A.support.image (fun e : Fin 2 →₀ ℕ => (e 0, e 1))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (A.totalDegree + 1) ×ˢ Finset.range (A.totalDegree + 1)).card :=
          Finset.card_le_card hsub
      _ = (A.totalDegree + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring
  calc ∑ e ∈ A.support, (A.coeff e).natAbs
      ≤ ∑ _e ∈ A.support, maxCoeff2 A := Finset.sum_le_sum fun e _ => natAbs_coeff_le_maxCoeff2 A e
    _ = A.support.card * maxCoeff2 A := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (A.totalDegree + 1) ^ 2 * maxCoeff2 A := Nat.mul_le_mul_right _ hcard

/-- Exact quotient polynomial `P(Z, W) = A(M Z + a, M W + b) / den` when `den ∣ A(a, b)` and
`den ∣ M`, together with degree and `l1Norm` bounds. -/
theorem exists_congruence_lift_div (A : IntBivPoly) {den M a b : ℤ}
    (hden : den ≠ 0) (hdvdM : den ∣ M) (h0 : den ∣ evalInt A a b) :
    ∃ P : IntBivPoly,
      P.totalDegree ≤ A.totalDegree ∧
      l1Norm P ≤ l1Norm A * (max 1 (M.natAbs + a.natAbs + b.natAbs)) ^ A.totalDegree ∧
      ∀ z w : ℤ, den * evalInt P z w = evalInt A (M * z + a) (M * w + b) := by
  obtain ⟨kM, hkM⟩ := hdvdM
  -- Write `A(M Z + a, M W + b) = A(den * (kM * Z) + a, den * (kM * W) + b)`
  set L1 : IntBivPoly := MvPolynomial.C M * varX + MvPolynomial.C a
  set L2 : IntBivPoly := MvPolynomial.C M * varY + MvPolynomial.C b
  set comp : IntBivPoly := composeBiv A L1 L2
  have hdiv : MvPolynomial.C den ∣ comp := by
    have hcl := congruence_lifting_poly A h0
    obtain ⟨Q0, hQ0⟩ := hcl
    -- Substitute `(Z, W) ↦ (kM * Z, kM * W)` into `hQ0`
    set sub : IntBivPoly →ₐ[ℤ] IntBivPoly := MvPolynomial.aeval ![MvPolynomial.C kM * varX, MvPolynomial.C kM * varY]
    refine ⟨sub Q0, ?_⟩
    have hcomp_eq : comp = sub (MvPolynomial.aeval ![MvPolynomial.C den * varX + MvPolynomial.C a,
        MvPolynomial.C den * varY + MvPolynomial.C b] A) := by
      unfold comp composeBiv L1 L2 sub
      have hhom : ((MvPolynomial.aeval (R := ℤ) ![MvPolynomial.C kM * varX, MvPolynomial.C kM * varY]) :
              IntBivPoly →ₐ[ℤ] IntBivPoly).toRingHom.comp
            ((MvPolynomial.aeval (R := ℤ) ![MvPolynomial.C den * varX + MvPolynomial.C a,
              MvPolynomial.C den * varY + MvPolynomial.C b]) : IntBivPoly →ₐ[ℤ] IntBivPoly).toRingHom =
          ((MvPolynomial.aeval (R := ℤ) ![MvPolynomial.C M * varX + MvPolynomial.C a,
            MvPolynomial.C M * varY + MvPolynomial.C b]) : IntBivPoly →ₐ[ℤ] IntBivPoly).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i
          · simp [varX, hkM, map_mul]; ring
          · simp [varY, hkM, map_mul]; ring
      exact (RingHom.congr_fun hhom A).symm
    rw [hcomp_eq, hQ0, map_mul]
    simp [sub]
  obtain ⟨P, hP⟩ := hdiv
  have hC_deg : ∀ r : ℤ, (MvPolynomial.C r : IntBivPoly).totalDegree = 0 := MvPolynomial.totalDegree_C
  have hL1_deg : L1.totalDegree ≤ 1 := by
    unfold L1 varX
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by rw [hC_deg]; omega))
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [hC_deg, MvPolynomial.totalDegree_X]
  have hL2_deg : L2.totalDegree ≤ 1 := by
    unfold L2 varY
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by rw [hC_deg]; omega))
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [hC_deg, MvPolynomial.totalDegree_X]
  have hcomp_deg : comp.totalDegree ≤ A.totalDegree := by
    have h1 := totalDegree_compose_le A L1 L2
    have hmax : max 1 (max L1.totalDegree L2.totalDegree) = 1 := by omega
    rw [hmax, mul_one] at h1
    exact h1
  have hP_deg : P.totalDegree ≤ A.totalDegree := by
    refine le_trans ?_ hcomp_deg
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hne : comp.coeff e ≠ 0 := by
      rw [hP, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hden (MvPolynomial.mem_support_iff.mp he)
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hP_l1 : l1Norm P ≤ l1Norm comp := by
    unfold l1Norm
    have hsub : P.support ⊆ comp.support := by
      intro e he
      rw [MvPolynomial.mem_support_iff, hP, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hden (MvPolynomial.mem_support_iff.mp he)
    have hle : ∀ e ∈ P.support, (P.coeff e).natAbs ≤ (comp.coeff e).natAbs := by
      intro e _
      rw [hP, MvPolynomial.coeff_C_mul, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hden)
    exact le_trans (Finset.sum_le_sum hle)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  have hL1_l1 : l1Norm L1 ≤ M.natAbs + a.natAbs := by
    unfold L1 varX
    refine le_trans (l1Norm_add_le _ _) ?_
    rw [l1Norm_C]
    refine Nat.add_le_add_right ?_ _
    refine le_trans (l1Norm_mul_le _ _) ?_
    rw [l1Norm_C]
    have hX : l1Norm (MvPolynomial.X 0 : IntBivPoly) ≤ 1 := by
      unfold l1Norm
      have h1 : (MvPolynomial.X 0 : IntBivPoly) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
      rw [h1, MvPolynomial.support_monomial, ite_eq_right (by norm_num)]
      simp
    simpa using Nat.mul_le_mul_left M.natAbs hX
  have hL2_l1 : l1Norm L2 ≤ M.natAbs + b.natAbs := by
    unfold L2 varY
    refine le_trans (l1Norm_add_le _ _) ?_
    rw [l1Norm_C]
    refine Nat.add_le_add_right ?_ _
    refine le_trans (l1Norm_mul_le _ _) ?_
    rw [l1Norm_C]
    have hY : l1Norm (MvPolynomial.X 1 : IntBivPoly) ≤ 1 := by
      unfold l1Norm
      have h1 : (MvPolynomial.X 1 : IntBivPoly) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := rfl
      rw [h1, MvPolynomial.support_monomial, ite_eq_right (by norm_num)]
      simp
    simpa using Nat.mul_le_mul_left M.natAbs hY
  have hcomp_l1 : l1Norm comp ≤ l1Norm A * (max 1 (M.natAbs + a.natAbs + b.natAbs)) ^ A.totalDegree := by
    refine le_trans (l1Norm_compose_le A L1 L2) ?_
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨P, hP_deg, le_trans hP_l1 hcomp_l1, fun z w => ?_⟩
  have hev := congrArg (fun q : IntBivPoly => evalInt q z w) hP
  have h1 : evalInt (MvPolynomial.C den * P) z w = den * evalInt P z w := by
    unfold evalInt; simp
  have h2 : evalInt comp z w = evalInt A (M * z + a) (M * w + b) := by
    unfold comp composeBiv evalInt L1 L2 varX varY
    have hhom : (MvPolynomial.eval ![z, w]).comp
          (MvPolynomial.aeval ![MvPolynomial.C M * MvPolynomial.X 0 + MvPolynomial.C a,
            MvPolynomial.C M * MvPolynomial.X 1 + MvPolynomial.C b]).toRingHom =
        MvPolynomial.eval ![M * z + a, M * w + b] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun hhom A
  rw [h1, h2] at hev
  exact hev.symm

/-! ### 2b. Bit-size (`Nat.size`) and polynomial bit-width bounds -/

lemma nat_size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ, mul_two]
  omega

lemma nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  exact Nat.mul_lt_mul_of_lt_of_lt ha hb

lemma nat_size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (nat_size_mul_le _ _) ?_
    have : (k + 1) * a.size + 1 = k * a.size + 1 + a.size := by ring
    omega

lemma nat_size_le_self (n : ℕ) : n.size ≤ n := by
  rw [Nat.size_le]
  exact Nat.lt_two_pow_self

lemma nat_log2_le_size (n : ℕ) : Nat.log 2 n ≤ n.size := by
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have h2 : n < 2 ^ n.size := Nat.lt_size_self n
    have h3 : 2 ^ Nat.log 2 n < 2 ^ n.size := lt_of_le_of_lt h1 h2
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3)

lemma poly1BitWidth_le_of_bound (m B : ℕ) (P : Polynomial ℤ)
    (hB : 1 ≤ B) (h : ∀ k ≤ m, (P.coeff k).natAbs.size ≤ B) :
    poly1BitWidth m P ≤ B := by
  unfold poly1BitWidth
  have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → l.foldr max 1 ≤ B := by
    intro l hl
    induction l with
    | nil => exact hB
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      exact max_le (hl hd (by simp)) (ih (fun x hx => hl x (by simp [hx])))
  apply hfold
  intro x hx
  rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
  exact h k (by have := List.mem_range.mp hk; omega)

lemma poly2BitWidth_le_of_bound (m B : ℕ) (P : IntBivPoly)
    (hB : 1 ≤ B) (h : ∀ i j, i + j ≤ m → (Smale5.coeffIJ P i j).natAbs.size ≤ B) :
    poly2BitWidth m P ≤ B := by
  unfold poly2BitWidth
  have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → l.foldr max 1 ≤ B := by
    intro l hl
    induction l with
    | nil => exact hB
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      exact max_le (hl hd (by simp)) (ih (fun x hx => hl x (by simp [hx])))
  apply hfold
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hsum : p.1 + p.2 ≤ m := by
    unfold Smale5.triCoords at hp
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨k, hk, i, hi, heq⟩
    have h1 : i = p.1 := congrArg Prod.fst heq
    have h2 : k - i = p.2 := congrArg Prod.snd heq
    omega
  exact h p.1 p.2 hsum

lemma maxCoeff2_size_le_encodeDense_length (f : IntBivPoly) :
    (maxCoeff2 f).size ≤ (Smale5.encodeDense f).length := by
  unfold maxCoeff2
  by_cases hne : f.support.Nonempty
  · obtain ⟨e, he, hmax⟩ := Finset.exists_max_image f.support (fun e => (f.coeff e).natAbs) hne
    have hsup : f.support.sup (fun e => (f.coeff e).natAbs) ≤ (f.coeff e).natAbs :=
      Finset.sup_le (fun e' he' => hmax e' he')
    refine le_trans (Nat.size_le_size hsup) ?_
    have hdeg := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
    have hmem : (e 0, e 1) ∈ Smale5.triCoords f.totalDegree := by
      unfold Smale5.triCoords
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨e 0 + e 1, by omega, e 0, by omega, by ext <;> simp⟩
    have hci : Smale5.coeffIJ f (e 0) (e 1) = f.coeff e := by
      unfold Smale5.coeffIJ
      congr 1; ext i; fin_cases i <;> simp [monomialExp]
    rw [← hci]
    exact coeffIJ_size_le_encodeDense_length f (e 0, e 1) hmem
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-! ### 3. Canonical Parametrization Data (Lemma 4's four denominator types) -/

/-- The four canonical denominator shapes of Lemma 4, each carrying its integer Bézout
divisibility bound `K ≠ 0` (from no common geometric zero of `(A, B, C)` on `ℙ¹`). -/
inductive CanonicalDenom (m : ℕ) (A B C : IntBivPoly) : Type
  /-- Single rational place at infinity: `C(U, V) = c * V^m`, and `v ∣ K` for any coprime `(u, v)`
  giving an integer point. -/
  | singleLinear (c K : ℤ) (_hc : c ≠ 0) (hK : K ≠ 0)
      (hC : ∀ u v : ℤ, evalInt C u v = c * v ^ m)
      (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v → v ∣ K)
      (hnc : ∀ (v M u₀ : ℤ), v ≠ 0 → M ≠ 0 →
        ∃ t₁ t₂ : ℤ,
          evalInt A (M * t₁ + u₀) v ≠ evalInt A (M * t₂ + u₀) v ∨
          evalInt B (M * t₁ + u₀) v ≠ evalInt B (M * t₂ + u₀) v)
  /-- Two rational places at infinity: `C(U, V) = c * U^a * V^b`, and `u ∣ Ku ∧ v ∣ Kv`. -/
  | splitLinear (c Ku Kv : ℤ) (a b : ℕ) (hc : c ≠ 0) (hKu : Ku ≠ 0) (hKv : Kv ≠ 0)
      (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m)
      (hC : ∀ u v : ℤ, evalInt C u v = c * u ^ a * v ^ b)
      (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v → u ∣ Ku ∧ v ∣ Kv)
  /-- Imaginary quadratic conjugate pair: `C(U, V) = c * (U^2 - D V^2)^e` with `D < 0`. -/
  | imagQuad (c D K : ℤ) (e : ℕ) (hc : c ≠ 0) (hD : D < 0) (hK : K ≠ 0) (he : 1 ≤ e)
      (hC : ∀ u v : ℤ, evalInt C u v = c * (u ^ 2 - D * v ^ 2) ^ e)
      (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v → (u ^ 2 - D * v ^ 2) ∣ K)
  /-- Real quadratic conjugate pair: `C(U, V) = c * (U^2 - D V^2)^e` with `D > 0` non-square. -/
  | realQuad (c D K : ℤ) (e : ℕ) (_hc : c ≠ 0) (hD : 0 < D) (hnonsq : ¬ IsSquare D)
      (hK : K ≠ 0) (he : 1 ≤ e)
      (hC : ∀ u v : ℤ, evalInt C u v = c * (u ^ 2 - D * v ^ 2) ^ e)
      (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
        evalInt C u v ∣ evalInt B u v → (u ^ 2 - D * v ^ 2) ∣ K)
      (hnc : ∀ (M a b lam : ℤ), M ≠ 0 → lam ≠ 0 →
        ({ p : ℤ × ℤ | (M * p.1 + a) ^ 2 - D * (M * p.2 + b) ^ 2 = lam }).Infinite →
        ∃ z₁ w₁ z₂ w₂ : ℤ,
          (M * z₁ + a) ^ 2 - D * (M * w₁ + b) ^ 2 = lam ∧
          (M * z₂ + a) ^ 2 - D * (M * w₂ + b) ^ 2 = lam ∧
          (evalInt A (M * z₁ + a) (M * w₁ + b) ≠ evalInt A (M * z₂ + a) (M * w₂ + b) ∨
           evalInt B (M * z₁ + a) (M * w₁ + b) ≠ evalInt B (M * z₂ + a) (M * w₂ + b)))

/-- A canonical homogeneous parametrization `(A, B, C)` of degree `m ≥ 1` on a curve `g`. -/
structure CanonicalParam (g : IntBivPoly) where
  m : ℕ
  hm : 1 ≤ m
  A : IntBivPoly
  B : IntBivPoly
  C : IntBivPoly
  hA_deg : A.totalDegree ≤ m
  hB_deg : B.totalDegree ≤ m
  hC_deg : C.totalDegree ≤ m
  hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
    evalInt C u v ∣ evalInt B u v →
    evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0
  denom : CanonicalDenom m A B C

/-- Parameter size bound `S` of a `CanonicalParam`: bounds `m`, `maxCoeff2 A`, `maxCoeff2 B`,
and the denominator parameters `c, D, K, Ku, Kv`. -/
def CanonicalParam.paramBound {g : IntBivPoly} (cp : CanonicalParam g) : ℕ :=
  let base := max 2 (max cp.m (max (maxCoeff2 cp.A) (maxCoeff2 cp.B)))
  match cp.denom with
  | .singleLinear c K _ _ _ _ _ => max base (max c.natAbs K.natAbs)
  | .splitLinear c Ku Kv _ _ _ _ _ _ _ _ _ _ => max base (max c.natAbs (max Ku.natAbs Kv.natAbs))
  | .imagQuad c D K _ _ _ _ _ _ _ => max base (max c.natAbs (max D.natAbs K.natAbs))
  | .realQuad c D K _ _ _ _ _ _ _ _ _ => max base (max c.natAbs (max D.natAbs K.natAbs))

/-! ### 4. Case (1): `C = c V^m` → Affine Line Witness (`encodeAffineLineWitness`) -/

/-- **Case (1) Completeness (`C = c * V^m`)**: Given a coprime `(u₀, v₀)` producing an integer
point of `g ∣ f`, congruence lifting along `u = M * t + u₀` yields univariate integer polynomials
`(P, Q)` of degree `≤ m` and bounded coefficients, whose `encodeAffineLineWitness` is accepted
by `infinitudeVerifyBits` (and `feasibilityVerifyBits`). -/
theorem witness_of_singleLinear {f g : IntBivPoly} (hdvd : g ∣ f)
    {m : ℕ} {A B C : IntBivPoly} (hA_deg : A.totalDegree ≤ m) (hB_deg : B.totalDegree ≤ m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {c K : ℤ} (_hc : c ≠ 0) (hK : K ≠ 0)
    (hC : ∀ u v : ℤ, evalInt C u v = c * v ^ m)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → v ∣ K)
    (hnc : ∀ (v M u₀ : ℤ), v ≠ 0 → M ≠ 0 →
      ∃ t₁ t₂ : ℤ,
        evalInt A (M * t₁ + u₀) v ≠ evalInt A (M * t₂ + u₀) v ∨
        evalInt B (M * t₁ + u₀) v ≠ evalInt B (M * t₂ + u₀) v)
    {u₀ v₀ : ℤ} (hcop : IsCoprime u₀ v₀) (hC0 : evalInt C u₀ v₀ ≠ 0)
    (hdivA : evalInt C u₀ v₀ ∣ evalInt A u₀ v₀) (hdivB : evalInt C u₀ v₀ ∣ evalInt B u₀ v₀) :
    ∃ (P Q : Polynomial ℤ),
      P.natDegree ≤ m ∧ Q.natDegree ≤ m ∧
      (∀ k, (P.coeff k).natAbs ≤
        (m + 1) ^ 2 * maxCoeff2 A * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m) ∧
      (∀ k, (Q.coeff k).natAbs ≤
        (m + 1) ^ 2 * maxCoeff2 B * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m) ∧
      infinitudeVerifyBits (Smale5.encodeDense f) (false :: encodeAffineLineWitness f P Q) = true ∧
      feasibilityVerifyBits (Smale5.encodeDense f) (true :: false :: encodeAffineLineWitness f P Q) = true := by
  have hv_dvd : v₀ ∣ K := hbez u₀ v₀ hcop hdivA hdivB
  have hv_ne : v₀ ≠ 0 := by
    intro h0; rw [hC, h0] at hC0
    cases m with
    | zero =>
      -- even if `m = 0`, `v₀ = 0` is impossible if `v₀ ∣ K` and `K ≠ 0`.
      rw [h0, zero_dvd_iff] at hv_dvd; exact hK hv_dvd
    | succ m' => simp at hC0
  have hv_le : v₀.natAbs ≤ K.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hK) (Int.natAbs_dvd_natAbs.mpr hv_dvd)
  set den : ℤ := c * v₀ ^ m
  have hden_eq : evalInt C u₀ v₀ = den := hC u₀ v₀
  have hden_ne : den ≠ 0 := hden_eq ▸ hC0
  set M : ℤ := (den.natAbs : ℤ)
  have hM_pos : 0 < M := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hden_ne)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  set a : ℤ := u₀ % M
  have ha_nonneg : 0 ≤ a := Int.emod_nonneg u₀ hM_ne
  have ha_lt : a < M := Int.emod_lt_of_pos u₀ hM_pos
  have ha_le : a.natAbs ≤ M.natAbs := by omega
  have hM_le : M.natAbs ≤ c.natAbs * K.natAbs ^ m := by
    dsimp only [M, den]
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv_le m)
  have hdvd_denM : den ∣ M := by dsimp only [M]; exact Int.dvd_natAbs.mpr dvd_rfl
  have hden_A : den ∣ evalInt A a v₀ := by
    have hcon : M ∣ (u₀ - a) := ⟨u₀ / M, by dsimp only [a]; linarith [Int.emod_add_mul_ediv u₀ M]⟩
    have hsub : M ∣ (evalInt A u₀ v₀ - evalInt A a v₀) :=
      dvd_evalInt_sub A hcon (by simp : M ∣ (v₀ - v₀))
    have h1 : den ∣ (evalInt A u₀ v₀ - evalInt A a v₀) := dvd_trans hdvd_denM hsub
    have h2 : den ∣ evalInt A u₀ v₀ := hden_eq ▸ hdivA
    have h3 : den ∣ (evalInt A u₀ v₀ - (evalInt A u₀ v₀ - evalInt A a v₀)) := dvd_sub h2 h1
    simpa using h3
  have hden_B : den ∣ evalInt B a v₀ := by
    have hcon : M ∣ (u₀ - a) := ⟨u₀ / M, by dsimp only [a]; linarith [Int.emod_add_mul_ediv u₀ M]⟩
    have hsub : M ∣ (evalInt B u₀ v₀ - evalInt B a v₀) :=
      dvd_evalInt_sub B hcon (by simp : M ∣ (v₀ - v₀))
    have h1 : den ∣ (evalInt B u₀ v₀ - evalInt B a v₀) := dvd_trans hdvd_denM hsub
    have h2 : den ∣ evalInt B u₀ v₀ := hden_eq ▸ hdivB
    have h3 : den ∣ (evalInt B u₀ v₀ - (evalInt B u₀ v₀ - evalInt B a v₀)) := dvd_sub h2 h1
    simpa using h3
  obtain ⟨PA, hPA_deg, hPA_l1, hPA_ev⟩ := exists_congruence_lift_div A hden_ne hdvd_denM hden_A
  obtain ⟨PB, hPB_deg, hPB_l1, hPB_ev⟩ := exists_congruence_lift_div B hden_ne hdvd_denM hden_B
  -- Specialize `W = 0` to get univariate polynomials `P(t) = PA(t, 0)`, `Q(t) = PB(t, 0)`.
  set P : Polynomial ℤ := (bivEquivZ PA).map (Polynomial.evalRingHom 0)
  set Q : Polynomial ℤ := (bivEquivZ PB).map (Polynomial.evalRingHom 0)
  have hP_ev : ∀ t : ℤ, P.eval t = evalInt PA t 0 := fun t => eval_bivEquivZ PA t 0
  have hQ_ev : ∀ t : ℤ, Q.eval t = evalInt PB t 0 := fun t => eval_bivEquivZ PB t 0
  have hP_deg : P.natDegree ≤ m := le_trans (natDegree_fibreZ_le PA 0) (le_trans hPA_deg hA_deg)
  have hQ_deg : Q.natDegree ≤ m := le_trans (natDegree_fibreZ_le PB 0) (le_trans hPB_deg hB_deg)
  have hP_coeff : ∀ k, (P.coeff k).natAbs ≤
      (m + 1) ^ 2 * maxCoeff2 A * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m := by
    intro k
    have hc0 : P.coeff k = PA.coeff (monomialExp k 0) := by
      dsimp only [P]
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero, coeff_bivEquivZ]
    rw [hc0]
    have h1 : (PA.coeff (monomialExp k 0)).natAbs ≤ l1Norm PA :=
      le_trans (natAbs_coeff_le_maxCoeff2 PA _) (maxCoeff2_le_l1Norm PA)
    have h2 : l1Norm A ≤ (m + 1) ^ 2 * maxCoeff2 A :=
      le_trans (l1Norm_le_mul_maxCoeff2 A) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
    have h3 : max 1 (M.natAbs + a.natAbs + v₀.natAbs) ≤ max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs) := by
      have hmul2 : 2 * (c.natAbs * K.natAbs ^ m) = 2 * c.natAbs * K.natAbs ^ m := by ring
      omega
    calc (PA.coeff (monomialExp k 0)).natAbs
        ≤ l1Norm PA := h1
      _ ≤ l1Norm A * (max 1 (M.natAbs + a.natAbs + v₀.natAbs)) ^ A.totalDegree := hPA_l1
      _ ≤ ((m + 1) ^ 2 * maxCoeff2 A) * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m :=
          Nat.mul_le_mul h2 (le_trans (Nat.pow_le_pow_left h3 _) (Nat.pow_le_pow_right (by omega) hA_deg))
  have hQ_coeff : ∀ k, (Q.coeff k).natAbs ≤
      (m + 1) ^ 2 * maxCoeff2 B * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m := by
    intro k
    have hc0 : Q.coeff k = PB.coeff (monomialExp k 0) := by
      dsimp only [Q]
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero, coeff_bivEquivZ]
    rw [hc0]
    have h1 : (PB.coeff (monomialExp k 0)).natAbs ≤ l1Norm PB :=
      le_trans (natAbs_coeff_le_maxCoeff2 PB _) (maxCoeff2_le_l1Norm PB)
    have h2 : l1Norm B ≤ (m + 1) ^ 2 * maxCoeff2 B :=
      le_trans (l1Norm_le_mul_maxCoeff2 B) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2))
    have h3 : max 1 (M.natAbs + a.natAbs + v₀.natAbs) ≤ max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs) := by
      have hmul2 : 2 * (c.natAbs * K.natAbs ^ m) = 2 * c.natAbs * K.natAbs ^ m := by ring
      omega
    calc (PB.coeff (monomialExp k 0)).natAbs
        ≤ l1Norm PB := h1
      _ ≤ l1Norm B * (max 1 (M.natAbs + a.natAbs + v₀.natAbs)) ^ B.totalDegree := hPB_l1
      _ ≤ ((m + 1) ^ 2 * maxCoeff2 B) * (max 1 (2 * c.natAbs * K.natAbs ^ m + K.natAbs)) ^ m :=
          Nat.mul_le_mul h2 (le_trans (Nat.pow_le_pow_left h3 _) (Nat.pow_le_pow_right (by omega) hB_deg))
  -- Non-constancy of `(P, Q)`
  have hnonconst : 1 ≤ P.natDegree ∨ 1 ≤ Q.natDegree := by
    obtain ⟨t₁, t₂, ht⟩ := hnc v₀ M a hv_ne hM_ne
    by_contra h
    push Not at h
    have hP0 : P.natDegree = 0 := by omega
    have hQ0 : Q.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hP0
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
    rcases ht with hA_ne | hB_ne
    · apply hA_ne
      have h1 := hPA_ev t₁ 0
      have h2 := hPA_ev t₂ 0
      simp only [mul_zero, zero_add] at h1 h2
      rw [← h1, ← h2, ← hP_ev t₁, ← hP_ev t₂, hPC, Polynomial.eval_C, Polynomial.eval_C]
    · apply hB_ne
      have h1 := hPB_ev t₁ 0
      have h2 := hPB_ev t₂ 0
      simp only [mul_zero, zero_add] at h1 h2
      rw [← h1, ← h2, ← hQ_ev t₁, ← hQ_ev t₂, hQC, Polynomial.eval_C, Polynomial.eval_C]
  -- Vanishing of `f(P(t), Q(t)) = 0` for all `t : ℤ`
  have hvanish : ∀ t : ℤ, evalInt f (P.eval t) (Q.eval t) = 0 := by
    intro t
    have hAt : den * P.eval t = evalInt A (M * t + a) v₀ := by
      have := hPA_ev t 0; simp only [mul_zero, zero_add] at this; rw [hP_ev]; exact this
    have hBt : den * Q.eval t = evalInt B (M * t + a) v₀ := by
      have := hPB_ev t 0; simp only [mul_zero, zero_add] at this; rw [hQ_ev]; exact this
    have hCt : evalInt C (M * t + a) v₀ = den := hC (M * t + a) v₀
    have hg0 : evalInt g (P.eval t) (Q.eval t) = 0 := by
      have h1 := hon (M * t + a) v₀ (by rw [hCt]; exact hden_ne)
        (by rw [hCt]; exact ⟨P.eval t, hAt.symm⟩) (by rw [hCt]; exact ⟨Q.eval t, hBt.symm⟩)
      rw [hCt, ← hAt, ← hBt, Int.mul_ediv_cancel_left _ hden_ne, Int.mul_ediv_cancel_left _ hden_ne] at h1
      exact h1
    obtain ⟨h, rfl⟩ := hdvd
    unfold evalInt at hg0 ⊢
    rw [map_mul, hg0, zero_mul]
  have hacc := affineLineVerifyBits_encodeAffineLineWitness f P Q hnonconst hvanish
  refine ⟨P, Q, hP_deg, hQ_deg, hP_coeff, hQ_coeff, ?_, ?_⟩
  · exact hacc
  · exact hacc

/-! ### 5. Case (2): `C = c U^a V^b` → Short Point Witness and Finiteness -/

/-- **Case (2) Completeness (`C = c * U^a * V^b`)**: every coprime `(u, v)` yielding an integer
point `(x, y)` of `g ∣ f` has `|u| ≤ |Ku|` and `|v| ≤ |Kv|`, so `(x, y)` has explicit polynomial
bit-length and `encodePointWitness f x y` is accepted by `feasibilityVerifyBits`. -/
theorem witness_of_splitLinear {f g : IntBivPoly} (hdvd : g ∣ f)
    {m : ℕ} {A B C : IntBivPoly} (hA_deg : A.totalDegree ≤ m) (hB_deg : B.totalDegree ≤ m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {Ku Kv : ℤ} (hKu : Ku ≠ 0) (hKv : Kv ≠ 0)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → u ∣ Ku ∧ v ∣ Kv)
    {u₀ v₀ : ℤ} (hcop : IsCoprime u₀ v₀) (hC0 : evalInt C u₀ v₀ ≠ 0)
    (hdivA : evalInt C u₀ v₀ ∣ evalInt A u₀ v₀) (hdivB : evalInt C u₀ v₀ ∣ evalInt B u₀ v₀) :
    let x0 := evalInt A u₀ v₀ / evalInt C u₀ v₀
    let y0 := evalInt B u₀ v₀ / evalInt C u₀ v₀
    x0.natAbs ≤ (m + 1) ^ 2 * (max Ku.natAbs Kv.natAbs + 1) ^ m * maxCoeff2 A ∧
    y0.natAbs ≤ (m + 1) ^ 2 * (max Ku.natAbs Kv.natAbs + 1) ^ m * maxCoeff2 B ∧
    feasibilityVerifyBits (Smale5.encodeDense f) (false :: encodePointWitness f x0 y0) = true := by
  intro x0 y0
  have ⟨hu, hv⟩ := hbez u₀ v₀ hcop hdivA hdivB
  have hu_le : u₀.natAbs ≤ Ku.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hKu) (Int.natAbs_dvd_natAbs.mpr hu)
  have hv_le : v₀.natAbs ≤ Kv.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hKv) (Int.natAbs_dvd_natAbs.mpr hv)
  have hmax : max u₀.natAbs v₀.natAbs ≤ max Ku.natAbs Kv.natAbs := max_le_max hu_le hv_le
  have hC1 : 1 ≤ (evalInt C u₀ v₀).natAbs := Int.natAbs_pos.mpr hC0
  have hx_le : x0.natAbs ≤ (evalInt A u₀ v₀).natAbs := by
    obtain ⟨k, hk⟩ := hdivA
    have hx_eq : x0 = k := by dsimp only [x0]; rw [hk, Int.mul_ediv_cancel_left _ hC0]
    rw [hx_eq, hk, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hC1
  have hy_le : y0.natAbs ≤ (evalInt B u₀ v₀).natAbs := by
    obtain ⟨k, hk⟩ := hdivB
    have hy_eq : y0 = k := by dsimp only [y0]; rw [hk, Int.mul_ediv_cancel_left _ hC0]
    rw [hy_eq, hk, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hC1
  have hf0 : evalInt f x0 y0 = 0 := by
    have hg0 : evalInt g x0 y0 = 0 := hon u₀ v₀ hC0 hdivA hdivB
    obtain ⟨h, rfl⟩ := hdvd
    unfold evalInt at hg0 ⊢
    rw [map_mul, hg0, zero_mul]
  refine ⟨?_, ?_, pointVerifyBits_encodePointWitness f x0 y0 hf0⟩
  · refine le_trans hx_le (le_trans (natAbs_evalInt_le A u₀ v₀) ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hA_deg)))
  · refine le_trans hy_le (le_trans (natAbs_evalInt_le B u₀ v₀) ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hB_deg)))

/-! ### 6. Case (3): `C = c (U^2 - D V^2)^e` with `D < 0` → Short Point Witness and Finiteness -/

/-- **Case (3) Completeness (`C = c * (U^2 - D V^2)^e`, `D < 0`)**: positive-definiteness gives
`u^2 + v^2 ≤ u^2 - D v^2 ≤ |K|`, so `(x, y)` has explicit polynomial bit-length and
`encodePointWitness f x y` is accepted by `feasibilityVerifyBits`. -/
theorem witness_of_imagQuad {f g : IntBivPoly} (hdvd : g ∣ f)
    {m : ℕ} {A B C : IntBivPoly} (hA_deg : A.totalDegree ≤ m) (hB_deg : B.totalDegree ≤ m)
    (hon : ∀ u v : ℤ, evalInt C u v ≠ 0 → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v →
      evalInt g (evalInt A u v / evalInt C u v) (evalInt B u v / evalInt C u v) = 0)
    {D K : ℤ} (hD : D < 0) (hK : K ≠ 0)
    (hbez : ∀ u v : ℤ, IsCoprime u v → evalInt C u v ∣ evalInt A u v →
      evalInt C u v ∣ evalInt B u v → (u ^ 2 - D * v ^ 2) ∣ K)
    {u₀ v₀ : ℤ} (hcop : IsCoprime u₀ v₀) (hC0 : evalInt C u₀ v₀ ≠ 0)
    (hdivA : evalInt C u₀ v₀ ∣ evalInt A u₀ v₀) (hdivB : evalInt C u₀ v₀ ∣ evalInt B u₀ v₀) :
    let x0 := evalInt A u₀ v₀ / evalInt C u₀ v₀
    let y0 := evalInt B u₀ v₀ / evalInt C u₀ v₀
    x0.natAbs ≤ (m + 1) ^ 2 * (K.natAbs + 1) ^ m * maxCoeff2 A ∧
    y0.natAbs ≤ (m + 1) ^ 2 * (K.natAbs + 1) ^ m * maxCoeff2 B ∧
    feasibilityVerifyBits (Smale5.encodeDense f) (false :: encodePointWitness f x0 y0) = true := by
  intro x0 y0
  have hdvdK := hbez u₀ v₀ hcop hdivA hdivB
  have hpos : 0 ≤ u₀ ^ 2 - D * v₀ ^ 2 := by nlinarith [sq_nonneg u₀, sq_nonneg v₀]
  have hleK : (u₀ ^ 2 - D * v₀ ^ 2).natAbs ≤ K.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hK) (Int.natAbs_dvd_natAbs.mpr hdvdK)
  have hleK_Z : u₀ ^ 2 - D * v₀ ^ 2 ≤ (K.natAbs : ℤ) := by omega
  have hu2_le : u₀.natAbs ^ 2 ≤ K.natAbs := by
    have h1 : ((u₀.natAbs ^ 2 : ℕ) : ℤ) ≤ u₀ ^ 2 - D * v₀ ^ 2 := by
      push_cast
      rw [sq_abs]
      nlinarith [sq_nonneg v₀]
    exact Int.ofNat_le.mp (le_trans h1 hleK_Z)
  have hv2_le : v₀.natAbs ^ 2 ≤ K.natAbs := by
    have h1 : ((v₀.natAbs ^ 2 : ℕ) : ℤ) ≤ u₀ ^ 2 - D * v₀ ^ 2 := by
      push_cast
      rw [sq_abs]
      nlinarith [sq_nonneg u₀, sq_nonneg v₀]
    exact Int.ofNat_le.mp (le_trans h1 hleK_Z)
  have hu_le : u₀.natAbs ≤ K.natAbs := le_trans (Nat.le_self_pow (by norm_num) _) hu2_le
  have hv_le : v₀.natAbs ≤ K.natAbs := le_trans (Nat.le_self_pow (by norm_num) _) hv2_le
  have hmax : max u₀.natAbs v₀.natAbs ≤ K.natAbs := max_le hu_le hv_le
  have hC1 : 1 ≤ (evalInt C u₀ v₀).natAbs := Int.natAbs_pos.mpr hC0
  have hx_le : x0.natAbs ≤ (evalInt A u₀ v₀).natAbs := by
    obtain ⟨k, hk⟩ := hdivA
    have hx_eq : x0 = k := by dsimp only [x0]; rw [hk, Int.mul_ediv_cancel_left _ hC0]
    rw [hx_eq, hk, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hC1
  have hy_le : y0.natAbs ≤ (evalInt B u₀ v₀).natAbs := by
    obtain ⟨k, hk⟩ := hdivB
    have hy_eq : y0 = k := by dsimp only [y0]; rw [hk, Int.mul_ediv_cancel_left _ hC0]
    rw [hy_eq, hk, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hC1
  have hf0 : evalInt f x0 y0 = 0 := by
    have hg0 : evalInt g x0 y0 = 0 := hon u₀ v₀ hC0 hdivA hdivB
    obtain ⟨h, rfl⟩ := hdvd
    unfold evalInt at hg0 ⊢
    rw [map_mul, hg0, zero_mul]
  refine ⟨?_, ?_, pointVerifyBits_encodePointWitness f x0 y0 hf0⟩
  · refine le_trans hx_le (le_trans (natAbs_evalInt_le A u₀ v₀) ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hA_deg)))
  · refine le_trans hy_le (le_trans (natAbs_evalInt_le B u₀ v₀) ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2)
      (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hB_deg)))

end Smale5
