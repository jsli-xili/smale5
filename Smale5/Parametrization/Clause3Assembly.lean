import Mathlib.Analysis.Complex.Polynomial.Basic
import Smale5.Geometry.BranchHeightAndResultant
import Smale5.Parametrization.InfinityDivisorParam
import Smale5.Parametrization.ShearFullDegree
import Smale5.Parametrization.DegLeTwoParam

/-! # Local branch constraints for the rational parametrization

At a root of the full divisor, the local divisibility constraints give an integer
polynomial matrix with polynomial bounds on the bit lengths of the entries.
-/

namespace Smale5

open scoped BigOperators Classical
open Polynomial

private abbrev QbarC := AlgebraicNumbers
private abbrev QbarFunC := RatFunc AlgebraicNumbers

section BranchAlgBlocks

private lemma nat_size_mono_c {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := by
  rw [Nat.size_le]; exact lt_of_le_of_lt h (Nat.lt_size_self b)

private lemma nat_size_mul_le_c (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private lemma nat_size_pow_le_c (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc (a ^ k * a).size ≤ (a ^ k).size + a.size := nat_size_mul_le_c _ _
      _ ≤ (k * a.size + 1) + a.size := Nat.add_le_add_right ih _
      _ = (k + 1) * a.size + 1 := by ring

private lemma nat_size_add_le_c (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  have hprod : 2 ^ a.size + 2 ^ b.size ≤ 2 * (2 ^ a.size * 2 ^ b.size) := by nlinarith
  calc a + b < 2 ^ a.size + 2 ^ b.size := Nat.add_lt_add ha hb
    _ ≤ 2 * (2 ^ a.size * 2 ^ b.size) := hprod
    _ = 2 ^ (a.size + b.size + 1) := by rw [pow_succ, pow_add]; ring

private lemma nat_size_le_self_c (n : ℕ) : n.size ≤ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.size_le]
    have h : ∀ k : ℕ, k + 1 < 2 ^ (k + 1) := fun k => by
      induction k with
      | zero => decide
      | succ k ih =>
        calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
          _ < 2 * 2 ^ (k + 1) := by omega
          _ = 2 ^ (k + 2) := by ring
    exact h n

private lemma poly_mul_coeff_bounds {p q : QbarC[X]} {deg1 D₁ D₂ B₁ B₂ : ℕ}
    (hp_deg : p.natDegree ≤ deg1)
    (hp_int : ∀ n, IsIntegral ℤ ((D₁ : QbarC) * p.coeff n))
    (hp_norm : ∀ (σ : QbarC →+* ℂ) n, ‖σ (p.coeff n)‖ ≤ (B₁ : ℝ))
    (hq_int : ∀ n, IsIntegral ℤ ((D₂ : QbarC) * q.coeff n))
    (hq_norm : ∀ (σ : QbarC →+* ℂ) n, ‖σ (q.coeff n)‖ ≤ (B₂ : ℝ))
    (n : ℕ) :
    IsIntegral ℤ (((D₁ * D₂ : ℕ) : QbarC) * (p * q).coeff n) ∧
    (∀ σ : QbarC →+* ℂ, ‖σ ((p * q).coeff n)‖ ≤ (((deg1 + 1) * B₁ * B₂ : ℕ) : ℝ)) := by
  have hcoeff : (p * q).coeff n =
      ∑ i ∈ Finset.range (deg1 + 1), if i ≤ n then p.coeff i * q.coeff (n - i) else 0 := by
    rw [Polynomial.coeff_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 * q.coeff x.2 =
        ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
    rw [h1]
    by_cases hn : n ≤ deg1
    · calc ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)
          = ∑ i ∈ Finset.range (n + 1), if i ≤ n then p.coeff i * q.coeff (n - i) else 0 :=
            Finset.sum_congr rfl fun i hi => by
              have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              simp [hle]
        _ = ∑ i ∈ Finset.range (deg1 + 1), if i ≤ n then p.coeff i * q.coeff (n - i) else 0 :=
            Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ deg1 + 1)) fun i _ hi_not => by
              have hnot : ¬ i ≤ n := fun hle => hi_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
              simp [hnot]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : deg1 + 1 ≤ n + 1))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_le : i ≤ deg1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hle : i ≤ n := by omega
        simp [hle]
      · intro i _ hi_not
        have hi_gt : deg1 < i := by
          by_contra hle; exact hi_not (Finset.mem_range.mpr (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp_deg hi_gt), zero_mul]
  constructor
  · rw [hcoeff, Finset.mul_sum]
    refine IsIntegral.sum _ fun i _ => ?_
    split_ifs
    · have hfac : ((D₁ * D₂ : ℕ) : QbarC) * (p.coeff i * q.coeff (n - i)) =
          ((D₁ : QbarC) * p.coeff i) * ((D₂ : QbarC) * q.coeff (n - i)) := by
        push_cast; ring
      rw [hfac]
      exact (hp_int i).mul (hq_int (n - i))
    · rw [mul_zero]; exact isIntegral_zero
  · intro σ
    rw [hcoeff, map_sum]
    calc ‖∑ i ∈ Finset.range (deg1 + 1), σ (if i ≤ n then p.coeff i * q.coeff (n - i) else 0)‖
        ≤ ∑ i ∈ Finset.range (deg1 + 1), ‖σ (if i ≤ n then p.coeff i * q.coeff (n - i) else 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (deg1 + 1), ((B₁ : ℝ) * (B₂ : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · rw [map_mul, norm_mul]
            exact mul_le_mul (hp_norm σ i) (hq_norm σ (n - i)) (norm_nonneg _) (Nat.cast_nonneg _)
          · rw [map_zero, norm_zero]; positivity
      _ = (((deg1 + 1) * B₁ * B₂ : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma poly_pow_coeff_bounds {p : QbarC[X]} {deg D B : ℕ}
    (hp_deg : p.natDegree ≤ deg)
    (hp_int : ∀ n, IsIntegral ℤ ((D : QbarC) * p.coeff n))
    (hp_norm : ∀ (σ : QbarC →+* ℂ) n, ‖σ (p.coeff n)‖ ≤ (B : ℝ))
    (k : ℕ) :
    (p ^ k).natDegree ≤ k * deg ∧
    (∀ n, IsIntegral ℤ (((D ^ k : ℕ) : QbarC) * (p ^ k).coeff n)) ∧
    (∀ (σ : QbarC →+* ℂ) n, ‖σ ((p ^ k).coeff n)‖ ≤ ((((deg + 1) * B) ^ k : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun n => ?_, fun σ n => ?_⟩
    · rw [pow_zero, pow_zero, Nat.cast_one, one_mul, Polynomial.coeff_one]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · rw [pow_zero, pow_zero, Nat.cast_one, Polynomial.coeff_one]
      split_ifs <;> simp
  | succ k ih =>
    obtain ⟨ih_deg, ih_int, ih_norm⟩ := ih
    rw [pow_succ']
    refine ⟨?_, fun n => ?_, fun σ n => ?_⟩
    · calc (p * p ^ k).natDegree ≤ p.natDegree + (p ^ k).natDegree := Polynomial.natDegree_mul_le
        _ ≤ deg + k * deg := Nat.add_le_add hp_deg ih_deg
        _ = (k + 1) * deg := by ring
    · have h := (poly_mul_coeff_bounds hp_deg hp_int hp_norm ih_int ih_norm n).1
      simpa [pow_succ'] using h
    · have h := (poly_mul_coeff_bounds hp_deg hp_int hp_norm ih_int ih_norm n).2 σ
      have h_eq : (deg + 1) * B * ((deg + 1) * B) ^ k = ((deg + 1) * B) ^ (k + 1) := by
        rw [pow_succ']
      simpa [h_eq] using h

private lemma poly_coeff_mem_of_mul {K : IntermediateField ℚ QbarC} {p q : QbarC[X]}
    (hp : ∀ n, p.coeff n ∈ K) (hq : ∀ n, q.coeff n ∈ K) (n : ℕ) :
    (p * q).coeff n ∈ K := by
  rw [Polynomial.coeff_mul]
  exact K.sum_mem fun x _ => K.mul_mem (hp x.1) (hq x.2)

private lemma poly_coeff_mem_of_pow {K : IntermediateField ℚ QbarC} {p : QbarC[X]}
    (hp : ∀ n, p.coeff n ∈ K) (k n : ℕ) :
    (p ^ k).coeff n ∈ K := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  | succ k ih =>
    rw [pow_succ']
    exact poly_coeff_mem_of_mul hp ih n

/-- Lift a `ℚ`-algebra homomorphism `L →ₐ[ℚ] QbarC` to a `ℚ`-automorphism `QbarC ≃ₐ[ℚ] QbarC`. -/
private lemma exists_algEquiv_extending {L : IntermediateField ℚ QbarC} (σ : L →ₐ[ℚ] QbarC) :
    ∃ σExt : QbarC ≃ₐ[ℚ] QbarC, ∀ x : L, σExt x.1 = σ x := by
  have : Normal ℚ QbarC :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits _ }
  let φ : QbarC →ₐ[ℚ] QbarC := σ.liftNormal QbarC
  have hφ_surj : Function.Surjective φ := by
    intro y
    set f : ℚ[X] := minpoly ℚ y
    have hf_ne : f ≠ 0 := minpoly.ne_zero (IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic y))
    set S : Finset QbarC := (f.map (algebraMap ℚ QbarC)).roots.toFinset
    have hmap_S : ∀ z ∈ S, φ z ∈ S := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
        Polynomial.IsRoot.def] at hz ⊢
      have h1 : (f.map (algebraMap ℚ QbarC)).eval (φ z) = φ ((f.map (algebraMap ℚ QbarC)).eval z) := by
        rw [Polynomial.eval_map, Polynomial.eval_map, ← Polynomial.aeval_def,
          ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
      rw [h1, hz, map_zero]
    have himg : S.image φ = S :=
      Finset.eq_of_subset_of_card_le
        (fun w hw => by rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩; exact hmap_S z hz)
        (by rw [Finset.card_image_of_injective S (show Function.Injective φ from φ.injective)])
    have hy_mem : y ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hf_ne),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ y
    rw [← himg, Finset.mem_image] at hy_mem
    obtain ⟨x, _, hx⟩ := hy_mem
    exact ⟨x, hx⟩
  refine ⟨AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩, fun x => ?_⟩
  exact σ.liftNormal_commutes QbarC x

set_option maxHeartbeats 1200000 in
/-- **Local Branch Algebraic Constraint Block (Uniform over Finite and Infinite Roots)**:
Given `hEis : BranchCommonDenomHyp`, an absolutely irreducible curve `g` of degree `d ≥ 3`
with `g.coeff (0, d) ≠ 0`, an exact-degree conductor parametrization `(A, B, C, D_cond)`,
and any root `r` of `D_full := D_cond * canonInfDivisor C`, produces an irreducible monic
integer polynomial `f_r ∈ ℤ[X]` (degree `1 ≤ deg ≤ 2 * d^3`), root `θ_r`, and integer
polynomial matrix `P_r : Fin (d^2) → Fin (ternMonoms (d-1)).card → ℤ[X]` (degree `≤ 2 * d^3`)
with uniform polynomial coefficient bit-size bounds such that:
1. For every `w : Fin (ternMonoms (d-1)).card → QbarC`, vanishing of `P_r(θ_r) *ᵥ w` is
   equivalent to `(X - C r)^(D_full.rootMultiplicity r) ∣ (ternPolyOfVecQbar (d-1) w)(A, B, C)`.
2. For every `w` whose corresponding ternary form `P` satisfies `D_full ∣ P(A, B, C)` and
   every root `θ` of `f_r` in `QbarC`, `P_r(θ) *ᵥ w = 0`. -/
theorem exists_branch_alg_block (hEis : BranchCommonDenomHyp) :
    ∃ C_blk e_blk : ℕ,
      ∀ (g : IntBivPoly) (d : ℕ) (A B C D_cond : Polynomial QbarC) (r : QbarC),
        IsAbsIrreducible g → 1 ≤ g.degreeOf 0 → 1 ≤ g.degreeOf 1 →
        g.totalDegree = d → 3 ≤ d → g.coeff (Finsupp.single 1 d) ≠ 0 →
        A.natDegree ≤ d → B.natDegree ≤ d → C.natDegree = d →
        C.roots.toFinset.card ≤ 2 →
        (∀ t : QbarC, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) →
        Transcendental QbarC
          (algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C) →
        IntermediateField.adjoin QbarC
          ({algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C,
            algebraMap (Polynomial QbarC) QbarFunC B / algebraMap (Polynomial QbarC) QbarFunC C} :
            Set QbarFunC) = ⊤ →
        MvPolynomial.aeval
          ![algebraMap (Polynomial QbarC) QbarFunC A / algebraMap (Polynomial QbarC) QbarFunC C,
            algebraMap (Polynomial QbarC) QbarFunC B / algebraMap (Polynomial QbarC) QbarFunC C]
          (toAlgClosure g) = 0 →
        MvPolynomial.aeval ![A, B, C] ((homogBiv g d).map (Int.castRingHom QbarC)) = 0 →
        D_cond ≠ 0 → D_cond.natDegree = (d - 1) * (d - 2) →
        MvPolynomial.aeval ![A, B, C]
          (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarC))) =
          D_cond * (C * Polynomial.derivative A - A * Polynomial.derivative C) →
        r ∈ (D_cond * canonInfDivisor C).roots.toFinset →
        ∃ (f_r : ℤ[X]) (θ_r : QbarC)
          (P_r : Fin (d ^ 2) → Fin (ternMonoms (d - 1)).card → ℤ[X]),
          1 ≤ f_r.natDegree ∧ f_r.natDegree ≤ 2 * d ^ 3 ∧
          Irreducible (f_r.map (Int.castRingHom ℚ)) ∧
          Squarefree (f_r.map (Int.castRingHom QbarC)) ∧
          (f_r.map (Int.castRingHom QbarC)).eval θ_r = 0 ∧
          (∀ i j, (P_r i j).natDegree ≤ 2 * d ^ 3) ∧
          (maxCoeff1 f_r).size ≤ C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk ∧
          (∀ i j b, ((P_r i j).coeff b).natAbs.size ≤
            C_blk * (d + (max 1 (maxCoeff2 g)).size + 1) ^ e_blk) ∧
          (∀ w : Fin (ternMonoms (d - 1)).card → QbarC,
            (∀ i : Fin (d ^ 2),
              ∑ j : Fin (ternMonoms (d - 1)).card,
                ((P_r i j).map (Int.castRingHom QbarC)).eval θ_r * w j = 0) ↔
            (Polynomial.X - Polynomial.C r) ^ (D_cond * canonInfDivisor C).rootMultiplicity r ∣
              MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w)) ∧
          (∀ w : Fin (ternMonoms (d - 1)).card → QbarC,
            D_cond * canonInfDivisor C ∣
              MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w) →
            ∀ θ : QbarC, (f_r.map (Int.castRingHom QbarC)).eval θ = 0 →
            ∀ i : Fin (d ^ 2),
              ∑ j : Fin (ternMonoms (d - 1)).card,
                ((P_r i j).map (Int.castRingHom QbarC)).eval θ * w j = 0) := by
  obtain ⟨C_fin, e_fin, hFin⟩ := finite_branch_poly_bounds hEis
  obtain ⟨C_inf, e_inf, hInf⟩ := infinite_branch_poly_bounds hEis
  set C₀ : ℕ := max C_fin C_inf
  set e₀ : ℕ := max e_fin e_inf
  refine ⟨1024 * (C₀ * 4 ^ e₀ + 16), 2 * e₀ + 16, ?_⟩
  intro g d A B C D_cond r hg hdegX hdegY htd hd3 hYd hA_deg hB_deg hC_deg hcard_le
    hbp htr hadj hon hF_ABC hD_ne hD_deg hF₁ hr_mem
  set D_full : Polynomial QbarC := D_cond * canonInfDivisor C
  have hC_ne : C ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hC_deg; omega
  have hDfull_ne : D_full ≠ 0 := mul_ne_zero hD_ne (canonInfDivisor_ne_zero C)
  have hDfull_deg : D_full.natDegree ≤ d ^ 2 := by
    rw [Polynomial.natDegree_mul hD_ne (canonInfDivisor_ne_zero C), hD_deg,
      canonInfDivisor_natDegree hd3 hC_deg hcard_le]
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 4 ≤ 2 * d by omega]
    nlinarith
  set k_r : ℕ := D_full.rootMultiplicity r
  have hkr_le : k_r ≤ d ^ 2 :=
    le_trans (by
      rw [show k_r = D_full.roots.count r from (Polynomial.count_roots D_full).symm]
      exact le_trans (Multiset.count_le_card r D_full.roots) (Polynomial.card_roots' D_full)) hDfull_deg
  set HF : ℕ := max 1 (maxCoeff2 g)
  set S : ℕ := HF.size
  set Q : ℕ := d + S + 1
  have hQ_pos : 1 ≤ Q := by omega
  -- Construct the local branch `(X_s, Y_s, Z_s)`, denominator `D_den`, norm bound `B_inf`,
  -- and containing field `K_r` of degree `≤ 2 * d^3` uniformly for finite and infinite `r`
  have hbranch : ∃ (X_s Y_s Z_s : QbarC[X]) (D_den B_inf : ℕ) (K_r : IntermediateField ℚ QbarC),
      1 ≤ D_den ∧ 1 ≤ B_inf ∧
      D_den.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ ∧
      B_inf.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ ∧
      X_s.natDegree ≤ d ^ 2 ∧ Y_s.natDegree ≤ d ^ 2 ∧ Z_s.natDegree ≤ d ^ 2 ∧
      (∀ n, IsIntegral ℤ ((D_den : QbarC) * X_s.coeff n)) ∧
      (∀ n, IsIntegral ℤ ((D_den : QbarC) * Y_s.coeff n)) ∧
      (∀ n, IsIntegral ℤ ((D_den : QbarC) * Z_s.coeff n)) ∧
      (∀ (σ : QbarC →+* ℂ) n, ‖σ (X_s.coeff n)‖ ≤ (B_inf : ℝ)) ∧
      (∀ (σ : QbarC →+* ℂ) n, ‖σ (Y_s.coeff n)‖ ≤ (B_inf : ℝ)) ∧
      (∀ (σ : QbarC →+* ℂ) n, ‖σ (Z_s.coeff n)‖ ≤ (B_inf : ℝ)) ∧
      (∀ n, X_s.coeff n ∈ K_r) ∧ (∀ n, Y_s.coeff n ∈ K_r) ∧ (∀ n, Z_s.coeff n ∈ K_r) ∧
      FiniteDimensional ℚ K_r ∧
      Module.finrank ℚ K_r ≤ 2 * d ^ 3 ∧
      (∀ P : MvPolynomial (Fin 3) QbarC, P.IsHomogeneous (d - 1) →
        ((Polynomial.X - Polynomial.C r) ^ k_r ∣ MvPolynomial.aeval ![A, B, C] P ↔
          (Polynomial.X : QbarC[X]) ^ k_r ∣ MvPolynomial.aeval ![X_s, Y_s, Z_s] P)) := by
    by_cases hCr : C.eval r = 0
    · -- Infinite branch case (`C.eval r = 0`)
      obtain ⟨e, y, he_pos, he_le, hy_F, hy_iff⟩ :=
        exists_local_branch_infinite htd hYd hC_deg.le hC_ne hbp hF_ABC r hCr
      have hy_root : ∀ M, (Polynomial.X : QbarC[X]) ^ M ∣
          (infiniteBranchPoly g d e).eval (seqTrunc y M) := by
        intro M
        rw [infiniteBranchPoly_eval_eq_homogBiv]
        exact hy_F M
      obtain ⟨D_den, B_inf, hD_pos, hB_pos, hD_size, hB_size, hD_int, hB_norm, hfin⟩ :=
        hInf g d e (d ^ 2) y (by omega) htd hYd hg he_pos he_le hy_root
      set K_r : IntermediateField ℚ QbarC :=
        IntermediateField.adjoin ℚ (Set.image y (Finset.range (d ^ 2 + 1) : Set ℕ))
      have hKr_fin : FiniteDimensional ℚ K_r := IntermediateField.finiteDimensional_adjoin fun z _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
      have hD_s' : D_den.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ :=
        le_trans hD_size (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      have hB_s' : B_inf.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ :=
        le_trans hB_size (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      refine ⟨1, seqTrunc y k_r, Polynomial.X ^ e, D_den, B_inf, K_r, hD_pos, hB_pos,
        hD_s', hB_s', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hKr_fin, ?_, ?_⟩
      · simp
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn; rw [seqTrunc_coeff, ite_eq_right (by omega)]
      · rw [Polynomial.natDegree_X_pow]
        exact le_trans he_le (Nat.le_self_pow (by omega) d)
      · intro n; rw [Polynomial.coeff_one]; split_ifs
        · rw [mul_one]; exact isIntegral_natCast (a := D_den)
        · rw [mul_zero]; exact isIntegral_zero
      · intro n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact hD_int n (by omega)
        · rw [mul_zero]; exact isIntegral_zero
      · intro n; rw [Polynomial.coeff_X_pow]; split_ifs
        · rw [mul_one]; exact isIntegral_natCast (a := D_den)
        · rw [mul_zero]; exact isIntegral_zero
      · intro σ n; rw [Polynomial.coeff_one]; split_ifs
        · rw [map_one, norm_one]; exact_mod_cast hB_pos
        · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro σ n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact hB_norm σ n (by omega)
        · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro σ n; rw [Polynomial.coeff_X_pow]; split_ifs
        · rw [map_one, norm_one]; exact_mod_cast hB_pos
        · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro n; rw [Polynomial.coeff_one]; split_ifs
        · exact K_r.one_mem
        · exact K_r.zero_mem
      · intro n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact IntermediateField.subset_adjoin ℚ _ ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
        · exact K_r.zero_mem
      · intro n; rw [Polynomial.coeff_X_pow]; split_ifs
        · exact K_r.one_mem
        · exact K_r.zero_mem
      · calc Module.finrank ℚ K_r ≤ d := hfin
          _ ≤ 2 * d ^ 3 := by
              have : d ≤ d ^ 3 := Nat.le_self_pow (by omega) d
              omega
      · intro P hP; exact hy_iff (d - 1) P hP k_r
    · -- Finite singular branch case (`C.eval r ≠ 0`)
      set x_α : QbarC := A.eval r / C.eval r
      set y_α : QbarC := B.eval r / C.eval r
      -- Show `exactYDiscriminant g` vanishes at `x_α`
      have hDfull_r : D_full.eval r = 0 :=
        Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hDfull_ne).mp (Multiset.mem_toFinset.mp hr_mem))
      have hDcond_r : D_cond.eval r = 0 := by
        rw [Polynomial.eval_mul] at hDfull_r
        exact (mul_eq_zero.mp hDfull_r).resolve_right (canonInfDivisor_eval_ne_zero hCr)
      have hF_r : MvPolynomial.aeval ![x_α, y_α] g = 0 := by
        have hev : (MvPolynomial.aeval ![A, B, C] ((homogBiv g d).map (Int.castRingHom QbarC))).eval r = 0 := by
          rw [hF_ABC, Polynomial.eval_zero]
        have hcomp : (Polynomial.evalRingHom r).comp (MvPolynomial.aeval ![A, B, C]).toRingHom =
            (MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r] :
              MvPolynomial (Fin 3) QbarC →ₐ[QbarC] QbarC).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro i; fin_cases i <;> simp
        have h1 : MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r]
            ((homogBiv g d).map (Int.castRingHom QbarC)) = 0 := by
          simpa using (congrArg (fun f => f ((homogBiv g d).map (Int.castRingHom QbarC))) hcomp).symm.trans hev
        have h2 : MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r]
            ((homogBiv g d).map (Int.castRingHom QbarC)) =
            (C.eval r) ^ d * MvPolynomial.aeval ![x_α, y_α] g := by
          conv_rhs => rw [g.as_sum]
          unfold homogBiv
          rw [map_sum, map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hle := MvPolynomial.le_totalDegree hm
          rw [htd, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
          rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
            Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
            Fin.prod_univ_three, Fin.prod_univ_two]
          simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self, RingHom.id_apply, eq_intCast]
          have hsplit : (C.eval r) ^ d = (C.eval r) ^ m 0 * (C.eval r) ^ m 1 * (C.eval r) ^ (d - (m 0 + m 1)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          simp only [x_α, y_α, div_pow, hsplit]
          field_simp [hCr]
        rw [h2] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hCr)
      have hFy_r : (Polynomial.derivative ((bivToPolyYHom g).map (Polynomial.aeval x_α).toRingHom)).eval y_α = 0 := by
        have hF1_r : (MvPolynomial.aeval ![A, B, C]
            (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarC)))).eval r = 0 := by
          rw [hF₁, Polynomial.eval_mul, hDcond_r, zero_mul]
        have hcomp : (Polynomial.evalRingHom r).comp (MvPolynomial.aeval ![A, B, C]).toRingHom =
            (MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r] :
              MvPolynomial (Fin 3) QbarC →ₐ[QbarC] QbarC).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp
          · intro i; fin_cases i <;> simp
        have h1 : MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r]
            (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarC))) = 0 := by
          simpa using (congrArg (fun f => f (MvPolynomial.pderiv 1
            ((homogBiv g d).map (Int.castRingHom QbarC)))) hcomp).symm.trans hF1_r
        have h2 : MvPolynomial.aeval ![A.eval r, B.eval r, C.eval r]
            (MvPolynomial.pderiv 1 ((homogBiv g d).map (Int.castRingHom QbarC))) =
            (C.eval r) ^ (d - 1) *
              (Polynomial.derivative ((bivToPolyYHom g).map (Polynomial.aeval x_α).toRingHom)).eval y_α := by
          conv_rhs => rw [g.as_sum]
          unfold homogBiv
          rw [map_sum, map_sum, map_sum, map_sum, Polynomial.map_sum, map_sum,
            Polynomial.eval_finsetSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hle := MvPolynomial.le_totalDegree hm
          rw [htd, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
          rw [MvPolynomial.map_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.aeval_monomial,
            Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
          have hbiv_m : bivToPolyYHom (MvPolynomial.monomial m (g.coeff m)) =
              Polynomial.monomial (m 1) (Polynomial.monomial (m 0) (g.coeff m)) := by
            unfold bivToPolyYHom
            rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
            simp only [RingHom.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
            rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
              Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]
          rw [hbiv_m, Polynomial.map_monomial, Polynomial.derivative_monomial,
            Polynomial.eval_monomial]
          simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two,
            Finsupp.tsub_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
            Nat.sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self, RingHom.id_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial, eq_intCast]
          by_cases hm1 : m 1 = 0
          · simp [hm1]
          · have hsplit : (C.eval r) ^ (d - 1) =
                (C.eval r) ^ m 0 * (C.eval r) ^ (m 1 - 1) * (C.eval r) ^ (d - (m 0 + m 1)) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            simp only [x_α, y_α, div_pow, hsplit]
            field_simp [hCr]
        rw [h2] at h1
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hCr)
      have hx_disc : Polynomial.aeval x_α (exactYDiscriminant g) = 0 :=
        exactYDiscriminant_aeval_eq_zero g hdegY x_α y_α hF_r hFy_r
      obtain ⟨e, y, he_pos, he_le, hy_F, hy_iff⟩ :=
        exists_local_branch_finite htd hA_deg hC_deg.le hF_ABC htr r hCr
      have hy_root : ∀ M, (Polynomial.X : QbarC[X]) ^ M ∣
          (finiteBranchPoly g x_α e).eval (seqTrunc y M) := by
        intro M
        rw [finiteBranchPoly_eval_eq_homogBiv htd.le]
        exact hy_F M
      obtain ⟨D_den, B_inf, hD_pos, hB_pos, hD_size, hB_size, hx_int, hx_norm,
        hD_int, hB_norm, hfin⟩ :=
        hFin g d e (d ^ 2) x_α y (by omega) htd hYd hg hx_disc he_pos he_le hy_root
      set K_r : IntermediateField ℚ QbarC :=
        IntermediateField.adjoin ℚ ({x_α} ∪ Set.image y (Finset.range (d ^ 2 + 1) : Set ℕ))
      have hKr_fin : FiniteDimensional ℚ K_r := IntermediateField.finiteDimensional_adjoin fun z _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
      have hD_s' : D_den.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ :=
        le_trans hD_size (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have hB_s' : B_inf.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ :=
        le_trans hB_size (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      refine ⟨Polynomial.C x_α + Polynomial.X ^ e, seqTrunc y k_r, 1, D_den, B_inf, K_r,
        hD_pos, hB_pos, hD_s', hB_s', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hKr_fin, hfin, ?_⟩
      · refine le_trans (Polynomial.natDegree_add_le _ _) ?_
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_le, max_eq_right]
        exact le_trans he_le (Nat.le_self_pow (by omega) d)
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn; rw [seqTrunc_coeff, ite_eq_right (by omega)]
      · simp
      · intro n; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow, mul_add]
        refine IsIntegral.add ?_ ?_
        · split_ifs
          · exact hx_int
          · rw [mul_zero]; exact isIntegral_zero
        · split_ifs
          · rw [mul_one]; exact isIntegral_natCast (a := D_den)
          · rw [mul_zero]; exact isIntegral_zero
      · intro n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact hD_int n (by omega)
        · rw [mul_zero]; exact isIntegral_zero
      · intro n; rw [Polynomial.coeff_one]; split_ifs
        · rw [mul_one]; exact isIntegral_natCast (a := D_den)
        · rw [mul_zero]; exact isIntegral_zero
      · intro σ n; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        by_cases hn0 : n = 0
        · subst hn0; simp only [↓reduceIte, show ¬(0 = e) by omega, add_zero]
          exact hx_norm σ
        · rw [ite_eq_right hn0, zero_add]
          split_ifs
          · rw [map_one, norm_one]; exact_mod_cast hB_pos
          · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro σ n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact hB_norm σ n (by omega)
        · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro σ n; rw [Polynomial.coeff_one]; split_ifs
        · rw [map_one, norm_one]; exact_mod_cast hB_pos
        · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _
      · intro n; rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        refine K_r.add_mem ?_ ?_
        · split_ifs
          · exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Set.mem_singleton x_α))
          · exact K_r.zero_mem
        · split_ifs
          · exact K_r.one_mem
          · exact K_r.zero_mem
      · intro n; rw [seqTrunc_coeff]; split_ifs with hn
        · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
        · exact K_r.zero_mem
      · intro n; rw [Polynomial.coeff_one]; split_ifs
        · exact K_r.one_mem
        · exact K_r.zero_mem
      · intro P hP; exact hy_iff (d - 1) P hP k_r
  -- Unpack the uniform local branch data
  obtain ⟨X_s, Y_s, Z_s, D_den, B_inf, K_r, hD_pos, hB_pos, hD_size, hB_size,
    hX_deg, hY_deg, hZ_deg, hX_int, hY_int, hZ_int, hX_norm, hY_norm, hZ_norm,
    hX_mem, hY_mem, hZ_mem, hKr_fin, hKr_dim, hbranch_iff⟩ := hbranch
  -- Define the algebraic constraint matrix `B_mat : Fin (d^2) → Fin N_col → QbarC`
  set N_col : ℕ := (ternMonoms (d - 1)).card
  let B_mat : Fin (d ^ 2) → Fin N_col → QbarC := fun i j =>
    if i.1 < k_r then
      let e := (ternMonomEquiv (d - 1) j).1
      (X_s ^ e 0 * Y_s ^ e 1 * Z_s ^ e 2).coeff i.1
    else 0
  -- Exact equivalence: `B_mat *ᵥ w = 0 ↔ X ^ k_r ∣ (ternPolyOfVecQbar (d-1) w)(X_s, Y_s, Z_s)`
  have hB_mulVec_iff : ∀ w : Fin N_col → QbarC,
      (∀ i : Fin (d ^ 2), ∑ j : Fin N_col, B_mat i j * w j = 0) ↔
      (Polynomial.X - Polynomial.C r) ^ k_r ∣
        MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) w) := by
    intro w
    rw [hbranch_iff (ternPolyOfVecQbar (d - 1) w) (isHomogeneous_ternPolyOfVecQbar (d - 1) w),
      X_pow_dvd_iff_coeff_eq_zero]
    have hcoeff_eq : ∀ n : ℕ,
        (MvPolynomial.aeval ![X_s, Y_s, Z_s] (ternPolyOfVecQbar (d - 1) w)).coeff n =
          ∑ j : Fin N_col,
            (X_s ^ (ternMonomEquiv (d - 1) j).1 0 * Y_s ^ (ternMonomEquiv (d - 1) j).1 1 *
              Z_s ^ (ternMonomEquiv (d - 1) j).1 2).coeff n * w j := by
      intro n
      unfold ternPolyOfVecQbar
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
      ring
    constructor
    · intro h n hn
      rw [hcoeff_eq n]
      have h0 := h ⟨n, lt_of_lt_of_le hn hkr_le⟩
      simpa [B_mat, hn] using h0
    · intro h i
      by_cases hi : i.1 < k_r
      · have h0 := h i.1 hi
        rw [hcoeff_eq i.1] at h0
        simpa [B_mat, hi] using h0
      · simp [B_mat, hi]
  -- Entry integrality, conjugate norm, and field membership bounds for `B_mat`
  set D_blk : ℕ := D_den ^ (d - 1)
  set B_blk : ℕ := (d * d ^ 2 + 1) ^ 2 * ((d ^ 2 + 1) * B_inf) ^ (d - 1)
  have hDblk_pos : 1 ≤ D_blk := Nat.pow_pos hD_pos
  have hBblk_pos : 1 ≤ B_blk :=
    Nat.mul_pos (Nat.pow_pos (by positivity)) (Nat.pow_pos (Nat.mul_pos (by positivity) hB_pos))
  have hB_entry_bounds : ∀ i j,
      IsIntegral ℤ ((D_blk : QbarC) * B_mat i j) ∧
      (∀ σ : QbarC →+* ℂ, ‖σ (B_mat i j)‖ ≤ (B_blk : ℝ)) ∧
      B_mat i j ∈ K_r := by
    intro i j
    dsimp only [B_mat]
    split_ifs with hi
    · set e := (ternMonomEquiv (d - 1) j).1
      have he_sum : e 0 + e 1 + e 2 = d - 1 := mem_ternMonoms_iff.mp (ternMonomEquiv (d - 1) j).2
      have hXa := poly_pow_coeff_bounds hX_deg hX_int hX_norm (e 0)
      have hYb := poly_pow_coeff_bounds hY_deg hY_int hY_norm (e 1)
      have hZc := poly_pow_coeff_bounds hZ_deg hZ_int hZ_norm (e 2)
      have hXY_deg : (X_s ^ e 0 * Y_s ^ e 1).natDegree ≤ d * d ^ 2 := by
        calc (X_s ^ e 0 * Y_s ^ e 1).natDegree
            ≤ (X_s ^ e 0).natDegree + (Y_s ^ e 1).natDegree := Polynomial.natDegree_mul_le
          _ ≤ e 0 * d ^ 2 + e 1 * d ^ 2 := Nat.add_le_add hXa.1 hYb.1
          _ = (e 0 + e 1) * d ^ 2 := by ring
          _ ≤ d * d ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have hX_deg' : (X_s ^ e 0).natDegree ≤ d * d ^ 2 :=
        le_trans hXa.1 (Nat.mul_le_mul_right _ (by omega))
      have hXY := fun n => poly_mul_coeff_bounds hX_deg' hXa.2.1 hXa.2.2 hYb.2.1 hYb.2.2 n
      have hXYZ := poly_mul_coeff_bounds hXY_deg (fun n => (hXY n).1) (fun σ n => (hXY n).2 σ)
        hZc.2.1 hZc.2.2 i.1
      refine ⟨?_, ?_, ?_⟩
      · have hpow_eq : D_den ^ e 0 * D_den ^ e 1 * D_den ^ e 2 = D_blk := by
          rw [← pow_add, ← pow_add, he_sum]
        simpa [hpow_eq] using hXYZ.1
      · intro σ
        have h := hXYZ.2 σ
        have h_eq : (d * d ^ 2 + 1) * ((d * d ^ 2 + 1) * ((d ^ 2 + 1) * B_inf) ^ e 0 *
            ((d ^ 2 + 1) * B_inf) ^ e 1) * ((d ^ 2 + 1) * B_inf) ^ e 2 = B_blk := by
          have hpe : ((d ^ 2 + 1) * B_inf) ^ e 0 * ((d ^ 2 + 1) * B_inf) ^ e 1 *
              ((d ^ 2 + 1) * B_inf) ^ e 2 = ((d ^ 2 + 1) * B_inf) ^ (d - 1) := by
            rw [← pow_add, ← pow_add, he_sum]
          dsimp only [B_blk]
          rw [← hpe]; ring
        simpa [h_eq] using h
      · exact poly_coeff_mem_of_mul
          (poly_coeff_mem_of_mul (poly_coeff_mem_of_pow hX_mem (e 0))
            (poly_coeff_mem_of_pow hY_mem (e 1)))
          (poly_coeff_mem_of_pow hZ_mem (e 2)) i.1
    · exact ⟨by rw [mul_zero]; exact isIntegral_zero,
        fun σ => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _, K_r.zero_mem⟩
  -- Flatten `B_mat` and apply `exists_primitive_poly_representation_rat`
  let y_vec : Fin (d ^ 2 * N_col) → QbarC := fun idx =>
    let ij := finProdFinEquiv.symm idx
    B_mat ij.1 ij.2
  set ι : QbarC →+* ℂ := (IsAlgClosed.lift : QbarC →ₐ[ℚ] ℂ).toRingHom
  set L_r : IntermediateField ℚ QbarC := IntermediateField.adjoin ℚ (Set.range y_vec)
  set m_r : ℕ := Module.finrank ℚ L_r
  obtain ⟨θ_L, f_r, q_den, P_flat, _hf_monic, hf_deg, hm_pos, hf_irred, hf_sqf, hθ_root,
    hq_ne, hP_deg, hP_eval, hf_height, _hq_bound, hP_height⟩ :=
    exists_primitive_poly_representation_rat hDblk_pos hBblk_pos ι y_vec
      (fun idx => (hB_entry_bounds (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).1)
      (fun σ idx => (hB_entry_bounds (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).2.1 σ)
  change f_r.natDegree = m_r at hf_deg
  change 1 ≤ m_r at hm_pos
  change ∀ j, (P_flat j).natDegree ≤ m_r - 1 at hP_deg
  change maxCoeff1 f_r ≤ (1 + (d ^ 2 * N_col) * m_r ^ 2 * (D_blk * B_blk)) ^ m_r at hf_height
  change ∀ j k, ((P_flat j).coeff k).natAbs ≤
    m_r * (D_blk * B_blk) * (2 * ((d ^ 2 * N_col) * m_r ^ 2 * (D_blk * B_blk)) + 1) ^ (m_r * m_r) at hP_height
  have hm_le : m_r ≤ 2 * d ^ 3 := by
    have hle : L_r ≤ K_r := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨idx, rfl⟩
      exact (hB_entry_bounds (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2).2.2
    have hsub := Submodule.finrank_mono (show L_r.toSubmodule ≤ K_r.toSubmodule from fun z hz => hle hz)
    exact le_trans hsub hKr_dim
  let P_r : Fin (d ^ 2) → Fin N_col → ℤ[X] := fun i j => P_flat (finProdFinEquiv (i, j))
  -- Size bounds on `maxCoeff1 f_r` and `((P_r i j).coeff b).natAbs`
  have hNcol_le : N_col ≤ d ^ 2 := by
    have hcard := card_ternMonoms_sub_one_eq (by omega : 1 ≤ d)
    -- `N_col = d * (d + 1) / 2 ≤ d^2`
    change (ternMonoms (d - 1)).card ≤ d ^ 2
    rw [hcard]
    have : d * (d + 1) ≤ 2 * d ^ 2 := by nlinarith
    omega
  have hQ_ge2 : 2 ≤ Q := by omega
  have hbase_Q : d + d ^ 2 + S + 1 ≤ 4 * Q ^ 2 := by
    have h1 : d ≤ Q := by omega
    have h2 : S ≤ Q := by omega
    have h3 : d ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : Q ≤ Q ^ 2 := Nat.le_self_pow (by omega) Q
    have h5 : 1 ≤ Q ^ 2 := Nat.pow_pos hQ_pos
    omega
  have hDden_Q : D_den.size ≤ C₀ * 4 ^ e₀ * Q ^ (2 * e₀) := by
    calc D_den.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ := hD_size
      _ ≤ C₀ * (4 * Q ^ 2) ^ e₀ := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hbase_Q e₀)
      _ = C₀ * 4 ^ e₀ * Q ^ (2 * e₀) := by rw [mul_pow, ← pow_mul]; ring
  have hBinf_Q : B_inf.size ≤ C₀ * 4 ^ e₀ * Q ^ (2 * e₀) := by
    have hbase := hbase_Q
    calc B_inf.size ≤ C₀ * (d + d ^ 2 + S + 1) ^ e₀ := hB_size
      _ ≤ C₀ * (4 * Q ^ 2) ^ e₀ := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hbase e₀)
      _ = C₀ * 4 ^ e₀ * Q ^ (2 * e₀) := by rw [mul_pow, ← pow_mul]; ring
  set B_tot : ℕ := D_blk * B_blk
  set R_tot : ℕ := (d ^ 2 * N_col) * m_r ^ 2 * B_tot
  have hBtot_Q : B_tot.size ≤ (2 * C₀ * 4 ^ e₀ + 8) * Q ^ (2 * e₀ + 3) := by
    have hDblk_s : D_blk.size ≤ d * D_den.size + 1 := nat_size_pow_le_c D_den (d - 1) |> fun h =>
      le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1)
    have hBblk_s : B_blk.size ≤ 2 * (d * d ^ 2 + 1) + d * (d ^ 2 + 1 + B_inf.size) + 4 := by
      have hm1 := nat_size_mul_le_c ((d * d ^ 2 + 1) ^ 2) (((d ^ 2 + 1) * B_inf) ^ (d - 1))
      have hp1 := nat_size_pow_le_c (d * d ^ 2 + 1) 2
      have hp2 := nat_size_pow_le_c ((d ^ 2 + 1) * B_inf) (d - 1)
      have hm2 := nat_size_mul_le_c (d ^ 2 + 1) B_inf
      have hs1 := nat_size_le_self_c (d * d ^ 2 + 1)
      have hs2 := nat_size_le_self_c (d ^ 2 + 1)
      have hdm : (d - 1) * ((d ^ 2 + 1) * B_inf).size ≤ d * (d ^ 2 + 1 + B_inf.size) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2s : 2 * (d * d ^ 2 + 1).size ≤ 2 * (d * d ^ 2 + 1) := Nat.mul_le_mul_left 2 hs1
      change (((d * d ^ 2 + 1) ^ 2) * (((d ^ 2 + 1) * B_inf) ^ (d - 1))).size ≤ _
      linarith
    have hm := nat_size_mul_le_c D_blk B_blk
    have hd_Q : d ≤ Q := by omega
    have hQ_p : Q ^ (2 * e₀) ≤ Q ^ (2 * e₀ + 3) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hQ3_p : Q ^ 3 ≤ Q ^ (2 * e₀ + 3) := Nat.pow_le_pow_right hQ_pos (by omega)
    have h1_p : 1 ≤ Q ^ (2 * e₀ + 3) := Nat.pow_pos hQ_pos
    have hQ1_p : Q ≤ Q ^ (2 * e₀ + 3) := Nat.le_self_pow (by omega) Q
    have hdD : d * D_den.size ≤ C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 1) := by
      calc d * D_den.size ≤ Q * (C₀ * 4 ^ e₀ * Q ^ (2 * e₀)) := Nat.mul_le_mul hd_Q hDden_Q
        _ = C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 1) := by rw [pow_succ]; ring
    have hdB : d * B_inf.size ≤ C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 1) := by
      calc d * B_inf.size ≤ Q * (C₀ * 4 ^ e₀ * Q ^ (2 * e₀)) := Nat.mul_le_mul hd_Q hBinf_Q
        _ = C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 1) := by rw [pow_succ]; ring
    have hQ2e1 : Q ^ (2 * e₀ + 1) ≤ Q ^ (2 * e₀ + 3) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hd3_Q : d * d ^ 2 ≤ Q ^ 3 := by
      have : d * d ^ 2 = d ^ 3 := by ring
      rw [this]; exact Nat.pow_le_pow_left hd_Q 3
    have hlin : d * (d ^ 2 + 1 + B_inf.size) = d * d ^ 2 + d + d * B_inf.size := by ring
    have hmul_c : C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 1) ≤ C₀ * 4 ^ e₀ * Q ^ (2 * e₀ + 3) :=
      Nat.mul_le_mul_left _ hQ2e1
    change (D_blk * B_blk).size ≤ _
    linarith
  have hRtot_Q : (2 * R_tot + 1).size ≤ (2 * C₀ * 4 ^ e₀ + 32) * Q ^ (2 * e₀ + 7) := by
    have h1s : (1 : ℕ).size = 1 := by decide
    have h2s : (2 : ℕ).size = 2 := by decide
    have ha := nat_size_add_le_c (2 * R_tot) 1
    have hm0 := nat_size_mul_le_c 2 R_tot
    have hm1 := nat_size_mul_le_c ((d ^ 2 * N_col) * m_r ^ 2) B_tot
    have hm2 := nat_size_mul_le_c (d ^ 2 * N_col) (m_r ^ 2)
    have hs1 : (d ^ 2 * N_col).size ≤ Q ^ 4 := by
      refine le_trans (nat_size_le_self_c _) ?_
      calc d ^ 2 * N_col ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul_left _ hNcol_le
        _ = d ^ 4 := by ring
        _ ≤ Q ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hs2 : (m_r ^ 2).size ≤ 4 * Q ^ 6 := by
      refine le_trans (nat_size_le_self_c _) ?_
      calc m_r ^ 2 ≤ (2 * d ^ 3) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = 4 * d ^ 6 := by ring
        _ ≤ 4 * Q ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 6)
    have hQ4 : Q ^ 4 ≤ Q ^ (2 * e₀ + 7) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hQ6 : Q ^ 6 ≤ Q ^ (2 * e₀ + 7) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hQ3 : Q ^ (2 * e₀ + 3) ≤ Q ^ (2 * e₀ + 7) := Nat.pow_le_pow_right hQ_pos (by omega)
    have h1Q : 1 ≤ Q ^ (2 * e₀ + 7) := Nat.pow_pos hQ_pos
    have hB_le : B_tot.size ≤ (2 * C₀ * 4 ^ e₀ + 8) * Q ^ (2 * e₀ + 7) :=
      le_trans hBtot_Q (Nat.mul_le_mul_left _ hQ3)
    linarith
  refine ⟨f_r, θ_L.1, P_r, by omega, by omega, hf_irred, hf_sqf, hθ_root,
    fun i j => le_trans (hP_deg (finProdFinEquiv (i, j))) (by omega), ?_, ?_, ?_, ?_⟩
  · -- `(maxCoeff1 f_r).size`
    have h1 := le_trans (nat_size_mono_c hf_height) (nat_size_pow_le_c (1 + R_tot) m_r)
    have h2 : (1 + R_tot).size ≤ (2 * R_tot + 1).size := nat_size_mono_c (by omega)
    have hmQ : m_r ≤ 2 * Q ^ 3 := le_trans hm_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3))
    have hmul : m_r * (1 + R_tot).size ≤ (2 * Q ^ 3) * ((2 * C₀ * 4 ^ e₀ + 32) * Q ^ (2 * e₀ + 7)) :=
      Nat.mul_le_mul hmQ (le_trans h2 hRtot_Q)
    have hrw : (2 * Q ^ 3) * ((2 * C₀ * 4 ^ e₀ + 32) * Q ^ (2 * e₀ + 7)) =
        (4 * C₀ * 4 ^ e₀ + 64) * Q ^ (2 * e₀ + 10) := by
      have : Q ^ 3 * Q ^ (2 * e₀ + 7) = Q ^ (2 * e₀ + 10) := by rw [← pow_add]; congr 1; omega
      calc (2 * Q ^ 3) * ((2 * C₀ * 4 ^ e₀ + 32) * Q ^ (2 * e₀ + 7))
          = (4 * C₀ * 4 ^ e₀ + 64) * (Q ^ 3 * Q ^ (2 * e₀ + 7)) := by ring
        _ = _ := by rw [this]
    have hQ10 : Q ^ (2 * e₀ + 10) ≤ Q ^ (2 * e₀ + 16) := Nat.pow_le_pow_right hQ_pos (by omega)
    have h1Q : 1 ≤ Q ^ (2 * e₀ + 16) := Nat.pow_pos hQ_pos
    have hle_c : (4 * C₀ * 4 ^ e₀ + 64) * Q ^ (2 * e₀ + 10) ≤
        (4 * C₀ * 4 ^ e₀ + 64) * Q ^ (2 * e₀ + 16) := Nat.mul_le_mul_left _ hQ10
    have hcoeff_le : 4 * C₀ * 4 ^ e₀ + 65 ≤ 1024 * (C₀ * 4 ^ e₀ + 16) := by
      rw [mul_assoc 4 C₀ (4 ^ e₀)]; omega
    have hbig : (4 * C₀ * 4 ^ e₀ + 65) * Q ^ (2 * e₀ + 16) ≤
        1024 * (C₀ * 4 ^ e₀ + 16) * Q ^ (2 * e₀ + 16) := Nat.mul_le_mul_right _ hcoeff_le
    calc (maxCoeff1 f_r).size
        ≤ m_r * (1 + R_tot).size + 1 := h1
      _ ≤ (4 * C₀ * 4 ^ e₀ + 64) * Q ^ (2 * e₀ + 10) + 1 := Nat.add_le_add_right (hrw ▸ hmul) 1
      _ ≤ (4 * C₀ * 4 ^ e₀ + 64) * Q ^ (2 * e₀ + 16) + Q ^ (2 * e₀ + 16) := Nat.add_le_add hle_c h1Q
      _ = (4 * C₀ * 4 ^ e₀ + 65) * Q ^ (2 * e₀ + 16) := by ring
      _ ≤ 1024 * (C₀ * 4 ^ e₀ + 16) * Q ^ (2 * e₀ + 16) := hbig
  · -- `((P_r i j).coeff b).natAbs.size`
    intro i j b
    have h1 := nat_size_mono_c (hP_height (finProdFinEquiv (i, j)) b)
    have hm1 := nat_size_mul_le_c (m_r * B_tot) ((2 * R_tot + 1) ^ (m_r * m_r))
    have hm2 := nat_size_mul_le_c m_r B_tot
    have hp := nat_size_pow_le_c (2 * R_tot + 1) (m_r * m_r)
    have hmQ : m_r ≤ 2 * Q ^ 3 := le_trans hm_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 3))
    have hm2Q : m_r * m_r ≤ 4 * Q ^ 6 := by
      calc m_r * m_r ≤ (2 * Q ^ 3) * (2 * Q ^ 3) := Nat.mul_le_mul hmQ hmQ
        _ = 4 * Q ^ 6 := by ring
    have hprod : (m_r * m_r) * (2 * R_tot + 1).size ≤
        (8 * C₀ * 4 ^ e₀ + 128) * Q ^ (2 * e₀ + 13) := by
      calc (m_r * m_r) * (2 * R_tot + 1).size
          ≤ (4 * Q ^ 6) * ((2 * C₀ * 4 ^ e₀ + 32) * Q ^ (2 * e₀ + 7)) :=
            Nat.mul_le_mul hm2Q hRtot_Q
        _ = (8 * C₀ * 4 ^ e₀ + 128) * (Q ^ 6 * Q ^ (2 * e₀ + 7)) := by ring
        _ = (8 * C₀ * 4 ^ e₀ + 128) * Q ^ (2 * e₀ + 13) := by
            rw [← pow_add]; congr 2; omega
    have hms : m_r.size ≤ 2 * Q ^ 3 := le_trans (nat_size_le_self_c m_r) hmQ
    have hQ3 : Q ^ 3 ≤ Q ^ (2 * e₀ + 16) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hQ2e3 : Q ^ (2 * e₀ + 3) ≤ Q ^ (2 * e₀ + 16) := Nat.pow_le_pow_right hQ_pos (by omega)
    have hQ2e13 : Q ^ (2 * e₀ + 13) ≤ Q ^ (2 * e₀ + 16) := Nat.pow_le_pow_right hQ_pos (by omega)
    have h1Q : 1 ≤ Q ^ (2 * e₀ + 16) := Nat.pow_pos hQ_pos
    have hB_le : B_tot.size ≤ (2 * C₀ * 4 ^ e₀ + 8) * Q ^ (2 * e₀ + 16) :=
      le_trans hBtot_Q (Nat.mul_le_mul_left _ hQ2e3)
    have hP_le : (m_r * m_r) * (2 * R_tot + 1).size ≤
        (8 * C₀ * 4 ^ e₀ + 128) * Q ^ (2 * e₀ + 16) :=
      le_trans hprod (Nat.mul_le_mul_left _ hQ2e13)
    change ((P_flat (finProdFinEquiv (i, j))).coeff b).natAbs.size ≤ _
    have hcoeff_le : 10 * C₀ * 4 ^ e₀ + 140 ≤ 1024 * (C₀ * 4 ^ e₀ + 16) := by
      rw [mul_assoc 10 C₀ (4 ^ e₀)]; omega
    have hbig : (10 * C₀ * 4 ^ e₀ + 140) * Q ^ (2 * e₀ + 16) ≤
        1024 * (C₀ * 4 ^ e₀ + 16) * Q ^ (2 * e₀ + 16) := Nat.mul_le_mul_right _ hcoeff_le
    calc ((P_flat (finProdFinEquiv (i, j))).coeff b).natAbs.size
        ≤ (m_r * B_tot * (2 * R_tot + 1) ^ (m_r * m_r)).size := h1
      _ ≤ (m_r * B_tot).size + ((2 * R_tot + 1) ^ (m_r * m_r)).size := hm1
      _ ≤ (m_r.size + B_tot.size) + ((m_r * m_r) * (2 * R_tot + 1).size + 1) :=
          Nat.add_le_add hm2 hp
      _ ≤ (2 * Q ^ (2 * e₀ + 16) + (2 * C₀ * 4 ^ e₀ + 8) * Q ^ (2 * e₀ + 16)) +
          ((8 * C₀ * 4 ^ e₀ + 128) * Q ^ (2 * e₀ + 16) + Q ^ (2 * e₀ + 16)) :=
          Nat.add_le_add (Nat.add_le_add (le_trans hms (Nat.mul_le_mul_left 2 hQ3)) hB_le)
            (Nat.add_le_add hP_le h1Q)
      _ = (10 * C₀ * 4 ^ e₀ + 139) * Q ^ (2 * e₀ + 16) := by ring
      _ ≤ (10 * C₀ * 4 ^ e₀ + 140) * Q ^ (2 * e₀ + 16) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 1024 * (C₀ * 4 ^ e₀ + 16) * Q ^ (2 * e₀ + 16) := hbig
  · -- Exact vanishing equivalence at `θ_L.1`
    intro w
    rw [← hB_mulVec_iff w]
    have hq_ne_qbar : (q_den : QbarC) ≠ 0 := Int.cast_ne_zero.mpr hq_ne
    have hval_id : ∀ i j, ((P_r i j).map (Int.castRingHom QbarC)).eval θ_L.1 =
        (q_den : QbarC) * B_mat i j := by
      intro i j
      have h := hP_eval (IntermediateField.val L_r) (finProdFinEquiv (i, j))
      have hyij : y_vec (finProdFinEquiv (i, j)) = B_mat i j := by
        dsimp only [y_vec]; rw [Equiv.symm_apply_apply]
      change ((P_flat (finProdFinEquiv (i, j))).map (Int.castRingHom QbarC)).eval θ_L.1 =
        (q_den : QbarC) * y_vec (finProdFinEquiv (i, j)) at h
      rw [hyij] at h
      exact h
    constructor
    · intro h i
      have h0 := h i
      simp_rw [hval_id, mul_assoc, ← Finset.mul_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left hq_ne_qbar
    · intro h i
      simp_rw [hval_id, mul_assoc]
      rw [← Finset.mul_sum, h i, mul_zero]
  · -- Galois-equivariant vanishing at every root `θ` of `f_r` in `QbarC`
    intro w hw_dvd θ hθ_root' i
    -- Since `f_r` is irreducible over `ℚ` and `f_r(θ_L) = 0 = f_r(θ)`, lift `θ_L ↦ θ` to `σExt : QbarC ≃ₐ[ℚ] QbarC`
    have hmin_eq : minpoly ℚ θ_L.1 = f_r.map (Int.castRingHom ℚ) := by
      have hmon : (f_r.map (Int.castRingHom ℚ)).Monic := _hf_monic.map _
      have haeval : Polynomial.aeval θ_L.1 (f_r.map (Int.castRingHom ℚ)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
        have hc : (algebraMap ℚ QbarC).comp (Int.castRingHom ℚ) = Int.castRingHom QbarC :=
          RingHom.ext_int _ _
        rw [hc]; exact hθ_root
      exact (minpoly.eq_of_irreducible_of_monic hf_irred haeval hmon).symm
    have hmin_root : ((minpoly ℚ θ_L.1).map (algebraMap ℚ QbarC)).eval θ = 0 := by
      rw [hmin_eq, Polynomial.map_map]
      have hc : (algebraMap ℚ QbarC).comp (Int.castRingHom ℚ) = Int.castRingHom QbarC :=
        RingHom.ext_int _ _
      rw [hc]; exact hθ_root'
    obtain ⟨σ_single, hσ_single⟩ := exists_algHom_qbar_of_minpoly_root θ_L.1 hmin_root
    obtain ⟨σExt, hσExt⟩ := exists_algEquiv_extending (σ_single.comp L_r.val)
    have hσExt_θ : σExt θ_L.1 = θ := by
      have h1 := hσExt θ_L
      exact h1.trans hσ_single
    -- Apply `galois_invariant_adjoint_subspace` to `σExt.symm` and `P := ternPolyOfVecQbar (d-1) w`
    set P : MvPolynomial (Fin 3) QbarC := ternPolyOfVecQbar (d - 1) w
    have hP_hom : P.IsHomogeneous (d - 1) := isHomogeneous_ternPolyOfVecQbar (d - 1) w
    have hP'_dvd : D_full ∣ MvPolynomial.aeval ![A, B, C] (P.map σExt.symm.toRingHom) :=
      galois_invariant_adjoint_subspace hg hdegX hdegY htd hd3 hYd hA_deg hB_deg hC_deg
        hbp hcard_le htr hadj hon hD_ne hD_deg hF₁ σExt.symm hP_hom hw_dvd
    have hP'_eq : P.map σExt.symm.toRingHom = ternPolyOfVecQbar (d - 1) (fun j => σExt.symm (w j)) := by
      unfold P ternPolyOfVecQbar
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MvPolynomial.map_monomial]; rfl
    rw [hP'_eq] at hP'_dvd
    have hkr_dvd : (Polynomial.X - Polynomial.C r) ^ k_r ∣
        MvPolynomial.aeval ![A, B, C] (ternPolyOfVecQbar (d - 1) (fun j => σExt.symm (w j))) :=
      dvd_trans (Polynomial.pow_rootMultiplicity_dvd D_full r) hP'_dvd
    have hB_zero := ((hB_mulVec_iff (fun j => σExt.symm (w j))).mpr hkr_dvd) i
    -- Apply `σExt` to `∑ j, B_mat i j * σExt.symm (w j) = 0` and multiply by `q_den`
    have hσ_sum : ∑ j : Fin N_col, σExt (B_mat i j) * w j = 0 := by
      have h1 := congrArg σExt hB_zero
      rw [map_zero, map_sum] at h1
      simpa [map_mul] using h1
    have hP_at_θ : ∀ j : Fin N_col,
        ((P_r i j).map (Int.castRingHom QbarC)).eval θ = (q_den : QbarC) * σExt (B_mat i j) := by
      intro j
      let σL : L_r →ₐ[ℚ] QbarC := σExt.toAlgHom.comp L_r.val
      have h := hP_eval σL (finProdFinEquiv (i, j))
      have hyij : y_vec (finProdFinEquiv (i, j)) = B_mat i j := by
        dsimp only [y_vec]; rw [Equiv.symm_apply_apply]
      change ((P_flat (finProdFinEquiv (i, j))).map (Int.castRingHom QbarC)).eval (σExt θ_L.1) =
        (q_den : QbarC) * σExt (y_vec (finProdFinEquiv (i, j))) at h
      rw [hσExt_θ, hyij] at h
      exact h
    simp_rw [hP_at_θ, mul_assoc]
    rw [← Finset.mul_sum, hσ_sum, mul_zero]

end BranchAlgBlocks

end Smale5
