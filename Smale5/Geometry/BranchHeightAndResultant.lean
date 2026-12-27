import Smale5.Geometry.BranchSystemAssembly
import Smale5.Geometry.SmoothSectionAndConductor

/-! # Branch heights and resultants

Bounds on the conjugates and common denominators of local coefficients combine with a
Liouville estimate to control the resultant calculation.
-/

namespace Smale5

open scoped BigOperators Classical
open Polynomial

private abbrev QbarH := AlgebraicNumbers

/-!
## Section 1: Liouville Norm Lower Bound and Integer-Polynomial Root Bounds
-/

section LiouvilleAndCauchy

/-- Every root `r ∈ ℚ̄` of `minpoly ℚ β` is the image `τ β` under some `ℚ`-algebra
homomorphism `τ : ℚ̄ →ₐ[ℚ] ℚ̄`. -/
lemma exists_algHom_qbar_of_minpoly_root (β : QbarH) {r : QbarH}
    (hr : ((minpoly ℚ β).map (algebraMap ℚ QbarH)).eval r = 0) :
    ∃ τ : QbarH →ₐ[ℚ] QbarH, τ β = r := by
  set K : IntermediateField ℚ QbarH := IntermediateField.adjoin ℚ ({β} : Set QbarH)
  have hβ_int : IsIntegral ℚ β := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic β)
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hβ_int
  have hpb_min : minpoly ℚ pb.gen = minpoly ℚ β := by
    rw [IntermediateField.adjoin.powerBasis_gen hβ_int]
    exact (minpoly.algHom_eq K.val K.val.injective ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩).symm
  have hr' : Polynomial.aeval r (minpoly ℚ pb.gen) = 0 := by
    rw [hpb_min, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hr
  let φ : K →ₐ[ℚ] QbarH := pb.lift r hr'
  have hφ_β : φ ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩ = r := by
    have hgen : pb.gen = ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩ :=
      IntermediateField.adjoin.powerBasis_gen hβ_int
    rw [← hgen, pb.lift_gen]
  let τ : QbarH →ₐ[ℚ] QbarH := (φ.liftNormal QbarH : QbarH →ₐ[ℚ] QbarH)
  refine ⟨τ, ?_⟩
  have h1 : τ (algebraMap K QbarH ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩) =
      φ ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩ :=
    AlgHom.liftNormal_commutes φ QbarH ⟨β, IntermediateField.subset_adjoin ℚ _ rfl⟩
  exact h1.trans hφ_β

/-- **Liouville Norm Lower Bound for Nonzero Algebraic Integers**:
If `β ∈ ℚ̄` is a nonzero algebraic integer with `[ℚ(β) : ℚ] ≤ D` (`1 ≤ D`) and
`∀ σ : ℚ̄ →+* ℂ, ‖σ β‖ ≤ B` (`1 ≤ B`), then for every `σ₀ : ℚ̄ →+* ℂ`,
`(B : ℝ)⁻¹ ^ (D - 1) ≤ ‖σ₀ β‖`. -/
theorem liouville_algInt_norm_lower_bound {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B)
    {β : QbarH} (hβ_ne : β ≠ 0) (hβ_int : IsIntegral ℤ β)
    (hdeg : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set QbarH)) ≤ D)
    (hnorm : ∀ σ : QbarH →+* ℂ, ‖σ β‖ ≤ (B : ℝ))
    (σ₀ : QbarH →+* ℂ) :
    ((B : ℝ)⁻¹) ^ (D - 1) ≤ ‖σ₀ β‖ := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set fZ : ℤ[X] := minpoly ℤ β
  set fQ : ℚ[X] := minpoly ℚ β
  have hfZ_mon : fZ.Monic := minpoly.monic hβ_int
  have hfZ_mapQ : fZ.map (Int.castRingHom ℚ) = fQ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int).symm
  have hβ_intQ : IsIntegral ℚ β := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic β)
  have hm_eq : fQ.natDegree = Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set QbarH)) := by
    rw [← IntermediateField.adjoin.powerBasis_dim hβ_intQ, (IntermediateField.adjoin.powerBasis hβ_intQ).finrank]
  have hfZ_deg : fZ.natDegree = fQ.natDegree := by
    rw [← hfZ_mapQ, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hm_pos : 1 ≤ fZ.natDegree := by
    rw [hfZ_deg]
    exact Nat.succ_le_of_lt (minpoly.natDegree_pos hβ_intQ)
  have hm_le : fZ.natDegree ≤ D := by rw [hfZ_deg, hm_eq]; exact hdeg
  -- Constant term `fZ.coeff 0` is a nonzero integer
  have hfZ_c0_ne : fZ.coeff 0 ≠ 0 := by
    intro h0
    have hX_dvd : (Polynomial.X : ℚ[X]) ∣ fQ := by
      rw [Polynomial.X_dvd_iff, ← hfZ_mapQ, Polynomial.coeff_map, h0, map_zero]
    have hfQ_irr : Irreducible fQ := minpoly.irreducible hβ_intQ
    have hX_irr : Irreducible (Polynomial.X : ℚ[X]) := Polynomial.irreducible_X
    obtain ⟨u, hu⟩ := hX_dvd
    have hu_unit : IsUnit u := (hfQ_irr.isUnit_or_isUnit hu).resolve_left hX_irr.not_isUnit
    have hfQ_ev : Polynomial.aeval β fQ = 0 := minpoly.aeval ℚ β
    rw [hu, map_mul, Polynomial.aeval_X] at hfQ_ev
    have hu_ne : Polynomial.aeval β u ≠ 0 := by
      obtain ⟨v, hv⟩ := hu_unit
      intro h0'
      have h1 := congrArg (Polynomial.aeval β) v.mul_inv
      rw [hv, map_mul, map_one, h0', zero_mul] at h1
      exact zero_ne_one h1
    exact hβ_ne ((mul_eq_zero.mp hfQ_ev).resolve_right hu_ne)
  -- Map `fZ` to `QbarH[X]` and split into linear factors
  set fA : QbarH[X] := fZ.map (Int.castRingHom QbarH)
  have hfA_mon : fA.Monic := hfZ_mon.map _
  have hfA_deg : fA.natDegree = fZ.natDegree := hfZ_mon.natDegree_map _
  have hfA_split : fA.Splits := IsAlgClosed.splits fA
  have hfA_prod : fA = (fA.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h := hfA_split.eq_prod_roots
    rw [hfA_mon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hcards : fA.roots.card = fZ.natDegree := by
    rw [← hfA_split.natDegree_eq_card_roots, hfA_deg]
  -- Evaluate at `0` in `QbarH`, then apply `σ₀ : QbarH →+* ℂ`
  have hprod_norm : (fA.roots.map fun r : QbarH => ‖σ₀ r‖).prod = ‖(fZ.coeff 0 : ℂ)‖ := by
    have hev0 : fA.eval 0 = (fA.roots.map fun r => -r).prod := by
      conv_lhs => rw [hfA_prod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1; ext r; simp
    have hfA0 : fA.eval 0 = (fZ.coeff 0 : QbarH) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]; rfl
    have hσ0_c0 : σ₀ (fA.eval 0) = (fZ.coeff 0 : ℂ) := by
      rw [hfA0, map_intCast]
    rw [← hσ0_c0, hev0]
    have hmp : ∀ m : Multiset QbarH,
        ‖σ₀ (m.map fun r => -r).prod‖ = (m.map fun r => ‖σ₀ r‖).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          map_mul, map_neg, norm_mul, norm_neg, ih]
    exact (hmp fA.roots).symm
  have h1_le_prod : (1 : ℝ) ≤ (fA.roots.map fun r : QbarH => ‖σ₀ r‖).prod := by
    rw [hprod_norm, Complex.norm_intCast]
    have h1 : 1 ≤ (fZ.coeff 0).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hfZ_c0_ne)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
  -- Show `β ∈ fA.roots`
  have hβ_mem : β ∈ fA.roots := by
    rw [Polynomial.mem_roots hfA_mon.ne_zero, Polynomial.IsRoot.def]
    have hm := minpoly.aeval ℤ β
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hm
    exact hm
  -- Peel `β` out of `fA.roots`
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hβ_mem
  have hR_card : R.card = fZ.natDegree - 1 := by
    have := congrArg Multiset.card hR
    rw [hcards, Multiset.card_cons] at this
    omega
  -- Every root `r ∈ R` satisfies `‖σ₀ r‖ ≤ B`
  have hroot_le : ∀ r ∈ R, ‖σ₀ r‖ ≤ (B : ℝ) := by
    intro r hr
    have hr_mem : r ∈ fA.roots := hR ▸ Multiset.mem_cons_of_mem hr
    have hr_ev : fA.eval r = 0 := (Polynomial.mem_roots hfA_mon.ne_zero).mp hr_mem
    have hr_fQ : (fQ.map (algebraMap ℚ QbarH)).eval r = 0 := by
      rw [← hfZ_mapQ, Polynomial.map_map]
      have hcomp : (algebraMap ℚ QbarH).comp (Int.castRingHom ℚ) = Int.castRingHom QbarH :=
        RingHom.ext_int _ _
      rw [hcomp]
      exact hr_ev
    obtain ⟨τ, hτ⟩ := exists_algHom_qbar_of_minpoly_root β hr_fQ
    have := hnorm (σ₀.comp τ.toRingHom)
    simpa [hτ] using this
  -- Bound the product over `R` by `B ^ (D - 1)`
  have hR_prod_le : (R.map fun r : QbarH => ‖σ₀ r‖).prod ≤ (B : ℝ) ^ (D - 1) := by
    have h1 : (R.map fun r : QbarH => ‖σ₀ r‖).prod ≤ (B : ℝ) ^ R.card := by
      have hprod : ∀ m : Multiset QbarH,
          (∀ r ∈ m, ‖σ₀ r‖ ≤ (B : ℝ)) → (m.map fun r => ‖σ₀ r‖).prod ≤ (B : ℝ) ^ m.card := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          have ha : ‖σ₀ a‖ ≤ (B : ℝ) := hm a (Multiset.mem_cons_self a s)
          have hs : (s.map fun r => ‖σ₀ r‖).prod ≤ (B : ℝ) ^ s.card :=
            ih (fun r hr => hm r (Multiset.mem_cons_of_mem hr))
          have hs_nn : 0 ≤ (s.map fun r => ‖σ₀ r‖).prod :=
            Multiset.prod_nonneg (fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact norm_nonneg _)
          exact mul_le_mul ha hs hs_nn (le_of_lt hB_pos)
      exact hprod R hroot_le
    calc (R.map fun r : QbarH => ‖σ₀ r‖).prod
        ≤ (B : ℝ) ^ R.card := h1
      _ ≤ (B : ℝ) ^ (D - 1) := pow_le_pow_right₀ hB_ge1 (by omega)
  -- Combine `1 ≤ ‖σ₀ β‖ * (R.map ‖σ₀ ·‖).prod ≤ ‖σ₀ β‖ * B ^ (D - 1)`
  have h1_le : (1 : ℝ) ≤ ‖σ₀ β‖ * (B : ℝ) ^ (D - 1) := by
    rw [hR, Multiset.map_cons, Multiset.prod_cons] at h1_le_prod
    exact le_trans h1_le_prod (mul_le_mul_of_nonneg_left hR_prod_le (norm_nonneg _))
  rw [inv_pow]
  exact (inv_le_iff_one_le_mul₀ (pow_pos hB_pos _)).mpr (by linarith)

/-- For any nonzero integer polynomial `R ∈ ℤ[X]` and root `x ∈ ℚ̄`,
`R.leadingCoeff.natAbs * x` is an algebraic integer. -/
theorem intPoly_root_isIntegral_leadingCoeff_mul {R : ℤ[X]} (hR : R ≠ 0) {x : QbarH}
    (hx : (R.map (Int.castRingHom QbarH)).eval x = 0) :
    IsIntegral ℤ ((R.leadingCoeff.natAbs : QbarH) * x) := by
  by_cases hdeg0 : R.natDegree = 0
  · exfalso
    have hReq := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : R.coeff 0 ≠ 0 := fun h0 => hR (by rw [hReq, h0, map_zero])
    rw [hReq, Polynomial.map_C, Polynomial.eval_C] at hx
    exact hc0 (Int.cast_injective (α := QbarH) (by simpa using hx))
  · set n := R.natDegree
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hdeg0
    set lc : ℤ := R.leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
    -- Construct monic polynomial `Q(T) = ∑_{i=0}^n R_i * lc^{n - 1 - i} * T^i` (with `Q_n = 1`)
    let Q : ℤ[X] := Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (R.coeff i * lc ^ (n - 1 - i)) * Polynomial.X ^ i
    have hQ_mon : Q.Monic := by
      have hsum_deg : (∑ i ∈ Finset.range n,
          Polynomial.C (R.coeff i * lc ^ (n - 1 - i)) * Polynomial.X ^ i).natDegree < n := by
        have hle : (∑ i ∈ Finset.range n,
            Polynomial.C (R.coeff i * lc ^ (n - 1 - i)) * Polynomial.X ^ i).natDegree ≤ n - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)
        omega
      exact (Polynomial.monic_X_pow n).add_of_left (by
        by_cases hs : (∑ i ∈ Finset.range n,
            Polynomial.C (R.coeff i * lc ^ (n - 1 - i)) * Polynomial.X ^ i) = 0
        · rw [hs, Polynomial.degree_zero, Polynomial.degree_X_pow]; exact WithBot.bot_lt_coe n
        · rw [Polynomial.degree_eq_natDegree hs, Polynomial.degree_X_pow]; exact_mod_cast hsum_deg)
    have hQ_ev : Polynomial.aeval ((lc : QbarH) * x) Q = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have h1 : (Q.map (Int.castRingHom QbarH)).eval ((lc : QbarH) * x) =
          (lc : QbarH) ^ (n - 1) * (R.map (Int.castRingHom QbarH)).eval x := by
        dsimp only [Q]
        rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
        have hR_sum : R = ∑ i ∈ Finset.range (n + 1), Polynomial.C (R.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow R
        conv_rhs => rw [hR_sum]
        rw [Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_range_succ]
        conv_rhs => rw [add_comm]
        congr 1
        · simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Int.coe_castRingHom]
          have hlc_eq : R.coeff n = lc := rfl
          rw [hlc_eq, mul_pow, ← mul_assoc, ← pow_succ]
          congr 2; omega
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            Int.coe_castRingHom, Int.cast_mul, Int.cast_pow]
          rw [mul_pow]
          have hexp : n - 1 - i + i = n - 1 := by omega
          calc (R.coeff i : QbarH) * (lc : QbarH) ^ (n - 1 - i) * ((lc : QbarH) ^ i * x ^ i)
              = (lc : QbarH) ^ (n - 1 - i + i) * ((R.coeff i : QbarH) * x ^ i) := by
                rw [pow_add]; ring
            _ = (lc : QbarH) ^ (n - 1) * ((R.coeff i : QbarH) * x ^ i) := by rw [hexp]
      change (Q.map (Int.castRingHom QbarH)).eval ((lc : QbarH) * x) = 0
      rw [h1, hx, mul_zero]
    have hlc_int : IsIntegral ℤ ((lc : QbarH) * x) := ⟨Q, hQ_mon, hQ_ev⟩
    rcases Int.natAbs_eq lc with hpos | hneg
    · have heq : ((R.leadingCoeff.natAbs : ℕ) : QbarH) = (lc : QbarH) := by
        rw [← Int.cast_natCast]; exact congrArg (Int.cast : ℤ → QbarH) hpos.symm
      rw [heq]; exact hlc_int
    · have heq : ((R.leadingCoeff.natAbs : ℕ) : QbarH) * x = -((lc : QbarH) * x) := by
        have hcast : (lc : QbarH) = -((R.leadingCoeff.natAbs : ℕ) : QbarH) := by
          have := congrArg (Int.cast : ℤ → QbarH) hneg
          simpa using this
        rw [hcast]; ring
      rw [heq]; exact hlc_int.neg

/-- **Cauchy Root Bound** for roots of nonzero integer polynomials:
if `R ∈ ℤ[X]` is nonzero and `(R.map (Int.castRingHom QbarH)).eval x = 0`, then for every
`σ : ℚ̄ →+* ℂ`, `‖σ x‖ ≤ 1 + maxCoeff1 R`. -/
theorem intPoly_root_norm_le_cauchy {R : ℤ[X]} (hR : R ≠ 0) {x : QbarH}
    (hx : (R.map (Int.castRingHom QbarH)).eval x = 0) (σ : QbarH →+* ℂ) :
    ‖σ x‖ ≤ 1 + (maxCoeff1 R : ℝ) := by
  set z : ℂ := σ x
  by_cases hz : ‖z‖ ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) (maxCoeff1 R)]
  · push Not at hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_sub_pos : 0 < ‖z‖ - 1 := by linarith
    set n := R.natDegree
    have hlc_ne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
    have hlc_ge1 : (1 : ℝ) ≤ ‖(R.leadingCoeff : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have h1 : 1 ≤ R.leadingCoeff.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hlc_ne)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h1
    have hRz : (R.map (Int.castRingHom ℂ)).eval z = 0 := by
      have hcomp : (Int.castRingHom ℂ) = σ.comp (Int.castRingHom QbarH) := RingHom.ext_int _ _
      rw [hcomp, ← Polynomial.map_map]
      have h1 : ((R.map (Int.castRingHom QbarH)).map σ).eval (σ x) = σ ((R.map (Int.castRingHom QbarH)).eval x) :=
        Polynomial.eval_map_apply σ x
      simp [z, hx, h1]
    -- Split `0 = lc * z^n + ∑_{i < n} R_i * z^i`
    have hsplit : (R.leadingCoeff : ℂ) * z ^ n =
        -(∑ i ∈ Finset.range n, (R.coeff i : ℂ) * z ^ i) := by
      have hsum : (R.map (Int.castRingHom ℂ)).eval z =
          ∑ i ∈ Finset.range (n + 1), (R.coeff i : ℂ) * z ^ i := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow R]
        rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [hsum, Finset.sum_range_succ] at hRz
      have hlc_eq : R.coeff n = R.leadingCoeff := rfl
      rw [hlc_eq] at hRz
      exact eq_neg_of_add_eq_zero_right hRz
    have hnorm_le : ‖(R.leadingCoeff : ℂ)‖ * ‖z‖ ^ n ≤
        (maxCoeff1 R : ℝ) * ∑ i ∈ Finset.range n, ‖z‖ ^ i := by
      calc ‖(R.leadingCoeff : ℂ)‖ * ‖z‖ ^ n
          = ‖(R.leadingCoeff : ℂ) * z ^ n‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ i ∈ Finset.range n, (R.coeff i : ℂ) * z ^ i‖ := by rw [hsplit, norm_neg]
        _ ≤ ∑ i ∈ Finset.range n, ‖(R.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range n, (maxCoeff1 R : ℝ) * ‖z‖ ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
            have hle : (R.coeff i).natAbs ≤ maxCoeff1 R := by
              by_cases hi0 : R.coeff i = 0
              · simp [hi0]
              · exact Finset.le_sup (f := fun k => (R.coeff k).natAbs) (Polynomial.mem_support_iff.mpr hi0)
            have hleR : |(R.coeff i : ℝ)| ≤ (maxCoeff1 R : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
            exact mul_le_mul_of_nonneg_right hleR (pow_nonneg (norm_nonneg _) _)
        _ = (maxCoeff1 R : ℝ) * ∑ i ∈ Finset.range n, ‖z‖ ^ i := by rw [Finset.mul_sum]
    have hgeom : (∑ i ∈ Finset.range n, ‖z‖ ^ i) * (‖z‖ - 1) = ‖z‖ ^ n - 1 := by
      have := geom_sum_mul ‖z‖ n
      exact this
    have h1 : ‖z‖ ^ n * (‖z‖ - 1) ≤ (maxCoeff1 R : ℝ) * (‖z‖ ^ n - 1) := by
      calc ‖z‖ ^ n * (‖z‖ - 1)
          ≤ (‖(R.leadingCoeff : ℂ)‖ * ‖z‖ ^ n) * (‖z‖ - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hz_sub_pos)
            nlinarith [pow_nonneg (norm_nonneg z) n]
        _ ≤ ((maxCoeff1 R : ℝ) * ∑ i ∈ Finset.range n, ‖z‖ ^ i) * (‖z‖ - 1) :=
            mul_le_mul_of_nonneg_right hnorm_le (le_of_lt hz_sub_pos)
        _ = (maxCoeff1 R : ℝ) * ((∑ i ∈ Finset.range n, ‖z‖ ^ i) * (‖z‖ - 1)) := by ring
        _ = (maxCoeff1 R : ℝ) * (‖z‖ ^ n - 1) := by rw [hgeom]
    have h2 : ‖z‖ ^ n * (‖z‖ - 1) ≤ (maxCoeff1 R : ℝ) * ‖z‖ ^ n := by
      have hM_nn : (0 : ℝ) ≤ (maxCoeff1 R : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow_pos : (0 : ℝ) < ‖z‖ ^ n := pow_pos hz_pos n
    nlinarith

/-- Degree bound for a root of a nonzero integer polynomial: `[ℚ(x) : ℚ] ≤ R.natDegree`. -/
theorem intPoly_root_finrank_le {R : ℤ[X]} (hR : R ≠ 0) {x : QbarH}
    (hx : (R.map (Int.castRingHom QbarH)).eval x = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set QbarH)) ≤ R.natDegree := by
  have hx_int : IsIntegral ℚ x := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic x)
  have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set QbarH)) = (minpoly ℚ x).natDegree := by
    rw [← IntermediateField.adjoin.powerBasis_dim hx_int, (IntermediateField.adjoin.powerBasis hx_int).finrank]
  rw [hfin]
  have hRQ_ne : R.map (Int.castRingHom ℚ) ≠ 0 :=
    fun h0 => hR (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by rw [Polynomial.map_zero]; exact h0))
  have hRQ_ev : Polynomial.aeval x (R.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ QbarH).comp (Int.castRingHom ℚ) = Int.castRingHom QbarH :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval_map]
    exact hx
  have hdvd : minpoly ℚ x ∣ R.map (Int.castRingHom ℚ) := minpoly.dvd ℚ x hRQ_ev
  calc (minpoly ℚ x).natDegree
      ≤ (R.map (Int.castRingHom ℚ)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hRQ_ne
    _ = R.natDegree := Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective R

end LiouvilleAndCauchy


/-!
## Section 2: Finite and Infinite Branch Polynomials and Resultant Transfer
-/

section BranchPolynomials

private lemma map_resultant_gen {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q : R[X]) (m n : ℕ) :
    f (Polynomial.resultant p q m n) = Polynomial.resultant (p.map f) (q.map f) m n := by
  rw [Polynomial.resultant, Polynomial.resultant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left, apply_ite f, map_zero, Polynomial.coeff_map]
  · simp only [Fin.addCases_right, apply_ite f, map_zero, Polynomial.coeff_map]

private lemma bivToPolyYHom_coeff_coeff_local (g : IntBivPoly) (i j : ℕ) :
    ((bivToPolyYHom g).coeff j).coeff i =
      g.coeff (Finsupp.equivFunOnFinite.symm ![i, j]) := by
  have hmon : ∀ (m : Fin 2 →₀ ℕ) (c : ℤ),
      bivToPolyYHom (MvPolynomial.monomial m c) =
        Polynomial.monomial (m 1) (Polynomial.monomial (m 0) c) := by
    intro m c
    unfold bivToPolyYHom
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [RingHom.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [g.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [hmon, Polynomial.coeff_monomial]
  let e₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![i, j]
  have he₀0 : e₀ 0 = i := rfl
  have he₀1 : e₀ 1 = j := rfl
  by_cases hmem : e₀ ∈ g.support
  · rw [Finset.sum_eq_single e₀]
    · simp only [he₀0, he₀1, ↓reduceIte, Polynomial.coeff_monomial]; rfl
    · intro m _ hne
      by_cases hm1 : m 1 = j
      · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
        have hm0 : m 0 ≠ i := by
          intro h0; apply hne; ext k; fin_cases k
          · exact h0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        rw [ite_eq_right hm0]
      · rw [ite_eq_right hm1, Polynomial.coeff_zero]
    · intro hnot; exact False.elim (hnot hmem)
  · have hzero : g.coeff e₀ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hmem
    rw [hzero]
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hm1 : m 1 = j
    · rw [ite_eq_left hm1, Polynomial.coeff_monomial]
      by_cases hm0 : m 0 = i
      · exfalso
        have hmeq : m = e₀ := by
          ext k; fin_cases k
          · exact hm0.trans he₀0.symm
          · exact hm1.trans he₀1.symm
        exact hmem (hmeq ▸ hm)
      · rw [ite_eq_right hm0]
    · rw [ite_eq_right hm1, Polynomial.coeff_zero]

private lemma degreeOf_one_eq_totalDegree_of_Y_top {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hYd : g.coeff (Finsupp.single 1 d) ≠ 0) :
    g.degreeOf 1 = d := by
  apply le_antisymm
  · exact htd ▸ degreeOf_one_le_totalDegree g
  · rw [MvPolynomial.degreeOf_eq_sup]
    have hmem : Finsupp.single (1 : Fin 2) d ∈ g.support := MvPolynomial.mem_support_iff.mpr hYd
    have h1 : (Finsupp.single (1 : Fin 2) d) 1 = d := Finsupp.single_eq_same
    rw [← h1]
    exact Finset.le_sup (f := fun e : Fin 2 →₀ ℕ => e 1) hmem

private lemma aeval_map_intCast_eq {σ : Type*} {A : Type*} [CommRing A] [Algebra QbarH A]
    (v : σ → A) (p : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (p.map (Int.castRingHom QbarH)) = MvPolynomial.aeval v p := by
  have h : (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map (Int.castRingHom QbarH)) =
      (MvPolynomial.aeval v : MvPolynomial σ ℤ →ₐ[ℤ] A).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro i; simp
  exact congrArg (fun f => f p) h

/-- Ring homomorphism `ℤ[X] →+* ℚ̄[s]` substituting `X ↦ x_α + s^e`. -/
noncomputable def finiteBranchCoeffHom (x_α : QbarH) (e : ℕ) : ℤ[X] →+* QbarH[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom QbarH))
    (Polynomial.C x_α + Polynomial.X ^ e)

lemma finiteBranchCoeffHom_eq_comp (x_α : QbarH) (e : ℕ) (p : ℤ[X]) :
    finiteBranchCoeffHom x_α e p =
      (p.map (Int.castRingHom QbarH)).comp (Polynomial.C x_α + Polynomial.X ^ e) := by
  unfold finiteBranchCoeffHom
  rw [Polynomial.comp, Polynomial.eval₂_map]
  rfl

/-- The local finite-branch polynomial `G_fin(s, Y) = g(x_α + s^e, Y) ∈ (ℚ̄[s])[Y]`. -/
noncomputable def finiteBranchPoly (g : IntBivPoly) (x_α : QbarH) (e : ℕ) :
    Polynomial (Polynomial QbarH) :=
  (bivToPolyYHom g).map (finiteBranchCoeffHom x_α e)

lemma finiteBranchPoly_eval_eq_homogBiv {g : IntBivPoly} {d : ℕ} (_htd : g.totalDegree ≤ d)
    (x_α : QbarH) (e : ℕ) (y : Polynomial QbarH) :
    (finiteBranchPoly g x_α e).eval y =
      MvPolynomial.aeval ![Polynomial.C x_α + Polynomial.X ^ e, y, 1]
        ((homogBiv g d).map (Int.castRingHom QbarH)) := by
  rw [aeval_map_intCast_eq]
  have hhom : (MvPolynomial.aeval ![Polynomial.C x_α + Polynomial.X ^ e, y, 1] :
      MvPolynomial (Fin 3) ℤ →ₐ[ℤ] QbarH[X]) (homogBiv g d) =
      (MvPolynomial.aeval ![Polynomial.C x_α + Polynomial.X ^ e, y] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] QbarH[X]) g := by
    conv_rhs => rw [g.as_sum]
    unfold homogBiv
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  refine Eq.trans ?_ hhom.symm
  unfold finiteBranchPoly
  rw [Polynomial.eval_map]
  have hcomp : (Polynomial.eval₂RingHom (finiteBranchCoeffHom x_α e) y).comp bivToPolyYHom =
      (MvPolynomial.aeval ![Polynomial.C x_α + Polynomial.X ^ e, y] :
        MvPolynomial (Fin 2) ℤ →ₐ[ℤ] QbarH[X]).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro i; fin_cases i <;> simp [bivToPolyYHom, finiteBranchCoeffHom]
  exact congrArg (fun f => f g) hcomp

lemma finiteBranchPoly_coeff_d {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (x_α : QbarH) (e : ℕ) :
    (finiteBranchPoly g x_α e).coeff d =
      Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarH) := by
  unfold finiteBranchPoly
  rw [Polynomial.coeff_map]
  have hcd : (bivToPolyYHom g).coeff d = Polynomial.C (g.coeff (Finsupp.single 1 d)) := by
    ext i
    rw [bivToPolyYHom_coeff_coeff_local, Polynomial.coeff_C]
    by_cases hi : i = 0
    · subst hi; rw [ite_eq_left rfl]
      congr 1; ext k; fin_cases k <;> simp [Finsupp.equivFunOnFinite]
    · rw [ite_eq_right hi]
      by_contra hne
      have hmem : Finsupp.equivFunOnFinite.symm ![i, d] ∈ g.support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle := MvPolynomial.le_totalDegree hmem
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
      change i + d ≤ g.totalDegree at hle
      omega
  rw [hcd]
  simp [finiteBranchCoeffHom]

lemma finiteBranchPoly_natDegree {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (x_α : QbarH) (e : ℕ) :
    (finiteBranchPoly g x_α e).natDegree = d := by
  apply le_antisymm
  · refine le_trans Polynomial.natDegree_map_le ?_
    rw [natDegree_bivToPolyYHom_eq_degreeOf_one, degreeOf_one_eq_totalDegree_of_Y_top htd hYd]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [finiteBranchPoly_coeff_d htd]
    intro h0
    have := congrArg (fun p : QbarH[X] => p.coeff 0) h0
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero, Int.cast_eq_zero] at this
    exact hYd this

lemma finiteBranchCoeffHom_natDegree_le (x_α : QbarH) (e : ℕ) (p : ℤ[X]) :
    (finiteBranchCoeffHom x_α e p).natDegree ≤ p.natDegree * e := by
  rw [finiteBranchCoeffHom_eq_comp]
  calc ((p.map (Int.castRingHom QbarH)).comp (Polynomial.C x_α + Polynomial.X ^ e)).natDegree
      ≤ (p.map (Int.castRingHom QbarH)).natDegree * (Polynomial.C x_α + Polynomial.X ^ e).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ p.natDegree * e := by
        apply Nat.mul_le_mul Polynomial.natDegree_map_le
        exact le_trans (Polynomial.natDegree_add_le _ _) (by simp)

lemma finiteBranchPoly_coeff_natDegree_le {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (x_α : QbarH) (e : ℕ) (j : ℕ) :
    ((finiteBranchPoly g x_α e).coeff j).natDegree ≤ d * e := by
  unfold finiteBranchPoly
  rw [Polynomial.coeff_map]
  refine le_trans (finiteBranchCoeffHom_natDegree_le x_α e _) ?_
  apply Nat.mul_le_mul_right e
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [bivToPolyYHom_coeff_coeff_local]
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm ![i, j] ∈ g.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  change i + j ≤ g.totalDegree at hle
  omega

lemma finiteBranchPoly_resultant_eq {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hYd : g.coeff (Finsupp.single 1 d) ≠ 0)
    (x_α : QbarH) (e : ℕ) :
    (finiteBranchPoly g x_α e).resultant (finiteBranchPoly g x_α e).derivative d (d - 1) =
      finiteBranchCoeffHom x_α e (exactYDiscriminant g) := by
  unfold finiteBranchPoly exactYDiscriminant
  rw [degreeOf_one_eq_totalDegree_of_Y_top htd hYd, Polynomial.derivative_map]
  exact (map_resultant_gen (finiteBranchCoeffHom x_α e) (bivToPolyYHom g)
    (Polynomial.derivative (bivToPolyYHom g)) d (d - 1)).symm

lemma finiteBranchCoeffHom_ne_zero {p : ℤ[X]} (hp : p ≠ 0) (x_α : QbarH) {e : ℕ} (he : 1 ≤ e) :
    finiteBranchCoeffHom x_α e p ≠ 0 := by
  rw [finiteBranchCoeffHom_eq_comp]
  set pA : QbarH[X] := p.map (Int.castRingHom QbarH)
  have hpA_ne : pA ≠ 0 := fun h0 =>
    hp (Polynomial.map_injective (Int.castRingHom QbarH) Int.cast_injective
      (by rw [Polynomial.map_zero]; exact h0))
  intro hcomp0
  have hq_deg : (Polynomial.C x_α + (Polynomial.X : QbarH[X]) ^ e).natDegree = e := by
    rw [add_comm]
    refine (Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_).trans (Polynomial.natDegree_X_pow e)
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hdeg : (pA.comp (Polynomial.C x_α + Polynomial.X ^ e)).natDegree =
      pA.natDegree * e := by
    rw [Polynomial.natDegree_comp, hq_deg]
  by_cases hpdeg : pA.natDegree = 0
  · have hpeq := Polynomial.eq_C_of_natDegree_eq_zero hpdeg
    rw [hpeq, Polynomial.C_comp] at hcomp0
    exact hpA_ne (by rw [hpeq, hcomp0])
  · have hpos : 0 < (pA.comp (Polynomial.C x_α + Polynomial.X ^ e)).natDegree := by
      rw [hdeg]; exact Nat.mul_pos (Nat.pos_of_ne_zero hpdeg) (by omega)
    rw [hcomp0, Polynomial.natDegree_zero] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- Integrality and archimedean norm bounds for coefficients of `finiteBranchCoeffHom x_α e p`
in terms of `p.natDegree`, `maxCoeff1 p`, and a denominator/norm bound for `x_α`. -/
lemma finiteBranchCoeffHom_coeff_bounds {p : ℤ[X]} {x_α : QbarH} {L_x B_x : ℕ}
    (_hLx : 1 ≤ L_x) (hBx : 1 ≤ B_x)
    (hx_int : IsIntegral ℤ ((L_x : QbarH) * x_α))
    (hx_norm : ∀ σ : QbarH →+* ℂ, ‖σ x_α‖ ≤ (B_x : ℝ))
    (e k : ℕ) :
    IsIntegral ℤ (((L_x ^ p.natDegree : ℕ) : QbarH) * (finiteBranchCoeffHom x_α e p).coeff k) ∧
    (∀ σ : QbarH →+* ℂ,
      ‖σ ((finiteBranchCoeffHom x_α e p).coeff k)‖ ≤
        ((p.natDegree + 1) * maxCoeff1 p * 2 ^ p.natDegree * B_x ^ p.natDegree : ℝ)) := by
  have h_expand : finiteBranchCoeffHom x_α e p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C ((p.coeff i : ℤ) : QbarH) * (Polynomial.C x_α + Polynomial.X ^ e) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [finiteBranchCoeffHom]
  have hbinom : ∀ i : ℕ, ((Polynomial.C x_α + Polynomial.X ^ e) ^ i).coeff k =
      ∑ r ∈ Finset.range (i + 1),
        if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0 := by
    intro i
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← pow_mul, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ (e * r)), Polynomial.coeff_C_mul_X_pow]
    rw [mul_comm r e]
    by_cases hre : k = e * r
    · rw [ite_eq_left hre, ite_eq_left hre.symm]; ring
    · rw [ite_eq_right hre, ite_eq_right (Ne.symm hre)]
  have hcoeff : (finiteBranchCoeffHom x_α e p).coeff k =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        ((p.coeff i : ℤ) : QbarH) *
          ∑ r ∈ Finset.range (i + 1),
            if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0 := by
    rw [h_expand, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, hbinom i]
  constructor
  · rw [hcoeff, Finset.mul_sum]
    refine IsIntegral.sum _ fun i hi => ?_
    have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine IsIntegral.sum _ fun r hr => ?_
    have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hre : r * e = k
    · rw [ite_eq_left hre]
      have hpow_int : IsIntegral ℤ (((L_x ^ (i - r) : ℕ) : QbarH) * x_α ^ (i - r)) := by
        have h1 : (((L_x ^ (i - r) : ℕ) : QbarH) * x_α ^ (i - r)) = ((L_x : QbarH) * x_α) ^ (i - r) := by
          push_cast; rw [mul_pow]
        rw [h1]
        exact hx_int.pow _
      have hexp : p.natDegree = (p.natDegree - (i - r)) + (i - r) := by omega
      have hfactor : (((L_x ^ p.natDegree : ℕ) : QbarH)) *
          (((p.coeff i : ℤ) : QbarH) * ((Nat.choose i r : QbarH) * x_α ^ (i - r))) =
          (((L_x ^ (p.natDegree - (i - r)) : ℕ) : QbarH) * ((p.coeff i : ℤ) : QbarH) *
            (Nat.choose i r : QbarH)) *
          (((L_x ^ (i - r) : ℕ) : QbarH) * x_α ^ (i - r)) := by
        conv_lhs => rw [hexp, pow_add]
        push_cast; ring
      rw [hfactor]
      exact ((isIntegral_natCast (a := L_x ^ (p.natDegree - (i - r)))).mul
        (isIntegral_intCast (n := p.coeff i))).mul (isIntegral_natCast (a := Nat.choose i r)) |>.mul hpow_int
    · rw [ite_eq_right hre, mul_zero, mul_zero]; exact isIntegral_zero
  · intro σ
    rw [hcoeff, map_sum]
    calc ‖∑ i ∈ Finset.range (p.natDegree + 1),
            σ (((p.coeff i : ℤ) : QbarH) *
              ∑ r ∈ Finset.range (i + 1),
                if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0)‖
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
            ‖σ (((p.coeff i : ℤ) : QbarH) *
              ∑ r ∈ Finset.range (i + 1),
                if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (p.natDegree + 1),
            ((maxCoeff1 p : ℝ) * (2 : ℝ) ^ p.natDegree * (B_x : ℝ) ^ p.natDegree) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast, map_sum]
          have hpi : |(p.coeff i : ℝ)| ≤ (maxCoeff1 p : ℝ) := by
            have hle : (p.coeff i).natAbs ≤ maxCoeff1 p := by
              by_cases h0 : p.coeff i = 0
              · simp [h0]
              · exact Finset.le_sup (f := fun m => (p.coeff m).natAbs) (Polynomial.mem_support_iff.mpr h0)
            rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
          have hsum_r : ‖∑ r ∈ Finset.range (i + 1),
              σ (if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0)‖ ≤
              (2 : ℝ) ^ p.natDegree * (B_x : ℝ) ^ p.natDegree := by
            have h1 : ‖∑ r ∈ Finset.range (i + 1),
                σ (if r * e = k then (Nat.choose i r : QbarH) * x_α ^ (i - r) else 0)‖ ≤
                ∑ r ∈ Finset.range (i + 1), (Nat.choose i r : ℝ) * (B_x : ℝ) ^ p.natDegree := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
              split_ifs
              · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, map_pow, norm_pow]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                calc ‖σ x_α‖ ^ (i - r)
                    ≤ (B_x : ℝ) ^ (i - r) := pow_le_pow_left₀ (norm_nonneg _) (hx_norm σ) _
                  _ ≤ (B_x : ℝ) ^ p.natDegree := pow_le_pow_right₀ (by exact_mod_cast hBx) (by omega)
              · rw [map_zero, norm_zero]
                exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
            refine le_trans h1 ?_
            rw [← Finset.sum_mul]
            have hchoose : (∑ r ∈ Finset.range (i + 1), (Nat.choose i r : ℝ)) = (2 : ℝ) ^ i := by
              exact_mod_cast Nat.sum_range_choose i
            rw [hchoose]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hi_le) (pow_nonneg (Nat.cast_nonneg _) _)
          have h_rhs_eq : (maxCoeff1 p : ℝ) * ((2 : ℝ) ^ p.natDegree * (B_x : ℝ) ^ p.natDegree) =
              (maxCoeff1 p : ℝ) * (2 : ℝ) ^ p.natDegree * (B_x : ℝ) ^ p.natDegree := by ring
          rw [← h_rhs_eq]
          exact mul_le_mul hpi hsum_r (norm_nonneg _) (Nat.cast_nonneg _)
      _ = ((p.natDegree + 1) * maxCoeff1 p * 2 ^ p.natDegree * B_x ^ p.natDegree : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The homogenized polynomial `F(1, Y, Z) ∈ (ℤ[Z])[Y]` for infinite branches. -/
noncomputable def infPolyY (g : IntBivPoly) (d : ℕ) : Polynomial ℤ[X] :=
  MvPolynomial.aeval ![1, Polynomial.X, Polynomial.C Polynomial.X] (homogBiv g d)

/-- Ring homomorphism `ℤ[Z] →+* ℚ̄[s]` substituting `Z ↦ s^e`. -/
noncomputable def infiniteBranchCoeffHom (e : ℕ) : ℤ[X] →+* QbarH[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom QbarH)) (Polynomial.X ^ e)

/-- The local infinite-branch polynomial `G_inf(s, Y) = F(1, Y, s^e) ∈ (ℚ̄[s])[Y]`. -/
noncomputable def infiniteBranchPoly (g : IntBivPoly) (d e : ℕ) :
    Polynomial (Polynomial QbarH) :=
  (infPolyY g d).map (infiniteBranchCoeffHom e)

lemma infPolyY_coeff_coeff {g : IntBivPoly} {d : ℕ} (htd : g.totalDegree ≤ d) (j k : ℕ) :
    ((infPolyY g d).coeff j).coeff k =
      if j + k ≤ d then g.coeff (Finsupp.equivFunOnFinite.symm ![d - j - k, j]) else 0 := by
  unfold infPolyY homogBiv
  rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ g.support,
      ((MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ[X]), Polynomial.C Polynomial.X]
          (MvPolynomial.monomial (monomialExp3 (m 0) (m 1) (d - (m 0 + m 1)))
            (g.coeff m))).coeff j).coeff k =
        if m 1 = j ∧ d - (m 0 + m 1) = k then g.coeff m else 0 := by
    intro m _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
    change (((Polynomial.C (Polynomial.C (g.coeff m)) *
        ((1 : Polynomial ℤ[X]) ^ m 0 *
          (Polynomial.X : Polynomial ℤ[X]) ^ m 1 *
          (Polynomial.C (Polynomial.X : ℤ[X])) ^ (d - (m 0 + m 1)))).coeff j).coeff k) = _
    rw [one_pow, one_mul, ← Polynomial.C_pow, mul_comm (Polynomial.X ^ m 1), ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hm1 : m 1 = j
    · rw [ite_eq_left hm1.symm, Polynomial.coeff_C_mul_X_pow]
      by_cases hmk : d - (m 0 + m 1) = k
      · rw [ite_eq_left hmk.symm, ite_eq_left ⟨hm1, hmk⟩]
      · rw [ite_eq_right (Ne.symm hmk), ite_eq_right (fun h => hmk h.2)]
    · rw [ite_eq_right (Ne.symm hm1), Polynomial.coeff_zero, ite_eq_right (fun h => hm1 h.1)]
  rw [Finset.sum_congr rfl hterm]
  by_cases hjk : j + k ≤ d
  · rw [ite_eq_left hjk]
    let e₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![d - j - k, j]
    have he0 : e₀ 0 = d - j - k := rfl
    have he1 : e₀ 1 = j := rfl
    by_cases hmem : e₀ ∈ g.support
    · rw [Finset.sum_eq_single e₀]
      · rw [ite_eq_left ⟨he1, by omega⟩]
      · intro m hm hne
        rw [ite_eq_right]
        rintro ⟨hm1, hmk⟩
        have hle := MvPolynomial.le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
        apply hne; ext idx; fin_cases idx
        · change m 0 = d - j - k; omega
        · exact hm1.trans he1.symm
      · intro hnot; exact False.elim (hnot hmem)
    · have hzero : g.coeff e₀ = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hzero]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]
      rintro ⟨hm1, hmk⟩
      have hle := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
      have hmeq : m = e₀ := by
        ext idx; fin_cases idx
        · change m 0 = d - j - k; omega
        · exact hm1.trans he1.symm
      exact hmem (hmeq ▸ hm)
  · rw [ite_eq_right hjk]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_right]
    rintro ⟨hm1, hmk⟩
    have hle := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
    omega

lemma infiniteBranchPoly_eval_eq_homogBiv (g : IntBivPoly) (d e : ℕ) (y : Polynomial QbarH) :
    (infiniteBranchPoly g d e).eval y =
      MvPolynomial.aeval ![1, y, Polynomial.X ^ e]
        ((homogBiv g d).map (Int.castRingHom QbarH)) := by
  unfold infiniteBranchPoly infPolyY
  rw [Polynomial.eval_map, aeval_map_intCast_eq]
  have hcomp : ((Polynomial.eval₂RingHom (infiniteBranchCoeffHom e) y).comp
      (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ[X]), Polynomial.C Polynomial.X]).toRingHom) =
      (MvPolynomial.aeval ![1, y, (Polynomial.X : QbarH[X]) ^ e] :
        MvPolynomial (Fin 3) ℤ →ₐ[ℤ] QbarH[X]).toRingHom := by
    apply MvPolynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro i; fin_cases i <;> simp [infiniteBranchCoeffHom]
  exact congrArg (fun f : MvPolynomial (Fin 3) ℤ →+* QbarH[X] => f (homogBiv g d)) hcomp

lemma infiniteBranchPoly_coeff_d {g : IntBivPoly} {d : ℕ} (htd : g.totalDegree ≤ d) (e : ℕ) :
    (infiniteBranchPoly g d e).coeff d =
      Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarH) := by
  unfold infiniteBranchPoly
  rw [Polynomial.coeff_map]
  have hcd : (infPolyY g d).coeff d = Polynomial.C (g.coeff (Finsupp.single 1 d)) := by
    ext k
    rw [infPolyY_coeff_coeff htd, Polynomial.coeff_C]
    by_cases hk : k = 0
    · subst hk; simp only [add_zero, le_refl, ↓reduceIte]
      congr 1; ext i; fin_cases i <;> simp [Finsupp.equivFunOnFinite]
    · rw [ite_eq_right (by omega), ite_eq_right hk]
  rw [hcd]; simp [infiniteBranchCoeffHom]

lemma infiniteBranchPoly_natDegree {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree ≤ d) (hYd : g.coeff (Finsupp.single 1 d) ≠ 0) (e : ℕ) :
    (infiniteBranchPoly g d e).natDegree = d := by
  apply le_antisymm
  · refine le_trans Polynomial.natDegree_map_le ?_
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj; ext k
    rw [infPolyY_coeff_coeff htd, ite_eq_right (by omega), Polynomial.coeff_zero]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [infiniteBranchPoly_coeff_d htd]
    intro h0
    have := congrArg (fun p : QbarH[X] => p.coeff 0) h0
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero, Int.cast_eq_zero] at this
    exact hYd this

lemma infiniteBranchPoly_coeff_natDegree_le {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree ≤ d) (e j : ℕ) :
    ((infiniteBranchPoly g d e).coeff j).natDegree ≤ d * e := by
  unfold infiniteBranchPoly
  rw [Polynomial.coeff_map]
  have hdeg : ((infPolyY g d).coeff j).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [infPolyY_coeff_coeff htd, ite_eq_right (by omega)]
  have hcomp : infiniteBranchCoeffHom e ((infPolyY g d).coeff j) =
      (((infPolyY g d).coeff j).map (Int.castRingHom QbarH)).comp (Polynomial.X ^ e) := by
    unfold infiniteBranchCoeffHom; rw [Polynomial.comp, Polynomial.eval₂_map]; rfl
  rw [hcomp]
  calc ((((infPolyY g d).coeff j).map (Int.castRingHom QbarH)).comp (Polynomial.X ^ e)).natDegree
      ≤ (((infPolyY g d).coeff j).map (Int.castRingHom QbarH)).natDegree * (Polynomial.X ^ e : QbarH[X]).natDegree :=
        Polynomial.natDegree_comp_le
    _ ≤ d * e := Nat.mul_le_mul (le_trans Polynomial.natDegree_map_le hdeg) (by simp)

lemma infiniteBranchPoly_coeff_bounds {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree ≤ d) {e : ℕ} (he : 1 ≤ e) (j k : ℕ) :
    IsIntegral ℤ ((1 : QbarH) * ((infiniteBranchPoly g d e).coeff j).coeff k) ∧
    (∀ σ : QbarH →+* ℂ, ‖σ (((infiniteBranchPoly g d e).coeff j).coeff k)‖ ≤ (maxCoeff2 g : ℝ)) := by
  have hval : ((infiniteBranchPoly g d e).coeff j).coeff k =
      if e ∣ k then (((infPolyY g d).coeff j).coeff (k / e) : QbarH) else 0 := by
    unfold infiniteBranchPoly
    rw [Polynomial.coeff_map]
    set p : ℤ[X] := (infPolyY g d).coeff j
    have hsum : infiniteBranchCoeffHom e p =
        ∑ m ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff m : ℤ) : QbarH) * Polynomial.X ^ (m * e) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
      simp only [map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [infiniteBranchCoeffHom, ← pow_mul, mul_comm]
    rw [hsum, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hdvd : e ∣ k
    · rw [ite_eq_left hdvd]
      obtain ⟨q, hq⟩ := hdvd
      have hq_eq : k / e = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hq_eq]
      by_cases hq_lt : q < p.natDegree + 1
      · rw [Finset.sum_eq_single q]
        · rw [ite_eq_left (by rw [hq, mul_comm])]
        · intro m _ hne; rw [ite_eq_right]; intro heq
          apply hne
          have hme : m * e = q * e := by rw [← heq, hq, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right (by omega) hme
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hq_lt))
      · have h0 : p.coeff q = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, Int.cast_zero]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [ite_eq_right]; intro heq
        have hme : m * e = q * e := by rw [← heq, hq, mul_comm]
        have hmq : m = q := Nat.eq_of_mul_eq_mul_right (by omega) hme
        exact hq_lt (hmq ▸ Finset.mem_range.mp hm)
    · rw [ite_eq_right hdvd]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [ite_eq_right]; intro heq
      exact hdvd ⟨m, by rw [heq, mul_comm]⟩
  constructor
  · rw [one_mul, hval]
    split_ifs
    · exact isIntegral_intCast (n := ((infPolyY g d).coeff j).coeff (k / e))
    · exact isIntegral_zero
  · intro σ
    rw [hval]
    split_ifs
    · rw [map_intCast, Complex.norm_intCast, infPolyY_coeff_coeff htd]
      split_ifs
      · have hle : (g.coeff (Finsupp.equivFunOnFinite.symm ![d - j - k / e, j])).natAbs ≤ maxCoeff2 g := by
          by_cases h0 : g.coeff (Finsupp.equivFunOnFinite.symm ![d - j - k / e, j]) = 0
          · simp [h0]
          · exact Finset.le_sup (f := fun m => (g.coeff m).natAbs) (MvPolynomial.mem_support_iff.mpr h0)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hle
      · simp
    · rw [map_zero, norm_zero]; exact Nat.cast_nonneg _

/-- The integer `Y`-discriminant of `infPolyY g d` is nonzero whenever `g` is absolutely
irreducible with full `Y`-degree `d ≥ 1`. -/
theorem infPolyY_resultant_ne_zero {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hd : 1 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0) (hirr : IsAbsIrreducible g) :
    (infPolyY g d).resultant (infPolyY g d).derivative d (d - 1) ≠ 0 := by
  have hdy : g.degreeOf 1 = d := degreeOf_one_eq_totalDegree_of_Y_top htd hYd
  have hdisc_ne : exactYDiscriminant g ≠ 0 :=
    exactYDiscriminant_ne_zero_of_isAbsIrreducible hirr (by omega)
  -- Pick a nonzero integer `n : ℤ` such that `(exactYDiscriminant g).eval n ≠ 0`
  have hex_n : ∃ n : ℤ, n ≠ 0 ∧ (exactYDiscriminant g).eval n ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : ((exactYDiscriminant g).roots.toFinset : Set ℤ).Infinite := by
      refine Set.Infinite.mono (s := {n : ℤ | n ≠ 0}) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hdisc_ne,
          Polynomial.IsRoot.def]
        exact hall n hn
      · exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k : ℤ) + 1))
          (fun a b h => by exact_mod_cast add_right_cancel h) (fun k => by change (k : ℤ) + 1 ≠ 0; omega)
    exact hinf (Finset.finite_toSet _)
  obtain ⟨n, hn_ne, hdisc_n⟩ := hex_n
  set z : QbarH := (n : QbarH)⁻¹
  have hz_ne : z ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr hn_ne)
  set evz : ℤ[X] →+* QbarH := Polynomial.eval₂RingHom (Int.castRingHom QbarH) z
  intro hR0
  have hRz0 : evz ((infPolyY g d).resultant (infPolyY g d).derivative d (d - 1)) = 0 := by
    rw [hR0, map_zero]
  rw [map_resultant_gen evz, ← Polynomial.derivative_map] at hRz0
  set Pz : QbarH[X] := (infPolyY g d).map evz
  have hPz_deg : Pz.natDegree = d := by
    apply le_antisymm
    · refine le_trans Polynomial.natDegree_map_le ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj; ext k
      rw [infPolyY_coeff_coeff htd.le, ite_eq_right (by omega), Polynomial.coeff_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map]
      have hcd : (infPolyY g d).coeff d = Polynomial.C (g.coeff (Finsupp.single 1 d)) := by
        ext k; rw [infPolyY_coeff_coeff htd.le, Polynomial.coeff_C]
        by_cases hk : k = 0
        · subst hk; simp only [add_zero, le_refl, ↓reduceIte]
          congr 1; ext i; fin_cases i <;> simp [Finsupp.equivFunOnFinite]
        · rw [ite_eq_right (by omega), ite_eq_right hk]
      rw [hcd]
      simp only [evz, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact Int.cast_ne_zero.mpr hYd
  have hPz'_deg : Pz.derivative.natDegree = d - 1 := by
    rw [Polynomial.natDegree_derivative, hPz_deg]
  have hnot_cop : ¬ IsCoprime Pz Pz.derivative := by
    have h0 : Pz.resultant Pz.derivative = 0 := by
      change Pz.resultant Pz.derivative Pz.natDegree Pz.derivative.natDegree = 0
      rw [hPz_deg, hPz'_deg]; exact hRz0
    exact ((Polynomial.resultant_eq_zero_iff (f := Pz) (g := Pz.derivative)).mp h0).2
  -- Extract a common root `y₀ ∈ QbarH` of `Pz` and `Pz.derivative`
  have hgcd_deg : 0 < (EuclideanDomain.gcd Pz Pz.derivative).natDegree := by
    by_contra h0
    push Not at h0
    have hdeg0 : (EuclideanDomain.gcd Pz Pz.derivative).natDegree = 0 := Nat.le_zero.mp h0
    have hPz_ne : Pz ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hPz_deg; omega
    have hgcd_ne : EuclideanDomain.gcd Pz Pz.derivative ≠ 0 := by
      intro h0'; exact hPz_ne (EuclideanDomain.gcd_eq_zero_iff.mp h0').1
    have hunit : IsUnit (EuclideanDomain.gcd Pz Pz.derivative) :=
      Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hgcd_ne, hdeg0]; rfl)
    obtain ⟨u, hu⟩ := hunit
    refine hnot_cop ⟨((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * EuclideanDomain.gcdA Pz Pz.derivative,
      ((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * EuclideanDomain.gcdB Pz Pz.derivative, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab Pz Pz.derivative
    calc (((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * EuclideanDomain.gcdA Pz Pz.derivative) * Pz +
          (((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * EuclideanDomain.gcdB Pz Pz.derivative) * Pz.derivative
        = ((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * (Pz * EuclideanDomain.gcdA Pz Pz.derivative +
            Pz.derivative * EuclideanDomain.gcdB Pz Pz.derivative) := by ring
      _ = ((u⁻¹ : QbarH[X]ˣ) : QbarH[X]) * (u : QbarH[X]) := by rw [← hbez, hu]
      _ = 1 := Units.inv_mul u
  obtain ⟨y₀, hy₀_gcd⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd Pz Pz.derivative)
    (by
      rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgcd_deg; omega)]
      exact_mod_cast (ne_of_gt hgcd_deg))
  have hy₀_Pz : Pz.eval y₀ = 0 := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left Pz Pz.derivative
    rw [hq, Polynomial.eval_mul, hy₀_gcd, zero_mul]
  have hy₀_Pz' : Pz.derivative.eval y₀ = 0 := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right Pz Pz.derivative
    rw [hq, Polynomial.eval_mul, hy₀_gcd, zero_mul]
  -- Express `Pz(Y)` in terms of `gn(T) := g(n, T)`
  set gn : QbarH[X] := (bivToPolyYHom g).map (Polynomial.aeval (n : QbarH)).toRingHom
  have hgn_eval : ∀ Y : QbarH, gn.eval Y = MvPolynomial.aeval ![(n : QbarH), Y] g := by
    intro Y
    have hcomp : (Polynomial.eval₂RingHom (Polynomial.aeval (n : QbarH)).toRingHom Y).comp bivToPolyYHom =
        (MvPolynomial.aeval ![(n : QbarH), Y] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] QbarH).toRingHom := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro i; fin_cases i <;> simp [bivToPolyYHom]
    simpa [gn, Polynomial.eval_map] using congrArg (fun f => f g) hcomp
  have hPz_rel : ∀ Y : QbarH, Pz.eval Y = z ^ d * gn.eval ((n : QbarH) * Y) := by
    intro Y
    rw [hgn_eval]
    have h1 : Pz.eval Y = MvPolynomial.aeval ![1, Y, z] (homogBiv g d) := by
      have hcomp : (Polynomial.eval₂RingHom evz Y).comp
          (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℤ[X]), Polynomial.C Polynomial.X]).toRingHom =
          (MvPolynomial.aeval ![1, Y, z] : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] QbarH).toRingHom := by
        apply MvPolynomial.ringHom_ext'
        · exact RingHom.ext_int _ _
        · intro i; fin_cases i <;> simp [evz]
      simpa [Pz, infPolyY, Polynomial.eval_map] using congrArg (fun f => f (homogBiv g d)) hcomp
    rw [h1]
    conv_rhs => rw [g.as_sum]
    unfold homogBiv
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hle := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
    have hzn : z * (n : QbarH) = 1 := inv_mul_cancel₀ (Int.cast_ne_zero.mpr hn_ne)
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (by intro; simp), Finsupp.prod_fintype _ _ (by intro; simp),
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [monomialExp3_zero, monomialExp3_one, monomialExp3_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, eq_intCast]
    have hpow : z ^ d * ((n : QbarH) ^ m 0 * ((n : QbarH) * Y) ^ m 1) =
        Y ^ m 1 * z ^ (d - (m 0 + m 1)) := by
      have hd_eq : d = (d - (m 0 + m 1)) + m 0 + m 1 := by omega
      rw [mul_pow]
      calc z ^ d * ((n : QbarH) ^ m 0 * ((n : QbarH) ^ m 1 * Y ^ m 1))
          = (z ^ (d - (m 0 + m 1)) * z ^ m 0 * z ^ m 1) * ((n : QbarH) ^ m 0 * (n : QbarH) ^ m 1 * Y ^ m 1) := by
            conv_lhs => rw [hd_eq, pow_add, pow_add]
            ring
        _ = z ^ (d - (m 0 + m 1)) * (z * (n : QbarH)) ^ m 0 * (z * (n : QbarH)) ^ m 1 * Y ^ m 1 := by
            rw [mul_pow, mul_pow]; ring
        _ = Y ^ m 1 * z ^ (d - (m 0 + m 1)) := by rw [hzn, one_pow, one_pow]; ring
    calc (g.coeff m : QbarH) * (Y ^ m 1 * z ^ (d - (m 0 + m 1)))
        = (g.coeff m : QbarH) * (z ^ d * ((n : QbarH) ^ m 0 * ((n : QbarH) * Y) ^ m 1)) := by rw [hpow]
      _ = z ^ d * ((g.coeff m : QbarH) * ((n : QbarH) ^ m 0 * ((n : QbarH) * Y) ^ m 1)) := by ring
  have hPz_eq : Pz = Polynomial.C (z ^ d) * gn.comp (Polynomial.C (n : QbarH) * Polynomial.X) := by
    apply Polynomial.funext
    intro Y
    rw [hPz_rel Y, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  -- Deduce `gn.eval (n * y₀) = 0` and `gn.derivative.eval (n * y₀) = 0`
  have hgn0 : MvPolynomial.aeval ![(n : QbarH), (n : QbarH) * y₀] g = 0 := by
    rw [← hgn_eval]
    have h1 := hPz_rel y₀
    rw [hy₀_Pz] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d hz_ne)
  have hgn'0 : gn.derivative.eval ((n : QbarH) * y₀) = 0 := by
    have hder := congrArg (fun p : QbarH[X] => p.derivative.eval y₀) hPz_eq
    rw [hy₀_Pz', Polynomial.derivative_C_mul, Polynomial.derivative_comp,
      Polynomial.derivative_C_mul_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hder
    have h1 : z ^ d * ((n : QbarH) * gn.derivative.eval ((n : QbarH) * y₀)) = 0 := hder.symm
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hz_ne)
    exact (mul_eq_zero.mp h2).resolve_left (Int.cast_ne_zero.mpr hn_ne)
  have hdisc0 : Polynomial.aeval (n : QbarH) (exactYDiscriminant g) = 0 :=
    exactYDiscriminant_aeval_eq_zero g (by omega) (n : QbarH) ((n : QbarH) * y₀) hgn0 hgn'0
  have hcast0 : (((exactYDiscriminant g).eval n : ℤ) : QbarH) = 0 := by
    have h1 : Polynomial.aeval (n : QbarH) (exactYDiscriminant g) =
        (((exactYDiscriminant g).eval n : ℤ) : QbarH) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simpa using (Polynomial.eval_map_apply (algebraMap ℤ QbarH) n)
    rw [← h1]; exact hdisc0
  exact hdisc_n (Int.cast_eq_zero.mp hcast0)

lemma infiniteBranchPoly_resultant_eq {g : IntBivPoly} {d : ℕ} (e : ℕ) :
    (infiniteBranchPoly g d e).resultant (infiniteBranchPoly g d e).derivative d (d - 1) =
      infiniteBranchCoeffHom e ((infPolyY g d).resultant (infPolyY g d).derivative d (d - 1)) := by
  unfold infiniteBranchPoly
  rw [Polynomial.derivative_map]
  exact (map_resultant_gen (infiniteBranchCoeffHom e) (infPolyY g d)
    (infPolyY g d).derivative d (d - 1)).symm

lemma infiniteBranchPoly_resultant_ne_zero {g : IntBivPoly} {d : ℕ}
    (htd : g.totalDegree = d) (hd : 1 ≤ d)
    (hYd : g.coeff (Finsupp.single 1 d) ≠ 0) (hirr : IsAbsIrreducible g)
    {e : ℕ} (he : 1 ≤ e) :
    (infiniteBranchPoly g d e).resultant (infiniteBranchPoly g d e).derivative d (d - 1) ≠ 0 := by
  rw [infiniteBranchPoly_resultant_eq]
  set R : ℤ[X] := (infPolyY g d).resultant (infPolyY g d).derivative d (d - 1)
  have hR_ne : R ≠ 0 := infPolyY_resultant_ne_zero htd hd hYd hirr
  have hcomp : infiniteBranchCoeffHom e R = (R.map (Int.castRingHom QbarH)).comp (Polynomial.X ^ e) := by
    unfold infiniteBranchCoeffHom; rw [Polynomial.comp, Polynomial.eval₂_map]; rfl
  rw [hcomp]
  set RA : QbarH[X] := R.map (Int.castRingHom QbarH)
  have hRA_ne : RA ≠ 0 := fun h0 =>
    hR_ne (Polynomial.map_injective (Int.castRingHom QbarH) Int.cast_injective
      (by rw [Polynomial.map_zero]; exact h0))
  intro h0
  by_cases hdeg0 : RA.natDegree = 0
  · have hReq := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rw [hReq, Polynomial.C_comp] at h0
    exact hRA_ne (by rw [hReq, h0])
  · have hpos : 0 < (RA.comp (Polynomial.X ^ e)).natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hdeg0) (by omega)
    rw [h0, Polynomial.natDegree_zero] at hpos
    exact Nat.lt_irrefl 0 hpos

end BranchPolynomials

/-!
## Section 3: Uniform Polynomial Bit-Size Bounds for Finite and Infinite Branches
-/

section BranchPolyBounds

private lemma nat_size_le_self_clean (n : ℕ) : n.size ≤ n := by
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

private lemma nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := by
  rw [Nat.size_le]
  exact lt_of_le_of_lt h (Nat.lt_size_self b)

private lemma nat_size_mul_le_local (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private lemma nat_size_pow_le_local (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc (a ^ k * a).size ≤ (a ^ k).size + a.size := nat_size_mul_le_local _ _
      _ ≤ (k * a.size + 1) + a.size := Nat.add_le_add_right ih _
      _ = (k + 1) * a.size + 1 := by ring

private lemma nat_size_add_le_local (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  have hprod : 2 ^ a.size + 2 ^ b.size ≤ 2 * (2 ^ a.size * 2 ^ b.size) := by nlinarith
  calc a + b < 2 ^ a.size + 2 ^ b.size := Nat.add_lt_add ha hb
    _ ≤ 2 * (2 ^ a.size * 2 ^ b.size) := hprod
    _ = 2 ^ (a.size + b.size + 1) := by rw [pow_succ, pow_add]; ring

private lemma nat_size_factorial_le (m : ℕ) : m.factorial.size ≤ m * m.size + 1 := by
  have hle : m.factorial ≤ m ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left (m + 1) (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ m) m))
  exact le_trans (nat_size_mono hle) (nat_size_pow_le_local m m)

private lemma exists_lowest_nonzero_coeff {K : Type*} [Semiring K] {p : K[X]} (hp : p ≠ 0) :
    ∃ ν : ℕ, p.coeff ν ≠ 0 ∧ ∀ k < ν, p.coeff k = 0 := by
  have hex : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (Polynomial.ext fun n => by rw [hall n, Polynomial.coeff_zero])
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_⟩
  by_contra hne
  exact Nat.find_min hex hk hne

private lemma seqTrunc_map_eq {K L : Type*} [Semiring K] [Semiring L] (f : K →+* L)
    (y : ℕ → K) (M : ℕ) :
    (seqTrunc y M).map f = seqTrunc (fun n => f (y n)) M := by
  ext n
  rw [Polynomial.coeff_map, seqTrunc_coeff, seqTrunc_coeff]
  split_ifs <;> simp

/-- Combine `liouville_algInt_norm_lower_bound` and `complex_branch_archimedean_bound_explicit`
to obtain an explicit natural-number bound `B_inf` on all complex conjugates `‖σ (y n)‖`
(`n ≤ N`), with `B_inf.size` bounded explicitly in terms of the input sizes. -/
theorem branch_archimedean_poly_size_bound
    {d D_s H_nat L_R D_R B_R ν N : ℕ} {c_Y : ℤ}
    (hd : 1 ≤ d) (hH_pos : 1 ≤ H_nat) (hLR_pos : 1 ≤ L_R) (hDR_pos : 1 ≤ D_R) (hBR_pos : 1 ≤ B_R)
    (hcY : c_Y ≠ 0)
    (G : Polynomial (Polynomial QbarH))
    (hdeg : G.natDegree = d)
    (hlc : G.coeff d = Polynomial.C (c_Y : QbarH))
    (hDs : ∀ j, (G.coeff j).natDegree ≤ D_s)
    (hH_bound : ∀ (σ : QbarH →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (H_nat : ℝ))
    (hR_lowest : (G.resultant G.derivative d (d - 1)).coeff ν ≠ 0)
    (hR_below : ∀ k < ν, (G.resultant G.derivative d (d - 1)).coeff k = 0)
    (hR_int : IsIntegral ℤ ((L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν))
    (hR_deg : Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        ({(L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH)) ≤ D_R)
    (hR_norm : ∀ σ : QbarH →+* ℂ,
      ‖σ ((L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν)‖ ≤ (B_R : ℝ))
    (y : ℕ → QbarH)
    (hroot : ∀ M, (Polynomial.X : Polynomial QbarH) ^ M ∣ G.eval (seqTrunc y M)) :
    ∃ B_inf : ℕ, 1 ≤ B_inf ∧
      B_inf.size ≤ (D_s + 1) + H_nat.size + 3 +
        N * ((2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + D_R * B_R.size + 6) ∧
      ∀ (σ : QbarH →+* ℂ) n, n ≤ N → ‖σ (y n)‖ ≤ (B_inf : ℝ) := by
  set C_low_inv : ℕ := L_R * B_R ^ (D_R - 1)
  have hC_low_pos : 1 ≤ C_low_inv := Nat.mul_pos hLR_pos (Nat.pow_pos hBR_pos)
  set M_nat : ℕ := (2 * d - 1).factorial * ((D_s + 1) * d * H_nat) ^ (2 * d - 1)
  set B_inf : ℕ := (1 + (D_s + 1) * H_nat) * (1 + M_nat * C_low_inv) ^ N
  have hB_pos : 1 ≤ B_inf := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  refine ⟨B_inf, hB_pos, ?_, ?_⟩
  · -- Explicit bit-size bound on `B_inf`
    have h1 : (1 + (D_s + 1) * H_nat).size ≤ D_s + 1 + H_nat.size + 2 := by
      calc (1 + (D_s + 1) * H_nat).size
          ≤ (1 : ℕ).size + ((D_s + 1) * H_nat).size + 1 := nat_size_add_le_local _ _
        _ ≤ 1 + ((D_s + 1).size + H_nat.size) + 1 := by
            have : (1 : ℕ).size = 1 := by decide
            rw [this]
            exact Nat.add_le_add_right (Nat.add_le_add_left (nat_size_mul_le_local _ _) 1) 1
        _ ≤ D_s + 1 + H_nat.size + 2 := by
            have := nat_size_le_self_clean (D_s + 1); omega
    have hM_size : M_nat.size ≤ (2 * d) * (3 * d + D_s + H_nat.size + 4) + 2 := by
      have hf : (2 * d - 1).factorial.size ≤ (2 * d - 1) * (2 * d - 1) + 1 := by
        calc (2 * d - 1).factorial.size
            ≤ (2 * d - 1) * (2 * d - 1).size + 1 := nat_size_factorial_le _
          _ ≤ (2 * d - 1) * (2 * d - 1) + 1 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_le_self_clean _)) 1
      have hbase : ((D_s + 1) * d * H_nat).size ≤ D_s + 1 + d + H_nat.size := by
        calc ((D_s + 1) * d * H_nat).size
            ≤ ((D_s + 1) * d).size + H_nat.size := nat_size_mul_le_local _ _
          _ ≤ (D_s + 1).size + d.size + H_nat.size :=
              Nat.add_le_add_right (nat_size_mul_le_local _ _) _
          _ ≤ (D_s + 1) + d + H_nat.size := by
              have h1' := nat_size_le_self_clean (D_s + 1)
              have h2' := nat_size_le_self_clean d
              omega
      have hpow : (((D_s + 1) * d * H_nat) ^ (2 * d - 1)).size ≤
          (2 * d - 1) * (D_s + 1 + d + H_nat.size) + 1 :=
        le_trans (nat_size_pow_le_local _ _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbase) 1)
      have hsum : M_nat.size ≤ (2 * d - 1) * (2 * d - 1) + 1 +
          ((2 * d - 1) * (D_s + 1 + d + H_nat.size) + 1) :=
        le_trans (nat_size_mul_le_local _ _) (Nat.add_le_add hf hpow)
      have h2d : 2 * d - 1 ≤ 2 * d := by omega
      have hmul : (2 * d - 1) * (2 * d - 1) + (2 * d - 1) * (D_s + 1 + d + H_nat.size) ≤
          (2 * d) * (3 * d + D_s + H_nat.size + 4) := by
        calc (2 * d - 1) * (2 * d - 1) + (2 * d - 1) * (D_s + 1 + d + H_nat.size)
            = (2 * d - 1) * ((2 * d - 1) + (D_s + 1 + d + H_nat.size)) := by ring
          _ ≤ (2 * d) * (3 * d + D_s + H_nat.size + 4) := by
              refine Nat.mul_le_mul h2d ?_
              omega
      omega
    have hC_size : C_low_inv.size ≤ L_R.size + D_R * B_R.size + 1 := by
      calc C_low_inv.size ≤ L_R.size + (B_R ^ (D_R - 1)).size := nat_size_mul_le_local _ _
        _ ≤ L_R.size + ((D_R - 1) * B_R.size + 1) :=
            Nat.add_le_add_left (nat_size_pow_le_local _ _) _
        _ ≤ L_R.size + D_R * B_R.size + 1 := by
            have : (D_R - 1) * B_R.size ≤ D_R * B_R.size := Nat.mul_le_mul_right _ (by omega)
            omega
    calc B_inf.size
        ≤ (1 + (D_s + 1) * H_nat).size + ((1 + M_nat * C_low_inv) ^ N).size := nat_size_mul_le_local _ _
      _ ≤ (D_s + 1 + H_nat.size + 2) + (N * (1 + M_nat * C_low_inv).size + 1) :=
          Nat.add_le_add h1 (nat_size_pow_le_local _ _)
      _ ≤ (D_s + 1) + H_nat.size + 3 +
          N * ((2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + D_R * B_R.size + 6) := by
          have hstep : (1 + M_nat * C_low_inv).size ≤
              (2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + D_R * B_R.size + 6 := by
            have h1s : (1 : ℕ).size = 1 := by decide
            have ha := nat_size_add_le_local 1 (M_nat * C_low_inv)
            have hm := nat_size_mul_le_local M_nat C_low_inv
            omega
          have hNm := Nat.mul_le_mul_left N hstep
          omega
  · -- Conjugate norm bound for every `σ : QbarH →+* ℂ` and `n ≤ N`
    intro σ n hn
    set fσ : QbarH[X] →+* ℂ[X] := Polynomial.mapRingHom σ
    set G_σ : Polynomial (Polynomial ℂ) := G.map fσ
    set a_σ : ℕ → ℂ := fun k => σ (y k)
    have hGσ_deg : G_σ.natDegree ≤ d := hdeg ▸ Polynomial.natDegree_map_le
    have hcY_norm : (1 : ℝ) ≤ ‖(c_Y : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |c_Y| := Int.one_le_abs hcY
      exact_mod_cast this
    have hGσ_lc : G_σ.coeff d = Polynomial.C (c_Y : ℂ) := by
      rw [Polynomial.coeff_map, hlc]
      change (Polynomial.C (c_Y : QbarH)).map σ = Polynomial.C (c_Y : ℂ)
      rw [Polynomial.map_C, map_intCast]
    have hGσ_Ds : ∀ j, (G_σ.coeff j).natDegree ≤ D_s := fun j => by
      rw [Polynomial.coeff_map]
      exact le_trans Polynomial.natDegree_map_le (hDs j)
    have hGσ_H : ∀ j k, ‖(G_σ.coeff j).coeff k‖ ≤ (H_nat : ℝ) := fun j k => by
      rw [Polynomial.coeff_map]
      change ‖((G.coeff j).map σ).coeff k‖ ≤ (H_nat : ℝ)
      rw [Polynomial.coeff_map]
      exact hH_bound σ j k
    have hres_map : G_σ.resultant G_σ.derivative d (d - 1) =
        (G.resultant G.derivative d (d - 1)).map σ := by
      unfold G_σ
      rw [Polynomial.derivative_map]
      exact (map_resultant_gen fσ G G.derivative d (d - 1)).symm
    have hRσ_lowest : (G_σ.resultant G_σ.derivative d (d - 1)).coeff ν ≠ 0 := by
      rw [hres_map, Polynomial.coeff_map]
      exact (map_ne_zero σ).mpr hR_lowest
    have hRσ_below : ∀ k < ν, (G_σ.resultant G_σ.derivative d (d - 1)).coeff k = 0 := fun k hk => by
      rw [hres_map, Polynomial.coeff_map, hR_below k hk, map_zero]
    have hc_low_pos : (0 : ℝ) < ((C_low_inv : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (by exact_mod_cast (by omega : 0 < C_low_inv))
    have hRσ_low : ((C_low_inv : ℕ) : ℝ)⁻¹ ≤
        ‖(G_σ.resultant G_σ.derivative d (d - 1)).coeff ν‖ := by
      rw [hres_map, Polynomial.coeff_map]
      set β : QbarH := (L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν
      have hβ_ne : β ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hR_lowest
      have hliou := liouville_algInt_norm_lower_bound hDR_pos hBR_pos hβ_ne hR_int hR_deg hR_norm σ
      have hβ_norm : ‖σ β‖ = (L_R : ℝ) * ‖σ ((G.resultant G.derivative d (d - 1)).coeff ν)‖ := by
        simp only [β, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      rw [hβ_norm] at hliou
      have hLR_real_pos : (0 : ℝ) < (L_R : ℝ) := by exact_mod_cast (by omega : 0 < L_R)
      have hdiv : ((L_R : ℝ) * (B_R : ℝ) ^ (D_R - 1))⁻¹ ≤
          ‖σ ((G.resultant G.derivative d (d - 1)).coeff ν)‖ := by
        rw [mul_inv, ← inv_pow]
        have hmul := mul_le_mul_of_nonneg_left hliou (inv_nonneg.mpr hLR_real_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hLR_real_pos.ne', one_mul] at hmul
      simpa [C_low_inv, Nat.cast_mul, Nat.cast_pow] using hdiv
    have hroot_σ : ∀ M, (Polynomial.X : Polynomial ℂ) ^ M ∣ G_σ.eval (seqTrunc a_σ M) := by
      intro M
      obtain ⟨q, hq⟩ := hroot M
      refine ⟨q.map σ, ?_⟩
      have heval : G_σ.eval (seqTrunc a_σ M) = (G.eval (seqTrunc y M)).map σ := by
        rw [← seqTrunc_map_eq σ y M]
        unfold G_σ
        rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        change ∑ i ∈ Finset.range (G.natDegree + 1),
            (G.coeff i).map σ * ((seqTrunc y M).map σ) ^ i =
          (∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i * (seqTrunc y M) ^ i).map σ
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.map_mul, Polynomial.map_pow]
      rw [heval, hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have harch := complex_branch_archimedean_bound_explicit hd (by exact_mod_cast hH_pos)
      hc_low_pos G_σ hGσ_deg hcY_norm hGσ_lc hGσ_Ds hGσ_H hRσ_lowest hRσ_below hRσ_low a_σ hroot_σ n
    have hMR_eq : (((2 * d - 1).factorial : ℝ) *
        (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * (H_nat : ℝ)) ^ (2 * d - 1)) / ((C_low_inv : ℕ) : ℝ)⁻¹ =
        ((M_nat * C_low_inv : ℕ) : ℝ) := by
      rw [div_inv_eq_mul]
      simp only [M_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [hMR_eq] at harch
    refine le_trans harch ?_
    have hbase_ge : (1 : ℝ) ≤ 1 + ((M_nat * C_low_inv : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((M_nat * C_low_inv : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hpow_le : (1 + ((M_nat * C_low_inv : ℕ) : ℝ)) ^ n ≤
        (1 + ((M_nat * C_low_inv : ℕ) : ℝ)) ^ N :=
      pow_le_pow_right₀ hbase_ge hn
    have hfac_nn : (0 : ℝ) ≤ 1 + ((D_s + 1 : ℕ) : ℝ) * (H_nat : ℝ) := by positivity
    calc (1 + ((D_s + 1 : ℕ) : ℝ) * (H_nat : ℝ)) * (1 + ((M_nat * C_low_inv : ℕ) : ℝ)) ^ n
        ≤ (1 + ((D_s + 1 : ℕ) : ℝ) * (H_nat : ℝ)) * (1 + ((M_nat * C_low_inv : ℕ) : ℝ)) ^ N :=
          mul_le_mul_of_nonneg_left hpow_le hfac_nn
      _ = (B_inf : ℝ) := by
          simp only [B_inf, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private lemma finiteBranchCoeffHom_coeff_mem_adjoin (x_α : QbarH) (e : ℕ) (p : ℤ[X]) (k : ℕ) :
    (finiteBranchCoeffHom x_α e p).coeff k ∈ IntermediateField.adjoin ℚ ({x_α} : Set QbarH) := by
  set K₀ : IntermediateField ℚ QbarH := IntermediateField.adjoin ℚ ({x_α} : Set QbarH)
  have hx_mem : x_α ∈ K₀ := IntermediateField.subset_adjoin ℚ ({x_α} : Set QbarH) (Set.mem_singleton x_α)
  have h_expand : finiteBranchCoeffHom x_α e p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.C ((p.coeff i : ℤ) : QbarH) * (Polynomial.C x_α + Polynomial.X ^ e) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [finiteBranchCoeffHom]
  rw [h_expand, Polynomial.finsetSum_coeff]
  refine K₀.sum_mem fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  refine K₀.mul_mem (K₀.intCast_mem _) ?_
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  refine K₀.sum_mem fun r _ => ?_
  rw [← pow_mul, ← Polynomial.C_pow, mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
    mul_comm (Polynomial.X ^ (e * r)), Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact K₀.mul_mem (pow_mem hx_mem (i - r)) (K₀.natCast_mem (Nat.choose i r))
  · exact K₀.zero_mem

/-- **Uniform Polynomial Bit-Size Bounds for Finite Singular Branches**:
Assuming `BranchCommonDenomHyp`, every finite local branch `y(s) = ∑ y_n s^n` of
`g(x_α + s^e, y(s)) = 0` centered at a root `x_α` of `exactYDiscriminant g` (with `1 ≤ e ≤ d`)
has a common integer denominator `D_den` and complex-conjugate norm bound `B_inf` for
`{x_α, y_0, ..., y_N}` whose bit-sizes are bounded by a uniform polynomial in
`d + N + (max 1 (maxCoeff2 g)).size + 1`, and generates a number field of degree `≤ 2 * d^3`. -/
theorem finite_branch_poly_bounds (hEis : BranchCommonDenomHyp) :
    ∃ C_fin e_fin : ℕ,
      ∀ (g : IntBivPoly) (d e N : ℕ) (x_α : QbarH) (y : ℕ → QbarH),
        1 ≤ d → g.totalDegree = d → g.coeff (Finsupp.single 1 d) ≠ 0 →
        IsAbsIrreducible g →
        Polynomial.aeval x_α (exactYDiscriminant g) = 0 →
        1 ≤ e → e ≤ d →
        (∀ M, (Polynomial.X : Polynomial QbarH) ^ M ∣
          (finiteBranchPoly g x_α e).eval (seqTrunc y M)) →
        ∃ D_den B_inf : ℕ, 1 ≤ D_den ∧ 1 ≤ B_inf ∧
          D_den.size ≤ C_fin * (d + N + (max 1 (maxCoeff2 g)).size + 1) ^ e_fin ∧
          B_inf.size ≤ C_fin * (d + N + (max 1 (maxCoeff2 g)).size + 1) ^ e_fin ∧
          IsIntegral ℤ ((D_den : QbarH) * x_α) ∧
          (∀ σ : QbarH →+* ℂ, ‖σ x_α‖ ≤ (B_inf : ℝ)) ∧
          (∀ n ≤ N, IsIntegral ℤ ((D_den : QbarH) * y n)) ∧
          (∀ (σ : QbarH →+* ℂ) n, n ≤ N → ‖σ (y n)‖ ≤ (B_inf : ℝ)) ∧
          Module.finrank ℚ
            (IntermediateField.adjoin ℚ
              ({x_α} ∪ Set.image y (Finset.range (N + 1) : Set ℕ))) ≤ 2 * d ^ 3 := by
  obtain ⟨C_eis, e_eis, hEis_bound⟩ := hEis
  refine ⟨max (C_eis * 64 ^ e_eis + 64) 512, max (5 * e_eis + 1) 8, ?_⟩
  intro g d e N x_α y hd htd hYd hirr hx_disc he_pos he_le hroot
  set HF : ℕ := max 1 (maxCoeff2 g)
  set S : ℕ := HF.size
  set P : ℕ := d + N + S + 1
  have hHF_pos : 1 ≤ HF := le_max_left 1 _
  have hdy : g.degreeOf 1 = d := degreeOf_one_eq_totalDegree_of_Y_top htd hYd
  set R_disc : ℤ[X] := exactYDiscriminant g
  have hdisc_ne : R_disc ≠ 0 := exactYDiscriminant_ne_zero_of_isAbsIrreducible hirr (by omega)
  have hdisc_deg : R_disc.natDegree ≤ 2 * d ^ 2 := by
    have h1 := natDegree_exactYDiscriminant_le g d htd.le
    calc R_disc.natDegree ≤ (2 * d - 1) * d := h1
      _ ≤ 2 * d * d := Nat.mul_le_mul_right d (by omega)
      _ = 2 * d ^ 2 := by ring
  have hdisc_H : maxCoeff1 R_disc ≤
      (2 * d - 1).factorial * (d + 1) ^ (2 * d - 1) * ((d * HF) ^ d * HF ^ (d - 1)) := by
    have h1 := maxCoeff1_exactYDiscriminant_le g d HF htd.le (le_max_right 1 _)
    rw [hdy] at h1
    have h2 : d + (d - 1) = 2 * d - 1 := by omega
    rwa [h2] at h1
  set L_x : ℕ := R_disc.leadingCoeff.natAbs
  have hLx_pos : 1 ≤ L_x := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hdisc_ne)
  have hLx_le : L_x ≤ maxCoeff1 R_disc := by
    have hmem : R_disc.natDegree ∈ R_disc.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hdisc_ne)
    exact Finset.le_sup (f := fun k => (R_disc.coeff k).natAbs) hmem
  set B_x : ℕ := 1 + maxCoeff1 R_disc
  have hBx_pos : 1 ≤ B_x := by omega
  have hx_eval : (R_disc.map (Int.castRingHom QbarH)).eval x_α = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hx_disc
    exact hx_disc
  have hx_int : IsIntegral ℤ ((L_x : QbarH) * x_α) :=
    intPoly_root_isIntegral_leadingCoeff_mul hdisc_ne hx_eval
  have hx_norm : ∀ σ : QbarH →+* ℂ, ‖σ x_α‖ ≤ (B_x : ℝ) := fun σ => by
    have h := intPoly_root_norm_le_cauchy hdisc_ne hx_eval σ
    simpa [B_x, Nat.cast_add, Nat.cast_one] using h
  have hx_finrank : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x_α} : Set QbarH)) ≤ 2 * d ^ 2 :=
    le_trans (intPoly_root_finrank_le hdisc_ne hx_eval) hdisc_deg
  -- Size bound on `B_x` (and hence `L_x` and `maxCoeff1 R_disc`)
  have hBx_size : B_x.size ≤ 10 * d ^ 2 + 4 * d * S + 8 := by
    have hf : (2 * d - 1).factorial.size ≤ (2 * d) ^ 2 + 1 := by
      calc (2 * d - 1).factorial.size
          ≤ (2 * d - 1) * (2 * d - 1).size + 1 := nat_size_factorial_le _
        _ ≤ (2 * d) * (2 * d) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega)
              (le_trans (nat_size_le_self_clean _) (by omega))) 1
        _ = (2 * d) ^ 2 + 1 := by ring
    have hd1 : ((d + 1) ^ (2 * d - 1)).size ≤ (2 * d) * (d + 1) + 1 := by
      calc ((d + 1) ^ (2 * d - 1)).size
          ≤ (2 * d - 1) * (d + 1).size + 1 := nat_size_pow_le_local _ _
        _ ≤ (2 * d) * (d + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (by omega) (nat_size_le_self_clean _)) 1
    have hdHF : ((d * HF) ^ d).size ≤ d * (d + S) + 1 := by
      calc ((d * HF) ^ d).size
          ≤ d * (d * HF).size + 1 := nat_size_pow_le_local _ _
        _ ≤ d * (d.size + S) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left d (nat_size_mul_le_local d HF)) 1
        _ ≤ d * (d + S) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.add_le_add_right (nat_size_le_self_clean d) S)) 1
    have hHFd : (HF ^ (d - 1)).size ≤ d * S + 1 := by
      calc (HF ^ (d - 1)).size
          ≤ (d - 1) * S + 1 := nat_size_pow_le_local HF (d - 1)
        _ ≤ d * S + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right S (by omega)) 1
    have hprod_size : ((2 * d - 1).factorial * (d + 1) ^ (2 * d - 1) *
        ((d * HF) ^ d * HF ^ (d - 1))).size ≤ 10 * d ^ 2 + 4 * d * S + 6 := by
      have hm1 := nat_size_mul_le_local ((2 * d - 1).factorial * (d + 1) ^ (2 * d - 1))
        ((d * HF) ^ d * HF ^ (d - 1))
      have hm2 := nat_size_mul_le_local (2 * d - 1).factorial ((d + 1) ^ (2 * d - 1))
      have hm3 := nat_size_mul_le_local ((d * HF) ^ d) (HF ^ (d - 1))
      have hsq : (2 * d) ^ 2 = 4 * d ^ 2 := by ring
      have hlin : (2 * d) * (d + 1) = 2 * d ^ 2 + 2 * d := by ring
      have hlin2 : d * (d + S) = d ^ 2 + d * S := by ring
      have hd_le_d2 : d ≤ d ^ 2 := Nat.le_self_pow (by omega) d
      linarith
    have h1s : (1 : ℕ).size = 1 := by decide
    have hadd := nat_size_add_le_local 1 (maxCoeff1 R_disc)
    have hmono := nat_size_mono hdisc_H
    change (1 + maxCoeff1 R_disc).size ≤ _
    linarith
  have hLx_size : L_x.size ≤ B_x.size := nat_size_mono (by omega)
  -- Local branch polynomial `G := finiteBranchPoly g x_α e`
  set G : Polynomial (Polynomial QbarH) := finiteBranchPoly g x_α e
  set D_s : ℕ := d * e
  have hDs_le : D_s ≤ d ^ 2 := by
    calc d * e ≤ d * d := Nat.mul_le_mul_left d he_le
      _ = d ^ 2 := by ring
  have hG_deg : G.natDegree = d := finiteBranchPoly_natDegree htd hYd x_α e
  have hG_lc : G.coeff d = Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarH) :=
    finiteBranchPoly_coeff_d htd x_α e
  have hG_Ds : ∀ j, (G.coeff j).natDegree ≤ D_s := finiteBranchPoly_coeff_natDegree_le htd x_α e
  -- Coefficient bounds for `G`
  set L : ℕ := L_x ^ d
  set H_nat : ℕ := (d + 1) * HF * 2 ^ d * B_x ^ d
  have hL_pos : 1 ≤ L := Nat.pow_pos hLx_pos
  have hH_pos : 1 ≤ H_nat :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hHF_pos) Nat.one_le_two_pow) (Nat.pow_pos hBx_pos)
  have hG_coeff_bounds : ∀ j k,
      IsIntegral ℤ ((L : QbarH) * (G.coeff j).coeff k) ∧
      ∀ σ : QbarH →+* ℂ, ‖σ ((G.coeff j).coeff k)‖ ≤ (H_nat : ℝ) := by
    intro j k
    set p : ℤ[X] := (bivToPolyYHom g).coeff j
    have hp_deg : p.natDegree ≤ d := natDegree_bivToPolyYHom_coeff_le g d j htd.le
    have hp_H : maxCoeff1 p ≤ HF := maxCoeff1_bivToPolyYHom_coeff_le g HF j (le_max_right 1 _)
    have hcb := finiteBranchCoeffHom_coeff_bounds hLx_pos hBx_pos hx_int hx_norm e k (p := p)
    have hGj : G.coeff j = finiteBranchCoeffHom x_α e p := by
      simp [G, finiteBranchPoly, p]
    rw [hGj]
    constructor
    · have hexp : d = (d - p.natDegree) + p.natDegree := by omega
      have hfac : (L : QbarH) * (finiteBranchCoeffHom x_α e p).coeff k =
          ((L_x ^ (d - p.natDegree) : ℕ) : QbarH) *
            (((L_x ^ p.natDegree : ℕ) : QbarH) * (finiteBranchCoeffHom x_α e p).coeff k) := by
        simp only [L]
        conv_lhs => rw [hexp, pow_add]
        push_cast; ring
      rw [hfac]
      exact (isIntegral_natCast (a := L_x ^ (d - p.natDegree))).mul hcb.1
    · intro σ
      refine le_trans (hcb.2 σ) ?_
      have hle_nat : (p.natDegree + 1) * maxCoeff1 p * 2 ^ p.natDegree * B_x ^ p.natDegree ≤ H_nat := by
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hBx_pos hp_deg)
        refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) hp_deg)
        exact Nat.mul_le_mul (by omega) hp_H
      exact_mod_cast hle_nat
  -- Resultant lowest nonzero coefficient bounds
  have hres_eq : G.resultant G.derivative d (d - 1) = finiteBranchCoeffHom x_α e R_disc :=
    finiteBranchPoly_resultant_eq htd hYd x_α e
  have hres_ne : G.resultant G.derivative d (d - 1) ≠ 0 := by
    rw [hres_eq]; exact finiteBranchCoeffHom_ne_zero hdisc_ne x_α he_pos
  obtain ⟨ν, hR_lowest, hR_below⟩ := exists_lowest_nonzero_coeff hres_ne
  set L_R : ℕ := L_x ^ R_disc.natDegree
  have hLR_pos : 1 ≤ L_R := Nat.pow_pos hLx_pos
  set B_R0 : ℕ := (R_disc.natDegree + 1) * maxCoeff1 R_disc * 2 ^ R_disc.natDegree * B_x ^ R_disc.natDegree
  have hBR0_pos : 1 ≤ B_R0 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (le_trans hLx_pos hLx_le)) Nat.one_le_two_pow)
      (Nat.pow_pos hBx_pos)
  set B_R : ℕ := L_R * B_R0
  have hBR_pos : 1 ≤ B_R := Nat.mul_pos hLR_pos hBR0_pos
  have hR_cb := finiteBranchCoeffHom_coeff_bounds hLx_pos hBx_pos hx_int hx_norm e ν (p := R_disc)
  have hR_int : IsIntegral ℤ ((L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν) := by
    rw [hres_eq]; exact hR_cb.1
  have hR_norm : ∀ σ : QbarH →+* ℂ,
      ‖σ ((L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν)‖ ≤ (B_R : ℝ) := by
    intro σ
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, hres_eq]
    have h := hR_cb.2 σ
    have hle : (L_R : ℝ) * ‖σ ((finiteBranchCoeffHom x_α e R_disc).coeff ν)‖ ≤ (L_R : ℝ) * (B_R0 : ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa [B_R0] using h) (Nat.cast_nonneg _)
    simpa [B_R, Nat.cast_mul] using hle
  have hR_deg : Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        ({(L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH)) ≤ 2 * d ^ 2 := by
    set K₀ : IntermediateField ℚ QbarH := IntermediateField.adjoin ℚ ({x_α} : Set QbarH)
    have hmem : (L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν ∈ K₀ := by
      rw [hres_eq]
      exact K₀.mul_mem (K₀.natCast_mem _) (finiteBranchCoeffHom_coeff_mem_adjoin x_α e R_disc ν)
    have hle_sub : IntermediateField.adjoin ℚ
        ({(L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH) ≤ K₀ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz; rcases Set.mem_singleton_iff.mp hz with rfl; exact hmem
    have : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z))
    have hsub_le : Module.finrank ℚ
        (IntermediateField.adjoin ℚ
          ({(L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH)) ≤
        Module.finrank ℚ K₀ :=
      Submodule.finrank_mono (show (IntermediateField.adjoin ℚ
          ({(L_R : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH)).toSubmodule ≤
          K₀.toSubmodule from fun z hz => hle_sub hz)
    exact le_trans hsub_le hx_finrank
  -- Apply `BranchCommonDenomHyp` to `G, y`
  obtain ⟨D_den0, hD0_pos, hD0_size, hD0_int⟩ :=
    hEis_bound d D_s L L_R (2 * d ^ 2) H_nat ν N (g.coeff (Finsupp.single 1 d)) G y
      hd hL_pos hLR_pos (Nat.mul_pos (by decide) (Nat.pow_pos hd)) hH_pos hYd hG_deg hG_lc hG_Ds
      (fun j k => (hG_coeff_bounds j k).1)
      (fun σ j k => (hG_coeff_bounds j k).2 σ)
      hR_lowest hR_below hR_int hR_deg hroot
  -- Apply `branch_archimedean_poly_size_bound` to `G, y`
  obtain ⟨B_inf0, hB0_pos, hB0_size, hB0_norm⟩ :=
    branch_archimedean_poly_size_bound (N := N) hd hH_pos hLR_pos (Nat.mul_pos (by decide) (Nat.pow_pos hd) : 1 ≤ 2 * d ^ 2) hBR_pos
      hYd G hG_deg hG_lc hG_Ds (fun σ j k => (hG_coeff_bounds j k).2 σ)
      hR_lowest hR_below hR_int hR_deg hR_norm y hroot
  -- Combine `L_x` with `D_den0` and `B_x` with `B_inf0`
  set D_den : ℕ := L_x * D_den0
  set B_inf : ℕ := max B_x B_inf0
  have hD_pos : 1 ≤ D_den := Nat.mul_pos hLx_pos hD0_pos
  have hB_pos : 1 ≤ B_inf := le_trans hBx_pos (le_max_left _ _)
  -- Polynomial size bounds on `L.size`, `L_R.size`, `H_nat.size`, `B_R.size` in terms of `P = d + N + S + 1`
  have hP_pos : 1 ≤ P := by omega
  have hd_P : d ≤ P := by omega
  have hN_P : N ≤ P := by omega
  have hS_P : S ≤ P := by omega
  have hBx_P : B_x.size ≤ 22 * P ^ 2 := by
    have h1 : d ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hd_P 2
    have h2 : d * S ≤ P ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd_P hS_P
    have h3 : 1 ≤ P ^ 2 := Nat.pow_pos hP_pos
    linarith
  have hL_P : L.size ≤ 23 * P ^ 3 := by
    have h1 : L.size ≤ d * L_x.size + 1 := nat_size_pow_le_local L_x d
    have h2 : d * L_x.size ≤ P * (22 * P ^ 2) := Nat.mul_le_mul hd_P (le_trans hLx_size hBx_P)
    have h3 : 1 ≤ P ^ 3 := Nat.pow_pos hP_pos
    have h4 : P * (22 * P ^ 2) = 22 * P ^ 3 := by ring
    linarith
  have hLR_P : L_R.size ≤ 45 * P ^ 4 := by
    have h1 : L_R.size ≤ R_disc.natDegree * L_x.size + 1 := nat_size_pow_le_local L_x R_disc.natDegree
    have h2 : R_disc.natDegree * L_x.size ≤ (2 * P ^ 2) * (22 * P ^ 2) :=
      Nat.mul_le_mul (le_trans hdisc_deg (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_P 2)))
        (le_trans hLx_size hBx_P)
    have h3 : (2 * P ^ 2) * (22 * P ^ 2) = 44 * P ^ 4 := by ring
    have h4 : 1 ≤ P ^ 4 := Nat.pow_pos hP_pos
    linarith
  have hH_P : H_nat.size ≤ 28 * P ^ 3 := by
    have h1 : H_nat.size ≤ ((d + 1) * HF * 2 ^ d).size + (B_x ^ d).size :=
      nat_size_mul_le_local ((d + 1) * HF * 2 ^ d) (B_x ^ d)
    have h2 := nat_size_mul_le_local ((d + 1) * HF) (2 ^ d)
    have h3 := nat_size_mul_le_local (d + 1) HF
    have h2d : (2 ^ d).size ≤ d + 1 := by
      rw [Nat.size_le]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hBd : (B_x ^ d).size ≤ d * B_x.size + 1 := nat_size_pow_le_local B_x d
    have hd1 : (d + 1).size ≤ d + 1 := nat_size_le_self_clean (d + 1)
    have hdB : d * B_x.size ≤ P * (22 * P ^ 2) := Nat.mul_le_mul hd_P hBx_P
    have hP1 : P ≤ P ^ 3 := Nat.le_self_pow (by omega) P
    have h1P3 : 1 ≤ P ^ 3 := Nat.pow_pos hP_pos
    have hmul3 : P * (22 * P ^ 2) = 22 * P ^ 3 := by ring
    have hHFs : HF.size = S := rfl
    linarith
  have hBR_P : B_R.size ≤ 120 * P ^ 4 := by
    have h1 : B_R.size ≤ L_R.size + B_R0.size := nat_size_mul_le_local L_R B_R0
    have h2 : B_R0.size ≤ ((R_disc.natDegree + 1) * maxCoeff1 R_disc * 2 ^ R_disc.natDegree).size +
        (B_x ^ R_disc.natDegree).size :=
      nat_size_mul_le_local ((R_disc.natDegree + 1) * maxCoeff1 R_disc * 2 ^ R_disc.natDegree)
        (B_x ^ R_disc.natDegree)
    have h3 := nat_size_mul_le_local ((R_disc.natDegree + 1) * maxCoeff1 R_disc) (2 ^ R_disc.natDegree)
    have h4 := nat_size_mul_le_local (R_disc.natDegree + 1) (maxCoeff1 R_disc)
    have hmc_s : (maxCoeff1 R_disc).size ≤ B_x.size := nat_size_mono (by omega)
    have h2r : (2 ^ R_disc.natDegree).size ≤ R_disc.natDegree + 1 := by
      rw [Nat.size_le]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hBr : (B_x ^ R_disc.natDegree).size ≤ R_disc.natDegree * B_x.size + 1 :=
      nat_size_pow_le_local B_x R_disc.natDegree
    have hr1 : (R_disc.natDegree + 1).size ≤ R_disc.natDegree + 1 := nat_size_le_self_clean _
    have hr_le : R_disc.natDegree ≤ 2 * P ^ 2 :=
      le_trans hdisc_deg (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_P 2))
    have hrB : R_disc.natDegree * B_x.size ≤ (2 * P ^ 2) * (22 * P ^ 2) :=
      Nat.mul_le_mul hr_le hBx_P
    have hmul4 : (2 * P ^ 2) * (22 * P ^ 2) = 44 * P ^ 4 := by ring
    have hP2_P4 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP_pos (by omega)
    have h1P4 : 1 ≤ P ^ 4 := Nat.pow_pos hP_pos
    linarith
  -- Prove the 7 conclusions
  refine ⟨D_den, B_inf, hD_pos, hB_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `D_den.size`

    have hbase_le : d + D_s + 2 * d ^ 2 + N + L.size + L_R.size + H_nat.size + 1 ≤ 64 * P ^ 5 := by
      have hDs_P2 : D_s ≤ P ^ 2 := le_trans hDs_le (Nat.pow_le_pow_left hd_P 2)
      have h2d2_P2 : 2 * d ^ 2 ≤ 2 * P ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_P 2)
      have hP_P4 : P ≤ P ^ 4 := Nat.le_self_pow (by omega) P
      have hP2_P4 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP_pos (by omega)
      have hP3_P4 : P ^ 3 ≤ P ^ 4 := Nat.pow_le_pow_right hP_pos (by omega)
      have h1P4 : 1 ≤ P ^ 4 := Nat.pow_pos hP_pos
      -- Since P = d + N + S + 1 ≥ 2 (as d ≥ 1), 64 * P ^ 5 ≥ 128 * P ^ 4 ≥ 91 * P ^ 4
      have hP_ge2 : 2 ≤ P := by omega
      have hP5_ge : 2 * P ^ 4 ≤ P ^ 5 := by
        calc 2 * P ^ 4 = P ^ 4 * 2 := by ring
          _ ≤ P ^ 4 * P := Nat.mul_le_mul_left (P ^ 4) hP_ge2
          _ = P ^ 5 := by ring
      linarith
    have hD0_P : D_den0.size ≤ C_eis * 64 ^ e_eis * P ^ (5 * e_eis) := by
      calc D_den0.size
          ≤ C_eis * (d + D_s + 2 * d ^ 2 + N + L.size + L_R.size + H_nat.size + 1) ^ e_eis := hD0_size
        _ ≤ C_eis * (64 * P ^ 5) ^ e_eis :=
            Nat.mul_le_mul_left C_eis (Nat.pow_le_pow_left hbase_le e_eis)
        _ = C_eis * 64 ^ e_eis * P ^ (5 * e_eis) := by rw [mul_pow, ← pow_mul]; ring
    have hE_ge2 : 2 ≤ max (5 * e_eis + 1) 8 := le_trans (by decide) (le_max_right _ _)
    have hE_ge5 : 5 * e_eis ≤ max (5 * e_eis + 1) 8 := le_trans (by omega) (le_max_left _ _)
    calc D_den.size
        ≤ L_x.size + D_den0.size := nat_size_mul_le_local L_x D_den0
      _ ≤ 22 * P ^ 2 + C_eis * 64 ^ e_eis * P ^ (5 * e_eis) :=
          Nat.add_le_add (le_trans hLx_size hBx_P) hD0_P
      _ ≤ 22 * P ^ max (5 * e_eis + 1) 8 + C_eis * 64 ^ e_eis * P ^ max (5 * e_eis + 1) 8 :=
          Nat.add_le_add
            (Nat.mul_le_mul_left 22 (Nat.pow_le_pow_right hP_pos hE_ge2))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP_pos hE_ge5))
      _ = (C_eis * 64 ^ e_eis + 22) * P ^ max (5 * e_eis + 1) 8 := by ring
      _ ≤ max (C_eis * 64 ^ e_eis + 64) 512 * P ^ max (5 * e_eis + 1) 8 :=
          Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_left _ _))
  · -- `B_inf.size`
    have hB0_P : B_inf0.size ≤ 512 * P ^ 8 := by
      have hDs_P2 : D_s ≤ P ^ 2 := le_trans hDs_le (Nat.pow_le_pow_left hd_P 2)
      have hP2_P8 : P ^ 2 ≤ P ^ 8 := Nat.pow_le_pow_right hP_pos (by omega)
      have hP3_P8 : P ^ 3 ≤ P ^ 8 := Nat.pow_le_pow_right hP_pos (by omega)
      have hP7_P8 : P ^ 7 ≤ P ^ 8 := Nat.pow_le_pow_right hP_pos (by omega)
      have h1P8 : 1 ≤ P ^ 8 := Nat.pow_pos hP_pos
      have hterm1 : (2 * d) * (3 * d + D_s + H_nat.size + 4) ≤ 72 * P ^ 4 := by
        have ha : 2 * d ≤ 2 * P := by omega
        have hb : 3 * d + D_s + H_nat.size + 4 ≤ 36 * P ^ 3 := by
          have : P ≤ P ^ 3 := Nat.le_self_pow (by omega) P
          have : P ^ 2 ≤ P ^ 3 := Nat.pow_le_pow_right hP_pos (by omega)
          have : 1 ≤ P ^ 3 := Nat.pow_pos hP_pos
          linarith
        calc (2 * d) * (3 * d + D_s + H_nat.size + 4)
            ≤ (2 * P) * (36 * P ^ 3) := Nat.mul_le_mul ha hb
          _ = 72 * P ^ 4 := by ring
      have hterm2 : (2 * d ^ 2) * B_R.size ≤ 240 * P ^ 6 := by
        have ha : 2 * d ^ 2 ≤ 2 * P ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd_P 2)
        calc (2 * d ^ 2) * B_R.size
            ≤ (2 * P ^ 2) * (120 * P ^ 4) := Nat.mul_le_mul ha hBR_P
          _ = 240 * P ^ 6 := by ring
      have hinner : (2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + (2 * d ^ 2) * B_R.size + 6 ≤
          400 * P ^ 6 := by
        have : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP_pos (by omega)
        have : 1 ≤ P ^ 6 := Nat.pow_pos hP_pos
        linarith
      have hN_mul : N * ((2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + (2 * d ^ 2) * B_R.size + 6) ≤
          400 * P ^ 7 := by
        calc N * ((2 * d) * (3 * d + D_s + H_nat.size + 4) + L_R.size + (2 * d ^ 2) * B_R.size + 6)
            ≤ P * (400 * P ^ 6) := Nat.mul_le_mul hN_P hinner
          _ = 400 * P ^ 7 := by ring
      linarith
    have hE_ge8 : 8 ≤ max (5 * e_eis + 1) 8 := le_max_right _ _
    have hB_max : B_inf.size ≤ max B_x.size B_inf0.size := by
      rcases le_total B_x B_inf0 with h | h
      · rw [show B_inf = B_inf0 from max_eq_right h]; exact le_max_right _ _
      · rw [show B_inf = B_x from max_eq_left h]; exact le_max_left _ _
    exact le_trans hB_max (max_le
      (le_trans hBx_P (le_trans (Nat.mul_le_mul_left 22 (Nat.pow_le_pow_right hP_pos (by omega)))
        (Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_right _ _)))))
      (le_trans hB0_P (le_trans (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_right hP_pos hE_ge8))
        (Nat.mul_le_mul_right _ (le_max_right _ _)))))
  · -- `IsIntegral ℤ (D_den * x_α)`
    have hfac : (D_den : QbarH) * x_α = (D_den0 : QbarH) * ((L_x : QbarH) * x_α) := by
      simp only [D_den, Nat.cast_mul]; ring
    rw [hfac]
    exact (isIntegral_natCast (a := D_den0)).mul hx_int
  · -- `‖σ x_α‖ ≤ B_inf`
    intro σ
    exact le_trans (hx_norm σ) (by exact_mod_cast le_max_left B_x B_inf0)
  · -- `IsIntegral ℤ (D_den * y n)`
    intro n hn
    have hfac : (D_den : QbarH) * y n = (L_x : QbarH) * ((D_den0 : QbarH) * y n) := by
      simp only [D_den, Nat.cast_mul]; ring
    rw [hfac]
    exact (isIntegral_natCast (a := L_x)).mul (hD0_int n hn)
  · -- `‖σ (y n)‖ ≤ B_inf`
    intro σ n hn
    exact le_trans (hB0_norm σ n hn) (by exact_mod_cast le_max_right B_x B_inf0)
  · -- Field degree `[ℚ(x_α, y_0, ..., y_N) : ℚ] ≤ 2 * d ^ 3`
    set K₀ : IntermediateField ℚ QbarH := IntermediateField.adjoin ℚ ({x_α} : Set QbarH)
    have : FiniteDimensional ℚ K₀ := IntermediateField.finiteDimensional_adjoin (fun z hz => by
      rcases Set.mem_singleton_iff.mp hz with rfl
      exact IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z))
    -- Lift `G` to `G_K0 : Polynomial (Polynomial K₀)`
    let liftPoly : QbarH[X] → K₀[X] := fun p =>
      ∑ i ∈ Finset.range (p.natDegree + 1),
        Polynomial.monomial i (if h : p.coeff i ∈ K₀ then (⟨p.coeff i, h⟩ : K₀) else 0)
    have hlift_map : ∀ p : QbarH[X], (∀ k, p.coeff k ∈ K₀) →
        (liftPoly p).map (algebraMap K₀ QbarH) = p := by
      intro p hp
      apply Polynomial.ext; intro k
      rw [Polynomial.coeff_map]
      simp only [liftPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k < p.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, hp k, dite_true]; rfl
        · intro i _ hne; rw [ite_eq_right hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i hi; rw [ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
    let G_K0 : Polynomial (Polynomial K₀) :=
      ∑ j ∈ Finset.range (G.natDegree + 1), Polynomial.monomial j (liftPoly (G.coeff j))
    have hG_K0_map : G_K0.map (Polynomial.mapRingHom (algebraMap K₀ QbarH)) = G := by
      apply Polynomial.ext; intro j
      rw [Polynomial.coeff_map]
      simp only [G_K0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hj : j < G.natDegree + 1
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte]
          exact hlift_map (G.coeff j) fun k => by
            unfold G finiteBranchPoly
            rw [Polynomial.coeff_map]
            exact finiteBranchCoeffHom_coeff_mem_adjoin x_α e _ k
        · intro i _ hne; rw [ite_eq_right hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        rw [Finset.sum_eq_zero]
        · simp
        · intro i hi; rw [ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
    have hG_K0_ne : G_K0 ≠ 0 := by
      intro h0
      have hG0 : G = 0 := by rw [← hG_K0_map, h0, Polynomial.map_zero]
      rw [hG0, Polynomial.natDegree_zero] at hG_deg
      omega
    have hG_K0_deg : G_K0.natDegree ≤ d := by
      rw [← hG_deg, Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [G_K0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [ite_eq_right (by have := Finset.mem_range.mp hi; omega)]
    have hroot_K0 : ∀ M, (Polynomial.X : Polynomial QbarH) ^ M ∣
        (G_K0.map (Polynomial.mapRingHom (algebraMap K₀ QbarH))).eval (seqTrunc y M) := by
      rw [hG_K0_map]; exact hroot
    have hfin_L : Module.finrank K₀
        (IntermediateField.adjoin K₀ (Set.image y (Finset.range (N + 1) : Set ℕ))) ≤ d :=
      finrank_branch_field_le G_K0 hG_K0_ne hG_K0_deg y hroot_K0 N
    set L : IntermediateField K₀ QbarH :=
      IntermediateField.adjoin K₀ (Set.image y (Finset.range (N + 1) : Set ℕ))
    have : FiniteDimensional K₀ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
    have htower : Module.finrank ℚ L ≤ 2 * d ^ 3 := by
      have hmul := Module.finrank_mul_finrank ℚ K₀ L
      calc Module.finrank ℚ L
          = Module.finrank ℚ K₀ * Module.finrank K₀ L := hmul.symm
        _ ≤ (2 * d ^ 2) * d := Nat.mul_le_mul hx_finrank hfin_L
        _ = 2 * d ^ 3 := by ring
    have hle_L : IntermediateField.adjoin ℚ ({x_α} ∪ Set.image y (Finset.range (N + 1) : Set ℕ)) ≤
        L.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · rcases Set.mem_singleton_iff.mp hz with rfl
        exact L.algebraMap_mem ⟨z, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton z)⟩
      · exact IntermediateField.subset_adjoin K₀ _ hz
    have : Module.Finite ℚ L := Module.Finite.trans K₀ L
    have : Module.Finite ℚ (L.restrictScalars ℚ).toSubmodule := ‹Module.Finite ℚ L›
    have hsub_le : Module.finrank ℚ
        (IntermediateField.adjoin ℚ ({x_α} ∪ Set.image y (Finset.range (N + 1) : Set ℕ))) ≤
        Module.finrank ℚ (L.restrictScalars ℚ) :=
      Submodule.finrank_mono (show (IntermediateField.adjoin ℚ
          ({x_α} ∪ Set.image y (Finset.range (N + 1) : Set ℕ))).toSubmodule ≤
          (L.restrictScalars ℚ).toSubmodule from fun z hz => hle_L hz)
    exact le_trans hsub_le htower

/-- **Uniform Polynomial Bit-Size Bounds for Infinite Branches**:
Assuming `BranchCommonDenomHyp`, every infinite local branch `y(s) = ∑ y_n s^n` of
`F(1, y(s), s^e) = 0` (with `1 ≤ e ≤ d`) has a common integer denominator `D_den` and
complex-conjugate norm bound `B_inf` for `{y_0, ..., y_N}` whose bit-sizes are bounded by
a uniform polynomial in `d + N + (max 1 (maxCoeff2 g)).size + 1`, and generates a number
field of degree `≤ d`. -/
theorem infinite_branch_poly_bounds (hEis : BranchCommonDenomHyp) :
    ∃ C_inf e_inf : ℕ,
      ∀ (g : IntBivPoly) (d e N : ℕ) (y : ℕ → QbarH),
        1 ≤ d → g.totalDegree = d → g.coeff (Finsupp.single 1 d) ≠ 0 →
        IsAbsIrreducible g →
        1 ≤ e → e ≤ d →
        (∀ M, (Polynomial.X : Polynomial QbarH) ^ M ∣
          (infiniteBranchPoly g d e).eval (seqTrunc y M)) →
        ∃ D_den B_inf : ℕ, 1 ≤ D_den ∧ 1 ≤ B_inf ∧
          D_den.size ≤ C_inf * (d + N + (max 1 (maxCoeff2 g)).size + 1) ^ e_inf ∧
          B_inf.size ≤ C_inf * (d + N + (max 1 (maxCoeff2 g)).size + 1) ^ e_inf ∧
          (∀ n ≤ N, IsIntegral ℤ ((D_den : QbarH) * y n)) ∧
          (∀ (σ : QbarH →+* ℂ) n, n ≤ N → ‖σ (y n)‖ ≤ (B_inf : ℝ)) ∧
          Module.finrank ℚ
            (IntermediateField.adjoin ℚ (Set.image y (Finset.range (N + 1) : Set ℕ))) ≤ d := by
  obtain ⟨C_eis, e_eis, hEis_bound⟩ := hEis
  refine ⟨max (C_eis * 16 ^ e_eis + 64) 64, max (2 * e_eis + 1) 4, ?_⟩
  intro g d e N y hd htd hYd hirr he_pos he_le hroot
  set HF : ℕ := max 1 (maxCoeff2 g)
  set S : ℕ := HF.size
  set P : ℕ := d + N + S + 1
  have hHF_pos : 1 ≤ HF := le_max_left 1 _
  set G : Polynomial (Polynomial QbarH) := infiniteBranchPoly g d e
  set D_s : ℕ := d * e
  have hDs_le : D_s ≤ d ^ 2 := by
    calc d * e ≤ d * d := Nat.mul_le_mul_left d he_le
      _ = d ^ 2 := by ring
  have hG_deg : G.natDegree = d := infiniteBranchPoly_natDegree htd.le hYd e
  have hG_lc : G.coeff d = Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarH) :=
    infiniteBranchPoly_coeff_d htd.le e
  have hG_Ds : ∀ j, (G.coeff j).natDegree ≤ D_s := infiniteBranchPoly_coeff_natDegree_le htd.le e
  have hG_int : ∀ j k, IsIntegral ℤ ((1 : QbarH) * (G.coeff j).coeff k) := fun j k =>
    (infiniteBranchPoly_coeff_bounds htd.le he_pos j k).1
  have hG_H : ∀ (σ : QbarH →+* ℂ) j k, ‖σ ((G.coeff j).coeff k)‖ ≤ (HF : ℝ) := fun σ j k =>
    le_trans ((infiniteBranchPoly_coeff_bounds htd.le he_pos j k).2 σ)
      (by exact_mod_cast le_max_right 1 (maxCoeff2 g))
  -- Resultant is an integer polynomial evaluated at `s^e`, so its lowest nonzero coeff is a nonzero integer.
  have hres_eq : G.resultant G.derivative d (d - 1) =
      infiniteBranchCoeffHom e ((infPolyY g d).resultant (infPolyY g d).derivative d (d - 1)) :=
    infiniteBranchPoly_resultant_eq e
  have hres_ne : G.resultant G.derivative d (d - 1) ≠ 0 :=
    infiniteBranchPoly_resultant_ne_zero htd hd hYd hirr he_pos
  obtain ⟨ν, hR_lowest, hR_below⟩ := exists_lowest_nonzero_coeff hres_ne
  set R_int : ℤ[X] := (infPolyY g d).resultant (infPolyY g d).derivative d (d - 1)
  have hR_coeff_is_int : ∃ c_ν : ℤ, c_ν ≠ 0 ∧ (G.resultant G.derivative d (d - 1)).coeff ν = (c_ν : QbarH) := by
    rw [hres_eq]
    have hval : (infiniteBranchCoeffHom e R_int).coeff ν =
        if e ∣ ν then (R_int.coeff (ν / e) : QbarH) else 0 := by
      have hsum : infiniteBranchCoeffHom e R_int =
          ∑ m ∈ Finset.range (R_int.natDegree + 1),
            Polynomial.C ((R_int.coeff m : ℤ) : QbarH) * Polynomial.X ^ (m * e) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow R_int]
        simp only [map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [infiniteBranchCoeffHom, ← pow_mul, mul_comm]
      rw [hsum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      by_cases hdvd : e ∣ ν
      · rw [ite_eq_left hdvd]
        obtain ⟨q, hq⟩ := hdvd
        have hq_eq : ν / e = q := by rw [hq, Nat.mul_div_cancel_left q (by omega)]
        rw [hq_eq]
        by_cases hq_lt : q < R_int.natDegree + 1
        · rw [Finset.sum_eq_single q]
          · rw [ite_eq_left (by rw [hq, mul_comm])]
          · intro m _ hne; rw [ite_eq_right]; intro heq
            apply hne; exact Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le Nat.zero_lt_one he_pos) (by rw [← heq, hq, mul_comm])
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hq_lt))
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp hq_lt |> fun h => Nat.lt_of_succ_le h), Int.cast_zero]
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [ite_eq_right]; intro heq
          have hmq : m = q := Nat.eq_of_mul_eq_mul_right (Nat.lt_of_lt_of_le Nat.zero_lt_one he_pos) (by rw [← heq, hq, mul_comm])
          exact hq_lt (hmq ▸ Finset.mem_range.mp hm)
      · rw [ite_eq_right hdvd]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [ite_eq_right]; intro heq; exact hdvd ⟨m, by rw [heq, mul_comm]⟩
    rw [hres_eq] at hR_lowest
    rw [hval] at hR_lowest ⊢
    split_ifs at hR_lowest ⊢ with hdvd
    · exact ⟨R_int.coeff (ν / e), fun h0 => hR_lowest (by rw [h0, Int.cast_zero]), rfl⟩
    · exact False.elim (hR_lowest rfl)
  obtain ⟨c_ν, hcν_ne, hcν_eq⟩ := hR_coeff_is_int
  have hR_int : IsIntegral ℤ ((1 : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν) := by
    rw [one_mul, hcν_eq]; exact isIntegral_intCast (n := c_ν)
  have hR_deg_one : Module.finrank ℚ
      (IntermediateField.adjoin ℚ
        ({(1 : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH)) ≤ 1 := by
    have hbot : IntermediateField.adjoin ℚ
        ({(1 : QbarH) * (G.resultant G.derivative d (d - 1)).coeff ν} : Set QbarH) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      rw [one_mul, hcν_eq]
      exact (⊥ : IntermediateField ℚ QbarH).intCast_mem c_ν
    rw [le_antisymm hbot bot_le, IntermediateField.finrank_bot]
  -- Apply `BranchCommonDenomHyp` with `L = 1, L_R = 1, m_R = 1, H = HF`
  obtain ⟨D_den, hD_pos, hD_size, hD_int⟩ :=
    hEis_bound d D_s 1 1 1 HF ν N (g.coeff (Finsupp.single 1 d)) G y
      hd le_rfl le_rfl le_rfl hHF_pos hYd hG_deg hG_lc hG_Ds hG_int hG_H
      hR_lowest hR_below hR_int hR_deg_one hroot
  -- Apply `complex_branch_archimedean_bound_explicit` directly with `c_low = 1`.
  set M_nat : ℕ := (2 * d - 1).factorial * ((D_s + 1) * d * HF) ^ (2 * d - 1)
  set B_inf : ℕ := (1 + (D_s + 1) * HF) * (1 + M_nat) ^ N
  have hB_pos : 1 ≤ B_inf := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hP_pos : 1 ≤ P := by omega
  have hd_P : d ≤ P := by omega
  have hN_P : N ≤ P := by omega
  have hS_P : S ≤ P := by omega
  refine ⟨D_den, B_inf, hD_pos, hB_pos, ?_, ?_, hD_int, ?_, ?_⟩
  · -- `D_den.size`
    have h1s : (1 : ℕ).size = 1 := by decide
    have hbase : d + D_s + 1 + N + (1 : ℕ).size + (1 : ℕ).size + S + 1 ≤ 16 * P ^ 2 := by
      have hDs_P2 : D_s ≤ P ^ 2 := le_trans hDs_le (Nat.pow_le_pow_left hd_P 2)
      have hP_P2 : P ≤ P ^ 2 := Nat.le_self_pow (by omega) P
      have h1_P2 : 1 ≤ P ^ 2 := Nat.pow_pos hP_pos
      omega
    have hE_ge : 2 * e_eis ≤ max (2 * e_eis + 1) 4 := le_trans (by omega) (le_max_left _ _)
    calc D_den.size
        ≤ C_eis * (d + D_s + 1 + N + (1 : ℕ).size + (1 : ℕ).size + S + 1) ^ e_eis := hD_size
      _ ≤ C_eis * (16 * P ^ 2) ^ e_eis :=
          Nat.mul_le_mul_left C_eis (Nat.pow_le_pow_left hbase e_eis)
      _ = C_eis * 16 ^ e_eis * P ^ (2 * e_eis) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ max (C_eis * 16 ^ e_eis + 64) 64 * P ^ max (2 * e_eis + 1) 4 :=
          Nat.mul_le_mul (le_trans (by omega) (le_max_left _ _)) (Nat.pow_le_pow_right hP_pos hE_ge)
  · -- `B_inf.size`
    have h1 : (1 + (D_s + 1) * HF).size ≤ D_s + 1 + S + 2 := by
      have h1s : (1 : ℕ).size = 1 := by decide
      have ha := nat_size_add_le_local 1 ((D_s + 1) * HF)
      have hm := nat_size_mul_le_local (D_s + 1) HF
      have hd1 := nat_size_le_self_clean (D_s + 1)
      omega
    have hM : M_nat.size ≤ (2 * d) * (3 * d + D_s + S + 2) + 2 := by
      have hf : (2 * d - 1).factorial.size ≤ (2 * d - 1) * (2 * d - 1) + 1 :=
        le_trans (nat_size_factorial_le _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nat_size_le_self_clean _)) 1)
      have hbase : ((D_s + 1) * d * HF).size ≤ D_s + 1 + d + S := by
        have hm1 := nat_size_mul_le_local ((D_s + 1) * d) HF
        have hm2 := nat_size_mul_le_local (D_s + 1) d
        have h1' := nat_size_le_self_clean (D_s + 1)
        have h2' := nat_size_le_self_clean d
        omega
      have hpow := le_trans (nat_size_pow_le_local ((D_s + 1) * d * HF) (2 * d - 1))
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbase) 1)
      have hmul := nat_size_mul_le_local (2 * d - 1).factorial (((D_s + 1) * d * HF) ^ (2 * d - 1))
      have hcomb : (2 * d - 1) * (2 * d - 1) + (2 * d - 1) * (D_s + 1 + d + S) ≤
          (2 * d) * (3 * d + D_s + S + 2) := by
        calc (2 * d - 1) * (2 * d - 1) + (2 * d - 1) * (D_s + 1 + d + S)
            = (2 * d - 1) * ((2 * d - 1) + (D_s + 1 + d + S)) := by ring
          _ ≤ (2 * d) * (3 * d + D_s + S + 2) := Nat.mul_le_mul (by omega) (by omega)
      change ((2 * d - 1).factorial * ((D_s + 1) * d * HF) ^ (2 * d - 1)).size ≤ _
      linarith
    have hB_s : B_inf.size ≤ 64 * P ^ 4 := by
      have h1s : (1 : ℕ).size = 1 := by decide
      have hm : B_inf.size ≤ (1 + (D_s + 1) * HF).size + ((1 + M_nat) ^ N).size :=
        nat_size_mul_le_local (1 + (D_s + 1) * HF) ((1 + M_nat) ^ N)
      have hp := nat_size_pow_le_local (1 + M_nat) N
      have ha := nat_size_add_le_local 1 M_nat
      have hDs_P2 : D_s ≤ P ^ 2 := le_trans hDs_le (Nat.pow_le_pow_left hd_P 2)
      have hP1 : P ≤ P ^ 2 := Nat.le_self_pow (by omega) P
      have h1P2 : 1 ≤ P ^ 2 := Nat.pow_pos hP_pos
      have hM_P3 : (1 + M_nat).size ≤ 32 * P ^ 3 := by
        have hterm : (2 * d) * (3 * d + D_s + S + 2) ≤ (2 * P) * (7 * P ^ 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h27 : (2 * P) * (7 * P ^ 2) = 14 * P ^ 3 := by ring
        have h1P3 : 1 ≤ P ^ 3 := Nat.pow_pos hP_pos
        linarith
      have hNM : N * (1 + M_nat).size ≤ 32 * P ^ 4 := by
        calc N * (1 + M_nat).size ≤ P * (32 * P ^ 3) := Nat.mul_le_mul hN_P hM_P3
          _ = 32 * P ^ 4 := by ring
      have hP2_P4 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP_pos (by omega)
      have h1P4 : 1 ≤ P ^ 4 := Nat.pow_pos hP_pos
      linarith
    have hE_ge4 : 4 ≤ max (2 * e_eis + 1) 4 := le_max_right _ _
    exact le_trans hB_s (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hP_pos hE_ge4))
  · -- Conjugate norm bound `‖σ (y n)‖ ≤ B_inf`
    intro σ n hn
    set fσ : QbarH[X] →+* ℂ[X] := Polynomial.mapRingHom σ
    set G_σ : Polynomial (Polynomial ℂ) := G.map fσ
    set a_σ : ℕ → ℂ := fun k => σ (y k)
    have hGσ_deg : G_σ.natDegree ≤ d := hG_deg ▸ Polynomial.natDegree_map_le
    have hcY_norm : (1 : ℝ) ≤ ‖((g.coeff (Finsupp.single 1 d) : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast (Int.one_le_abs hYd)
    have hGσ_lc : G_σ.coeff d = Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : ℂ) := by
      rw [Polynomial.coeff_map, hG_lc]
      change (Polynomial.C ((g.coeff (Finsupp.single 1 d) : ℤ) : QbarH)).map σ = _
      rw [Polynomial.map_C, map_intCast]
    have hGσ_Ds : ∀ j, (G_σ.coeff j).natDegree ≤ D_s := fun j => by
      rw [Polynomial.coeff_map]; exact le_trans Polynomial.natDegree_map_le (hG_Ds j)
    have hGσ_H : ∀ j k, ‖(G_σ.coeff j).coeff k‖ ≤ (HF : ℝ) := fun j k => by
      rw [Polynomial.coeff_map]
      change ‖((G.coeff j).map σ).coeff k‖ ≤ (HF : ℝ)
      rw [Polynomial.coeff_map]; exact hG_H σ j k
    have hres_map : G_σ.resultant G_σ.derivative d (d - 1) =
        (G.resultant G.derivative d (d - 1)).map σ := by
      unfold G_σ; rw [Polynomial.derivative_map]
      exact (map_resultant_gen fσ G G.derivative d (d - 1)).symm
    have hRσ_lowest : (G_σ.resultant G_σ.derivative d (d - 1)).coeff ν ≠ 0 := by
      rw [hres_map, Polynomial.coeff_map]; exact (map_ne_zero σ).mpr hR_lowest
    have hRσ_below : ∀ k < ν, (G_σ.resultant G_σ.derivative d (d - 1)).coeff k = 0 := fun k hk => by
      rw [hres_map, Polynomial.coeff_map, hR_below k hk, map_zero]
    have hRσ_low : (1 : ℝ) ≤ ‖(G_σ.resultant G_σ.derivative d (d - 1)).coeff ν‖ := by
      rw [hres_map, Polynomial.coeff_map, hcν_eq, map_intCast, Complex.norm_intCast]
      exact_mod_cast (Int.one_le_abs hcν_ne)
    have hroot_σ : ∀ M, (Polynomial.X : Polynomial ℂ) ^ M ∣ G_σ.eval (seqTrunc a_σ M) := by
      intro M
      obtain ⟨q, hq⟩ := hroot M
      refine ⟨q.map σ, ?_⟩
      have heval : G_σ.eval (seqTrunc a_σ M) = (G.eval (seqTrunc y M)).map σ := by
        rw [← seqTrunc_map_eq σ y M]
        unfold G_σ
        rw [Polynomial.eval_map, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
        change ∑ i ∈ Finset.range (G.natDegree + 1),
            (G.coeff i).map σ * ((seqTrunc y M).map σ) ^ i =
          (∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i * (seqTrunc y M) ^ i).map σ
        rw [Polynomial.map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.map_mul, Polynomial.map_pow]
      rw [heval, hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have harch := complex_branch_archimedean_bound_explicit hd (by exact_mod_cast hHF_pos)
      (by norm_num : (0 : ℝ) < 1) G_σ hGσ_deg hcY_norm hGσ_lc hGσ_Ds hGσ_H
      hRσ_lowest hRσ_below hRσ_low a_σ hroot_σ n
    rw [div_one] at harch
    have hMR_eq : (((2 * d - 1).factorial : ℝ) *
        (((D_s + 1 : ℕ) : ℝ) * (d : ℝ) * (HF : ℝ)) ^ (2 * d - 1)) = (M_nat : ℝ) := by
      simp only [M_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [hMR_eq] at harch
    refine le_trans harch ?_
    have hpow_le : (1 + (M_nat : ℝ)) ^ n ≤ (1 + (M_nat : ℝ)) ^ N :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M_nat]) hn
    calc (1 + ((D_s + 1 : ℕ) : ℝ) * (HF : ℝ)) * (1 + (M_nat : ℝ)) ^ n
        ≤ (1 + ((D_s + 1 : ℕ) : ℝ) * (HF : ℝ)) * (1 + (M_nat : ℝ)) ^ N :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (B_inf : ℝ) := by simp only [B_inf, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  · -- Field degree `[ℚ(y_0, ..., y_N) : ℚ] ≤ d`
    let K₀ : IntermediateField ℚ QbarH := ⊥
    let fK0 : ℤ[X] →+* K₀[X] :=
      Polynomial.eval₂RingHom (Polynomial.C.comp (Int.castRingHom K₀)) (Polynomial.X ^ e)
    let G_K0 : Polynomial (Polynomial K₀) := (infPolyY g d).map fK0
    have hG_K0_map : G_K0.map (Polynomial.mapRingHom (algebraMap K₀ QbarH)) = G := by
      unfold G_K0 G infiniteBranchPoly
      rw [Polynomial.map_map]
      congr 1
      apply Polynomial.ringHom_ext
      · intro z; simp [fK0, infiniteBranchCoeffHom]
      · simp [fK0, infiniteBranchCoeffHom]
    have hG_K0_ne : G_K0 ≠ 0 := by
      intro h0
      have hG0 : G = 0 := by rw [← hG_K0_map, h0, Polynomial.map_zero]
      rw [hG0, Polynomial.natDegree_zero] at hG_deg; omega
    have hG_K0_deg : G_K0.natDegree ≤ d := by
      refine le_trans Polynomial.natDegree_map_le ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj; ext k
      rw [infPolyY_coeff_coeff htd.le, ite_eq_right (by omega), Polynomial.coeff_zero]
    have hroot_K0 : ∀ M, (Polynomial.X : Polynomial QbarH) ^ M ∣
        (G_K0.map (Polynomial.mapRingHom (algebraMap K₀ QbarH))).eval (seqTrunc y M) := by
      rw [hG_K0_map]; exact hroot
    have hfin := finrank_branch_field_le G_K0 hG_K0_ne hG_K0_deg y hroot_K0 N
    set L : IntermediateField K₀ QbarH :=
      IntermediateField.adjoin K₀ (Set.image y (Finset.range (N + 1) : Set ℕ))
    have : FiniteDimensional ℚ K₀ := by
      show FiniteDimensional ℚ (⊥ : IntermediateField ℚ QbarH)
      exact Module.Finite.equiv (IntermediateField.botEquiv ℚ QbarH).toLinearEquiv.symm
    have hK0_one : Module.finrank ℚ K₀ = 1 := IntermediateField.finrank_bot
    have : FiniteDimensional K₀ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic z)
    have hL_le : Module.finrank ℚ L ≤ d := by
      have hmul := Module.finrank_mul_finrank ℚ K₀ L
      rw [hK0_one, one_mul] at hmul
      rw [← hmul]; exact hfin
    have hle_L : IntermediateField.adjoin ℚ (Set.image y (Finset.range (N + 1) : Set ℕ)) ≤
        L.restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz; exact IntermediateField.subset_adjoin K₀ _ hz
    have : Module.Finite ℚ L := Module.Finite.trans K₀ L
    have : Module.Finite ℚ (L.restrictScalars ℚ).toSubmodule := ‹Module.Finite ℚ L›
    have hsub_le : Module.finrank ℚ
        (IntermediateField.adjoin ℚ (Set.image y (Finset.range (N + 1) : Set ℕ))) ≤
        Module.finrank ℚ (L.restrictScalars ℚ) :=
      Submodule.finrank_mono (show (IntermediateField.adjoin ℚ
          (Set.image y (Finset.range (N + 1) : Set ℕ))).toSubmodule ≤
          (L.restrictScalars ℚ).toSubmodule from fun z hz => hle_L hz)
    exact le_trans hsub_le hL_le

end BranchPolyBounds

end Smale5
