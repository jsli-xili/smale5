import Smale5.Parametrization.RatFuncParamDegree
import Smale5.Parametrization.ParamBasepointAndSurj
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! # Degree of a parametrization and the conductor divisor

The degree of the parametrization is bounded by the curve degree. The Wronskian supplies
the divisor used in the adjoint argument.
-/

namespace Smale5

open scoped Polynomial

private abbrev QbarP := AlgebraicNumbers
private abbrev QbarFunP := RatFunc AlgebraicNumbers

private noncomputable def monomialExp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma alg_C (a : QbarP) :
    algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C a) = algebraMap QbarP QbarFunP a := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private lemma fin3_sum_of_degree {e : Fin 3 →₀ ℕ} {r : ℕ} (h : (Finsupp.weight 1) e = r) :
    e 0 + e 1 + e 2 = r := by
  have h' : e.sum (fun _ n => n) = r := by simpa [Finsupp.weight_apply] using h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h'
  exact h'

private lemma coeff_mul_add_of_natDegree_le {P Q : Polynomial QbarP} {m n : ℕ}
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (P * Q).coeff (m + n) = P.coeff m * Q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ m from fun h1 => hne (Prod.ext h1 (by omega))) with hlt | hgt
    · have : n < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ this), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot

/-! ### 1. Coprimality, Non-constancy, and Sheared Degree Bound (`m ≤ d`) -/

/-- Over an algebraically closed field, two polynomials with `q ≠ 0` and no common root are
coprime. -/
private lemma isCoprime_of_no_common_root
    {p q : Polynomial QbarP} (hq : q ≠ 0)
    (hno : ∀ r : QbarP, ¬(p.eval r = 0 ∧ q.eval r = 0)) :
    IsCoprime p q := by
  classical
  set g := EuclideanDomain.gcd p q
  have hg_ne : g ≠ 0 := by
    intro h0
    have hq0 : q = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p q)
    exact hq hq0
  have hg_deg : g.natDegree = 0 := by
    by_contra hpos
    have hpos' : 0 < g.natDegree := Nat.pos_of_ne_zero hpos
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (by
      rw [Polynomial.degree_eq_natDegree hg_ne]
      exact_mod_cast hpos'.ne')
    have hrp : p.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_left p q with ⟨u, hu⟩
      rw [hu, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    have hrq : q.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_right p q with ⟨u, hu⟩
      rw [hu, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
    exact hno r ⟨hrp, hrq⟩
  have hgu : IsUnit g := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0
      apply hg_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg, h0, map_zero]))
  obtain ⟨u, hu⟩ := hgu
  refine ⟨EuclideanDomain.gcdA p q * (↑u⁻¹ : Polynomial QbarP),
    EuclideanDomain.gcdB p q * (↑u⁻¹ : Polynomial QbarP), ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
  calc
    EuclideanDomain.gcdA p q * ↑u⁻¹ * p + EuclideanDomain.gcdB p q * ↑u⁻¹ * q
        = (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) * ↑u⁻¹ := by ring
    _ = g * ↑u⁻¹ := by rw [← hbez]
    _ = ↑u * ↑u⁻¹ := by rw [hu]
    _ = 1 := Units.mul_inv u

/-- If `p, q ∈ ℚ̄[t]` are coprime with `q ≠ 0` and `max (deg p) (deg q) ≥ 1`, then
`p / q ∈ RatFunc ℚ̄` is transcendental over `ℚ̄`. -/
private lemma transcendental_div_of_isCoprime_of_pos
    {p q : Polynomial QbarP} (hq : q ≠ 0) (hcop : IsCoprime p q)
    (hpos : 1 ≤ max p.natDegree q.natDegree) :
    Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q) := by
  intro halg
  set u : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP p / algebraMap (Polynomial QbarP) QbarFunP q
  have hmin_ne : minpoly QbarP u ≠ 0 := minpoly.ne_zero halg.isIntegral
  have hmin_pos : 0 < (minpoly QbarP u).natDegree := minpoly.natDegree_pos halg.isIntegral
  have hmin_irr : Irreducible (minpoly QbarP u) := minpoly.irreducible halg.isIntegral
  have hdeg_le : (minpoly QbarP u).natDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (minpoly QbarP u) (by
      rw [Polynomial.degree_eq_natDegree hmin_ne]
      exact_mod_cast (by omega : (minpoly QbarP u).natDegree ≠ 0))
    have hdvd : Polynomial.X - Polynomial.C α ∣ minpoly QbarP u :=
      Polynomial.dvd_iff_isRoot.mpr hα
    rcases hdvd with ⟨w, hw⟩
    have hX_not_unit : ¬IsUnit (Polynomial.X - Polynomial.C α) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at h0
    have hw_unit : IsUnit w := (hmin_irr.isUnit_or_isUnit hw).resolve_left hX_not_unit
    have hw_deg : w.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hw_unit
    have hw_ne : w ≠ 0 := hw_unit.ne_zero
    have hlin_ne : Polynomial.X - Polynomial.C α ≠ 0 := Polynomial.X_sub_C_ne_zero α
    have hdeg_eq : (minpoly QbarP u).natDegree = 1 := by
      rw [hw, Polynomial.natDegree_mul hlin_ne hw_ne, Polynomial.natDegree_X_sub_C, hw_deg]
    omega
  have hdeg_eq : (minpoly QbarP u).natDegree = 1 := by omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (minpoly QbarP u) (by
    rw [Polynomial.degree_eq_natDegree hmin_ne]
    exact_mod_cast hmin_pos.ne')
  have hdvd : Polynomial.X - Polynomial.C α ∣ minpoly QbarP u :=
    Polynomial.dvd_iff_isRoot.mpr hα
  rcases hdvd with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hw; exact hmin_ne hw
  have hw_deg : w.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hw_ne
    rw [← hw, hdeg_eq, Polynomial.natDegree_X_sub_C] at hmul
    omega
  have hw_c : w = Polynomial.C (w.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hw_deg
  have hwc_ne : w.coeff 0 ≠ 0 := by
    intro h0; apply hw_ne; rw [hw_c, h0, map_zero]
  have haev := minpoly.aeval QbarP u
  rw [hw, hw_c, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at haev
  have hu_eq : u = algebraMap QbarP QbarFunP α := by
    have hsub0 : u - algebraMap QbarP QbarFunP α = 0 :=
      (mul_eq_zero.mp haev).resolve_right (fun h =>
        hwc_ne ((algebraMap QbarP QbarFunP).injective (h.trans (map_zero _).symm)))
    exact sub_eq_zero.mp hsub0
  have hq_rf : algebraMap (Polynomial QbarP) QbarFunP q ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hq
  have hp_eq_rf : algebraMap (Polynomial QbarP) QbarFunP p =
      algebraMap (Polynomial QbarP) QbarFunP (Polynomial.C α * q) := by
    have h1 : algebraMap (Polynomial QbarP) QbarFunP p =
        algebraMap QbarP QbarFunP α * algebraMap (Polynomial QbarP) QbarFunP q := by
      exact (div_eq_iff hq_rf).mp hu_eq
    rw [h1, map_mul, ← alg_C]
  have hp_eq : p = Polynomial.C α * q := RatFunc.algebraMap_injective QbarP hp_eq_rf
  have hq_unit : IsUnit q := by
    rcases hcop with ⟨a, b, hab⟩
    rw [hp_eq] at hab
    refine isUnit_iff_exists_inv.mpr ⟨a * Polynomial.C α + b, ?_⟩
    calc
      q * (a * Polynomial.C α + b) = a * (Polynomial.C α * q) + b * q := by ring
      _ = 1 := hab
  have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  have hp_deg : p.natDegree = 0 := by
    rw [hp_eq]
    exact Nat.le_zero.mp (le_trans (Polynomial.natDegree_mul_le) (by simp [hq_deg]))
  omega

/-- Generic linear shear of a bivariate polynomial over `ℚ̄`:
`shearBiv λ G = G(X₀ - λ X₁, X₁)`. -/
private noncomputable def shearBiv (lam : QbarP) :
    MvPolynomial (Fin 2) QbarP →ₐ[QbarP] MvPolynomial (Fin 2) QbarP :=
  MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1, MvPolynomial.X 1]

private lemma shearBiv_comp_neg (lam : QbarP) :
    (shearBiv (-lam)).comp (shearBiv lam) = AlgHom.id QbarP (MvPolynomial (Fin 2) QbarP) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [shearBiv, sub_eq_add_neg, add_assoc]
  · simp [shearBiv]

private lemma shearBiv_injective (lam : QbarP) : Function.Injective (shearBiv lam) := by
  intro p q hpq
  have h := congrArg (shearBiv (-lam)) hpq
  have h1 : shearBiv (-lam) (shearBiv lam p) = p :=
    AlgHom.congr_fun (shearBiv_comp_neg lam) p
  have h2 : shearBiv (-lam) (shearBiv lam q) = q :=
    AlgHom.congr_fun (shearBiv_comp_neg lam) q
  rwa [h1, h2] at h

private lemma totalDegree_shearBiv_le (lam : QbarP) (G : MvPolynomial (Fin 2) QbarP) :
    (shearBiv lam G).totalDegree ≤ G.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum G]
  rw [map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  rw [Finset.sup_le_iff]
  intro e he
  rw [shearBiv, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
  have hlin : (MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) QbarP).totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  have hpow0 : ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C lam * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) QbarP) ^ e 0).totalDegree ≤ e 0 := by
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (by
      calc e 0 * _ ≤ e 0 * 1 := Nat.mul_le_mul_left _ hlin
        _ = e 0 := mul_one _)
  have hpow1 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) QbarP) ^ e 1).totalDegree ≤ e 1 := by
    exact le_trans (MvPolynomial.totalDegree_pow _ _) (by
      rw [MvPolynomial.totalDegree_X, mul_one])
  have hmul1 : (MvPolynomial.C (G.coeff e) *
      ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C lam * MvPolynomial.X 1) ^ e 0 *
        (MvPolynomial.X (1 : Fin 2)) ^ e 1)).totalDegree ≤ e 0 + e 1 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hpow0 hpow1)
  have hsum_e : e 0 + e 1 = e.sum (fun _ n => n) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  rw [← mul_assoc] at hmul1
  exact le_trans (by simpa [mul_assoc] using hmul1)
    (hsum_e ▸ MvPolynomial.le_totalDegree he)

/-- **Tight Parametrization Degree Bound (`m ≤ d`)**:
Every basepoint-free birational polynomial parametrization `(A, B, C)` of an absolutely irreducible
curve `g` over `ℚ̄` satisfies `max (deg A) (max (deg B) (deg C)) ≤ g.totalDegree`. -/
theorem max_natDegree_le_totalDegree_of_param
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    {A B C : Polynomial QbarP} (hC_ne : C ≠ 0)
    (hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0))
    (hadj : IntermediateField.adjoin QbarP
      ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
        Set QbarFunP) = ⊤)
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0) :
    max A.natDegree (max B.natDegree C.natDegree) ≤ g.totalDegree := by
  classical
  set m : ℕ := max A.natDegree (max B.natDegree C.natDegree)
  by_cases hm0 : m = 0
  · rw [hm0]; exact Nat.zero_le _
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  -- Choose `lam ∈ QbarP` avoiding the finite bad set of slopes.
  let S_roots : Finset QbarP :=
    C.roots.toFinset.image (fun r => -(A.eval r) / (B.eval r))
  let S_lead : Finset QbarP := {-(A.coeff m) / (B.coeff m)}
  let S : Finset QbarP := S_roots ∪ S_lead
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset S
  have hlam_roots : lam ∉ S_roots := fun h => hlam (Finset.mem_union_left _ h)
  have hlam_lead : lam ∉ S_lead := fun h => hlam (Finset.mem_union_right _ h)
  let P : Polynomial QbarP := A + Polynomial.C lam * B
  -- 1. `IsCoprime P C`.
  have hcop : IsCoprime P C := by
    apply isCoprime_of_no_common_root hC_ne
    intro r ⟨hPr, hCr⟩
    by_cases hBr : B.eval r = 0
    · have hAr : A.eval r = 0 := by
        simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hBr] at hPr
        exact hPr
      exact hbp r ⟨hAr, hBr, hCr⟩
    · have hlam_eq : lam = -(A.eval r) / (B.eval r) := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hPr
        rw [eq_div_iff hBr]
        linear_combination hPr
      apply hlam_roots
      rw [hlam_eq]
      exact Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hC_ne).mpr (Polynomial.IsRoot.def.mpr hCr)))
  -- 2. `max P.natDegree C.natDegree = m`.
  have hP_deg_le : P.natDegree ≤ m := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_max_left _ _) ?_)
    exact le_trans Polynomial.natDegree_mul_le (by
      simp only [Polynomial.natDegree_C, zero_add]
      exact le_trans (le_max_left _ _) (le_max_right _ _))
  have hC_deg_le : C.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmax_eq : max P.natDegree C.natDegree = m := by
    apply le_antisymm (max_le hP_deg_le hC_deg_le)
    by_cases hCm : C.natDegree = m
    · exact le_max_of_le_right hCm.ge
    · have hCm_lt : C.natDegree < m := lt_of_le_of_ne hC_deg_le hCm
      have hAB_m : A.coeff m ≠ 0 ∨ B.coeff m ≠ 0 := by
        rcases le_or_gt A.natDegree (max B.natDegree C.natDegree) with h1 | h1
        · have hBm : B.natDegree = m := by dsimp only [m] at *; omega
          have hB_ne : B ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hBm; omega
          exact Or.inr (by rw [← hBm]; exact Polynomial.leadingCoeff_ne_zero.mpr hB_ne)
        · have hAm : A.natDegree = m := by dsimp only [m] at *; omega
          have hA_ne : A ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hAm; omega
          exact Or.inl (by rw [← hAm]; exact Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
      have hPm_ne : P.coeff m ≠ 0 := by
        intro h0
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h0
        by_cases hBm0 : B.coeff m = 0
        · rw [hBm0, mul_zero, add_zero] at h0
          rcases hAB_m with hA | hB
          · exact hA h0
          · exact hB hBm0
        · apply hlam_lead
          rw [Finset.mem_singleton, eq_div_iff hBm0]
          linear_combination h0
      have hm_le_P : m ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hPm_ne
      exact le_max_of_le_left hm_le_P
  -- 3. `u = P / C` is transcendental over `QbarP`.
  set x : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C
  set y : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C
  set u : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP P / algebraMap (Polynomial QbarP) QbarFunP C
  have hu_eq : u = x + algebraMap QbarP QbarFunP lam * y := by
    simp only [u, x, y, P, map_add, map_mul, ← alg_C]
    ring
  have hu_tr : Transcendental QbarP u :=
    transcendental_div_of_isCoprime_of_pos hC_ne hcop (by rw [hmax_eq]; exact hm_pos)
  -- 4. `adjoin QbarP {u, y} = ⊤`.
  have hadj_uy : IntermediateField.adjoin QbarP ({u, y} : Set QbarFunP) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | rfl
    · have hx_eq : x = u - algebraMap QbarP QbarFunP lam * y := by rw [hu_eq]; ring
      rw [hx_eq]
      exact IntermediateField.sub_mem _
        (IntermediateField.subset_adjoin QbarP _ (Set.mem_insert _ _))
        (IntermediateField.mul_mem _
          (IntermediateField.algebraMap_mem _ lam)
          (IntermediateField.subset_adjoin QbarP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  -- 5. Shear `toAlgClosure g` to `G := shearBiv lam (toAlgClosure g)` and bound `finrank QbarP(u) QbarFunP ≤ g.totalDegree`.
  let G : MvPolynomial (Fin 2) QbarP := shearBiv lam (toAlgClosure g)
  have hG_ne : G ≠ 0 := by
    intro h0
    have hto0 : toAlgClosure g = 0 := shearBiv_injective lam (by rw [map_zero]; exact h0)
    exact hg.ne_zero hto0
  have hG_tot : G.totalDegree ≤ g.totalDegree := by
    refine le_trans (totalDegree_shearBiv_le lam (toAlgClosure g)) ?_
    unfold toAlgClosure
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have he' : e ∈ g.support := MvPolynomial.support_map_subset _ _ he
    exact MvPolynomial.le_totalDegree he'
  have hG_on : MvPolynomial.aeval ![u, y] G = 0 := by
    have hcomp : (MvPolynomial.aeval ![u, y]).comp (shearBiv lam) =
        MvPolynomial.aeval ![x, y] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp [shearBiv, hu_eq]
      · simp [shearBiv]
    change ((MvPolynomial.aeval ![u, y]).comp (shearBiv lam)) (toAlgClosure g) = 0
    rw [hcomp]
    exact hon
  set Ku := IntermediateField.adjoin QbarP ({u} : Set QbarFunP)
  let u_Ku : Ku := ⟨u, IntermediateField.subset_adjoin QbarP {u} (Set.mem_singleton u)⟩
  let P_Y : Polynomial Ku := MvPolynomial.aeval ![Polynomial.C u_Ku, Polynomial.X] G
  have hPY_deg : P_Y.natDegree ≤ g.totalDegree := by
    have hsum : P_Y = ∑ e ∈ G.support,
        Polynomial.C (algebraMap QbarP Ku (G.coeff e) * u_Ku ^ e 0) * Polynomial.X ^ e 1 := by
      unfold P_Y
      conv_lhs => rw [MvPolynomial.as_sum G]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [IsScalarTower.algebraMap_apply QbarP Ku (Polynomial Ku), Polynomial.algebraMap_eq,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
    rw [hsum]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_
    have he1 : e 1 ≤ e.sum (fun _ n => n) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    exact le_trans he1 (le_trans (MvPolynomial.le_totalDegree he) hG_tot)
  have hPY_ne : P_Y ≠ 0 := by
    intro h0
    -- Every `Y`-degree slice of `G` vanishes at the transcendental element `u`, hence is `0`.
    have hcoeff_all : ∀ j : ℕ, ∀ e ∈ G.support, e 1 = j → G.coeff e = 0 := by
      intro j
      -- Compute `P_Y.coeff j = ∑_{e ∈ G.support, e 1 = j} G.coeff e * u^(e 0) = 0`.
      let qj : Polynomial QbarP :=
        ∑ e ∈ G.support.filter (fun e => e 1 = j), Polynomial.monomial (e 0) (G.coeff e)
      have hqj_aeval : Polynomial.aeval u qj = 0 := by
        have hsum : P_Y = ∑ e ∈ G.support,
            Polynomial.C (algebraMap QbarP Ku (G.coeff e) * u_Ku ^ e 0) * Polynomial.X ^ e 1 := by
          unfold P_Y
          conv_lhs => rw [MvPolynomial.as_sum G]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [IsScalarTower.algebraMap_apply QbarP Ku (Polynomial Ku), Polynomial.algebraMap_eq,
            ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
        have hcj : P_Y.coeff j = 0 := by rw [h0, Polynomial.coeff_zero]
        rw [hsum, Polynomial.finsetSum_coeff] at hcj
        have hval' : (∑ e ∈ G.support,
            (if j = e 1 then algebraMap QbarP QbarFunP (G.coeff e) * u ^ e 0 else 0)) = 0 := by
          have hsub : ((∑ e ∈ G.support,
              (Polynomial.C (algebraMap QbarP Ku (G.coeff e) * u_Ku ^ e 0) *
                Polynomial.X ^ e 1).coeff j : Ku) : QbarFunP) = 0 :=
            congrArg Subtype.val hcj
          rw [AddSubmonoidClass.coe_finsetSum] at hsub
          convert hsub using 1
          apply Finset.sum_congr rfl
          intro e _
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs <;> rfl
        have hqj_eq : Polynomial.aeval u qj =
            ∑ e ∈ G.support,
              (if j = e 1 then algebraMap QbarP QbarFunP (G.coeff e) * u ^ e 0 else 0) := by
          unfold qj
          rw [map_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ ?_
          · ext e; simp [eq_comm]
          · intro e _
            rw [Polynomial.aeval_monomial]
        rw [hqj_eq, hval']
      have hqj0 : qj = 0 := by
        by_contra hne
        exact hu_tr ⟨qj, hne, hqj_aeval⟩
      intro e he he1
      have hcoeff_qj : qj.coeff (e 0) = G.coeff e := by
        unfold qj
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
        · simp
        · intro e' he' hne
          rw [Polynomial.coeff_monomial]
          rw [ite_eq_right]
          intro he0
          apply hne
          ext i
          fin_cases i
          · exact he0
          · exact (Finset.mem_filter.mp he').2.trans he1.symm
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨he, he1⟩) hnot
      rw [← hcoeff_qj, hqj0, Polynomial.coeff_zero]
    apply hG_ne
    ext e
    by_cases he : e ∈ G.support
    · exact hcoeff_all (e 1) e he rfl
    · exact MvPolynomial.notMem_support_iff.mp he
  have hPY_eval : Polynomial.aeval y P_Y = 0 := by
    have hcomp : (Polynomial.aeval y).toRingHom.comp
        (MvPolynomial.aeval ![Polynomial.C u_Ku, Polynomial.X] :
          MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Ku).toRingHom =
        (MvPolynomial.aeval ![u, y] : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [u_Ku]
    have h1 : Polynomial.aeval y P_Y =
        ((Polynomial.aeval y).toRingHom.comp
          (MvPolynomial.aeval ![Polynomial.C u_Ku, Polynomial.X] :
            MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Ku).toRingHom) G := rfl
    rw [h1, hcomp]
    exact hG_on
  have hy_alg : IsAlgebraic Ku y := ⟨P_Y, hPY_ne, hPY_eval⟩
  have hy_int : IsIntegral Ku y := hy_alg.isIntegral
  have hKuy_eq_top : IntermediateField.adjoin Ku ({y} : Set QbarFunP) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin QbarP ({u, y} : Set QbarFunP) := by
      rw [hadj_uy]; trivial
    have hle : IntermediateField.adjoin QbarP ({u, y} : Set QbarFunP) ≤
        (IntermediateField.adjoin Ku ({y} : Set QbarFunP)).restrictScalars QbarP := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | rfl
      · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin Ku ({y} : Set QbarFunP)) u_Ku
      · exact IntermediateField.subset_adjoin Ku ({y} : Set QbarFunP) (Set.mem_singleton y)
    exact hle hz
  have hfin_adjoin : Module.Finite Ku (IntermediateField.adjoin Ku ({y} : Set QbarFunP)) :=
    IntermediateField.adjoin.finiteDimensional hy_int
  have hfin_top : Module.Finite Ku QbarFunP := by
    have e := (IntermediateField.topEquiv (F := Ku) (E := QbarFunP)).toLinearEquiv
    rw [← hKuy_eq_top] at e
    exact Module.Finite.equiv e
  have hfinrank_le : Module.finrank Ku QbarFunP ≤ g.totalDegree := by
    have e := (IntermediateField.topEquiv (F := Ku) (E := QbarFunP)).toLinearEquiv
    rw [← hKuy_eq_top] at e
    rw [← LinearEquiv.finrank_eq e, IntermediateField.adjoin.finrank hy_int]
    exact le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd Ku y hPY_eval) hPY_ne) hPY_deg
  have hm_le_finrank := max_natDegree_le_finrank_of_isCoprime hC_ne hcop hu_tr
  rw [hmax_eq] at hm_le_finrank
  exact le_trans hm_le_finrank hfinrank_le

/-! ### 2. Homogenization Partial Derivatives, Euler's Identity, and Chain Rule -/

/-- `pderiv 0 (homogBiv g d)` equals `homogBiv (pderiv 0 g) (d - 1)` whenever `1 ≤ d` and
`g.totalDegree ≤ d`. -/
lemma pderiv_zero_homogBiv {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree ≤ d) :
    MvPolynomial.pderiv 0 (homogBiv g d) = homogBiv (MvPolynomial.pderiv 0 g) (d - 1) := by
  ext e
  unfold homogBiv
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e 0 + e 1 + e 2 = d - 1
  · -- Only `a = monomialExp2 (e 0 + 1) (e 1)` can contribute on the LHS,
    -- and only `b = monomialExp2 (e 0) (e 1)` on the RHS.
    let a : Fin 2 →₀ ℕ := monomialExp2 (e 0 + 1) (e 1)
    let b : Fin 2 →₀ ℕ := monomialExp2 (e 0) (e 1)
    have ha0 : a 0 = e 0 + 1 := by simp [a, monomialExp2]
    have ha1 : a 1 = e 1 := by simp [a, monomialExp2]
    have hb0 : b 0 = e 0 := by simp [b, monomialExp2]
    have hb1 : b 1 = e 1 := by simp [b, monomialExp2]
    have hLHS :
        (∑ x ∈ g.support,
          if monomialExp3 (x 0) (x 1) (d - (x 0 + x 1)) = e + Finsupp.single 0 1
          then g.coeff x else 0) = g.coeff a := by
      by_cases ha_mem : a ∈ g.support
      · rw [Finset.sum_eq_single a]
        · have htot_a : a 0 + a 1 ≤ d := by
            have := MvPolynomial.le_totalDegree ha_mem
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
            omega
          have hmeq : monomialExp3 (a 0) (a 1) (d - (a 0 + a 1)) = e + Finsupp.single 0 1 := by
            ext i; fin_cases i
            · simp [monomialExp3, ha0]
            · simp [monomialExp3, ha1]
            · simp [monomialExp3, ha0, ha1]; omega
          rw [ite_eq_left hmeq]
        · intro x hx hne
          rw [ite_eq_right]
          intro hmeq
          apply hne
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = a 0; simp [monomialExp3] at h0; rw [ha0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = a 1; simp [monomialExp3] at h1; rw [ha1]; exact h1
        · intro hnot; exact absurd ha_mem hnot
      · rw [MvPolynomial.notMem_support_iff.mp ha_mem]
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right]
        intro hmeq
        apply ha_mem
        have hxa : x = a := by
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = a 0; simp [monomialExp3] at h0; rw [ha0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = a 1; simp [monomialExp3] at h1; rw [ha1]; exact h1
        rwa [← hxa]
    have hRHS :
        (∑ x ∈ (MvPolynomial.pderiv 0 g).support,
          if monomialExp3 (x 0) (x 1) (d - 1 - (x 0 + x 1)) = e
          then (MvPolynomial.pderiv 0 g).coeff x else 0) = (MvPolynomial.pderiv 0 g).coeff b := by
      by_cases hb_mem : b ∈ (MvPolynomial.pderiv 0 g).support
      · rw [Finset.sum_eq_single b]
        · have hmeq : monomialExp3 (b 0) (b 1) (d - 1 - (b 0 + b 1)) = e := by
            ext i; fin_cases i
            · simp [monomialExp3, hb0]
            · simp [monomialExp3, hb1]
            · simp [monomialExp3, hb0, hb1]; omega
          rw [ite_eq_left hmeq]
        · intro x hx hne
          rw [ite_eq_right]
          intro hmeq
          apply hne
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = b 0; simp [monomialExp3] at h0; rw [hb0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = b 1; simp [monomialExp3] at h1; rw [hb1]; exact h1
        · intro hnot; exact absurd hb_mem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hb_mem]
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right]
        intro hmeq
        apply hb_mem
        have hxb : x = b := by
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = b 0; simp [monomialExp3] at h0; rw [hb0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = b 1; simp [monomialExp3] at h1; rw [hb1]; exact h1
        rwa [← hxb]
    rw [hLHS, hRHS, MvPolynomial.coeff_pderiv]
    have hab : b + Finsupp.single 0 1 = a := by
      ext i; fin_cases i <;> simp [a, b, monomialExp2]
    rw [hab, hb0]
  · -- Neither side can match any term when `e 0 + e 1 + e 2 ≠ d - 1`.
    have hL : (∑ x ∈ g.support,
        if monomialExp3 (x 0) (x 1) (d - (x 0 + x 1)) = e + Finsupp.single 0 1
        then g.coeff x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [ite_eq_right]
      intro hmeq
      have htot_x : x 0 + x 1 ≤ d := by
        have := MvPolynomial.le_totalDegree hx
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        omega
      have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
      have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
      have h2 := congrFun (congrArg DFunLike.coe hmeq) 2
      simp [monomialExp3] at h0 h1 h2
      omega
    have hR : (∑ x ∈ (MvPolynomial.pderiv 0 g).support,
        if monomialExp3 (x 0) (x 1) (d - 1 - (x 0 + x 1)) = e
        then (MvPolynomial.pderiv 0 g).coeff x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [ite_eq_right]
      intro hmeq
      have hcoeff_ne : (MvPolynomial.pderiv 0 g).coeff x ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hx
      rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
      have hx1_mem : x + Finsupp.single 0 1 ∈ g.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0; rw [h0, zero_mul] at hcoeff_ne; exact hcoeff_ne rfl
      have htot_x : x 0 + x 1 ≤ d - 1 := by
        have := MvPolynomial.le_totalDegree hx1_mem
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        simp at this
        omega
      have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
      have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
      have h2 := congrFun (congrArg DFunLike.coe hmeq) 2
      simp [monomialExp3] at h0 h1 h2
      omega
    rw [hL, hR, zero_mul]

/-- `pderiv 1 (homogBiv g d)` equals `homogBiv (pderiv 1 g) (d - 1)` whenever `g.totalDegree ≤ d`. -/
lemma pderiv_one_homogBiv {g : IntBivPoly} {d : ℕ} (hd : g.totalDegree ≤ d) :
    MvPolynomial.pderiv 1 (homogBiv g d) = homogBiv (MvPolynomial.pderiv 1 g) (d - 1) := by
  ext e
  unfold homogBiv
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases he : e 0 + e 1 + e 2 = d - 1
  · let a : Fin 2 →₀ ℕ := monomialExp2 (e 0) (e 1 + 1)
    let b : Fin 2 →₀ ℕ := monomialExp2 (e 0) (e 1)
    have ha0 : a 0 = e 0 := by simp [a, monomialExp2]
    have ha1 : a 1 = e 1 + 1 := by simp [a, monomialExp2]
    have hb0 : b 0 = e 0 := by simp [b, monomialExp2]
    have hb1 : b 1 = e 1 := by simp [b, monomialExp2]
    have hLHS :
        (∑ x ∈ g.support,
          if monomialExp3 (x 0) (x 1) (d - (x 0 + x 1)) = e + Finsupp.single 1 1
          then g.coeff x else 0) = g.coeff a := by
      by_cases ha_mem : a ∈ g.support
      · rw [Finset.sum_eq_single a]
        · have htot_a : a 0 + a 1 ≤ d := by
            have := MvPolynomial.le_totalDegree ha_mem
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
            omega
          have hmeq : monomialExp3 (a 0) (a 1) (d - (a 0 + a 1)) = e + Finsupp.single 1 1 := by
            ext i; fin_cases i
            · simp [monomialExp3, ha0]
            · simp [monomialExp3, ha1]
            · simp [monomialExp3, ha0, ha1]; omega
          rw [ite_eq_left hmeq]
        · intro x hx hne
          rw [ite_eq_right]
          intro hmeq
          apply hne
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = a 0; simp [monomialExp3] at h0; rw [ha0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = a 1; simp [monomialExp3] at h1; rw [ha1]; exact h1
        · intro hnot; exact absurd ha_mem hnot
      · rw [MvPolynomial.notMem_support_iff.mp ha_mem]
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right]
        intro hmeq
        apply ha_mem
        have hxa : x = a := by
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = a 0; simp [monomialExp3] at h0; rw [ha0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = a 1; simp [monomialExp3] at h1; rw [ha1]; exact h1
        rwa [← hxa]
    have hRHS :
        (∑ x ∈ (MvPolynomial.pderiv 1 g).support,
          if monomialExp3 (x 0) (x 1) (d - 1 - (x 0 + x 1)) = e
          then (MvPolynomial.pderiv 1 g).coeff x else 0) = (MvPolynomial.pderiv 1 g).coeff b := by
      by_cases hb_mem : b ∈ (MvPolynomial.pderiv 1 g).support
      · rw [Finset.sum_eq_single b]
        · have hmeq : monomialExp3 (b 0) (b 1) (d - 1 - (b 0 + b 1)) = e := by
            ext i; fin_cases i
            · simp [monomialExp3, hb0]
            · simp [monomialExp3, hb1]
            · simp [monomialExp3, hb0, hb1]; omega
          rw [ite_eq_left hmeq]
        · intro x hx hne
          rw [ite_eq_right]
          intro hmeq
          apply hne
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = b 0; simp [monomialExp3] at h0; rw [hb0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = b 1; simp [monomialExp3] at h1; rw [hb1]; exact h1
        · intro hnot; exact absurd hb_mem hnot
      · rw [MvPolynomial.notMem_support_iff.mp hb_mem]
        apply Finset.sum_eq_zero
        intro x hx
        rw [ite_eq_right]
        intro hmeq
        apply hb_mem
        have hxb : x = b := by
          ext i; fin_cases i
          · have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
            change x 0 = b 0; simp [monomialExp3] at h0; rw [hb0]; exact h0
          · have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
            change x 1 = b 1; simp [monomialExp3] at h1; rw [hb1]; exact h1
        rwa [← hxb]
    rw [hLHS, hRHS, MvPolynomial.coeff_pderiv]
    have hab : b + Finsupp.single 1 1 = a := by
      ext i; fin_cases i <;> simp [a, b, monomialExp2]
    rw [hab, hb1]
  · have hL : (∑ x ∈ g.support,
        if monomialExp3 (x 0) (x 1) (d - (x 0 + x 1)) = e + Finsupp.single 1 1
        then g.coeff x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [ite_eq_right]
      intro hmeq
      have htot_x : x 0 + x 1 ≤ d := by
        have := MvPolynomial.le_totalDegree hx
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        omega
      have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
      have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
      have h2 := congrFun (congrArg DFunLike.coe hmeq) 2
      simp [monomialExp3] at h0 h1 h2
      omega
    have hR : (∑ x ∈ (MvPolynomial.pderiv 1 g).support,
        if monomialExp3 (x 0) (x 1) (d - 1 - (x 0 + x 1)) = e
        then (MvPolynomial.pderiv 1 g).coeff x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [ite_eq_right]
      intro hmeq
      have hcoeff_ne : (MvPolynomial.pderiv 1 g).coeff x ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hx
      rw [MvPolynomial.coeff_pderiv] at hcoeff_ne
      have hx1_mem : x + Finsupp.single 1 1 ∈ g.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0; rw [h0, zero_mul] at hcoeff_ne; exact hcoeff_ne rfl
      have htot_x : x 0 + x 1 ≤ d - 1 := by
        have := MvPolynomial.le_totalDegree hx1_mem
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
        simp at this
        omega
      have h0 := congrFun (congrArg DFunLike.coe hmeq) 0
      have h1 := congrFun (congrArg DFunLike.coe hmeq) 1
      have h2 := congrFun (congrArg DFunLike.coe hmeq) 2
      simp [monomialExp3] at h0 h1 h2
      omega
    rw [hL, hR, zero_mul]

/-- Evaluating `(homogBiv h r).map (Int.castRingHom QbarP)` at `![a, b, c]` with `c ≠ 0` equals
`c ^ r * eval ![a / c, b / c] (toAlgClosure h)` whenever `h.totalDegree ≤ r`. -/
lemma eval_homogBiv_map_eq {K : Type*} [Field K] [CharZero K]
    (h : IntBivPoly) {r : ℕ} (hr : h.totalDegree ≤ r) (a b c : K) (hc : c ≠ 0) :
    MvPolynomial.eval ![a, b, c] ((homogBiv h r).map (Int.castRingHom K)) =
      c ^ r * MvPolynomial.eval ![a / c, b / c] (h.map (Int.castRingHom K)) := by
  unfold homogBiv
  rw [map_sum, map_sum, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  have hm0 : (monomialExp3 (e 0) (e 1) (r - (e 0 + e 1))) 0 = e 0 := by simp [monomialExp3]
  have hm1 : (monomialExp3 (e 0) (e 1) (r - (e 0 + e 1))) 1 = e 1 := by simp [monomialExp3]
  have hm2 : (monomialExp3 (e 0) (e 1) (r - (e 0 + e 1))) 2 = r - (e 0 + e 1) := by simp [monomialExp3]
  rw [hm0, hm1, hm2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have htot : e 0 + e 1 ≤ r := by
    have := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
    omega
  rw [div_pow, div_pow]
  have hc0 : c ^ e 0 ≠ 0 := pow_ne_zero _ hc
  have hc1 : c ^ e 1 ≠ 0 := pow_ne_zero _ hc
  have hpow : c ^ r = c ^ (r - (e 0 + e 1)) * c ^ e 0 * c ^ e 1 := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [hpow]
  field_simp [hc0, hc1]

/-- **Euler's Homogeneous Function Identity** for ternary polynomials over `ℚ̄`. -/
lemma euler_identity_tern {F : MvPolynomial (Fin 3) QbarP} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    MvPolynomial.X 0 * MvPolynomial.pderiv 0 F +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 F +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 F =
      MvPolynomial.C (d : QbarP) * F := by
  ext e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
  have hterm : ∀ i : Fin 3,
      (MvPolynomial.X i * MvPolynomial.pderiv i F).coeff e = (e i : QbarP) * F.coeff e := by
    intro i
    by_cases hei : e i = 0
    · rw [hei, Nat.cast_zero, zero_mul]
      rw [MvPolynomial.coeff_X_mul']
      simp [hei]
    · have hge : 1 ≤ e i := Nat.pos_of_ne_zero hei
      have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.mpr hge
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hcond
      · rw [MvPolynomial.coeff_pderiv]
        have hsub : e - Finsupp.single i 1 + Finsupp.single i 1 = e := tsub_add_cancel_of_le hle
        have hval : (e - Finsupp.single i (1 : ℕ)) i + 1 = e i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hval' : (((e - Finsupp.single i (1 : ℕ)) i : QbarP) + 1) = (e i : QbarP) := by exact_mod_cast hval
        rw [hsub, hval', mul_comm]
      · exfalso; exact hcond (Finsupp.mem_support_iff.mpr hei)
  rw [hterm 0, hterm 1, hterm 2]
  by_cases hcoeff : F.coeff e = 0
  · simp [hcoeff]
  · have hsum_deg : e 0 + e 1 + e 2 = d := by
      exact fin3_sum_of_degree (hF hcoeff)
    calc
      (e 0 : QbarP) * F.coeff e + (e 1 : QbarP) * F.coeff e + (e 2 : QbarP) * F.coeff e
          = ((e 0 + e 1 + e 2 : ℕ) : QbarP) * F.coeff e := by push_cast; ring
      _ = (d : QbarP) * F.coeff e := by rw [hsum_deg]

/-- **Chain Rule** for substituting univariate polynomials `A, B, C ∈ ℚ̄[t]` into a ternary
polynomial `F ∈ ℚ̄[X₀, X₁, X₂]`. -/
lemma derivative_aeval_tern (F : MvPolynomial (Fin 3) QbarP) (A B C : Polynomial QbarP) :
    Polynomial.derivative (MvPolynomial.aeval ![A, B, C] F) =
      A.derivative * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F) +
      B.derivative * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F) +
      C.derivative * MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [Polynomial.derivative_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp,
      Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
    fin_cases i <;> simp <;> ring

/-- For a homogeneous ternary polynomial `H` of degree `r` and `A, B, C ∈ ℚ̄[t]` of degree `≤ m`,
`(aeval ![A, B, C] H).coeff (r * m) = eval ![A.coeff m, B.coeff m, C.coeff m] H`. -/
lemma coeff_mul_aeval_homog {H : MvPolynomial (Fin 3) QbarP} {r m : ℕ}
    (hH : H.IsHomogeneous r) {A B C : Polynomial QbarP}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) (hC : C.natDegree ≤ m) :
    (MvPolynomial.aeval ![A, B, C] H).coeff (r * m) =
      MvPolynomial.eval ![A.coeff m, B.coeff m, C.coeff m] H := by
  have hpow_deg : ∀ (P : Polynomial QbarP) (k : ℕ), P.natDegree ≤ m → (P ^ k).natDegree ≤ k * m := by
    intro P k hP
    exact le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hP)
  have hpow_coeff : ∀ (P : Polynomial QbarP) (k : ℕ), P.natDegree ≤ m →
      (P ^ k).coeff (k * m) = (P.coeff m) ^ k := by
    intro P k hP
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, show (k + 1) * m = k * m + m by ring]
      rw [coeff_mul_add_of_natDegree_le (hpow_deg P k hP) hP, ih]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e he
  have hdeg_e : e 0 + e 1 + e 2 = r := by
    exact fin3_sum_of_degree (hH (MvPolynomial.mem_support_iff.mp he))
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  rw [show r * m = (e 0 * m + e 1 * m) + e 2 * m by rw [← hdeg_e]; ring]
  have hAB_deg : (A ^ e 0 * B ^ e 1).natDegree ≤ e 0 * m + e 1 * m :=
    le_trans Polynomial.natDegree_mul_le (Nat.add_le_add (hpow_deg A _ hA) (hpow_deg B _ hB))
  rw [coeff_mul_add_of_natDegree_le hAB_deg (hpow_deg C _ hC),
    coeff_mul_add_of_natDegree_le (hpow_deg A _ hA) (hpow_deg B _ hB),
    hpow_coeff A _ hA, hpow_coeff B _ hB, hpow_coeff C _ hC]

/-- Degree bound for evaluating a homogeneous ternary polynomial `H` of degree `r` at
`A, B, C ∈ ℚ̄[t]` of degree `≤ m`. -/
lemma natDegree_aeval_homog_le' {H : MvPolynomial (Fin 3) QbarP} {r m : ℕ}
    (hH : H.IsHomogeneous r) {A B C : Polynomial QbarP}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) (hC : C.natDegree ≤ m) :
    (MvPolynomial.aeval ![A, B, C] H).natDegree ≤ r * m := by
  conv_lhs => rw [MvPolynomial.as_sum H]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  have hdeg_e : e 0 + e 1 + e 2 = r := by
    exact fin3_sum_of_degree (hH (MvPolynomial.mem_support_iff.mp he))
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Polynomial.algebraMap_eq]
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le
    (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hC))) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hA))
    (le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left _ hB))) le_rfl) ?_
  rw [← hdeg_e]; nlinarith

/-! ### 3. Wronskian Degree Bound and Nonzeroness -/

/-- The Wronskian `P * Q' - Q * P'` of two polynomials of degree `≤ m` (`1 ≤ m`) has degree
`≤ 2 * m - 2`, because the `t ^ (2 * m - 1)` coefficients cancel identically. -/
lemma natDegree_wronskian_le {P Q : Polynomial QbarP} {m : ℕ} (hm : 1 ≤ m)
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m) :
    (P * Q.derivative - Q * P.derivative).natDegree ≤ 2 * m - 2 := by
  have hP'_deg : P.derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le _) (Nat.sub_le_sub_right hP 1)
  have hQ'_deg : Q.derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le _) (Nat.sub_le_sub_right hQ 1)
  have hPQ'_deg : (P * Q.derivative).natDegree ≤ 2 * m - 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  have hQP'_deg : (Q * P.derivative).natDegree ≤ 2 * m - 1 := by
    refine le_trans Polynomial.natDegree_mul_le ?_
    omega
  have hdiff_deg : (P * Q.derivative - Q * P.derivative).natDegree ≤ 2 * m - 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPQ'_deg hQP'_deg)
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_cases hkeq : k = 2 * m - 1
  · subst hkeq
    rw [Polynomial.coeff_sub]
    have hsplit : 2 * m - 1 = m + (m - 1) := by omega
    rw [hsplit, coeff_mul_add_of_natDegree_le hP hQ'_deg,
      coeff_mul_add_of_natDegree_le hQ hP'_deg,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1]
    ring
  · have hgt : 2 * m - 1 < k := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdiff_deg hgt)

/-- If `A / C ∈ RatFunc ℚ̄` is transcendental over `ℚ̄` with `C ≠ 0`, then `C * A' - A * C' ≠ 0`. -/
lemma wronskian_ne_zero_of_transcendental
    {A C : Polynomial QbarP} (hC : C ≠ 0)
    (htr : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C)) :
    C * A.derivative - A * C.derivative ≠ 0 := by
  classical
  intro h0
  have heq : C * A.derivative = A * C.derivative := sub_eq_zero.mp h0
  set g := EuclideanDomain.gcd A C
  have hg_ne : g ≠ 0 := fun h => hC (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right A C))
  obtain ⟨p, hp⟩ := EuclideanDomain.gcd_dvd_left A C
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right A C
  have hq_ne : q ≠ 0 := fun h => hC (by rw [hq, h, mul_zero])
  -- Show `q * p' = p * q'` by substituting `A = g * p, C = g * q` and cancelling `g ^ 2`.
  have hpq' : q * p.derivative = p * q.derivative := by
    have h1 : (g * q) * (g * p).derivative = (g * p) * (g * q).derivative := by
      rw [← hp, ← hq]; exact heq
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at h1
    have h2 : g * g * (q * p.derivative - p * q.derivative) = 0 := by linear_combination h1
    have h3 : q * p.derivative - p * q.derivative = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero hg_ne hg_ne)
    exact sub_eq_zero.mp h3
  -- Show `IsCoprime p q`.
  have hcop : IsCoprime p q := by
    obtain ⟨u, v, huv⟩ : ∃ u v, u * A + v * C = g :=
      ⟨EuclideanDomain.gcdA A C, EuclideanDomain.gcdB A C, by
        have := EuclideanDomain.gcd_eq_gcd_ab A C; linear_combination -this⟩
    refine ⟨u, v, ?_⟩
    have h1 : g * (u * p + v * q) = g * 1 := by
      calc g * (u * p + v * q) = u * (g * p) + v * (g * q) := by ring
        _ = u * A + v * C := by rw [← hp, ← hq]
        _ = g := huv
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg_ne h1
  -- Since `IsCoprime p q`, `q ∣ q'` and `p ∣ p'`, hence `p' = 0` and `q' = 0`.
  have hq_dvd : q ∣ q.derivative := hcop.symm.dvd_of_dvd_mul_left ⟨p.derivative, hpq'.symm⟩
  have hp_dvd : p ∣ p.derivative := hcop.dvd_of_dvd_mul_left ⟨q.derivative, hpq'⟩
  have hq'_zero : q.derivative = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hq_dvd hne
    have hlt := Polynomial.natDegree_derivative_lt (fun h0 => hne (Polynomial.derivative_eq_zero.mpr h0))
    omega
  have hp'_zero : p.derivative = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hp_dvd hne
    have hlt := Polynomial.natDegree_derivative_lt (fun h0 => hne (Polynomial.derivative_eq_zero.mpr h0))
    omega
  have hq_deg : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'_zero
  have hp_deg : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hp'_zero
  -- Then `A / C = p / q ∈ QbarP`, contradicting `Transcendental QbarP (A / C)`.
  have hdiv : algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C =
      algebraMap QbarP QbarFunP (p.coeff 0 / q.coeff 0) := by
    have hg_rf : algebraMap (Polynomial QbarP) QbarFunP g ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hg_ne
    have hA_eq : A = g * p := hp
    have hC_eq : C = g * q := hq
    rw [hA_eq, hC_eq, map_mul, map_mul, mul_div_mul_left _ _ hg_rf]
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    rw [alg_C, alg_C, map_div₀]
  rw [hdiv] at htr
  exact htr (isAlgebraic_algebraMap _)

/-! ### 4. Wronskian Conductor Divisor Theorem -/

/-- **Wronskian Conductor Divisor Theorem**:
Given an absolutely irreducible curve `g ∈ ℤ[X, Y]` of total degree `d` (`1 ≤ d`), a polynomial
parametrization `(A, B, C)` of degree `≤ m` (`1 ≤ m`) with `F(A, B, C) = 0` (where
`F = (homogBiv g d).map (Int.castRingHom ℚ̄)`), `A / C` transcendental over `ℚ̄`, and a nonsingular
image at `t = ∞` (`(∂_X F)(A_m, B_m, C_m) ≠ 0`), there exists a nonzero conductor polynomial
`D_adj ∈ ℚ̄[t]` such that:
1. `D_adj ∣ (∂_i F)(A, B, C)` for all `i : Fin 3`,
2. `(d - 1) * m ≤ D_adj.natDegree + (2 * m - 2)`, and
3. `D_adj.eval t₀ ≠ 0` for every finite `t₀ ∈ ℚ̄` with `C.eval t₀ ≠ 0` mapping to a nonsingular
   integer zero `(x₀, y₀)` of `g`. -/
theorem exists_conductor_divisor_of_param
    {g : IntBivPoly} {d m : ℕ}
    (hd : g.totalDegree = d) (hd_pos : 1 ≤ d) (hm : 1 ≤ m)
    {A B C : Polynomial QbarP}
    (hA_deg : A.natDegree ≤ m) (hB_deg : B.natDegree ≤ m) (hC_deg : C.natDegree ≤ m)
    (hC_ne : C ≠ 0)
    (htr : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0)
    (hinf_dX : MvPolynomial.eval ![A.coeff m, B.coeff m, C.coeff m]
      (MvPolynomial.pderiv 0 ((homogBiv g d).map (Int.castRingHom QbarP))) ≠ 0) :
    let F : MvPolynomial (Fin 3) QbarP := (homogBiv g d).map (Int.castRingHom QbarP)
    ∃ D_adj : Polynomial QbarP,
      D_adj ≠ 0 ∧
      (∀ i : Fin 3, D_adj ∣ MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F)) ∧
      (d - 1) * m ≤ D_adj.natDegree + (2 * m - 2) ∧
      (∀ (t₀ : QbarP) (x₀ y₀ : ℤ),
        IsNonsingularIntZero g x₀ y₀ →
        C.eval t₀ ≠ 0 →
        A.eval t₀ / C.eval t₀ = (x₀ : QbarP) →
        B.eval t₀ / C.eval t₀ = (y₀ : QbarP) →
        D_adj.eval t₀ ≠ 0) := by
  classical
  intro F
  have hF_hom : F.IsHomogeneous d := (isHomogeneous_homogBiv hd.le).map (Int.castRingHom QbarP)
  -- 1. Prove `aeval ![A, B, C] F = 0` in `Polynomial QbarP`.
  have hF_zero : MvPolynomial.aeval ![A, B, C] F = 0 := by
    apply RatFunc.algebraMap_injective QbarP
    rw [map_zero]
    have hcomp : (algebraMap (Polynomial QbarP) QbarFunP).comp
        (MvPolynomial.aeval ![A, B, C] :
          MvPolynomial (Fin 3) QbarP →ₐ[QbarP] Polynomial QbarP).toRingHom =
        (MvPolynomial.aeval ![algebraMap (Polynomial QbarP) QbarFunP A,
          algebraMap (Polynomial QbarP) QbarFunP B,
          algebraMap (Polynomial QbarP) QbarFunP C] :
          MvPolynomial (Fin 3) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP]
      · intro i; fin_cases i <;> simp
    have h1 : algebraMap (Polynomial QbarP) QbarFunP (MvPolynomial.aeval ![A, B, C] F) =
        MvPolynomial.eval ![algebraMap (Polynomial QbarP) QbarFunP A,
          algebraMap (Polynomial QbarP) QbarFunP B,
          algebraMap (Polynomial QbarP) QbarFunP C]
          ((homogBiv g d).map (Int.castRingHom QbarFunP)) := by
      have h2 := RingHom.congr_fun hcomp F
      change algebraMap (Polynomial QbarP) QbarFunP (MvPolynomial.aeval ![A, B, C] F) =
        MvPolynomial.aeval ![algebraMap (Polynomial QbarP) QbarFunP A,
          algebraMap (Polynomial QbarP) QbarFunP B,
          algebraMap (Polynomial QbarP) QbarFunP C] F at h2
      rw [h2]
      unfold F
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval_map]
      congr 1
      ext n
      simp
    rw [h1]
    have hC_rf : algebraMap (Polynomial QbarP) QbarFunP C ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC_ne
    rw [eval_homogBiv_map_eq g hd.le _ _ _ hC_rf]
    have hg_rf : MvPolynomial.eval
        ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
        (g.map (Int.castRingHom QbarFunP)) = 0 := by
      convert hon using 1
      unfold toAlgClosure
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval_map]
      congr 1
      ext n
      simp
    rw [hg_rf, mul_zero]
  -- 2. Define `F₀, F₁, F₂` and the Wronskians `W₀, W₁, W₂`.
  let F₀ : Polynomial QbarP := MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 0 F)
  let F₁ : Polynomial QbarP := MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 1 F)
  let F₂ : Polynomial QbarP := MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv 2 F)
  let W₀ : Polynomial QbarP := B * C.derivative - C * B.derivative
  let W₁ : Polynomial QbarP := C * A.derivative - A * C.derivative
  let W₂ : Polynomial QbarP := A * B.derivative - B * A.derivative
  -- Euler identity evaluated at `(A, B, C)`.
  have hEuler : A * F₀ + B * F₁ + C * F₂ = 0 := by
    have h := congrArg (MvPolynomial.aeval ![A, B, C]) (euler_identity_tern hF_hom)
    simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hF_zero, mul_zero] at h
    exact h
  -- Chain rule evaluated at `(A, B, C)`.
  have hChain : A.derivative * F₀ + B.derivative * F₁ + C.derivative * F₂ = 0 := by
    have h := derivative_aeval_tern F A B C
    rw [hF_zero, Polynomial.derivative_zero] at h
    exact h.symm
  -- Cross-product proportionality.
  have hW01 : F₀ * W₁ = F₁ * W₀ := by
    have h : F₀ * W₁ - F₁ * W₀ =
        C * (A.derivative * F₀ + B.derivative * F₁ + C.derivative * F₂) -
        C.derivative * (A * F₀ + B * F₁ + C * F₂) := by dsimp [W₀, W₁]; ring
    rw [hChain, hEuler, mul_zero, mul_zero, sub_self] at h
    exact sub_eq_zero.mp h
  have hW02 : F₀ * W₂ = F₂ * W₀ := by
    have h : F₀ * W₂ - F₂ * W₀ =
        B.derivative * (A * F₀ + B * F₁ + C * F₂) -
        B * (A.derivative * F₀ + B.derivative * F₁ + C.derivative * F₂) := by dsimp [W₀, W₂]; ring
    rw [hChain, hEuler, mul_zero, mul_zero, sub_self] at h
    exact sub_eq_zero.mp h
  -- 3. `F₀.natDegree = (d - 1) * m` and `F₀ ≠ 0`.
  have hp0_hom : (MvPolynomial.pderiv 0 F).IsHomogeneous (d - 1) := by
    have hp := pderiv_zero_homogBiv hd.le
    have hmap : MvPolynomial.pderiv 0 F =
        (homogBiv (MvPolynomial.pderiv 0 g) (d - 1)).map (Int.castRingHom QbarP) := by
      unfold F
      rw [MvPolynomial.pderiv_map, hp]
    rw [hmap]
    have hdeg_p0 : (MvPolynomial.pderiv 0 g).totalDegree ≤ d - 1 := by
      rw [← hd]
      have hle : (MvPolynomial.pderiv 0 g).totalDegree ≤ g.totalDegree - 1 := by
        rw [MvPolynomial.totalDegree]
        rw [Finset.sup_le_iff]
        intro e he
        have hne : (MvPolynomial.pderiv 0 g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_pderiv] at hne
        have he1 : e + Finsupp.single 0 1 ∈ g.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; rw [h0, zero_mul] at hne; exact hne rfl
        have htot := MvPolynomial.le_totalDegree he1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at htot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        simp at htot
        omega
      exact hle
    exact (isHomogeneous_homogBiv hdeg_p0).map (Int.castRingHom QbarP)
  have hF0_coeff : F₀.coeff ((d - 1) * m) ≠ 0 := by
    dsimp [F₀]
    rw [coeff_mul_aeval_homog hp0_hom hA_deg hB_deg hC_deg]
    exact hinf_dX
  have hF0_ne : F₀ ≠ 0 := fun h0 => hF0_coeff (by rw [h0, Polynomial.coeff_zero])
  have hF0_deg : F₀.natDegree = (d - 1) * m := by
    apply le_antisymm
    · exact natDegree_aeval_homog_le' hp0_hom hA_deg hB_deg hC_deg
    · exact Polynomial.le_natDegree_of_ne_zero hF0_coeff
  -- 4. `W₁ ≠ 0`, hence `W₀ ≠ 0`.
  have hW1_ne : W₁ ≠ 0 := wronskian_ne_zero_of_transcendental hC_ne htr
  have hW0_ne : W₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hW01
    exact mul_ne_zero hF0_ne hW1_ne hW01
  -- 5. Define `D_adj = gcd(F₀, gcd(F₁, F₂))` and prove `f₀ ∣ W₀`.
  let G12 : Polynomial QbarP := EuclideanDomain.gcd F₁ F₂
  let D_adj : Polynomial QbarP := EuclideanDomain.gcd F₀ G12
  have hD_dvd0 : D_adj ∣ F₀ := EuclideanDomain.gcd_dvd_left F₀ G12
  have hD_dvd1 : D_adj ∣ F₁ :=
    dvd_trans (EuclideanDomain.gcd_dvd_right F₀ G12) (EuclideanDomain.gcd_dvd_left F₁ F₂)
  have hD_dvd2 : D_adj ∣ F₂ :=
    dvd_trans (EuclideanDomain.gcd_dvd_right F₀ G12) (EuclideanDomain.gcd_dvd_right F₁ F₂)
  have hD_ne : D_adj ≠ 0 := fun h0 => hF0_ne (zero_dvd_iff.mp (h0 ▸ hD_dvd0))
  obtain ⟨f₀, hf₀⟩ := hD_dvd0
  obtain ⟨f₁, hf₁⟩ := hD_dvd1
  obtain ⟨f₂, hf₂⟩ := hD_dvd2
  have hf₀_ne : f₀ ≠ 0 := fun h0 => hF0_ne (by rw [hf₀, h0, mul_zero])
  -- Bézout identity: `a * F₀ + b * F₁ + c * F₂ = D_adj`, so `a * f₀ + b * f₁ + c * f₂ = 1`.
  let a : Polynomial QbarP := EuclideanDomain.gcdA F₀ G12
  let b : Polynomial QbarP := EuclideanDomain.gcdB F₀ G12 * EuclideanDomain.gcdA F₁ F₂
  let c : Polynomial QbarP := EuclideanDomain.gcdB F₀ G12 * EuclideanDomain.gcdB F₁ F₂
  have hbez : a * f₀ + b * f₁ + c * f₂ = 1 := by
    have h1 : D_adj = F₀ * EuclideanDomain.gcdA F₀ G12 + G12 * EuclideanDomain.gcdB F₀ G12 :=
      EuclideanDomain.gcd_eq_gcd_ab F₀ G12
    have h2 : G12 = F₁ * EuclideanDomain.gcdA F₁ F₂ + F₂ * EuclideanDomain.gcdB F₁ F₂ :=
      EuclideanDomain.gcd_eq_gcd_ab F₁ F₂
    have h3 : D_adj * 1 = D_adj * (a * f₀ + b * f₁ + c * f₂) := by
      calc D_adj * 1 = D_adj := mul_one _
        _ = F₀ * a + (F₁ * EuclideanDomain.gcdA F₁ F₂ + F₂ * EuclideanDomain.gcdB F₁ F₂) *
            EuclideanDomain.gcdB F₀ G12 := by rw [← h2]; exact h1
        _ = (D_adj * f₀) * a + (D_adj * f₁) * b + (D_adj * f₂) * c := by
            rw [← hf₀, ← hf₁, ← hf₂]; dsimp [b, c]; ring
        _ = D_adj * (a * f₀ + b * f₁ + c * f₂) := by ring
    exact (mul_left_cancel₀ hD_ne h3).symm
  -- Cancel `D_adj` in `F₀ * W₁ = F₁ * W₀` and `F₀ * W₂ = F₂ * W₀`.
  have hfw01 : f₀ * W₁ = f₁ * W₀ := by
    apply mul_left_cancel₀ hD_ne
    calc D_adj * (f₀ * W₁) = (D_adj * f₀) * W₁ := by ring
      _ = F₀ * W₁ := by rw [← hf₀]
      _ = F₁ * W₀ := hW01
      _ = (D_adj * f₁) * W₀ := by rw [hf₁]
      _ = D_adj * (f₁ * W₀) := by ring
  have hfw02 : f₀ * W₂ = f₂ * W₀ := by
    apply mul_left_cancel₀ hD_ne
    calc D_adj * (f₀ * W₂) = (D_adj * f₀) * W₂ := by ring
      _ = F₀ * W₂ := by rw [← hf₀]
      _ = F₂ * W₀ := hW02
      _ = (D_adj * f₂) * W₀ := by rw [hf₂]
      _ = D_adj * (f₂ * W₀) := by ring
  have hf0_dvd_W0 : f₀ ∣ W₀ := by
    refine ⟨a * W₀ + b * W₁ + c * W₂, ?_⟩
    calc W₀ = 1 * W₀ := (one_mul _).symm
      _ = (a * f₀ + b * f₁ + c * f₂) * W₀ := by rw [hbez]
      _ = a * f₀ * W₀ + b * (f₁ * W₀) + c * (f₂ * W₀) := by ring
      _ = a * f₀ * W₀ + b * (f₀ * W₁) + c * (f₀ * W₂) := by rw [← hfw01, ← hfw02]
      _ = f₀ * (a * W₀ + b * W₁ + c * W₂) := by ring
  have hf0_deg : f₀.natDegree ≤ 2 * m - 2 :=
    le_trans (Polynomial.natDegree_le_of_dvd hf0_dvd_W0 hW0_ne)
      (natDegree_wronskian_le hm hB_deg hC_deg)
  have hD_deg : (d - 1) * m ≤ D_adj.natDegree + (2 * m - 2) := by
    have hmul_deg : F₀.natDegree = D_adj.natDegree + f₀.natDegree := by
      rw [hf₀, Polynomial.natDegree_mul hD_ne hf₀_ne]
    omega
  -- 6. Nonvanishing of `D_adj` at every finite nonsingular point `t₀`.
  refine ⟨D_adj, hD_ne, ?_, hD_deg, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨f₀, hf₀⟩
    · exact ⟨f₁, hf₁⟩
    · exact ⟨f₂, hf₂⟩
  · intro t₀ x₀ y₀ hns hCt₀ hx₀ hy₀ hDt₀
    have hF0_t₀ : F₀.eval t₀ = 0 := by
      rw [hf₀, Polynomial.eval_mul, hDt₀, zero_mul]
    have hF1_t₀ : F₁.eval t₀ = 0 := by
      rw [hf₁, Polynomial.eval_mul, hDt₀, zero_mul]
    have heval_pderiv : ∀ idx : Fin 2,
        (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv idx.castSucc F)).eval t₀ =
          (C.eval t₀) ^ (d - 1) * (evalInt (MvPolynomial.pderiv idx g) x₀ y₀ : QbarP) := by
      intro idx
      have hcomp : (Polynomial.evalRingHom t₀).comp (MvPolynomial.aeval ![A, B, C]).toRingHom =
          (MvPolynomial.eval ![A.eval t₀, B.eval t₀, C.eval t₀]) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      have h1 : (MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv idx.castSucc F)).eval t₀ =
          MvPolynomial.eval ![A.eval t₀, B.eval t₀, C.eval t₀] (MvPolynomial.pderiv idx.castSucc F) :=
        RingHom.congr_fun hcomp (MvPolynomial.pderiv idx.castSucc F)
      rw [h1]
      have hmap : MvPolynomial.pderiv idx.castSucc F =
          (homogBiv (MvPolynomial.pderiv idx g) (d - 1)).map (Int.castRingHom QbarP) := by
        unfold F
        rw [MvPolynomial.pderiv_map]
        fin_cases idx
        · exact congrArg (MvPolynomial.map (Int.castRingHom QbarP)) (pderiv_zero_homogBiv hd.le)
        · exact congrArg (MvPolynomial.map (Int.castRingHom QbarP)) (pderiv_one_homogBiv hd.le)
      rw [hmap]
      have hdeg_p : (MvPolynomial.pderiv idx g).totalDegree ≤ d - 1 := by
        rw [← hd, MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro e he
        have hne : (MvPolynomial.pderiv idx g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_pderiv] at hne
        have he1 : e + Finsupp.single idx 1 ∈ g.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; rw [h0, zero_mul] at hne; exact hne rfl
        have htot := MvPolynomial.le_totalDegree he1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at htot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        fin_cases idx <;> simp at htot <;> omega
      rw [eval_homogBiv_map_eq (MvPolynomial.pderiv idx g) hdeg_p _ _ _ hCt₀, hx₀, hy₀]
      congr 1
      unfold evalInt
      change MvPolynomial.eval ![(x₀ : QbarP), (y₀ : QbarP)]
          ((MvPolynomial.pderiv idx g).map (Int.castRingHom QbarP)) =
        (Int.castRingHom QbarP)
          (MvPolynomial.eval₂ (RingHom.id ℤ) ![x₀, y₀] (MvPolynomial.pderiv idx g))
      rw [MvPolynomial.hom_eval₂]
      simp only [RingHom.comp_id, MvPolynomial.eval_map]
      congr 1; ext i; fin_cases i <;> simp
    have hpow_ne : (C.eval t₀) ^ (d - 1) ≠ 0 := pow_ne_zero _ hCt₀
    rcases hns.2 with hdX | hdY
    · have h0 := heval_pderiv 0
      change F₀.eval t₀ = _ at h0
      rw [hF0_t₀] at h0
      exact mul_ne_zero hpow_ne (Int.cast_ne_zero.mpr hdX) h0.symm
    · have h1 := heval_pderiv 1
      change F₁.eval t₀ = _ at h1
      rw [hF1_t₀] at h1
      exact mul_ne_zero hpow_ne (Int.cast_ne_zero.mpr hdY) h1.symm

/-! ### 5. Exact-Degree Parametrization with Both Finite Nonsingular Lift and Smooth Point at `∞` -/

/-- For an absolutely irreducible `g ∈ ℤ[X, Y]` with `1 ≤ g.degreeOf 0`, the partial derivative
`pderiv 0 (toAlgClosure g)` does not vanish on `(A / C, B / C)`. -/
private lemma pderiv_zero_aeval_ne_zero
    {g : IntBivPoly} (hg : IsAbsIrreducible g) (hdegX : 1 ≤ g.degreeOf 0)
    {A B C : Polynomial QbarP} (_hC_ne : C ≠ 0)
    (hx_tr : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C))
    (hon : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0) :
    MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (MvPolynomial.pderiv 0 (toAlgClosure g)) ≠ 0 := by
  classical
  intro h0
  set x : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C
  set y : QbarFunP :=
    algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C
  -- The derivative with respect to X is nonzero because the degree in X is positive.
  have hp0_ne : MvPolynomial.pderiv 0 (toAlgClosure g) ≠ 0 := by
    intro hp0
    have hdeg_pos : 0 < (toAlgClosure g).degreeOf 0 := by
      have hsupp : (toAlgClosure g).support = g.support := by
        ext e
        simp only [MvPolynomial.mem_support_iff, toAlgClosure, MvPolynomial.coeff_map,
          Int.coe_castRingHom, Int.cast_ne_zero]
      have : (toAlgClosure g).degreeOf 0 = g.degreeOf 0 := by
        rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hsupp]
      omega
    obtain ⟨e, he, he0⟩ : ∃ e ∈ (toAlgClosure g).support, 1 ≤ e 0 := by
      by_contra hall
      push Not at hall
      have h0deg : (toAlgClosure g).degreeOf 0 = 0 := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Nat.le_zero.mp (Finset.sup_le fun e he => Nat.le_of_lt_succ (hall e he))
      omega
    have hcoeff : (MvPolynomial.pderiv 0 (toAlgClosure g)).coeff (e - Finsupp.single (0 : Fin 2) 1) ≠ 0 := by
      rw [MvPolynomial.coeff_pderiv]
      have hle : Finsupp.single (0 : Fin 2) 1 ≤ e := Finsupp.single_le_iff.mpr he0
      rw [tsub_add_cancel_of_le hle]
      have hval : (e - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 + 1 = e 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      have hval' : (((e - Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 : QbarP) + 1) = (e 0 : QbarP) := by exact_mod_cast hval
      rw [hval']
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp he) (Nat.cast_ne_zero.mpr (by omega))
    rw [hp0] at hcoeff; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact hcoeff rfl
  -- If y were algebraic, it would be constant over the algebraically closed ground field.
  have hy_tr : Transcendental QbarP y := by
    intro halg
    -- Since `IsAlgClosed QbarP`, `y = algebraMap QbarP QbarFunP c` for some `c : QbarP`.
    have hmin_ne : minpoly QbarP y ≠ 0 := minpoly.ne_zero halg.isIntegral
    have hmin_pos : 0 < (minpoly QbarP y).natDegree := minpoly.natDegree_pos halg.isIntegral
    have hmin_irr : Irreducible (minpoly QbarP y) := minpoly.irreducible halg.isIntegral
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly QbarP y) (by
      rw [Polynomial.degree_eq_natDegree hmin_ne]; exact_mod_cast hmin_pos.ne')
    rcases Polynomial.dvd_iff_isRoot.mpr hc with ⟨w, hw⟩
    have hlin_not_unit : ¬IsUnit (Polynomial.X - Polynomial.C c) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; simp at this
    have hw_unit : IsUnit w := (hmin_irr.isUnit_or_isUnit hw).resolve_left hlin_not_unit
    have hw_c : w = Polynomial.C (w.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hw_unit)
    have hwc_ne : w.coeff 0 ≠ 0 := fun h0 => hw_unit.ne_zero (by rw [hw_c, h0, map_zero])
    have haev := minpoly.aeval QbarP y
    rw [hw, hw_c, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C] at haev
    have hy_eq : y = algebraMap QbarP QbarFunP c :=
      sub_eq_zero.mp ((mul_eq_zero.mp haev).resolve_right (fun h =>
        hwc_ne ((algebraMap QbarP QbarFunP).injective (h.trans (map_zero _).symm))))
    -- Then `q(X) := (toAlgClosure g)(X, c) ∈ QbarP[X]` vanishes at `x`, so `q = 0`.
    let q : Polynomial QbarP := MvPolynomial.aeval ![Polynomial.X, Polynomial.C c] (toAlgClosure g)
    have hq_ev : Polynomial.aeval x q = 0 := by
      have hcomp : (Polynomial.aeval x).comp
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C c] :
            MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial QbarP) =
          MvPolynomial.aeval ![x, y] := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [hy_eq]
      exact (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hon
    have hq0 : q = 0 := by
      by_contra hne; exact hx_tr ⟨q, hne, hq_ev⟩
    -- Hence `Y - c ∣ toAlgClosure g`.
    have hdvd : MvPolynomial.X 1 - MvPolynomial.C c ∣ toAlgClosure g := by
      -- Specialize the second variable and use the resulting univariate polynomial.
      let σ : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] MvPolynomial (Fin 2) QbarP :=
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C c]
      let τ : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] MvPolynomial (Fin 2) QbarP :=
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 - MvPolynomial.C c]
      have hστ : τ.comp σ = AlgHom.id QbarP _ := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [σ, τ]
      have h0_at_0 : ∀ e ∈ (σ (toAlgClosure g)).support, 1 ≤ e 1 := by
        intro e he
        by_contra hlt
        have he1 : e 1 = 0 := by omega
        -- Evaluate `σ (toAlgClosure g)` at `![Polynomial.X, 0]`, which equals `q = 0`.
        have hcomp : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial QbarP)]).comp σ =
            MvPolynomial.aeval ![Polynomial.X, Polynomial.C c] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [σ]
        have hzero : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial QbarP)]
            (σ (toAlgClosure g)) = 0 :=
          (AlgHom.congr_fun hcomp (toAlgClosure g)).trans hq0
        have hcoeff_ev : (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial QbarP)]
            (σ (toAlgClosure g))).coeff (e 0) = (σ (toAlgClosure g)).coeff e := by
          conv_lhs => rw [MvPolynomial.as_sum (σ (toAlgClosure g))]
          rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
          · rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
            simp [he1, Polynomial.algebraMap_eq]
          · intro e' he' hne
            rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq]
            by_cases he'1 : e' 1 = 0
            · rw [he'1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow, ite_eq_right]
              intro he0'
              apply hne
              ext i; fin_cases i
              · exact he0'.symm
              · change e' 1 = e 1; rw [he1, he'1]
            · rw [zero_pow he'1, mul_zero, mul_zero, Polynomial.coeff_zero]
          · intro hnot; exact absurd he hnot
        rw [hzero, Polynomial.coeff_zero] at hcoeff_ev
        exact MvPolynomial.mem_support_iff.mp he hcoeff_ev.symm
      have hX1_dvd : MvPolynomial.X 1 ∣ σ (toAlgClosure g) := by
        refine ⟨∑ e ∈ (σ (toAlgClosure g)).support,
          MvPolynomial.monomial (e - Finsupp.single 1 1) ((σ (toAlgClosure g)).coeff e), ?_⟩
        conv_lhs => rw [MvPolynomial.as_sum (σ (toAlgClosure g))]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        have hle : Finsupp.single (1 : Fin 2) 1 ≤ e := Finsupp.single_le_iff.mpr (h0_at_0 e he)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm,
          tsub_add_cancel_of_le hle]
      rcases hX1_dvd with ⟨u, hu⟩
      refine ⟨τ u, ?_⟩
      have h := congrArg τ hu
      have hστ_g : τ (σ (toAlgClosure g)) = toAlgClosure g := AlgHom.congr_fun hστ (toAlgClosure g)
      rw [hστ_g, map_mul] at h
      simpa [τ] using h
    -- Since `toAlgClosure g` is irreducible and `X 1 - C c` is not a unit, `toAlgClosure g = u * (X 1 - C c)`.
    rcases hdvd with ⟨u, hu⟩
    have hlin_nu : ¬IsUnit (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) QbarP) := by
      intro hu'
      have hnil := (MvPolynomial.isUnit_iff.mp hu').2 (Finsupp.single 1 1)
        (Finsupp.single_ne_zero.mpr one_ne_zero)
      have h0 : (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) QbarP).coeff
          (Finsupp.single 1 1) = 0 := hnil.eq_zero
      have h1 : (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) QbarP).coeff
          (Finsupp.single 1 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C,
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      exact one_ne_zero (h1.symm.trans h0)
    have hu_unit : IsUnit u := (hg.isUnit_or_isUnit hu).resolve_left hlin_nu
    have hu_C : u = MvPolynomial.C (u.coeff 0) := by
      ext e
      by_cases he : e = 0
      · subst he; simp [MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm he)]
        exact ((MvPolynomial.isUnit_iff.mp hu_unit).2 e he).eq_zero
    set a : QbarP := u.coeff 0
    have hdeg0 : (toAlgClosure g).degreeOf 0 = 0 := by
      rw [hu, hu_C, MvPolynomial.degreeOf_eq_sup]
      apply Nat.le_zero.mp
      apply Finset.sup_le
      intro e he
      have hmem := MvPolynomial.mem_support_iff.mp he
      have h1 : ((MvPolynomial.X (1 : Fin 2) - MvPolynomial.C c) * MvPolynomial.C a).coeff e =
          (MvPolynomial.X (1 : Fin 2) * MvPolynomial.C a - MvPolynomial.C (c * a)).coeff e := by
        congr 1; rw [sub_mul, ← map_mul]
      rw [h1, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
        mul_comm (MvPolynomial.X (1 : Fin 2)), MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X] at hmem
      by_cases he0 : e 0 = 0
      · exact he0.le
      · exfalso; apply hmem
        have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ e := fun h => he0 (by rw [← h]; simp)
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := fun h => he0 (by rw [← h]; simp)
        simp [hne1, hne0]
    have hdeg_eq : (toAlgClosure g).degreeOf 0 = g.degreeOf 0 := by
      have hsupp : (toAlgClosure g).support = g.support := by
        ext e
        simp only [MvPolynomial.mem_support_iff, toAlgClosure, MvPolynomial.coeff_map,
          Int.coe_castRingHom, Int.cast_ne_zero]
      rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hsupp]
    omega
  -- Work over the field generated by y and regard the defining equation as a polynomial in X.
  set Ky := IntermediateField.adjoin QbarP ({y} : Set QbarFunP)
  let y_Ky : Ky := ⟨y, IntermediateField.subset_adjoin QbarP {y} (Set.mem_singleton y)⟩
  let R : Polynomial Ky := MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] (toAlgClosure g)
  let R' : Polynomial Ky := MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky]
    (MvPolynomial.pderiv 0 (toAlgClosure g))
  have hR'_eq : R' = R.derivative := by
    have hgen : ∀ P : MvPolynomial (Fin 2) QbarP,
        MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] (MvPolynomial.pderiv 0 P) =
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] P).derivative := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul,
          Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
        fin_cases i
        · simp [hp]; ring
        · simp [hp]; ring
    exact hgen (toAlgClosure g)
  -- Embed `QbarP[Y]` injectively into `Ky` via `Y ↦ y_Ky`.
  let φ : Polynomial QbarP →+* Ky := (Polynomial.aeval y_Ky).toRingHom
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hsub : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hval : Polynomial.aeval y (p - q) = 0 := by
      have := congrArg Subtype.val hsub
      simpa [φ, y_Ky, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using this
    by_contra hne
    exact hy_tr ⟨p - q, sub_ne_zero.mpr hne, hval⟩
  -- Equivalence `MvPolynomial (Fin 2) QbarP ≃+* Polynomial (Polynomial QbarP)` sending `X 0 ↦ X`, `X 1 ↦ C Y`.
  let ψ : MvPolynomial (Fin 2) QbarP →+* Polynomial (Polynomial QbarP) :=
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial (Polynomial QbarP)),
      Polynomial.C Polynomial.X] :
      MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial (Polynomial QbarP)).toRingHom
  have hψ_map : ∀ p : MvPolynomial (Fin 2) QbarP,
      (ψ p).map φ = MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [ψ, φ, IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) (Polynomial (Polynomial QbarP))]
    | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.map_mul, hp]
      fin_cases i
      · simp [ψ]
      · simp [ψ, φ]
  have hR_eq : R = (ψ (toAlgClosure g)).map φ := (hψ_map (toAlgClosure g)).symm
  have hR'_map : R' = (ψ (MvPolynomial.pderiv 0 (toAlgClosure g))).map φ :=
    (hψ_map (MvPolynomial.pderiv 0 (toAlgClosure g))).symm
  let ψ_inv : Polynomial (Polynomial QbarP) →+* MvPolynomial (Fin 2) QbarP :=
    Polynomial.eval₂RingHom
      (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) QbarP)).toRingHom
      (MvPolynomial.X 0)
  have hψ_inv_left : ∀ p, ψ_inv (ψ p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp [ψ, ψ_inv, IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) (Polynomial (Polynomial QbarP))]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      fin_cases i <;> simp [ψ, ψ_inv]
  have hψ_inv_C : ∀ a : Polynomial QbarP, ψ (ψ_inv (Polynomial.C a)) = Polynomial.C a := by
    intro a
    induction a using Polynomial.induction_on with
    | C b =>
      simp [ψ, ψ_inv, IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) (Polynomial (Polynomial QbarP))]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv]
    | monomial n b _ =>
      simp only [ψ_inv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      simp [ψ, IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) (Polynomial (Polynomial QbarP))]
  have hψ_inv_right : ∀ P, ψ (ψ_inv P) = P := by
    intro P
    induction P using Polynomial.induction_on with
    | C a => exact hψ_inv_C a
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
    | monomial n a _ =>
      rw [map_mul, map_mul, map_pow, map_pow, hψ_inv_C]
      simp [ψ, ψ_inv]
  let eψ : MvPolynomial (Fin 2) QbarP ≃+* Polynomial (Polynomial QbarP) :=
    { toFun := ψ
      invFun := ψ_inv
      left_inv := hψ_inv_left
      right_inv := hψ_inv_right
      map_mul' := ψ.map_mul
      map_add' := ψ.map_add }
  have hψg_irr : Irreducible (ψ (toAlgClosure g)) :=
    (MulEquiv.irreducible_iff eψ.toMulEquiv).mpr hg
  have hR_ne : R ≠ 0 := by
    rw [hR_eq]
    intro h0
    have h1 := Polynomial.map_injective φ hφ_inj (h0.trans (Polynomial.map_zero φ).symm)
    exact hψg_irr.ne_zero h1
  have hR'_ne : R' ≠ 0 := by
    rw [hR'_map]
    intro h0
    have h1 := Polynomial.map_injective φ hφ_inj (h0.trans (Polynomial.map_zero φ).symm)
    exact hp0_ne (eψ.injective (h1.trans (map_zero eψ).symm))
  -- `R` and `R'` both vanish at `x`.
  have hR_ev : Polynomial.aeval x R = 0 := by
    have hcomp : (Polynomial.aeval x).toRingHom.comp
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] :
          MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Ky).toRingHom =
        (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [y_Ky]
    exact (RingHom.congr_fun hcomp (toAlgClosure g)).trans hon
  have hR'_ev : Polynomial.aeval x R' = 0 := by
    have hcomp : (Polynomial.aeval x).toRingHom.comp
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C y_Ky] :
          MvPolynomial (Fin 2) QbarP →ₐ[QbarP] Polynomial Ky).toRingHom =
        (MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [y_Ky]
    exact (RingHom.congr_fun hcomp (MvPolynomial.pderiv 0 (toAlgClosure g))).trans h0
  -- Hence `d := gcd(R, R')` in `Ky[X]` has `1 ≤ d.natDegree` and `d.natDegree ≤ R'.natDegree < R.natDegree`.
  set d_gcd : Polynomial Ky := EuclideanDomain.gcd R R'
  have hx_alg : IsAlgebraic Ky x := ⟨R, hR_ne, hR_ev⟩
  have hmin_dvd : minpoly Ky x ∣ d_gcd :=
    EuclideanDomain.dvd_gcd (minpoly.dvd Ky x hR_ev) (minpoly.dvd Ky x hR'_ev)
  have hd_ne : d_gcd ≠ 0 := fun h => hR_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left R R'))
  have hd_pos : 1 ≤ d_gcd.natDegree :=
    le_trans (minpoly.natDegree_pos hx_alg.isIntegral) (Polynomial.natDegree_le_of_dvd hmin_dvd hd_ne)
  have hd_lt : d_gcd.natDegree < R.natDegree := by
    have h1 : d_gcd.natDegree ≤ R'.natDegree :=
      Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right R R') hR'_ne
    have h2 : R'.natDegree < R.natDegree := by
      rw [hR'_eq]
      exact Polynomial.natDegree_derivative_lt (fun h0 =>
        hR'_ne (hR'_eq.trans (Polynomial.derivative_eq_zero.mpr h0)))
    omega
  -- Factor out the common divisor over the coefficient field and clear denominators.
  rcases EuclideanDomain.gcd_dvd_left R R' with ⟨q_gcd, hRq⟩
  have hq_ne : q_gcd ≠ 0 := fun h => hR_ne (by rw [hRq, h, mul_zero])
  have hq_pos : 1 ≤ q_gcd.natDegree := by
    have hmul := Polynomial.natDegree_mul hd_ne hq_ne
    rw [← hRq] at hmul; omega
  have hq_lt : q_gcd.natDegree < R.natDegree := by
    have hmul := Polynomial.natDegree_mul hd_ne hq_ne
    rw [← hRq] at hmul; omega
  -- Every element of `Ky = adjoin QbarP {y}` is a quotient `φ a / φ b` with `b ≠ 0`.
  have hKy_frac : ∀ z : Ky, ∃ a b : Polynomial QbarP, b ≠ 0 ∧ z = φ a / φ b := by
    intro z
    have hmem : (z : QbarFunP) ∈ IntermediateField.adjoin QbarP ({y} : Set QbarFunP) := z.2
    -- Show `{w : QbarFunP | ∃ a b : Polynomial QbarP, b ≠ 0 ∧ w = aeval y a / aeval y b}` is an IntermediateField containing `y`.
    let K_frac : IntermediateField QbarP QbarFunP :=
      { carrier := {w | ∃ a b : Polynomial QbarP, b ≠ 0 ∧ w = Polynomial.aeval y a / Polynomial.aeval y b}
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          have h1 : Polynomial.aeval y b₁ ≠ 0 := fun h => hy_tr ⟨b₁, hb₁, h⟩
          have h2 : Polynomial.aeval y b₂ ≠ 0 := fun h => hy_tr ⟨b₂, hb₂, h⟩
          simp only [map_add, map_mul]
          field_simp [h1, h2]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          simp only [map_mul]; ring
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          by_cases ha : a = 0
          · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
          · exact ⟨b, a, ha, by rw [inv_div]⟩
        algebraMap_mem' := fun r => ⟨Polynomial.C r, 1, one_ne_zero, by simp⟩ }
    have hle : Ky ≤ K_frac := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩
    obtain ⟨a, b, hb, hab⟩ := hle hmem
    refine ⟨a, b, hb, ?_⟩
    apply Subtype.ext
    have hφ_val : ∀ p : Polynomial QbarP, ((φ p : Ky) : QbarFunP) = Polynomial.aeval y p := by
      intro p
      simp [φ, y_Ky, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rw [IntermediateField.coe_div, hφ_val a, hφ_val b]
    exact hab
  -- Clear denominators of a polynomial `P ∈ Ky[X]`: `∃ D ≠ 0, ∃ Q ∈ QbarP[Y][X], C (φ D) * P = Q.map φ`.
  have hclear : ∀ P : Polynomial Ky, ∃ (D : Polynomial QbarP) (Q : Polynomial (Polynomial QbarP)),
      D ≠ 0 ∧ Polynomial.C (φ D) * P = Q.map φ := by
    intro P
    choose num den hden hval using fun i => hKy_frac (P.coeff i)
    let D : Polynomial QbarP := ∏ i ∈ Finset.range (P.natDegree + 1), den i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
    let Q : Polynomial (Polynomial QbarP) :=
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial i (num i * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase i, den j)
    refine ⟨D, Q, hD_ne, ?_⟩
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hk : k ∈ Finset.range (P.natDegree + 1)
    · have hQk : Q.coeff k = num k * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, den j := by
        unfold Q
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
        · intro hnot; exact absurd hk hnot
      rw [hQk, map_mul, hval k]
      have hD_split : D = den k * ∏ j ∈ (Finset.range (P.natDegree + 1)).erase k, den j :=
        (Finset.mul_prod_erase _ _ hk).symm
      rw [hD_split, map_mul]
      have hden_ne : φ (den k) ≠ 0 := fun h => hden k (hφ_inj (h.trans (map_zero φ).symm))
      field_simp [hden_ne]
    · have hk_gt : P.natDegree < k := by
        rw [Finset.mem_range] at hk; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]
      have hQk : Q.coeff k = 0 := by
        unfold Q
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Polynomial.coeff_monomial, ite_eq_right]
        intro hjk; exact hk (hjk ▸ hj)
      rw [hQk, map_zero]
  obtain ⟨D₁, A_p, hD₁_ne, hA_p⟩ := hclear d_gcd
  obtain ⟨D₂, B_p, hD₂_ne, hB_p⟩ := hclear q_gcd
  have hprod_map : (Polynomial.C (D₁ * D₂) * ψ (toAlgClosure g)).map φ = (A_p * B_p).map φ := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_mul, ← hR_eq, hRq,
      ← hA_p, ← hB_p, Polynomial.C_mul]
    change Polynomial.C (φ D₁) * Polynomial.C (φ D₂) * (d_gcd * q_gcd) =
      Polynomial.C (φ D₁) * d_gcd * (Polynomial.C (φ D₂) * q_gcd)
    ring
  have hprod : Polynomial.C (D₁ * D₂) * ψ (toAlgClosure g) = A_p * B_p :=
    Polynomial.map_injective φ hφ_inj hprod_map
  -- Pull `C (D₁ * D₂) * ψ(g) = A_p * B_p` back to `MvPolynomial (Fin 2) QbarP` (UFD) where `toAlgClosure g` is prime.
  have hprod_mv : ψ_inv (Polynomial.C (D₁ * D₂)) * toAlgClosure g = ψ_inv A_p * ψ_inv B_p := by
    have h := congrArg ψ_inv hprod
    rw [map_mul ψ_inv (Polynomial.C (D₁ * D₂)), map_mul ψ_inv A_p B_p, hψ_inv_left] at h
    exact h
  have hprime_mv : Prime (toAlgClosure g) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg
  have hdvd_mv : toAlgClosure g ∣ ψ_inv A_p ∨ toAlgClosure g ∣ ψ_inv B_p :=
    hprime_mv.dvd_or_dvd ⟨ψ_inv (Polynomial.C (D₁ * D₂)), by
      rw [mul_comm (toAlgClosure g)]; exact hprod_mv.symm⟩
  have hdvd_AB : ψ (toAlgClosure g) ∣ A_p ∨ ψ (toAlgClosure g) ∣ B_p := by
    rcases hdvd_mv with ⟨w, hw⟩ | ⟨w, hw⟩
    · left; refine ⟨ψ w, ?_⟩
      have := congrArg ψ hw; rw [hψ_inv_right, map_mul] at this; exact this
    · right; refine ⟨ψ w, ?_⟩
      have := congrArg ψ hw; rw [hψ_inv_right, map_mul] at this; exact this
  have hR_deg_eq : (ψ (toAlgClosure g)).natDegree = R.natDegree := by
    rw [hR_eq, Polynomial.natDegree_map_eq_of_injective hφ_inj]
  have hAp_deg : A_p.natDegree = d_gcd.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj A_p, ← hA_p]
    have hD₁_φ : φ D₁ ≠ 0 := fun h => hD₁_ne (hφ_inj (h.trans (map_zero φ).symm))
    exact Polynomial.natDegree_C_mul hD₁_φ
  have hBp_deg : B_p.natDegree = q_gcd.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj B_p, ← hB_p]
    have hD₂_φ : φ D₂ ≠ 0 := fun h => hD₂_ne (hφ_inj (h.trans (map_zero φ).symm))
    exact Polynomial.natDegree_C_mul hD₂_φ
  have hAp_ne : A_p ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hAp_deg; omega
  have hBp_ne : B_p ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hBp_deg; omega
  rcases hdvd_AB with h1 | h2
  · have := Polynomial.natDegree_le_of_dvd h1 hAp_ne; omega
  · have := Polynomial.natDegree_le_of_dvd h2 hBp_ne; omega

/-- **Exact-Degree Parametrization with Finite Nonsingular Lift and Smooth Point at `∞`**:
Combines `nonhyperbolic_exists_poly_param_with_point`, `max_natDegree_le_totalDegree_of_param`,
and a Möbius shift avoiding the zeros of `F_X(A₀, B₀, C₀)` to produce a degree `m` (`1 ≤ m ≤ d`)
basepoint-free birational parametrization `(A, B, C)` with:
- finite nonsingular lift `t₀ ∈ ℚ̄` of `(x₀, y₀)`,
- smooth image at `t = ∞` (`(∂_X F)(A_m, B_m, C_m) ≠ 0`), and
- the nonzero Wronskian conductor divisor `D_adj ∈ ℚ̄[t]` with `(d - 1) * m ≤ deg D_adj + (2 * m - 2)`
  and `D_adj.eval t₀ ≠ 0`. -/
theorem nonhyperbolic_exists_exact_deg_param_and_conductor
    {g : IntBivPoly} (hg : IsAbsIrreducible g)
    (hdegX : 1 ≤ g.degreeOf 0) (hdegY : 1 ≤ g.degreeOf 1)
    (hnh : IsNonhyperbolic g)
    {x₀ y₀ : ℤ} (hns : IsNonsingularIntZero g x₀ y₀) :
    let d := g.totalDegree
    let F : MvPolynomial (Fin 3) QbarP := (homogBiv g d).map (Int.castRingHom QbarP)
    ∃ (m : ℕ) (A B C D_adj : Polynomial QbarP) (t₀ : QbarP),
      1 ≤ m ∧ m ≤ d ∧
      A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ C.natDegree = m ∧
      C ≠ 0 ∧ D_adj ≠ 0 ∧
      (∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0)) ∧
      Transcendental QbarP
        (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) ∧
      IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
          Set QbarFunP) = ⊤ ∧
      MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
          algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
        (toAlgClosure g) = 0 ∧
      C.eval t₀ ≠ 0 ∧
      A.eval t₀ / C.eval t₀ = (x₀ : QbarP) ∧
      B.eval t₀ / C.eval t₀ = (y₀ : QbarP) ∧
      D_adj.eval t₀ ≠ 0 ∧
      (∀ i : Fin 3, D_adj ∣ MvPolynomial.aeval ![A, B, C] (MvPolynomial.pderiv i F)) ∧
      (d - 1) * m ≤ D_adj.natDegree + (2 * m - 2) := by
  classical
  intro d F
  have hd_pos : 1 ≤ d := by
    have h0 := MvPolynomial.degreeOf_le_totalDegree g 0
    omega
  -- Start from `nonhyperbolic_exists_poly_param_with_point`, then tighten `m` to `m' ≤ d` and
  -- apply a single Möbius shift `t ↦ c + 1 / t` that keeps `t₀` finite and makes `t = ∞` smooth.
  obtain ⟨m₁, A₁, B₁, C₁, t₁, hm₁_pos, _, hA₁_deg, hB₁_deg, hC₁_deg, hC₁_ne, hbp₁, htr₁, hadj₁, hon₁,
    hCt₁, hx₁, hy₁⟩ := nonhyperbolic_exists_poly_param_with_point hg hdegX hdegY hnh hns
  set m : ℕ := max A₁.natDegree (max B₁.natDegree C₁.natDegree)
  have hm_le_d : m ≤ d := max_natDegree_le_totalDegree_of_param hg hC₁_ne hbp₁ hadj₁ hon₁
  have hA₁_m : A₁.natDegree ≤ m := le_max_left _ _
  have hB₁_m : B₁.natDegree ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₁_m : C₁.natDegree ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx₁_tr : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁) :=
    (transcendental_both_of_isAbsIrreducible hg hdegX hdegY htr₁ hon₁).1
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hA0 : A₁.natDegree = 0 := by omega
    have hC0 : C₁.natDegree = 0 := by omega
    have hdiv : algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁ =
        algebraMap QbarP QbarFunP (A₁.coeff 0 / C₁.coeff 0) := by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.eq_C_of_natDegree_eq_zero hC0]
      rw [alg_C, alg_C, map_div₀]
    rw [hdiv] at hx₁_tr
    exact hx₁_tr (isAlgebraic_algebraMap _)
  -- Show `F0₁ := (∂_X F)(A₁, B₁, C₁) ≠ 0`.
  let F0₁ : Polynomial QbarP := MvPolynomial.aeval ![A₁, B₁, C₁] (MvPolynomial.pderiv 0 F)
  have hF0₁_ne : F0₁ ≠ 0 := by
    intro h0
    have hne := pderiv_zero_aeval_ne_zero hg hdegX hC₁_ne hx₁_tr hon₁
    apply hne
    have hC₁_rf : algebraMap (Polynomial QbarP) QbarFunP C₁ ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr hC₁_ne
    have h1 : algebraMap (Polynomial QbarP) QbarFunP F0₁ = 0 := by rw [h0, map_zero]
    have h2 : algebraMap (Polynomial QbarP) QbarFunP F0₁ =
        (algebraMap (Polynomial QbarP) QbarFunP C₁) ^ (d - 1) *
          MvPolynomial.aeval
            ![algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁,
              algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁]
            (MvPolynomial.pderiv 0 (toAlgClosure g)) := by
      have hcomp : (algebraMap (Polynomial QbarP) QbarFunP).comp
          (MvPolynomial.aeval ![A₁, B₁, C₁] :
            MvPolynomial (Fin 3) QbarP →ₐ[QbarP] Polynomial QbarP).toRingHom =
          (MvPolynomial.aeval ![algebraMap (Polynomial QbarP) QbarFunP A₁,
            algebraMap (Polynomial QbarP) QbarFunP B₁,
            algebraMap (Polynomial QbarP) QbarFunP C₁] :
            MvPolynomial (Fin 3) QbarP →ₐ[QbarP] QbarFunP).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [IsScalarTower.algebraMap_apply QbarP (Polynomial QbarP) QbarFunP]
        · intro i; fin_cases i <;> simp
      have hstep : algebraMap (Polynomial QbarP) QbarFunP F0₁ =
          MvPolynomial.eval ![algebraMap (Polynomial QbarP) QbarFunP A₁,
            algebraMap (Polynomial QbarP) QbarFunP B₁,
            algebraMap (Polynomial QbarP) QbarFunP C₁]
            ((homogBiv (MvPolynomial.pderiv 0 g) (d - 1)).map (Int.castRingHom QbarFunP)) := by
        have hc := RingHom.congr_fun hcomp (MvPolynomial.pderiv 0 F)
        change algebraMap (Polynomial QbarP) QbarFunP F0₁ =
          MvPolynomial.aeval ![algebraMap (Polynomial QbarP) QbarFunP A₁,
            algebraMap (Polynomial QbarP) QbarFunP B₁,
            algebraMap (Polynomial QbarP) QbarFunP C₁] (MvPolynomial.pderiv 0 F) at hc
        rw [hc]
        unfold F
        rw [MvPolynomial.pderiv_map, pderiv_zero_homogBiv le_rfl, MvPolynomial.aeval_def,
          MvPolynomial.eval₂_map, MvPolynomial.eval_map]
        congr 1; ext n; simp
      rw [hstep]
      have hdeg_p0 : (MvPolynomial.pderiv 0 g).totalDegree ≤ d - 1 := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro e he
        have hne' : (MvPolynomial.pderiv 0 g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
        rw [MvPolynomial.coeff_pderiv] at hne'
        have he1 : e + Finsupp.single 0 1 ∈ g.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0'; rw [h0', zero_mul] at hne'; exact hne' rfl
        have htot := MvPolynomial.le_totalDegree he1
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at htot
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        simp at htot
        omega
      rw [eval_homogBiv_map_eq (MvPolynomial.pderiv 0 g) hdeg_p0 _ _ _ hC₁_rf]
      congr 1
      unfold toAlgClosure
      rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        MvPolynomial.eval_map]
      congr 1; ext n; simp
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hC₁_rf)
  -- Choose `c ∈ QbarP` avoiding `t₁` and all roots of `C₁ * F0₁`.
  let bad : Finset QbarP := {t₁} ∪ C₁.roots.toFinset ∪ F0₁.roots.toFinset
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  have hc_ne_t₁ : c ≠ t₁ := fun h => hc (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have hCc_ne : C₁.eval c ≠ 0 := fun h => hc (Finset.mem_union_left _ (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hC₁_ne).mpr (Polynomial.IsRoot.def.mpr h)))))
  have hF0c_ne : F0₁.eval c ≠ 0 := fun h => hc (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF0₁_ne).mpr (Polynomial.IsRoot.def.mpr h))))
  -- Apply Möbius shift `P ↦ t^m * P(c + 1/t)` to `(A₁, B₁, C₁)`.
  let shift (P : Polynomial QbarP) : Polynomial QbarP :=
    ∑ i ∈ Finset.range (m + 1),
      Polynomial.C ((P.comp (Polynomial.X + Polynomial.C c)).coeff i) * Polynomial.X ^ (m - i)
  have hshift_deg : ∀ P : Polynomial QbarP, (shift P).natDegree ≤ m := by
    intro P
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (Nat.sub_le m i)
  have hshift_coeff_m : ∀ P : Polynomial QbarP, (shift P).coeff m = P.eval c := by
    intro P
    unfold shift
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    · intro i hi hi0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      omega
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
  have hshift_eval_zero : ∀ P : Polynomial QbarP, P.natDegree ≤ m →
      (shift P).eval 0 = P.coeff m := by
    intro P hP
    unfold shift
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
    · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C]
      have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ m := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hP
      have hcomp_coeff : (P.comp (Polynomial.X + Polynomial.C c)).coeff m = P.coeff m := by
        rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
        by_cases hm_mem : m ∈ P.support
        · rw [Finset.sum_eq_single m]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
            simp
          · intro i hi him
            have hi_lt : i < m := lt_of_le_of_ne (le_trans (Polynomial.le_natDegree_of_mem_supp i hi) hP) him
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.X + Polynomial.C c) ^ i)]
            · rw [mul_zero]
            · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hi_lt
          · intro hnot; exact absurd hm_mem hnot
        · rw [Polynomial.notMem_support_iff.mp hm_mem]
          apply Finset.sum_eq_zero
          intro i hi
          have hi_lt : i < m := lt_of_le_of_ne (le_trans (Polynomial.le_natDegree_of_mem_supp i hi) hP)
            (fun h => hm_mem (h ▸ hi))
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (p := (Polynomial.X + Polynomial.C c) ^ i)]
          · rw [mul_zero]
          · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]; exact hi_lt
      exact hcomp_coeff
    · intro i hi him
      have hi_lt : i < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) him
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  have hshift_eval_ne : ∀ (P : Polynomial QbarP), P.natDegree ≤ m → ∀ t : QbarP, t ≠ 0 →
      (shift P).eval t = t ^ m * P.eval (c + t⁻¹) := by
    intro P hP t ht
    have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ m := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hP
    unfold shift
    rw [Polynomial.eval_finsetSum]
    have heval_comp : P.eval (c + t⁻¹) =
        ∑ i ∈ Finset.range (m + 1),
          (P.comp (Polynomial.X + Polynomial.C c)).coeff i * (t⁻¹) ^ i := by
      have h1 : P.eval (c + t⁻¹) = (P.comp (Polynomial.X + Polynomial.C c)).eval t⁻¹ := by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm]
      rw [h1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hcomp_deg)]
    rw [heval_comp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [inv_pow]
    have hpow : t ^ m = t ^ (m - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hpow]
    have hti : t ^ i ≠ 0 := pow_ne_zero i ht
    field_simp [hti]
  let A := shift A₁
  let B := shift B₁
  let C := shift C₁
  have hA_deg : A.natDegree ≤ m := hshift_deg A₁
  have hB_deg : B.natDegree ≤ m := hshift_deg B₁
  have hC_deg : C.natDegree ≤ m := hshift_deg C₁
  have hC_deg_eq : C.natDegree = m :=
    le_antisymm hC_deg (Polynomial.le_natDegree_of_ne_zero (by rw [hshift_coeff_m C₁]; exact hCc_ne))
  have hC_ne : C ≠ 0 := fun h0 => hCc_ne (by
    rw [← hshift_coeff_m C₁]
    change C.coeff m = 0
    rw [h0, Polynomial.coeff_zero])
  -- Basepoint-free for `(A, B, C)`.
  have hbp : ∀ t : QbarP, ¬(A.eval t = 0 ∧ B.eval t = 0 ∧ C.eval t = 0) := by
    intro t ⟨hAt, hBt, hCt⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [hshift_eval_zero A₁ hA₁_m] at hAt
      rw [hshift_eval_zero B₁ hB₁_m] at hBt
      rw [hshift_eval_zero C₁ hC₁_m] at hCt
      rcases le_or_gt A₁.natDegree (max B₁.natDegree C₁.natDegree) with h1 | h1
      · rcases le_or_gt B₁.natDegree C₁.natDegree with h2 | h2
        · have hmC : C₁.natDegree = m := by dsimp only [m]; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hC₁_ne (by rw [Polynomial.leadingCoeff, hmC]; exact hCt)
        · have hmB : B₁.natDegree = m := by dsimp only [m]; omega
          have hB₁_ne : B₁ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmB; omega
          exact Polynomial.leadingCoeff_ne_zero.mpr hB₁_ne (by rw [Polynomial.leadingCoeff, hmB]; exact hBt)
      · have hmA : A₁.natDegree = m := by dsimp only [m]; omega
        have hA₁_ne : A₁ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hmA; omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hA₁_ne (by rw [Polynomial.leadingCoeff, hmA]; exact hAt)
    · rw [hshift_eval_ne A₁ hA₁_m t ht0] at hAt
      rw [hshift_eval_ne B₁ hB₁_m t ht0] at hBt
      rw [hshift_eval_ne C₁ hC₁_m t ht0] at hCt
      have htm : t ^ m ≠ 0 := pow_ne_zero m ht0
      exact hbp₁ (c + t⁻¹) ⟨(mul_eq_zero.mp hAt).resolve_left htm,
        (mul_eq_zero.mp hBt).resolve_left htm, (mul_eq_zero.mp hCt).resolve_left htm⟩
  -- Finite lift `t₀ := (t₁ - c)⁻¹`.
  let t₀ : QbarP := (t₁ - c)⁻¹
  have ht₀_ne : t₀ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hc_ne_t₁.symm)
  have ht₀_inv : c + t₀⁻¹ = t₁ := by simp [t₀]
  have hCt₀ : C.eval t₀ ≠ 0 := by
    rw [hshift_eval_ne C₁ hC₁_m t₀ ht₀_ne, ht₀_inv]
    exact mul_ne_zero (pow_ne_zero m ht₀_ne) hCt₁
  have hx₀ : A.eval t₀ / C.eval t₀ = (x₀ : QbarP) := by
    rw [hshift_eval_ne A₁ hA₁_m t₀ ht₀_ne, hshift_eval_ne C₁ hC₁_m t₀ ht₀_ne, ht₀_inv,
      mul_div_mul_left _ _ (pow_ne_zero m ht₀_ne)]
    exact hx₁
  have hy₀ : B.eval t₀ / C.eval t₀ = (y₀ : QbarP) := by
    rw [hshift_eval_ne B₁ hB₁_m t₀ ht₀_ne, hshift_eval_ne C₁ hC₁_m t₀ ht₀_ne, ht₀_inv,
      mul_div_mul_left _ _ (pow_ne_zero m ht₀_ne)]
    exact hy₁
  -- Express `(A/C, B/C)` via the Möbius automorphism `σ : t ↦ c + 1/t` of `QbarFunP`.
  have hX_rf_ne : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective QbarP)).mpr Polynomial.X_ne_zero
  let u_mob : QbarFunP :=
    algebraMap QbarP QbarFunP c + (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X)⁻¹
  have hshift_alg : ∀ P : Polynomial QbarP, P.natDegree ≤ m →
      algebraMap (Polynomial QbarP) QbarFunP (shift P) =
        (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ m * Polynomial.aeval u_mob P := by
    intro P hP
    have hcomp_deg : (P.comp (Polynomial.X + Polynomial.C c)).natDegree ≤ m := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]; exact hP
    have haev_comp : Polynomial.aeval u_mob P =
        ∑ i ∈ Finset.range (m + 1),
          algebraMap QbarP QbarFunP ((P.comp (Polynomial.X + Polynomial.C c)).coeff i) *
            ((algebraMap (Polynomial QbarP) QbarFunP Polynomial.X)⁻¹) ^ i := by
      have h1 : Polynomial.aeval u_mob P =
          Polynomial.aeval (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X)⁻¹
            (P.comp (Polynomial.X + Polynomial.C c)) := by
        rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]
      rw [h1, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hcomp_deg)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def]
    unfold shift
    rw [map_sum, haev_comp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [map_mul, map_pow, ← alg_C]
    rw [inv_pow]
    have hpow : (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ m =
        (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ (m - i) *
          (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    rw [hpow]
    have hXi : (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ i ≠ 0 :=
      pow_ne_zero i hX_rf_ne
    field_simp [hXi]
  -- Build the `QbarP`-algebra automorphism `σ` of `QbarFunP` sending `X ↦ c + 1 / X` (inverse `X ↦ (X - c)⁻¹`).
  have hu_mob_tr : Transcendental QbarP u_mob := by
    intro ⟨q, hq0, hqev⟩
    -- `q(c + 1/X) = 0` implies `X^(deg q) * q(c + 1/X) = 0`, contradicting `q ≠ 0`.
    let q_c : Polynomial QbarP := q.comp (Polynomial.X + Polynomial.C c)
    have hqc_ne : q_c ≠ 0 := by
      intro h0
      apply hq0
      have h1 : q_c.comp (Polynomial.X - Polynomial.C c) = q := by
        dsimp [q_c]; rw [Polynomial.comp_assoc]; simp
      rw [h0, Polynomial.zero_comp] at h1
      exact h1.symm
    let r_poly : Polynomial QbarP :=
      ∑ i ∈ Finset.range (q_c.natDegree + 1),
        Polynomial.C (q_c.coeff i) * Polynomial.X ^ (q_c.natDegree - i)
    have hr_ne : r_poly ≠ 0 := by
      intro h0
      have hcoeff : r_poly.coeff 0 = q_c.leadingCoeff := by
        unfold r_poly
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single q_c.natDegree]
        · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero,
            Polynomial.leadingCoeff]
        · intro i hi hne
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
          have : i ≤ q_c.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact Polynomial.leadingCoeff_ne_zero.mpr hqc_ne hcoeff.symm
    have hr_rf : algebraMap (Polynomial QbarP) QbarFunP r_poly =
        (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ q_c.natDegree *
          Polynomial.aeval u_mob q := by
      have haev : Polynomial.aeval u_mob q =
          ∑ i ∈ Finset.range (q_c.natDegree + 1),
            algebraMap QbarP QbarFunP (q_c.coeff i) *
              ((algebraMap (Polynomial QbarP) QbarFunP Polynomial.X)⁻¹) ^ i := by
        have h1 : Polynomial.aeval u_mob q =
            Polynomial.aeval (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X)⁻¹ q_c := by
          dsimp [q_c]; rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_comm]
        rw [h1, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _)]
        apply Finset.sum_congr rfl; intro i _; rw [Algebra.smul_def]
      unfold r_poly
      rw [map_sum, haev, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ q_c.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, ← alg_C]
      rw [inv_pow]
      have hpow : (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ q_c.natDegree =
          (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ (q_c.natDegree - i) *
            (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi_le]
      rw [hpow]
      have hXi := pow_ne_zero i hX_rf_ne
      field_simp [hXi]
    rw [hqev, mul_zero] at hr_rf
    exact hr_ne (RatFunc.algebraMap_injective QbarP (hr_rf.trans (map_zero _).symm))
  have hXc_ne : algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c ≠ 0 := by
    intro h0
    have h1 : algebraMap (Polynomial QbarP) QbarFunP (Polynomial.X - Polynomial.C c) = 0 := by
      rw [map_sub, alg_C]; exact h0
    exact Polynomial.X_sub_C_ne_zero c (RatFunc.algebraMap_injective QbarP (h1.trans (map_zero _).symm))
  let v_mob : QbarFunP :=
    (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c)⁻¹
  have hv_mob_tr : Transcendental QbarP v_mob := by
    intro ⟨q, hq0, hqev⟩
    let r_poly : Polynomial QbarP :=
      ∑ i ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff i) * (Polynomial.X - Polynomial.C c) ^ (q.natDegree - i)
    have hr_ne : r_poly ≠ 0 := by
      intro h0
      have hev : r_poly.eval c = q.leadingCoeff := by
        unfold r_poly
        rw [Polynomial.eval_finsetSum, Finset.sum_eq_single q.natDegree]
        · simp only [Nat.sub_self, pow_zero, mul_one,
            Polynomial.leadingCoeff, Polynomial.eval_C]
        · intro i hi hne
          have hi_lt : i < q.natDegree :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
          simp [zero_pow (by omega : q.natDegree - i ≠ 0)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      rw [h0, Polynomial.eval_zero] at hev
      exact Polynomial.leadingCoeff_ne_zero.mpr hq0 hev.symm
    have hr_rf : algebraMap (Polynomial QbarP) QbarFunP r_poly =
        (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c) ^ q.natDegree *
          Polynomial.aeval v_mob q := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _), Finset.mul_sum]
      unfold r_poly
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, map_sub, alg_C, Algebra.smul_def, v_mob, inv_pow]
      have hpow : (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c) ^ q.natDegree =
          (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c) ^ (q.natDegree - i) *
            (algebraMap (Polynomial QbarP) QbarFunP Polynomial.X - algebraMap QbarP QbarFunP c) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi_le]
      rw [hpow]
      have hXi := pow_ne_zero i hXc_ne
      field_simp [hXi]
    rw [hqev, mul_zero] at hr_rf
    exact hr_ne (RatFunc.algebraMap_injective QbarP (hr_rf.trans (map_zero _).symm))
  -- Lift `aeval u_mob` and `aeval v_mob` to `QbarFunP →ₐ[QbarP] QbarFunP`.
  let σ_poly : Polynomial QbarP →ₐ[QbarP] QbarFunP := Polynomial.aeval u_mob
  let τ_poly : Polynomial QbarP →ₐ[QbarP] QbarFunP := Polynomial.aeval v_mob
  have hσ_inj : ∀ p : Polynomial QbarP, p ≠ 0 → σ_poly p ≠ 0 := fun p hp h0 => hu_mob_tr ⟨p, hp, h0⟩
  have hτ_inj : ∀ p : Polynomial QbarP, p ≠ 0 → τ_poly p ≠ 0 := fun p hp h0 => hv_mob_tr ⟨p, hp, h0⟩
  let σ_hom : QbarFunP →+* QbarFunP :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial QbarP)) (g := σ_poly.toRingHom)
      (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (hσ_inj p (mem_nonZeroDivisors_iff_ne_zero.mp hp)))
  let τ_hom : QbarFunP →+* QbarFunP :=
    IsLocalization.lift (M := nonZeroDivisors (Polynomial QbarP)) (g := τ_poly.toRingHom)
      (fun ⟨p, hp⟩ => isUnit_iff_ne_zero.mpr (hτ_inj p (mem_nonZeroDivisors_iff_ne_zero.mp hp)))
  have hσ_alg : ∀ p : Polynomial QbarP, σ_hom (algebraMap (Polynomial QbarP) QbarFunP p) = σ_poly p :=
    fun p => IsLocalization.lift_eq _ p
  have hτ_alg : ∀ p : Polynomial QbarP, τ_hom (algebraMap (Polynomial QbarP) QbarFunP p) = τ_poly p :=
    fun p => IsLocalization.lift_eq _ p
  have hσ_C : ∀ a : QbarP, σ_hom (algebraMap QbarP QbarFunP a) = algebraMap QbarP QbarFunP a := by
    intro a; rw [← alg_C, hσ_alg]; simp [σ_poly, alg_C]
  have hτ_C : ∀ a : QbarP, τ_hom (algebraMap QbarP QbarFunP a) = algebraMap QbarP QbarFunP a := by
    intro a; rw [← alg_C, hτ_alg]; simp [τ_poly, alg_C]
  let σ_algHom : QbarFunP →ₐ[QbarP] QbarFunP := { σ_hom with commutes' := hσ_C }
  let τ_algHom : QbarFunP →ₐ[QbarP] QbarFunP := { τ_hom with commutes' := hτ_C }
  have hστ_id : ∀ z : QbarFunP, σ_algHom (τ_algHom z) = z := by
    intro z
    have hcomp : σ_hom.comp τ_hom = RingHom.id QbarFunP := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial QbarP))
      ext
      · simp only [RingHom.comp_apply, RingHom.id_apply, alg_C, hτ_C, hσ_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, hτ_alg, τ_poly,
          Polynomial.aeval_X, v_mob, map_inv₀, map_sub, hσ_C, hσ_alg, σ_poly, u_mob]
        simp [inv_inv]
    exact RingHom.congr_fun hcomp z
  have hτσ_id : ∀ z : QbarFunP, τ_algHom (σ_algHom z) = z := by
    intro z
    have hcomp : τ_hom.comp σ_hom = RingHom.id QbarFunP := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial QbarP))
      ext
      · simp only [RingHom.comp_apply, RingHom.id_apply, alg_C, hσ_C, hτ_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, hσ_alg, σ_poly,
          Polynomial.aeval_X, u_mob, map_add, map_inv₀, hτ_C, hτ_alg, τ_poly, v_mob]
        simp [inv_inv]
    exact RingHom.congr_fun hcomp z
  let σ : QbarFunP ≃ₐ[QbarP] QbarFunP :=
    AlgEquiv.ofAlgHom σ_algHom τ_algHom (AlgHom.ext hστ_id) (AlgHom.ext hτσ_id)
  have hx_σ : algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁) := by
    rw [hshift_alg A₁ hA₁_m, hshift_alg C₁ hC₁_m,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
    change σ_poly A₁ / σ_poly C₁ = σ_hom _ / σ_hom _
    rw [hσ_alg, hσ_alg]
  have hy_σ : algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C =
      σ (algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁) := by
    rw [hshift_alg B₁ hB₁_m, hshift_alg C₁ hC₁_m,
      mul_div_mul_left _ _ (pow_ne_zero m hX_rf_ne), map_div₀]
    change σ_poly B₁ / σ_poly C₁ = σ_hom _ / σ_hom _
    rw [hσ_alg, hσ_alg]
  have htr_σ : Transcendental QbarP
      (algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C) := by
    rw [hx_σ]
    intro ⟨q, hq0, hqev⟩
    apply hx₁_tr
    refine ⟨q, hq0, ?_⟩
    apply σ.injective
    rw [map_zero, ← hqev]
    exact (Polynomial.aeval_algHom_apply σ.toAlgHom _ q).symm
  have hadj_σ : IntermediateField.adjoin QbarP
      ({algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C} :
        Set QbarFunP) = ⊤ := by
    rw [hx_σ, hy_σ, eq_top_iff]
    intro z _
    set K_new := IntermediateField.adjoin QbarP
      ({σ (algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁),
        σ (algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁)} :
        Set QbarFunP)
    let K_pre : IntermediateField QbarP QbarFunP :=
      { carrier := {w | σ w ∈ K_new}
        add_mem' := fun ha hb => by change σ (_ + _) ∈ K_new; rw [map_add]; exact K_new.add_mem ha hb
        zero_mem' := by change σ 0 ∈ K_new; rw [map_zero]; exact K_new.zero_mem
        mul_mem' := fun ha hb => by change σ (_ * _) ∈ K_new; rw [map_mul]; exact K_new.mul_mem ha hb
        one_mem' := by change σ 1 ∈ K_new; rw [map_one]; exact K_new.one_mem
        inv_mem' := fun _ ha => by show σ (_⁻¹) ∈ K_new; rw [map_inv₀]; exact K_new.inv_mem ha
        algebraMap_mem' := fun a => by
          show σ (algebraMap QbarP QbarFunP a) ∈ K_new
          rw [AlgEquiv.commutes]; exact K_new.algebraMap_mem a }
    have hsub : IntermediateField.adjoin QbarP
        ({algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁,
          algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁} :
          Set QbarFunP) ≤ K_pre := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      rcases hw with rfl | rfl
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert _ _)
      · exact IntermediateField.subset_adjoin QbarP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hpre : σ.symm z ∈ K_pre := hsub (by rw [hadj₁]; trivial)
    change σ (σ.symm z) ∈ K_new at hpre
    simpa only [AlgEquiv.apply_symm_apply] using hpre
  have hon_σ : MvPolynomial.aeval
      ![algebraMap (Polynomial QbarP) QbarFunP A / algebraMap (Polynomial QbarP) QbarFunP C,
        algebraMap (Polynomial QbarP) QbarFunP B / algebraMap (Polynomial QbarP) QbarFunP C]
      (toAlgClosure g) = 0 := by
    rw [hx_σ, hy_σ]
    have hcomp : σ.toAlgHom.comp (MvPolynomial.aeval
        ![algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁,
          algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁]) =
        MvPolynomial.aeval
          ![σ (algebraMap (Polynomial QbarP) QbarFunP A₁ / algebraMap (Polynomial QbarP) QbarFunP C₁),
            σ (algebraMap (Polynomial QbarP) QbarFunP B₁ / algebraMap (Polynomial QbarP) QbarFunP C₁)] := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i <;> simp
    rw [← AlgHom.congr_fun hcomp (toAlgClosure g), AlgHom.comp_apply, hon₁, map_zero]
  -- Smoothness at `t = ∞`: `(∂_X F)(A_m, B_m, C_m) = F0₁.eval c ≠ 0`.
  have hinf_dX : MvPolynomial.eval ![A.coeff m, B.coeff m, C.coeff m]
      (MvPolynomial.pderiv 0 F) ≠ 0 := by
    rw [hshift_coeff_m A₁, hshift_coeff_m B₁, hshift_coeff_m C₁]
    have hcomp : (Polynomial.evalRingHom c).comp (MvPolynomial.aeval ![A₁, B₁, C₁]).toRingHom =
        MvPolynomial.eval ![A₁.eval c, B₁.eval c, C₁.eval c] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    rw [← RingHom.congr_fun hcomp (MvPolynomial.pderiv 0 F)]
    exact hF0c_ne
  obtain ⟨D_adj, hD_ne, hD_dvd, hD_deg, hD_ns⟩ :=
    exists_conductor_divisor_of_param rfl hd_pos hm_pos hA_deg hB_deg hC_deg hC_ne htr_σ hon_σ hinf_dX
  exact ⟨m, A, B, C, D_adj, t₀, hm_pos, hm_le_d, hA_deg, hB_deg, hC_deg_eq, hC_ne, hD_ne, hbp,
    htr_σ, hadj_σ, hon_σ, hCt₀, hx₀, hy₀, hD_ns t₀ x₀ y₀ hns hCt₀ hx₀ hy₀, hD_dvd, hD_deg⟩

end Smale5
