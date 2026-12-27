/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Smale5.Arithmetic.FactorHeightBound
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # A smooth rational point and absolute irreducibility

Take the product of the distinct conjugates of any geometric divisor that
does not vanish at the point. This product is rational and divides a power
of the original polynomial. Since the latter is irreducible and vanishes
at the point, the product must be a unit. The product rule now rules out
a factorization into two nonunits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Smale5
namespace OrbitProduct

open MvPolynomial

private abbrev K := AlgebraicNumbers
private abbrev Aut := K ≃ₐ[ℚ] K
private abbrev Poly := MvPolynomial (Fin 2) K
private abbrev RatPoly := MvPolynomial (Fin 2) ℚ
private abbrev emb := algebraMap ℚ K
private abbrev extend : RatPoly →+* Poly := MvPolynomial.map emb
private abbrev act (s : Aut) : Poly →+* Poly :=
  MvPolynomial.map (s : K →+* K)

private theorem finite_images (p : Poly) :
    (Set.range fun s : Aut => act s p).Finite := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    let roots := ((minpoly ℚ c).aroots K).toFinset
    refine ((roots.finite_toSet).image (MvPolynomial.C (σ := Fin 2))).subset ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨s c, ?_, (MvPolynomial.map_C (σ := Fin 2) (s : K →+* K) c).symm⟩
    change s c ∈ roots
    unfold roots
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c),
      by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  | add p q hp hq =>
    refine (Set.Finite.image2 (· + ·) hp hq).subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, _, ⟨s, rfl⟩, (map_add _ _ _).symm⟩
  | mul_X p i hp =>
    refine (hp.image (fun q => q * MvPolynomial.X i)).subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, by simp [act]⟩

private def images (p : Poly) := (finite_images p).toFinset

private theorem image_iff {p q : Poly} :
    q ∈ images p ↔ ∃ s : Aut, act s p = q :=
  Set.Finite.mem_toFinset _

private theorem compose (s t : Aut) (p : Poly) :
    act (t.trans s) p = act s (act t p) := by
  unfold act
  rw [MvPolynomial.map_map]
  rfl

private theorem stable (p : Poly) (s : Aut) :
    act s (∏ q ∈ images p, q) = ∏ q ∈ images p, q := by
  rw [map_prod]
  refine Finset.prod_bij (fun q _ => act s q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨t, rfl⟩ := image_iff.mp hq
    exact image_iff.mpr ⟨t.trans s, compose s t p⟩
  · intro q _ r _ e
    exact MvPolynomial.map_injective (s : K →+* K) s.injective e
  · intro q hq
    obtain ⟨t, rfl⟩ := image_iff.mp hq
    refine ⟨_, image_iff.mpr ⟨t.trans s.symm, rfl⟩, ?_⟩
    rw [compose s.symm t]
    exact (mapEquiv (Fin 2) (s : K ≃+* K)).apply_symm_apply (act t p)

private theorem descend (p : Poly) (hp : ∀ s, act s p = p) :
    ∃ r : RatPoly, extend r = p := by
  classical
  have coeffs (i : Fin 2 →₀ ℕ) : ∃ c : ℚ, emb c = p.coeff i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (p.coeff i)).mpr
    intro s
    exact (MvPolynomial.coeff_map (s : K →+* K) p i).symm.trans
      (congrArg (fun z : Poly => z.coeff i) (hp s))
  choose c hc using coeffs
  refine ⟨∑ i ∈ p.support, MvPolynomial.monomial i (c i), ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ =>
    (MvPolynomial.map_monomial emb i (c i)).trans
      (congrArg (MvPolynomial.monomial i) (hc i))).trans p.as_sum.symm

private theorem stable_extend (p : RatPoly) (s : Aut) : act s (extend p) = extend p := by
  unfold act extend
  rw [MvPolynomial.map_map]
  exact congrArg (fun j : ℚ →+* K => MvPolynomial.map j p)
    (RingHom.ext fun x => s.commutes x)

private theorem unit_of_nonvanishing {p : RatPoly} (hp : Irreducible p)
    (v : Fin 2 → ℚ) (hv : MvPolynomial.eval v p = 0)
    {u : Poly} (hu : u ∣ extend p)
    (huv : MvPolynomial.eval (emb ∘ v) u ≠ 0) : IsUnit u := by
  classical
  let N := ∏ q ∈ images u, q
  have nh : MvPolynomial.eval (emb ∘ v) N ≠ 0 := by
    unfold N
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro q hq
    obtain ⟨s, rfl⟩ := image_iff.mp hq
    have e := MvPolynomial.map_eval (s : K →+* K) (emb ∘ v) u
    have hs : (s : K →+* K) ∘ (emb ∘ v) = emb ∘ v := funext fun i => s.commutes (v i)
    rw [hs] at e
    intro h
    exact huv ((map_eq_zero_iff (s : K →+* K) s.injective).mp (e.trans h))
  have divides : N ∣ extend p ^ (images u).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨s, rfl⟩ := image_iff.mp hq
    exact stable_extend p s ▸ map_dvd (act s) hu
  obtain ⟨v', hv'⟩ := divides
  have n0 : N ≠ 0 := fun h => nh (by rw [h, map_zero])
  have fixed_v (s : Aut) : act s v' = v' := by
    apply mul_left_cancel₀ n0
    have hs : act s N = N := stable u s
    calc
      _ = act s (N * v') := by rw [map_mul, hs]
      _ = N * v' := by rw [← hv', map_pow, stable_extend]
  obtain ⟨r, hr⟩ := descend N (stable u)
  obtain ⟨t, ht⟩ := descend v' fixed_v
  have hd : r ∣ p ^ (images u).card := by
    refine ⟨t, MvPolynomial.map_injective emb emb.injective ?_⟩
    change extend _ = extend _
    rw [map_pow, map_mul, hr, ht, hv']
  have hr_unit : IsUnit r := by
    obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp.prime _).mp hd
    cases i with
    | zero => exact hi.isUnit_iff.mpr (by simp)
    | succ i =>
      have hpr : p ∣ r := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero i)) hi.dvd'
      have hn := map_dvd (MvPolynomial.eval v) hpr
      rw [hv, zero_dvd_iff] at hn
      exfalso
      apply nh
      rw [← hr]
      exact (MvPolynomial.map_eval emb v r).symm.trans (by rw [hn, map_zero])
  have uu : u ∣ N := by
    apply Finset.dvd_prod_of_mem (fun q : Poly => q)
    exact image_iff.mpr ⟨AlgEquiv.refl, MvPolynomial.map_id _⟩
  exact isUnit_of_dvd_unit uu (hr ▸ hr_unit.map extend)

private theorem geometric (p : RatPoly) (v : Fin 2 → ℚ) (hp : Irreducible p)
    (hv : MvPolynomial.eval v p = 0)
    (i : Fin 2) (hs : MvPolynomial.eval v (pderiv i p) ≠ 0) :
    Irreducible (extend p) := by
  let w := emb ∘ v
  have zero : MvPolynomial.eval w (extend p) = 0 :=
    (MvPolynomial.map_eval emb v p).symm.trans (by rw [hv, map_zero])
  have smooth : MvPolynomial.eval w (pderiv i (extend p)) ≠ 0 := by
    unfold w extend
    rw [MvPolynomial.pderiv_map, ← MvPolynomial.map_eval]
    exact (map_ne_zero_iff emb emb.injective).mpr hs
  refine ⟨fun h => (h.map (MvPolynomial.eval w)).ne_zero zero, ?_⟩
  intro u r he
  by_cases hu : MvPolynomial.eval w u = 0
  · right
    apply unit_of_nonvanishing hp v hv (dvd_of_mul_left_eq _ he.symm)
    intro hr
    apply smooth
    rw [he, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hu, hr]
    simp
  · exact Or.inl (unit_of_nonvanishing hp v hv (dvd_of_mul_right_eq _ he.symm) hu)

end OrbitProduct

/-- A rational smooth point on a rationally irreducible plane curve ensures
that the curve stays irreducible over the algebraic closure. -/
theorem isAbsIrreducible_of_nonsingular_rat_point (f : IntBivPoly)
    (hirr : Irreducible (toQ f)) (a b : ℚ)
    (hP : MvPolynomial.eval ![a, b] (toQ f) = 0)
    (hns : MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 0 (toQ f)) ≠ 0 ∨
      MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1 (toQ f)) ≠ 0) :
    IsAbsIrreducible f := by
  have coe : OrbitProduct.extend (toQ f) = toAlgClosure f := by
    unfold OrbitProduct.extend toQ toAlgClosure
    rw [MvPolynomial.map_map]
    congr 1
  rw [IsAbsIrreducible, ← coe]
  exact hns.elim (OrbitProduct.geometric _ _ hirr hP 0)
    (OrbitProduct.geometric _ _ hirr hP 1)

end Smale5
