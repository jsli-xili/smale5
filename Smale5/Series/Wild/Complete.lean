/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Wild.Truncation
import Smale5.Series.Wild.Valuation
import Smale5.Series.TameWildSplit

/-! # The general-degree wild estimate, with explicit constants C = 1, e = 3 and B = 1 -/
set_option autoImplicit false
namespace Smale5
open IsDedekindDomain NumberField WildBranches TameBranches

theorem wild_formal_root_bound
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} (c : ℕ → ℕ → K) (y : ℕ → K)
    (hw : v.valuation K (d.factorial : K) < 1)
    (hm : IsMonicSeries c d)
    (hint : ∀ j i, v.valuation K (c j i) ≤ 1)
    (hne : seriesDiscCoeff c d ν ≠ 0)
    (hlow : ∀ i < ν, seriesDiscCoeff c d i = 0)
    (hmax : ∀ i, v.valuation K (seriesDiscCoeff c d i) ≤ v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (n : ℕ) :
    v.valuation K (y n) * (v.valuation K ((d.factorial : K)^((d+ν+1)^3)))^n ≤ 1 := by
  obtain ⟨p,hp,hpd,hpv⟩ := exists_prime_le_val_lt_one_of_factorial_lt_one (v.valuation K) hw
  have hc (j i : ℕ) : v.valuation K (PowerSeries.coeff i ((powerSeriesBivPoly c d).coeff j)) ≤ 1 := by
    rw [powerSeriesBivPoly_coeff]
    split
    · rw [PowerSeries.coeff_mk]; exact hint j i
    · simp
  have he := wild_formal (v.valuation K) (ν := ν) hw hp hpv hpd
    (powerSeriesBivPoly_monic hm) (powerSeriesBivPoly_natDegree_eq hm) hc
    (by rw [resultant_coefficient]; exact hne)
    (fun i hi => by rw [resultant_coefficient]; exact hlow i hi)
    (fun i => by rw [resultant_coefficient,resultant_coefficient]; exact hmax i)
    (root_of_all_truncations c d y hroot) n
  rwa [PowerSeries.coeff_mk] at he

theorem wildSingleCluster_all : WildSingleClusterHyp := by
  refine ⟨1,3,?_⟩
  intro K _ _ v d ν c y _ hw hm hint _ _ _ hne hlow hmax hroot
  refine ⟨1,fun n => ?_⟩
  rw [one_mul]
  exact wild_formal_root_bound v c y hw hm hint hne hlow hmax hroot n

end Smale5
