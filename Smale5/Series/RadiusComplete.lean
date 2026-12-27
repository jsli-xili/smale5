/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Series.Tame.Complete
import Smale5.Series.Wild.Complete

/-! # A single coefficient estimate valid at every finite place -/
set_option autoImplicit false
namespace Smale5
open IsDedekindDomain NumberField

theorem formal_root_cubic_bound
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {d ν : ℕ} (hd : 1 ≤ d) (c : ℕ → ℕ → K) (y : ℕ → K)
    (htop : ∀ i, c d i = if i = 0 then 1 else 0)
    (habove : ∀ j > d, ∀ i, c j i = 0)
    (hint : ∀ j i, v.valuation K (c j i) ≤ 1)
    (hne : seriesDiscCoeff c d ν ≠ 0)
    (hlow : ∀ i < ν, seriesDiscCoeff c d i = 0)
    (hmax : ∀ i, v.valuation K (seriesDiscCoeff c d i) ≤ v.valuation K (seriesDiscCoeff c d ν))
    (hroot : ∀ M, (Polynomial.X : Polynomial K) ^ M ∣ (bivTrunc c M d).eval (seqTrunc y M))
    (n : ℕ) :
    v.valuation K (y n) * (v.valuation K ((d.factorial : K)^((d+ν+1)^3)))^n ≤ 1 := by
  rcases (val_natCast_le_one (v.valuation K) d.factorial).eq_or_lt with ht|hw
  · rw [map_pow,ht,one_pow,one_pow,mul_one]
    exact tame_formal_root_integral v hd c y ht htop habove hint hne hlow hmax hroot n
  · exact wild_formal_root_bound v c y hw ⟨htop,habove⟩ hint hne hlow hmax hroot n

theorem seriesUnitDiscRadius_all : SeriesUnitDiscRadiusHyp := by
  refine ⟨1,3,?_⟩
  intro K _ _ v d ν c y hd hm hint hne hlow hmax hroot
  refine ⟨1,fun n => ?_⟩
  rw [one_mul]
  exact formal_root_cubic_bound v hd c y hm.1 hm.2 hint hne hlow hmax hroot n

theorem normalizedSingleCluster_all : NormalizedSingleClusterHyp := by
  refine ⟨1,3,?_⟩
  intro K _ _ v d ν c y hd hm hint _ _ _ hne hlow hmax hroot
  refine ⟨1,fun n => ?_⟩
  rw [one_mul]
  exact formal_root_cubic_bound v (by omega) c y hm.1 hm.2 hint hne hlow hmax hroot n

end Smale5
