/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Smale5.Paper.OneCoordinate
import Smale5.Paper.QuadraticPair
import Smale5.Paper.Conclusions

/-! # The two substitutions in Section 2 -/
set_option autoImplicit false
namespace Smale5.Paper

def recoveryBound (n : ℕ) := 8*(10*(n+1)^2+1)^2

/-- Apply the two substitutions from the manuscript. No input height bound
is imposed on x or y. Here I stands for I₁(X,Z), and g for F₀(X,Y). -/
theorem two_substitutions {g I : IntBivPoly} {n : ℕ}
    {x y z : RatFunc AlgebraicNumbers}
    (hg : g ≠ 0) (hd : g.totalDegree ≤ n) (hh : (maxCoeff2 g).size ≤ n)
    (hi : I ≠ 0) (hid : I.totalDegree ≤ n) (hih : (maxCoeff2 I).size ≤ n)
    (hx : ∃ t, x = extendRat t) (hy : ∃ t, y = extendRat t)
    (htx : Transcendental AlgebraicNumbers x) (htz : Transcendental AlgebraicNumbers z)
    (hz : ShortFraction z n)
    (hon : MvPolynomial.aeval ![x,z] (toAlgClosure I) = 0)
    (hxy : MvPolynomial.aeval ![x,y] (toAlgClosure g) = 0) :
    ShortFraction x (recoveryBound n) ∧ ShortFraction y (recoveryBound (recoveryBound n)) := by
  have hx' : ShortFraction x (recoveryBound n) :=
    (coordinate_relation hi hid hih hx htz hz hon).recover
  have hle : n ≤ recoveryBound n := by
    have h (u : ℕ) : u ≤ 8*(u+1)^2 := by nlinarith only
    exact (show n ≤ 10*(n+1)^2 by nlinarith only).trans (h _)
  exact ⟨hx',(coordinate_relation ((map_ne_zero_iff _ swapXY.injective).mpr hg)
    ((totalDegree_swapXY g).le.trans (hd.trans hle))
    ((Nat.size_le_size (maxCoeff2_swapXY g)).trans (hh.trans hle)) hy htx hx' ((aeval_swap_coordinates g x y).trans hxy)).recover⟩

end Smale5.Paper
