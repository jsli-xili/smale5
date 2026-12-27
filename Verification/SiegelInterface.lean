import Smale5.Rational.Conclusions
import Statements.EffectiveMordellSharp

-- Check the conversion against the original statement. The theorem itself is imported by Smale5.MainTheorems.
set_option autoImplicit false
namespace Smale5.BridgeCheck

theorem same_siegel :
    EffectiveMordellSharpSiegel =
      EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel := rfl

theorem from_all_degrees (given : EffectiveMordellSharp.AllDegrees) :
    Theorem1Statement ∧ Theorem2Statement ∧ Corollary3Statement ∧ Paper.MachineClaims :=
  Paper.all_via_lemma4 (quantitativeSiegelHyp_of_effectiveMordellSharp
    (same_siegel.mpr given.2))

#check from_all_degrees
#print axioms Smale5.BridgeCheck.same_siegel
#print axioms Smale5.BridgeCheck.from_all_degrees
end Smale5.BridgeCheck
