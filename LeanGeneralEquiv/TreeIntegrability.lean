import LeanGeneralEquiv.TreeMeasurability
import LeanGeneralEquiv.TreeBounds
import LeanGeneralEquiv.TreeAdaptiveCorrectness

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

theorem adaptiveWeight_memLp
    (M : Specification Sigma Q rho) (P : Parameters)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    MemLp (adaptiveWeight M P q r t) 2 law := by
  apply MemLp.of_bound (adaptiveWeight_measurable M P q r t).aestronglyMeasurable
    (deterministicBound M q : ℝ)
  exact Filter.Eventually.of_forall (fun ω => by
    simpa only [adaptiveWeight, Real.norm_eq_abs] using
      uncapped_weighted_membership_bound M P hbeta hgamma hkappa q r t ω)

theorem adaptiveWeight_integrable
    (M : Specification Sigma Q rho) (P : Parameters)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    Integrable (adaptiveWeight M P q r t) law :=
  (adaptiveWeight_memLp M P hbeta hgamma hkappa q r t).integrable (by norm_num)

/-- Exact unbiasedness of the implemented adaptive sampler, with its analytic
    facts discharged rather than supplied as premises. -/
theorem adaptiveWeight_expectation
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (∫ ω, adaptiveWeight M P q r t ω ∂law) = 1 :=
  adaptiveWeight_integral_one M P hcongr (adaptiveWeight_measurable M P)
    (adaptiveWeight_integrable M P hbeta hgamma hkappa) q r t hfirst

end EquivalenceCounting.TreeAlgorithm
