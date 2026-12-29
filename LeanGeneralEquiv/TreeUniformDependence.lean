import LeanGeneralEquiv.TreeConnections

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v w
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
theorem thresholdEvent_union
    (p : Draw Sigma Q rho → unitInterval)
    (s t : Finset (Draw Sigma Q rho)) :
    thresholdEvent p (s ∪ t) = thresholdEvent p s ∩ thresholdEvent p t := by
  ext ω
  change (∀ d ∈ s ∪ t, ω d < (p d : ℝ)) ↔
    (∀ d ∈ s, ω d < (p d : ℝ)) ∧ (∀ d ∈ t, ω d < (p d : ℝ))
  simp only [Finset.mem_union, or_imp, forall_and]

open Classical in
theorem measurableSet_thresholdEvent
    (p : Draw Sigma Q rho → unitInterval)
    (s : Finset (Draw Sigma Q rho)) : MeasurableSet (thresholdEvent p s) := by
  induction s using Finset.induction_on with
  | empty =>
      have h : thresholdEvent p ∅ = Set.univ := by
        ext ω
        change (∀ d ∈ (∅ : Finset (Draw Sigma Q rho)), ω d < (p d : ℝ)) ↔ True
        simp
      rw [h]
      exact MeasurableSet.univ
  | @insert d s hd ih =>
      have h : thresholdEvent p (insert d s) =
          {ω : Outcome Sigma Q rho | ω d < (p d : ℝ)} ∩ thresholdEvent p s := by
        ext ω
        change (∀ e ∈ insert d s, ω e < (p e : ℝ)) ↔
          ω d < (p d : ℝ) ∧ (∀ e ∈ s, ω e < (p e : ℝ))
        simp
      rw [h]
      exact (measurableSet_lt (measurable_pi_apply d) measurable_const).inter ih

theorem measurableSet_uniformEvent
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (s : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho))) :
    MeasurableSet (uniformEvent K selected s) :=
  measurableSet_thresholdEvent _ _

open Classical in
theorem uniformEvent_inter
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (s t : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho))) :
    uniformEvent K selected s ∩ uniformEvent K selected t =
      uniformEvent K selected (s ∪ t) := by
  unfold uniformEvent
  rw [Finset.image_union, thresholdEvent_union]

open Classical in
theorem uniform_dependent_events
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    {J : Type w} [DecidableEq J]
    (s t : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho)))
    (v v' : ℝ) (hv : 0 < v) (hv' : 0 < v')
    (hs : TreeProcess.weight K s * v = 1)
    (ht : TreeProcess.weight K t * v' = 1)
    (D : Finset J)
    (forest : J → Tree (CanonicalSite Sigma Q rho) rho)
    (hfront : TreeProcess.SharedFrontier K s t D forest) :
    (law : Measure (Outcome Sigma Q rho)).real
        (uniformEvent K selected s ∩ uniformEvent K selected t) ≤
      1 / (v * v') * ∏ z ∈ D, K.R (TreeProcess.root (forest z)) := by
  have heq :
      (law : Measure (Outcome Sigma Q rho)).real
          (uniformEvent K selected s ∩ uniformEvent K selected t) =
        (TreeProcess.law K).real (TreeProcess.event s ∩ TreeProcess.event t) := by
    rw [uniformEvent_inter, uniformEvent_probability,
      TreeProcess.event_inter, TreeProcess.probability_event]
  rw [heq]
  exact TreeProcess.dependent_events K s t v v' hv hv' hs ht D forest hfront

open Classical in
theorem uniform_dependent
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    {J : Type w} [DecidableEq J]
    (t t' : Tree (CanonicalSite Sigma Q rho) rho)
    (ht : TreeProcess.WellFormed K t) (ht' : TreeProcess.WellFormed K t')
    (D : Finset J)
    (forest : J → Tree (CanonicalSite Sigma Q rho) rho)
    (hfront : TreeProcess.SharedFrontier K
      (TreeProcess.support t) (TreeProcess.support t') D forest) :
    (law : Measure (Outcome Sigma Q rho)).real
        (uniformEvent K selected (TreeProcess.support t) ∩
          uniformEvent K selected (TreeProcess.support t')) ≤
      1 / (K.R (TreeProcess.root t) * K.R (TreeProcess.root t')) *
        ∏ z ∈ D, K.R (TreeProcess.root (forest z)) :=
  uniform_dependent_events K selected _ _ _ _ (K.R_pos _) (K.R_pos _)
    (TreeProcess.support_balance K t ht) (TreeProcess.support_balance K t' ht')
    D forest hfront

open Classical in
theorem uniform_hat_dependent
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    {J : Type w} [DecidableEq J]
    (t t' : Tree (CanonicalSite Sigma Q rho) rho)
    (ht : TreeProcess.WellFormed K t) (ht' : TreeProcess.WellFormed K t')
    (D : Finset J)
    (forest : J → Tree (CanonicalSite Sigma Q rho) rho)
    (hfront : TreeProcess.SharedFrontier K
      (TreeProcess.hatSupport t) (TreeProcess.hatSupport t') D forest) :
    (law : Measure (Outcome Sigma Q rho)).real
        (uniformEvent K selected (TreeProcess.hatSupport t) ∩
          uniformEvent K selected (TreeProcess.hatSupport t')) ≤
      1 / (K.m (TreeProcess.root t) * K.m (TreeProcess.root t')) *
        ∏ z ∈ D, K.R (TreeProcess.root (forest z)) :=
  uniform_dependent_events K selected _ _ _ _ (K.m_pos _) (K.m_pos _)
    (TreeProcess.hatSupport_balance K t ht) (TreeProcess.hatSupport_balance K t' ht')
    D forest hfront

end EquivalenceCounting.TreeAlgorithm
