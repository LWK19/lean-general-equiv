import LeanGeneralEquiv.TreeConnections
import LeanGeneralEquiv.TreeMeasurability
import LeanGeneralEquiv.TreeSampleBudget

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

theorem processState_fold_of_aborted
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q)
    (acc : RunState Sigma Q rho) (hacc : acc.aborted = true) :
    schedule.foldl (processState M P ω) acc = acc := by
  induction schedule with
  | nil => rfl
  | cons q qs ih =>
      have hstep : processState M P ω acc q = acc := by simp [processState, hacc]
      simpa only [List.foldl_cons, hstep] using ih

theorem capped_aborted_of_unbounded_large
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q)
    (acc : RunState Sigma Q rho)
    (hacc : acc.aborted = false) (hcount : acc.numberSamples < P.budget)
    (hlarge : P.budget ≤
      (schedule.foldl (unboundedStateStep M P ω) acc).numberSamples) :
    (schedule.foldl (processState M P ω) acc).aborted = true := by
  revert hacc hcount hlarge
  induction schedule generalizing acc with
  | nil =>
      intro hacc hcount hlarge
      exact False.elim ((Nat.not_le_of_lt hcount) hlarge)
  | cons q qs ih =>
      intro hacc hcount hlarge
      let next := unboundedStateStep M P ω acc q
      by_cases hnext : P.budget ≤ next.numberSamples
      · have hnext' : P.budget ≤ acc.numberSamples +
            ∑ r ∈ Finset.range P.alpha,
              ((estimateAndSample M P ω acc.env q).S r).card := hnext
        have habort : (processState M P ω acc q).aborted = true := by
          simp [processState, hacc, hnext']
        change (qs.foldl (processState M P ω) (processState M P ω acc q)).aborted = true
        rw [processState_fold_of_aborted M P ω qs _ habort]
        exact habort
      · have hnextsmall : next.numberSamples < P.budget := Nat.lt_of_not_ge hnext
        have hnot : ¬ P.budget ≤ acc.numberSamples +
            ∑ r ∈ Finset.range P.alpha,
              ((estimateAndSample M P ω acc.env q).S r).card := hnext
        have hstep : processState M P ω acc q = next := by
          simp [processState, unboundedStateStep, next, hacc, hnot]
        change (qs.foldl (processState M P ω) (processState M P ω acc q)).aborted = true
        rw [hstep]
        exact ih next rfl hnextsmall hlarge

theorem core_aborted_of_large
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (hbudget : 0 < P.budget)
    (hlarge : P.budget ≤ (unboundedState M P ω).numberSamples) :
    (core M P ω).aborted = true := by
  exact capped_aborted_of_unbounded_large M P ω M.schedule initialRunState rfl hbudget hlarge

theorem core_aborted_iff_large
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (hbudget : 0 < P.budget) :
    (core M P ω).aborted = true ↔ P.budget ≤ (unboundedState M P ω).numberSamples := by
  constructor
  · intro habort
    by_contra hnot
    have hsmall := Nat.lt_of_not_ge hnot
    have heq : core M P ω = unboundedState M P ω :=
      capped_eq_unbounded_of_small M P ω M.schedule initialRunState rfl hsmall
    have hfalse : (unboundedState M P ω).aborted = false :=
      unbounded_not_aborted M P ω M.schedule initialRunState rfl
    rw [heq, hfalse] at habort
    cases habort
  · exact core_aborted_of_large M P ω hbudget

theorem coreEstimate_eq_if_small
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (hbudget : 0 < P.budget) :
    coreEstimate M P ω =
      if (unboundedState M P ω).numberSamples < P.budget
      then uncappedEstimate M P ω else 0 := by
  by_cases hsmall : (unboundedState M P ω).numberSamples < P.budget
  · rw [ite_eq_left hsmall]
    exact coreEstimate_eq_uncapped_of_small M P ω hsmall
  · rw [ite_eq_right hsmall]
    have habort := core_aborted_of_large M P ω hbudget (Nat.le_of_not_gt hsmall)
    simp [coreEstimate, habort]

theorem coreEstimate_measurable_of_count
    (M : Specification Sigma Q rho) (P : Parameters) (hbudget : 0 < P.budget)
    (hcount : Measurable (fun ω : Outcome Sigma Q rho =>
      ((unboundedState M P ω).numberSamples : ℝ))) :
    Measurable (coreEstimate M P) := by
  classical
  have hset : MeasurableSet {ω : Outcome Sigma Q rho |
      (unboundedState M P ω).numberSamples < P.budget} := by
    have h := measurableSet_lt hcount
      (measurable_const : Measurable (fun _ : Outcome Sigma Q rho => (P.budget : ℝ)))
    simpa only [Nat.cast_lt] using h
  have hN : Measurable (uncappedEstimate M P) :=
    (uncappedEnvironment_measurable M P).1 M.final
  have heq : coreEstimate M P =
      (fun ω => if (unboundedState M P ω).numberSamples < P.budget
        then uncappedEstimate M P ω else 0) :=
    funext (fun ω => coreEstimate_eq_if_small M P ω hbudget)
  rw [heq]
  exact Measurable.ite hset hN
    (measurable_const :
      Measurable (fun _ : Outcome Sigma Q rho => (0 : ℝ)))

theorem coreEstimate_measurable
    (M : Specification Sigma Q rho) (P : Parameters) (hbudget : 0 < P.budget) :
    Measurable (coreEstimate M P) :=
  coreEstimate_measurable_of_count M P hbudget (unboundedState_count_measurable M P)

end EquivalenceCounting.TreeAlgorithm
