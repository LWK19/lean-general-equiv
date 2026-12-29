import LeanGeneralEquiv.TreeEstimateCorrectness
import LeanGeneralEquiv.TreeSampleBudget
import LeanGeneralEquiv.TreeCapping
import LeanGeneralEquiv.TreeParameters
import LeanGeneralEquiv.TreeUnroll

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

theorem success_of_failure
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E : Set Ω) (delta : ℝ)
    (hfailure : TreeProcess.Concentration.prob ν Eᶜ ≤ delta) :
    1 - delta ≤ TreeProcess.Concentration.prob ν E := by
  have hsum := TreeProcess.Concentration.prob_union_le ν E Eᶜ
  rw [Set.union_compl_self] at hsum
  have huniv : TreeProcess.Concentration.prob ν Set.univ = 1 := by
    simp only [TreeProcess.Concentration.prob, measure_univ, ENNReal.toReal_one]
  rw [huniv] at hsum
  linarith

/-- All stored estimates are accurate, before applying the sample budget. -/
def GoodEstimates (M : Specification Sigma Q rho) (P : Parameters) :
    Set (Outcome Sigma Q rho) :=
  {ω | ∀ q, (uncappedEnvironment M P ω q).N ∈
    Set.Icc ((1 - P.epsilon) * (stateClassCount M q : ℝ))
      ((1 + P.epsilon) * (stateClassCount M q : ℝ))}

theorem measurableSet_goodEstimates
    (M : Specification Sigma Q rho) (P : Parameters) :
    MeasurableSet (GoodEstimates M P) := by
  let : Finite Q := M.automaton.finiteStates
  let : Fintype Q := Fintype.ofFinite Q
  have heq : GoodEstimates M P =
      ⋂ q : Q, (fun ω : Outcome Sigma Q rho => (uncappedEnvironment M P ω q).N) ⁻¹'
        Set.Icc ((1 - P.epsilon) * (stateClassCount M q : ℝ))
          ((1 + P.epsilon) * (stateClassCount M q : ℝ)) := by
    ext ω
    simp only [GoodEstimates, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact MeasurableSet.iInter (fun q => measurableSet_Icc.preimage
    ((uncappedEnvironment_measurable M P).1 q))

theorem goodEstimates_compl
    (M : Specification Sigma Q rho) (P : Parameters) :
    (GoodEstimates M P)ᶜ = actualEstimateFailure M P (stateClassCount M) := by
  ext ω
  change (¬ ∀ q, (uncappedEnvironment M P ω q).N ∈ _) ↔
    ∃ q ∈ M.schedule, (uncappedEnvironment M P ω q).N ∉ _
  constructor
  · intro h
    obtain ⟨q, hq⟩ := not_forall.mp h
    exact ⟨q, M.schedule_complete q, hq⟩
  · rintro ⟨q, hq, hbad⟩ hgood
    exact hbad (hgood q)

/-- Probability correctness of the capped tree sampler with its public
    parameters. Growth profiles are bounded over the sizes of its states. -/
theorem standard_core_correct
    (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) (hdeltaOne : delta < 1)
    (hAq : ∀ q, growthA (M.size q) ≤ A)
    (hBq : ∀ q, growthB (M.size q) ≤ B) :
    let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta
    TreeProcess.Concentration.prob (law : Measure (Outcome Sigma Q rho))
      {ω | coreEstimate M P ω ∉
        Set.Icc ((1 - P.epsilon) * (stateClassCount M M.final : ℝ))
          ((1 + P.epsilon) * (stateClassCount M M.final : ℝ))} ≤ 3 / 16 := by
  let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
    A B epsilon delta
  have hA : 1 ≤ A := (hgrowth.1 _).trans (hAq M.final)
  have hB : 1 ≤ B := (hgrowth.2.1 _).trans (hBq M.final)
  obtain ⟨hε, hhalf, hεle, hβ, hγ, hκ, hα, hξ, hbudget0⟩ :=
    standardParameters_valid (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta (M.size_pos M.final) (specification_schedule_length_pos M)
      (specification_sigmaCard_pos M) hA hB heps hdelta hdeltaOne
  have hεOne : P.epsilon < 1 := by linarith
  have hbad : TreeProcess.Concentration.prob (law : Measure (Outcome Sigma Q rho))
      (GoodEstimates M P)ᶜ ≤ 1 / 16 := by
    rw [goodEstimates_compl]
    exact standard_actual_estimate_failure_le M hcongr hgrowth A B epsilon delta
      heps hAq hBq
  have hbudget : 16 * ((M.schedule.length : ℝ) * (P.alpha : ℝ) *
      (P.kappa : ℝ) / (1 - P.epsilon)) ≤ (P.budget : ℝ) := by
    have h := standardParameters_budget_lower (M.size M.final) M.schedule.length
      (Nat.card Sigma) rho A B epsilon delta
    convert h using 1 ; dsimp only [P] ; simp only [div_eq_mul_inv] ; ring
  apply actual_core_failure_of_good_histories M P hcongr hβ hγ hκ
    (GoodEstimates M P) (measurableSet_goodEstimates M P) hεOne _
  · intro ω hω
    exact hω M.final
  · intro ω hω q
    rw [canonicalBank_card]
    exact (hω q).1
  · exact hbad
  · exact hbudget0
  · exact hbudget

/-- The implemented main algorithm returns a relative epsilon approximation
    with failure probability at most delta. All sampling, dependence, history,
    sample-budget, and amplification facts are discharged by earlier proofs. -/
theorem main_correct
    (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) (hdeltaOne : delta < 1)
    (hAq : ∀ q, growthA (M.size q) ≤ A)
    (hBq : ∀ q, growthB (M.size q) ≤ B) :
    TreeProcess.Concentration.prob (runsLaw : Measure (RunOutcomes Sigma Q rho))
      {ω | main M (M.size M.final) A B epsilon delta ω ∉
        Set.Icc ((1 - epsilon) * (stateClassCount M M.final : ℝ))
          ((1 + epsilon) * (stateClassCount M M.final : ℝ))} ≤ delta := by
  let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
    A B epsilon delta
  have hA : 1 ≤ A := (hgrowth.1 _).trans (hAq M.final)
  have hB : 1 ≤ B := (hgrowth.2.1 _).trans (hBq M.final)
  have hbudget : 0 < P.budget :=
    (standardParameters_valid (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta (M.size_pos M.final) (specification_schedule_length_pos M)
      (specification_sigmaCard_pos M) hA hB heps hdelta hdeltaOne).2.2.2.2.2.2.2.2
  apply main_failure_of_core_bound M (M.size M.final) A B epsilon delta
    (stateClassCount M M.final : ℝ) (Nat.ne_of_gt (M.size_pos M.final)) hdelta
    (Nat.cast_nonneg _)
  · exact measurableSet_Icc.compl.preimage (coreEstimate_measurable M P hbudget)
  · exact standard_core_correct M hcongr hgrowth A B epsilon delta
      heps hdelta hdeltaOne hAq hBq

end EquivalenceCounting.TreeAlgorithm
