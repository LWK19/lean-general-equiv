import LeanGeneralEquiv.TreeRAS

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeOccurrence

universe u v
variable {Sigma : Type u} {Q : Type v} {rho n : Nat}

open Classical in
noncomputable def inputTrees (T : TreeAutomaton Sigma Q rho) (n : Nat) :
    Finset (Tree Sigma rho) := by
  letI : Finite Sigma := T.finiteLabels
  exact (TreeFinite.treesOfSize n).filter (fun t => t ∈ T.language)

theorem mem_inputTrees (T : TreeAutomaton Sigma Q rho) (n : Nat)
    (t : Tree Sigma rho) : t ∈ inputTrees T n ↔ t ∈ T.Ln n := by
  let : Finite Sigma := T.finiteLabels
  simp only [inputTrees, Finset.mem_filter, TreeFinite.mem_treesOfSize,
    TreeAutomaton.Ln, Set.mem_ofPred_eq]
  exact and_comm

noncomputable def inputClassCount (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (n : Nat) : Nat :=
  classCount E (inputTrees T n)

theorem inputClassCount_of_empty (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (h : ¬ (T.Ln n).Nonempty) :
    inputClassCount T E n = 0 := by
  have heq : inputTrees T n = ∅ := by
    ext t
    constructor
    · intro ht
      exact False.elim (h ⟨t, (mem_inputTrees T n t).mp ht⟩)
    · intro ht
      simp at ht
  simp only [inputClassCount, heq, classCount, Finset.image_empty,
    Finset.card_empty]

theorem languageSpecification_count
    (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal T) n)) E O)
    (t : Tree Sigma rho) (ht : t ∈ T.Ln n) :
    let M := languageSpecification T E O oracle t ht
    TreeAlgorithm.stateClassCount M M.final = inputClassCount T E n := by
  let M := languageSpecification T E O oracle t ht
  have hbank : TreeFinite.acceptedTrees M M.final = inputTrees T n := by
    ext u
    rw [TreeFinite.mem_acceptedTrees, mem_inputTrees]
    exact languageSpecification_accepts_iff T E O oracle t ht u
  change classCount E (TreeFinite.acceptedTrees M M.final) =
    classCount E (inputTrees T n)
  rw [hbank]

theorem languageSpecification_final_size
    (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal T) n)) E O)
    (t : Tree Sigma rho) (ht : t ∈ T.Ln n) :
    let M := languageSpecification T E O oracle t ht
    M.size M.final = n := by
  let M := languageSpecification T E O oracle t ht
  have hacc : M.automaton.Accepts M.final t :=
    (languageSpecification_accepts_iff T E O oracle t ht t).mpr ht
  exact (M.accepts_size M.final t hacc).symm.trans ht.2

open Classical in
/-- Original automaton input, including empty languages and size zero.
    Unrolling and merging finals leave the represented trees unchanged. -/
noncomputable def inputMain
    (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho) (n : Nat)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal T) n)) E O)
    (A B epsilon delta : ℝ)
    (ω : TreeAlgorithm.RunOutcomes Sigma (Productive (TreeAutomaton.mergeFinal T) n) rho) : ℝ :=
  if h : (T.Ln n).Nonempty then
    let t := Classical.choose h
    let ht := Classical.choose_spec h
    let M := languageSpecification T E O oracle t ht
    TreeAlgorithm.main M n A B epsilon delta ω
  else 0

/-- Probability correctness for classes of size-n trees in the original
    automaton's language. No sampling or accuracy property is assumed. -/
theorem inputMain_correct
    (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho) (n : Nat)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal T) n)) E O)
    (hcongr : TreeCongruence E)
    {growthA growthB : Nat → ℝ} (hgrowth : ProductGrowthBound E growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) (hdeltaOne : delta < 1)
    (hA : ∀ s ≤ n, growthA s ≤ A) (hB : ∀ s ≤ n, growthB s ≤ B) :
    TreeProcess.Concentration.prob
      (TreeAlgorithm.runsLaw : Measure
        (TreeAlgorithm.RunOutcomes Sigma (Productive (TreeAutomaton.mergeFinal T) n) rho))
      {ω | inputMain T E O n oracle A B epsilon delta ω ∉
        Set.Icc ((1 - epsilon) * (inputClassCount T E n : ℝ))
          ((1 + epsilon) * (inputClassCount T E n : ℝ))} ≤ delta := by
  by_cases h : (T.Ln n).Nonempty
  · let t := Classical.choose h
    have ht : t ∈ T.Ln n := Classical.choose_spec h
    let M := languageSpecification T E O oracle t ht
    have hsize : M.size M.final = n := languageSpecification_final_size T E O oracle t ht
    have hcount : TreeAlgorithm.stateClassCount M M.final = inputClassCount T E n :=
      languageSpecification_count T E O oracle t ht
    have hAq : ∀ q, growthA (M.size q) ≤ A := by
      intro q
      apply hA
      have hi := M.interval_fits q
      rw [hsize] at hi
      omega
    have hBq : ∀ q, growthB (M.size q) ≤ B := by
      intro q
      apply hB
      have hi := M.interval_fits q
      rw [hsize] at hi
      omega
    have hresult := TreeAlgorithm.main_correct M hcongr hgrowth A B epsilon delta
      heps hdelta hdeltaOne hAq hBq
    rw [hsize, hcount] at hresult
    simpa only [inputMain, dite_eq_left h] using hresult
  · have hC := inputClassCount_of_empty T E h
    have heq : {ω : TreeAlgorithm.RunOutcomes Sigma
          (Productive (TreeAutomaton.mergeFinal T) n) rho |
        inputMain T E O n oracle A B epsilon delta ω ∉
          Set.Icc ((1 - epsilon) * (inputClassCount T E n : ℝ))
            ((1 + epsilon) * (inputClassCount T E n : ℝ))} = ∅ := by
      ext ω
      simp [inputMain, dite_eq_right h, hC]
    rw [heq]
    simpa only [TreeProcess.Concentration.prob, measure_empty, ENNReal.toReal_zero]
      using hdelta.le

/-- Standard relative-approximation success guarantee for the original input. -/
theorem inputMain_success
    (T : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho) (n : Nat)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal T) n)) E O)
    (hcongr : TreeCongruence E)
    {growthA growthB : Nat → ℝ} (hgrowth : ProductGrowthBound E growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon) (hdelta : 0 < delta) (hdeltaOne : delta < 1)
    (hA : ∀ s ≤ n, growthA s ≤ A) (hB : ∀ s ≤ n, growthB s ≤ B) :
    1 - delta ≤ TreeProcess.Concentration.prob
      (TreeAlgorithm.runsLaw : Measure
        (TreeAlgorithm.RunOutcomes Sigma (Productive (TreeAutomaton.mergeFinal T) n) rho))
      {ω | inputMain T E O n oracle A B epsilon delta ω ∈
        Set.Icc ((1 - epsilon) * (inputClassCount T E n : ℝ))
          ((1 + epsilon) * (inputClassCount T E n : ℝ))} := by
  apply TreeAlgorithm.success_of_failure
  exact inputMain_correct T E O n oracle hcongr hgrowth A B epsilon delta
    heps hdelta hdeltaOne hA hB

end EquivalenceCounting.TreeOccurrence
