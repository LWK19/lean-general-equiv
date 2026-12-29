import LeanGeneralEquiv.TreeSamplerBridge
import LeanGeneralEquiv.TreeCanonicalBank
import LeanGeneralEquiv.TreeUniformDependence
import LeanGeneralEquiv.TreeFrontier

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

noncomputable def fixedPreliminaryCount
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (q : Q) (r : Nat) (ω : Outcome Sigma Q rho) : ℝ :=
  ((fixedPreliminary M P h ω q r).card : ℝ)

theorem fixedPreliminary_subset_canonicalBank
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) :
    fixedPreliminary M P h ω q r ⊆ canonicalBank M q := by
  intro t ht
  exact (mem_canonicalBank M q t).mpr (union_firstMember M _ ω q r _
    (fixedEnvironment_samplesAccepted M P h ω) ht)

theorem fixedPreliminaryCount_eq_count
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (q : Q) (r : Nat) (ω : Outcome Sigma Q rho) :
    fixedPreliminaryCount M P h q r ω =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ fixedPreliminary M P h ω q r}) ω :=
  TreeMoments.sample_card_eq_count (canonicalBank M q)
    (fun ω => fixedPreliminary M P h ω q r)
    (fun ω => fixedPreliminary_subset_canonicalBank M P h ω q r) ω

open Classical in
theorem fixedPreliminary_event_eq
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ht : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    {ω | t ∈ fixedPreliminary M P h ω q r} =
      uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.hatSupport (samplingTree M r q t ht.1)) := by
  ext ω
  exact (fixedPreliminary_member_iff M P h ω q r t).trans
    (frozenHatMember_iff_uniformEvent M hcongr h hh ω r q t ht.1 ht)

theorem measurableSet_fixedPreliminary_member
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ht : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    MeasurableSet {ω | t ∈ fixedPreliminary M P h ω q r} := by
  rw [fixedPreliminary_event_eq M hcongr P h hh q r t ht]
  exact measurableSet_uniformEvent _ _ _

theorem fixedPreliminaryCount_memLp
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) :
    MemLp (fixedPreliminaryCount M P h q r) 2
      (law : Measure (Outcome Sigma Q rho)) := by
  have heq : fixedPreliminaryCount M P h q r =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ fixedPreliminary M P h ω q r}) := by
    funext ω
    exact fixedPreliminaryCount_eq_count M P h q r ω
  rw [heq]
  apply TreeMoments.count_memLp
  intro t ht
  exact measurableSet_fixedPreliminary_member M hcongr P h hh q r t
    ((mem_canonicalBank M q t).mp ht)

theorem fixedPreliminaryCount_measurable
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) : Measurable (fixedPreliminaryCount M P h q r) := by
  have heq : fixedPreliminaryCount M P h q r =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ fixedPreliminary M P h ω q r}) := by
    funext ω
    exact fixedPreliminaryCount_eq_count M P h q r ω
  rw [heq]
  apply TreeMoments.count_measurable
  intro t ht
  exact measurableSet_fixedPreliminary_member M hcongr P h hh q r t
    ((mem_canonicalBank M q t).mp ht)

theorem fixedPreliminaryCount_mean
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) :
    (∫ ω, fixedPreliminaryCount M P h q r ω
      ∂(law : Measure (Outcome Sigma Q rho))) =
      ((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q := by
  have heq : fixedPreliminaryCount M P h q r =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ fixedPreliminary M P h ω q r}) := by
    funext ω
    exact fixedPreliminaryCount_eq_count M P h q r ω
  rw [heq, ← canonicalBank_card M q]
  apply TreeMoments.count_mean_of_uniform
  · intro t ht
    exact measurableSet_fixedPreliminary_member M hcongr P h hh q r t
      ((mem_canonicalBank M q t).mp ht)
  · intro t ht
    have hf := (mem_canonicalBank M q t).mp ht
    exact fixedPreliminary_probability M hcongr P h hh q r t hf.1 hf

open Classical in
theorem fixedPreliminary_dependent
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t t' : Tree Sigma rho)
    (ht : IsFirstMember M.automaton M.equivalence M.treeOrder q t)
    (ht' : IsFirstMember M.automaton M.equivalence M.treeOrder q t') :
    (law : Measure (Outcome Sigma Q rho)).real
      ({ω | t ∈ fixedPreliminary M P h ω q r} ∩
        {ω | t' ∈ fixedPreliminary M P h ω q r}) ≤
      1 / (fixedNormalizer M h q) ^ 2 *
        ∏ z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht.1)
          (samplingTree M r q t' ht'.1), h (TreeProcess.root z).2.1 := by
  rw [fixedPreliminary_event_eq M hcongr P h hh q r t ht,
    fixedPreliminary_event_eq M hcongr P h hh q r t' ht']
  have hb := uniform_hat_dependent (canonicalKernel M h hh) (selectedIndex M)
    (samplingTree M r q t ht.1) (samplingTree M r q t' ht'.1)
    (samplingTree_wellFormed M h hh r q t ht.1)
    (samplingTree_wellFormed M h hh r q t' ht'.1)
    (TreeProcess.commonFrontier (samplingTree M r q t ht.1)
      (samplingTree M r q t' ht'.1)) id
    ((TreeProcess.hatSharedFrontier_iff_decEq _ _
      (canonicalKernel M h hh)
      (samplingTree M r q t ht.1)
      (samplingTree M r q t' ht'.1)
      (TreeProcess.commonFrontier (samplingTree M r q t ht.1)
        (samplingTree M r q t' ht'.1)) id).mp
      (TreeProcess.commonFrontier_hatShared (canonicalKernel M h hh) _ _
        ((TreeProcess.wellFormed_iff_decEq _ _ _ _).mp
          (samplingTree_wellFormed M h hh r q t ht.1))))
  simpa only [canonicalKernel, samplingTree_root, id_eq, pow_two] using hb

open Classical in
noncomputable def dependenceWeight
    (M : Specification Sigma Q rho) (h : Q → ℝ)
    (r : Nat) (q : Q) (t t' : Tree Sigma rho) : ℝ :=
  if ht : M.automaton.Accepts q t then
    if ht' : M.automaton.Accepts q t' then
      ∏ z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht)
        (samplingTree M r q t' ht'), h (TreeProcess.root z).2.1
    else 0
  else 0

open Classical in
theorem fixedPreliminaryCount_variance_of_dependence_sum
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (A : ℝ)
    (hsum : ∀ t ∈ canonicalBank M q,
      (∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t') ≤
        Real.exp 1 * A * ((TreeFinite.acceptedClasses M q).card : ℝ)) :
    variance (fixedPreliminaryCount M P h q r)
        (law : Measure (Outcome Sigma Q rho)) ≤
      ((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q +
        Real.exp 1 * A *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q) ^ 2 := by
  have heq : fixedPreliminaryCount M P h q r =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ fixedPreliminary M P h ω q r}) := by
    funext ω
    exact fixedPreliminaryCount_eq_count M P h q r ω
  rw [heq, ← canonicalBank_card M q]
  apply TreeMoments.count_variance_of_row_bound
  · intro t ht
    exact measurableSet_fixedPreliminary_member M hcongr P h hh q r t
      ((mem_canonicalBank M q t).mp ht)
  · intro t ht
    have hf := (mem_canonicalBank M q t).mp ht
    exact fixedPreliminary_probability M hcongr P h hh q r t hf.1 hf
  · intro t ht
    have hf := (mem_canonicalBank M q t).mp ht
    calc
      (∑ t' ∈ (canonicalBank M q).erase t,
          (law : Measure (Outcome Sigma Q rho)).real
            ({ω | t ∈ fixedPreliminary M P h ω q r} ∩
              {ω | t' ∈ fixedPreliminary M P h ω q r})) ≤
          ∑ t' ∈ (canonicalBank M q).erase t,
            1 / fixedNormalizer M h q ^ 2 * dependenceWeight M h r q t t' := by
        apply Finset.sum_le_sum
        intro t' ht'
        have hf' := (mem_canonicalBank M q t').mp (Finset.mem_erase.mp ht').2
        simpa only [dependenceWeight, dite_eq_left hf.1, dite_eq_left hf'.1] using
          fixedPreliminary_dependent M hcongr P h hh r q t t' hf hf'
      _ = 1 / fixedNormalizer M h q ^ 2 *
          ∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t' := by
        rw [Finset.mul_sum]
      _ ≤ 1 / fixedNormalizer M h q ^ 2 *
          (Real.exp 1 * A * ((TreeFinite.acceptedClasses M q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum t ht) (by positivity)
      _ = Real.exp 1 * A * ((canonicalBank M q).card : ℝ) /
          fixedNormalizer M h q ^ 2 := by
        rw [canonicalBank_card]
        ring

end EquivalenceCounting.TreeAlgorithm
