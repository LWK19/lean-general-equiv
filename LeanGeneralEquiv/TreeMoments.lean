import LeanGeneralEquiv.TreeConnections
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeMoments

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {I : Type v}

noncomputable def indicator (E : Set Ω) : Ω → ℝ :=
  E.indicator (fun _ => 1)

noncomputable def count (s : Finset I) (E : I → Set Ω) (ω : Ω) : ℝ :=
  ∑ i ∈ s, indicator (E i) ω

omit [MeasurableSpace Ω] in
theorem indicator_mul (E F : Set Ω) (ω : Ω) :
    indicator E ω * indicator F ω = indicator (E ∩ F) ω := by
  by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ F <;>
    simp [indicator, hE, hF]

theorem indicator_integral (ν : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) :
    ∫ ω, indicator E ω ∂ν = ν.real E := by
  unfold indicator
  rw [integral_indicator hE, setIntegral_one_eq_measureReal]

theorem indicator_memLp (ν : Measure Ω) [IsProbabilityMeasure ν]
    {E : Set Ω} (hE : MeasurableSet E) :
    MemLp (indicator E) 2 ν := by
  have hconst : MemLp (fun _ : Ω => (1 : ℝ)) 2 ν :=
    memLp_const _
  exact hconst.indicator hE.nullMeasurableSet

theorem count_measurable (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) : Measurable (count s E) := by
  exact Finset.measurable_sum s
    (fun i hi => measurable_const.indicator (hE i hi))

theorem count_memLp (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    MemLp (count s E) 2 ν := by
  classical
  revert hE
  induction s using Finset.induction_on with
  | empty =>
      intro hE
      change MemLp (fun _ : Ω => (0 : ℝ)) 2 ν
      exact memLp_const _
  | @insert i s hi ih =>
      intro hE
      have hhead : MemLp (indicator (E i)) 2 ν :=
        indicator_memLp ν (hE i (Finset.mem_insert_self i s))
      have htail : MemLp (count s E) 2 ν :=
        ih (fun j hj => hE j (Finset.mem_insert_of_mem hj))
      have heq : count (insert i s) E =
          fun ω => indicator (E i) ω + count s E ω := by
        funext ω
        change (∑ j ∈ insert i s, indicator (E j) ω) =
          indicator (E i) ω + ∑ j ∈ s, indicator (E j) ω
        exact Finset.sum_insert hi
      rw [heq]
      exact hhead.add htail

theorem count_integral (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    ∫ ω, count s E ω ∂ν = ∑ i ∈ s, ν.real (E i) := by
  unfold count
  rw [integral_finsetSum s (fun i hi =>
    (indicator_memLp ν (hE i hi)).integrable (by norm_num))]
  exact Finset.sum_congr rfl (fun i hi => indicator_integral ν (hE i hi))

omit [MeasurableSpace Ω] in
theorem count_sq (s : Finset I) (E : I → Set Ω) (ω : Ω) :
    count s E ω ^ 2 = ∑ i ∈ s, ∑ j ∈ s, indicator (E i ∩ E j) ω := by
  unfold count
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj => indicator_mul (E i) (E j) ω)

theorem count_second_moment (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    (∫ ω, count s E ω ^ 2 ∂ν) =
      ∑ i ∈ s, ∑ j ∈ s, ν.real (E i ∩ E j) := by
  have hcell : ∀ i ∈ s, ∀ j ∈ s,
      Integrable (indicator (E i ∩ E j)) ν := by
    intro i hi j hj
    exact (indicator_memLp ν ((hE i hi).inter (hE j hj))).integrable
      (by norm_num)
  have hrow : ∀ i ∈ s,
      Integrable (fun ω => ∑ j ∈ s, indicator (E i ∩ E j) ω) ν := by
    intro i hi
    exact (count_memLp ν s (fun j => E i ∩ E j)
      (fun j hj => (hE i hi).inter (hE j hj))).integrable (by norm_num)
  calc
    (∫ ω, count s E ω ^ 2 ∂ν) =
        ∫ ω, ∑ i ∈ s, ∑ j ∈ s, indicator (E i ∩ E j) ω ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (count_sq s E)
    _ = ∑ i ∈ s, ∫ ω, ∑ j ∈ s, indicator (E i ∩ E j) ω ∂ν :=
      integral_finsetSum s hrow
    _ = ∑ i ∈ s, ∑ j ∈ s, ν.real (E i ∩ E j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum s (hcell i hi)]
      exact Finset.sum_congr rfl (fun j hj =>
        indicator_integral ν ((hE i hi).inter (hE j hj)))

theorem count_variance_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    variance (count s E) ν ≤
      ∑ i ∈ s, ∑ j ∈ s, ν.real (E i ∩ E j) := by
  have h := variance_le_expectation_sq (count_memLp ν s E hE).aestronglyMeasurable
  change variance (count s E) ν ≤ ∫ ω, count s E ω ^ 2 ∂ν at h
  rw [count_second_moment ν s E hE] at h
  exact h

open Classical in
theorem count_variance_le_diagonal_offDiagonal
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω)
    (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    variance (count s E) ν ≤
      (∫ ω, count s E ω ∂ν) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, ν.real (E i ∩ E j) := by
  rw [count_integral ν s E hE, ← Finset.sum_add_distrib]
  apply (count_variance_le ν s E hE).trans
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.sum_erase_add s (fun j => ν.real (E i ∩ E j)) hi
  rw [Set.inter_self] at h
  exact le_of_eq (h.symm.trans (add_comm _ _))

theorem count_mean_of_uniform
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω) (m : ℝ)
    (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hp : ∀ i ∈ s, ν.real (E i) = 1 / m) :
    ∫ ω, count s E ω ∂ν = (s.card : ℝ) / m := by
  rw [count_integral ν s E hE]
  calc
    (∑ i ∈ s, ν.real (E i)) = ∑ _i ∈ s, 1 / m :=
      Finset.sum_congr rfl hp
    _ = (s.card : ℝ) / m := by simp [div_eq_mul_inv]

open Classical in
/-- The outer sum over classes contributes the class count itself. -/
theorem count_variance_of_row_bound
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset I) (E : I → Set Ω) (m A : ℝ)
    (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hp : ∀ i ∈ s, ν.real (E i) = 1 / m)
    (hrow : ∀ i ∈ s,
      (∑ j ∈ s.erase i, ν.real (E i ∩ E j)) ≤
        Real.exp 1 * A * (s.card : ℝ) / m ^ 2) :
    variance (count s E) ν ≤
      (s.card : ℝ) / m + Real.exp 1 * A * ((s.card : ℝ) / m) ^ 2 := by
  apply (count_variance_le_diagonal_offDiagonal ν s E hE).trans
  rw [count_mean_of_uniform ν s E m hE hp]
  refine add_le_add le_rfl ?_
  calc
    (∑ i ∈ s, ∑ j ∈ s.erase i, ν.real (E i ∩ E j)) ≤
        ∑ _i ∈ s, Real.exp 1 * A * (s.card : ℝ) / m ^ 2 :=
      Finset.sum_le_sum hrow
    _ = Real.exp 1 * A * ((s.card : ℝ) / m) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      simp only [div_pow]
      ring

open Classical in
omit [MeasurableSpace Ω] in
theorem count_eq_card_filter (s : Finset I) (E : I → Set Ω) (ω : Ω) :
    count s E ω = ((s.filter (fun i => ω ∈ E i)).card : ℝ) := by
  classical
  change (∑ i ∈ s, (E i).indicator (fun _ : Ω => (1 : ℝ)) ω) =
    ((s.filter (fun i => ω ∈ E i)).card : ℝ)
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : ω ∈ E i
  · simp only [Set.indicator_of_mem h, ite_eq_left h, Nat.cast_one]
  · simp only [Set.indicator_of_notMem h, ite_eq_right h, Nat.cast_zero]

omit [MeasurableSpace Ω] in
theorem sample_card_eq_count
    (bank : Finset I) (sample : Ω → Finset I)
    (hsub : ∀ ω, sample ω ⊆ bank) (ω : Ω) :
    ((sample ω).card : ℝ) = count bank (fun i => {ω | i ∈ sample ω}) ω := by
  classical
  unfold count
  symm
  calc
    (∑ i ∈ bank, indicator {ω | i ∈ sample ω} ω) =
        ∑ i ∈ sample ω, indicator {ω | i ∈ sample ω} ω := by
      symm
      apply Finset.sum_subset (hsub ω)
      intro i hi hnot
      change ({ω | i ∈ sample ω} : Set Ω).indicator
        (fun _ => (1 : ℝ)) ω = 0
      have hm : ω ∉ ({ω | i ∈ sample ω} : Set Ω) := hnot
      rw [Set.indicator_of_notMem hm]
    _ = ∑ _i ∈ sample ω, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      change ({ω | i ∈ sample ω} : Set Ω).indicator
        (fun _ => (1 : ℝ)) ω = 1
      have hm : ω ∈ ({ω | i ∈ sample ω} : Set Ω) := hi
      rw [Set.indicator_of_mem hm]
    _ = ((sample ω).card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

end EquivalenceCounting.TreeMoments
