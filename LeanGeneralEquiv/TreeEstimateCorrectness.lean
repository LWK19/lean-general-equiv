import LeanGeneralEquiv.TreeHistoryScales
import LeanGeneralEquiv.TreeDependenceSum
import LeanGeneralEquiv.TreeParameters

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

private theorem split_schedule_at_index {T : Type*} :
    ∀ (l : List T) (i : Fin l.length),
      l = l.take i.val ++ l[i.val] :: l.drop (i.val + 1)
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => rfl
  | a :: l, ⟨n + 1, hn⟩ => by
      have hn' : n < l.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hn
      change a :: l = a :: (l.take n ++ l[n] :: l.drop (n + 1))
      exact congrArg (List.cons a) (split_schedule_at_index l ⟨n, hn'⟩)

open Classical in
/-- Accuracy of every state estimate in the actual adaptive tree sampler.
The numerical premises are the explicit sample-size and scaling inequalities;
all moment bounds, independence statements, and history coverage are derived. -/
theorem actual_estimate_failure_le
    (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (P : Parameters) (A B : ℝ)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hAq : ∀ q, growthA (M.size q) ≤ A)
    (hBq : ∀ q, growthB (M.size q) ≤ B)
    (heps : 0 < P.epsilon) (hepsHalf : P.epsilon ≤ 1 / 2)
    (hbeta : 0 < P.beta)
    (hbetaLarge : 16 * (1 + Real.exp 1 * A) ≤
      (P.beta : ℝ) * P.epsilon ^ 2)
    (hkappa : 0 < P.kappa)
    (hkappaLarge : 2 * (M.size M.final : ℝ) * A * B ^ 2 ≤ (P.kappa : ℝ))
    (hgamma : TreeProcess.Concentration.repairedGamma
      (TreeProcess.Concentration.treeCodeCap
        (Nat.card Sigma) rho (M.size M.final))
      M.schedule.length ≤ P.gamma) :
    TreeProcess.Concentration.prob
      (law : Measure (Outcome Sigma Q rho))
      (actualEstimateFailure M P (stateClassCount M)) ≤ 1 / 16 := by
  let : Finite Q := M.automaton.finiteStates
  let : Fintype Q := Fintype.ofFinite Q
  let U := TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho (M.size M.final)
  have hC : ∀ q, stateClassCount M q ≤ U :=
    fun q => TreeFinite.acceptedClasses_card_le_final M q
  have hU : 1 ≤ U := (stateClassCount_pos M M.final).trans_le (hC M.final)
  have hn : 0 < M.size M.final := M.size_pos M.final
  have hepsOne : P.epsilon < 1 := by linarith
  apply actual_failure_le_of_fixed M P (stateClassCount M) U heps hepsHalf hU hC
  intro i h hh
  have hvalid : ValidScales M h :=
    goodPrefixHistories_valid M P (stateClassCount M) U (historyPrefix M i) hh
  have hscale : ∀ z, h z = 1 ∨
      h z ≤ (stateClassCount M z : ℝ) / ((M.size M.final : ℝ) * B) := by
    intro z
    exact goodPrefixHistories_scale_bound M P hgrowth (historyPrefix M i) hh
      hn hA hB hAq hBq heps.le (by linarith) hkappa hkappaLarge z
  have hmu := goodPrefixHistories_mean_ge_one M P hgrowth (historyPrefix M i) hh
    hn hA hB hAq hBq heps.le (by linarith) hkappa hkappaLarge (historyState M i)
  have hsplit : M.schedule = historyPrefix M i ++ historyState M i ::
      M.schedule.drop (i.val + 1) := split_schedule_at_index M.schedule i
  have hsum : ∀ r t, t ∈ canonicalBank M (historyState M i) →
      (∑ t' ∈ (canonicalBank M (historyState M i)).erase t,
        dependenceWeight M h r (historyState M i) t t') ≤
        Real.exp 1 * A * ((TreeFinite.acceptedClasses M (historyState M i)).card : ℝ) := by
    intro r t ht
    have hsize := M.interval_fits (historyState M i)
    exact dependenceWeight_sum_bound M hgrowth h hvalid r (historyState M i) t ht
      (M.size M.final) A B hn (by omega) (hAq _) (hBq _) hscale
  have hbound := fixed_failure_of_dependence_sum M hcongr P h hvalid
    (historyPrefix M i) (M.schedule.drop (i.val + 1)) (historyState M i) hsplit A
    heps hepsOne hbeta (TreeFinite.acceptedClasses_card_pos M _) hmu hbetaLarge hsum
  change TreeProcess.Concentration.prob
      (law : Measure (Outcome Sigma Q rho))
      {ω | frozenEstimate M P ω (historyPrefix M i) (historyState M i) h ∉
        Set.Icc ((1 - P.epsilon) * (stateClassCount M (historyState M i) : ℝ))
          ((1 + P.epsilon) * (stateClassCount M (historyState M i) : ℝ))} ≤ _
  let g :=
    TreeProcess.Concentration.repairedGamma U M.schedule.length
  have hg : g ≤ P.gamma := hgamma
  have htail : (1 / 2 : ℝ) ^ (P.gamma - g) ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  have hdecay :
      (1 / 2 : ℝ) ^ P.gamma ≤ (1 / 2 : ℝ) ^ g := by
    calc
      (1 / 2 : ℝ) ^ P.gamma =
          (1 / 2 : ℝ) ^ g *
            (1 / 2 : ℝ) ^ (P.gamma - g) := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ (1 / 2 : ℝ) ^ g * 1 :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := mul_one _
  exact hbound.trans hdecay

/-- The public parameter constructor discharges every numerical premise in
`actual_estimate_failure_le`. -/
theorem standard_actual_estimate_failure_le
    (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon)
    (hAq : ∀ q, growthA (M.size q) ≤ A)
    (hBq : ∀ q, growthB (M.size q) ≤ B) :
    let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta
    TreeProcess.Concentration.prob
      (law : Measure (Outcome Sigma Q rho))
      (actualEstimateFailure M P (stateClassCount M)) ≤ 1 / 16 := by
  let : Finite Q := M.automaton.finiteStates
  let : Fintype Q := Fintype.ofFinite Q
  let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
    A B epsilon delta
  have hA : 1 ≤ A := (hgrowth.1 (M.size M.final)).trans (hAq M.final)
  have hB : 1 ≤ B := (hgrowth.2.1 (M.size M.final)).trans (hBq M.final)
  have heps' : 0 < P.epsilon := lt_min heps (by norm_num)
  have hepsHalf : P.epsilon ≤ 1 / 2 := min_le_right _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hbeta : 0 < P.beta := standardParameters_beta_pos
    (M.size M.final) M.schedule.length (Nat.card Sigma) rho A B epsilon delta
    hApos.le heps
  have hbetaLarge : 16 * (1 + Real.exp 1 * A) ≤
      (P.beta : ℝ) * P.epsilon ^ 2 := by
    exact TreeProcess.Concentration.repairedBeta_mul_sq heps'
  have hkappa : 0 < P.kappa := standardParameters_kappa_pos
    (M.size M.final) M.schedule.length (Nat.card Sigma) rho A B epsilon delta
    (M.size_pos M.final) hApos hBpos
  have hkappaLarge : 2 * (M.size M.final : ℝ) * A * B ^ 2 ≤
      (P.kappa : ℝ) := Nat.le_ceil _
  have hgammaLarge :
      TreeProcess.Concentration.repairedGamma
        (TreeProcess.Concentration.treeCodeCap
          (Nat.card Sigma) rho (M.size M.final))
        M.schedule.length ≤ P.gamma :=
    standardParameters_gamma_lower
      (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta
      (M.size_pos M.final)
      (specification_schedule_length_pos M)
      (specification_sigmaCard_pos M)

  exact actual_estimate_failure_le M hcongr hgrowth P A B hA hB hAq hBq
    heps' hepsHalf hbeta hbetaLarge hkappa hkappaLarge hgammaLarge

/-- In particular, the uncapped returned estimate is accurate with probability
at least 15/16. -/
theorem standard_uncapped_estimate_failure_le
    (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (A B epsilon delta : ℝ)
    (heps : 0 < epsilon)
    (hAq : ∀ q, growthA (M.size q) ≤ A)
    (hBq : ∀ q, growthB (M.size q) ≤ B) :
    let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
      A B epsilon delta
    TreeProcess.Concentration.prob
      (law : Measure (Outcome Sigma Q rho))
      {ω | uncappedEstimate M P ω ∉
        Set.Icc ((1 - P.epsilon) * (stateClassCount M M.final : ℝ))
          ((1 + P.epsilon) * (stateClassCount M M.final : ℝ))} ≤ 1 / 16 := by
  let P := standardParameters (M.size M.final) M.schedule.length (Nat.card Sigma) rho
    A B epsilon delta
  apply le_trans (TreeProcess.Concentration.prob_mono
    (law : Measure (Outcome Sigma Q rho)) ?_)
    (standard_actual_estimate_failure_le M hcongr hgrowth A B epsilon delta heps hAq hBq)
  intro ω hbad
  exact ⟨M.final, M.schedule_complete M.final, hbad⟩

end EquivalenceCounting.TreeAlgorithm
