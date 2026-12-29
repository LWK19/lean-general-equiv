import LeanGeneralEquiv.TreeAdaptiveCorrectness
import LeanGeneralEquiv.TreeCanonicalBank
import LeanGeneralEquiv.TreeIntegrability

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

open TreeProcess.Concentration

theorem canonicalBank_nonempty (M : Specification Sigma Q rho) (q : Q) :
    (canonicalBank M q).Nonempty := by
  obtain ⟨t, ht⟩ := M.productive q
  obtain ⟨u, hueq, hu⟩ := firstMembersExist M q t ht
  exact ⟨u, (mem_canonicalBank M q u).mpr hu⟩

theorem canonicalBank_card_pos (M : Specification Sigma Q rho) (q : Q) :
    0 < (canonicalBank M q).card := Finset.card_pos.mpr (canonicalBank_nonempty M q)

theorem uncapped_estimate_div_kappa_le_scale
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (q : Q) :
    (uncappedEnvironment M P ω q).N / (P.kappa : ℝ) ≤
      (uncappedEnvironment M P ω q).R := by
  obtain ⟨pre, post, hs⟩ := exists_schedule_split M q
  rw [uncapped_entry_at M P pre post q hs]
  exact estimate_div_kappa_le_scale M P ω (prefixEnvironment M P pre ω) q

noncomputable def guardedSampleCount
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (q : Q) (r : Nat) : Outcome Sigma Q rho → ℝ :=
  good.indicator (fun ω => (((uncappedEnvironment M P ω q).S r).card : ℝ))

open Classical in
theorem guardedSampleCount_sum
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (q : Q) (r : Nat)
    (ω : Outcome Sigma Q rho) :
    guardedSampleCount M P good q r ω =
      ∑ t ∈ canonicalBank M q,
        if ω ∈ good ∧ t ∈ (uncappedEnvironment M P ω q).S r then (1 : ℝ) else 0 := by
  unfold guardedSampleCount
  by_cases hg : ω ∈ good
  · rw [Set.indicator_of_mem hg, uncapped_sample_card_eq_count]
    simp [TreeMoments.count, TreeMoments.indicator, hg, Set.indicator]
  · simp [hg]

theorem guardedSampleCount_integrable
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (q : Q) (r : Nat)
    (hgood : MeasurableSet good)
    (hevents : ∀ t, MeasurableSet {ω | t ∈ (uncappedEnvironment M P ω q).S r}) :
    Integrable (guardedSampleCount M P good q r) law := by
  have hint := (TreeMoments.count_memLp
    (law : Measure (Outcome Sigma Q rho)) (canonicalBank M q)
    (fun t => {ω | t ∈ (uncappedEnvironment M P ω q).S r})
    (fun t _ => hevents t)).integrable (by norm_num)
  have heq : (fun ω => (((uncappedEnvironment M P ω q).S r).card : ℝ)) =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ (uncappedEnvironment M P ω q).S r}) :=
    funext (uncapped_sample_card_eq_count M P q r)
  unfold guardedSampleCount
  rw [heq]
  exact hint.indicator hgood

/-- Every accurate history gives the scale lower bound used for the sample budget. -/
theorem scale_lower_on_good
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (q : Q)
    (hkappa : 0 < P.kappa)
    (hlower : ∀ ω ∈ good,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N) :
    ∀ ω ∈ good,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) / (P.kappa : ℝ) ≤
        (uncappedEnvironment M P ω q).R := by
  have hκ : (0 : ℝ) < (P.kappa : ℝ) := by exact_mod_cast hkappa
  intro ω hω
  exact (div_le_div_of_nonneg_right (hlower ω hω) hκ.le).trans
    (uncapped_estimate_div_kappa_le_scale M P ω q)

open Classical in
/-- The actual adaptive sampler keeps only polynomially many samples in expectation on
good histories. -/
theorem guardedSampleCount_integral_le
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hweightmeas : ∀ q r t, Measurable (adaptiveWeight M P q r t))
    (hweightint : ∀ q r t, Integrable (adaptiveWeight M P q r t) law)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good)
    (q : Q) (r : Nat) (hkappa : 0 < P.kappa) (heps : P.epsilon < 1)
    (hevents : ∀ t, MeasurableSet {ω | t ∈ (uncappedEnvironment M P ω q).S r})
    (hlower : ∀ ω ∈ good,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N) :
    (∫ ω, guardedSampleCount M P good q r ω ∂law) ≤
      (P.kappa : ℝ) / (1 - P.epsilon) := by
  let C : ℝ := (canonicalBank M q).card
  let c : ℝ := (1 - P.epsilon) * C / (P.kappa : ℝ)
  have hC : 0 < C := by
    change (0 : ℝ) < ((canonicalBank M q).card : ℝ)
    exact_mod_cast canonicalBank_card_pos M q
  have hκ : (0 : ℝ) < (P.kappa : ℝ) := by exact_mod_cast hkappa
  have hε : 0 < 1 - P.epsilon := sub_pos.mpr heps
  have hc : 0 < c := div_pos (mul_pos hε hC) hκ
  have hR0 : ∀ ω, 0 ≤ (uncappedEnvironment M P ω q).R := by
    intro ω
    exact zero_le_one.trans
      (run_scale_ge_one M P ω M.schedule initialEnvironment (fun _ => le_refl _) q)
  have hscale := scale_lower_on_good M P good q hkappa hlower
  have hbound := guarded_sample_sum_integral_le
    (law : Measure (Outcome Sigma Q rho)) (canonicalBank M q)
    (fun t => {ω | t ∈ (uncappedEnvironment M P ω q).S r}) good
    (fun ω => (uncappedEnvironment M P ω q).R) c hc hR0 hscale hgood
    (fun t _ => hevents t)
    (fun t ht => by
      have heq :
          ({ω | t ∈ (uncappedEnvironment M P ω q).S r}.indicator
            (fun ω => (uncappedEnvironment M P ω q).R)) =
          adaptiveWeight M P q r t := by
        funext ω
        by_cases hmem : t ∈ (uncappedEnvironment M P ω q).S r <;>
          simp [Set.indicator, adaptiveWeight, hmem]
      rw [heq]
      exact hweightint q r t)
    (fun t ht => by
      have h := adaptiveWeight_integral_one M P hcongr hweightmeas hweightint q r t
        ((mem_canonicalBank M q t).mp ht)
      simpa only [Set.indicator, Set.mem_ofPred_eq, adaptiveWeight] using h.le)
  have heq : guardedSampleCount M P good q r =
      (fun ω => ∑ t ∈ canonicalBank M q,
        if ω ∈ good ∧ t ∈ (uncappedEnvironment M P ω q).S r then (1 : ℝ) else 0) :=
    funext (guardedSampleCount_sum M P good q r)
  rw [heq]
  calc
    _ ≤ ((canonicalBank M q).card : ℝ) / c := by
      convert hbound using 1
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hg : ω ∈ good <;>
        by_cases hmem : t ∈ (uncappedEnvironment M P ω q).S r <;>
          simp [hg, hmem]
    _ = (P.kappa : ℝ) / (1 - P.epsilon) := by
      change C / ((1 - P.epsilon) * C / (P.kappa : ℝ)) = _
      field_simp [ne_of_gt hC, ne_of_gt hκ, ne_of_gt hε]

/-- The preceding expectation bound with actual measurability and integrability discharged. -/
theorem actual_guardedSampleCount_integral_le
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good)
    (q : Q) (r : Nat) (heps : P.epsilon < 1)
    (hlower : ∀ ω ∈ good,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N) :
    (∫ ω, guardedSampleCount M P good q r ω ∂law) ≤
      (P.kappa : ℝ) / (1 - P.epsilon) := by
  apply guardedSampleCount_integral_le M P hcongr
    (adaptiveWeight_measurable M P)
    (adaptiveWeight_integrable M P hbeta hgamma hkappa) good hgood q r
    (lt_of_lt_of_le Nat.zero_lt_one hkappa) heps
    ((uncappedEnvironment_measurable M P).2.2 q r) hlower

open Classical in
private theorem sum_map_toFinset {T : Type*} (l : List T) (f : T → Nat) :
    l.Nodup → (l.map f).sum = ∑ q ∈ l.toFinset, f q := by
  induction l with
  | nil => intro _; simp
  | cons q qs ih =>
      intro hn
      rcases List.nodup_cons.mp hn with ⟨hq, hqs⟩
      have hqf : q ∉ qs.toFinset := by simpa using hq
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert hqf, ih hqs]

private theorem unbounded_count_list
    (M : Specification Sigma Q rho) (P : Parameters) (ω : Outcome Sigma Q rho)
    (schedule : List Q) (acc : RunState Sigma Q rho) :
    schedule.Nodup →
    (schedule.foldl (unboundedStateStep M P ω) acc).numberSamples =
      acc.numberSamples +
        (schedule.map (fun q => ∑ r ∈ Finset.range P.alpha,
          (((schedule.foldl (unboundedStateStep M P ω) acc).env q).S r).card)).sum := by
  induction schedule generalizing acc with
  | nil => intro _; simp
  | cons q qs ih =>
      intro hn
      rcases List.nodup_cons.mp hn with ⟨hq, hqs⟩
      let next := unboundedStateStep M P ω acc q
      have hhead : (qs.foldl (unboundedStateStep M P ω) next).env q =
          estimateAndSample M P ω acc.env q := by
        rw [unbounded_env, TreeReplay.run_preserves _ _ _ _ hq]
        simp [next, unboundedStateStep, Function.update]
      change (qs.foldl (unboundedStateStep M P ω) next).numberSamples = _
      rw [ih next hqs]
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      change next.numberSamples + _ = acc.numberSamples +
        ((∑ r ∈ Finset.range P.alpha,
          (((qs.foldl (unboundedStateStep M P ω) next).env q).S r).card) + _)
      rw [hhead]
      change (acc.numberSamples +
        ∑ r ∈ Finset.range P.alpha,
          ((estimateAndSample M P ω acc.env q).S r).card) + _ = _
      dsimp only [next]
      exact Nat.add_assoc _ _ _

open Classical in
/-- The sample counter counts each stored sample exactly once. -/
theorem unboundedState_count_eq
    (M : Specification Sigma Q rho) (P : Parameters) (ω : Outcome Sigma Q rho) :
    (unboundedState M P ω).numberSamples =
      ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        ((uncappedEnvironment M P ω q).S r).card := by
  have h := unbounded_count_list M P ω M.schedule initialRunState M.schedule_nodup
  have henv : (unboundedState M P ω).env = uncappedEnvironment M P ω :=
    unbounded_env M P ω M.schedule initialRunState
  change (unboundedState M P ω).numberSamples = 0 +
    (M.schedule.map (fun q => ∑ r ∈ Finset.range P.alpha,
      (((unboundedState M P ω).env q).S r).card)).sum at h
  rw [zero_add, henv, sum_map_toFinset M.schedule _ M.schedule_nodup] at h
  exact h

open Classical in
theorem unboundedState_count_measurable
    (M : Specification Sigma Q rho) (P : Parameters) :
    Measurable (fun ω : Outcome Sigma Q rho =>
      ((unboundedState M P ω).numberSamples : ℝ)) := by
  have heq : (fun ω : Outcome Sigma Q rho =>
      ((unboundedState M P ω).numberSamples : ℝ)) =
      (fun ω => ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        (((uncappedEnvironment M P ω q).S r).card : ℝ)) := by
    funext ω
    simp only [unboundedState_count_eq, Nat.cast_sum]
  rw [heq]
  apply Finset.measurable_sum
  intro q hq
  apply Finset.measurable_sum
  intro r hr
  exact measurable_sample_card (canonicalBank M q)
    (fun ω => (uncappedEnvironment M P ω q).S r)
    (fun ω => uncapped_sample_subset_canonicalBank M P ω q r)
    (fun t _ => (uncappedEnvironment_measurable M P).2.2 q r t)

noncomputable def guardedTotalCount
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) : Outcome Sigma Q rho → ℝ :=
  good.indicator (fun ω => ((unboundedState M P ω).numberSamples : ℝ))

open Classical in
theorem guardedTotalCount_sum
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (ω : Outcome Sigma Q rho) :
    guardedTotalCount M P good ω =
      ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        guardedSampleCount M P good q r ω := by
  by_cases hg : ω ∈ good
  · simp [guardedTotalCount, guardedSampleCount, hg, unboundedState_count_eq, Nat.cast_sum]
  · simp [guardedTotalCount, guardedSampleCount, hg]

open Classical in
private theorem integrable_finite_sum {T : Type*} (s : Finset T)
    (f : T → Outcome Sigma Q rho → ℝ)
    (hf : ∀ t ∈ s, Integrable (f t) law) :
    Integrable (fun ω => ∑ t ∈ s, f t ω) law := by
  revert hf
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert t s ht ih =>
      intro hf
      have hh : Integrable (f t) law := hf t (Finset.mem_insert_self _ _)
      have hs : ∀ u ∈ s, Integrable (f u) law :=
        fun u hu => hf u (Finset.mem_insert_of_mem hu)
      simp only [Finset.sum_insert ht]
      change Integrable (f t + fun ω => ∑ u ∈ s, f u ω) law
      exact hh.add (ih hs)

theorem guardedTotalCount_measurable
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good) :
    Measurable (guardedTotalCount M P good) :=
  (unboundedState_count_measurable M P).indicator hgood

open Classical in
theorem guardedTotalCount_integrable
    (M : Specification Sigma Q rho) (P : Parameters)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good) :
    Integrable (guardedTotalCount M P good) law := by
  have heq : guardedTotalCount M P good =
      (fun ω => ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        guardedSampleCount M P good q r ω) := funext (guardedTotalCount_sum M P good)
  rw [heq]
  apply integrable_finite_sum
  intro q hq
  apply integrable_finite_sum
  intro r hr
  exact guardedSampleCount_integrable M P good q r hgood
    ((uncappedEnvironment_measurable M P).2.2 q r)

open Classical in
/-- The complete guarded sample-budget expectation for the implemented algorithm. -/
theorem guardedTotalCount_integral_le
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good)
    (heps : P.epsilon < 1)
    (hlower : ∀ ω ∈ good, ∀ q,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N) :
    (∫ ω, guardedTotalCount M P good ω ∂law) ≤
      (M.schedule.length : ℝ) * (P.alpha : ℝ) *
        (P.kappa : ℝ) / (1 - P.epsilon) := by
  have hint : ∀ q r, Integrable (guardedSampleCount M P good q r) law :=
    fun q r => guardedSampleCount_integrable M P good q r hgood
      ((uncappedEnvironment_measurable M P).2.2 q r)
  have hrow : ∀ q, Integrable
      (fun ω => ∑ r ∈ Finset.range P.alpha, guardedSampleCount M P good q r ω) law :=
    fun q => integrable_finite_sum _ _ (fun r _ => hint q r)
  have heq : guardedTotalCount M P good =
      (fun ω => ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        guardedSampleCount M P good q r ω) := funext (guardedTotalCount_sum M P good)
  rw [heq, integral_finsetSum _ (fun q _ => hrow q)]
  calc
    _ = ∑ q ∈ M.schedule.toFinset, ∑ r ∈ Finset.range P.alpha,
        ∫ ω, guardedSampleCount M P good q r ω ∂law := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [integral_finsetSum _ (fun r _ => hint q r)]
    _ ≤ ∑ _q ∈ M.schedule.toFinset, ∑ _r ∈ Finset.range P.alpha,
        (P.kappa : ℝ) / (1 - P.epsilon) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro r hr
      exact actual_guardedSampleCount_integral_le M P hcongr hbeta hgamma hkappa
        good hgood q r heps (fun ω hω => hlower ω hω q)
    _ = (M.schedule.length : ℝ) * (P.alpha : ℝ) *
        (P.kappa : ℝ) / (1 - P.epsilon) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        List.toFinset_card_of_nodup M.schedule_nodup]
      ring

/-- The sample budget tail is at most 1/16 on the complete good-history event. -/
theorem guardedTotalCount_tail_le
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good)
    (heps : P.epsilon < 1)
    (hlower : ∀ ω ∈ good, ∀ q,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N)
    (hbudget0 : 0 < P.budget)
    (hbudget : 16 * ((M.schedule.length : ℝ) * (P.alpha : ℝ) *
      (P.kappa : ℝ) / (1 - P.epsilon)) ≤ (P.budget : ℝ)) :
    prob (law : Measure (Outcome Sigma Q rho))
      {ω | (P.budget : ℝ) ≤ guardedTotalCount M P good ω} ≤ 1 / 16 := by
  have hb : (0 : ℝ) < (P.budget : ℝ) := by exact_mod_cast hbudget0
  have hnonneg : ∀ ω, 0 ≤ guardedTotalCount M P good ω := by
    intro ω
    by_cases hω : ω ∈ good
    · simpa only [guardedTotalCount, Set.indicator_of_mem hω] using
        (Nat.cast_nonneg (unboundedState M P ω).numberSamples :
          (0 : ℝ) ≤ ((unboundedState M P ω).numberSamples : ℝ))
    · simp only [guardedTotalCount, Set.indicator_of_notMem hω, le_refl]
  have hm := guardedTotalCount_integral_le M P hcongr hbeta hgamma hkappa
    good hgood heps hlower
  have hmean : (∫ ω, guardedTotalCount M P good ω ∂law) ≤ (P.budget : ℝ) / 16 := by
    linarith
  calc
    _ ≤ (∫ ω, guardedTotalCount M P good ω ∂law) / (P.budget : ℝ) :=
      budget_probability_le _ _ _ hb (guardedTotalCount_integrable M P good hgood)
        hnonneg (measurableSet_le measurable_const (guardedTotalCount_measurable M P good hgood))
    _ ≤ ((P.budget : ℝ) / 16) / (P.budget : ℝ) :=
      div_le_div_of_nonneg_right hmean hb.le
    _ = 1 / 16 := by field_simp [ne_of_gt hb]

/-- The actual capped core follows from the history accuracy theorem and its configured budget. -/
theorem actual_core_failure_of_good_histories
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (good : Set (Outcome Sigma Q rho)) (hgood : MeasurableSet good)
    (heps : P.epsilon < 1) (interval : Set ℝ)
    (hfinal : ∀ ω ∈ good, uncappedEstimate M P ω ∈ interval)
    (hlower : ∀ ω ∈ good, ∀ q,
      (1 - P.epsilon) * ((canonicalBank M q).card : ℝ) ≤
        (uncappedEnvironment M P ω q).N)
    (hbad : prob (law : Measure (Outcome Sigma Q rho)) goodᶜ ≤ 1 / 16)
    (hbudget0 : 0 < P.budget)
    (hbudget : 16 * ((M.schedule.length : ℝ) * (P.alpha : ℝ) *
      (P.kappa : ℝ) / (1 - P.epsilon)) ≤ (P.budget : ℝ)) :
    prob (law : Measure (Outcome Sigma Q rho))
      {ω | coreEstimate M P ω ∉ interval} ≤ 3 / 16 := by
  have htail := guardedTotalCount_tail_le M P hcongr hbeta hgamma hkappa
    good hgood heps hlower hbudget0 hbudget
  have hcount : ∀ ω ∈ good, ((unboundedState M P ω).numberSamples : ℝ) ≤
      guardedTotalCount M P good ω := by
    intro ω hω
    simp only [guardedTotalCount, Set.indicator_of_mem hω, le_refl]
  have hcover := core_failure_guarded_subset M P interval good
    (guardedTotalCount M P good) hfinal hcount
  calc
    _ ≤ prob (law : Measure (Outcome Sigma Q rho))
      (goodᶜ ∪ {ω | (P.budget : ℝ) ≤ guardedTotalCount M P good ω}) := prob_mono _ hcover
    _ ≤ prob (law : Measure (Outcome Sigma Q rho)) goodᶜ +
      prob (law : Measure (Outcome Sigma Q rho))
        {ω | (P.budget : ℝ) ≤ guardedTotalCount M P good ω} := prob_union_le _ _ _
    _ ≤ 3 / 16 := by linarith

end EquivalenceCounting.TreeAlgorithm
