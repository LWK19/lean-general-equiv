import LeanGeneralEquiv.TreeSamplerBridge
import LeanGeneralEquiv.TreeFixedMoments
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting
namespace TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

theorem normalizer_congr_scales
    (M : Specification Sigma Q rho)
    (env env' : Environment Sigma Q rho)
    (h : ∀ q, (env q).R = (env' q).R) (q : Q) :
    normalizer M env q = normalizer M env' q := by
  exact normalizer_ext M env env' q (fun τ hτ i => h _)

/-- Recompute sampling scales from a fixed vector of numerical estimates. -/
noncomputable def deriveScaleStep
    (M : Specification Sigma Q rho) (P : Parameters)
    (estimates : Q → ℝ) (h : Q → ℝ) (q : Q) : ℝ :=
  max (normalizer M (scaleEnvironment h) q)
    (estimates q / (P.kappa : ℝ))

noncomputable def deriveScales
    (M : Specification Sigma Q rho) (P : Parameters)
    (pre : List Q) (estimates : Q → ℝ) : Q → ℝ :=
  TreeReplay.run (deriveScaleStep M P estimates) pre (fun _ => 1)

open Classical in
/-- The scale vector is determined by the stored estimates, without using samples. -/
theorem deriveScales_run
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (estimates : Q → ℝ)
    (schedule : List Q) (env : Environment Sigma Q rho) (h : Q → ℝ)
    (hnodup : schedule.Nodup)
    (hinit : ∀ q, (env q).R = h q)
    (hest : ∀ q ∈ schedule,
      (TreeReplay.run (estimateAndSample M P ω) schedule env q).N = estimates q) :
    ∀ q, (TreeReplay.run (estimateAndSample M P ω) schedule env q).R =
      TreeReplay.run (deriveScaleStep M P estimates) schedule h q := by
  induction schedule generalizing env h with
  | nil => exact hinit
  | cons q qs ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hq, hqs⟩
      have hhead : (estimateAndSample M P ω env q).N = estimates q := by
        have hh := hest q (by simp)
        rw [TreeReplay.run_cons,
          TreeReplay.run_preserves _ _ _ _ hq] at hh
        simpa [Function.update] using hh
      have hm : normalizer M env q = normalizer M (scaleEnvironment h) q :=
        normalizer_congr_scales M env (scaleEnvironment h) hinit q
      have hR : (estimateAndSample M P ω env q).R =
          deriveScaleStep M P estimates h q := by
        rw [estimateAndSample_scale, hhead, hm]
        rfl
      have hnext : ∀ z,
          (Function.update env q (estimateAndSample M P ω env q) z).R =
          Function.update h q (deriveScaleStep M P estimates h q) z := by
        intro z
        by_cases hz : z = q
        · subst z
          simpa [Function.update] using hR
        · simpa [Function.update, hz] using hinit z
      have htail : ∀ z ∈ qs,
          (TreeReplay.run (estimateAndSample M P ω) qs
            (Function.update env q (estimateAndSample M P ω env q)) z).N =
            estimates z := by
        intro z hz
        exact hest z (by simp [hz])
      simpa only [TreeReplay.run_cons] using
        ih (Function.update env q (estimateAndSample M P ω env q))
          (Function.update h q (deriveScaleStep M P estimates h q))
          hqs hnext htail

open Classical in
noncomputable def prefixEstimates
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) : Q → ℝ :=
  fun q => if q ∈ pre then
    (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).N
  else 1

theorem deriveScales_prefix
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) (hpre : pre.Nodup) :
    deriveScales M P pre (prefixEstimates M P ω pre) =
      fun q => (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).R := by
  funext q
  symm
  apply deriveScales_run M P ω _ pre initialEnvironment (fun _ => 1) hpre
  · intro z; rfl
  · intro z hz
    simp only [prefixEstimates,ite_eq_left hz]

/-- Replaying the actual prefix using its derived history gives the same environment. -/
theorem replay_derived_prefix
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) (hpre : pre.Nodup) :
    TreeReplay.run
        (fixedEstimateAndSample M P ω
          (deriveScales M P pre (prefixEstimates M P ω pre)))
        pre initialEnvironment =
      TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment := by
  apply fixed_prefix_eq M P ω _ pre hpre
  intro q hq
  rw [deriveScales_prefix M P ω pre hpre]

/-- Stored estimates in a processed prefix belong to the rounding grid. -/
theorem run_estimate_grid
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q)
    (env : Environment Sigma Q rho) (hpre : pre.Nodup)
    (q : Q) (hq : q ∈ pre) :
    TreeProcess.Concentration.IsGridValue P.epsilon
      (TreeReplay.run (estimateAndSample M P ω) pre env q).N := by
  induction pre generalizing env with
  | nil => cases hq
  | cons p ps ih =>
      rcases List.nodup_cons.mp hpre with ⟨hp, hps⟩
      by_cases hqp : q = p
      · subst q
        rw [TreeReplay.run_cons, TreeReplay.run_preserves _ _ _ _ hp]
        simp only [Function.update]
        exact roundUp_gridValue _ _
      · have hqps : q ∈ ps := (List.mem_cons.mp hq).resolve_left hqp
        rw [TreeReplay.run_cons]
        exact ih _ hps hqps

theorem prefixEstimates_grid
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) (hpre : pre.Nodup) :
    ∀ q, TreeProcess.Concentration.IsGridValue P.epsilon
      (prefixEstimates M P ω pre q) := by
  intro q
  by_cases hq : q ∈ pre
  · simpa only [prefixEstimates,ite_eq_left hq] using
      run_estimate_grid M P ω pre initialEnvironment hpre q hq
  · simp only [prefixEstimates, ite_eq_right hq]
    exact ⟨1, by omega, Or.inl (by norm_num)⟩

/-- A processed prefix is unchanged by later updates to distinct states. -/
theorem run_prefix_agrees
    (step : Environment Sigma Q rho → Q → Entry Sigma rho)
    (pre post : List Q) (env : Environment Sigma Q rho)
    (hnodup : (pre ++ post).Nodup) (q : Q) (hq : q ∈ pre) :
    TreeReplay.run step (pre ++ post) env q = TreeReplay.run step pre env q := by
  have hnot : q ∉ post := by
    intro hp
    exact (List.nodup_append.mp hnodup).2.2 q hq q hp rfl
  rw [TreeReplay.run_append, TreeReplay.run_preserves _ _ _ _ hnot]

/-- The next estimate computed using a fixed prefix history. -/
noncomputable def frozenEstimate
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) (q : Q) (h : Q → ℝ) : ℝ :=
  (fixedEstimateAndSample M P ω h
    (TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment) q).N

theorem frozenEstimate_derived
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre : List Q) (q : Q)
    (hpre : pre.Nodup) :
    frozenEstimate M P ω pre q
        (deriveScales M P pre (prefixEstimates M P ω pre)) =
      (estimateAndSample M P ω
        (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment) q).N := by
  unfold frozenEstimate
  rw [replay_derived_prefix M P ω pre hpre]
  rfl

/-- Extending a derived prefix by the rest of the schedule preserves every
scale already computed in the prefix. -/
theorem deriveFullScales_prefix
    (M : Specification Sigma Q rho) (P : Parameters)
    (N : Q → ℝ) (pre post : List Q)
    (hsplit : M.schedule = pre ++ post) (q : Q) (hq : q ∈ pre) :
    deriveScales M P M.schedule N q = deriveScales M P pre N q := by
  unfold deriveScales
  rw [hsplit]
  have hnot : q ∉ post := by
    intro hqpost
    have hn : (pre ++ post).Nodup := hsplit ▸ M.schedule_nodup
    exact (List.nodup_append.mp hn).2.2 q hq q hqpost rfl
  rw [TreeReplay.run_append, TreeReplay.run_preserves _ _ _ _ hnot]

theorem deriveScales_valid
    (M : Specification Sigma Q rho) (P : Parameters) (N : Q → ℝ) :
    ValidScales M (deriveScales M P M.schedule N) := by
  intro q
  obtain ⟨pre, post, hs⟩ := List.append_of_mem (M.schedule_complete q)
  let env : Q → ℝ := TreeReplay.run (deriveScaleStep M P N) pre (fun _ => 1)
  have hR : ∀ τ ∈ M.incoming q, ∀ i,
      (scaleEnvironment env (τ.children i) : Entry Sigma rho).R =
        deriveScales M P M.schedule N (τ.children i) := by
    intro τ hτ i
    exact (deriveFullScales_prefix M P N pre (q :: post) hs
      (τ.children i) (child_in_prefix M pre post q hs hτ i)).symm
  have hm : normalizer M (scaleEnvironment env) q =
      fixedNormalizer M (deriveScales M P M.schedule N) q :=
    normalizer_ext M _ _ q hR
  have hnodup : (pre ++ q :: post).Nodup := hs ▸ M.schedule_nodup
  have hnot : q ∉ post :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hq : deriveScales M P M.schedule N q =
      deriveScaleStep M P N env q := by
    unfold deriveScales
    rw [hs, TreeReplay.run_result_at _ pre post _ q hnot]
  rw [← hm, hq]
  exact le_max_left _ _

theorem replay_full_derived_prefix
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre post : List Q)
    (hsplit : M.schedule = pre ++ post) :
    TreeReplay.run
        (fixedEstimateAndSample M P ω
          (deriveScales M P M.schedule (prefixEstimates M P ω pre)))
        pre initialEnvironment =
      TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment := by
  have hnodup : (pre ++ post).Nodup := hsplit ▸ M.schedule_nodup
  have hpre : pre.Nodup := (List.nodup_append.mp hnodup).1
  apply fixed_prefix_eq M P ω _ pre hpre
  intro q hq
  rw [deriveFullScales_prefix M P _ pre post hsplit q hq,
    deriveScales_prefix M P ω pre hpre]

theorem frozenEstimate_full_derived
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (pre post : List Q) (q : Q)
    (hsplit : M.schedule = pre ++ post) :
    frozenEstimate M P ω pre q
        (deriveScales M P M.schedule (prefixEstimates M P ω pre)) =
      (estimateAndSample M P ω
        (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment) q).N := by
  unfold frozenEstimate
  rw [replay_full_derived_prefix M P ω pre post hsplit]
  rfl

open Classical in
/-- The finite collection of good prefix histories. -/
noncomputable def goodPrefixHistories
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat) (pre : List Q) : Finset (Q → ℝ) :=
  (TreeProcess.Concentration.roundedHistories P.epsilon U
    (deriveScales M P M.schedule)).filter fun h =>
    ∃ N : Q → ℝ,
      (∀ q, TreeProcess.Concentration.IsGridValue P.epsilon (N q)) ∧
      (∀ q, N q ≤ (1 + P.epsilon) * (U : ℝ)) ∧
      (∀ q ∈ pre, N q ∈ Set.Icc
        ((1 - P.epsilon) * (C q : ℝ))
        ((1 + P.epsilon) * (C q : ℝ))) ∧
      (∀ q, q ∉ pre → N q = 1) ∧
      deriveScales M P M.schedule N = h

open Classical in
theorem goodPrefixHistories_card
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat) (pre : List Q) :
    (goodPrefixHistories M P C U pre).card ≤
      (9 * U) ^ Fintype.card Q := by
  exact (Finset.card_filter_le _ _).trans
    (TreeProcess.Concentration.roundedHistories_card_le P.epsilon U
      (deriveScales M P M.schedule))

open Classical in
theorem deriveScales_mem_goodPrefixHistories
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat) (ω : Outcome Sigma Q rho)
    (pre : List Q) (hpre : pre.Nodup)
    (heps : 0 < P.epsilon) (hepsHalf : P.epsilon ≤ 1 / 2)
    (hU : 1 ≤ U) (hC : ∀ q, C q ≤ U)
    (hgood : ∀ q ∈ pre,
      (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).N ∈
        Set.Icc ((1 - P.epsilon) * (C q : ℝ))
          ((1 + P.epsilon) * (C q : ℝ))) :
    deriveScales M P M.schedule (prefixEstimates M P ω pre) ∈
      goodPrefixHistories M P C U pre := by
  have hgrid := prefixEstimates_grid M P ω pre hpre
  have hupper : ∀ q,
      prefixEstimates M P ω pre q ≤ (1 + P.epsilon) * (U : ℝ) := by
    intro q
    by_cases hq : q ∈ pre
    · simp only [prefixEstimates,ite_eq_left hq]
      exact (hgood q hq).2.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hC q) (by linarith))
    · simp only [prefixEstimates, ite_eq_right hq]
      have hUr : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
      nlinarith
  apply Finset.mem_filter.mpr
  refine ⟨TreeProcess.Concentration.mem_roundedHistories
    (deriveScales M P M.schedule) _ heps hepsHalf hgrid hupper, ?_⟩
  refine ⟨prefixEstimates M P ω pre, hgrid, hupper, ?_, ?_, rfl⟩
  · intro q hq
    simpa only [prefixEstimates,ite_eq_left hq] using hgood q hq
  · intro q hq
    simp only [prefixEstimates, ite_eq_right hq]

private theorem exists_first_bad {T : Type*} (l : List T) (bad : T → Prop)
    (hex : ∃ q ∈ l, bad q) :
    ∃ pre q post, l = pre ++ q :: post ∧ bad q ∧ ∀ p ∈ pre, ¬ bad p := by
  induction l with
  | nil =>
      obtain ⟨q, hq, _⟩ := hex
      cases hq
  | cons q qs ih =>
      by_cases hq : bad q
      · exact ⟨[], q, qs, rfl, hq, by simp⟩
      · obtain ⟨p, hp, hbad⟩ := hex
        have hpqs : p ∈ qs := (List.mem_cons.mp hp).resolve_left
          (by intro h; subst p; exact hq hbad)
        obtain ⟨pre, p, post, heq, hpbad, hpre⟩ := ih ⟨p, hpqs, hbad⟩
        refine ⟨q :: pre, p, post, ?_, hpbad, ?_⟩
        · simpa only [List.cons_append] using congrArg (List.cons q) heq
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hq
          · exact hpre x hx

/-- Actual failure is covered pointwise by a fixed good-prefix history.
The fixed history is drawn from a finite set defined without reference to ω. -/
theorem first_failure_cover
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat)
    (heps : 0 < P.epsilon) (hepsHalf : P.epsilon ≤ 1 / 2)
    (hU : 1 ≤ U) (hC : ∀ q, C q ≤ U)
    (ω : Outcome Sigma Q rho)
    (hbad : ∃ q ∈ M.schedule,
      (uncappedEnvironment M P ω q).N ∉
        Set.Icc ((1 - P.epsilon) * (C q : ℝ))
          ((1 + P.epsilon) * (C q : ℝ))) :
    ∃ pre q post, M.schedule = pre ++ q :: post ∧
      ∃ h ∈ goodPrefixHistories M P C U pre,
        frozenEstimate M P ω pre q h ∉
          Set.Icc ((1 - P.epsilon) * (C q : ℝ))
            ((1 + P.epsilon) * (C q : ℝ)) := by
  obtain ⟨pre, q, post, heq, hqbad, hpreGood⟩ :=
    exists_first_bad M.schedule (fun q =>
      (uncappedEnvironment M P ω q).N ∉
        Set.Icc ((1 - P.epsilon) * (C q : ℝ))
          ((1 + P.epsilon) * (C q : ℝ))) hbad
  have hnodup : (pre ++ q :: post).Nodup := heq ▸ M.schedule_nodup
  have hpre : pre.Nodup := (List.nodup_append.mp hnodup).1
  have hqpost : q ∉ post :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hgood : ∀ p ∈ pre,
      (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment p).N ∈
        Set.Icc ((1 - P.epsilon) * (C p : ℝ))
          ((1 + P.epsilon) * (C p : ℝ)) := by
    intro p hp
    have hh : (uncappedEnvironment M P ω p).N ∈
        Set.Icc ((1 - P.epsilon) * (C p : ℝ))
          ((1 + P.epsilon) * (C p : ℝ)) := not_not.mp (hpreGood p hp)
    have hagree := run_prefix_agrees (estimateAndSample M P ω)
      pre (q :: post) initialEnvironment hnodup p hp
    change (TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment p).N ∈ _ at hh
    rw [heq, hagree] at hh
    exact hh
  refine ⟨pre, q, post, heq, deriveScales M P M.schedule (prefixEstimates M P ω pre),
    deriveScales_mem_goodPrefixHistories M P C U ω pre hpre
      heps hepsHalf hU hC hgood, ?_⟩
  rw [frozenEstimate_full_derived M P ω pre (q :: post) q heq]
  change (TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment q).N ∉ _ at hqbad
  rw [heq, TreeReplay.run_result_at _ _ _ _ _ hqpost] at hqbad
  exact hqbad


noncomputable def historyPrefix
    (M : Specification Sigma Q rho) (i : Fin M.schedule.length) : List Q :=
  M.schedule.take i.val

noncomputable def historyState
    (M : Specification Sigma Q rho) (i : Fin M.schedule.length) : Q :=
  M.schedule[i.val]

noncomputable def fixedFailureAt
    (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (i : Fin M.schedule.length) (h : Q → ℝ) :
    Set (Outcome Sigma Q rho) :=
  {ω | frozenEstimate M P ω (historyPrefix M i) (historyState M i) h ∉
    Set.Icc ((1 - P.epsilon) * (C (historyState M i) : ℝ))
      ((1 + P.epsilon) * (C (historyState M i) : ℝ))}

def actualEstimateFailure
    (M : Specification Sigma Q rho) (P : Parameters) (C : Q → Nat) :
    Set (Outcome Sigma Q rho) :=
  {ω | ∃ q ∈ M.schedule, (uncappedEnvironment M P ω q).N ∉
    Set.Icc ((1 - P.epsilon) * (C q : ℝ))
      ((1 + P.epsilon) * (C q : ℝ))}

theorem first_failure_cover_index
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat)
    (heps : 0 < P.epsilon) (hepsHalf : P.epsilon ≤ 1 / 2)
    (hU : 1 ≤ U) (hC : ∀ q, C q ≤ U)
    (ω : Outcome Sigma Q rho) (hbad : ω ∈ actualEstimateFailure M P C) :
    ∃ i : Fin M.schedule.length,
      ∃ h ∈ goodPrefixHistories M P C U (historyPrefix M i),
        ω ∈ fixedFailureAt M P C i h := by
  obtain ⟨pre, q, post, hsplit, h, hh, hfail⟩ :=
    first_failure_cover M P C U heps hepsHalf hU hC ω hbad
  have hi : pre.length < M.schedule.length := by
    rw [hsplit, List.length_append, List.length_cons]
    omega
  let i : Fin M.schedule.length := ⟨pre.length, hi⟩
  have hprefix : historyPrefix M i = pre := by
    simp [historyPrefix, i, hsplit]
  have hstate : historyState M i = q := by
    simp [historyState, i, hsplit]
  refine ⟨i, h, ?_, ?_⟩
  · simpa only [hprefix] using hh
  · simpa only [fixedFailureAt, Set.mem_ofPred_eq, hprefix, hstate] using hfail

open Classical in
theorem schedule_card [Fintype Q] (M : Specification Sigma Q rho) :
    Fintype.card Q = M.schedule.length := by
  have hset : M.schedule.toFinset = (Finset.univ : Finset Q) := by
    ext q
    simp [M.schedule_complete q]
  have hcard := List.toFinset_card_of_nodup M.schedule_nodup
  simpa only [hset, Finset.card_univ] using hcard

/-- This applies the generic history union bound to the concrete algorithmic
first-failure cover above; the remaining input is a bound for each fixed history. -/
theorem actual_failure_le_of_fixed
    [Fintype Q] (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat)
    (heps : 0 < P.epsilon) (hepsHalf : P.epsilon ≤ 1 / 2)
    (hU : 1 ≤ U) (hC : ∀ q, C q ≤ U)
    (hfixed : ∀ (i : Fin M.schedule.length) h,
      h ∈ goodPrefixHistories M P C U (historyPrefix M i) →
      TreeProcess.Concentration.prob
        (law : Measure (Outcome Sigma Q rho)) (fixedFailureAt M P C i h) ≤
          (1 / 2 : ℝ) ^
            TreeProcess.Concentration.repairedGamma U M.schedule.length) :
    TreeProcess.Concentration.prob
      (law : Measure (Outcome Sigma Q rho)) (actualEstimateFailure M P C) ≤ 1 / 16 := by
  have hM : 0 < M.schedule.length := by
    have hm := M.schedule_complete M.final
    cases hs : M.schedule with
    | nil => simp [hs] at hm
    | cons q qs => simp only [List.length_cons]; omega
  refine TreeProcess.Concentration.history_union_bound
    (law : Measure (Outcome Sigma Q rho)) (by omega) hM
    (fun i => goodPrefixHistories M P C U (historyPrefix M i)) ?_
    (fixedFailureAt M P C) (actualEstimateFailure M P C) ?_ hfixed
  · intro i
    simpa only [TreeProcess.Concentration.historyCap, schedule_card M] using
      goodPrefixHistories_card M P C U (historyPrefix M i)
  · exact first_failure_cover_index M P C U heps hepsHalf hU hC


/-- The replica index attached to a normalization or final draw. -/
def drawReplica : Draw Sigma Q rho → Nat
  | .normalization r _ _ _ => r
  | .final r _ _ => r

def SameReplicaSource (r : Nat) (ω ω' : Outcome Sigma Q rho) : Prop :=
  ∀ d, drawReplica d = r → ω d = ω' d

def SameReplicaEnvironment (r : Nat)
    (env env' : Environment Sigma Q rho) : Prop :=
  (∀ q, (env q).R = (env' q).R) ∧
    ∀ q, (env q).S r = (env' q).S r

theorem union_congr_replica
    (M : Specification Sigma Q rho)
    (env env' : Environment Sigma Q rho)
    (ω ω' : Outcome Sigma Q rho) (q : Q) (r : Nat) (m : ℝ)
    (henv : SameReplicaEnvironment r env env')
    (hω : SameReplicaSource r ω ω') :
    union M env ω q r m = union M env' ω' q r m := by
  have hcand : ∀ τ, candidates env r τ = candidates env' r τ := by
    intro τ
    unfold candidates
    have heq : (fun i : Fin τ.arity => (env (τ.children i)).S r) =
        (fun i : Fin τ.arity => (env' (τ.children i)).S r) := by
      funext i
      exact henv.2 _
    rw [heq]
  have hscale : ∀ τ, transitionScale env τ = transitionScale env' τ := by
    intro τ
    unfold transitionScale
    exact Finset.prod_congr rfl (fun i _ => henv.1 _)
  have hnorm : ∀ i t, ω (Draw.normalization r q i t) =
      ω' (Draw.normalization r q i t) := fun i t => hω _ rfl
  ext t
  simp only [mem_union, hcand, hscale, hnorm]

theorem fixed_step_congr_replica
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (env env' : Environment Sigma Q rho)
    (ω ω' : Outcome Sigma Q rho) (q : Q) (r : Nat)
    (henv : SameReplicaEnvironment r env env')
    (hω : SameReplicaSource r ω ω') :
    (fixedEstimateAndSample M P ω h env q).R =
        (fixedEstimateAndSample M P ω' h env' q).R ∧
      (fixedEstimateAndSample M P ω h env q).S r =
        (fixedEstimateAndSample M P ω' h env' q).S r := by
  refine ⟨rfl, ?_⟩
  have hm := normalizer_congr_scales M env env' henv.1 q
  have hu := union_congr_replica M env env' ω ω' q r
    (normalizer M env q) henv hω
  change (union M env ω q r (normalizer M env q)).filter
      (fun t => ω (Draw.final r q t) < normalizer M env q / h q) =
    (union M env' ω' q r (normalizer M env' q)).filter
      (fun t => ω' (Draw.final r q t) < normalizer M env' q / h q)
  rw [hu, hm]
  congr 1
  funext t
  rw [hω (Draw.final r q t) rfl]

theorem frozen_run_congr_replica
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (schedule : List Q) (env env' : Environment Sigma Q rho)
    (ω ω' : Outcome Sigma Q rho) (r : Nat)
    (henv : SameReplicaEnvironment r env env')
    (hω : SameReplicaSource r ω ω') :
    SameReplicaEnvironment r
      (TreeReplay.run (fixedEstimateAndSample M P ω h) schedule env)
      (TreeReplay.run (fixedEstimateAndSample M P ω' h) schedule env') := by
  induction schedule generalizing env env' with
  | nil => exact henv
  | cons q qs ih =>
      rw [TreeReplay.run_cons, TreeReplay.run_cons]
      apply ih
      have hstep := fixed_step_congr_replica M P h env env' ω ω' q r henv hω
      constructor
      · intro p
        by_cases hp : p = q
        · subst p
          simpa [Function.update] using hstep.1
        · simpa [Function.update, hp] using henv.1 p
      · intro p
        by_cases hp : p = q
        · subst p
          simpa [Function.update] using hstep.2
        · simpa [Function.update, hp] using henv.2 p

noncomputable def frozenHat
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q)
    (q : Q) (h : Q → ℝ) (r : Nat) (ω : Outcome Sigma Q rho) :
    Finset (Tree Sigma rho) :=
  let env := TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment
  union M env ω q r (normalizer M env q)

theorem frozenHat_congr_replica
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q)
    (q : Q) (h : Q → ℝ) (r : Nat) (ω ω' : Outcome Sigma Q rho)
    (hω : SameReplicaSource r ω ω') :
    frozenHat M P pre q h r ω = frozenHat M P pre q h r ω' := by
  have henv := frozen_run_congr_replica M P h pre initialEnvironment
    initialEnvironment ω ω' r ⟨fun _ => rfl, fun _ => rfl⟩ hω
  have hm := normalizer_congr_scales M _ _ henv.1 q
  unfold frozenHat
  rw [union_congr_replica M _ _ ω ω' q r _ henv hω, hm]



theorem union_congr_predecessors
    (M : Specification Sigma Q rho) (env env' : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) (m : ℝ)
    (henv : ∀ τ ∈ M.incoming q, ∀ i, env (τ.children i) = env' (τ.children i)) :
    union M env ω q r m = union M env' ω q r m := by
  have hcand : ∀ τ ∈ M.incoming q, candidates env r τ = candidates env' r τ := by
    intro τ hτ
    unfold candidates
    have h : (fun i : Fin τ.arity => (env (τ.children i)).S r) =
        (fun i : Fin τ.arity => (env' (τ.children i)).S r) := by
      funext i
      rw [henv τ hτ i]
    rw [h]
  have hscale : ∀ τ ∈ M.incoming q,
      transitionScale env τ = transitionScale env' τ := by
    intro τ hτ
    exact transitionScale_ext env env' τ
      (fun i => congrArg Entry.R (henv τ hτ i))
  ext t
  rw [mem_union, mem_union]
  constructor
  · rintro ⟨i, hi, hc, hn, ho, he⟩
    have hτ : (M.incoming q)[i] ∈ M.incoming q := List.getElem_mem hi
    refine ⟨i, hi, ?_, ?_, ho, he⟩
    · simpa only [hcand _ hτ] using hc
    · simpa only [hscale _ hτ] using hn
  · rintro ⟨i, hi, hc, hn, ho, he⟩
    have hτ : (M.incoming q)[i] ∈ M.incoming q := List.getElem_mem hi
    refine ⟨i, hi, ?_, ?_, ho, he⟩
    · simpa only [hcand _ hτ] using hc
    · simpa only [hscale _ hτ] using hn

/-- The preliminary set at the next state is unaffected by processing later states. -/
theorem fixedPreliminary_eq_frozenHat
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (ω : Outcome Sigma Q rho) (pre post : List Q) (q : Q)
    (hsplit : M.schedule = pre ++ q :: post) (r : Nat) :
    fixedPreliminary M P h ω q r = frozenHat M P pre q h r ω := by
  let env := TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment
  have hnodup : (pre ++ q :: post).Nodup := hsplit ▸ M.schedule_nodup
  have hentry : ∀ τ ∈ M.incoming q, ∀ i,
      env (τ.children i) = fixedEnvironment M P ω h (τ.children i) := by
    intro τ hτ i
    symm
    change TreeReplay.run (fixedEstimateAndSample M P ω h)
      M.schedule initialEnvironment (τ.children i) = env (τ.children i)
    rw [hsplit]
    exact run_prefix_agrees (fixedEstimateAndSample M P ω h)
      pre (q :: post) initialEnvironment hnodup _
      (child_in_prefix M pre post q hsplit hτ i)
  have hm : normalizer M env q = fixedNormalizer M h q := by
    apply normalizer_ext M env (scaleEnvironment h) q
    intro τ hτ i
    rw [hentry τ hτ i]
    exact fixedEnvironment_scales M P h ω _
  change union M (fixedEnvironment M P ω h) ω q r (fixedNormalizer M h q) =
    union M env ω q r (normalizer M env q)
  rw [hm]
  exact (union_congr_predecessors M env (fixedEnvironment M P ω h)
    ω q r (fixedNormalizer M h q) hentry).symm

inductive ReplicaDraw (Sigma : Type u) (Q : Type v) (rho : Nat) where
  | normalization (q : Q) (transitionIndex : Nat) (t : Tree Sigma rho)
  | final (q : Q) (t : Tree Sigma rho)

def embedReplica (r : Nat) : ReplicaDraw Sigma Q rho → Draw Sigma Q rho
  | .normalization q i t => .normalization r q i t
  | .final q t => .final r q t

def forgetReplica : Draw Sigma Q rho → ReplicaDraw Sigma Q rho
  | .normalization _ q i t => .normalization q i t
  | .final _ q t => .final q t

@[simp] theorem embed_forgetReplica (d : Draw Sigma Q rho) :
    embedReplica (drawReplica d) (forgetReplica d) = d := by cases d <;> rfl

theorem embedReplica_injective (r : Nat) :
    Function.Injective (embedReplica (Sigma := Sigma) (Q := Q) (rho := rho) r) := by
  intro d e h
  cases d <;> cases e <;> cases h <;> rfl

theorem embedReplica_pair_injective :
    Function.Injective (fun p : Nat × ReplicaDraw Sigma Q rho => embedReplica p.1 p.2) := by
  rintro ⟨r, d⟩ ⟨s, e⟩ h
  cases d <;> cases e <;> cases h <;> rfl

abbrev ReplicaOutcome (Sigma : Type u) (Q : Type v) (rho : Nat) :=
  ReplicaDraw Sigma Q rho → ℝ

def replicaSource (ω : Outcome Sigma Q rho) (r : Nat) : ReplicaOutcome Sigma Q rho :=
  fun d => ω (embedReplica r d)

theorem measurable_replicaSource (r : Nat) :
    Measurable (fun ω : Outcome Sigma Q rho => replicaSource ω r) := by
  exact Measurable.of_eval fun d => measurable_pi_apply _

noncomputable def replicaLaw : Measure (ReplicaOutcome Sigma Q rho) :=
  Measure.infinitePi (fun _ : ReplicaDraw Sigma Q rho => uniformCoin)

instance replicaLaw_isProbability :
    IsProbabilityMeasure (replicaLaw : Measure (ReplicaOutcome Sigma Q rho)) := by
  unfold replicaLaw
  infer_instance

theorem replicaSource_map (r : Nat) :
    Measure.map (fun ω : Outcome Sigma Q rho => replicaSource ω r) law =
      (replicaLaw : Measure (ReplicaOutcome Sigma Q rho)) := by
  exact Measure.map_infinitePi_infinitePi_of_inj (embedReplica_injective r)

theorem replicaSource_joint_map :
    Measure.map (replicaSource (Sigma := Sigma) (Q := Q) (rho := rho)) law =
      Measure.infinitePi (fun _ : Nat =>
        (replicaLaw : Measure (ReplicaOutcome Sigma Q rho))) := by
  let paired : Outcome Sigma Q rho → (Nat × ReplicaDraw Sigma Q rho → ℝ) :=
    fun ω p => ω (embedReplica p.1 p.2)
  have hp : Measurable paired := Measurable.of_eval fun p => measurable_pi_apply _
  have hc : Measurable
      (fun f : Nat × ReplicaDraw Sigma Q rho → ℝ => fun r d => f (r, d)) :=
    Measurable.of_eval fun r => Measurable.of_eval fun d => measurable_pi_apply _
  have hmap : Measure.map paired law =
      Measure.infinitePi (fun _ : Nat × ReplicaDraw Sigma Q rho => uniformCoin) :=
    Measure.map_infinitePi_infinitePi_of_inj embedReplica_pair_injective
  have hcur := Measure.infinitePi_map_curry
    (fun (_ : Nat) (_ : ReplicaDraw Sigma Q rho) => uniformCoin)
  change Measure.map
    ((fun (f : Nat × ReplicaDraw Sigma Q rho → ℝ) r d => f (r, d)) ∘ paired)
    law = _
  rw [← Measure.map_map hc hp, hmap]
  exact hcur

/-- Entire coin vectors belonging to different replicas are mutually independent. -/
theorem replicaSource_independent :
    ProbabilityTheory.iIndepFun
      (fun r (ω : Outcome Sigma Q rho) => replicaSource ω r) law := by
  apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun r => measurable_replicaSource r)).mpr
  rw [replicaSource_joint_map]
  congr 1
  funext r
  exact (replicaSource_map r).symm

def singleReplicaOutcome (r : Nat) (η : ReplicaOutcome Sigma Q rho) :
    Outcome Sigma Q rho :=
  fun d => if drawReplica d = r then η (forgetReplica d) else 0

theorem measurable_singleReplicaOutcome (r : Nat) :
    Measurable (singleReplicaOutcome (Sigma := Sigma) (Q := Q) (rho := rho) r) := by
  apply Measurable.of_eval
  intro d
  by_cases hd : drawReplica d = r
  · simpa only [singleReplicaOutcome,ite_eq_left hd] using
      (measurable_pi_apply (forgetReplica d))
  · simpa only [singleReplicaOutcome, ite_eq_right hd] using
      (measurable_const : Measurable
        (fun _ : ReplicaOutcome Sigma Q rho => (0 : ℝ)))

theorem source_singleReplica_agrees (ω : Outcome Sigma Q rho) (r : Nat) :
    SameReplicaSource r ω (singleReplicaOutcome r (replicaSource ω r)) := by
  intro d hd
  simp only [singleReplicaOutcome,ite_eq_left hd, replicaSource]
  rw [← hd, embed_forgetReplica]

theorem frozenHat_replica_factor
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q)
    (q : Q) (h : Q → ℝ) (r : Nat) (ω : Outcome Sigma Q rho) :
    frozenHat M P pre q h r ω =
      frozenHat M P pre q h r (singleReplicaOutcome r (replicaSource ω r)) :=
  frozenHat_congr_replica M P pre q h r ω _ (source_singleReplica_agrees ω r)

/-- The only analytic input here is measurability of the count; independence
is obtained from the implemented replica-indexed draws. -/
theorem frozenHat_counts_independent
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q)
    (q : Q) (h : Q → ℝ)
    (hmeas : ∀ r, Measurable
      (fun ω : Outcome Sigma Q rho => ((frozenHat M P pre q h r ω).card : ℝ))) :
    ProbabilityTheory.iIndepFun
      (fun r (ω : Outcome Sigma Q rho) => ((frozenHat M P pre q h r ω).card : ℝ)) law := by
  let F : Nat → ReplicaOutcome Sigma Q rho → ℝ :=
    fun r η => (frozenHat M P pre q h r (singleReplicaOutcome r η)).card
  have hF : ∀ r, Measurable (F r) :=
    fun r => (hmeas r).comp (measurable_singleReplicaOutcome r)
  have hind := replicaSource_independent.comp F hF
  apply ProbabilityTheory.iIndepFun.congr
    (fun r => Filter.Eventually.of_forall (fun ω => ?_)) hind
  exact congrArg (fun s : Finset (Tree Sigma rho) => (s.card : ℝ))
    (frozenHat_replica_factor M P pre q h r ω).symm

open Classical in
theorem goodPrefixHistories_valid [Fintype Q]
    (M : Specification Sigma Q rho) (P : Parameters)
    (C : Q → Nat) (U : Nat) (pre : List Q) {h : Q → ℝ}
    (hh : h ∈ goodPrefixHistories M P C U pre) : ValidScales M h := by
  obtain ⟨N, hgrid, hupper, hgood, houtside, rfl⟩ := (Finset.mem_filter.mp hh).2
  exact deriveScales_valid M P N


theorem fixedPreliminary_congr_replica
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (q : Q) (r : Nat) (ω ω' : Outcome Sigma Q rho)
    (hω : SameReplicaSource r ω ω') :
    fixedPreliminary M P h ω q r = fixedPreliminary M P h ω' q r := by
  have henv := frozen_run_congr_replica M P h M.schedule initialEnvironment
    initialEnvironment ω ω' r ⟨fun _ => rfl, fun _ => rfl⟩ hω
  exact union_congr_replica M _ _ ω ω' q r (fixedNormalizer M h q) henv hω

theorem fixedPreliminaryCount_independent
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h) (q : Q) :
    ProbabilityTheory.iIndepFun
      (fun r => fixedPreliminaryCount M P h q r)
      (law : Measure (Outcome Sigma Q rho)) := by
  let F : Nat → ReplicaOutcome Sigma Q rho → ℝ :=
    fun r η => fixedPreliminaryCount M P h q r (singleReplicaOutcome r η)
  have hF : ∀ r, Measurable (F r) :=
    fun r => (fixedPreliminaryCount_measurable M hcongr P h hh q r).comp
      (measurable_singleReplicaOutcome r)
  have hind := replicaSource_independent.comp F hF
  apply ProbabilityTheory.iIndepFun.congr
    (fun r => Filter.Eventually.of_forall (fun ω => ?_)) hind
  exact congrArg (fun s : Finset (Tree Sigma rho) => (s.card : ℝ))
    (fixedPreliminary_congr_replica M P h q r ω _
      (source_singleReplica_agrees ω r)).symm

/-- Grouping an independent array into rows preserves mutual independence. -/
theorem independent_rows
    {Ω B J : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : B → J → Ω → ℝ)
    (hm : ∀ b j, Measurable (X b j))
    (hi : ProbabilityTheory.iIndepFun
      (fun p : B × J => X p.1 p.2) ν) :
    ProbabilityTheory.iIndepFun (fun b ω j => X b j ω) ν := by
  let μ : B → J → Measure ℝ := fun b j => Measure.map (X b j) ν
  let : ∀ b j, IsProbabilityMeasure (μ b j) := fun b j =>
    ⟨by
      change (Measure.map (X b j) ν) Set.univ = 1
      rw [Measure.map_apply (hm b j) MeasurableSet.univ]
      simp⟩
  let flat : Ω → (B × J → ℝ) := fun ω p => X p.1 p.2 ω
  let rows : Ω → B → J → ℝ := fun ω b j => X b j ω
  have hflatm : Measurable flat := Measurable.of_eval fun p => hm p.1 p.2
  have hrowsm : Measurable rows :=
    Measurable.of_eval fun b => Measurable.of_eval fun j => hm b j
  have hflat : Measure.map flat ν =
      Measure.infinitePi (fun p : B × J => μ p.1 p.2) :=
    hi.map_fun_eq_infinitePi_map (fun p => hm p.1 p.2)
  have hrows : Measure.map rows ν =
      Measure.infinitePi (fun b => Measure.infinitePi (μ b)) := by
    have hc : Measurable (fun f : B × J → ℝ => fun b j => f (b, j)) :=
      Measurable.of_eval fun b => Measurable.of_eval fun j => measurable_pi_apply _
    change Measure.map
      ((fun f : B × J → ℝ => fun b j => f (b, j)) ∘ flat) ν = _
    rw [← Measure.map_map hc hflatm, hflat]
    exact Measure.infinitePi_map_curry μ
  have hrow : ∀ b, Measure.map (fun ω j => X b j ω) ν =
      Measure.infinitePi (μ b) := by
    intro b
    calc
      Measure.map (fun ω j => X b j ω) ν =
          Measure.map (fun f : B → J → ℝ => f b) (Measure.map rows ν) :=
        (Measure.map_map (measurable_pi_apply b) hrowsm).symm
      _ = Measure.infinitePi (μ b) := by
        rw [hrows]
        exact Measure.infinitePi_map_eval (fun b => Measure.infinitePi (μ b)) b
  apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun b => Measurable.of_eval fun j => hm b j)).mpr
  rw [hrows]
  congr 1
  funext b
  exact (hrow b).symm

theorem blockIndex_injective (beta gamma : Nat) (_ : 0 < beta) :
    Function.Injective
      (fun p : Fin gamma × Fin beta => beta * p.1.val + p.2.val) := by
  rintro ⟨b, j⟩ ⟨b', j'⟩ heq
  have hb : b = b' := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := Nat.mul_le_mul_left beta (Nat.succ_le_of_lt hlt)
      have hj := j.isLt
      have hj' := j'.isLt
      nlinarith
    · have hm := Nat.mul_le_mul_left beta (Nat.succ_le_of_lt hgt)
      have hj := j.isLt
      have hj' := j'.isLt
      nlinarith
  subst b'
  have hj : j = j' := Fin.ext (Nat.add_left_cancel heq)
  subst j'
  rfl

theorem fixedPreliminary_replicas_independent
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h) (q : Q)
    (b : Fin P.gamma) :
    ProbabilityTheory.iIndepFun
      (fun j : Fin P.beta =>
        fixedPreliminaryCount M P h q (P.beta * b.val + j.val)) law := by
  apply ProbabilityTheory.iIndepFun.precomp
    (fun i j hij => Fin.ext (Nat.add_left_cancel hij))
    (fixedPreliminaryCount_independent M hcongr P h hh q)

theorem fixedPreliminary_blocks_independent
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h) (q : Q)
    (hbeta : 0 < P.beta) :
    ProbabilityTheory.iIndepFun
      (fun b : Fin P.gamma => TreeProcess.Concentration.average
        (fun j : Fin P.beta =>
          fixedPreliminaryCount M P h q (P.beta * b.val + j.val))) law := by
  let X : Fin P.gamma → Fin P.beta → Outcome Sigma Q rho → ℝ :=
    fun b j => fixedPreliminaryCount M P h q (P.beta * b.val + j.val)
  have hm : ∀ b j, Measurable (X b j) := fun b j =>
    fixedPreliminaryCount_measurable M hcongr P h hh q _
  have hi : ProbabilityTheory.iIndepFun
      (fun p : Fin P.gamma × Fin P.beta => X p.1 p.2) law :=
    ProbabilityTheory.iIndepFun.precomp
      (blockIndex_injective P.beta P.gamma hbeta)
      (fixedPreliminaryCount_independent M hcongr P h hh q)
  have hrows := independent_rows law X hm hi
  have hav : Measurable (fun v : Fin P.beta → ℝ =>
      (P.beta : ℝ)⁻¹ * ∑ j, v j) := by
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
  exact hrows.comp (fun _ v => (P.beta : ℝ)⁻¹ * ∑ j, v j) (fun _ => hav)


theorem prefixNormalizer_eq_fixedNormalizer
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (ω : Outcome Sigma Q rho) (pre post : List Q) (q : Q)
    (hsplit : M.schedule = pre ++ q :: post) :
    normalizer M
      (TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment) q =
      fixedNormalizer M h q := by
  have hn : (pre ++ q :: post).Nodup := hsplit ▸ M.schedule_nodup
  apply normalizer_ext M _ (scaleEnvironment h) q
  intro τ hτ i
  have hagree := run_prefix_agrees (fixedEstimateAndSample M P ω h)
    pre (q :: post) initialEnvironment hn (τ.children i)
    (child_in_prefix M pre post q hsplit hτ i)
  have hs := fixedEnvironment_scales M P h ω (τ.children i)
  change (TreeReplay.run (fixedEstimateAndSample M P ω h)
    M.schedule initialEnvironment (τ.children i)).R = _ at hs
  rw [hsplit, hagree] at hs
  exact hs

theorem frozenEstimate_eq_roundUp
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (ω : Outcome Sigma Q rho) (pre post : List Q) (q : Q)
    (hsplit : M.schedule = pre ++ q :: post) :
    frozenEstimate M P ω pre q h = roundUp P.epsilon
      (fixedNormalizer M h q * medianOfMeans P
        (fun r => fixedPreliminary M P h ω q r)) := by
  have hm := prefixNormalizer_eq_fixedNormalizer M P h ω pre post q hsplit
  have hhats : (fun r => frozenHat M P pre q h r ω) =
      (fun r => fixedPreliminary M P h ω q r) := by
    funext r
    exact (fixedPreliminary_eq_frozenHat M P h ω pre post q hsplit r).symm
  change roundUp P.epsilon
      (normalizer M (TreeReplay.run (fixedEstimateAndSample M P ω h)
          pre initialEnvironment) q *
        medianOfMeans P (fun r => frozenHat M P pre q h r ω)) = _
  rw [hm, hhats]

theorem blockMean_eq_average
    (M : Specification Sigma Q rho) (P : Parameters) (h : Q → ℝ)
    (ω : Outcome Sigma Q rho) (q : Q) (b : Fin P.gamma) :
    blockMean P (fun r => fixedPreliminary M P h ω q r) b =
      TreeProcess.Concentration.average
        (fun j : Fin P.beta =>
          fixedPreliminaryCount M P h q (P.beta * b.val + j.val)) ω := by
  unfold blockMean TreeProcess.Concentration.average fixedPreliminaryCount
  dsimp only
  rw [Fin.sum_univ_eq_sum_range
    (f := fun j : Nat =>
      ((fixedPreliminary M P h ω q (P.beta * b.val + j)).card : ℝ))]
  simp only [div_eq_mul_inv, mul_comm]

open Classical in
/-- Concentration for the implemented preliminary counts. The combinatorial
row bound is the only bound on dependencies used in this theorem. -/
theorem fixed_median_failure_of_dependence_sum
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h) (q : Q) (A : ℝ)
    (heps : 0 < P.epsilon) (hbeta : 0 < P.beta)
    (hmu : 1 ≤ ((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q)
    (hsize : 16 * (1 + Real.exp 1 * A) ≤ (P.beta : ℝ) * P.epsilon ^ 2)
    (hsum : ∀ r t, t ∈ canonicalBank M q →
      (∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t') ≤
        Real.exp 1 * A * ((TreeFinite.acceptedClasses M q).card : ℝ)) :
    TreeProcess.Concentration.prob (law : Measure (Outcome Sigma Q rho))
      {ω | medianOfMeans P (fun r => fixedPreliminary M P h ω q r) ∉
        Set.Icc ((1 - P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))
          ((1 + P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))} ≤
      (1 / 2 : ℝ) ^ P.gamma := by
  let X : Fin P.gamma → Fin P.beta → Outcome Sigma Q rho → ℝ :=
    fun b j => fixedPreliminaryCount M P h q (P.beta * b.val + j.val)
  have hLp : ∀ b j, MemLp (X b j) 2 law := fun b j =>
    fixedPreliminaryCount_memLp M hcongr P h hh q _
  have hmean := fun (b : Fin P.gamma) (j : Fin P.beta) =>
    fixedPreliminaryCount_mean M hcongr P h hh q (P.beta * b.val + j.val)
  have hvar : ∀ b j, ProbabilityTheory.variance (X b j) law ≤
      (1 + Real.exp 1 * A) *
        (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q) ^ 2 := by
    intro b j
    exact TreeProcess.Concentration.relative_variance_bound hmu
      (fixedPreliminaryCount_variance_of_dependence_sum M hcongr P h hh
        q (P.beta * b.val + j.val) A (hsum _))
  have hbound := TreeProcess.Concentration.median_of_means_failure_le
    (law : Measure (Outcome Sigma Q rho)) hbeta X P.epsilon
    (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q)
    (1 + Real.exp 1 * A) heps (lt_of_lt_of_le zero_lt_one hmu)
    hLp hmean hvar
    (fixedPreliminary_replicas_independent M hcongr P h hh q)
    (fixedPreliminary_blocks_independent M hcongr P h hh q hbeta) hsize
  have heq : (fun ω => medianOfMeans P (fun r => fixedPreliminary M P h ω q r)) =
      (fun ω => TreeProcess.Concentration.medianOf
        (fun b => TreeProcess.Concentration.average (X b) ω)) := by
    funext ω
    change medianOf (blockMean P (fun r => fixedPreliminary M P h ω q r)) =
      medianOf (fun b => TreeProcess.Concentration.average (X b) ω)
    apply congrArg (fun values : Fin P.gamma → ℝ => medianOf values)
    funext b
    exact blockMean_eq_average M P h ω q b
  have hE :
      {ω | medianOfMeans P (fun r => fixedPreliminary M P h ω q r) ∉
        Set.Icc ((1 - P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))
          ((1 + P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))} =
      {ω | TreeProcess.Concentration.medianOf
          (fun b => TreeProcess.Concentration.average (X b) ω) ∉
        Set.Icc ((1 - P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))
          ((1 + P.epsilon) *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q))} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [congrFun heq ω]
  rw [hE]
  exact hbound

open Classical in
/-- Multiplication by the positive normalizer and upward grid rounding preserve
an accurate fixed-history estimate. -/
theorem fixed_failure_of_dependence_sum
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (pre post : List Q) (q : Q) (hsplit : M.schedule = pre ++ q :: post) (A : ℝ)
    (heps : 0 < P.epsilon) (hepsOne : P.epsilon < 1) (hbeta : 0 < P.beta)
    (hC : 1 ≤ (TreeFinite.acceptedClasses M q).card)
    (hmu : 1 ≤ ((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q)
    (hsize : 16 * (1 + Real.exp 1 * A) ≤ (P.beta : ℝ) * P.epsilon ^ 2)
    (hsum : ∀ r t, t ∈ canonicalBank M q →
      (∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t') ≤
        Real.exp 1 * A * ((TreeFinite.acceptedClasses M q).card : ℝ)) :
    TreeProcess.Concentration.prob (law : Measure (Outcome Sigma Q rho))
      {ω | frozenEstimate M P ω pre q h ∉
        Set.Icc ((1 - P.epsilon) * ((TreeFinite.acceptedClasses M q).card : ℝ))
          ((1 + P.epsilon) * ((TreeFinite.acceptedClasses M q).card : ℝ))} ≤
      (1 / 2 : ℝ) ^ P.gamma := by
  apply le_trans (TreeProcess.Concentration.prob_mono
    (law : Measure (Outcome Sigma Q rho)) ?_)
    (fixed_median_failure_of_dependence_sum M hcongr P h hh q A
      heps hbeta hmu hsize hsum)
  intro ω hbad
  by_contra hmedian
  apply hbad
  rw [frozenEstimate_eq_roundUp M P h ω pre post q hsplit]
  apply roundUp_preserves_interval heps hepsOne hC
  have hm : 0 < fixedNormalizer M h q := fixedNormalizer_pos M h q
  have hmem := not_not.mp hmedian
  constructor
  · calc
      (1 - P.epsilon) * ((TreeFinite.acceptedClasses M q).card : ℝ) =
          fixedNormalizer M h q * ((1 - P.epsilon) *
            (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q)) := by
        field_simp [ne_of_gt hm]
      _ ≤ fixedNormalizer M h q *
          medianOfMeans P (fun r => fixedPreliminary M P h ω q r) :=
        mul_le_mul_of_nonneg_left hmem.1 hm.le
  · calc
      fixedNormalizer M h q *
          medianOfMeans P (fun r => fixedPreliminary M P h ω q r) ≤
          fixedNormalizer M h q * ((1 + P.epsilon) *
            (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q)) :=
        mul_le_mul_of_nonneg_left hmem.2 hm.le
      _ = (1 + P.epsilon) * ((TreeFinite.acceptedClasses M q).card : ℝ) := by
        field_simp [ne_of_gt hm]

end TreeAlgorithm
end EquivalenceCounting
