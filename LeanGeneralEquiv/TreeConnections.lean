import LeanGeneralEquiv.TreeAutomata

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting

universe u v w

namespace TreeContext

variable {Sigma : Type u} {rho k : Nat}

theorem plug_congr
    (E : Setoid (Tree Sigma rho)) (hcongr : TreeCongruence E)
    (c : TreeContext Sigma rho k)
    (xs ys : Fin k → Tree Sigma rho)
    (h : ∀ i, E.r (xs i) (ys i)) : E.r (c.plug xs) (c.plug ys) := by
  induction c with
  | hole i => exact h i
  | node a d hd children ih => exact hcongr a d hd _ _ ih

theorem plug_size_eq
    (c : TreeContext Sigma rho k)
    (xs ys : Fin k → Tree Sigma rho)
    (h : ∀ i, (xs i).size = (ys i).size) :
    (c.plug xs).size = (c.plug ys).size := by
  induction c with
  | hole i => exact h i
  | node a d hd children ih =>
      change 1 + (∑ i : Fin d, ((children i).plug xs).size) =
        1 + (∑ i : Fin d, ((children i).plug ys).size)
      rw [Finset.sum_congr rfl (fun i _ => ih i)]

end TreeContext

namespace TreeReplay

variable {State : Type u} {EntryValue : Type v} {Scale : Type w}

open Classical in
noncomputable def run
    (step : (State → EntryValue) → State → EntryValue)
    (schedule : List State) (env : State → EntryValue) : State → EntryValue :=
  schedule.foldl (fun env q => Function.update env q (step env q)) env

@[simp] theorem run_nil
    (step : (State → EntryValue) → State → EntryValue)
    (env : State → EntryValue) : run step [] env = env := rfl

open Classical in
@[simp] theorem run_cons
    (step : (State → EntryValue) → State → EntryValue)
    (q : State) (schedule : List State) (env : State → EntryValue) :
    run step (q :: schedule) env =
      run step schedule (Function.update env q (step env q)) := rfl

theorem run_append
    (step : (State → EntryValue) → State → EntryValue)
    (pre post : List State) (env : State → EntryValue) :
    run step (pre ++ post) env = run step post (run step pre env) := by
  unfold run
  rw [List.foldl_append]

theorem run_preserves
    (step : (State → EntryValue) → State → EntryValue)
    (schedule : List State) (env : State → EntryValue)
    (z : State) (hz : z ∉ schedule) : run step schedule env z = env z := by
  revert hz
  induction schedule generalizing env with
  | nil => intro _; rfl
  | cons q qs ih =>
      intro hz
      have hzq : z ≠ q := by
        intro h
        exact hz (by simp [h])
      have hzs : z ∉ qs := by
        intro h
        exact hz (by simp [h])
      rw [run_cons, ih _ hzs]
      simp [Function.update, hzq]

theorem run_result_at
    (step : (State → EntryValue) → State → EntryValue)
    (pre post : List State) (env : State → EntryValue)
    (q : State) (hq : q ∉ post) :
    run step (pre ++ q :: post) env q = step (run step pre env) q := by
  rw [run_append, run_cons, run_preserves _ _ _ _ hq]
  simp [Function.update]

theorem replay_eq
    (step replayStep : (State → EntryValue) → State → EntryValue)
    (value : EntryValue → Scale) (history : State → Scale)
    (hstep : ∀ env q, value (step env q) = history q →
      replayStep env q = step env q)
    (schedule : List State) (env : State → EntryValue) :
    schedule.Nodup →
    (∀ q ∈ schedule, value (run step schedule env q) = history q) →
    run replayStep schedule env = run step schedule env := by
  induction schedule generalizing env with
  | nil => intro _ _; rfl
  | cons q qs ih =>
      intro hnodup hvalues
      rcases List.nodup_cons.mp hnodup with ⟨hq, hqs⟩
      have hvalue : value (step env q) = history q := by
        have h := hvalues q (by simp)
        rw [run_cons, run_preserves _ _ _ _ hq] at h
        simpa [Function.update] using h
      have hhead := hstep env q hvalue
      rw [run_cons, run_cons, hhead]
      apply ih _ hqs
      intro z hz
      simpa only [run_cons] using hvalues z (by simp [hz])

end TreeReplay

namespace TreeAlgorithm

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
private theorem mem_fold_union {T : Type*}
    (sets : List (Finset T)) (t : T) :
    t ∈ sets.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ sets, t ∈ s := by
  induction sets with
  | nil => simp
  | cons s sets ih => simp [ih]

theorem mem_candidates
    (env : Environment Sigma Q rho) (r : Nat)
    (τ : IncomingTransition Sigma Q rho) (t : Tree Sigma rho) :
    t ∈ candidates env r τ ↔
      ∃ c : Fin τ.arity → Tree Sigma rho,
        (∀ i, c i ∈ (env (τ.children i)).S r) ∧
        Tree.node τ.label τ.arity τ.arity_le c = t := by
  simp [candidates, Fintype.mem_piFinset]

open Classical in
theorem mem_union
    (M : Specification Sigma Q rho) (env : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) (m : ℝ)
    (t : Tree Sigma rho) :
    t ∈ union M env ω q r m ↔
      ∃ (i : Nat) (hi : i < (M.incoming q).length),
        t ∈ candidates env r ((M.incoming q)[i]) ∧
        ω (Draw.normalization r q i t) <
          transitionScale env ((M.incoming q)[i]) / m ∧
        M.oracle.test q t = true ∧ ¬ earlierAccepts M q i t := by
  unfold union
  rw [mem_fold_union]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp hs
    rw [← heq] at ht
    rcases Finset.mem_filter.mp ht with ⟨ht, hkeep⟩
    rcases Finset.mem_filter.mp ht with ⟨hcand, hnorm⟩
    exact ⟨i, hi, hcand, hnorm, hkeep.1, hkeep.2⟩
  · rintro ⟨i, hi, hcand, hnorm, horacle, hearlier⟩
    refine ⟨_, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, ?_⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hcand, hnorm⟩, horacle, hearlier⟩

def SamplesAccepted (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho) : Prop :=
  ∀ q r t, t ∈ (env q).S r → M.automaton.Accepts q t

def SamplesCanonical (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho) : Prop :=
  ∀ q r t, t ∈ (env q).S r →
    IsFirstMember M.automaton M.equivalence M.treeOrder q t

theorem union_firstMember
    (M : Specification Sigma Q rho) (env : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) (m : ℝ)
    (henv : SamplesAccepted M env)
    {t : Tree Sigma rho} (ht : t ∈ union M env ω q r m) :
    IsFirstMember M.automaton M.equivalence M.treeOrder q t := by
  obtain ⟨i, hi, hcand, hnorm, horacle, hearlier⟩ :=
    (mem_union M env ω q r m t).mp ht
  obtain ⟨c, hc, hct⟩ :=
    (mem_candidates env r ((M.incoming q)[i]) t).mp hcand
  have hτ : (M.incoming q)[i] ∈ M.incoming q := List.getElem_mem hi
  have hacc := TreeAutomaton.Accepts.node (hd := ((M.incoming q)[i]).arity_le)
    (M.incoming_sound q _ hτ) (fun j => henv _ r _ (hc j))
  have htacc : M.automaton.Accepts q t := by
    simpa only [hct] using hacc
  exact (M.oracle.correct q t htacc).mp horacle

theorem estimateAndSample_firstMember
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (env : Environment Sigma Q rho)
    (q : Q) (henv : SamplesAccepted M env)
    (r : Nat) {t : Tree Sigma rho}
    (ht : t ∈ (estimateAndSample M P ω env q).S r) :
    IsFirstMember M.automaton M.equivalence M.treeOrder q t := by
  have hhat : t ∈ union M env ω q r (normalizer M env q) :=
    (Finset.mem_filter.mp ht).1
  exact union_firstMember M env ω q r _ henv hhat

open Classical in
theorem update_samplesCanonical
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (env : Environment Sigma Q rho)
    (q : Q) (henv : SamplesCanonical M env) :
    SamplesCanonical M (Function.update env q (estimateAndSample M P ω env q)) := by
  intro p r t ht
  by_cases hp : p = q
  · subst p
    apply estimateAndSample_firstMember M P ω env q
      (fun p r t ht => (henv p r t ht).1) r
    simpa [Function.update] using ht
  · apply henv p r t
    simpa [Function.update, hp] using ht

theorem run_samplesCanonical
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q)
    (env : Environment Sigma Q rho) (henv : SamplesCanonical M env) :
    SamplesCanonical M (TreeReplay.run (estimateAndSample M P ω) schedule env) := by
  revert henv
  induction schedule generalizing env with
  | nil => intro henv; exact henv
  | cons q qs ih =>
      intro henv
      rw [TreeReplay.run_cons]
      exact ih _ (update_samplesCanonical M P ω env q henv)

theorem uncapped_samplesCanonical
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) :
    SamplesCanonical M (uncappedEnvironment M P ω) := by
  apply run_samplesCanonical M P ω M.schedule initialEnvironment
  intro q r t ht
  change t ∈ (∅ : Finset (Tree Sigma rho)) at ht
  simp at ht

inductive Below (M : Specification Sigma Q rho) : Q → Q → Prop where
  | refl (q : Q) : Below M q q
  | child {p q : Q} (τ : IncomingTransition Sigma Q rho)
      (hτ : τ ∈ M.incoming q) (i : Fin τ.arity)
      (h : Below M p (τ.children i)) : Below M p q

theorem Below.within
    {M : Specification Sigma Q rho} {p q : Q}
    (h : Below M p q) :
    M.position q ≤ M.position p ∧
      M.position p + M.size p ≤ M.position q + M.size q := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | child τ hτ i h ih =>
      exact ⟨(Nat.le_of_lt (M.child_after _ _ hτ i)).trans ih.1,
        ih.2.trans (M.child_within _ _ hτ i)⟩

theorem no_shared_below_children
    (M : Specification Sigma Q rho)
    {q z : Q} {τ : IncomingTransition Sigma Q rho}
    (hτ : τ ∈ M.incoming q)
    (i j : Fin τ.arity) (hij : i ≠ j)
    (hi : Below M z (τ.children i))
    (hj : Below M z (τ.children j)) : False := by
  have hwi := hi.within
  have hwj := hj.within
  have hz := M.size_pos z
  rcases M.siblings_separated q τ hτ i j hij with h | h <;> omega

theorem children_injective
    (M : Specification Sigma Q rho)
    {q : Q} {τ : IncomingTransition Sigma Q rho}
    (hτ : τ ∈ M.incoming q) : Function.Injective τ.children := by
  intro i j heq
  by_contra hij
  have hj : Below M (τ.children i) (τ.children j) := by
    rw [heq]
    exact Below.refl _
  exact no_shared_below_children M hτ i j hij (Below.refl _) hj

theorem nextMultiple_lower {a x : ℝ} (ha : 0 < a) :
    x ≤ nextMultiple a x := by
  have hc : x / a ≤ (Nat.ceil (x / a) : ℝ) := Nat.le_ceil _
  have hm : (Nat.ceil (x / a) : ℝ) ≤
      (max 1 (Nat.ceil (x / a)) : Nat) := by
    exact_mod_cast le_max_right 1 (Nat.ceil (x / a))
  have h := (div_le_iff₀ ha).mp (hc.trans hm)
  simpa only [nextMultiple, mul_comm] using h

theorem nextMultiple_upper {a x : ℝ} {C : Nat}
    (ha : 0 < a) (hC : 1 ≤ C) (hx : x ≤ a * (C : ℝ)) :
    nextMultiple a x ≤ a * (C : ℝ) := by
  have hceil : Nat.ceil (x / a) ≤ C := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hx)
  have hm : max 1 (Nat.ceil (x / a)) ≤ C := max_le hC hceil
  unfold nextMultiple
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) ha.le

theorem roundUp_lower {eps x : ℝ}
    (heps : 0 < eps) (hepsOne : eps < 1) :
    x ≤ roundUp eps x := by
  unfold roundUp
  exact le_min (nextMultiple_lower (by norm_num))
    (le_min (nextMultiple_lower (by linarith))
      (nextMultiple_lower (by linarith)))

theorem roundUp_preserves_interval {eps x : ℝ} {C : Nat}
    (heps : 0 < eps) (hepsOne : eps < 1) (hC : 1 ≤ C)
    (hx : x ∈ Set.Icc ((1 - eps) * (C : ℝ))
      ((1 + eps) * (C : ℝ))) :
    roundUp eps x ∈ Set.Icc ((1 - eps) * (C : ℝ))
      ((1 + eps) * (C : ℝ)) := by
  refine ⟨hx.1.trans (roundUp_lower heps hepsOne), ?_⟩
  exact (min_le_right _ _).trans
    ((min_le_right _ _).trans
      (nextMultiple_upper (by linarith) hC hx.2))

theorem roundUp_gridValue (eps x : ℝ) :
    TreeProcess.Concentration.IsGridValue eps (roundUp eps x) := by
  classical
  have h1 : TreeProcess.Concentration.IsGridValue eps
      (nextMultiple 1 x) := by
    refine ⟨max 1 (Nat.ceil (x / 1)), le_max_left _ _, Or.inl ?_⟩
    simp [nextMultiple]
  have hm : TreeProcess.Concentration.IsGridValue eps
      (nextMultiple (1 - eps) x) := by
    exact ⟨_, le_max_left _ _, Or.inr (Or.inl rfl)⟩
  have hp : TreeProcess.Concentration.IsGridValue eps
      (nextMultiple (1 + eps) x) := by
    exact ⟨_, le_max_left _ _, Or.inr (Or.inr rfl)⟩
  unfold roundUp
  by_cases h : nextMultiple 1 x ≤
      min (nextMultiple (1 - eps) x) (nextMultiple (1 + eps) x)
  · rw [min_eq_left h]
    exact h1
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : nextMultiple (1 - eps) x ≤ nextMultiple (1 + eps) x
    · rw [min_eq_left h']
      exact hm
    · rw [min_eq_right (le_of_not_ge h')]
      exact hp

noncomputable def fixedEstimateAndSample
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ)
    (env : Environment Sigma Q rho) (q : Q) : Entry Sigma rho :=
  let m := normalizer M env q
  let hats := fun r => union M env ω q r m
  let N := roundUp P.epsilon (m * medianOfMeans P hats)
  { N := N, R := h q,
    S := fun r => (hats r).filter (fun t => ω (Draw.final r q t) < m / h q) }

theorem fixedEstimateAndSample_eq
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ)
    (env : Environment Sigma Q rho) (q : Q)
    (hscale : (estimateAndSample M P ω env q).R = h q) :
    fixedEstimateAndSample M P ω h env q = estimateAndSample M P ω env q := by
  dsimp only [estimateAndSample] at hscale
  dsimp only [fixedEstimateAndSample, estimateAndSample]
  rw [hscale]

noncomputable def fixedEnvironment
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ) : Environment Sigma Q rho :=
  TreeReplay.run (fixedEstimateAndSample M P ω h) M.schedule initialEnvironment

theorem fixedEnvironment_eq_uncapped
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ)
    (hrecord : ∀ q ∈ M.schedule, (uncappedEnvironment M P ω q).R = h q) :
    fixedEnvironment M P ω h = uncappedEnvironment M P ω := by
  change TreeReplay.run (fixedEstimateAndSample M P ω h) M.schedule initialEnvironment =
    TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment
  apply TreeReplay.replay_eq (estimateAndSample M P ω)
    (fixedEstimateAndSample M P ω h) (fun e => e.R) h
    (fun env q hh => fixedEstimateAndSample_eq M P ω h env q hh)
    M.schedule initialEnvironment M.schedule_nodup
  exact hrecord

noncomputable def recordedScales
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) : Q → ℝ :=
  fun q => (uncappedEnvironment M P ω q).R

theorem replay_recordedScales
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) :
    fixedEnvironment M P ω (recordedScales M P ω) = uncappedEnvironment M P ω := by
  apply fixedEnvironment_eq_uncapped
  intro q hq
  rfl

theorem fixed_prefix_eq
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ) (pre : List Q)
    (hpre : pre.Nodup)
    (hrecord : ∀ q ∈ pre,
      (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).R = h q) :
    TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment =
      TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment := by
  exact TreeReplay.replay_eq (estimateAndSample M P ω)
    (fixedEstimateAndSample M P ω h) (fun e => e.R) h
    (fun env q hh => fixedEstimateAndSample_eq M P ω h env q hh)
    pre initialEnvironment hpre hrecord

theorem preliminary_prefix_eq
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (h : Q → ℝ) (pre : List Q)
    (hpre : pre.Nodup)
    (hrecord : ∀ q ∈ pre,
      (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).R = h q)
    (q : Q) (r : Nat) :
    let fixed := TreeReplay.run (fixedEstimateAndSample M P ω h) pre initialEnvironment
    let actual := TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment
    union M fixed ω q r (normalizer M fixed q) =
      union M actual ω q r (normalizer M actual q) := by
  dsimp only
  rw [fixed_prefix_eq M P ω h pre hpre hrecord]

open Classical in
noncomputable def unboundedStateStep
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (acc : RunState Sigma Q rho) (q : Q) :
    RunState Sigma Q rho :=
  let entry := estimateAndSample M P ω acc.env q
  { env := Function.update acc.env q entry,
    numberSamples := acc.numberSamples +
      ∑ r ∈ Finset.range P.alpha, (entry.S r).card,
    aborted := false }

noncomputable def unboundedState
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) : RunState Sigma Q rho :=
  M.schedule.foldl (unboundedStateStep M P ω) initialRunState

theorem unbounded_count_mono
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q) (acc : RunState Sigma Q rho) :
    acc.numberSamples ≤
      (schedule.foldl (unboundedStateStep M P ω) acc).numberSamples := by
  induction schedule generalizing acc with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
      have hhead : acc.numberSamples ≤
          (unboundedStateStep M P ω acc q).numberSamples := by
        dsimp only [unboundedStateStep]
        omega
      exact hhead.trans (ih (unboundedStateStep M P ω acc q))

theorem unbounded_env
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q) (acc : RunState Sigma Q rho) :
    (schedule.foldl (unboundedStateStep M P ω) acc).env =
      TreeReplay.run (estimateAndSample M P ω) schedule acc.env := by
  induction schedule generalizing acc with
  | nil => rfl
  | cons q qs ih =>
      change (qs.foldl (unboundedStateStep M P ω)
        (unboundedStateStep M P ω acc q)).env = _
      rw [ih, TreeReplay.run_cons]
      rfl

theorem unbounded_not_aborted
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q) (acc : RunState Sigma Q rho) :
    acc.aborted = false →
      (schedule.foldl (unboundedStateStep M P ω) acc).aborted = false := by
  induction schedule generalizing acc with
  | nil => exact fun h => h
  | cons q qs ih =>
      intro h
      exact ih (unboundedStateStep M P ω acc q) rfl

theorem capped_eq_unbounded_of_small
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (schedule : List Q) (acc : RunState Sigma Q rho) :
    acc.aborted = false →
    (schedule.foldl (unboundedStateStep M P ω) acc).numberSamples < P.budget →
    schedule.foldl (processState M P ω) acc =
      schedule.foldl (unboundedStateStep M P ω) acc := by
  induction schedule generalizing acc with
  | nil => intro _ _; rfl
  | cons q qs ih =>
      intro hacc hsmall
      have hhead : (unboundedStateStep M P ω acc q).numberSamples < P.budget :=
        (unbounded_count_mono M P ω qs
          (unboundedStateStep M P ω acc q)).trans_lt hsmall
      have hno : ¬ P.budget ≤ acc.numberSamples +
          ∑ r ∈ Finset.range P.alpha,
            ((estimateAndSample M P ω acc.env q).S r).card :=
        Nat.not_le_of_lt hhead
      have hstep : processState M P ω acc q = unboundedStateStep M P ω acc q := by
        simp [processState, unboundedStateStep, hacc, hno]
      change qs.foldl (processState M P ω) (processState M P ω acc q) = _
      rw [hstep]
      exact ih (unboundedStateStep M P ω acc q) rfl hsmall

theorem coreEstimate_eq_uncapped_of_small
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (hsmall : (unboundedState M P ω).numberSamples < P.budget) :
    coreEstimate M P ω = uncappedEstimate M P ω := by
  have hcore : core M P ω = unboundedState M P ω :=
    capped_eq_unbounded_of_small M P ω M.schedule initialRunState rfl hsmall
  have habort : (unboundedState M P ω).aborted = false :=
    unbounded_not_aborted M P ω M.schedule initialRunState rfl
  have henv : (unboundedState M P ω).env = uncappedEnvironment M P ω :=
    unbounded_env M P ω M.schedule initialRunState
  simp only [coreEstimate, hcore, habort]
  change ((unboundedState M P ω).env M.final).N = _
  rw [henv]
  rfl

theorem core_failure_subset
    (M : Specification Sigma Q rho) (P : Parameters) (interval : Set ℝ) :
    {ω | coreEstimate M P ω ∉ interval} ⊆
      {ω | uncappedEstimate M P ω ∉ interval} ∪
      {ω | P.budget ≤ (unboundedState M P ω).numberSamples} := by
  intro ω hbad
  change coreEstimate M P ω ∉ interval at hbad
  by_cases hsmall : (unboundedState M P ω).numberSamples < P.budget
  · left
    change uncappedEstimate M P ω ∉ interval
    rw [coreEstimate_eq_uncapped_of_small M P ω hsmall] at hbad
    exact hbad
  · right
    exact Nat.le_of_not_gt hsmall

theorem uniformCoin_lt {p : ℝ} (_ : 0 ≤ p) (hp1 : p ≤ 1) :
    uniformCoin {x | x < p} = ENNReal.ofReal p := by
  rw [uniformCoin, Measure.restrict_apply' measurableSet_Icc]
  have hs : {x : ℝ | x < p} ∩ Set.Icc 0 1 = Set.Ico 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hlt, h0, _⟩
      exact ⟨h0, hlt⟩
    · rintro ⟨h0, hlt⟩
      exact ⟨hlt, h0, (lt_of_lt_of_le hlt hp1).le⟩
  rw [hs, Real.volume_Ico, sub_zero]

def thresholdEvent
    (p : Draw Sigma Q rho → unitInterval)
    (s : Finset (Draw Sigma Q rho)) : Set (Outcome Sigma Q rho) :=
  (s : Set (Draw Sigma Q rho)).pi (fun d => {x : ℝ | x < (p d : ℝ)})

theorem thresholdEvent_probability
    (p : Draw Sigma Q rho → unitInterval)
    (s : Finset (Draw Sigma Q rho)) :
    (law : Measure (Outcome Sigma Q rho)).real (thresholdEvent p s) =
      ∏ d ∈ s, (p d : ℝ) := by
  have hm :
      (law : Measure (Outcome Sigma Q rho)) (thresholdEvent p s) =
        ∏ d ∈ s, uniformCoin {x : ℝ | x < (p d : ℝ)} := by
    unfold law thresholdEvent
    exact Measure.infinitePi_pi (fun _ : Draw Sigma Q rho => uniformCoin)
      (fun _ _ => measurableSet_lt measurable_id measurable_const)
  change (law (thresholdEvent p s)).toReal = ∏ d ∈ s, (p d : ℝ)
  rw [hm]
  simp only [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro d hd
  rw [uniformCoin_lt (p d).property.1 (p d).property.2,
    ENNReal.toReal_ofReal (p d).property.1]

abbrev CanonicalSite (Sigma : Type u) (Q : Type v) (rho : Nat) :=
  Nat × Q × Tree Sigma rho

def siteDraw (selected : Q → Tree Sigma rho → Nat) :
    TreeProcess.Draw (CanonicalSite Sigma Q rho) → Draw Sigma Q rho
  | (false, r, q, t) => .normalization r q (selected q t) t
  | (true, r, q, t) => .final r q t

theorem siteDraw_injective (selected : Q → Tree Sigma rho → Nat) :
    Function.Injective (siteDraw selected) := by
  have hleft : Function.LeftInverse
      (fun d : Draw Sigma Q rho =>
        match d with
        | .normalization r q _ t => (false, r, q, t)
        | .final r q t => (true, r, q, t))
      (siteDraw selected) := by
    rintro ⟨b, r, q, t⟩
    cases b <;> rfl
  exact hleft.injective

noncomputable def probabilityAt
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho)) :
    Draw Sigma Q rho → unitInterval
  | .normalization r q _ t => K.normProbability (r, q, t)
  | .final r q t => K.finalProbability (r, q, t)

theorem probabilityAt_siteDraw
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (d : TreeProcess.Draw (CanonicalSite Sigma Q rho)) :
    probabilityAt K (siteDraw selected d) = TreeProcess.coinProbability K d := by
  rcases d with ⟨b, r, q, t⟩
  cases b <;> rfl

open Classical in
noncomputable def uniformEvent
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (s : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho))) :
    Set (Outcome Sigma Q rho) :=
  thresholdEvent (probabilityAt K) (s.image (siteDraw selected))

theorem uniformEvent_probability
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (s : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho))) :
    (law : Measure (Outcome Sigma Q rho)).real (uniformEvent K selected s) =
      TreeProcess.weight K s := by
  classical
  unfold uniformEvent
  rw [thresholdEvent_probability,
    Finset.prod_image (fun d _ e _ h => siteDraw_injective selected h)]
  unfold TreeProcess.weight
  apply Finset.prod_congr rfl
  intro d hd
  rw [probabilityAt_siteDraw]

open Classical in
theorem uniform_sample_probability
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (t : Tree (CanonicalSite Sigma Q rho) rho)
    (hw : TreeProcess.WellFormed K t) :
    (law : Measure (Outcome Sigma Q rho)).real
        (uniformEvent K selected (TreeProcess.support t)) =
      1 / K.R (TreeProcess.root t) := by
  rw [uniformEvent_probability]
  exact (eq_div_iff (ne_of_gt (K.R_pos _))).mpr
    (TreeProcess.support_balance K t hw)

open Classical in
theorem uniform_hatSample_probability
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (t : Tree (CanonicalSite Sigma Q rho) rho)
    (hw : TreeProcess.WellFormed K t) :
    (law : Measure (Outcome Sigma Q rho)).real
        (uniformEvent K selected (TreeProcess.hatSupport t)) =
      1 / K.m (TreeProcess.root t) := by
  rw [uniformEvent_probability]
  exact (eq_div_iff (ne_of_gt (K.m_pos _))).mpr
    (TreeProcess.hatSupport_balance K t hw)

end TreeAlgorithm

end EquivalenceCounting
