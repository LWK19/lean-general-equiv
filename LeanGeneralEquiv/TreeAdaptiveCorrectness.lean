import LeanGeneralEquiv.TreeRedraw
import LeanGeneralEquiv.TreeLocality

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

noncomputable def prefixEnvironment
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q)
    (ω : Outcome Sigma Q rho) : Environment Sigma Q rho :=
  TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment

private theorem suffix_nodup {T : Type*} (pre post : List T)
    (h : (pre ++ post).Nodup) : post.Nodup := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (List.nodup_cons.mp h).2

private theorem nodup_separate {T : Type*} (pre post : List T)
    (h : (pre ++ post).Nodup) {q : T} (hq : q ∈ pre) : q ∉ post := by
  induction pre with
  | nil => simp at hq
  | cons a pre ih =>
      rcases List.nodup_cons.mp h with ⟨ha, hrest⟩
      rcases List.mem_cons.mp hq with heq | hmem
      · subst a
        intro hp
        exact ha (List.mem_append_right _ hp)
      · exact ih hrest hmem

private theorem split_member {T : Type*} (l : List T) (q : T) (hq : q ∈ l) :
    ∃ pre post, l = pre ++ q :: post := by
  induction l with
  | nil => cases hq
  | cons a l ih =>
      rcases List.mem_cons.mp hq with heq | hmem
      · subst a
        exact ⟨[], l, rfl⟩
      · obtain ⟨pre, post, hs⟩ := ih hmem
        exact ⟨a :: pre, post, by simp only [hs, List.cons_append]⟩

theorem exists_schedule_split (M : Specification Sigma Q rho) (q : Q) :
    ∃ pre post, M.schedule = pre ++ q :: post :=
  split_member M.schedule q (M.schedule_complete q)

theorem prefixEnvironment_samplesAccepted
    (M : Specification Sigma Q rho) (P : Parameters)
    (pre : List Q) (ω : Outcome Sigma Q rho) :
    SamplesAccepted M (prefixEnvironment M P pre ω) := by
  have hinit : SamplesCanonical M (initialEnvironment : Environment Sigma Q rho) := by
    intro q r t ht
    change t ∈ (∅ : Finset (Tree Sigma rho)) at ht
    simp at ht
  have h := run_samplesCanonical M P ω pre initialEnvironment hinit
  exact fun q r t ht => (h q r t ht).1

open Classical in
theorem run_scale_ge_one
    (M : Specification Sigma Q rho) (P : Parameters) (ω : Outcome Sigma Q rho)
    (pre : List Q) (env : Environment Sigma Q rho)
    (henv : ∀ p, 1 ≤ (env p).R) :
    ∀ p, 1 ≤ (TreeReplay.run (estimateAndSample M P ω) pre env p).R := by
  induction pre generalizing env with
  | nil => exact henv
  | cons q qs ih =>
      rw [TreeReplay.run_cons]
      apply ih
      intro p
      by_cases hp : p = q
      · subst p
        simpa [Function.update] using one_le_scale M P ω env q
      · simpa only [Function.update_of_ne hp] using henv p

theorem prefixEnvironment_scale_ge_one
    (M : Specification Sigma Q rho) (P : Parameters)
    (pre : List Q) (ω : Outcome Sigma Q rho) (p : Q) :
    1 ≤ (prefixEnvironment M P pre ω p).R :=
  run_scale_ge_one M P ω pre initialEnvironment (fun _ => le_refl _) p

/-- An entry at an earlier state is never overwritten by the remaining schedule. -/
theorem uncapped_prefix_entry
    (M : Specification Sigma Q rho) (P : Parameters)
    (pre post : List Q) (hs : M.schedule = pre ++ post)
    (ω : Outcome Sigma Q rho) (p : Q) (hp : p ∈ pre) :
    uncappedEnvironment M P ω p = prefixEnvironment M P pre ω p := by
  have hn : (pre ++ post).Nodup := by rw [← hs]; exact M.schedule_nodup
  have hnp : p ∉ post := nodup_separate pre post hn hp
  change TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment p = _
  rw [hs, TreeReplay.run_append, TreeReplay.run_preserves _ _ _ _ hnp]
  rfl

/-- The final stored entry is exactly the update made at its unique scheduled occurrence. -/
theorem uncapped_entry_at
    (M : Specification Sigma Q rho) (P : Parameters)
    (pre post : List Q) (q : Q) (hs : M.schedule = pre ++ q :: post)
    (ω : Outcome Sigma Q rho) :
    uncappedEnvironment M P ω q =
      estimateAndSample M P ω (prefixEnvironment M P pre ω) q := by
  have hn : (pre ++ q :: post).Nodup := by rw [← hs]; exact M.schedule_nodup
  have hqpost : q ∉ post := (List.nodup_cons.mp (suffix_nodup pre (q :: post) hn)).1
  change TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment q = _
  rw [hs]
  exact TreeReplay.run_result_at _ pre post initialEnvironment q hqpost

open Classical in
/-- The exact recursive expectation equation for the adaptive sampler. -/
theorem adaptiveWeight_integral_step
    (M : Specification Sigma Q rho) (P : Parameters)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t)
    (hmeas : Measurable (adaptiveWeight M P q r t))
    (hint : Integrable (adaptiveWeight M P q r t) law) :
    (∫ ω, adaptiveWeight M P q r t ω ∂law) =
      ∫ ω, ∏ i, adaptiveWeight M P ((selectedRoot M hfirst.1).children i) r
        (selectedChildren M hfirst.1 i) ω ∂law := by
  obtain ⟨pre, post, hs⟩ := split_member M.schedule q (M.schedule_complete q)
  have hn : (pre ++ q :: post).Nodup := by rw [← hs]; exact M.schedule_nodup
  have hqpre : q ∉ pre := by
    intro hq
    exact nodup_separate pre (q :: post) hn hq (by simp)
  let d : Draw Sigma Q rho := .normalization r q (selectedIndex M q t) t
  let e : Draw Sigma Q rho := .final r q t
  rw [integral_redraw_twice d e _ hmeas hint]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  have hprefix : ∀ x y,
      prefixEnvironment M P pre (Function.update (Function.update ω d x) e y) =
        prefixEnvironment M P pre ω := by
    intro x y
    unfold prefixEnvironment
    rw [run_update_outside_prefix M P (Function.update ω d x) pre initialEnvironment
      e y (by simpa only [e, drawState] using hqpre)]
    rw [run_update_outside_prefix M P ω pre initialEnvironment
      d x (by simpa only [d, drawState] using hqpre)]
  have hvalue : ∀ x y,
      adaptiveWeight M P q r t (Function.update (Function.update ω d x) e y) =
      (if t ∈ (estimateAndSample M P
        (Function.update (Function.update ω d x) e y) (prefixEnvironment M P pre ω) q).S r
      then (estimateAndSample M P
        (Function.update (Function.update ω d x) e y) (prefixEnvironment M P pre ω) q).R
      else 0) := by
    intro x y
    simp only [adaptiveWeight, uncapped_entry_at M P pre post q hs, hprefix]
  simp_rw [hvalue]
  have hR : ∀ p, 0 ≤ (prefixEnvironment M P pre ω p).R := by
    intro p
    exact zero_le_one.trans (prefixEnvironment_scale_ge_one M P pre ω p)
  rw [estimate_weighted_two_draw_integral M P (prefixEnvironment M P pre ω) ω q r t
    (prefixEnvironment_samplesAccepted M P pre ω) hR hfirst]
  have hchild : ∀ i,
      uncappedEnvironment M P ω ((selectedRoot M hfirst.1).children i) =
        prefixEnvironment M P pre ω ((selectedRoot M hfirst.1).children i) := by
    intro i
    exact uncapped_prefix_entry M P pre (q :: post) hs ω _
      (child_in_prefix M pre post q hs (selectedRoot_mem M hfirst.1) i)
  by_cases hall : ∀ i, selectedChildren M hfirst.1 i ∈
      (prefixEnvironment M P pre ω ((selectedRoot M hfirst.1).children i)).S r
  · rw [ite_eq_left hall]
    unfold transitionScale
    apply Finset.prod_congr rfl
    intro i hi
    simp only [adaptiveWeight, hchild,ite_eq_left (hall i)]
  · rw [ite_eq_right hall]
    symm
    obtain ⟨i, hi⟩ := not_forall.mp hall
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [adaptiveWeight, hchild, ite_eq_right hi]

/-- Adaptive weighted membership is exactly unbiased, by structural induction. -/
theorem adaptiveWeight_integral_one
    (M : Specification Sigma Q rho) (P : Parameters)
    (hcongr : TreeCongruence M.equivalence)
    (hmeas : ∀ q r t, Measurable (adaptiveWeight M P q r t))
    (hint : ∀ q r t, Integrable (adaptiveWeight M P q r t) law)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (∫ ω, adaptiveWeight M P q r t ω ∂law) = 1 := by
  have haux : ∀ n, ∀ q, M.size q = n → ∀ t,
      IsFirstMember M.automaton M.equivalence M.treeOrder q t →
      (∫ ω, adaptiveWeight M P q r t ω ∂law) = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq t ht
      rw [adaptiveWeight_integral_step M P q r t ht (hmeas q r t) (hint q r t)]
      rw [integral_child_adaptiveWeights M P (selectedRoot M ht.1)
        (selectedRoot_mem M ht.1) r (selectedChildren M ht.1)
        (fun i => hmeas _ r _)]
      have hchildren : ∀ i,
          (∫ ω, adaptiveWeight M P ((selectedRoot M ht.1).children i) r
            (selectedChildren M ht.1 i) ω ∂law) = 1 := by
        intro i
        exact ih _ (by simpa only [← hq] using
          M.child_size_lt q _ (selectedRoot_mem M ht.1) i)
          _ rfl _ (selectedChildren_first M hcongr ht.1 ht i)
      simp only [hchildren, Finset.prod_const_one]
  exact haux (M.size q) q rfl t hfirst

end EquivalenceCounting.TreeAlgorithm
