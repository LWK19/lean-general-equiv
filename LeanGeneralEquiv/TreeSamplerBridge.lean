import LeanGeneralEquiv.TreeConnections

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

private theorem index_of_mem {T : Type*} {l : List T} {a : T}
    (ha : a ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst a
        exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, hi, he⟩ := ih h
        exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, he⟩

private theorem index_of_mem_take {T : Type*} {l : List T} {a : T} {n : Nat}
    (ha : a ∈ l.take n) : ∃ i, ∃ hi : i < l.length, i < n ∧ l[i] = a := by
  induction l generalizing n with
  | nil => simp at ha
  | cons b l ih =>
      cases n with
      | zero => simp at ha
      | succ n =>
          rcases List.mem_cons.mp ha with h | h
          · subst a
            exact ⟨0, by simp, by omega, rfl⟩
          · obtain ⟨i, hi, hin, he⟩ := ih h
            exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi,
              by omega, he⟩

private theorem mem_take_of_index {T : Type*} (l : List T) (i n : Nat)
    (hi : i < l.length) (hin : i < n) : l[i] ∈ l.take n := by
  induction l generalizing i n with
  | nil => simp at hi
  | cons a l ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases i with
          | zero => simp
          | succ i =>
              apply List.mem_cons_of_mem
              exact ih i n (by simpa using hi) (by omega)

/-- The predicate minimized by the actual earlier-transition test. -/
def AcceptingIndex (M : Specification Sigma Q rho)
    (q : Q) (t : Tree Sigma rho) (i : Nat) : Prop :=
  ∃ hi : i < (M.incoming q).length,
    acceptsVia M ((M.incoming q)[i]) t

theorem acceptingIndex_exists (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    ∃ i, AcceptingIndex M q t i := by
  cases t with
  | node a d hd c =>
      obtain ⟨states, htransition, hchildren⟩ :=
        (TreeAutomaton.accepts_node_iff M.automaton q a d hd c).mp ht
      let τ : IncomingTransition Sigma Q rho := ⟨a, d, hd, states⟩
      have hτ : τ ∈ M.incoming q := M.incoming_complete q τ htransition
      obtain ⟨i, hi, hget⟩ := index_of_mem hτ
      refine ⟨i, hi, ?_⟩
      rw [hget]
      exact ⟨c, hchildren, rfl⟩

open Classical in
noncomputable def selectedIndex (M : Specification Sigma Q rho)
    (q : Q) (t : Tree Sigma rho) : Nat :=
  if ht : M.automaton.Accepts q t then
    Nat.find (acceptingIndex_exists M ht)
  else 0

open Classical in
theorem selectedIndex_accepts (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    AcceptingIndex M q t (selectedIndex M q t) := by
  simpa only [selectedIndex, dite_eq_left ht] using
    Nat.find_spec (acceptingIndex_exists M ht)

open Classical in
theorem selectedIndex_le (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t)
    {i : Nat} (hi : AcceptingIndex M q t i) : selectedIndex M q t ≤ i := by
  simpa only [selectedIndex, dite_eq_left ht] using
    Nat.find_min' (acceptingIndex_exists M ht) hi

theorem selectedIndex_not_earlier (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    ¬ earlierAccepts M q (selectedIndex M q t) t := by
  rintro ⟨τ, hτ, hvia⟩
  obtain ⟨i, hi, hismall, he⟩ := index_of_mem_take hτ
  have hle := selectedIndex_le M ht (i := i) ⟨hi, by simpa only [he] using hvia⟩
  omega

theorem selectedIndex_eq (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t)
    {i : Nat} (hi : AcceptingIndex M q t i)
    (hfirst : ¬ earlierAccepts M q i t) : i = selectedIndex M q t := by
  apply Nat.le_antisymm
  · by_contra h
    have hlt : selectedIndex M q t < i := by omega
    obtain ⟨hs, hvia⟩ := selectedIndex_accepts M ht
    exact hfirst ⟨_, mem_take_of_index _ _ _ hs hlt, hvia⟩
  · exact selectedIndex_le M ht hi

noncomputable def selectedRoot (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    IncomingTransition Sigma Q rho :=
  (M.incoming q)[selectedIndex M q t]'(selectedIndex_accepts M ht).1

theorem selectedRoot_mem (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    selectedRoot M ht ∈ M.incoming q :=
  List.getElem_mem (selectedIndex_accepts M ht).1

noncomputable def selectedChildren (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    Fin (selectedRoot M ht).arity → Tree Sigma rho :=
  Classical.choose (selectedIndex_accepts M ht).2

theorem selectedChildren_accepts (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    ∀ i, M.automaton.Accepts ((selectedRoot M ht).children i)
      (selectedChildren M ht i) :=
  (Classical.choose_spec (selectedIndex_accepts M ht).2).1

theorem selectedChildren_node (M : Specification Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (ht : M.automaton.Accepts q t) :
    Tree.node (selectedRoot M ht).label (selectedRoot M ht).arity
      (selectedRoot M ht).arity_le (selectedChildren M ht) = t :=
  (Classical.choose_spec (selectedIndex_accepts M ht).2).2

/-- Candidate construction is injective in the ordered tuple of children. -/
theorem mem_candidates_node (env : Environment Sigma Q rho) (r : Nat)
    (τ : IncomingTransition Sigma Q rho)
    (c : Fin τ.arity → Tree Sigma rho) :
    Tree.node τ.label τ.arity τ.arity_le c ∈ candidates env r τ ↔
      ∀ i, c i ∈ (env (τ.children i)).S r := by
  rw [mem_candidates]
  constructor
  · rintro ⟨c', hc', he⟩
    have hc : c' = c := by cases he; rfl
    simpa only [hc] using hc'
  · intro hc
    exact ⟨c, hc, rfl⟩

/-- Exact one-step membership for the transition selected by Union itself. -/
theorem mem_union_selected (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (m : ℝ) (henv : SamplesAccepted M env)
    (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    t ∈ union M env ω q r m ↔
      (∀ i, selectedChildren M ht i ∈
        (env ((selectedRoot M ht).children i)).S r) ∧
      ω (Draw.normalization r q (selectedIndex M q t) t) <
        transitionScale env (selectedRoot M ht) / m ∧
      M.oracle.test q t = true := by
  classical
  rw [mem_union]
  constructor
  · rintro ⟨i, hi, hcand, hnorm, horacle, hfirst⟩
    obtain ⟨c, hc, hct⟩ :=
      (mem_candidates env r ((M.incoming q)[i]) t).mp hcand
    have hvia : acceptsVia M ((M.incoming q)[i]) t :=
      ⟨c, fun j => henv _ r _ (hc j), hct⟩
    have he := selectedIndex_eq M ht ⟨hi, hvia⟩ hfirst
    subst i
    refine ⟨?_, hnorm, horacle⟩
    apply (mem_candidates_node env r
      (selectedRoot M ht) (selectedChildren M ht)).mp
    rw [selectedChildren_node M ht]
    simpa only [selectedRoot] using hcand
  · rintro ⟨hc, hnorm, horacle⟩
    refine ⟨selectedIndex M q t, (selectedIndex_accepts M ht).1, ?_,
      hnorm, horacle, selectedIndex_not_earlier M ht⟩
    have hcand := (mem_candidates_node env r (selectedRoot M ht)
      (selectedChildren M ht)).mpr hc
    rw [selectedChildren_node M ht] at hcand
    simpa only [selectedRoot] using hcand

/-- The scale-only environment used when all scales have been fixed. -/
def scaleEnvironment (h : Q → ℝ) : Environment Sigma Q rho :=
  fun q => { N := 0, R := h q, S := fun _ => ∅ }

noncomputable def fixedNormalizer (M : Specification Sigma Q rho)
    (h : Q → ℝ) (q : Q) : ℝ := normalizer M (scaleEnvironment h) q

open Classical in
noncomputable def selectedMass (M : Specification Sigma Q rho)
    (h : Q → ℝ) (q : Q) (t : Tree Sigma rho) : ℝ :=
  if ht : M.automaton.Accepts q t then
    transitionScale (scaleEnvironment h) (selectedRoot M ht)
  else 0

/-- Valid fixed scales; this is a numerical condition, independent of all coins. -/
def ValidScales (M : Specification Sigma Q rho) (h : Q → ℝ) : Prop :=
  ∀ q, fixedNormalizer M h q ≤ h q

theorem fixedNormalizer_pos (M : Specification Sigma Q rho)
    (h : Q → ℝ) (q : Q) : 0 < fixedNormalizer M h q :=
  normalizer_pos M (scaleEnvironment h) q

theorem validScales_pos (M : Specification Sigma Q rho)
    {h : Q → ℝ} (hh : ValidScales M h) (q : Q) : 0 < h q :=
  (fixedNormalizer_pos M h q).trans_le (hh q)

noncomputable def canonicalKernel (M : Specification Sigma Q rho)
    (h : Q → ℝ) (hh : ValidScales M h) :
    TreeProcess.Kernel (CanonicalSite Sigma Q rho) where
  R := fun x => h x.2.1
  m := fun x => fixedNormalizer M h x.2.1
  childMass := fun x => selectedMass M h x.2.1 x.2.2
  R_pos := fun x => validScales_pos M hh _
  m_pos := fun x => fixedNormalizer_pos M h _
  childMass_nonneg := by
    rintro ⟨r, q, t⟩
    unfold selectedMass
    split_ifs with ht
    · apply Finset.prod_nonneg
      intro i hi
      exact (validScales_pos M hh _).le
    · exact le_refl _
  childMass_le_m := by
    rintro ⟨r, q, t⟩
    unfold selectedMass
    split_ifs with ht
    · exact transitionScale_le_normalizer M (scaleEnvironment h) q _
        (selectedRoot_mem M ht)
    · exact (fixedNormalizer_pos M h q).le
  m_le_R := fun x => hh x.2.1

/-- The canonical run decorated by the exact indices of sampling sites. -/
noncomputable def samplingTree (M : Specification Sigma Q rho) (r : Nat)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    Tree (CanonicalSite Sigma Q rho) rho :=
  Tree.node (r, q, t) (selectedRoot M ht).arity (selectedRoot M ht).arity_le
    (fun i => samplingTree M r ((selectedRoot M ht).children i)
      (selectedChildren M ht i) (selectedChildren_accepts M ht i))
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

@[simp] theorem samplingTree_root (M : Specification Sigma Q rho) (r : Nat)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    TreeProcess.root (samplingTree M r q t ht) = (r, q, t) := by
  rw [samplingTree]
  rfl

open Classical in
/-- The recursive process with fixed scales, using the actual Uniform draws. -/
noncomputable def frozenMember (M : Specification Sigma Q rho)
    (h : Q → ℝ) (ω : Outcome Sigma Q rho) (r : Nat)
    (q : Q) (t : Tree Sigma rho) : Prop :=
  if ht : M.automaton.Accepts q t then
    (M.oracle.test q t = true) ∧
    (∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
      (selectedChildren M ht i)) ∧
    ω (Draw.normalization r q (selectedIndex M q t) t) <
      selectedMass M h q t / fixedNormalizer M h q ∧
    ω (Draw.final r q t) < fixedNormalizer M h q / h q
  else False
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem frozenMember_unfold (M : Specification Sigma Q rho)
    (h : Q → ℝ) (ω : Outcome Sigma Q rho) (r : Nat)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    frozenMember M h ω r q t ↔
      M.oracle.test q t = true ∧
      (∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
        (selectedChildren M ht i)) ∧
      ω (Draw.normalization r q (selectedIndex M q t) t) <
        transitionScale (scaleEnvironment h) (selectedRoot M ht) /
          fixedNormalizer M h q ∧
      ω (Draw.final r q t) < fixedNormalizer M h q / h q := by
  rw [frozenMember]
  simp only [dite_eq_left ht, selectedMass]


theorem selectedChildren_first (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    {q : Q} {t : Tree Sigma rho}
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t)
    (i : Fin (selectedRoot M ht).arity) :
    IsFirstMember M.automaton M.equivalence M.treeOrder
      ((selectedRoot M ht).children i) (selectedChildren M ht i) := by
  have hnode :
        IsFirstMember M.automaton M.equivalence M.treeOrder q
          (Tree.node (selectedRoot M ht).label
            (selectedRoot M ht).arity
            (selectedRoot M ht).arity_le
            (selectedChildren M ht)) :=
      Eq.mpr
        (congrArg
          (fun u : Tree Sigma rho =>
            IsFirstMember M.automaton M.equivalence M.treeOrder q u)
          (selectedChildren_node M ht))
        hfirst
  exact @firstMember_child Sigma Q rho
      M.automaton M.equivalence M.treeOrder hcongr
      q
      (selectedRoot M ht).label
      (selectedRoot M ht).arity
      (selectedRoot M ht).arity_le
      (selectedChildren M ht)
      (selectedRoot M ht).children
      (M.incoming_sound q _ (selectedRoot_mem M ht))
      (selectedChildren_accepts M ht)
      hnode i

open Classical in
theorem samplingTree_support_below (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (δ : TreeProcess.Draw (CanonicalSite Sigma Q rho))
    (hδ : δ ∈ TreeProcess.support (samplingTree M r q t ht)) :
    Below M δ.2.2.1 q := by
  rw [samplingTree, TreeProcess.support] at hδ
  rcases Finset.mem_union.mp hδ with hlocal | hchild
  · simp only [TreeProcess.localCoins, Finset.mem_insert, Finset.mem_singleton] at hlocal
    rcases hlocal with rfl | rfl <;> exact Below.refl q
  · obtain ⟨i, hi, hδ⟩ := Finset.mem_biUnion.mp hchild
    exact Below.child (selectedRoot M ht) (selectedRoot_mem M ht) i
      (samplingTree_support_below M r _ _ (selectedChildren_accepts M ht i) δ hδ)
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
theorem samplingTree_wellFormed (M : Specification Sigma Q rho)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    TreeProcess.WellFormed (canonicalKernel M h hh) (samplingTree M r q t ht) := by
  rw [samplingTree]
  apply TreeProcess.WellFormed.node
  · intro i
    exact samplingTree_wellFormed M h hh r _ _ (selectedChildren_accepts M ht i)
  · apply Finset.disjoint_left.mpr
    intro δ hlocal hchild
    obtain ⟨i, hi, hδ⟩ := Finset.mem_biUnion.mp hchild
    have hb := samplingTree_support_below M r _ _
      (selectedChildren_accepts M ht i) δ hδ
    have hpos := hb.within.1
    have hstrict := M.child_after q _ (selectedRoot_mem M ht) i
    simp only [TreeProcess.localCoins, Finset.mem_insert, Finset.mem_singleton] at hlocal
    rcases hlocal with rfl | rfl <;> simp only at hpos <;> omega
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro δ hδi hδj
    exact no_shared_below_children M (selectedRoot_mem M ht) i j hij
      (samplingTree_support_below M r _ _ (selectedChildren_accepts M ht i) δ hδi)
      (samplingTree_support_below M r _ _ (selectedChildren_accepts M ht j) δ hδj)
  · simp only [canonicalKernel, selectedMass, dite_eq_left ht, samplingTree_root]
    rfl
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
/-- Pulling back the Bernoulli event along the Uniform thresholds. -/
theorem mem_uniformEvent_iff
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (s : Finset (TreeProcess.Draw (CanonicalSite Sigma Q rho)))
    (ω : Outcome Sigma Q rho) :
    ω ∈ uniformEvent K selected s ↔
      ∀ δ ∈ s, ω (siteDraw selected δ) < (TreeProcess.coinProbability K δ : ℝ) := by
  unfold uniformEvent thresholdEvent
  change (∀ d ∈ s.image (siteDraw selected),
    ω d < (probabilityAt K d : ℝ)) ↔ _
  constructor
  · intro h δ hδ
    simpa only [probabilityAt_siteDraw] using
      h (siteDraw selected δ) (Finset.mem_image.mpr ⟨δ, hδ, rfl⟩)
  · intro h d hd
    obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hd
    simpa only [probabilityAt_siteDraw] using h δ hδ

open Classical in
theorem mem_uniformEvent_node
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (ω : Outcome Sigma Q rho) (x : CanonicalSite Sigma Q rho)
    (d : Nat) (hd : d ≤ rho) (c : Fin d → Tree (CanonicalSite Sigma Q rho) rho) :
    ω ∈ uniformEvent K selected (TreeProcess.support (.node x d hd c)) ↔
      ω (siteDraw selected (false, x)) < (K.normProbability x : ℝ) ∧
      ω (siteDraw selected (true, x)) < (K.finalProbability x : ℝ) ∧
      ∀ i, ω ∈ uniformEvent K selected (TreeProcess.support (c i)) := by
  rw [mem_uniformEvent_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact h (false, x) (Finset.mem_union_left _ (by simp [TreeProcess.localCoins]))
    · exact h (true, x) (Finset.mem_union_left _ (by simp [TreeProcess.localCoins]))
    · intro i
      apply (mem_uniformEvent_iff K selected _ ω).mpr
      intro δ hδ
      exact h δ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hδ⟩))
  · rintro ⟨hnorm, hfinal, hchildren⟩ δ hδ
    rcases Finset.mem_union.mp hδ with hlocal | hchild
    · simp only [TreeProcess.localCoins, Finset.mem_insert, Finset.mem_singleton] at hlocal
      rcases hlocal with rfl | rfl
      · exact hnorm
      · exact hfinal
    · obtain ⟨i, hi, hδ⟩ := Finset.mem_biUnion.mp hchild
      exact (mem_uniformEvent_iff K selected _ ω).mp (hchildren i) δ hδ

open Classical in
/-- Membership in the fixed-scale process is exactly a finite Uniform cylinder. -/
theorem frozenMember_iff_uniformEvent (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (h : Q → ℝ) (hh : ValidScales M h)
    (ω : Outcome Sigma Q rho) (r : Nat) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    frozenMember M h ω r q t ↔
      ω ∈ uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r q t ht)) := by
  rw [frozenMember_unfold M h ω r q t ht, samplingTree, mem_uniformEvent_node]
  have horacle : M.oracle.test q t = true := (M.oracle.correct q t ht).mpr hfirst
  have hchildren :
      (∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
        (selectedChildren M ht i)) ↔
      ∀ i, ω ∈ uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r ((selectedRoot M ht).children i)
          (selectedChildren M ht i) (selectedChildren_accepts M ht i))) := by
    apply forall_congr'
    intro i
    exact frozenMember_iff_uniformEvent M hcongr h hh ω r _ _
      (selectedChildren_accepts M ht i) (selectedChildren_first M hcongr ht hfirst i)
  simp only [horacle, true_and, hchildren, siteDraw,
    TreeProcess.Kernel.normProbability, TreeProcess.Kernel.finalProbability, canonicalKernel,
    selectedMass, dite_eq_left ht]
  exact ⟨fun ⟨hc, hn, hf⟩ => ⟨hn, hf, hc⟩,
    fun ⟨hn, hf, hc⟩ => ⟨hc, hn, hf⟩⟩
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
/-- Exact marginal for the implemented fixed-scale recursive process. -/
theorem frozenMember_probability (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (law : Measure (Outcome Sigma Q rho)).real
      {ω | frozenMember M h ω r q t} = 1 / h q := by
  have he : {ω | frozenMember M h ω r q t} =
      uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r q t ht)) := by
    ext ω
    exact frozenMember_iff_uniformEvent M hcongr h hh ω r q t ht hfirst
  rw [he, uniform_sample_probability]
  · simp only [canonicalKernel, samplingTree_root]
  · exact samplingTree_wellFormed M h hh r q t ht

private theorem map_congr_on {T U : Type*} (l : List T) (f g : T → U)
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  revert h
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      simp only [List.map_cons]
      rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem transitionScale_ext (env env' : Environment Sigma Q rho)
    (τ : IncomingTransition Sigma Q rho)
    (h : ∀ i, (env (τ.children i)).R = (env' (τ.children i)).R) :
    transitionScale env τ = transitionScale env' τ := by
  apply Finset.prod_congr rfl
  intro i hi
  exact h i

theorem normalizer_ext (M : Specification Sigma Q rho)
    (env env' : Environment Sigma Q rho) (q : Q)
    (h : ∀ τ ∈ M.incoming q, ∀ i,
      (env (τ.children i)).R = (env' (τ.children i)).R) :
    normalizer M env q = normalizer M env' q := by
  unfold normalizer
  congr 1
  exact map_congr_on (M.incoming q) _ _
    (fun τ hτ => transitionScale_ext env env' τ (h τ hτ))

/-- One execution step agrees with the recursively defined fixed-scale process. -/
theorem fixedStep_member_iff (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho) (q : Q)
    (henv : SamplesAccepted M env)
    (hR : ∀ τ ∈ M.incoming q, ∀ i, (env (τ.children i)).R = h (τ.children i))
    (hS : ∀ τ ∈ M.incoming q, ∀ i r t,
      t ∈ (env (τ.children i)).S r ↔ frozenMember M h ω r (τ.children i) t)
    (r : Nat) (t : Tree Sigma rho) :
    t ∈ (fixedEstimateAndSample M P ω h env q).S r ↔ frozenMember M h ω r q t := by
  have hm : normalizer M env q = fixedNormalizer M h q :=
    normalizer_ext M env (scaleEnvironment h) q hR
  by_cases ht : M.automaton.Accepts q t
  · change t ∈ (union M env ω q r (normalizer M env q)).filter
      (fun t => ω (Draw.final r q t) < normalizer M env q / h q) ↔ _
    rw [Finset.mem_filter]
    rw [mem_union_selected M env ω q r _ henv t ht, frozenMember_unfold M h ω r q t ht]
    have hc :
        (∀ i, selectedChildren M ht i ∈ (env ((selectedRoot M ht).children i)).S r) ↔
        ∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
          (selectedChildren M ht i) := by
      apply forall_congr'
      intro i
      exact hS _ (selectedRoot_mem M ht) i r _
    rw [hc, hm, transitionScale_ext env (scaleEnvironment h) (selectedRoot M ht)
      (hR _ (selectedRoot_mem M ht))]
    constructor
    · rintro ⟨⟨hc, hn, ho⟩, hf⟩
      exact ⟨ho, hc, hn, hf⟩
    · rintro ⟨ho, hc, hn, hf⟩
      exact ⟨⟨hc, hn, ho⟩, hf⟩
  · constructor
    · intro htmem
      have hacc : M.automaton.Accepts q t :=
        (union_firstMember M env ω q r _ henv
          (Finset.mem_filter.mp htmem).1).1
      exact False.elim (ht hacc)
    · intro hf
      rw [frozenMember, dite_eq_right ht] at hf
      exact False.elim hf


private theorem pairwise_suffix {T : Type*} {R : T → T → Prop}
    (pre post : List T) (h : (pre ++ post).Pairwise R) : post.Pairwise R := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (List.pairwise_cons.mp h).2

theorem child_in_prefix (M : Specification Sigma Q rho)
    (pre post : List Q) (q : Q) (hs : M.schedule = pre ++ q :: post)
    {τ : IncomingTransition Sigma Q rho} (hτ : τ ∈ M.incoming q)
    (i : Fin τ.arity) : τ.children i ∈ pre := by
  have hmem := M.schedule_complete (τ.children i)
  rw [hs] at hmem
  rcases List.mem_append.mp hmem with hpre | htail
  · exact hpre
  · rcases List.mem_cons.mp htail with heq | hpost
    · have hlt := M.child_size_lt q τ hτ i
      rw [heq] at hlt
      omega
    · have hp := M.schedule_ordered
      rw [hs] at hp
      have hle := (List.pairwise_cons.mp (pairwise_suffix pre (q :: post) hp)).1
        (τ.children i) hpost
      have hlt := M.child_size_lt q τ hτ i
      omega

private def FixedInvariant (M : Specification Sigma Q rho)
    (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (pre : List Q) (env : Environment Sigma Q rho) : Prop :=
  SamplesAccepted M env ∧
  ∀ q ∈ pre, (env q).R = h q ∧
    ∀ r t, t ∈ (env q).S r ↔ frozenMember M h ω r q t

open Classical in
private theorem fixed_run_invariant (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (todo pre : List Q) (env : Environment Sigma Q rho)
    (hs : M.schedule = pre ++ todo)
    (hinv : FixedInvariant M h ω pre env) :
    FixedInvariant M h ω (pre ++ todo)
      (TreeReplay.run (fixedEstimateAndSample M P ω h) todo env) := by
  induction todo generalizing pre env with
  | nil => simpa using hinv
  | cons q todo ih =>
      let next := fixedEstimateAndSample M P ω h env q
      let env' := Function.update env q next
      have hR : ∀ τ ∈ M.incoming q, ∀ i, (env (τ.children i)).R = h (τ.children i) := by
        intro τ hτ i
        exact (hinv.2 _ (child_in_prefix M pre todo q hs hτ i)).1
      have hS : ∀ τ ∈ M.incoming q, ∀ i r t,
          t ∈ (env (τ.children i)).S r ↔ frozenMember M h ω r (τ.children i) t := by
        intro τ hτ i r t
        exact (hinv.2 _ (child_in_prefix M pre todo q hs hτ i)).2 r t
      have hnext : ∀ r t, t ∈ next.S r ↔ frozenMember M h ω r q t :=
        fixedStep_member_iff M P h ω env q hinv.1 hR hS
      have hacc : SamplesAccepted M env' := by
        intro p r t ht
        by_cases hp : p = q
        · subst p
          have hmem : t ∈ next.S r := by simpa [env'] using ht
          exact (union_firstMember M env ω q r _ hinv.1
            (Finset.mem_filter.mp hmem).1).1
        · exact hinv.1 p r t (by simpa [env', Function.update, hp] using ht)
      have hinv' : FixedInvariant M h ω (pre ++ [q]) env' := by
        refine ⟨hacc, ?_⟩
        intro p hp
        by_cases hpq : p = q
        · subst p
          refine ⟨?_, ?_⟩
          · simp [env', next, fixedEstimateAndSample]
          · intro r t
            simpa [env'] using hnext r t
        · have hpre : p ∈ pre := by simpa [hpq] using hp
          simpa [env', Function.update, hpq] using hinv.2 p hpre
      have hs' : M.schedule = (pre ++ [q]) ++ todo := by
        simpa only [List.append_assoc, List.singleton_append] using hs
      have hout := ih (pre ++ [q]) env' hs' hinv'
      simpa only [List.append_assoc, List.singleton_append, TreeReplay.run_cons]
        using hout

theorem fixedEnvironment_scales (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho) (q : Q) :
    (fixedEnvironment M P ω h q).R = h q := by
  have hinitial : FixedInvariant M h ω [] initialEnvironment := by
    refine ⟨?_, ?_⟩
    · intro p r t ht
      change t ∈ (∅ : Finset _) at ht
      simp at ht
    · simp
  have hout := fixed_run_invariant M P h ω M.schedule [] initialEnvironment rfl hinitial
  exact (hout.2 q (M.schedule_complete q)).1

/-- The complete fixed-scale execution implements the recursively defined events. -/
theorem fixedEnvironment_member_iff (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    t ∈ (fixedEnvironment M P ω h q).S r ↔ frozenMember M h ω r q t := by
  have hinitial : FixedInvariant M h ω [] initialEnvironment := by
    refine ⟨?_, ?_⟩
    · intro p r t ht
      change t ∈ (∅ : Finset _) at ht
      simp at ht
    · simp
  have hout := fixed_run_invariant M P h ω M.schedule [] initialEnvironment rfl hinitial
  exact (hout.2 q (M.schedule_complete q)).2 r t

/-- The probability identity now concerns the concrete execution, not an abstract event. -/
theorem fixedEnvironment_probability (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (law : Measure (Outcome Sigma Q rho)).real
      {ω | t ∈ (fixedEnvironment M P ω h q).S r} = 1 / h q := by
  have he : {ω | t ∈ (fixedEnvironment M P ω h q).S r} =
      {ω | frozenMember M h ω r q t} := by
    ext ω
    exact fixedEnvironment_member_iff M P h ω q r t
  rw [he]
  exact frozenMember_probability M hcongr h hh r q t ht hfirst

/-- Coupling to the adaptive execution on its recorded scales. -/
theorem uncapped_member_iff_recorded (M : Specification Sigma Q rho)
    (P : Parameters) (ω : Outcome Sigma Q rho) (q : Q) (r : Nat)
    (t : Tree Sigma rho) :
    t ∈ (uncappedEnvironment M P ω q).S r ↔
      frozenMember M (recordedScales M P ω) ω r q t := by
  rw [← replay_recordedScales M P ω]
  exact fixedEnvironment_member_iff M P _ ω q r t


open Classical in
/-- Preliminary membership omits only the root's final draw. -/
noncomputable def frozenHatMember (M : Specification Sigma Q rho)
    (h : Q → ℝ) (ω : Outcome Sigma Q rho) (r : Nat)
    (q : Q) (t : Tree Sigma rho) : Prop :=
  if ht : M.automaton.Accepts q t then
    M.oracle.test q t = true ∧
    (∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
      (selectedChildren M ht i)) ∧
    ω (Draw.normalization r q (selectedIndex M q t) t) <
      selectedMass M h q t / fixedNormalizer M h q
  else False

noncomputable def fixedPreliminary (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) :
    Finset (Tree Sigma rho) :=
  union M (fixedEnvironment M P ω h) ω q r (fixedNormalizer M h q)

theorem fixedEnvironment_samplesAccepted (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho) :
    SamplesAccepted M (fixedEnvironment M P ω h) := by
  have hinitial : FixedInvariant M h ω [] initialEnvironment := by
    refine ⟨?_, ?_⟩
    · intro p r t ht
      change t ∈ (∅ : Finset _) at ht
      simp at ht
    · simp
  exact (fixed_run_invariant M P h ω M.schedule [] initialEnvironment rfl hinitial).1

theorem fixedPreliminary_member_iff (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    t ∈ fixedPreliminary M P h ω q r ↔ frozenHatMember M h ω r q t := by
  unfold fixedPreliminary
  by_cases ht : M.automaton.Accepts q t
  · rw [mem_union_selected M _ ω q r _ (fixedEnvironment_samplesAccepted M P h ω) t ht]
    have hc :
        (∀ i, selectedChildren M ht i ∈
          (fixedEnvironment M P ω h ((selectedRoot M ht).children i)).S r) ↔
        ∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
          (selectedChildren M ht i) := by
      apply forall_congr'
      intro i
      exact fixedEnvironment_member_iff M P h ω _ r _
    have hm : transitionScale (fixedEnvironment M P ω h) (selectedRoot M ht) =
        transitionScale (scaleEnvironment h) (selectedRoot M ht) := by
      apply transitionScale_ext
      intro i
      exact fixedEnvironment_scales M P h ω _
    rw [hc, hm]
    unfold frozenHatMember selectedMass
    simp only [dite_eq_left ht]
    exact ⟨fun ⟨hc, hn, ho⟩ => ⟨ho, hc, hn⟩,
      fun ⟨ho, hc, hn⟩ => ⟨hc, hn, ho⟩⟩
  · have hnot : t ∉ union M (fixedEnvironment M P ω h) ω q r (fixedNormalizer M h q) := by
      intro hmem
      exact ht (union_firstMember M _ ω q r _
        (fixedEnvironment_samplesAccepted M P h ω) hmem).1
    unfold frozenHatMember
    rw [dite_eq_right ht]
    exact ⟨hnot, False.elim⟩

open Classical in
theorem mem_uniformEvent_hatNode
    (K : TreeProcess.Kernel (CanonicalSite Sigma Q rho))
    (selected : Q → Tree Sigma rho → Nat)
    (ω : Outcome Sigma Q rho) (x : CanonicalSite Sigma Q rho)
    (d : Nat) (hd : d ≤ rho) (c : Fin d → Tree (CanonicalSite Sigma Q rho) rho) :
    ω ∈ uniformEvent K selected (TreeProcess.hatSupport (.node x d hd c)) ↔
      ω (siteDraw selected (false, x)) < (K.normProbability x : ℝ) ∧
      ∀ i, ω ∈ uniformEvent K selected (TreeProcess.support (c i)) := by
  rw [mem_uniformEvent_iff]
  constructor
  · intro h
    refine ⟨h (false, x) (Finset.mem_union_left _ (by simp)), ?_⟩
    intro i
    apply (mem_uniformEvent_iff K selected _ ω).mpr
    intro δ hδ
    exact h δ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hδ⟩))
  · rintro ⟨hnorm, hchildren⟩ δ hδ
    rcases Finset.mem_union.mp hδ with hroot | hchild
    · have heq := Finset.mem_singleton.mp hroot
      subst δ
      exact hnorm
    · obtain ⟨i, hi, hδ⟩ := Finset.mem_biUnion.mp hchild
      exact (mem_uniformEvent_iff K selected _ ω).mp (hchildren i) δ hδ

open Classical in
theorem frozenHatMember_iff_uniformEvent (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (h : Q → ℝ) (hh : ValidScales M h)
    (ω : Outcome Sigma Q rho) (r : Nat) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    frozenHatMember M h ω r q t ↔
      ω ∈ uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.hatSupport (samplingTree M r q t ht)) := by
  rw [samplingTree, mem_uniformEvent_hatNode]
  unfold frozenHatMember
  simp only [dite_eq_left ht]
  have horacle : M.oracle.test q t = true := (M.oracle.correct q t ht).mpr hfirst
  have hchildren :
      (∀ i, frozenMember M h ω r ((selectedRoot M ht).children i)
        (selectedChildren M ht i)) ↔
      ∀ i, ω ∈ uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r ((selectedRoot M ht).children i)
          (selectedChildren M ht i) (selectedChildren_accepts M ht i))) := by
    apply forall_congr'
    intro i
    exact frozenMember_iff_uniformEvent M hcongr h hh ω r _ _
      (selectedChildren_accepts M ht i) (selectedChildren_first M hcongr ht hfirst i)
  simp only [horacle, true_and, hchildren, siteDraw,
    TreeProcess.Kernel.normProbability, canonicalKernel, selectedMass, dite_eq_left ht]
  exact and_comm

open Classical in
/-- Exact preliminary marginal for the actual fixed-history algorithm. -/
theorem fixedPreliminary_probability (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (law : Measure (Outcome Sigma Q rho)).real
      {ω | t ∈ fixedPreliminary M P h ω q r} = 1 / fixedNormalizer M h q := by
  have he : {ω | t ∈ fixedPreliminary M P h ω q r} =
      uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.hatSupport (samplingTree M r q t ht)) := by
    ext ω
    exact (fixedPreliminary_member_iff M P h ω q r t).trans
      (frozenHatMember_iff_uniformEvent M hcongr h hh ω r q t ht hfirst)
  rw [he, uniform_hatSample_probability]
  · simp only [canonicalKernel, samplingTree_root]
  · exact samplingTree_wellFormed M h hh r q t ht


private theorem split_at_member {T : Type*} (l : List T) (q : T) (hq : q ∈ l) :
    ∃ pre post, l = pre ++ q :: post := by
  induction l with
  | nil => cases hq
  | cons a l ih =>
      rcases List.mem_cons.mp hq with heq | hmem
      · subst a
        exact ⟨[], l, rfl⟩
      · obtain ⟨pre, post, hs⟩ := ih hmem
        exact ⟨a :: pre, post, by simp only [hs, List.cons_append]⟩

private theorem nodup_suffix {T : Type*} (pre post : List T)
    (h : (pre ++ post).Nodup) : post.Nodup := by
  induction pre with
  | nil => exact h
  | cons a pre ih => exact ih (List.nodup_cons.mp h).2

private theorem nodup_append_separate {T : Type*} (pre post : List T)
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

/-- Future states cannot change entries already stored by the execution. -/
theorem recordedScales_prefix (M : Specification Sigma Q rho)
    (P : Parameters) (ω : Outcome Sigma Q rho)
    (pre post : List Q) (hs : M.schedule = pre ++ post)
    {q : Q} (hq : q ∈ pre) :
    (TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment q).R =
      recordedScales M P ω q := by
  have hn := M.schedule_nodup
  rw [hs] at hn
  have hnot := nodup_append_separate pre post hn hq
  unfold recordedScales
  change _ = (TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment q).R
  rw [hs, TreeReplay.run_append, TreeReplay.run_preserves _ _ _ _ hnot]

/-- Every actual scale history satisfies the numerical fixed-scale inequalities. -/
theorem recordedScales_valid (M : Specification Sigma Q rho)
    (P : Parameters) (ω : Outcome Sigma Q rho) :
    ValidScales M (recordedScales M P ω) := by
  intro q
  obtain ⟨pre, post, hs⟩ := split_at_member M.schedule q (M.schedule_complete q)
  let env := TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment
  have hR : ∀ τ ∈ M.incoming q, ∀ i,
      (env (τ.children i)).R = recordedScales M P ω (τ.children i) := by
    intro τ hτ i
    exact recordedScales_prefix M P ω pre (q :: post) hs
      (child_in_prefix M pre post q hs hτ i)
  have hm : normalizer M env q = fixedNormalizer M (recordedScales M P ω) q :=
    normalizer_ext M env (scaleEnvironment (recordedScales M P ω)) q hR
  have hn := M.schedule_nodup
  rw [hs] at hn
  have hnot : q ∉ post := (List.nodup_cons.mp (nodup_suffix pre (q :: post) hn)).1
  have hq : recordedScales M P ω q = (estimateAndSample M P ω env q).R := by
    unfold recordedScales
    change (TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment q).R = _
    rw [hs, TreeReplay.run_result_at _ pre post initialEnvironment q hnot]
  rw [← hm, hq]
  exact normalizer_le_scale M P ω env q

open Classical in
/-- Full actual membership, expressed using the implemented source of randomness. -/
theorem uncapped_member_iff_uniformEvent (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (ω : Outcome Sigma Q rho) (r : Nat) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    t ∈ (uncappedEnvironment M P ω q).S r ↔
      ω ∈ uniformEvent
        (canonicalKernel M (recordedScales M P ω) (recordedScales_valid M P ω))
        (selectedIndex M) (TreeProcess.support (samplingTree M r q t ht)) := by
  exact (uncapped_member_iff_recorded M P ω q r t).trans
    (frozenMember_iff_uniformEvent M hcongr _ (recordedScales_valid M P ω)
      ω r q t ht hfirst)

theorem frozenMember_first (M : Specification Sigma Q rho)
    (h : Q → ℝ) (ω : Outcome Sigma Q rho) (r : Nat) (q : Q)
    (t : Tree Sigma rho) (hf : frozenMember M h ω r q t) :
    IsFirstMember M.automaton M.equivalence M.treeOrder q t := by
  by_cases ht : M.automaton.Accepts q t
  · exact (M.oracle.correct q t ht).mp
      ((frozenMember_unfold M h ω r q t ht).mp hf).1
  · rw [frozenMember, dite_eq_right ht] at hf
    exact False.elim hf

theorem fixedEnvironment_samplesCanonical (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho) :
    SamplesCanonical M (fixedEnvironment M P ω h) := by
  intro q r t ht
  exact frozenMember_first M h ω r q t
    ((fixedEnvironment_member_iff M P h ω q r t).mp ht)

theorem fixedPreliminary_first (M : Specification Sigma Q rho)
    (P : Parameters) (h : Q → ℝ) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ht : t ∈ fixedPreliminary M P h ω q r) :
    IsFirstMember M.automaton M.equivalence M.treeOrder q t :=
  union_firstMember M (fixedEnvironment M P ω h) ω q r _
    (fixedEnvironment_samplesAccepted M P h ω) ht

end EquivalenceCounting.TreeAlgorithm
