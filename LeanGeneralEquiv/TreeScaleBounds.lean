import LeanGeneralEquiv.TreeConnections
import LeanGeneralEquiv.TreeFinite

set_option autoImplicit false

open scoped BigOperators

namespace EquivalenceCounting

universe u v

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

namespace TreeContext

def ofTree {k : Nat} (t : Tree Sigma rho) : TreeContext Sigma rho k :=
  match t with
  | .node a d hd children => .node a d hd (fun i => ofTree (children i))
termination_by structural t

@[simp] theorem ofTree_holeCount {k : Nat} (t : Tree Sigma rho) (i : Fin k) :
    (ofTree t).holeCount i = 0 := by
  induction t with
  | node a d hd c ih => simp [ofTree, holeCount, ih]

def skeletonSize {k : Nat} (c : TreeContext Sigma rho k) : Nat :=
  match c with
  | .hole _ => 0
  | .node _ d _ children => 1 + ∑ i : Fin d, skeletonSize (children i)
termination_by structural c

theorem size_plug {k : Nat} (c : TreeContext Sigma rho k)
    (xs : Fin k → Tree Sigma rho) :
    (c.plug xs).size = c.skeletonSize +
      ∑ i, c.holeCount i * (xs i).size := by
  induction c with
  | hole j => simp [plug, skeletonSize, holeCount]
  | node a d hd children ih =>
      change 1 + (∑ j : Fin d, ((children j).plug xs).size) =
        (1 + ∑ j : Fin d, (children j).skeletonSize) +
          ∑ i : Fin k, (∑ j : Fin d, (children j).holeCount i) * (xs i).size
      simp_rw [ih, Finset.sum_mul]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      omega

theorem sum_hole_sizes_le {k : Nat} (c : TreeContext Sigma rho k)
    (xs : Fin k → Tree Sigma rho) (h : c.UsesEachHoleOnce) :
    (∑ i, (xs i).size) ≤ (c.plug xs).size := by
  rw [size_plug]
  have hcount : ∀ i : Fin k, holeCount i c = 1 := h
  simp only [hcount, one_mul]
  exact Nat.le_add_left _ _

theorem holes_le_size {k : Nat} (c : TreeContext Sigma rho k)
    (xs : Fin k → Tree Sigma rho) (h : c.UsesEachHoleOnce) :
    k ≤ (c.plug xs).size := by
  have hsum : (∑ _i : Fin k, 1) ≤ ∑ i : Fin k, (xs i).size :=
    Finset.sum_le_sum (fun i _ => (xs i).size_pos)
  simpa using hsum.trans (sum_hole_sizes_le c xs h)

end TreeContext

/-- An accepting run for the fixed part of a marked tree. -/
inductive ContextAccepts (A : TreeAutomaton Sigma Q rho) {k : Nat}
    (states : Fin k → Q) : Q → TreeContext Sigma rho k → Prop where
  | hole (i : Fin k) : ContextAccepts A states (states i) (.hole i)
  | node {a : Sigma} {d : Nat} {hd : d ≤ rho}
      {q : Q} {childStates : Fin d → Q}
      {children : Fin d → TreeContext Sigma rho k}
      (ht : A.transition a childStates q)
      (hc : ∀ i, ContextAccepts A states (childStates i) (children i)) :
      ContextAccepts A states q (.node a d hd children)

theorem ContextAccepts.plug {A : TreeAutomaton Sigma Q rho}
    {k : Nat} {states : Fin k → Q} {q : Q}
    {c : TreeContext Sigma rho k} (h : ContextAccepts A states q c)
    (xs : Fin k → Tree Sigma rho)
    (hxs : ∀ i, A.Accepts (states i) (xs i)) :
    A.Accepts q (c.plug xs) := by
  induction h with
  | hole i => exact hxs i
  | node ht hc ih => exact TreeAutomaton.Accepts.node ht ih

theorem TreeContext.ofTree_accepts {A : TreeAutomaton Sigma Q rho} {q : Q}
    {t : Tree Sigma rho} (h : A.Accepts q t) {k : Nat} (states : Fin k → Q) :
    ContextAccepts A states q (TreeContext.ofTree t) := by
  induction h with
  | node ht hc ih => exact ContextAccepts.node ht ih

open Classical in
theorem classCount_mono
    (E : Setoid (Tree Sigma rho))
    {X Y : Finset (Tree Sigma rho)} (h : X ⊆ Y) :
    classCount E X ≤ classCount E Y := by
  unfold classCount
  exact Finset.card_le_card (Finset.image_subset_image h)

@[simp] theorem classCount_singleton
    (E : Setoid (Tree Sigma rho)) (t : Tree Sigma rho) :
    classCount E {t} = 1 := by simp [classCount]

namespace TreeAlgorithm

noncomputable def scaleNormalizer (M : Specification Sigma Q rho)
    (R : Q → ℝ) (q : Q) : ℝ :=
  ((M.incoming q).map (fun τ => ∏ i : Fin τ.arity, R (τ.children i))).foldr max 1

theorem uncapped_scale_recurrence
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (q : Q) :
    (uncappedEnvironment M P ω q).R =
      max (scaleNormalizer M (fun z => (uncappedEnvironment M P ω z).R) q)
        ((uncappedEnvironment M P ω q).N / (P.kappa : ℝ)) := by
  obtain ⟨pre, post, hschedule⟩ := List.append_of_mem (M.schedule_complete q)
  let prefix1 := TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment
  have hnodup : (pre ++ q :: post).Nodup := hschedule ▸ M.schedule_nodup
  have hnotpost : q ∉ post := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hordered : (pre ++ q :: post).Pairwise (fun p q => M.size p ≤ M.size q) :=
    hschedule ▸ M.schedule_ordered
  have htail := (List.pairwise_append.mp hordered).2.1
  have hroot : uncappedEnvironment M P ω q = estimateAndSample M P ω prefix1 q := by
    change TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment q = _
    rw [hschedule]
    exact TreeReplay.run_result_at _ pre post initialEnvironment q hnotpost
  have hchildren : ∀ τ ∈ M.incoming q, ∀ i : Fin τ.arity,
      uncappedEnvironment M P ω (τ.children i) = prefix1 (τ.children i) := by
    intro τ hτ i
    have hlt := M.child_size_lt q τ hτ i
    have hnot : τ.children i ∉ q :: post := by
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem
      · rw [heq] at hlt
        exact (Nat.lt_irrefl _) hlt
      · have hle := (List.pairwise_cons.mp htail).1 _ hmem
        omega
    change TreeReplay.run (estimateAndSample M P ω) M.schedule initialEnvironment
      (τ.children i) = prefix1 (τ.children i)
    rw [hschedule, TreeReplay.run_append]
    exact TreeReplay.run_preserves _ _ prefix1 _ hnot
  have hm : normalizer M prefix1 q =
      scaleNormalizer M (fun z => (uncappedEnvironment M P ω z).R) q := by
    unfold normalizer scaleNormalizer
    apply congrArg (fun xs : List ℝ => xs.foldr max 1)
    apply List.map_congr_left
    intro τ hτ
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun e : Entry Sigma rho => e.R) (hchildren τ hτ i).symm
  have h := estimateAndSample_scale M P ω prefix1 q
  rw [← hroot, hm] at h
  exact h

private theorem foldMax_eq_one_or_mem (xs : List ℝ) :
    xs.foldr max 1 = 1 ∨ xs.foldr max 1 ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      by_cases h : x ≤ xs.foldr max 1
      · rw [List.foldr_cons, max_eq_right h]
        rcases ih with ih | ih
        · exact Or.inl ih
        · exact Or.inr (List.mem_cons_of_mem _ ih)
      · rw [List.foldr_cons, max_eq_left (le_of_not_ge h)]
        exact Or.inr (by simp)

/-- The transitions actually selected when the max recurrence is expanded. -/
inductive MaxExpansion (M : Specification Sigma Q rho)
    (N : Q → ℝ) (kappa : ℝ) : Q → ℝ → Type (max u v) where
  | unit (q : Q) : MaxExpansion M N kappa q 1
  | estimate (q : Q) : MaxExpansion M N kappa q (N q / kappa)
  | branch {q : Q} (τ : IncomingTransition Sigma Q rho)
      (hτ : τ ∈ M.incoming q) (values : Fin τ.arity → ℝ)
      (children : ∀ i, MaxExpansion M N kappa (τ.children i) (values i)) :
      MaxExpansion M N kappa q (∏ i, values i)

theorem maxExpansion_exists
    (M : Specification Sigma Q rho) (R N : Q → ℝ) (kappa : ℝ)
    (hrec : ∀ q, R q = max (scaleNormalizer M R q) (N q / kappa))
    (q : Q) : Nonempty (MaxExpansion M N kappa q (R q)) := by
  have build : ∀ n : Nat, ∀ q : Q, M.size q = n →
      Nonempty (MaxExpansion M N kappa q (R q)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro q hsize
        by_cases h : scaleNormalizer M R q ≤ N q / kappa
        · have heq : R q = N q / kappa := (hrec q).trans (max_eq_right h)
          rw [heq]
          exact ⟨MaxExpansion.estimate q⟩
        · have heq : R q = scaleNormalizer M R q :=
            (hrec q).trans (max_eq_left (le_of_not_ge h))
          let values : List ℝ :=
            (M.incoming q).map
              (fun τ : IncomingTransition Sigma Q rho =>
                ∏ i : Fin τ.arity, R (τ.children i))
          have hcases :
              values.foldr max 1 = 1 ∨
                values.foldr max 1 ∈ values :=
            foldMax_eq_one_or_mem values
          rcases hcases with hone | hmem
          · have hone' : R q = 1 := heq.trans hone
            rw [hone']
            exact ⟨MaxExpansion.unit q⟩
          · obtain ⟨τ, hτ, hvalue⟩ := List.mem_map.mp hmem
            have hR : R q = ∏ i : Fin τ.arity, R (τ.children i) :=
              heq.trans hvalue.symm
            rw [hR]
            refine ⟨MaxExpansion.branch τ hτ (fun i => R (τ.children i)) (fun i => ?_)⟩
            exact Classical.choice
              (ih (M.size (τ.children i))
                (by rw [← hsize]; exact M.child_size_lt q τ hτ i)
                (τ.children i) rfl)
  exact build (M.size q) q rfl

namespace MaxExpansion

variable {M : Specification Sigma Q rho} {N : Q → ℝ} {kappa : ℝ}

open Classical in
noncomputable def active : {q : Q} → {value : ℝ} →
    MaxExpansion M N kappa q value → Finset Q
  | _, _, .unit _ => ∅
  | _, _, .estimate q => {q}
  | _, _, .branch τ _ _ children =>
      Finset.univ.biUnion (fun i : Fin τ.arity => active (children i))

open Classical in
theorem mem_active_below {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value)
    {z : Q} (hz : z ∈ expansion.active) : Below M z q := by
  revert hz
  induction expansion with
  | unit q =>
      intro hz
      change z ∈ (∅ : Finset Q) at hz
      simp at hz
  | estimate q =>
      intro hz
      have heq : z = q := Finset.mem_singleton.mp hz
      subst z
      exact Below.refl _
  | branch τ hτ values children ih =>
      intro hz
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hz
      exact Below.child τ hτ i (ih i hi)

theorem active_pairwise_disjoint {q : Q}
    (τ : IncomingTransition Sigma Q rho) (hτ : τ ∈ M.incoming q)
    (values : Fin τ.arity → ℝ)
    (children : ∀ i, MaxExpansion M N kappa (τ.children i) (values i))
    (i j : Fin τ.arity) (hij : i ≠ j) :
    Disjoint (children i).active (children j).active := by
  apply Finset.disjoint_left.mpr
  intro z hi hj
  exact no_shared_below_children M hτ i j hij
    ((children i).mem_active_below hi) ((children j).mem_active_below hj)

open Classical in
theorem value_eq_prod_active {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value) :
    value = ∏ z ∈ expansion.active, N z / kappa := by
  induction expansion with
  | unit q => simp [active]
  | estimate q => simp [active]
  | branch τ hτ values children ih =>
      have hdisjoint :
          ((Finset.univ : Finset (Fin τ.arity)) : Set (Fin τ.arity)).PairwiseDisjoint
            (fun i => (children i).active) := by
        intro i hi j hj hij
        exact active_pairwise_disjoint τ hτ values children i j hij
      change (∏ i : Fin τ.arity, values i) =
        ∏ z ∈ Finset.univ.biUnion (fun i : Fin τ.arity => (children i).active), N z / kappa
      rw [Finset.prod_biUnion hdisjoint]
      exact Finset.prod_congr rfl (fun i _ => ih i)

noncomputable def witness : {q : Q} → {value : ℝ} →
    MaxExpansion M N kappa q value → Tree Sigma rho
  | q, _, .unit _ => Classical.choose (M.productive q)
  | q, _, .estimate _ => Classical.choose (M.productive q)
  | _, _, .branch τ _ _ children =>
      .node τ.label τ.arity τ.arity_le (fun i => witness (children i))

theorem witness_accepts {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value) :
    M.automaton.Accepts q expansion.witness := by
  induction expansion with
  | unit q => exact Classical.choose_spec (M.productive q)
  | estimate q => exact Classical.choose_spec (M.productive q)
  | branch τ hτ values children ih =>
      exact TreeAutomaton.Accepts.node (M.incoming_sound _ τ hτ) ih

theorem active_nonempty {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value) (hvalue : value ≠ 1) :
    expansion.active.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  have hv := expansion.value_eq_prod_active
  rw [he] at hv
  exact hvalue (by simpa using hv)

noncomputable def markedContext {k : Nat} (index : Q → Fin k) :
    {q : Q} → {value : ℝ} → MaxExpansion M N kappa q value →
      TreeContext Sigma rho k
  | _, _, .unit q => TreeContext.ofTree (Classical.choose (M.productive q))
  | _, _, .estimate q => .hole (index q)
  | _, _, .branch τ _ _ children =>
      .node τ.label τ.arity τ.arity_le (fun i => markedContext index (children i))

open Classical in
theorem markedContext_accepts {k : Nat} (index : Q → Fin k)
    (states : Fin k → Q) {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value)
    (hindex : ∀ z ∈ expansion.active, states (index z) = z) :
    ContextAccepts M.automaton states q (expansion.markedContext index) := by
  revert hindex
  induction expansion with
  | unit q =>
      intro hindex
      exact TreeContext.ofTree_accepts (Classical.choose_spec (M.productive q)) states
  | estimate q =>
      intro hindex
      have hq := hindex q (by simp [active])
      simpa only [markedContext, hq] using
      (ContextAccepts.hole (A := M.automaton) (states := states) (index q))
  | branch τ hτ values children ih =>
      intro hindex
      apply ContextAccepts.node (M.incoming_sound _ τ hτ)
      intro i
      apply ih i
      intro z hz
      apply hindex z
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩

open Classical in
theorem markedContext_holeCount {k : Nat} (index : Q → Fin k)
    {q : Q} {value : ℝ} (expansion : MaxExpansion M N kappa q value)
    (i : Fin k) :
    (expansion.markedContext index).holeCount i =
      ∑ z ∈ expansion.active, if index z = i then 1 else 0 := by
  induction expansion with
  | unit q => simp [markedContext, active]
  | estimate q =>
      change (if i = index q then (1 : Nat) else 0) =
        ∑ z ∈ ({q} : Finset Q), if index z = i then 1 else 0
      rw [Finset.sum_singleton]
      by_cases heq : i = index q
      · rw [ite_eq_left heq, ite_eq_left heq.symm]
      · rw [ite_eq_right heq, ite_eq_right (fun h => heq h.symm)]
  | branch τ hτ values children ih =>
      have hdisjoint :
          ((Finset.univ : Finset (Fin τ.arity)) : Set (Fin τ.arity)).PairwiseDisjoint
            (fun j => (children j).active) := by
        intro a ha b hb hab
        exact active_pairwise_disjoint τ hτ values children a b hab
      change (∑ j : Fin τ.arity, ((children j).markedContext index).holeCount i) = _
      simp_rw [ih]
      exact (Finset.sum_biUnion hdisjoint).symm

theorem markedContext_once {k : Nat} (index : Q → Fin k)
    {q : Q} {value : ℝ} (expansion : MaxExpansion M N kappa q value)
    (hinj : ∀ a ∈ expansion.active, ∀ b ∈ expansion.active,
      index a = index b → a = b)
    (hsurj : ∀ i, ∃ z ∈ expansion.active, index z = i) :
    (expansion.markedContext index).UsesEachHoleOnce := by
  intro i
  rw [markedContext_holeCount]
  obtain ⟨z, hz, hzi⟩ := hsurj i
  rw [Finset.sum_eq_single z]
  · simp [hzi]
  · intro a ha haz
    have hneq : index a ≠ i := by
      intro hai
      exact haz (hinj a ha z hz (hai.trans hzi.symm))
    simp [hneq]
  · intro hnot
    exact False.elim (hnot hz)

open Classical in
theorem exists_markedContext {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value) (hactive : expansion.active.Nonempty) :
    ∃ (k : Nat) (states : Fin k → Q) (c : TreeContext Sigma rho k),
      Function.Injective states ∧
      (∀ z, z ∈ expansion.active ↔ ∃ i, states i = z) ∧
      ContextAccepts M.automaton states q c ∧ c.UsesEachHoleOnce := by
  let U := {z : Q // z ∈ expansion.active}
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  have hk : 0 < Fintype.card U := by
    obtain ⟨z, hz⟩ := hactive
    exact Fintype.card_pos_iff.mpr ⟨⟨z, hz⟩⟩
  let index : Q → Fin (Fintype.card U) := fun z =>
    if hz : z ∈ expansion.active then e ⟨z, hz⟩ else ⟨0, hk⟩
  let states : Fin (Fintype.card U) → Q := fun i => (e.symm i).val
  have hleft : ∀ z ∈ expansion.active, states (index z) = z := by
    intro z hz
    simp only [index, dite_eq_left hz, states, Equiv.symm_apply_apply]
  have hinj : ∀ a ∈ expansion.active, ∀ b ∈ expansion.active,
      index a = index b → a = b := by
    intro a ha b hb heq
    simpa only [hleft a ha, hleft b hb] using congrArg states heq
  have hsurj : ∀ i, ∃ z ∈ expansion.active, index z = i := by
    intro i
    refine ⟨(e.symm i).val, (e.symm i).property, ?_⟩
    dsimp only [index]
    rw [dite_eq_left (e.symm i).property]
    change e (e.symm i) = i
    exact e.apply_symm_apply i
  refine ⟨Fintype.card U, states, expansion.markedContext index, ?_, ?_,
    expansion.markedContext_accepts index states hleft,
    expansion.markedContext_once index hinj hsurj⟩
  · intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  · intro z
    constructor
    · intro hz
      exact ⟨index z, hleft z hz⟩
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property

end MaxExpansion

noncomputable def stateClassCount
    (M : Specification Sigma Q rho) (q : Q) : Nat :=
  classCount M.equivalence (TreeFinite.acceptedTrees M q)

open Classical in
theorem stateClassCount_pos (M : Specification Sigma Q rho) (q : Q) :
    0 < stateClassCount M q := by
  obtain ⟨t, ht⟩ := M.productive q
  unfold stateClassCount classCount
  apply Finset.card_pos.mpr
  exact ⟨Quotient.mk M.equivalence t, Finset.mem_image.mpr
    ⟨t, (TreeFinite.mem_acceptedTrees M q t).mpr ht, rfl⟩⟩

open Classical in
/-- Quantitative growth at a finite family of marked accepting contexts.
    The factor counting the original classes is retained. -/
theorem context_product_growth
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {q : Q} {k : Nat} (states : Fin k → Q)
    (classes : Fin k → TreeClass M.equivalence)
    (Y : Finset (Tree Sigma rho))
    (contexts : Tree Sigma rho → TreeContext Sigma rho k)
    (originals : Tree Sigma rho → Fin k → Tree Sigma rho)
    (hY : ∀ y ∈ Y, M.automaton.Accepts q y)
    (hcontext : ∀ y ∈ Y, ContextAccepts M.automaton states q (contexts y))
    (honce : ∀ y ∈ Y, (contexts y).UsesEachHoleOnce)
    (hrecover : ∀ y ∈ Y, (contexts y).plug (originals y) = y)
    (horiginal : ∀ y ∈ Y, ∀ i,
      M.automaton.Accepts (states i) (originals y i))
    (hclass : ∀ y ∈ Y, ∀ i,
      Quotient.mk M.equivalence (originals y i) = classes i) :
    (classCount M.equivalence Y : ℝ) *
      (∏ i, (stateClassCount M (states i) : ℝ)) ≤
      A (M.size q) * B (M.size q) ^ k * (stateClassCount M q : ℝ) := by
  by_cases hempty : Y = ∅
  · subst Y
    simp only [classCount, Finset.image_empty, Finset.card_empty,
      Nat.cast_zero, zero_mul]
    have hA := le_trans zero_le_one (hgrowth.1 (M.size q))
    have hB := le_trans zero_le_one (hgrowth.2.1 (M.size q))
    positivity
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hsizes : ∀ i, (originals y i).size = M.size (states i) :=
    fun i => M.accepts_size _ _ (horiginal y hy i)
  have hsizeY : y.size = M.size q := M.accepts_size q y (hY y hy)
  have hsum : (∑ i, M.size (states i)) ≤ M.size q := by
    have h := TreeContext.sum_hole_sizes_le (contexts y) (originals y) (honce y hy)
    simpa only [hrecover y hy, hsizes, hsizeY] using h
  have hk : k ≤ M.size q := by
    have h := TreeContext.holes_le_size (contexts y) (originals y) (honce y hy)
    simpa only [hrecover y hy, hsizeY] using h
  let X : Fin k → Finset (Tree Sigma rho) := fun i => TreeFinite.acceptedTrees M (states i)
  have hbound := hgrowth.2.2 (M.size q) k (fun i => M.size (states i))
    classes X Y contexts originals hk (fun i => M.size_pos _)
    hsum
    (fun i x hx => M.accepts_size _ _ ((TreeFinite.mem_acceptedTrees M _ x).mp hx))
    (fun y hy => M.accepts_size _ _ (hY y hy)) honce hrecover
    (fun y hy i => M.accepts_size _ _ (horiginal y hy i)) hclass
  have hout : substitutionOutputs Y X contexts ⊆ TreeFinite.acceptedTrees M q := by
    intro t ht
    obtain ⟨y, hy, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨xs, hxs, hxt⟩ := Finset.mem_image.mp ht
    apply (TreeFinite.mem_acceptedTrees M q t).mpr
    rw [← hxt]
    apply (hcontext y hy).plug
    intro i
    exact (TreeFinite.mem_acceptedTrees M _ _).mp
      ((Fintype.mem_piFinset.mp hxs) i)
  have hcount :
      (classCount M.equivalence (substitutionOutputs Y X contexts) : ℝ) ≤
        (stateClassCount M q : ℝ) := by
    exact_mod_cast classCount_mono M.equivalence hout
  have hcoef : 0 ≤ A (M.size q) * B (M.size q) ^ k :=
    mul_nonneg (le_trans zero_le_one (hgrowth.1 _))
      (pow_nonneg (le_trans zero_le_one (hgrowth.2.1 _)) _)
  exact hbound.trans (mul_le_mul_of_nonneg_left hcount hcoef)

theorem frontier_product_growth
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {q : Q} {k : Nat} (states : Fin k → Q)
    (c : TreeContext Sigma rho k)
    (hc : ContextAccepts M.automaton states q c)
    (honce : c.UsesEachHoleOnce) :
    (∏ i, (stateClassCount M (states i) : ℝ)) ≤
      A (M.size q) * B (M.size q) ^ k * (stateClassCount M q : ℝ) := by
  let originals : Fin k → Tree Sigma rho := fun i => Classical.choose (M.productive (states i))
  have horiginal : ∀ i, M.automaton.Accepts (states i) (originals i) :=
    fun i => Classical.choose_spec (M.productive (states i))
  have h := context_product_growth M hgrowth states
    (fun i => Quotient.mk M.equivalence (originals i))
    {c.plug originals} (fun _ => c) (fun _ => originals)
    (by
      intro y hy
      have heq := Finset.mem_singleton.mp hy
      subst y
      exact hc.plug originals horiginal)
    (by intro y hy; exact hc)
    (by intro y hy; exact honce)
    (by intro y hy; exact (Finset.mem_singleton.mp hy).symm)
    (by intro y hy i; exact horiginal i)
    (by intro y hy i; rfl)
  simpa using h

private theorem prod_of_enumeration {k : Nat} (states : Fin k → Q)
    (hinj : Function.Injective states) (U : Finset Q)
    (hrange : ∀ z, z ∈ U ↔ ∃ i, states i = z) (f : Q → ℝ) :
    (∏ i, f (states i)) = ∏ z ∈ U, f z := by
  apply Finset.prod_bij (fun i _ => states i)
  · intro i hi
    exact (hrange _).mpr ⟨i, rfl⟩
  · intro i hi j hj heq
    exact hinj heq
  · intro z hz
    obtain ⟨i, hi⟩ := (hrange z).mp hz
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i hi
    rfl

open Classical in
theorem maxExpansion_product_growth
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {N : Q → ℝ} {kappa : ℝ} {q : Q} {value : ℝ}
    (expansion : MaxExpansion M N kappa q value) :
    (∏ z ∈ expansion.active, (stateClassCount M z : ℝ)) ≤
      A (M.size q) * B (M.size q) ^ expansion.active.card *
        (stateClassCount M q : ℝ) := by
  by_cases he : expansion.active = ∅
  · rw [he]
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
    have hA := hgrowth.1 (M.size q)
    have hC : (1 : ℝ) ≤ (stateClassCount M q : ℝ) := by
      exact_mod_cast (show 1 ≤ stateClassCount M q from stateClassCount_pos M q)
    nlinarith
  obtain ⟨k, states, c, hinj, hrange, hc, honce⟩ :=
    expansion.exists_markedContext (Finset.nonempty_iff_ne_empty.mpr he)
  have himage : Finset.univ.image states = expansion.active := by
    ext z
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using (hrange z).symm
  have hk : k = expansion.active.card := by
    rw [← himage, Finset.card_image_of_injective _ hinj]
    simp
  have h := frontier_product_growth M hgrowth states c hc honce
  rw [prod_of_enumeration states hinj expansion.active hrange
    (f := fun z : Q => (stateClassCount M z : ℝ)), hk] at h
  exact h

/-- The arithmetic step after the max expansion has produced its nonempty
    active frontier. No independence statement is assumed here. -/
theorem scaled_frontier_bound
    {k : Nat} (hk : 0 < k)
    (counts : Fin k → Nat) (scales : Fin k → ℝ)
    {n A B eps kappa C : ℝ}
    (hn : 0 < n) (hA : 0 ≤ A) (hB : 0 < B)
    (heps : 0 ≤ 1 + eps) (hkappa : 0 < kappa) (hC : 0 ≤ C)
    (hratio : (1 + eps) * B ≤ kappa)
    (hlarge : (1 + eps) * n * A * B ^ 2 ≤ kappa)
    (hscale0 : ∀ i, 0 ≤ scales i)
    (hscale : ∀ i, scales i ≤ (1 + eps) / kappa * (counts i : ℝ))
    (hgrowth : (∏ i, (counts i : ℝ)) ≤ A * B ^ k * C) :
    (∏ i, scales i) ≤ C / (n * B) := by
  let ratio : ℝ := (1 + eps) * B / kappa
  have hr0 : 0 ≤ ratio := div_nonneg (mul_nonneg heps hB.le) hkappa.le
  have hr1 : ratio ≤ 1 := (div_le_iff₀ hkappa).mpr (by simpa using hratio)
  have hpow : ratio ^ k ≤ ratio := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [pow_succ]
    have h : ratio ^ l ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith
  calc
    (∏ i, scales i) ≤ ∏ i : Fin k, ((1 + eps) / kappa * (counts i : ℝ)) :=
      Finset.prod_le_prod₀ (fun i _ => hscale0 i) (fun i _ => hscale i)
    _ = ((1 + eps) / kappa) ^ k * (∏ i : Fin k, (counts i : ℝ)) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ((1 + eps) / kappa) ^ k * (A * B ^ k * C) :=
      mul_le_mul_of_nonneg_left hgrowth (pow_nonneg (div_nonneg heps hkappa.le) _)
    _ = A * C * ratio ^ k := by
      have heq : ratio = ((1 + eps) / kappa) * B := by dsimp [ratio]; ring
      rw [heq, mul_pow]
      ring
    _ ≤ A * C * ratio := mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hC)
    _ = (C * ((1 + eps) * n * A * B ^ 2)) / (kappa * (n * B)) := by
      dsimp only [ratio]
      field_simp [ne_of_gt hkappa, ne_of_gt hn, ne_of_gt hB]
    _ ≤ (C * kappa) / (kappa * (n * B)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlarge hC)
        (mul_pos hkappa (mul_pos hn hB)).le
    _ = C / (n * B) := by
      field_simp [ne_of_gt hkappa, ne_of_gt hn, ne_of_gt hB]

theorem scale_bound_of_recurrence
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    (R N : Q → ℝ) (eps kappa : ℝ)
    (hrec : ∀ q, R q = max (scaleNormalizer M R q) (N q / kappa))
    (q : Q) (heps : 0 ≤ 1 + eps) (hkappa : 0 < kappa)
    (hratio : (1 + eps) * B (M.size q) ≤ kappa)
    (hlarge : (1 + eps) * (M.size q : ℝ) * A (M.size q) * B (M.size q) ^ 2 ≤ kappa)
    (hN0 : ∀ z, Below M z q → 0 ≤ N z)
    (hN : ∀ z, Below M z q → N z ≤ (1 + eps) * (stateClassCount M z : ℝ)) :
    R q = 1 ∨ R q ≤ (stateClassCount M q : ℝ) /
      ((M.size q : ℝ) * B (M.size q)) := by
  by_cases hone : R q = 1
  · exact Or.inl hone
  right
  let expansion : MaxExpansion M N kappa q (R q) :=
    Classical.choice (maxExpansion_exists M R N kappa hrec q)
  obtain ⟨k, states, c, hinj, hrange, hc, honce⟩ :=
    expansion.exists_markedContext (expansion.active_nonempty hone)
  have hbelow : ∀ i, Below M (states i) q := by
    intro i
    exact expansion.mem_active_below ((hrange _).mpr ⟨i, rfl⟩)
  have hk : 0 < k := by
    obtain ⟨z, hz⟩ := expansion.active_nonempty hone
    obtain ⟨i, _⟩ := (hrange z).mp hz
    exact Nat.zero_lt_of_lt i.isLt
  have hprod : R q = ∏ i : Fin k, N (states i) / kappa := by
    rw [prod_of_enumeration states hinj expansion.active hrange
    (f := fun z : Q => N z / kappa)]
    exact expansion.value_eq_prod_active
  rw [hprod]
  apply scaled_frontier_bound hk (fun i => stateClassCount M (states i))
    (fun i => N (states i) / kappa)
    (by exact_mod_cast M.size_pos q)
    (le_trans zero_le_one (hgrowth.1 _))
    (lt_of_lt_of_le zero_lt_one (hgrowth.2.1 _))
    heps hkappa (Nat.cast_nonneg _) hratio hlarge
  · intro i
    exact div_nonneg (hN0 _ (hbelow i)) hkappa.le
  · intro i
    have h := div_le_div_of_nonneg_right (hN _ (hbelow i)) hkappa.le
    simpa only [mul_div_right_comm] using h
  · exact frontier_product_growth M hgrowth states c hc honce

theorem kappa_numeric_bounds {n A B eps kappa : ℝ}
    (hn : 1 ≤ n) (hA : 1 ≤ A) (hB : 1 ≤ B) (heps : eps ≤ 1)
    (hkappa : 2 * n * A * B ^ 2 ≤ kappa) :
    (1 + eps) * B ≤ kappa ∧
      (1 + eps) * n * A * B ^ 2 ≤ kappa := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hnA : 1 ≤ n * A := by
    simpa only [one_mul] using mul_le_mul hn hA zero_le_one hn0
  have hnAB : 1 ≤ n * A * B := by
    simpa only [one_mul] using mul_le_mul hnA hB zero_le_one (mul_nonneg hn0 hA0)
  have htwo : 2 * B ≤ 2 * n * A * B ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hnAB (show 0 ≤ 2 * B by positivity)
    nlinarith
  constructor
  · have h := mul_le_mul_of_nonneg_right (show 1 + eps ≤ 2 by linarith) hB0
    exact h.trans (htwo.trans hkappa)
  · have h := mul_le_mul_of_nonneg_right (show 1 + eps ≤ 2 by linarith)
      (show 0 ≤ n * A * B ^ 2 by positivity)
    exact (by nlinarith : (1 + eps) * n * A * B ^ 2 ≤ 2 * n * A * B ^ 2).trans hkappa

/-- The uniform scale bound uses upper envelopes for the two growth
    profiles; monotonicity of the original profiles is unnecessary. -/
theorem scale_bound_global
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    (R N : Q → ℝ) (eps kappa : ℝ)
    (hrec : ∀ q, R q = max (scaleNormalizer M R q) (N q / kappa))
    (q : Q) {n : Nat} {Amax Bmax : ℝ}
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : A (M.size q) ≤ Amax) (hBq : B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ 1 + eps) (heps : eps ≤ 1) (hkappa : 0 < kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ kappa)
    (hN0 : ∀ z, Below M z q → 0 ≤ N z)
    (hN : ∀ z, Below M z q → N z ≤ (1 + eps) * (stateClassCount M z : ℝ)) :
    R q = 1 ∨ R q ≤ (stateClassCount M q : ℝ) / ((n : ℝ) * Bmax) := by
  by_cases hone : R q = 1
  · exact Or.inl hone
  right
  let expansion : MaxExpansion M N kappa q (R q) :=
    Classical.choice (maxExpansion_exists M R N kappa hrec q)
  obtain ⟨k, states, c, hinj, hrange, hc, honce⟩ :=
    expansion.exists_markedContext (expansion.active_nonempty hone)
  have hbelow : ∀ i, Below M (states i) q := by
    intro i
    exact expansion.mem_active_below ((hrange _).mpr ⟨i, rfl⟩)
  have hk : 0 < k := by
    obtain ⟨z, hz⟩ := expansion.active_nonempty hone
    obtain ⟨i, _⟩ := (hrange z).mp hz
    exact Nat.zero_lt_of_lt i.isLt
  have hprod : R q = ∏ i : Fin k, N (states i) / kappa := by
    rw [prod_of_enumeration states hinj expansion.active hrange
    (f := fun z : Q => N z / kappa)]
    exact expansion.value_eq_prod_active
  have hrootA0 : 0 ≤ A (M.size q) := zero_le_one.trans (hgrowth.1 _)
  have hrootB0 : 0 ≤ B (M.size q) := zero_le_one.trans (hgrowth.2.1 _)
  have hpowers : ∀ l : Nat, B (M.size q) ^ l ≤ Bmax ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hBq hrootB0 (pow_nonneg (zero_le_one.trans hB) _)
  have hgrow : (∏ i, (stateClassCount M (states i) : ℝ)) ≤
      Amax * Bmax ^ k * (stateClassCount M q : ℝ) := by
    apply (frontier_product_growth M hgrowth states c hc honce).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul hAq (hpowers k) (pow_nonneg hrootB0 _) (zero_le_one.trans hA)
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n from hn)
  obtain ⟨hratio, hlarge'⟩ := kappa_numeric_bounds hnr hA hB heps hlarge
  rw [hprod]
  apply scaled_frontier_bound hk (fun i => stateClassCount M (states i))
    (fun i => N (states i) / kappa)
    (by exact_mod_cast hn) (zero_le_one.trans hA)
    (lt_of_lt_of_le zero_lt_one hB) heps0 hkappa (Nat.cast_nonneg _)
    hratio hlarge'
  · intro i
    exact div_nonneg (hN0 _ (hbelow i)) hkappa.le
  · intro i
    have h := div_le_div_of_nonneg_right (hN _ (hbelow i)) hkappa.le
    simpa only [mul_div_right_comm] using h
  · exact hgrow

theorem uncapped_scale_bound
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    (q : Q) {n : Nat} {Amax Bmax : ℝ}
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : A (M.size q) ≤ Amax) (hBq : B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ 1 + P.epsilon) (heps : P.epsilon ≤ 1)
    (hkappa : 0 < P.kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ (P.kappa : ℝ))
    (hN0 : ∀ z, Below M z q → 0 ≤ (uncappedEnvironment M P ω z).N)
    (hN : ∀ z, Below M z q →
      (uncappedEnvironment M P ω z).N ≤ (1 + P.epsilon) * (stateClassCount M z : ℝ)) :
    (uncappedEnvironment M P ω q).R = 1 ∨
      (uncappedEnvironment M P ω q).R ≤
        (stateClassCount M q : ℝ) / ((n : ℝ) * Bmax) := by
  exact scale_bound_global M hgrowth
    (fun z => (uncappedEnvironment M P ω z).R)
    (fun z => (uncappedEnvironment M P ω z).N)
    P.epsilon (P.kappa : ℝ) (uncapped_scale_recurrence M P ω)
    q hn hA hB hAq hBq heps0 heps (by exact_mod_cast hkappa)
    hlarge hN0 hN

end TreeAlgorithm

end EquivalenceCounting
