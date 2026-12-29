import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ext
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Prod
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Generalizing Counting Automata.
-/

set_option autoImplicit false

open scoped BigOperators

namespace EquivalenceCounting

universe u v w

/-- Nonempty ordered trees with at most `rho` children at every node.
    `Fin d → Tree Sigma rho` records the left-to-right order of the children. -/
inductive Tree (Sigma : Type u) (rho : Nat) : Type u where
  | node (label : Sigma) (d : Nat) (arity_le : d ≤ rho)
      (children : Fin d → Tree Sigma rho) : Tree Sigma rho
variable {Sigma : Type u} {Q : Type v} {Gamma : Type w} {rho : Nat}

namespace Tree

def leaf (a : Sigma) : Tree Sigma rho :=
  .node a 0 (Nat.zero_le rho) Fin.elim0

/-- Number of nodes, rather than length of the yield. -/
def size (t : Tree Sigma rho) : Nat :=
  match t with
  | .node _ d _ children =>
      1 + ∑ i : Fin d, size (children i)
termination_by structural t

@[simp] theorem size_node (a : Sigma) (d : Nat) (hd : d ≤ rho)
    (c : Fin d → Tree Sigma rho) :
    size (.node a d hd c) = 1 + ∑ i : Fin d, size (c i) := rfl

theorem size_pos (t : Tree Sigma rho) : 0 < t.size := by
  cases t with
  | node a d hd c => simp only [size_node]; omega

theorem size_ne_zero (t : Tree Sigma rho) : t.size ≠ 0 :=
  Nat.ne_of_gt (size_pos t)

theorem child_size_lt (a : Sigma) (d : Nat) (hd : d ≤ rho)
    (c : Fin d → Tree Sigma rho) (i : Fin d) :
    (c i).size < (Tree.node a d hd c).size := by
  have hle : (c i).size ≤ ∑ j : Fin d, (c j).size :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (c j).size)
      (Finset.mem_univ i)
  simp only [size_node]
  omega

/-- Reflexive subtree occurrence relation. Distinct occurrences are not yet
    assigned positions; that belongs to the later unrolling construction. -/
inductive Subtree : Tree Sigma rho → Tree Sigma rho → Prop where
  | refl (t : Tree Sigma rho) : Subtree t t
  | child {t : Tree Sigma rho} {a : Sigma} {d : Nat} {hd : d ≤ rho}
      {c : Fin d → Tree Sigma rho} (i : Fin d) (h : Subtree t (c i)) :
      Subtree t (.node a d hd c)

theorem Subtree.size_le {s t : Tree Sigma rho} (h : Subtree s t) :
    s.size ≤ t.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | @child a d hd c i h ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (child_size_lt a d hd c i))

/-- `leafWord` interprets leaf labels. Internal labels do not contribute.
    For an epsilon leaf, use `leafWord ε = []`. -/
def yield (leafWord : Sigma → List Gamma)
    (t : Tree Sigma rho) : List Gamma :=
  match t with
  | .node a d _ children =>
      if d = 0 then
        leafWord a
      else
        (List.ofFn (fun i => yield leafWord (children i))).flatten
termination_by structural t

@[simp] theorem yield_node (leafWord : Sigma → List Gamma) (a : Sigma)
    (d : Nat) (hd : d ≤ rho) (c : Fin d → Tree Sigma rho) :
    yield leafWord (.node a d hd c) =
      if d = 0 then leafWord a
      else (List.ofFn (fun i => yield leafWord (c i))).flatten := rfl

/-- Use `none` as an epsilon label, and `some a` as a terminal label. -/
def letterYield : Option Gamma → List Gamma
  | none => []
  | some a => [a]

example : (leaf (rho := 2) (none : Option Bool)).size = 1 := by
  simp [leaf]

example : yield letterYield (leaf (rho := 2) (none : Option Bool)) = [] := rfl

def yieldSetoid (leafWord : Sigma → List Gamma) : Setoid (Tree Sigma rho) where
  r t t' := yield leafWord t = yield leafWord t'
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩

end Tree

/-- A finite bottom-up tree automaton. The bound on transition arity is
    enforced when a transition is used at a node of a `Tree Sigma rho`. -/
structure TreeAutomaton (Sigma : Type u) (Q : Type v) (rho : Nat) where
  finiteLabels : Finite Sigma
  finiteStates : Finite Q
  transition : {d : Nat} → Sigma → (Fin d → Q) → Q → Prop
  final : Q → Prop

namespace TreeAutomaton

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- `Accepts A q t` means `t ∈ L(q)`. -/
inductive Accepts (A : TreeAutomaton Sigma Q rho) : Q → Tree Sigma rho → Prop where
  | node {a : Sigma} {d : Nat} {hd : d ≤ rho} {c : Fin d → Tree Sigma rho}
      {states : Fin d → Q} {q : Q}
      (ht : A.transition a states q)
      (hc : ∀ i, Accepts A (states i) (c i)) :
      Accepts A q (.node a d hd c)

def L (A : TreeAutomaton Sigma Q rho) (q : Q) : Set (Tree Sigma rho) :=
  {t | Accepts A q t}

def language (A : TreeAutomaton Sigma Q rho) : Set (Tree Sigma rho) :=
  {t | ∃ q, A.final q ∧ Accepts A q t}

def Ln (A : TreeAutomaton Sigma Q rho) (n : Nat) : Set (Tree Sigma rho) :=
  {t | t ∈ language A ∧ t.size = n}

theorem accepts_node_iff (A : TreeAutomaton Sigma Q rho) (q : Q)
    (a : Sigma) (d : Nat) (hd : d ≤ rho) (c : Fin d → Tree Sigma rho) :
    Accepts A q (.node a d hd c) ↔
      ∃ states : Fin d → Q,
        A.transition a states q ∧ ∀ i, Accepts A (states i) (c i) := by
  constructor
  · intro h
    cases h with
    | node ht hc => exact ⟨_, ht, hc⟩
  · rintro ⟨states, ht, hc⟩
    exact Accepts.node ht hc

theorem accepts_leaf_iff (A : TreeAutomaton Sigma Q rho) (q : Q) (a : Sigma) :
    Accepts A q (Tree.leaf a) ↔
      ∃ states : Fin 0 → Q, A.transition a states q := by
  rw [Tree.leaf, accepts_node_iff]
  constructor
  · rintro ⟨states, ht, _⟩
    exact ⟨states, ht⟩
  · rintro ⟨states, ht⟩
    exact ⟨states, ht, fun i => Fin.elim0 i⟩

theorem Ln_zero (A : TreeAutomaton Sigma Q rho) : Ln A 0 = ∅ := by
  ext t
  simp [Ln, Tree.size_ne_zero t]

/-- Classes represented at a state. No finiteness or counting theorem for
    this set is asserted before size unrolling has been formalized. -/
def ClassAccepted (A : TreeAutomaton Sigma Q rho) (E : Setoid (Tree Sigma rho))
    (q : Q) (g : Quotient E) : Prop :=
  ∃ t, Accepts A q t ∧ Quotient.mk E t = g

end TreeAutomaton
structure TreeOrder (Sigma : Type u) (rho : Nat) where
  lt : Tree Sigma rho → Tree Sigma rho → Prop
  irrefl : ∀ t, ¬ lt t t
  trans : ∀ {s t u}, lt s t → lt t u → lt s u
  trichotomy : ∀ s t, lt s t ∨ s = t ∨ lt t s
  replace_child : ∀ (a : Sigma) (d : Nat) (hd : d ≤ rho)
    (c : Fin d → Tree Sigma rho) (i : Fin d) (u : Tree Sigma rho),
    lt u (c i) → lt (.node a d hd (Function.update c i u)) (.node a d hd c)

/-- Equivalence classes of trees. -/
abbrev TreeClass (E : Setoid (Tree Sigma rho)) :=
  Quotient E

/-- An equivalence class accepted at q. -/
def ClassAccepted
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (q : Q) (g : TreeClass E) : Prop :=
  ∃ t, A.Accepts q t ∧ Quotient.mk E t = g

/-- The pair (g, q) identifying a sampled class at a state. -/
abbrev ClassState
    (E : Setoid (Tree Sigma rho)) (Q : Type v) :=
  TreeClass E × Q

/-- Fixed values of R on a specified set of states. -/
structure SamplingHistory (Q : Type v) where
  domain : Set Q
  value : Q → Rat
  one_le : ∀ q, q ∈ domain → 1 ≤ value q

namespace SamplingHistory

/-- Values outside the history's domain are ignored. -/
def Compatible (h h' : SamplingHistory Q) : Prop :=
  ∀ q, q ∈ h.domain → q ∈ h'.domain →
    h.value q = h'.value q

theorem compatible_refl (h : SamplingHistory Q) :
    Compatible h h := by
  intro q hq hq'
  rfl

theorem Compatible.symm
    {h h' : SamplingHistory Q}
    (hc : Compatible h h') :
    Compatible h' h := by
  intro q hq' hq
  exact (hc q hq hq').symm

end SamplingHistory
structure OccurrenceState (Q : Type v) (n : Nat) where
  state : Q
  start : Nat
  size : Nat
  size_pos : 0 < size
  fits : start + size ≤ n

namespace OccurrenceState

variable {n : Nat}

/-- Total size of the first i children. -/
def precedingSize
    {d : Nat}
    (children : Fin d → OccurrenceState Q n)
    (i : Fin d) : Nat :=
  ∑ j : Fin i.val,
    (children ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).size

/-- The child intervals follow the parent root in preorder. -/
def Positioned
    {d : Nat}
    (parent : OccurrenceState Q n)
    (children : Fin d → OccurrenceState Q n) : Prop :=
  parent.size = 1 + ∑ i : Fin d, (children i).size ∧
    ∀ i,
      (children i).start =
        parent.start + 1 + precedingSize children i

/-- Lift an original transition to states carrying occurrence intervals. -/
def Transition
    (A : TreeAutomaton Sigma Q rho)
    {d : Nat}
    (a : Sigma)
    (children : Fin d → OccurrenceState Q n)
    (parent : OccurrenceState Q n) : Prop :=
  A.transition a (fun i => (children i).state) parent.state ∧
    Positioned parent children

end OccurrenceState

namespace TraceProcess

open MeasureTheory

variable {Q : Type u} {C : Type v}

/-- C contains the sampled classes, or their canonical representatives.
    union is the deterministic Union operation.
-/
structure Data (Q : Type u) (C : Type v) where
  initial : Q
  emptyClass : C
  level : Q → Nat
  pred : Q → Finset Q
  pred_initial : pred initial = ∅
  pred_lt :
    ∀ q p, p ∈ pred q → level p < level q
  union : Q → (Q → Finset C) → Finset C

/-- Strict predecessor ancestry. -/
inductive Ancestor (M : Data Q C) : Q → Q → Prop where
  | direct {p q : Q}
      (hp : p ∈ M.pred q) :
      Ancestor M p q
  | trans {p q s : Q}
      (hpq : Ancestor M p q)
      (hqs : Ancestor M q s) :
      Ancestor M p s

/-- Fixed sampling scales on the strict ancestors of q. -/
structure History (M : Data Q C) (q : Q) where
  value : {p : Q // Ancestor M p q} → ℚ
  one_le :
    ∀ p, 1 ≤ value p

namespace History

/-- Restrict a history to the ancestors of p. -/
def restrict
    {M : Data Q C} {p q : Q}
    (h : History M q)
    (hpq : Ancestor M p q) :
    History M p where
  value z :=
    h.value ⟨z.1, Ancestor.trans z.2 hpq⟩
  one_le z :=
    h.one_le ⟨z.1, Ancestor.trans z.2 hpq⟩

/-- Histories agree wherever both are defined. -/
def Compatible
    {M : Data Q C} {q q' : Q}
    (h : History M q)
    (h' : History M q') : Prop :=
  ∀ (p : Q)
    (hp : Ancestor M p q)
    (hp' : Ancestor M p q'),
    h.value ⟨p, hp⟩ = h'.value ⟨p, hp'⟩

end History

/-- The history value at an immediate predecessor. -/
def predecessorValue
    (M : Data Q C)
    {q : Q} (h : History M q)
    (p : {p : Q // p ∈ M.pred q}) : ℚ :=
  h.value ⟨p.1, Ancestor.direct p.2⟩

/-- The maximum predecessor scale.

    The starting value 1 also defines the normalizer when pred q is empty.
-/
noncomputable def normalizer
    (M : Data Q C)
    {q : Q} (h : History M q) : ℚ := by
  classical
  exact
    ((M.pred q).attach.toList.map
      (fun p => predecessorValue M h p)).foldr max 1

/-- Numeric consistency of a history.

    Realizability in the actual algorithm is a separate property.
-/
def ValidHistory
    (M : Data Q C)
    {q : Q} (h : History M q) : Prop :=
  (∀ hp : Ancestor M M.initial q,
    h.value ⟨M.initial, hp⟩ = 1) ∧
  (∀ (p : Q) (hp : Ancestor M p q),
    normalizer M (h.restrict hp) ≤ h.value ⟨p, hp⟩)

/-- Values for which the process represents the paper's sampling operation. -/
def Admissible
    (M : Data Q C)
    {q : Q} (h : History M q)
    (v : ℚ) : Prop :=
  ValidHistory M h ∧
    normalizer M h ≤ v ∧
    (q = M.initial → v = 1)

/-- Each constructor identifies one individual random retention decision.

    Predecessor reduction is indexed by the predecessor class.
    Final reduction is indexed by the output class and final scale.
-/
inductive Draw (M : Data Q C) where
  | predecessor
      (r : Nat)
      (q : Q)
      (h : History M q)
      (p : {p : Q // p ∈ M.pred q})
      (g : C) :
      Draw M
  | final
      (r : Nat)
      (q : Q)
      (h : History M q)
      (v : ℚ)
      (g : C) :
      Draw M

/-- The retention probability assigned to a draw. -/
noncomputable def drawRatio
    (M : Data Q C) :
    Draw M → ℚ
  | .predecessor _ _ h p _ =>
      predecessorValue M h p / normalizer M h
  | .final _ _ h v _ =>
      normalizer M h / v

/-- Extend probabilities to arbitrary numeric inputs.

    On admissible histories and scales, the ratios already lie in [0,1],
    so this does not alter them.
-/
noncomputable def unitProbability (x : ℚ) : unitInterval :=
  ⟨max 0 (min 1 (x : ℝ)),
    ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩⟩

/-- One independent Boolean coordinate for every draw. -/
abbrev Outcome (M : Data Q C) :=
  Draw M → Bool

/-- The distribution of one coordinate. -/
noncomputable def coinLaw
    (M : Data Q C)
    (d : Draw M) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure
    true false (unitProbability (drawRatio M d))

/-- The common probability space for all histories and repetitions. -/
noncomputable def law
    (M : Data Q C) : Measure (Outcome M) :=
  Measure.infinitePi (fun d : Draw M => coinLaw M d)

instance coinLaw_isProbability
    (M : Data Q C) (d : Draw M) :
    IsProbabilityMeasure (coinLaw M d) := by
  unfold coinLaw
  infer_instance

instance law_isProbability
    (M : Data Q C) :
    IsProbabilityMeasure (law M) := by
  unfold law
  infer_instance

/-- Retain each element according to its designated coordinate. -/
noncomputable def reduce
    (M : Data Q C)
    (ω : Outcome M)
    (key : C → Draw M)
    (s : Finset C) :
    Finset C := by
  classical
  exact s.filter (fun g => ω (key g) = true)

/-- The final sample S^r_{h,v}(q).

    Recursive calls use the same outcome ω. Thus repeated references
    to the same process variable reuse the same random sample.
-/
noncomputable def sample
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (v : ℚ) :
    Finset C := by
  classical
  exact
    if hq : q = M.initial then
      {M.emptyClass}
    else
      let reduced : Q → Finset C := fun p =>
        if hp : p ∈ M.pred q then
          let hi :=
            h.restrict (Ancestor.direct hp)
          let vi :=
            predecessorValue M h ⟨p, hp⟩
          reduce M ω
            (fun g => Draw.predecessor r q h ⟨p, hp⟩ g)
            (sample M r ω p hi vi)
        else
          ∅
      reduce M ω
        (fun g => Draw.final r q h v g)
        (M.union q reduced)
termination_by M.level q
decreasing_by
  exact M.pred_lt q p hp

/-- The reduced predecessor sample Sbar^r_h(p,q). -/
noncomputable def reducedPredecessor
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (p : Q) :
    Finset C := by
  classical
  exact
    if hp : p ∈ M.pred q then
      let hi :=
        h.restrict (Ancestor.direct hp)
      let vi :=
        predecessorValue M h ⟨p, hp⟩
      reduce M ω
        (fun g => Draw.predecessor r q h ⟨p, hp⟩ g)
        (sample M r ω p hi vi)
    else
      ∅

/-- The preliminary sample Shat^r_h(q).

    Its value at the initial state is extended to the singleton base sample.
-/
noncomputable def hatSample
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q) :
    Finset C := by
  classical
  exact
    if q = M.initial then
      {M.emptyClass}
    else
      M.union q (reducedPredecessor M r ω q h)

/-- The membership event for the final sample. -/
def sampleEvent
    (M : Data Q C)
    (r : Nat)
    (q : Q)
    (h : History M q)
    (v : ℚ)
    (g : C) :
    Set (Outcome M) :=
  {ω | g ∈ sample M r ω q h v}

/-- The membership event for the preliminary sample. -/
def hatSampleEvent
    (M : Data Q C)
    (r : Nat)
    (q : Q)
    (h : History M q)
    (g : C) :
    Set (Outcome M) :=
  {ω | g ∈ hatSample M r ω q h}

/-- Finite collections of draw coordinates have the product distribution.
    This supplies the independence used in the sampling proofs.
-/
theorem law_cylinder
    (M : Data Q C)
    (s : Finset (Draw M))
    (events : Draw M → Set Bool)
    (hmeas : ∀ d ∈ s, MeasurableSet (events d)) :
    law M ((s : Set (Draw M)).pi events) =
      ∏ d ∈ s, coinLaw M d (events d) := by
  change
    Measure.infinitePi (fun d : Draw M => coinLaw M d)
      ((s : Set (Draw M)).pi events) =
        ∏ d ∈ s, coinLaw M d (events d)
  exact Measure.infinitePi_pi
      (fun d : Draw M => coinLaw M d) hmeas

theorem mem_reduce
    (M : Data Q C)
    (ω : Outcome M)
    (key : C → Draw M)
    (s : Finset C)
    (g : C) :
    g ∈ reduce M ω key s ↔
      g ∈ s ∧ ω (key g) = true := by
  classical
  simp [reduce]

theorem sample_initial
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (h : History M M.initial)
    (v : ℚ) :
    sample M r ω M.initial h v = {M.emptyClass} := by
  classical
  rw [sample]
  simp

theorem mem_reducedPredecessor
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (p : Q)
    (hp : p ∈ M.pred q)
    (g : C) :
    g ∈ reducedPredecessor M r ω q h p ↔
      g ∈ sample M r ω p
        (h.restrict (Ancestor.direct hp))
        (predecessorValue M h ⟨p, hp⟩) ∧
      ω (Draw.predecessor r q h ⟨p, hp⟩ g) = true := by
  classical
  simp [reducedPredecessor, hp, reduce]

theorem hatSample_eq_union
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (hq : q ≠ M.initial) :
    hatSample M r ω q h =
      M.union q (reducedPredecessor M r ω q h) := by
  classical
  simp [hatSample, hq]

theorem sample_eq_reduce_hat
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (v : ℚ)
    (hq : q ≠ M.initial) :
    sample M r ω q h v =
      reduce M ω
        (fun g => Draw.final r q h v g)
        (hatSample M r ω q h) := by
  classical
  rw [sample, dite_eq_right hq, hatSample, ite_eq_right hq]
  apply congrArg (reduce M ω (fun g => Draw.final r q h v g))
  apply congrArg (M.union q)
  funext p
  unfold reducedPredecessor
  by_cases hp : p ∈ M.pred q
  · simp only [dite_eq_left hp]
  · simp only [dite_eq_right hp]

theorem mem_sample
    (M : Data Q C)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (v : ℚ)
    (hq : q ≠ M.initial)
    (g : C) :
    g ∈ sample M r ω q h v ↔
      g ∈ hatSample M r ω q h ∧
      ω (Draw.final r q h v g) = true := by
  rw [sample_eq_reduce_hat M r ω q h v hq]
  exact mem_reduce M ω
    (fun g => Draw.final r q h v g)
    (hatSample M r ω q h) g

private theorem one_le_foldMax (l : List ℚ) :
    1 ≤ l.foldr max 1 := by
  induction l with
  | nil =>
      exact le_refl _
  | cons a l ih =>
      exact le_trans ih (le_max_right a (l.foldr max 1))

private theorem le_foldMax_of_mem (l : List ℚ) :
    ∀ x, x ∈ l → x ≤ l.foldr max 1 := by
  induction l with
  | nil =>
      intro x hx
      cases hx
  | cons a l ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hx
      · subst x
        exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)

theorem one_le_normalizer
    (M : Data Q C)
    {q : Q} (h : History M q) :
    1 ≤ normalizer M h := by
  classical
  unfold normalizer
  exact one_le_foldMax _

theorem normalizer_pos
    (M : Data Q C)
    {q : Q} (h : History M q) :
    0 < normalizer M h :=
  lt_of_lt_of_le zero_lt_one (one_le_normalizer M h)

theorem predecessorValue_le_normalizer
    (M : Data Q C)
    {q : Q} (h : History M q)
    (p : {p : Q // p ∈ M.pred q}) :
    predecessorValue M h p ≤ normalizer M h := by
  classical
  unfold normalizer
  apply le_foldMax_of_mem
  apply List.mem_map.mpr
  refine ⟨p, ?_, rfl⟩
  simp

theorem predecessor_ratio_bounds
    (M : Data Q C)
    {q : Q} (h : History M q)
    (p : {p : Q // p ∈ M.pred q}) :
    0 ≤ predecessorValue M h p / normalizer M h ∧
      predecessorValue M h p / normalizer M h ≤ 1 := by
  have hm := normalizer_pos M h
  have hp : 0 ≤ predecessorValue M h p := by
    exact le_trans zero_le_one
      (h.one_le ⟨p.1, Ancestor.direct p.2⟩)
  constructor
  · exact div_nonneg hp hm.le
  · apply (div_le_iff₀ hm).2
    simpa only [one_mul] using
      predecessorValue_le_normalizer M h p

theorem final_ratio_bounds
    (M : Data Q C)
    {q : Q} (h : History M q)
    (v : ℚ)
    (hv : normalizer M h ≤ v) :
    0 ≤ normalizer M h / v ∧
      normalizer M h / v ≤ 1 := by
  have hm := normalizer_pos M h
  have hvpos : 0 < v :=
    lt_of_lt_of_le hm hv
  constructor
  · exact div_nonneg hm.le hvpos.le
  · apply (div_le_iff₀ hvpos).2
    simpa only [one_mul] using hv


/-- Clipping does not change a valid probability. -/
theorem unitProbability_coe
    (x : ℚ)
    (h0 : 0 ≤ x)
    (h1 : x ≤ 1) :
    (unitProbability x : ℝ) = (x : ℝ) := by
  have h0' : (0 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast h0
  have h1' : (x : ℝ) ≤ (1 : ℝ) := by
    exact_mod_cast h1
  change max 0 (min 1 (x : ℝ)) = (x : ℝ)
  rw [min_eq_right h1', max_eq_right h0']

/-- The coordinate indexed by d has distribution coinLaw M d. -/
theorem coin_marginal
    (M : Data Q C)
    (d : Draw M) :
    Measure.map (fun ω : Outcome M => ω d) (law M) =
      coinLaw M d := by
  unfold law
  exact Measure.infinitePi_map_eval
    (fun d : Draw M => coinLaw M d) d

/-- Probability of true under the individual Bernoulli measure. -/
theorem coinLaw_real_true
    (M : Data Q C)
    (d : Draw M) :
    (coinLaw M d).real {true} =
      (unitProbability (drawRatio M d) : ℝ) := by
  unfold coinLaw
  exact
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      (x := true)
      (y := false)
      (s := ({true} : Set Bool))
      (unitProbability (drawRatio M d))
      (measurableSet_singleton true)
      (by simp)
      (by simp)

/-- Probability that a draw retains its element. -/
theorem retention_probability
    (M : Data Q C)
    (d : Draw M)
    (h0 : 0 ≤ drawRatio M d)
    (h1 : drawRatio M d ≤ 1) :
    (law M).real {ω | ω d = true} =
      (drawRatio M d : ℝ) := by
  have hmeasure :
      law M {ω | ω d = true} =
        coinLaw M d {true} := by
    have h := congrArg
      (fun μ : Measure Bool => μ {true})
      (coin_marginal M d)
    rw [Measure.map_apply
      (measurable_pi_apply d)
      (measurableSet_singleton true)] at h
    exact h
  calc
    (law M).real {ω | ω d = true}
        = (coinLaw M d).real {true} :=
          congrArg ENNReal.toReal hmeasure
    _ = (unitProbability (drawRatio M d) : ℝ) :=
          coinLaw_real_true M d
    _ = (drawRatio M d : ℝ) :=
          unitProbability_coe _ h0 h1

theorem predecessor_retention_probability
    (M : Data Q C)
    (r : Nat)
    (q : Q)
    (h : History M q)
    (p : {p : Q // p ∈ M.pred q})
    (g : C) :
    (law M).real
      {ω | ω (Draw.predecessor r q h p g) = true} =
      ((predecessorValue M h p / normalizer M h : ℚ) : ℝ) := by
  have hb := predecessor_ratio_bounds M h p
  exact retention_probability M
    (Draw.predecessor r q h p g) hb.1 hb.2

theorem final_retention_probability
    (M : Data Q C)
    (r : Nat)
    (q : Q)
    (h : History M q)
    (v : ℚ)
    (hv : normalizer M h ≤ v)
    (g : C) :
    (law M).real
      {ω | ω (Draw.final r q h v g) = true} =
      ((normalizer M h / v : ℚ) : ℝ) := by
  have hb := final_ratio_bounds M h v hv
  exact retention_probability M
    (Draw.final r q h v g) hb.1 hb.2

structure CanonicalUnion (M : Data Q C) where
  classes : Q → Set C

  initial_class :
    ∀ g, g ∈ classes M.initial ↔ g = M.emptyClass

  cpred : Q → C → Option (Q × C)

  predecessor_exists :
    ∀ q g,
      q ≠ M.initial →
      g ∈ classes q →
      ∃ p c, cpred q g = some (p, c)

  predecessor_valid :
    ∀ q g p c,
      cpred q g = some (p, c) →
      p ∈ M.pred q ∧ c ∈ classes p

  mem_union :
    ∀ q, q ≠ M.initial →
      ∀ (S : Q → Finset C) g,
        g ∈ M.union q S ↔
          ∃ p c, cpred q g = some (p, c) ∧ c ∈ S p

namespace CanonicalUnion

theorem mem_union_of_cpred
    {M : Data Q C}
    (U : CanonicalUnion M)
    {q p : Q} {g c : C}
    (hq : q ≠ M.initial)
    (hpred : U.cpred q g = some (p, c))
    (S : Q → Finset C) :
    g ∈ M.union q S ↔ c ∈ S p := by
  rw [U.mem_union q hq S g]
  constructor
  · rintro ⟨p', c', hpred', hc'⟩
    have he : (p', c') = (p, c) :=
      Option.some.inj (hpred'.symm.trans hpred)
    have hp : p' = p := congrArg Prod.fst he
    have hc : c' = c := congrArg Prod.snd he
    subst p'
    subst c'
    exact hc'
  · intro hc
    exact ⟨p, c, hpred, hc⟩

end CanonicalUnion

theorem mem_hatSample_of_cpred
    (M : Data Q C)
    (U : CanonicalUnion M)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (p : Q)
    (hp : p ∈ M.pred q)
    (g c : C)
    (hq : q ≠ M.initial)
    (hpred : U.cpred q g = some (p, c)) :
    g ∈ hatSample M r ω q h ↔
      c ∈ sample M r ω p
        (h.restrict (Ancestor.direct hp))
        (predecessorValue M h ⟨p, hp⟩) ∧
      ω (Draw.predecessor r q h ⟨p, hp⟩ c) = true := by
  rw [hatSample_eq_union M r ω q h hq]
  rw [U.mem_union_of_cpred hq hpred]
  exact mem_reducedPredecessor M r ω q h p hp c

theorem mem_sample_of_cpred
    (M : Data Q C)
    (U : CanonicalUnion M)
    (r : Nat)
    (ω : Outcome M)
    (q : Q)
    (h : History M q)
    (v : ℚ)
    (p : Q)
    (hp : p ∈ M.pred q)
    (g c : C)
    (hq : q ≠ M.initial)
    (hpred : U.cpred q g = some (p, c)) :
    g ∈ sample M r ω q h v ↔
      (c ∈ sample M r ω p
        (h.restrict (Ancestor.direct hp))
        (predecessorValue M h ⟨p, hp⟩) ∧
        ω (Draw.predecessor r q h ⟨p, hp⟩ c) = true) ∧
      ω (Draw.final r q h v g) = true := by
  rw [mem_sample M r ω q h v hq g]
  rw [mem_hatSample_of_cpred M U r ω q h p hp g c hq hpred]

end TraceProcess


namespace TreeProcess

open MeasureTheory
variable {I : Type u} [DecidableEq I] {rho : Nat}

/-
I indexes canonical sampling sites.

A site records the state, class, fixed history, selected transition,
and canonical child tuple.

In particular, normalization draws belonging to distinct selected
transitions have distinct site indices.

R is the final sampling scale.
m is the normalizer.
childMass is the product of child scales for the selected transition.
-/
structure Kernel (I : Type u) where
  R : I → ℝ
  m : I → ℝ
  childMass : I → ℝ
  R_pos : ∀ x, 0 < R x
  m_pos : ∀ x, 0 < m x
  childMass_nonneg : ∀ x, 0 ≤ childMass x
  childMass_le_m : ∀ x, childMass x ≤ m x
  m_le_R : ∀ x, m x ≤ R x

namespace Kernel

noncomputable def normProbability (K : Kernel I) (x : I) : unitInterval :=
  ⟨K.childMass x / K.m x,
    ⟨div_nonneg (K.childMass_nonneg x) (K.m_pos x).le,
      (div_le_iff₀ (K.m_pos x)).2
        (by simpa only [one_mul] using K.childMass_le_m x)⟩⟩

noncomputable def finalProbability (K : Kernel I) (x : I) : unitInterval :=
  ⟨K.m x / K.R x,
    ⟨div_nonneg (K.m_pos x).le (K.R_pos x).le,
      (div_le_iff₀ (K.R_pos x)).2
        (by simpa only [one_mul] using K.m_le_R x)⟩⟩

end Kernel

/-- false identifies normalization; true identifies final reduction. -/
abbrev Draw (I : Type u) :=
  Bool × I

abbrev Outcome (I : Type u) :=
  Draw I → Bool

noncomputable def coinProbability (K : Kernel I) (d : Draw I) : unitInterval :=
  if d.1 then K.finalProbability d.2
  else K.normProbability d.2

noncomputable def coinLaw
    (K : Kernel I) (d : Draw I) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure
    true false (coinProbability K d)

noncomputable def law
    (K : Kernel I) : Measure (Outcome I) :=
  Measure.infinitePi (fun d : Draw I => coinLaw K d)

instance coinLaw_isProbability
    (K : Kernel I) (d : Draw I) :
    IsProbabilityMeasure (coinLaw K d) := by
  unfold coinLaw
  infer_instance

instance law_isProbability
    (K : Kernel I) :
    IsProbabilityMeasure (law K) := by
  unfold law
  infer_instance

/-- The two local draws at a canonical sampling site. -/
def localCoins (x : I) : Finset (Draw I) :=
  {(false, x), (true, x)}

/-- All draws used by final membership along a canonical tree. -/
def support (t : Tree I rho) : Finset (Draw I) :=
  match t with
  | .node x d _ c =>
      localCoins x ∪
        Finset.univ.biUnion (fun i : Fin d => support (c i))
termination_by structural t

def root (t : Tree I rho) : I :=
  match t with
  | .node x _ _ _ => x

/-- Preliminary membership omits the root's final-reduction draw. -/
def hatSupport (t : Tree I rho) : Finset (Draw I) :=
  match t with
  | .node x d _ c =>
      {(false, x)} ∪
        Finset.univ.biUnion (fun i : Fin d => support (c i))

/-- Every listed draw succeeds. -/
def event (s : Finset (Draw I)) : Set (Outcome I) :=
  {ω | ∀ d ∈ s, ω d = true}

def sampleEvent (t : Tree I rho) : Set (Outcome I) :=
  event (support t)

def hatSampleEvent (t : Tree I rho) : Set (Outcome I) :=
  event (hatSupport t)

/-- Product of the retention probabilities of a finite collection of draws. -/
noncomputable def weight
    (K : Kernel I) (s : Finset (Draw I)) : ℝ :=
  ∏ d ∈ s, (coinProbability K d : ℝ)

/-
These conditions express the separation supplied by occurrence unrolling:

* root draws are separate from child draws;
* different children use disjoint draws;
* childMass is the product for the selected transition.
-/
inductive WellFormed (K : Kernel I) : Tree I rho → Prop where
  | node
      {x : I} {d : Nat} {hd : d ≤ rho}
      {c : Fin d → Tree I rho}
      (children : ∀ i, WellFormed K (c i))
      (root_disjoint :
        Disjoint (localCoins x)
          (Finset.univ.biUnion
            (fun i : Fin d => support (c i))))
      (children_disjoint :
        ∀ i j, i ≠ j →
          Disjoint (support (c i)) (support (c j)))
      (childMass_eq :
        K.childMass x =
          ∏ i : Fin d, K.R (root (c i))) :
      WellFormed K (.node x d hd c)

/-
D indexes the common-subtree frontier, and forest z is its canonical subtree.

Only structural facts are stored here. No probability identity or bound
is a field of this structure.

Containment is sufficient: frontier subtrees may cover additional draws.
This also permits preliminary membership, which omits a root final draw.
-/
structure SharedFrontier
    (K : Kernel I)
    {J : Type v} [DecidableEq J]
    (s t : Finset (Draw I))
    (D : Finset J)
    (forest : J → Tree I rho) : Prop where
  valid :
    ∀ z ∈ D, WellFormed K (forest z)
  disjoint :
    (D : Set J).PairwiseDisjoint
      (fun z => support (forest z))
  covers :
    s ∩ t ⊆ D.biUnion (fun z => support (forest z))

end TreeProcess

end EquivalenceCounting
