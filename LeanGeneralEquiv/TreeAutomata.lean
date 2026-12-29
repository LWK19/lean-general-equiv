import LeanGeneralEquiv.Prereq
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
Generalizing Counting Automata.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace EquivalenceCounting

universe u v w

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- Definition 1: Tree Congruence
  For all $f\in\Sigma$ and $0\leq k\leq\rho$,
    $$(\forall i\in\{1,\dots,k\}, t_i\sim t'_i) \implies
    f(t_1, \dots, t_k)\sim f(t'_1, \dots, t'_k).$$
-/
def TreeCongruence (E : Setoid (Tree Sigma rho)) : Prop :=
  ∀ (a : Sigma) (d : Nat) (hd : d ≤ rho) (c c' : Fin d → Tree Sigma rho),
    (∀ i, E.r (c i) (c' i)) →
      E.r (.node a d hd c) (.node a d hd c')

/-- Definition 2: First Member Oracle
  Given a tree $t\in L(\mathcal T)$, there is an oracle $\mathcal O_M(t, \mathcal T)$ that runs in
  time $\mathcal T_M$ and decides if $\nexists t'\in L(\mathcal T)$ such that $t'\sim t$ and
  $t'\prec t$. $\prec$ is a total ordering on trees such that, for all $f\in\Sigma$, child subtrees
  $t'_i, t_i \in T_\Sigma$ and $1\leq i\leq k\leq\rho$,
    $$\quad t'_i\prec t_i\implies f(t_1,\dots,t'_i,\dots,t_k)\prec f(t_1,\dots,t_i,\dots,t_k).$$
-/
def IsFirstMember (A : TreeAutomaton Sigma Q rho) (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho) (q : Q) (t : Tree Sigma rho) : Prop :=
  A.Accepts q t ∧ ∀ u, A.Accepts q u → E.r u t → ¬ O.lt u t
attribute [implicit_reducible] IsFirstMember
/-- Correctness contract for the first-member oracle on accepted inputs.
    This structure does not assert or formalize a running-time bound. -/
structure FirstMemberOracle (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho) where
  test : Q → Tree Sigma rho → Bool
  correct : ∀ q t, A.Accepts q t →
    (test q t = true ↔ IsFirstMember A E O q t)

theorem firstMember_unique (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    {q : Q} {t u : Tree Sigma rho}
    (ht : IsFirstMember A E O q t) (hu : IsFirstMember A E O q u)
    (heq : E.r t u) : t = u := by
  rcases O.trichotomy t u with hlt | he | hgt
  · exact False.elim (hu.2 t ht.1 heq hlt)
  · exact he
  · exact False.elim (ht.2 u hu.1 (E.iseqv.symm heq) hgt)

/-- The replacement argument used in the proof of Lemma 5.6:
    children of a selected first member are first members at the states
    of its selected accepting transition. -/
theorem firstMember_child (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (hcongr : TreeCongruence E)
    {q : Q} {a : Sigma} {d : Nat} {hd : d ≤ rho}
    {c : Fin d → Tree Sigma rho} {states : Fin d → Q}
    (ht : A.transition a states q)
    (hc : ∀ i, A.Accepts (states i) (c i))
    (hfirst : IsFirstMember A E O q (.node a d hd c)) (i : Fin d) :
    IsFirstMember A E O (states i) (c i) := by
  refine ⟨hc i, ?_⟩
  intro u hu heq hlt
  have hacc : ∀ j, A.Accepts (states j) (Function.update c i u j) := by
    intro j
    by_cases hij : j = i
    · subst j
      simpa using hu
    · simpa [Function.update, hij] using hc j
  have heqChildren : ∀ j, E.r (Function.update c i u j) (c j) := by
    intro j
    by_cases hij : j = i
    · subst j
      simpa using heq
    -- · simpa [Function.update, hij] using E.iseqv.refl (c j)
    · simp [Function.update, hij]
  exact hfirst.2 (.node a d hd (Function.update c i u))
    (TreeAutomaton.Accepts.node ht hacc)
    (hcongr a d hd _ _ heqChildren)
    (O.replace_child a d hd c i u hlt)

/-- Ordered tree contexts whose marked leaves identify disjoint replacement sites. -/
inductive TreeContext (Sigma : Type u) (rho k : Nat) : Type u where
  | hole (i : Fin k)
  | node (a : Sigma) (d : Nat) (hd : d ≤ rho)
      (children : Fin d → TreeContext Sigma rho k)

namespace TreeContext

def plug {k : Nat} (c : TreeContext Sigma rho k)
    (trees : Fin k → Tree Sigma rho) : Tree Sigma rho :=
  match c with
  | .hole i => trees i
  | .node a d hd children =>
      .node a d hd (fun i => plug (children i) trees)
termination_by structural c

def holeCount {k : Nat} (i : Fin k)
    (c : TreeContext Sigma rho k) : Nat :=
  match c with
  | .hole j => if i = j then 1 else 0
  | .node _ d _ children =>
      ∑ j : Fin d, holeCount i (children j)
termination_by structural c

def UsesEachHoleOnce {k : Nat}
    (c : TreeContext Sigma rho k) : Prop :=
  ∀ i, holeCount i c = 1

end TreeContext

noncomputable def classCount
    (E : Setoid (Tree Sigma rho))
    (trees : Finset (Tree Sigma rho)) : Nat := by
  classical
  exact (trees.image (fun t => Quotient.mk E t)).card

noncomputable def substitutionOutputs {k : Nat}
    (Y : Finset (Tree Sigma rho))
    (X : Fin k → Finset (Tree Sigma rho))
    (contexts : Tree Sigma rho → TreeContext Sigma rho k) :
    Finset (Tree Sigma rho) := by
  classical
  exact Y.biUnion (fun y =>
    (Fintype.piFinset X).image (fun x => (contexts y).plug x))

/-- Definition 3: Product-Growth Bound
  Fix $0\leq k \leq n$ positive sizes $n_1, \dots, n_k$ such that $\sum_i n_i \leq n$, equivalence
  classes $g_1, \dots, g_k$, $X_i' \subseteq T_\Sigma^{n_i}$ and $Y' \subseteq T_\Sigma^{n}$.
  Each $y\in Y'$ contains $k$ disjoint subtrees $y_i$ that are marked, such that $|y_i|=n_i$ and
  $y_i \in g_i$.
  Define the transformation $y\langle x_1, \dots, x_k\rangle$ by replacing each $y_i$ by $x_i$.

  Let $Z'=\{y\langle x_1, \dots, x_k\rangle \mid y\in Y', x_i\in X_i'\}$ and define
  $X_i = X'_i/{\sim}, Y=Y'/{\sim}, Z=Z'/{\sim}$. Require that
    $$|Y| \prod_{i=1}^k |X_i| \leq A(n) B(n)^k |Z|,$$
  where $A(n), B(n)\geq 1, \forall n\in \mathbb N$.
-/
def ProductGrowthBound
    (E : Setoid (Tree Sigma rho)) (A B : Nat → ℝ) : Prop :=
  (∀ n, 1 ≤ A n) ∧ (∀ n, 1 ≤ B n) ∧
  ∀ (n k : Nat) (sizes : Fin k → Nat)
    (classes : Fin k → TreeClass E)
    (X : Fin k → Finset (Tree Sigma rho))
    (Y : Finset (Tree Sigma rho))
    (contexts : Tree Sigma rho → TreeContext Sigma rho k)
    (originals : Tree Sigma rho → Fin k → Tree Sigma rho),
    k ≤ n →
    (∀ i, 0 < sizes i) →
    (∑ i, sizes i) ≤ n →
    (∀ i, ∀ x ∈ X i, x.size = sizes i) →
    (∀ y ∈ Y, y.size = n) →
    (∀ y ∈ Y, (contexts y).UsesEachHoleOnce) →
    (∀ y ∈ Y, (contexts y).plug (originals y) = y) →
    (∀ y ∈ Y, ∀ i, (originals y i).size = sizes i) →
    (∀ y ∈ Y, ∀ i,
      Quotient.mk E (originals y i) = classes i) →
    (classCount E Y : ℝ) * (∏ i, (classCount E (X i) : ℝ)) ≤
      A n * B n ^ k *
        (classCount E (substitutionOutputs Y X contexts) : ℝ)


namespace TreeAlgorithm

open MeasureTheory
open scoped BigOperators

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- One incoming transition, with destination supplied separately. -/
structure IncomingTransition
    (Sigma : Type u) (Q : Type v) (rho : Nat) where
  label : Sigma
  arity : Nat
  arity_le : arity ≤ rho
  children : Fin arity → Q

/-- The supplied, productive, size/position-unrolled automaton. -/
structure Specification
    (Sigma : Type u) (Q : Type v) (rho : Nat) where
  automaton : TreeAutomaton Sigma Q rho
  equivalence : Setoid (Tree Sigma rho)
  treeOrder : TreeOrder Sigma rho
  oracle : FirstMemberOracle automaton equivalence treeOrder

  incoming : Q → List (IncomingTransition Sigma Q rho)

  incoming_sound :
    ∀ q τ, τ ∈ incoming q →
      automaton.transition τ.label τ.children q

  incoming_complete :
    ∀ q τ,
      automaton.transition τ.label τ.children q →
      τ ∈ incoming q

  size : Q → Nat
  size_pos : ∀ q, 0 < size q

  accepts_size :
    ∀ q t, automaton.Accepts q t → t.size = size q

  child_size_lt :
    ∀ q τ, τ ∈ incoming q →
      ∀ i, size (τ.children i) < size q

  schedule : List Q
  schedule_nodup : schedule.Nodup
  schedule_complete : ∀ q, q ∈ schedule

  schedule_ordered :
    schedule.Pairwise (fun p q => size p ≤ size q)

  final : Q

  productive : ∀ q, ∃ t, automaton.Accepts q t

  position : Q → Nat
  final_position : position final = 0
  interval_fits : ∀ q, position q + size q ≤ size final

  child_after :
    ∀ q τ, τ ∈ incoming q → ∀ i,
      position q < position (τ.children i)

  child_within :
    ∀ q τ, τ ∈ incoming q → ∀ i,
      position (τ.children i) + size (τ.children i) ≤
        position q + size q

  siblings_separated :
    ∀ q τ, τ ∈ incoming q → ∀ i j, i ≠ j →
      position (τ.children i) + size (τ.children i) ≤
          position (τ.children j) ∨
      position (τ.children j) + size (τ.children j) ≤
          position (τ.children i)

structure Parameters where
  epsilon : ℝ
  beta : Nat
  gamma : Nat
  runs : Nat
  kappa : Nat
  budget : Nat

def Parameters.alpha (P : Parameters) : Nat :=
  P.beta * P.gamma

/-- Repaired parameters, including the number of good histories. -/
noncomputable def standardParameters
    (n stateCount sigmaCount maxArity : Nat)
    (A B epsilon delta : ℝ) : Parameters :=
  let epsilon := min epsilon (1 / 2)
  let U := (sigmaCount * (maxArity + 1)) ^ n
  let histories := (9 * U) ^ stateCount
  let beta :=
    Nat.ceil (16 * (1 + Real.exp 1 * A) / epsilon ^ 2)
  let gamma :=
      Nat.ceil (4 * (n : ℝ) * (stateCount : ℝ) *
        Real.log (16 * (stateCount : ℝ) * (sigmaCount : ℝ) *
          ((maxArity : ℝ) + 1))) 
  let alpha := beta * gamma
  let kappa :=
    Nat.ceil (2 * (n : ℝ) * A * B ^ 2)
  let runs :=
    Nat.ceil (8 * Real.log delta⁻¹)
  let budget :=
    Nat.ceil
      (16 * (alpha : ℝ) * (kappa : ℝ) *
        (1 - epsilon)⁻¹ * (stateCount : ℝ))
  {
    epsilon := epsilon
    beta := beta
    gamma := gamma
    runs := runs
    kappa := kappa
    budget := budget
  }

/-- The upper middle order statistic; zero for an empty family. -/
noncomputable def medianOf {n : Nat}
    (values : Fin n → ℝ) : ℝ :=
  if h : 0 < n then
    values
      (Tuple.sort values
        ⟨n / 2, Nat.div_lt_self h one_lt_two⟩)
  else
    0

/-- Least positive multiple of a not below x, for a > 0. -/
noncomputable def nextMultiple (a x : ℝ) : ℝ :=
  a * (max 1 (Nat.ceil (x / a)) : Nat)

/-- Round upward to an integer or an endpoint (1 ± epsilon)k. -/
noncomputable def roundUp (epsilon x : ℝ) : ℝ :=
  min (nextMultiple 1 x)
    (min
      (nextMultiple (1 - epsilon) x)
      (nextMultiple (1 + epsilon) x))

/-- Algorithm 6 stores the estimate separately from its sampling scale. -/
structure Entry (Sigma : Type u) (rho : Nat) where
  N : ℝ
  R : ℝ
  S : Nat → Finset (Tree Sigma rho)

abbrev Environment
    (Sigma : Type u) (Q : Type v) (rho : Nat) :=
  Q → Entry Sigma rho

def emptyEntry : Entry Sigma rho where
  N := 0
  R := 1
  S := fun _ => ∅

def initialEnvironment : Environment Sigma Q rho :=
  fun _ => emptyEntry

/--
A normalization draw includes the incoming transition's position.

For a fixed transition, its root label and ordered child tuple determine
the candidate tree, so indexing by the candidate identifies the tuple.
-/
inductive Draw
    (Sigma : Type u) (Q : Type v) (rho : Nat) where
  | normalization
      (r : Nat) (q : Q) (transitionIndex : Nat)
      (t : Tree Sigma rho)
  | final
      (r : Nat) (q : Q)
      (t : Tree Sigma rho)

abbrev Outcome
    (Sigma : Type u) (Q : Type v) (rho : Nat) :=
  Draw Sigma Q rho → ℝ

/-- A separate outcome for each independent outer run. -/
abbrev RunOutcomes
    (Sigma : Type u) (Q : Type v) (rho : Nat) :=
  Nat → Outcome Sigma Q rho

noncomputable def uniformCoin : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance uniformCoin_isProbability :
    IsProbabilityMeasure uniformCoin where
  measure_univ := by
    rw [uniformCoin,
      Measure.restrict_apply' measurableSet_Icc,
      Set.univ_inter,
      Real.volume_Icc]
    simp

noncomputable def law :
    Measure (Outcome Sigma Q rho) :=
  Measure.infinitePi
    (fun _ : Draw Sigma Q rho => uniformCoin)

instance law_isProbability :
    IsProbabilityMeasure
      (law : Measure (Outcome Sigma Q rho)) := by
  unfold law
  infer_instance

noncomputable def runsLaw :
    Measure (RunOutcomes Sigma Q rho) :=
  Measure.infinitePi
    (fun _ : Nat =>
      (law : Measure (Outcome Sigma Q rho)))

instance runsLaw_isProbability :
    IsProbabilityMeasure
      (runsLaw : Measure (RunOutcomes Sigma Q rho)) := by
  unfold runsLaw
  infer_instance
/-! Algorithm 7: transition-dependent candidate generation and reduction. -/

/-- Product of predecessor scales for this particular transition. -/
noncomputable def transitionScale
    (env : Environment Sigma Q rho)
    (τ : IncomingTransition Sigma Q rho) : ℝ :=
  ∏ i : Fin τ.arity, (env (τ.children i)).R

/-- All candidate trees formed through this transition. -/
noncomputable def candidates
    (env : Environment Sigma Q rho)
    (r : Nat)
    (τ : IncomingTransition Sigma Q rho) :
    Finset (Tree Sigma rho) := by
  classical
  exact
    (Fintype.piFinset
      (fun i : Fin τ.arity => (env (τ.children i)).S r)).image
      (fun c => Tree.node τ.label τ.arity τ.arity_le c)

/-- Exact tree membership through a specified incoming transition. -/
def acceptsVia
    (M : Specification Sigma Q rho)
    (τ : IncomingTransition Sigma Q rho)
    (t : Tree Sigma rho) : Prop :=
  ∃ c : Fin τ.arity → Tree Sigma rho,
    (∀ i, M.automaton.Accepts (τ.children i) (c i)) ∧
      Tree.node τ.label τ.arity τ.arity_le c = t

/--
The earlier-transition test in Algorithm 7.

Because the automaton is unrolled, descendant runs cannot return to q.
Thus the test examines the possible root transitions before index i.
-/
def earlierAccepts
    (M : Specification Sigma Q rho)
    (q : Q)
    (i : Nat)
    (t : Tree Sigma rho) : Prop :=
  ∃ τ ∈ (M.incoming q).take i, acceptsVia M τ t

/-- max(1, max over incoming transitions of the child-scale product). -/
noncomputable def normalizer
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) : ℝ :=
  ((M.incoming q).map
    (fun τ => transitionScale env τ)).foldr max 1

/-- Algorithm 7. -/
noncomputable def union
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho)
    (q : Q)
    (r : Nat)
    (m : ℝ) :
    Finset (Tree Sigma rho) := by
  classical
  exact
    ((M.incoming q).mapIdx (fun i τ =>
      ((candidates env r τ).filter
        (fun t =>
          ω (Draw.normalization r q i t) <
            transitionScale env τ / m)).filter
        (fun t =>
          M.oracle.test q t = true ∧
            ¬ earlierAccepts M q i t))).foldr (· ∪ ·) ∅

/-! Algorithm 6: estimate and then normalize the final samples. -/

noncomputable def blockMean
    (P : Parameters)
    (hats : Nat → Finset (Tree Sigma rho))
    (b : Fin P.gamma) : ℝ :=
  (∑ j ∈ Finset.range P.beta,
    ((hats (P.beta * b.val + j)).card : ℝ)) /
      (P.beta : ℝ)

noncomputable def medianOfMeans
    (P : Parameters)
    (hats : Nat → Finset (Tree Sigma rho)) : ℝ :=
  medianOf (blockMean P hats)

/-- Algorithm 6, with all scales computed from the current environment. -/
noncomputable def estimateAndSample
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    Entry Sigma rho := by
  classical
  exact
    let m := normalizer M env q
    let hats := fun r => union M env ω q r m
    let N :=
      roundUp P.epsilon (m * medianOfMeans P hats)
    let R := max m (N / (P.kappa : ℝ))
    {
      N := N
      R := R
      S := fun r =>
        (hats r).filter
          (fun t => ω (Draw.final r q t) < m / R)
    }

/-- One ordinary, non-aborting execution. -/
noncomputable def uncappedEnvironment
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho) :
    Environment Sigma Q rho := by
  classical
  exact
    M.schedule.foldl
      (fun env q =>
        Function.update env q
          (estimateAndSample M P ω env q))
      initialEnvironment

noncomputable def uncappedEstimate
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho) : ℝ :=
  (uncappedEnvironment M P ω M.final).N

/-! Algorithm 5: sample-budget check and independent-run median. -/

structure RunState
    (Sigma : Type u) (Q : Type v) (rho : Nat) where
  env : Environment Sigma Q rho
  numberSamples : Nat
  aborted : Bool

def initialRunState : RunState Sigma Q rho where
  env := initialEnvironment
  numberSamples := 0
  aborted := false

noncomputable def processState
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (acc : RunState Sigma Q rho)
    (q : Q) :
    RunState Sigma Q rho := by
  classical
  exact
    if acc.aborted then
      acc
    else
      let entry := estimateAndSample M P ω acc.env q
      let total :=
        acc.numberSamples +
          ∑ r ∈ Finset.range P.alpha, (entry.S r).card
      {
        env := Function.update acc.env q entry
        numberSamples := total
        aborted := decide (P.budget ≤ total)
      }

noncomputable def core
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho) :
    RunState Sigma Q rho :=
  M.schedule.foldl
    (processState M P ω)
    initialRunState

noncomputable def coreEstimate
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho) : ℝ :=
  let result := core M P ω
  if result.aborted then 0 else (result.env M.final).N

/--
Algorithm 5 on the supplied unrolled automaton.

n = 0 and empty-language cases are handled before the outer median.
-/
noncomputable def main
    (M : Specification Sigma Q rho)
    (n : Nat)
    (A B epsilon delta : ℝ)
    (ω : RunOutcomes Sigma Q rho) : ℝ := by
  classical
  exact
    if n = 0 then
      0
    else if ∃ t, M.automaton.Accepts M.final t then
      let P :=
        standardParameters
          n M.schedule.length (Nat.card Sigma) rho A B epsilon delta
      medianOf
        (fun j : Fin P.runs =>
          coreEstimate M P (ω j.val))
    else
      0

/-! Derived invariants of the actual execution step. -/

private theorem foldMax_one_le (xs : List ℝ) :
    1 ≤ xs.foldr max 1 := by
  induction xs with
  | nil =>
      exact le_refl _
  | cons x xs ih =>
      exact le_trans ih (le_max_right _ _)

private theorem foldMax_ge_member (xs : List ℝ) :
    ∀ x, x ∈ xs → x ≤ xs.foldr max 1 := by
  induction xs with
  | nil =>
      intro x hx
      cases hx
  | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.mp hx with hxy | hx
      · subst x
        exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)

theorem one_le_normalizer
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    1 ≤ normalizer M env q := by
  exact foldMax_one_le _

theorem normalizer_pos
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    0 < normalizer M env q :=
  lt_of_lt_of_le zero_lt_one
    (one_le_normalizer M env q)

theorem transitionScale_le_normalizer
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q)
    (τ : IncomingTransition Sigma Q rho)
    (hτ : τ ∈ M.incoming q) :
    transitionScale env τ ≤ normalizer M env q := by
  apply foldMax_ge_member
  exact List.mem_map.mpr ⟨τ, hτ, rfl⟩

theorem normalization_ratio_bounds
    (M : Specification Sigma Q rho)
    (env : Environment Sigma Q rho)
    (hR : ∀ q, 0 ≤ (env q).R)
    (q : Q)
    (τ : IncomingTransition Sigma Q rho)
    (hτ : τ ∈ M.incoming q) :
    0 ≤ transitionScale env τ / normalizer M env q ∧
      transitionScale env τ / normalizer M env q ≤ 1 := by
  have hm := normalizer_pos M env q
  have hprod : 0 ≤ transitionScale env τ := by
    apply Finset.prod_nonneg
    intro i hi
    exact hR _
  constructor
  · exact div_nonneg hprod hm.le
  · apply (div_le_iff₀ hm).2
    simpa only [one_mul] using
      transitionScale_le_normalizer M env q τ hτ

theorem estimateAndSample_scale
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    (estimateAndSample M P ω env q).R =
      max (normalizer M env q)
        ((estimateAndSample M P ω env q).N /
          (P.kappa : ℝ)) := by
  rfl

theorem normalizer_le_scale
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    normalizer M env q ≤
      (estimateAndSample M P ω env q).R := by
  rw [estimateAndSample_scale]
  exact le_max_left _ _

theorem one_le_scale
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    1 ≤ (estimateAndSample M P ω env q).R :=
  le_trans
    (one_le_normalizer M env q)
    (normalizer_le_scale M P ω env q)

theorem final_ratio_bounds
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    0 ≤ normalizer M env q /
        (estimateAndSample M P ω env q).R ∧
      normalizer M env q /
        (estimateAndSample M P ω env q).R ≤ 1 := by
  have hm := normalizer_pos M env q
  have hR :
      0 < (estimateAndSample M P ω env q).R :=
    lt_of_lt_of_le zero_lt_one
      (one_le_scale M P ω env q)
  constructor
  · exact div_nonneg hm.le hR.le
  · apply (div_le_iff₀ hR).2
    simpa only [one_mul] using
      normalizer_le_scale M P ω env q

theorem estimate_div_kappa_le_scale
    (M : Specification Sigma Q rho)
    (P : Parameters)
    (ω : Outcome Sigma Q rho)
    (env : Environment Sigma Q rho)
    (q : Q) :
    (estimateAndSample M P ω env q).N /
        (P.kappa : ℝ) ≤
      (estimateAndSample M P ω env q).R := by
  rw [estimateAndSample_scale]
  exact le_max_right _ _

end TreeAlgorithm

/-- An accepting run, including the selected predecessor states. -/
inductive Run (A : TreeAutomaton Sigma Q rho) :
    Q → Tree Sigma rho → Type (max u v) where
  | node
      {a : Sigma} {d : Nat} {hd : d ≤ rho}
      {c : Fin d → Tree Sigma rho}
      {states : Fin d → Q} {q : Q}
      (ht : A.transition a states q)
      (children : ∀ i, Run A (states i) (c i)) :
      Run A q (.node a d hd c)

theorem Run.accepts
    {A : TreeAutomaton Sigma Q rho}
    {q : Q} {t : Tree Sigma rho}
    (path : Run A q t) :
    A.Accepts q t := by
  induction path with
  | node ht children ih =>
      exact TreeAutomaton.Accepts.node ht ih

/-- A tree together with an accepting run at q. -/
abbrev RunAt (A : TreeAutomaton Sigma Q rho) (q : Q) :=
  (t : Tree Sigma rho) × Run A q t

/-- The fixed order of incoming transitions, restricted to a label and arity. -/
structure TransitionEnumeration
    (A : TreeAutomaton Sigma Q rho) where
  incoming :
    (q : Q) → (a : Sigma) → (d : Nat) → List (Fin d → Q)
  complete :
    ∀ (q : Q) (a : Sigma) (d : Nat) (states : Fin d → Q),
      A.transition a states q →
      states ∈ incoming q a d

/-- The first transition accepting the given children. -/
noncomputable def firstTransition
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    (q : Q) (a : Sigma) {d : Nat}
    (c : Fin d → Tree Sigma rho) :
    Option (Fin d → Q) := by
  classical
  exact (D.incoming q a d).find? (fun states =>
    decide (
      A.transition a states q ∧
      ∀ i, A.Accepts (states i) (c i)
    ))

theorem firstTransition_exists
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat} {hd : d ≤ rho}
    {c : Fin d → Tree Sigma rho}
    (h : A.Accepts q (.node a d hd c)) :
    ∃ states, firstTransition A D q a c = some states := by
  classical
  obtain ⟨states, ht, hc⟩ :=
    (TreeAutomaton.accepts_node_iff A q a d hd c).mp h
  cases hselected : firstTransition A D q a c with
  | none =>
      unfold firstTransition at hselected
      have hfalse :=
        (List.find?_eq_none.mp hselected)
          states (D.complete q a d states ht)
      exact False.elim (hfalse (by simpa using And.intro ht hc))
  | some selected =>
      exact ⟨selected, rfl⟩

theorem firstTransition_sound
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat}
    {c : Fin d → Tree Sigma rho}
    {states : Fin d → Q}
    (h : firstTransition A D q a c = some states) :
    A.transition a states q ∧
      ∀ i, A.Accepts (states i) (c i) := by
  classical
  unfold firstTransition at h
  exact of_decide_eq_true
    (List.find?_eq_some_iff_append.mp h).1

theorem firstTransition_unique
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat}
    {c : Fin d → Tree Sigma rho}
    {states states' : Fin d → Q}
    (h : firstTransition A D q a c = some states)
    (h' : firstTransition A D q a c = some states') :
    states = states' := by
  exact Option.some.inj (h.symm.trans h')

/-- Extract the predecessor states selected by firstTransition. -/
noncomputable def selectedStates
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat} {hd : d ≤ rho}
    {c : Fin d → Tree Sigma rho}
    (h : A.Accepts q (.node a d hd c)) :
    Fin d → Q :=
  Classical.choose (firstTransition_exists A D h)

theorem selectedStates_spec
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat} {hd : d ≤ rho}
    {c : Fin d → Tree Sigma rho}
    (h : A.Accepts q (.node a d hd c)) :
    firstTransition A D q a c =
      some (selectedStates A D h) :=
  Classical.choose_spec (firstTransition_exists A D h)

theorem selectedStates_accepts
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    {q : Q} {a : Sigma} {d : Nat} {hd : d ≤ rho}
    {c : Fin d → Tree Sigma rho}
    (h : A.Accepts q (.node a d hd c)) :
    A.transition a (selectedStates A D h) q ∧
      ∀ i, A.Accepts (selectedStates A D h i) (c i) :=
  firstTransition_sound A D (selectedStates_spec A D h)

/-- Select an accepting run of a fixed tree using the transition order. -/
noncomputable def canonicalRun
    (A : TreeAutomaton Sigma Q rho)
    (D : TransitionEnumeration A)
    (t : Tree Sigma rho) (q : Q)
    (h : A.Accepts q t) : Run A q t :=
  match t with
  | .node _ _ _ c =>
      let states := selectedStates A D h
      let hs := selectedStates_accepts A D h
      Run.node hs.1
        (fun i => canonicalRun A D (c i) (states i) (hs.2 i))
termination_by structural t

/-- Existence of a least accepted representative in each accepted class. -/
def FirstMembersExist
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho) : Prop :=
  ∀ q t, A.Accepts q t →
    ∃ u, E.r u t ∧ IsFirstMember A E O q u

/-- A canonical path selects a first member and its ordered accepting run. -/
inductive CanonicalPath
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A) :
    (q : Q) → Tree Sigma rho → RunAt A q → Prop where
  | step
      {q : Q} {t : Tree Sigma rho}
      {a : Sigma} {d : Nat} {hd : d ≤ rho}
      {c out : Fin d → Tree Sigma rho}
      {states : Fin d → Q}
      (ht : A.transition a states q)
      (hc : ∀ i, A.Accepts (states i) (c i))
      (children : ∀ i, Run A (states i) (out i))
      (heq : E.r (.node a d hd c) t)
      (hfirst : IsFirstMember A E O q (.node a d hd c))
      (hselected :
        firstTransition A D q a c = some states)
      (hrec :
        ∀ i, CanonicalPath A E O D
          (states i) (c i) ⟨out i, children i⟩) :
      CanonicalPath A E O D q t
        ⟨.node a d hd out, Run.node ht children⟩

/-- Recursive reconstruction preserves the class and its first member. -/
theorem canonicalPath_output
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    {q : Q} {t : Tree Sigma rho}
    {path : RunAt A q}
    (hpath : CanonicalPath A E O D q t path) :
    E.r path.1 t ∧ IsFirstMember A E O q path.1 := by
  induction hpath with
  | @step q t a d hd c out states
      ht hc children heq hfirst hselected hrec ih =>
      have hout : out = c := by
        funext i
        exact firstMember_unique A E O
          (ih i).2
          (firstMember_child A E O hcongr ht hc hfirst i)
          (ih i).1
      constructor
      · change E.r (.node a d hd out) t
        exact E.iseqv.trans
          (hcongr a d hd out c (fun i => (ih i).1))
          heq
      · change IsFirstMember A E O q (.node a d hd out)
        rw [hout]
        exact hfirst

/-- The output selected by CanonicalPath. -/
noncomputable def canonicalPath
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (firstExists : FirstMembersExist A E O)
    (q : Q) (t : Tree Sigma rho)
    (ht : A.Accepts q t) :
    RunAt A q :=
  let u := Classical.choose (firstExists q t ht)
  let hu := Classical.choose_spec (firstExists q t ht)
  ⟨u, canonicalRun A D u q hu.2.1⟩

/-- Equivalent inputs select the same canonical paths. -/
theorem CPsamepath
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    {q : Q} {t t' : Tree Sigma rho}
    {path : RunAt A q}
    (heq : E.r t t') :
    CanonicalPath A E O D q t path ↔
      CanonicalPath A E O D q t' path := by
  constructor
  · intro hpath
    cases hpath with
    | step ht hc children hut hfirst hselected hrec =>
        exact CanonicalPath.step
          ht hc children
          (E.iseqv.trans hut heq)
          hfirst hselected hrec
  · intro hpath
    cases hpath with
    | step ht hc children hut' hfirst hselected hrec =>
        exact CanonicalPath.step
          ht hc children
          (E.iseqv.trans hut' (E.iseqv.symm heq))
          hfirst hselected hrec

theorem canonicalRun_valid
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    (t : Tree Sigma rho) (q : Q)
    (hfirst : IsFirstMember A E O q t) :
    CanonicalPath A E O D q t
      ⟨t, canonicalRun A D t q hfirst.1⟩ := by
  induction t generalizing q with
  | node a d hd c ih =>
      let states := selectedStates A D hfirst.1
      have hs := selectedStates_accepts A D hfirst.1
      change CanonicalPath A E O D q (.node a d hd c)
        ⟨.node a d hd c,
          Run.node hs.1
            (fun i =>
              canonicalRun A D (c i) (states i) (hs.2 i))⟩
      exact CanonicalPath.step
        hs.1
        hs.2
        (fun i =>
          canonicalRun A D (c i) (states i) (hs.2 i))
        (E.iseqv.refl _)
        hfirst
        (selectedStates_spec A D hfirst.1)
        (fun i =>
          ih i (states i)
            (firstMember_child A E O hcongr
              hs.1 hs.2 hfirst i))

theorem canonicalPath_of_first
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    {q : Q} {t : Tree Sigma rho}
    {path : RunAt A q}
    (hpath : CanonicalPath A E O D q t path) :
    ∀ hinput : IsFirstMember A E O q t,
      path = ⟨t, canonicalRun A D t q hinput.1⟩ := by
  induction hpath with
  | @step q t a d hd c out states
      ht hc children heq hfirst hselected hrec ih =>
      intro hinput
      have htree : (.node a d hd c : Tree Sigma rho) = t :=
        firstMember_unique A E O hfirst hinput heq
      subst t
      have hout : out = c := by
        funext i
        have hi :=
          ih i (firstMember_child A E O hcongr ht hc hfirst i)
        exact congrArg
          (fun p : RunAt A (states i) => p.1) hi
      subst out
      have hchildren :
          children =
            (fun i =>
              canonicalRun A D (c i) (states i) (hc i)) := by
        funext i
        have hi :=
          ih i (firstMember_child A E O hcongr ht hc hfirst i)
        exact eq_of_heq (_root_.Sigma.mk.inj hi).2
      have hs :
          selectedStates A D hinput.1 = states :=
        firstTransition_unique A D
          (selectedStates_spec A D hinput.1)
          hselected
      subst states
      rw [hchildren]
      rfl

theorem CP1
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    (firstExists :
      ∀ q t, A.Accepts q t →
        ∃ u, E.r u t ∧ IsFirstMember A E O q u)
    {q : Q} {t : Tree Sigma rho}
    (ht : A.Accepts q t) :
    ∃! path : RunAt A q,
      CanonicalPath A E O D q t path := by
  obtain ⟨u, hut, hu⟩ := firstExists q t ht
  refine ⟨⟨u, canonicalRun A D u q hu.1⟩, ?_, ?_⟩
  · exact (CPsamepath A E O D hut).mp
      (canonicalRun_valid A E O D hcongr u q hu)
  · intro path hpath
    have hpath_u : CanonicalPath A E O D q u path :=
      (CPsamepath A E O D (E.iseqv.symm hut)).mp hpath
    exact canonicalPath_of_first A E O D hcongr hpath_u hu

/-- CPuw: the tree reconstructed from the path belongs to the input class. -/
theorem CPuw
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    {q : Q} {t : Tree Sigma rho}
    {path : RunAt A q}
    (hpath : CanonicalPath A E O D q t path) :
    E.r path.1 t :=
  (canonicalPath_output A E O D hcongr hpath).1

/-- CPmin: the reconstructed tree is a first member at q. -/
theorem CPmin
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho))
    (O : TreeOrder Sigma rho)
    (D : TransitionEnumeration A)
    (hcongr : TreeCongruence E)
    {q : Q} {t : Tree Sigma rho}
    {path : RunAt A q}
    (hpath : CanonicalPath A E O D q t path) :
    IsFirstMember A E O q path.1 :=
  (canonicalPath_output A E O D hcongr hpath).2


-- dependent states
namespace TreeProcess
variable {I : Type u} [DecidableEq I] {rho : Nat}

omit [DecidableEq I] in
theorem coinLaw_real_true
    (K : Kernel I) (d : Draw I) :
    (coinLaw K d).real {true} =
      (coinProbability K d : ℝ) := by
  unfold coinLaw
  exact
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
      (x := true)
      (y := false)
      (s := ({true} : Set Bool))
      (coinProbability K d)
      (measurableSet_singleton true)
      (by simp)
      (by simp)

omit [DecidableEq I] in
theorem event_eq_pi (s : Finset (Draw I)) :
    event s =
      (s : Set (Draw I)).pi (fun _ => ({true} : Set Bool)) := by
  ext ω
  simp [event, Set.mem_pi]

omit [DecidableEq I] in
theorem probability_event
    (K : Kernel I)
    (s : Finset (Draw I)) :
    (law K).real (event s) = weight K s := by
  have hm :
      law K (event s) =
        ∏ d ∈ s, coinLaw K d {true} := by
    rw [event_eq_pi]
    unfold law
    exact Measure.infinitePi_pi
      (fun d : Draw I => coinLaw K d)
      (fun _ _ => measurableSet_singleton true)
  change (law K (event s)).toReal =
    ∏ d ∈ s, (coinProbability K d : ℝ)
  rw [hm]
  simp only [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro d hd
  exact coinLaw_real_true K d

theorem event_inter
    (s t : Finset (Draw I)) :
    event s ∩ event t = event (s ∪ t) := by
  ext ω
  change
    ((∀ d ∈ s, ω d = true) ∧
      (∀ d ∈ t, ω d = true)) ↔
    ∀ d ∈ s ∪ t, ω d = true
  constructor
  · rintro ⟨hs, ht⟩ d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · exact hs d hd
    · exact ht d hd
  · intro h
    exact
      ⟨fun d hd => h d (Finset.mem_union_left t hd),
       fun d hd => h d (Finset.mem_union_right s hd)⟩

/-! Elementary product bounds. -/

omit [DecidableEq I] in
theorem weight_nonneg
    (K : Kernel I)
    (s : Finset (Draw I)) :
    0 ≤ weight K s := by
  apply Finset.prod_nonneg
  intro d hd
  exact (coinProbability K d).property.1

omit [DecidableEq I] in
theorem weight_le_one
    (K : Kernel I)
    (s : Finset (Draw I)) :
    weight K s ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [weight]
  | @insert d s hd ih =>
      change
        (∏ e ∈ insert d s, (coinProbability K e : ℝ)) ≤ 1
      rw [Finset.prod_insert hd]
      calc
        (coinProbability K d : ℝ) *
            (∏ e ∈ s, (coinProbability K e : ℝ))
            ≤ 1 * (∏ e ∈ s, (coinProbability K e : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (coinProbability K d).property.2
            (weight_nonneg K s)
        _ ≤ 1 := by simpa only [weight, one_mul] using ih

omit [DecidableEq I] in
theorem weight_antitone
    (K : Kernel I)
    {s t : Finset (Draw I)}
    (hst : s ⊆ t) :
    weight K t ≤ weight K s := by
  classical
  have hsplit :
      weight K (t \ s) * weight K s = weight K t := by
    unfold weight
    exact Finset.prod_sdiff hst
  calc
    weight K t = weight K (t \ s) * weight K s :=
      hsplit.symm
    _ ≤ 1 * weight K s :=
      mul_le_mul_of_nonneg_right
        (weight_le_one K (t \ s))
        (weight_nonneg K s)
    _ = weight K s := one_mul _

theorem weight_union
    (K : Kernel I)
    {s t : Finset (Draw I)}
    (hst : Disjoint s t) :
    weight K (s ∪ t) = weight K s * weight K t := by
  unfold weight
  exact Finset.prod_union hst

theorem weight_union_inter
    (K : Kernel I)
    (s t : Finset (Draw I)) :
    weight K (s ∪ t) * weight K (s ∩ t) =
      weight K s * weight K t := by
  unfold weight
  exact Finset.prod_union_inter

/-! Local normalization identities. -/

theorem local_balance
    (K : Kernel I) (x : I) :
    weight K (localCoins x) * K.R x = K.childMass x := by
  unfold weight
  rw [localCoins, Finset.prod_insert (by simp),
    Finset.prod_singleton]
  change
    ((K.childMass x / K.m x) * (K.m x / K.R x)) *
      K.R x = K.childMass x
  field_simp [
    ne_of_gt (K.m_pos x),
    ne_of_gt (K.R_pos x)]

omit [DecidableEq I] in
theorem norm_balance
    (K : Kernel I) (x : I) :
    weight K {(false, x)} * K.m x = K.childMass x := by
  unfold weight
  rw [Finset.prod_singleton]
  change (K.childMass x / K.m x) * K.m x = K.childMass x
  exact div_mul_cancel₀ _ (ne_of_gt (K.m_pos x))

/-! Telescoping along one canonical tree. -/

theorem support_balance
    (K : Kernel I) :
    ∀ t : Tree I rho,
      WellFormed K t →
      weight K (support t) * K.R (root t) = 1 := by
  intro t
  induction t with
  | node x d hd c ih =>
      intro hw
      cases hw with
      | node hc hroot hpair hmass =>
          have hpairs :
              ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
                (fun i => support (c i)) := by
            intro i hi j hj hij
            exact hpair i j hij
          have hchildren :
              weight K
                (Finset.univ.biUnion
                  (fun i : Fin d => support (c i))) =
                ∏ i : Fin d, weight K (support (c i)) := by
            unfold weight
            exact Finset.prod_biUnion hpairs
          change
            weight K
              (localCoins x ∪
                Finset.univ.biUnion
                  (fun i : Fin d => support (c i))) *
              K.R x = 1
          rw [weight_union K hroot, hchildren]
          calc
            (weight K (localCoins x) *
                ∏ i : Fin d, weight K (support (c i))) *
                K.R x
                =
                K.childMass x *
                  ∏ i : Fin d, weight K (support (c i)) := by
              rw [← local_balance K x]
              ring
            _ =
                (∏ i : Fin d, K.R (root (c i))) *
                  ∏ i : Fin d, weight K (support (c i)) := by
              rw [hmass]
            _ =
                ∏ i : Fin d,
                  weight K (support (c i)) *
                    K.R (root (c i)) := by
              rw [Finset.prod_mul_distrib]
              ring
            _ = 1 := by
              apply Finset.prod_eq_one
              intro i hi
              exact ih i (hc i)

theorem hatSupport_balance
    (K : Kernel I)
    (t : Tree I rho)
    (hw : WellFormed K t) :
    weight K (hatSupport t) * K.m (root t) = 1 := by
  cases t with
  | node x d hd c =>
      cases hw with
      | node hc hroot hpair hmass =>
          have hnorm :
              Disjoint ({(false, x)} : Finset (Draw I))
                (Finset.univ.biUnion
                  (fun i : Fin d => support (c i))) := by
            apply hroot.mono_left
            intro z hz
            have hz' : z = (false, x) :=
              Finset.mem_singleton.mp hz
            subst z
            simp [localCoins]
          have hpairs :
              ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
                (fun i => support (c i)) := by
            intro i hi j hj hij
            exact hpair i j hij
          have hchildren :
              weight K
                (Finset.univ.biUnion
                  (fun i : Fin d => support (c i))) =
                ∏ i : Fin d, weight K (support (c i)) := by
            unfold weight
            exact Finset.prod_biUnion hpairs
          change
            weight K
              ({(false, x)} ∪
                Finset.univ.biUnion
                  (fun i : Fin d => support (c i))) *
              K.m x = 1
          rw [weight_union K hnorm, hchildren]
          calc
            (weight K {(false, x)} *
                ∏ i : Fin d, weight K (support (c i))) *
                K.m x
                =
                K.childMass x *
                  ∏ i : Fin d, weight K (support (c i)) := by
              rw [← norm_balance K x]
              ring
            _ =
                (∏ i : Fin d, K.R (root (c i))) *
                  ∏ i : Fin d, weight K (support (c i)) := by
              rw [hmass]
            _ =
                ∏ i : Fin d,
                  weight K (support (c i)) *
                    K.R (root (c i)) := by
              rw [Finset.prod_mul_distrib]
              ring
            _ = 1 := by
              apply Finset.prod_eq_one
              intro i hi
              exact support_balance K (c i) (hc i)

theorem sample_probability
    (K : Kernel I)
    (t : Tree I rho)
    (hw : WellFormed K t) :
    (law K).real (sampleEvent t) =
      1 / K.R (root t) := by
  change (law K).real (event (support t)) = _
  rw [probability_event]
  exact
    (eq_div_iff (ne_of_gt (K.R_pos (root t)))).2
      (support_balance K t hw)

theorem hatSample_probability
    (K : Kernel I)
    (t : Tree I rho)
    (hw : WellFormed K t) :
    (law K).real (hatSampleEvent t) =
      1 / K.m (root t) := by
  change (law K).real (event (hatSupport t)) = _
  rw [probability_event]
  exact
    (eq_div_iff (ne_of_gt (K.m_pos (root t)))).2
      (hatSupport_balance K t hw)

/-! Telescoping over the shared-subtree frontier. -/

theorem frontier_balance
    (K : Kernel I)
    {J : Type v} [DecidableEq J]
    {s t : Finset (Draw I)}
    {D : Finset J}
    {forest : J → Tree I rho}
    (hfront : SharedFrontier K s t D forest) :
    weight K (D.biUnion (fun z => support (forest z))) *
      (∏ z ∈ D, K.R (root (forest z))) = 1 := by
  have hprod :
      weight K (D.biUnion (fun z => support (forest z))) =
        ∏ z ∈ D, weight K (support (forest z)) := by
    unfold weight
    exact Finset.prod_biUnion hfront.disjoint
  rw [hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro z hz
  exact support_balance K (forest z) (hfront.valid z hz)

/-
General event bound.

The normalization identities are supplied here as algebraic inputs.
The tree lemmas below discharge them using support_balance and
hatSupport_balance.
-/
theorem dependent_events
    (K : Kernel I)
    {J : Type v} [DecidableEq J]
    (s t : Finset (Draw I))
    (v v' : ℝ)
    (hv : 0 < v)
    (hv' : 0 < v')
    (hs : weight K s * v = 1)
    (ht : weight K t * v' = 1)
    (D : Finset J)
    (forest : J → Tree I rho)
    (hfront : SharedFrontier K s t D forest) :
    (law K).real (event s ∩ event t) ≤
      1 / (v * v') *
        ∏ z ∈ D, K.R (root (forest z)) := by
  let H : ℝ := ∏ z ∈ D, K.R (root (forest z))
  have hH : 0 < H := by
    apply Finset.prod_pos
    intro z hz
    exact K.R_pos _
  have hcover :
      weight K (D.biUnion (fun z => support (forest z))) ≤
        weight K (s ∩ t) :=
    weight_antitone K hfront.covers
  have hshared : 1 ≤ weight K (s ∩ t) * H := by
    calc
      1 =
          weight K (D.biUnion (fun z => support (forest z))) *
            H :=
        (frontier_balance K hfront).symm
      _ ≤ weight K (s ∩ t) * H :=
        mul_le_mul_of_nonneg_right hcover hH.le
  have hbound :
      weight K (s ∪ t) ≤
        (weight K s * weight K t) * H := by
    calc
      weight K (s ∪ t) = weight K (s ∪ t) * 1 :=
        (mul_one _).symm
      _ ≤ weight K (s ∪ t) * (weight K (s ∩ t) * H) :=
        mul_le_mul_of_nonneg_left
          hshared (weight_nonneg K (s ∪ t))
      _ = (weight K s * weight K t) * H := by
        rw [← mul_assoc, weight_union_inter]
  have hvs : weight K s = 1 / v :=
    (eq_div_iff (ne_of_gt hv)).2 hs
  have hvt : weight K t = 1 / v' :=
    (eq_div_iff (ne_of_gt hv')).2 ht
  calc
    (law K).real (event s ∩ event t)
        = weight K (s ∪ t) := by
          rw [event_inter, probability_event]
    _ ≤ (weight K s * weight K t) * H := hbound
    _ = 1 / (v * v') *
          ∏ z ∈ D, K.R (root (forest z)) := by
      rw [hvs, hvt]
      change ((1 / v) * (1 / v')) * H =
        (1 / (v * v')) * H
      field_simp [ne_of_gt hv, ne_of_gt hv']

/-- The final-sample tree dependence bound. -/
theorem dependent
    (K : Kernel I)
    {J : Type v} [DecidableEq J]
    (t t' : Tree I rho)
    (hw : WellFormed K t)
    (hw' : WellFormed K t')
    (D : Finset J)
    (forest : J → Tree I rho)
    (hfront :
      SharedFrontier K (support t) (support t') D forest) :
    (law K).real (sampleEvent t ∩ sampleEvent t') ≤
      1 / (K.R (root t) * K.R (root t')) *
        ∏ z ∈ D, K.R (root (forest z)) := by
  exact dependent_events K
    (support t) (support t')
    (K.R (root t)) (K.R (root t'))
    (K.R_pos _) (K.R_pos _)
    (support_balance K t hw)
    (support_balance K t' hw')
    D forest hfront

/-- The preliminary-sample tree dependence bound. -/
theorem hat_dependent
    (K : Kernel I)
    {J : Type v} [DecidableEq J]
    (t t' : Tree I rho)
    (hw : WellFormed K t)
    (hw' : WellFormed K t')
    (D : Finset J)
    (forest : J → Tree I rho)
    (hfront :
      SharedFrontier K (hatSupport t) (hatSupport t') D forest) :
    (law K).real (hatSampleEvent t ∩ hatSampleEvent t') ≤
      1 / (K.m (root t) * K.m (root t')) *
        ∏ z ∈ D, K.R (root (forest z)) := by
  exact dependent_events K
    (hatSupport t) (hatSupport t')
    (K.m (root t)) (K.m (root t'))
    (K.m_pos _) (K.m_pos _)
    (hatSupport_balance K t hw)
    (hatSupport_balance K t' hw')
    D forest hfront

end TreeProcess

namespace TreeProcess.Concentration

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! Parameters. -/

def treeCodeCap (sigmaCount rho n : Nat) : Nat :=
  (sigmaCount * (rho + 1)) ^ n

def historyCap (U M : Nat) : Nat :=
  (9 * U) ^ M

noncomputable def repairedBeta (eps A : ℝ) : Nat :=
  Nat.ceil (16 * (1 + Real.exp 1 * A) / eps ^ 2)

noncomputable def repairedGamma (U M : Nat) : Nat :=
  Nat.ceil
    (2 * Real.log
      (16 * (M : ℝ) * (historyCap U M : ℝ)))

theorem historyCap_pos {U M : Nat} (hU : 0 < U) :
    0 < historyCap U M := by
  unfold historyCap
  exact pow_pos (Nat.mul_pos (by decide) hU) _

theorem repairedBeta_pos {eps A : ℝ}
    (heps : 0 < eps) (hA : 0 ≤ A) :
    0 < repairedBeta eps A := by
  unfold repairedBeta
  rw [Nat.ceil_pos]
  positivity

theorem repairedBeta_mul_sq {eps A : ℝ}
    (heps : 0 < eps) :
    16 * (1 + Real.exp 1 * A) ≤
      (repairedBeta eps A : ℝ) * eps ^ 2 := by
  have h :=
    Nat.le_ceil (16 * (1 + Real.exp 1 * A) / eps ^ 2)
  exact (div_le_iff₀ (pow_pos heps 2)).mp h

theorem repairedGamma_decay {U M : Nat}
    (hU : 0 < U) (hM : 0 < M) :
    (1 / 2 : ℝ) ^ repairedGamma U M ≤
      1 / (16 * (M : ℝ) * (historyCap U M : ℝ)) := by
  let T : ℝ :=
    16 * (M : ℝ) * (historyCap U M : ℝ)
  have hMr : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hHr : (0 : ℝ) < (historyCap U M : ℝ) := by
    exact_mod_cast historyCap_pos (M := M) hU
  have hT : 0 < T := by
    dsimp [T]
    positivity
  have hlogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos
      (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    linarith
  have hceil :
      2 * Real.log T ≤ (repairedGamma U M : ℝ) := by
    change
      2 * Real.log T ≤
        (Nat.ceil (2 * Real.log T) : ℝ)
    exact Nat.le_ceil _
  have hmul :
      (repairedGamma U M : ℝ) / 2 ≤
        (repairedGamma U M : ℝ) * Real.log 2 := by
    have h :=
      mul_le_mul_of_nonneg_left hlogTwo
        (Nat.cast_nonneg (repairedGamma U M))
    nlinarith
  change
    (1 / 2 : ℝ) ^ repairedGamma U M ≤ 1 / T
  calc
    (1 / 2 : ℝ) ^ repairedGamma U M
        = (Real.exp (-Real.log 2)) ^
            repairedGamma U M := by
              rw [Real.exp_neg,
                Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
    _ = Real.exp
          ((repairedGamma U M : ℝ) * (-Real.log 2)) :=
        (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log T) := by
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = 1 / T := by
        rw [Real.exp_neg, Real.exp_log hT, one_div]


/-! Counting rounded estimates and their induced histories. -/

abbrev EstimateChoice (U : Nat) :=
  Fin 3 × Fin (3 * U)

noncomputable def choiceValue (eps : ℝ)
    {U : Nat} (c : EstimateChoice U) : ℝ :=
  let j : ℝ := (c.2.val + 1 : Nat)
  if c.1 = 0 then j
  else if c.1 = 1 then (1 - eps) * j
  else (1 + eps) * j

def IsGridValue (eps x : ℝ) : Prop :=
  ∃ j : Nat, 1 ≤ j ∧
    (x = (j : ℝ) ∨
     x = (1 - eps) * (j : ℝ) ∨
     x = (1 + eps) * (j : ℝ))

theorem gridValue_has_choice {eps x : ℝ} {U : Nat}
    (heps : 0 < eps)
    (hepsHalf : eps ≤ 1 / 2)
    (hgrid : IsGridValue eps x)
    (hupper : x ≤ (1 + eps) * (U : ℝ)) :
    ∃ c : EstimateChoice U, choiceValue eps c = x := by
  classical
  rcases hgrid with ⟨j, hj, hvalue⟩
  have hj0 : (0 : ℝ) ≤ (j : ℝ) :=
    Nat.cast_nonneg j
  have hlower : (1 / 2 : ℝ) * (j : ℝ) ≤ x := by
    rcases hvalue with rfl | rfl | rfl
    · nlinarith
    · exact mul_le_mul_of_nonneg_right
        (by linarith) hj0
    · exact mul_le_mul_of_nonneg_right
        (by linarith) hj0
  have hupper' : x ≤ (3 / 2 : ℝ) * (U : ℝ) := by
    exact hupper.trans
      (mul_le_mul_of_nonneg_right
        (by linarith : 1 + eps ≤ (3 / 2 : ℝ))
        (Nat.cast_nonneg U))
  have hjr : (j : ℝ) ≤ 3 * (U : ℝ) := by
    linarith
  have hjU : j ≤ 3 * U := by
    exact_mod_cast hjr
  let i : Fin (3 * U) :=
    ⟨j - 1, by omega⟩
  rcases hvalue with rfl | rfl | rfl
  · refine ⟨(0, i), ?_⟩
    simp [choiceValue, i, Nat.sub_add_cancel hj]
  · refine ⟨(1, i), ?_⟩
    simp [choiceValue, i, Nat.sub_add_cancel hj]
  · refine ⟨(2, i), ?_⟩
    simp [choiceValue, i, Nat.sub_add_cancel hj]

/-- `derive` computes a history from a vector of estimates. -/
noncomputable def roundedHistories
    {Q Hist : Type*} [Fintype Q]
    (eps : ℝ) (U : Nat)
    (derive : (Q → ℝ) → Hist) : Finset Hist := by
  classical
  exact
    (Finset.univ : Finset (Q → EstimateChoice U)).image
      (fun choices =>
        derive (fun q => choiceValue eps (choices q)))

theorem roundedHistories_card_le
    {Q Hist : Type*} [Fintype Q]
    (eps : ℝ) (U : Nat)
    (derive : (Q → ℝ) → Hist) :
    (roundedHistories eps U derive).card ≤
      (9 * U) ^ Fintype.card Q := by
  classical
  unfold roundedHistories
  calc
    _ ≤
        (Finset.univ :
          Finset (Q → EstimateChoice U)).card :=
      Finset.card_image_le
    _ = (9 * U) ^ Fintype.card Q := by
      simp only [Finset.card_univ, Fintype.card_fun,
        EstimateChoice, Fintype.card_prod, Fintype.card_fin]
      congr 1
      omega

theorem mem_roundedHistories
    {Q Hist : Type*} [Fintype Q]
    {eps : ℝ} {U : Nat}
    (derive : (Q → ℝ) → Hist)
    (N : Q → ℝ)
    (heps : 0 < eps)
    (hepsHalf : eps ≤ 1 / 2)
    (hgrid : ∀ q, IsGridValue eps (N q))
    (hupper : ∀ q, N q ≤ (1 + eps) * (U : ℝ)) :
    derive N ∈ roundedHistories eps U derive := by
  classical
  have hc : ∀ q, ∃ c : EstimateChoice U,
      choiceValue eps c = N q := by
    intro q
    exact gridValue_has_choice heps hepsHalf
      (hgrid q) (hupper q)
  let choices : Q → EstimateChoice U :=
    fun q => Classical.choose (hc q)
  have hchoices :
      (fun q => choiceValue eps (choices q)) = N := by
    funext q
    exact Classical.choose_spec (hc q)
  unfold roundedHistories
  apply Finset.mem_image.mpr
  refine ⟨choices, Finset.mem_univ _, ?_⟩
  rw [hchoices]


/-! Probability and median utilities. -/

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def prob (ν : Measure Ω) (E : Set Ω) : ℝ :=
  (ν E).toReal

theorem prob_mono (ν : Measure Ω) [IsProbabilityMeasure ν]
    {E F : Set Ω} (h : E ⊆ F) :
    prob ν E ≤ prob ν F :=
  ENNReal.toReal_mono
    (measure_ne_top ν F) (measure_mono h)

theorem prob_biUnion_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {I : Type*} (s : Finset I) (E : I → Set Ω) :
    prob ν (⋃ i ∈ s, E i) ≤
      ∑ i ∈ s, prob ν (E i) := by
  have hfin :
      (∑ i ∈ s, ν (E i)) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr
      (fun i _ => measure_lt_top ν (E i))).ne
  calc
    prob ν (⋃ i ∈ s, E i)
        ≤ (∑ i ∈ s, ν (E i)).toReal :=
      ENNReal.toReal_mono hfin
        (measure_biUnion_finset_le s E)
    _ = ∑ i ∈ s, prob ν (E i) :=
      ENNReal.toReal_sum
        (fun i _ => measure_ne_top ν (E i))

def IsMedian {g : Nat} (m : ℝ) (v : Fin g → ℝ) : Prop :=
  g ≤ 2 * (Finset.univ.filter (fun i => v i ≤ m)).card ∧
  g ≤ 2 * (Finset.univ.filter (fun i => m ≤ v i)).card

noncomputable def medianOf {g : Nat} (v : Fin g → ℝ) : ℝ :=
  if h : 0 < g then
    v (Tuple.sort v
      ⟨g / 2, Nat.div_lt_self h one_lt_two⟩)
  else 0

theorem isMedian_medianOf {g : Nat} (v : Fin g → ℝ) :
    IsMedian (medianOf v) v := by
  classical
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst g
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  let σ := Tuple.sort v
  let k : Fin g :=
    ⟨g / 2, Nat.div_lt_self hg one_lt_two⟩
  have hkval : (k : Nat) = g / 2 := rfl
  have hmono : Monotone (v ∘ σ) :=
    Tuple.monotone_sort v
  have hm : medianOf v = v (σ k) := by
    unfold medianOf
    exact dite_eq_left hg
  constructor
  · have hcard :
        (Finset.univ.filter
          (fun i => v i ≤ v (σ k))).card =
        (Finset.univ.filter
          (fun i => v (σ i) ≤ v (σ k))).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact
        (Equiv.sum_comp σ
          (fun i => if v i ≤ v (σ k) then 1 else 0)).symm
    have hsub :
        Finset.Iic k ⊆
          Finset.univ.filter
            (fun i => v (σ i) ≤ v (σ k)) := by
      intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hmono (Finset.mem_Iic.mp hi)⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    rw [hm, hcard]
    rw [hkval] at hc
    omega
  · have hcard :
        (Finset.univ.filter
          (fun i => v (σ k) ≤ v i)).card =
        (Finset.univ.filter
          (fun i => v (σ k) ≤ v (σ i))).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact
        (Equiv.sum_comp σ
          (fun i => if v (σ k) ≤ v i then 1 else 0)).symm
    have hsub :
        Finset.Ici k ⊆
          Finset.univ.filter
            (fun i => v (σ k) ≤ v (σ i)) := by
      intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hmono (Finset.mem_Ici.mp hi)⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Ici] at hc
    rw [hm, hcard]
    rw [hkval] at hc
    omega

theorem half_outside_of_median_not_mem
    {g : Nat} {v : Fin g → ℝ} {m lo hi : ℝ}
    (hmed : IsMedian m v)
    (hbad : m ∉ Set.Icc lo hi) :
    g ≤ 2 *
      (Finset.univ.filter
        (fun i => v i ∉ Set.Icc lo hi)).card := by
  classical
  rcases hmed with ⟨hle, hge⟩
  by_cases hlo : lo ≤ m
  · have hhi : hi < m := by
      by_contra h
      exact hbad ⟨hlo, le_of_not_gt h⟩
    have hsub :
        Finset.univ.filter (fun i => m ≤ v i) ⊆
          Finset.univ.filter
            (fun i => v i ∉ Set.Icc lo hi) := by
      intro i hi'
      rcases Finset.mem_filter.mp hi' with ⟨hu, hv⟩
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      intro hmem
      linarith [hmem.2]
    have hc := Finset.card_le_card hsub
    omega
  · have hlt : m < lo := lt_of_not_ge hlo
    have hsub :
        Finset.univ.filter (fun i => v i ≤ m) ⊆
          Finset.univ.filter
            (fun i => v i ∉ Set.Icc lo hi) := by
      intro i hi'
      rcases Finset.mem_filter.mp hi' with ⟨hu, hv⟩
      refine Finset.mem_filter.mpr ⟨hu, ?_⟩
      intro hmem
      linarith [hmem.1]
    have hc := Finset.card_le_card hsub
    omega


/-! At least half the blocks fail with probability at most `2⁻ᵍ`. -/

open Classical in
theorem majority_failure_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : Nat} (E : Fin g → Set Ω)
    (hInter : ∀ F : Finset (Fin g),
      prob ν (⋂ i ∈ F, E i) ≤
        (1 / 16 : ℝ) ^ F.card) :
    prob ν
      {ω | g ≤
        2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}
      ≤ (1 / 2 : ℝ) ^ g := by
  classical
  let k := (g + 1) / 2
  have hcover :
      {ω | g ≤
        2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}
        ⊆
      ⋃ F ∈
        (Finset.univ : Finset (Fin g)).powersetCard k,
        ⋂ i ∈ F, E i := by
    intro ω hω
    change
      g ≤ 2 *
        (Finset.univ.filter (fun i => ω ∈ E i)).card at hω
    have hk :
        k ≤
          (Finset.univ.filter (fun i => ω ∈ E i)).card := by
      dsimp [k]
      omega
    obtain ⟨F, hFsub, hFcard⟩ :=
      Finset.exists_subset_card_eq hk
    apply Set.mem_iUnion₂.mpr
    refine ⟨F, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hFcard⟩
    · apply Set.mem_iInter₂.mpr
      intro i hi
      exact (Finset.mem_filter.mp (hFsub hi)).2
  have hcount :
      (((Finset.univ : Finset (Fin g)).powersetCard k).card : ℝ)
        ≤ (2 : ℝ) ^ g := by
    have h :
        ((Finset.univ : Finset (Fin g)).powersetCard k).card
          ≤ 2 ^ g := by
      calc
        _ ≤
            ((Finset.univ : Finset (Fin g)).powerset).card := by
          rw [Finset.powersetCard_eq_filter]
          exact Finset.card_filter_le _ _
        _ = 2 ^ g := by simp
    exact_mod_cast h
  have hpow :
      (2 : ℝ) ^ (2 * g) ≤ (2 : ℝ) ^ (4 * k) := by
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [k]
    omega
  calc
    prob ν
        {ω | g ≤
          2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}
        ≤ prob ν
          (⋃ F ∈
            (Finset.univ : Finset (Fin g)).powersetCard k,
            ⋂ i ∈ F, E i) :=
      prob_mono ν hcover
    _ ≤ ∑ F ∈
          (Finset.univ : Finset (Fin g)).powersetCard k,
          prob ν (⋂ i ∈ F, E i) :=
      prob_biUnion_le ν _ _
    _ ≤ ∑ F ∈
          (Finset.univ : Finset (Fin g)).powersetCard k,
          (1 / 16 : ℝ) ^ F.card :=
      Finset.sum_le_sum (fun F _ => hInter F)
    _ = ∑ _F ∈
          (Finset.univ : Finset (Fin g)).powersetCard k,
          (1 / 16 : ℝ) ^ k := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [(Finset.mem_powersetCard.mp hF).2]
    _ =
        (((Finset.univ : Finset (Fin g)).powersetCard k).card : ℝ)
          * (1 / 16 : ℝ) ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ g * (1 / 16 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hcount
        (pow_nonneg (by norm_num) _)
    _ ≤ (1 / 2 : ℝ) ^ g := by
      rw [show (1 / 2 : ℝ) ^ g = 1 / (2 : ℝ) ^ g by
        simp only [div_pow, one_pow]]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ g)).mpr
      calc
        (2 ^ g * (1 / 16 : ℝ) ^ k) * 2 ^ g
            = (2 : ℝ) ^ (2 * g) * (1 / 16 : ℝ) ^ k := by
          rw [two_mul, pow_add]
          ring
        _ ≤ (2 : ℝ) ^ (4 * k) * (1 / 16 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow
            (pow_nonneg (by norm_num) _)
        _ = 1 := by
          rw [pow_mul]
          norm_num only [show (2 : ℝ) ^ 4 = 16 by norm_num]
          rw [← mul_pow]
          norm_num


/-! Averages of independent replicas. -/

noncomputable def average {beta : Nat}
    (X : Fin beta → Ω → ℝ) (ω : Ω) : ℝ :=
  (beta : ℝ)⁻¹ * ∑ i, X i ω

theorem average_memLp
    (ν : Measure Ω) {beta : Nat}
    (X : Fin beta → Ω → ℝ)
    (hLp : ∀ i, MemLp (X i) 2 ν) :
    MemLp (average X) 2 ν := by
  exact
    (memLp_finsetSum Finset.univ
      (fun i _ => hLp i)).const_mul _

theorem average_integral
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {beta : Nat} (hbeta : 0 < beta)
    (X : Fin beta → Ω → ℝ) (mu : ℝ)
    (hLp : ∀ i, MemLp (X i) 2 ν)
    (hmean : ∀ i, ∫ ω, X i ω ∂ν = mu) :
    ∫ ω, average X ω ∂ν = mu := by
  have hbetaR : (0 : ℝ) < (beta : ℝ) := by
    exact_mod_cast hbeta
  calc
    (∫ ω, average X ω ∂ν)
        = (beta : ℝ)⁻¹ *
            (∫ ω, ∑ i : Fin beta, X i ω ∂ν) := by
          exact MeasureTheory.integral_const_mul _ _
    _ = (beta : ℝ)⁻¹ *
          (∑ i : Fin beta, ∫ ω, X i ω ∂ν) := by
          rw [MeasureTheory.integral_finsetSum Finset.univ
            (fun i _ => (hLp i).integrable (by norm_num))]
    _ = (beta : ℝ)⁻¹ * ((beta : ℝ) * mu) := by
          simp only [hmean, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    _ = mu := by
          rw [← mul_assoc,
            inv_mul_cancel₀ (ne_of_gt hbetaR), one_mul]

theorem average_variance_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {beta : Nat} (hbeta : 0 < beta)
    (X : Fin beta → Ω → ℝ) (V mu : ℝ)
    (hLp : ∀ i, MemLp (X i) 2 ν)
    (hind : iIndepFun X ν)
    (hvar : ∀ i, variance (X i) ν ≤ V * mu ^ 2) :
    variance (average X) ν ≤ V * mu ^ 2 / (beta : ℝ) := by
  have hbetaR : (0 : ℝ) < (beta : ℝ) := by
    exact_mod_cast hbeta
  have hsum :
    variance (fun ω => ∑ i, X i ω) ν =
      ∑ i, variance (X i) ν := by
    have hfun :
        (∑ i : Fin beta, X i) =
          (fun ω => ∑ i : Fin beta, X i ω) := by
      funext ω
      simp only [Finset.sum_apply]
    rw [← hfun]
    exact IndepFun.variance_sum
      (s := Finset.univ)
      (fun i _ => hLp i)
      (fun i _ j _ hij => hind.indepFun hij)
  unfold average
  rw [variance_const_mul, hsum]
  calc
    (beta : ℝ)⁻¹ ^ 2 * ∑ i, variance (X i) ν
        ≤ (beta : ℝ)⁻¹ ^ 2 * ∑ _i : Fin beta, V * mu ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun i _ => hvar i))
        (sq_nonneg _)
    _ = V * mu ^ 2 / (beta : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hbetaR]


/-! Chebyshev for one block. -/

def blockFailure {g : Nat}
    (Y : Fin g → Ω → ℝ) (eps mu : ℝ)
    (i : Fin g) : Set Ω :=
  Y i ⁻¹' (Set.Icc ((1 - eps) * mu) ((1 + eps) * mu))ᶜ

theorem one_block_failure_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {beta : Nat} (hbeta : 0 < beta)
    (Y : Ω → ℝ) (eps mu V : ℝ)
    (heps : 0 < eps) (hmu : 0 < mu)
    (hLp : MemLp Y 2 ν)
    (hmean : ∫ ω, Y ω ∂ν = mu)
    (hvar : variance Y ν ≤ V * mu ^ 2 / (beta : ℝ))
    (hsize : 16 * V ≤ (beta : ℝ) * eps ^ 2) :
    prob ν
      {ω | Y ω ∉
        Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
      ≤ 1 / 16 := by
  have hbetaR : (0 : ℝ) < (beta : ℝ) := by
    exact_mod_cast hbeta
  have hthreshold : 0 < eps * mu :=
    mul_pos heps hmu
  have hsub :
      {ω | Y ω ∉
        Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
        ⊆
      {ω | eps * mu ≤ |Y ω - ∫ x, Y x ∂ν|} := by
    intro ω hω
    rw [hmean]
    by_contra h
    have habs : |Y ω - mu| < eps * mu :=
      lt_of_not_ge h
    rcases abs_lt.mp habs with ⟨hl, hu⟩
    exact hω ⟨by nlinarith, by nlinarith⟩
  have hcheb :=
    meas_ge_le_variance_div_sq hLp hthreshold
  have hratio :
      0 ≤ variance Y ν / (eps * mu) ^ 2 :=
    div_nonneg (variance_nonneg Y ν) (sq_nonneg _)
  have hchebReal :
      prob ν {ω | eps * mu ≤ |Y ω - ∫ x, Y x ∂ν|}
        ≤ variance Y ν / (eps * mu) ^ 2 := by
    have h :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    simpa only [prob, ENNReal.toReal_ofReal hratio] using h
  have hnumeric :
      V / ((beta : ℝ) * eps ^ 2) ≤ 1 / 16 := by
    apply
      (div_le_iff₀
        (mul_pos hbetaR (pow_pos heps 2))).mpr
    nlinarith [hsize]
  calc
    prob ν
        {ω | Y ω ∉
          Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
        ≤ prob ν
          {ω | eps * mu ≤ |Y ω - ∫ x, Y x ∂ν|} :=
      prob_mono ν hsub
    _ ≤ variance Y ν / (eps * mu) ^ 2 :=
      hchebReal
    _ ≤ (V * mu ^ 2 / (beta : ℝ)) / (eps * mu) ^ 2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = V / ((beta : ℝ) * eps ^ 2) := by
      field_simp
        [ne_of_gt hbetaR, ne_of_gt heps, ne_of_gt hmu]
    _ ≤ 1 / 16 := hnumeric


/-! Median concentration from independent block means. -/

theorem median_failure_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : Nat}
    (Y : Fin g → Ω → ℝ) (eps mu : ℝ)
    (hind : iIndepFun Y ν)
    (hbad : ∀ i, prob ν (blockFailure Y eps mu i) ≤ 1 / 16) :
    prob ν
      {ω | medianOf (fun i => Y i ω) ∉
        Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
      ≤ (1 / 2 : ℝ) ^ g := by
  classical
  have hInter : ∀ F : Finset (Fin g),
      prob ν (⋂ i ∈ F, blockFailure Y eps mu i)
        ≤ (1 / 16 : ℝ) ^ F.card := by
    intro F
    have hfactor :
        prob ν (⋂ i ∈ F, blockFailure Y eps mu i) =
          ∏ i ∈ F, prob ν (blockFailure Y eps mu i) := by
      have h :=
        hind.measure_inter_preimage_eq_mul F
          (sets := fun _ =>
            (Set.Icc ((1 - eps) * mu)
              ((1 + eps) * mu))ᶜ)
          (fun _ _ => measurableSet_Icc.compl)
      unfold prob blockFailure
      rw [h, ENNReal.toReal_prod]
    calc
      prob ν (⋂ i ∈ F, blockFailure Y eps mu i)
          = ∏ i ∈ F, prob ν (blockFailure Y eps mu i) :=
        hfactor
      _ ≤ ∏ _i ∈ F, (1 / 16 : ℝ) :=
        Finset.prod_le_prod₀
          (fun _ _ => ENNReal.toReal_nonneg)
          (fun i _ => hbad i)
      _ = (1 / 16 : ℝ) ^ F.card := by simp
  apply le_trans (prob_mono ν ?_)
    (majority_failure_le ν
      (blockFailure Y eps mu) hInter)
  intro ω hω
  simpa [blockFailure] using
    (half_outside_of_median_not_mem
      (isMedian_medianOf (fun i => Y i ω)) hω)

theorem median_of_means_failure_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {beta g : Nat}
    (hbeta : 0 < beta)
    (X : Fin g → Fin beta → Ω → ℝ)
    (eps mu V : ℝ)
    (heps : 0 < eps) (hmu : 0 < mu)
    (hLp : ∀ b i, MemLp (X b i) 2 ν)
    (hmean : ∀ b i, ∫ ω, X b i ω ∂ν = mu)
    (hvar : ∀ b i, variance (X b i) ν ≤ V * mu ^ 2)
    (hreplicas : ∀ b, iIndepFun (X b) ν)
    (hblocks : iIndepFun (fun b => average (X b)) ν)
    (hsize : 16 * V ≤ (beta : ℝ) * eps ^ 2) :
    prob ν
      {ω | medianOf (fun b => average (X b) ω) ∉
        Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
      ≤ (1 / 2 : ℝ) ^ g := by
  apply median_failure_le ν
    (fun b => average (X b)) eps mu hblocks
  intro b
  exact one_block_failure_le ν hbeta
    (average (X b)) eps mu V heps hmu
    (average_memLp ν (X b) (hLp b))
    (average_integral ν hbeta (X b) mu
      (hLp b) (hmean b))
    (average_variance_le ν hbeta (X b) V mu
      (hLp b) (hreplicas b) (hvar b))
    hsize

theorem relative_variance_bound
    {v mu A : ℝ}
    (hmu : 1 ≤ mu)
    (hv : v ≤ mu + Real.exp 1 * A * mu ^ 2) :
    v ≤ (1 + Real.exp 1 * A) * mu ^ 2 := by
  have hmul : 0 ≤ mu * (mu - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- The repaired fixed-history concentration theorem. -/
theorem fixed_history_median_bound
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : Nat} (eps A mu : ℝ)
    (heps : 0 < eps) (hA : 0 ≤ A)
    (hmu : 1 ≤ mu)
    (X : Fin g →
      Fin (repairedBeta eps A) → Ω → ℝ)
    (hLp : ∀ b i, MemLp (X b i) 2 ν)
    (hmean : ∀ b i, ∫ ω, X b i ω ∂ν = mu)
    (hvar : ∀ b i,
      variance (X b i) ν ≤
        mu + Real.exp 1 * A * mu ^ 2)
    (hreplicas : ∀ b, iIndepFun (X b) ν)
    (hblocks : iIndepFun (fun b => average (X b)) ν) :
    prob ν
      {ω | medianOf (fun b => average (X b) ω) ∉
        Set.Icc ((1 - eps) * mu) ((1 + eps) * mu)}
      ≤ (1 / 2 : ℝ) ^ g := by
  exact median_of_means_failure_le ν
    (repairedBeta_pos heps hA)
    X eps mu (1 + Real.exp 1 * A)
    heps (by linarith)
    hLp hmean
    (fun b i => relative_variance_bound hmu (hvar b i))
    hreplicas hblocks
    (repairedBeta_mul_sq heps)


/-! Union over states and good histories. -/

/--
`hcover` is the pointwise first-failure/history coupling.
`hfixed` is supplied by `fixed_history_median_bound`.
-/
theorem history_union_bound
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {Hist : Type*} {U M : Nat}
    (hU : 0 < U) (hM : 0 < M)
    (histories : Fin M → Finset Hist)
    (hcard : ∀ q,
      (histories q).card ≤ historyCap U M)
    (fixedFailure : Fin M → Hist → Set Ω)
    (actualFailure : Set Ω)
    (hcover : ∀ ω, ω ∈ actualFailure →
      ∃ q : Fin M, ∃ h ∈ histories q,
        ω ∈ fixedFailure q h)
    (hfixed : ∀ q h, h ∈ histories q →
      prob ν (fixedFailure q h) ≤
        (1 / 2 : ℝ) ^ repairedGamma U M) :
    prob ν actualFailure ≤ 1 / 16 := by
  classical
  have hMr : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hHr : (0 : ℝ) < (historyCap U M : ℝ) := by
    exact_mod_cast historyCap_pos (M := M) hU
  have houter :
      prob ν (⋃ q : Fin M,
        ⋃ h ∈ histories q, fixedFailure q h) ≤
      ∑ q : Fin M,
        prob ν (⋃ h ∈ histories q, fixedFailure q h) := by
    simpa using
      (prob_biUnion_le ν
        (Finset.univ : Finset (Fin M))
        (fun q => ⋃ h ∈ histories q, fixedFailure q h))
  calc
    prob ν actualFailure
        ≤ prob ν
          (⋃ q : Fin M,
            ⋃ h ∈ histories q, fixedFailure q h) := by
      apply prob_mono ν
      intro ω hω
      obtain ⟨q, h, hh, hf⟩ := hcover ω hω
      exact Set.mem_iUnion.mpr
        ⟨q, Set.mem_iUnion₂.mpr ⟨h, hh, hf⟩⟩
    _ ≤ ∑ q : Fin M,
          prob ν (⋃ h ∈ histories q, fixedFailure q h) :=
      houter
    _ ≤ ∑ q : Fin M, ∑ h ∈ histories q,
          prob ν (fixedFailure q h) :=
      Finset.sum_le_sum
        (fun q _ => prob_biUnion_le ν _ _)
    _ ≤ ∑ q : Fin M, ∑ _h ∈ histories q,
          (1 / 2 : ℝ) ^ repairedGamma U M := by
      apply Finset.sum_le_sum
      intro q _
      exact Finset.sum_le_sum
        (fun h hh => hfixed q h hh)
    _ = ∑ q : Fin M,
          ((histories q).card : ℝ) *
            (1 / 2 : ℝ) ^ repairedGamma U M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _q : Fin M,
          (historyCap U M : ℝ) *
            (1 / 2 : ℝ) ^ repairedGamma U M := by
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcard q
      · positivity
    _ = (M : ℝ) * (historyCap U M : ℝ) *
          (1 / 2 : ℝ) ^ repairedGamma U M := by
      simp only [Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ (M : ℝ) * (historyCap U M : ℝ) *
          (1 /
            (16 * (M : ℝ) * (historyCap U M : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (repairedGamma_decay hU hM)
        (by positivity)
    _ = 1 / 16 := by
      field_simp [ne_of_gt hMr, ne_of_gt hHr]

end TreeProcess.Concentration

/-- yield -/
theorem yield_treeCongruence {Gamma : Type w} (leafWord : Sigma → List Gamma) :
    TreeCongruence (Tree.yieldSetoid (rho := rho) leafWord) := by
  intro a d hd c c' h
  change Tree.yield leafWord (.node a d hd c) =
    Tree.yield leafWord (.node a d hd c')
  have hchildren : (fun i => Tree.yield leafWord (c i)) =
      (fun i => Tree.yield leafWord (c' i)) := funext (fun i => h i)
  simp only [Tree.yield_node]
  rw [hchildren]
end EquivalenceCounting
