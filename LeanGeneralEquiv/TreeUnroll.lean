import LeanGeneralEquiv.TreeConnections

set_option autoImplicit false

open scoped BigOperators

namespace EquivalenceCounting

universe u v

namespace TreeOccurrence

namespace Preorder

/-- Total size of all child subtrees strictly before index `k`. -/
def prefix1 {d : Nat} (sizes : Fin d → Nat) (k : Nat) : Nat :=
  (Finset.univ.filter (fun j : Fin d => j.val < k)).sum sizes

@[simp] theorem prefix1_zero {d : Nat} (sizes : Fin d → Nat) :
    prefix1 sizes 0 = 0 := by
  simp [prefix1]

theorem prefix1_succ {d : Nat} (sizes : Fin d → Nat) (i : Fin d) :
    prefix1 sizes (i.val + 1) = prefix1 sizes i.val + sizes i := by
  have hsets : Finset.univ.filter (fun j : Fin d => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin d => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
        omega
    · rintro (hji | hj)
      · subst j
        omega
      · omega
  unfold prefix1
  rw [hsets, Finset.sum_insert (by simp)]
  exact Nat.add_comm _ _

theorem prefix1_add_size_le_total {d : Nat} (sizes : Fin d → Nat)
    (i : Fin d) :
    prefix1 sizes i.val + sizes i ≤ ∑ j : Fin d, sizes j := by
  let s := Finset.univ.filter (fun j : Fin d => j.val < i.val)
  have hi : i ∉ s := by simp [s]
  have hsub : insert i s ⊆ (Finset.univ : Finset (Fin d)) :=
    Finset.subset_univ _
  have hle : (insert i s).sum sizes ≤ Finset.univ.sum sizes :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Nat.zero_le (sizes j))
  rw [Finset.sum_insert hi] at hle
  change s.sum sizes + sizes i ≤ Finset.univ.sum sizes
  calc
    s.sum sizes + sizes i = sizes i + s.sum sizes := Nat.add_comm _ _
    _ ≤ Finset.univ.sum sizes := hle

theorem prefix1_add_size_le_prefix1 {d : Nat} (sizes : Fin d → Nat)
    (i j : Fin d) (hij : i.val < j.val) :
    prefix1 sizes i.val + sizes i ≤ prefix1 sizes j.val := by
  let s := Finset.univ.filter (fun k : Fin d => k.val < i.val)
  let t := Finset.univ.filter (fun k : Fin d => k.val < j.val)
  have hi : i ∉ s := by simp [s]
  have hsub : insert i s ⊆ t := by
    intro k hk
    rcases Finset.mem_insert.mp hk with hki | hk
    · subst k
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    · have hki : k.val < i.val := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_trans hki hij⟩
  have hle : (insert i s).sum sizes ≤ t.sum sizes :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => Nat.zero_le (sizes k))
  rw [Finset.sum_insert hi] at hle
  change s.sum sizes + sizes i ≤ t.sum sizes
  calc
    s.sum sizes + sizes i = sizes i + s.sum sizes := Nat.add_comm _ _
    _ ≤ t.sum sizes := hle

/-- The paper's `p_i = p + 1 + ∑_{j<i} s_j`. -/
def childPosition {d : Nat} (p : Nat) (sizes : Fin d → Nat)
    (i : Fin d) : Nat :=
  p + 1 + prefix1 sizes i.val

theorem childPosition_first {d : Nat} (p : Nat) (sizes : Fin d → Nat)
    (i : Fin d) (hi : i.val = 0) : childPosition p sizes i = p + 1 := by
  simp [childPosition, hi]

theorem childPosition_next {d : Nat} (p : Nat) (sizes : Fin d → Nat)
    (i j : Fin d) (hj : j.val = i.val + 1) :
    childPosition p sizes j = childPosition p sizes i + sizes i := by
  unfold childPosition
  rw [hj, prefix1_succ]
  omega

theorem childPosition_gt_root {d : Nat} (p : Nat) (sizes : Fin d → Nat)
    (i : Fin d) : p < childPosition p sizes i := by
  unfold childPosition
  omega

theorem childPosition_pos {d : Nat} (p : Nat) (sizes : Fin d → Nat)
    (i : Fin d) : 0 < childPosition p sizes i := by
  have h := childPosition_gt_root p sizes i
  omega

theorem child_end_le_parent_end {d : Nat} (p : Nat)
    (sizes : Fin d → Nat) (i : Fin d) :
    childPosition p sizes i + sizes i ≤ p + (1 + ∑ j : Fin d, sizes j) := by
  have h := prefix1_add_size_le_total sizes i
  unfold childPosition
  omega

theorem child_intervals_disjoint {d : Nat} (p : Nat)
    (sizes : Fin d → Nat) (i j : Fin d) (hij : i.val < j.val) :
    childPosition p sizes i + sizes i ≤ childPosition p sizes j := by
  have h := prefix1_add_size_le_prefix1 sizes i j hij
  unfold childPosition
  omega

end Preorder

/-- Zero-based subtree interval, with a positive node count. -/
structure State (Q : Type v) (n : Nat) where
  state : Q
  size : Fin (n + 1)
  position : Fin (n + 1)
  size_pos : 0 < size.val
  fits : position.val + size.val ≤ n

namespace State

variable {Q : Type v} {n : Nat}

theorem ext_fields {s t : State Q n}
    (hq : s.state = t.state) (hs : s.size = t.size)
    (hp : s.position = t.position) : s = t := by
  cases s
  cases t
  cases hq
  cases hs
  cases hp
  rfl

instance [Finite Q] : Finite (State Q n) := by
  let encode : State Q n → Q × Fin (n + 1) × Fin (n + 1) :=
    fun s => (s.state, s.size, s.position)
  apply Finite.of_injective encode
  intro s t h
  exact ext_fields (congrArg (fun x => x.1) h)
    (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2) h)

def place (q : Q) (s p : Nat) (hs : 0 < s)
    (hfit : p + s ≤ n) : State Q n where
  state := q
  size := ⟨s, by omega⟩
  position := ⟨p, by omega⟩
  size_pos := hs
  fits := hfit

end State

variable {Sigma : Type u} {Q : Type v} {rho n : Nat}

def unroll (A : TreeAutomaton Sigma Q rho) (n : Nat) :
    TreeAutomaton Sigma (State Q n) rho where
  finiteLabels := A.finiteLabels
  finiteStates := by
    let : Finite Q := A.finiteStates
    infer_instance
  transition := fun {d} a children root =>
    A.transition a (fun i => (children i).state) root.state ∧
    root.size.val = 1 + ∑ i : Fin d, (children i).size.val ∧
    ∀ i, (children i).position.val =
      Preorder.childPosition root.position.val (fun j => (children j).size.val) i
  final := fun root =>
    A.final root.state ∧ root.position.val = 0 ∧ root.size.val = n

theorem accepts_original (A : TreeAutomaton Sigma Q rho)
    {s : State Q n} {t : Tree Sigma rho}
    (h : (unroll A n).Accepts s t) : A.Accepts s.state t := by
  induction h with
  | node ht hc ih => exact TreeAutomaton.Accepts.node ht.1 ih

theorem accepts_size (A : TreeAutomaton Sigma Q rho)
    {s : State Q n} {t : Tree Sigma rho}
    (h : (unroll A n).Accepts s t) : t.size = s.size.val := by
  induction h with
  | @node a d hd c children root ht hc ih =>
      have hsum : (∑ i : Fin d, (c i).size) =
          ∑ i : Fin d, (children i).size.val :=
        Finset.sum_congr rfl (fun i _ => ih i)
      rw [Tree.size_node, hsum]
      exact ht.2.1.symm

theorem accepts_of_accepts (A : TreeAutomaton Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (h : A.Accepts q t) :
    ∀ s : State Q n, s.state = q → t.size = s.size.val →
      (unroll A n).Accepts s t := by
  induction h with
  | @node a d hd c states q ht hc ih =>
      intro root hroot hsize
      have hsize' : 1 + ∑ j : Fin d, (c j).size = root.size.val := by
        simpa only [Tree.size_node] using hsize
      have hfit : ∀ i : Fin d,
          Preorder.childPosition root.position.val (fun j => (c j).size) i +
            (c i).size ≤ n := by
        intro i
        have hend := Preorder.child_end_le_parent_end
          root.position.val (fun j => (c j).size) i
        have hrootfit := root.fits
        omega
      let children : Fin d → State Q n := fun i =>
        State.place (states i) (c i).size
          (Preorder.childPosition root.position.val (fun j => (c j).size) i)
          (Tree.size_pos (c i)) (hfit i)
      apply TreeAutomaton.Accepts.node (states := children)
      · refine ⟨?_, ?_, ?_⟩
        · simpa only [children, State.place, hroot] using ht
        · change root.size.val = 1 + ∑ i : Fin d, (c i).size
          exact hsize'.symm
        · intro i
          rfl
      · intro i
        exact ih i (children i) rfl rfl

theorem accepts_iff (A : TreeAutomaton Sigma Q rho)
    (s : State Q n) (t : Tree Sigma rho) :
    (unroll A n).Accepts s t ↔ A.Accepts s.state t ∧ t.size = s.size.val := by
  constructor
  · intro h
    exact ⟨accepts_original A h, accepts_size A h⟩
  · rintro ⟨h, hsize⟩
    exact accepts_of_accepts A h s rfl hsize

theorem language_eq (A : TreeAutomaton Sigma Q rho) (n : Nat) :
    (unroll A n).language = A.Ln n := by
  ext t
  constructor
  · rintro ⟨s, ⟨hfinal, hposition, hsize⟩, hacc⟩
    exact ⟨⟨s.state, hfinal, accepts_original A hacc⟩,
      (accepts_size A hacc).trans hsize⟩
  · rintro ⟨⟨q, hfinal, hacc⟩, hsize⟩
    have hn : 0 < n := hsize ▸ Tree.size_pos t
    let root : State Q n := State.place q n 0 hn (by omega)
    exact ⟨root, ⟨hfinal, rfl, rfl⟩,
      (accepts_iff A root t).2 ⟨hacc, hsize⟩⟩

theorem child_size_lt (A : TreeAutomaton Sigma Q rho)
    {d : Nat} {a : Sigma} {children : Fin d → State Q n}
    {root : State Q n} (ht : (unroll A n).transition a children root)
    (i : Fin d) : (children i).size.val < root.size.val := by
  have hle : (children i).size.val ≤ ∑ j : Fin d, (children j).size.val :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (children j).size.val)
      (Finset.mem_univ i)
  have hsize := ht.2.1
  omega

theorem child_after (A : TreeAutomaton Sigma Q rho)
    {d : Nat} {a : Sigma} {children : Fin d → State Q n}
    {root : State Q n} (ht : (unroll A n).transition a children root)
    (i : Fin d) : root.position.val < (children i).position.val := by
  rw [ht.2.2 i]
  exact Preorder.childPosition_gt_root _ _ _

theorem child_within (A : TreeAutomaton Sigma Q rho)
    {d : Nat} {a : Sigma} {children : Fin d → State Q n}
    {root : State Q n} (ht : (unroll A n).transition a children root)
    (i : Fin d) :
    (children i).position.val + (children i).size.val ≤
      root.position.val + root.size.val := by
  rw [ht.2.2 i, ht.2.1]
  exact Preorder.child_end_le_parent_end _ _ _

theorem siblings_before (A : TreeAutomaton Sigma Q rho)
    {d : Nat} {a : Sigma} {children : Fin d → State Q n}
    {root : State Q n} (ht : (unroll A n).transition a children root)
    (i j : Fin d) (hij : i.val < j.val) :
    (children i).position.val + (children i).size.val ≤
      (children j).position.val := by
  rw [ht.2.2 i, ht.2.2 j]
  exact Preorder.child_intervals_disjoint _ _ i j hij

end TreeOccurrence

namespace TreeAutomaton

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- Restriction to productive states. No transition or accepted tree is invented. -/
abbrev ProductiveState (A : TreeAutomaton Sigma Q rho) :=
  {q : Q // ∃ t, A.Accepts q t}

def prune (A : TreeAutomaton Sigma Q rho) :
    TreeAutomaton Sigma (ProductiveState A) rho where
  finiteLabels := A.finiteLabels
  finiteStates := by
    let : Finite Q := A.finiteStates
    infer_instance
  transition := fun a children root =>
    A.transition a (fun i => (children i).val) root.val
  final := fun root => A.final root.val

theorem prune_accepts_original (A : TreeAutomaton Sigma Q rho)
    {q : ProductiveState A} {t : Tree Sigma rho}
    (h : (prune A).Accepts q t) : A.Accepts q.val t := by
  induction h with
  | node ht hc ih => exact Accepts.node ht ih

theorem prune_accepts_of_accepts (A : TreeAutomaton Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (h : A.Accepts q t) :
    ∀ p : ProductiveState A, p.val = q → (prune A).Accepts p t := by
  induction h with
  | @node a d hd c states q ht hc ih =>
      intro p hp
      let children : Fin d → ProductiveState A :=
        fun i => ⟨states i, ⟨c i, hc i⟩⟩
      apply Accepts.node (states := children)
      · simpa only [prune, children, hp] using ht
      · intro i
        exact ih i (children i) rfl

theorem prune_accepts_iff (A : TreeAutomaton Sigma Q rho)
    (q : ProductiveState A) (t : Tree Sigma rho) :
    (prune A).Accepts q t ↔ A.Accepts q.val t :=
  ⟨prune_accepts_original A, fun h => prune_accepts_of_accepts A h q rfl⟩

theorem prune_productive (A : TreeAutomaton Sigma Q rho)
    (q : ProductiveState A) : ∃ t, (prune A).Accepts q t := by
  obtain ⟨t, ht⟩ := q.property
  exact ⟨t, (prune_accepts_iff A q t).2 ht⟩

theorem prune_language (A : TreeAutomaton Sigma Q rho) :
    (prune A).language = A.language := by
  ext t
  constructor
  · rintro ⟨q, hq, ht⟩
    exact ⟨q.val, hq, prune_accepts_original A ht⟩
  · rintro ⟨q, hq, ht⟩
    let p : ProductiveState A := ⟨q, ⟨t, ht⟩⟩
    exact ⟨p, hq, (prune_accepts_iff A p t).2 ht⟩

end TreeAutomaton

namespace TreeAlgorithm

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

private theorem finiteIncoming [Finite Sigma] [Finite Q] :
    Finite (IncomingTransition Sigma Q rho) := by
  classical
  let encode : IncomingTransition Sigma Q rho →
      Sigma × Fin (rho + 1) × (Fin rho → Option Q) := fun τ =>
    (τ.label, ⟨τ.arity, Nat.lt_succ_iff.mpr τ.arity_le⟩,
      fun i => if hi : i.val < τ.arity then
        some (τ.children ⟨i.val, hi⟩) else none)
  apply Finite.of_injective encode
  intro τ υ h
  cases τ with
  | mk a d hd c =>
      cases υ with
      | mk b e he f =>
          have hab : a = b := congrArg (fun x => x.1) h
          have hde : d = e := congrArg (fun x => x.2.1.val) h
          subst b
          subst e
          have hcf : c = f := by
            funext i
            let j : Fin rho := ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
            have hj := congrFun (congrArg (fun x => x.2.2) h) j
            have hjlt : j.val < d := i.isLt
            change
              (if hi : j.val < d then some (c ⟨j.val, hi⟩) else none) =
                (if hi : j.val < d then some (f ⟨j.val, hi⟩) else none) at hj
            simp only [dite_eq_left hjlt] at hj
            exact Option.some.inj hj
          subst f
          rfl

/-- Enumerate all sound bounded-arity transitions. -/
noncomputable def incomingAll (A : TreeAutomaton Sigma Q rho) (q : Q) :
    List (IncomingTransition Sigma Q rho) := by
  classical
  letI : Finite Sigma := A.finiteLabels
  letI : Finite Q := A.finiteStates
  letI : Finite (IncomingTransition Sigma Q rho) := finiteIncoming
  letI := Fintype.ofFinite (IncomingTransition Sigma Q rho)
  exact ((Finset.univ : Finset (IncomingTransition Sigma Q rho)).filter
    (fun τ => A.transition τ.label τ.children q)).toList

@[simp] theorem mem_incomingAll
    (A : TreeAutomaton Sigma Q rho) (q : Q)
    (τ : IncomingTransition Sigma Q rho) :
    τ ∈ incomingAll A q ↔ A.transition τ.label τ.children q := by
  classical
  simp [incomingAll]

private def insertBySize {P : Type*} (size : P → Nat) (x : P) : List P → List P
  | [] => [x]
  | y :: ys => if size x ≤ size y then x :: y :: ys
      else y :: insertBySize size x ys

private theorem mem_insertBySize {P : Type*} (size : P → Nat)
    (x z : P) (xs : List P) :
    z ∈ insertBySize size x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertBySize]
  | cons y ys ih =>
      by_cases h : size x ≤ size y
      · simp [insertBySize, h]
      · simp [insertBySize, h, ih, or_left_comm]

private theorem nodup_insertBySize {P : Type*} (size : P → Nat)
    (x : P) (xs : List P) (hxs : xs.Nodup) (hx : x ∉ xs) :
    (insertBySize size x xs).Nodup := by
  revert hxs hx
  induction xs with
  | nil => intro _ _; simp [insertBySize]
  | cons y ys ih =>
      intro hxs hx
      rcases List.nodup_cons.mp hxs with ⟨hy, hys⟩
      have hxy : x ≠ y := by intro h; exact hx (by simp [h])
      have hxys : x ∉ ys := by intro h; exact hx (by simp [h])
      by_cases h : size x ≤ size y
      · simp only [insertBySize,ite_eq_left h]
        exact List.nodup_cons.mpr ⟨hx, hxs⟩
      · simp only [insertBySize, ite_eq_right h]
        refine List.nodup_cons.mpr ⟨?_, ih hys hxys⟩
        rw [mem_insertBySize]
        rintro (heq | hmem)
        · exact hxy heq.symm
        · exact hy hmem

private theorem pairwise_insertBySize {P : Type*} (size : P → Nat)
    (x : P) (xs : List P)
    (hxs : xs.Pairwise (fun p q => size p ≤ size q)) :
    (insertBySize size x xs).Pairwise (fun p q => size p ≤ size q) := by
  revert hxs
  induction xs with
  | nil => intro _; simp [insertBySize]
  | cons y ys ih =>
      intro hxs
      rcases List.pairwise_cons.mp hxs with ⟨hy, hys⟩
      by_cases h : size x ≤ size y
      · simp only [insertBySize,ite_eq_left h]
        refine List.pairwise_cons.mpr ⟨?_, hxs⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h
        · exact h.trans (hy z hz)
      · simp only [insertBySize, ite_eq_right h]
        refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
        intro z hz
        rcases (mem_insertBySize size x z ys).mp hz with rfl | hz
        · exact le_of_lt (lt_of_not_ge h)
        · exact hy z hz

private def sortBySize {P : Type*} (size : P → Nat) : List P → List P
  | [] => []
  | x :: xs => insertBySize size x (sortBySize size xs)

private theorem mem_sortBySize {P : Type*} (size : P → Nat)
    (x : P) (xs : List P) : x ∈ sortBySize size xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortBySize]
  | cons y ys ih => simp [sortBySize, mem_insertBySize, ih]

private theorem nodup_sortBySize {P : Type*} (size : P → Nat)
    (xs : List P) (hxs : xs.Nodup) : (sortBySize size xs).Nodup := by
  revert hxs
  induction xs with
  | nil => intro _; simp [sortBySize]
  | cons x xs ih =>
      intro hxs
      rcases List.nodup_cons.mp hxs with ⟨hx, hxs⟩
      apply nodup_insertBySize size x _ (ih hxs)
      simpa only [mem_sortBySize] using hx

private theorem pairwise_sortBySize {P : Type*} (size : P → Nat)
    (xs : List P) : (sortBySize size xs).Pairwise (fun p q => size p ≤ size q) := by
  induction xs with
  | nil => simp [sortBySize]
  | cons x xs ih => exact pairwise_insertBySize size x _ ih

/-- A finite schedule ordered by size, retaining each state exactly once. -/
noncomputable def orderedSchedule {P : Type*} [Finite P] (size : P → Nat) :
    {qs : List P // qs.Nodup ∧ (∀ q, q ∈ qs) ∧
      qs.Pairwise (fun p q => size p ≤ size q)} := by
  classical
  letI := Fintype.ofFinite P
  let qs := (Finset.univ : Finset P).toList
  refine ⟨sortBySize size qs, nodup_sortBySize size qs (Finset.nodup_toList _),
    ?_, pairwise_sortBySize size qs⟩
  intro q
  rw [mem_sortBySize]
  simp [qs]

/-- Assemble the concrete data of the sampler from finite annotated states. -/
noncomputable def Specification.ofAnnotated
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle A E O)
    (size position : Q → Nat) (final : Q)
    (hsize_pos : ∀ q, 0 < size q)
    (haccepts_size : ∀ q t, A.Accepts q t → t.size = size q)
    (hchild_size : ∀ {d : Nat} {a : Sigma} {children : Fin d → Q} {q : Q},
      d ≤ rho → A.transition a children q → ∀ i, size (children i) < size q)
    (hproductive : ∀ q, ∃ t, A.Accepts q t)
    (hfinal_position : position final = 0)
    (hfits : ∀ q, position q + size q ≤ size final)
    (hchild_after : ∀ {d : Nat} {a : Sigma} {children : Fin d → Q} {q : Q},
      d ≤ rho → A.transition a children q → ∀ i, position q < position (children i))
    (hchild_within : ∀ {d : Nat} {a : Sigma} {children : Fin d → Q} {q : Q},
      d ≤ rho → A.transition a children q → ∀ i,
        position (children i) + size (children i) ≤ position q + size q)
    (hsiblings : ∀ {d : Nat} {a : Sigma} {children : Fin d → Q} {q : Q},
      d ≤ rho → A.transition a children q → ∀ i j, i ≠ j →
        position (children i) + size (children i) ≤ position (children j) ∨
        position (children j) + size (children j) ≤ position (children i)) :
    Specification Sigma Q rho := by
  letI : Finite Q := A.finiteStates
  let qs := orderedSchedule size
  exact {
    automaton := A
    equivalence := E
    treeOrder := O
    oracle := oracle
    incoming := incomingAll A
    incoming_sound := fun q τ hτ => (mem_incomingAll A q τ).mp hτ
    incoming_complete := fun q τ hτ => (mem_incomingAll A q τ).mpr hτ
    size := size
    size_pos := hsize_pos
    accepts_size := haccepts_size
    child_size_lt := fun q τ hτ => hchild_size τ.arity_le
      ((mem_incomingAll A q τ).mp hτ)
    schedule := qs.val
    schedule_nodup := qs.property.1
    schedule_complete := qs.property.2.1
    schedule_ordered := qs.property.2.2
    final := final
    productive := hproductive
    position := position
    final_position := hfinal_position
    interval_fits := hfits
    child_after := fun q τ hτ => hchild_after τ.arity_le
      ((mem_incomingAll A q τ).mp hτ)
    child_within := fun q τ hτ => hchild_within τ.arity_le
      ((mem_incomingAll A q τ).mp hτ)
    siblings_separated := fun q τ hτ => hsiblings τ.arity_le
      ((mem_incomingAll A q τ).mp hτ)
  }

end TreeAlgorithm

namespace TreeOccurrence

variable {Sigma : Type u} {Q : Type v} {rho n : Nat}

/-- The state type used by the actual productive occurrence unrolling. -/
abbrev Productive (A : TreeAutomaton Sigma Q rho) (n : Nat) :=
  TreeAutomaton.ProductiveState (unroll A n)

noncomputable def specification
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle (TreeAutomaton.prune (unroll A n)) E O)
    (q : Q) (t : Tree Sigma rho) (ht : A.Accepts q t) (hn : t.size = n) :
    TreeAlgorithm.Specification Sigma (Productive A n) rho := by
  have hnpos : 0 < n := hn ▸ Tree.size_pos t
  let raw : State Q n := State.place q n 0 hnpos (by omega)
  have hraw : (unroll A n).Accepts raw t :=
    (accepts_iff A raw t).2 ⟨ht, hn⟩
  let final : Productive A n := ⟨raw, ⟨t, hraw⟩⟩
  refine TreeAlgorithm.Specification.ofAnnotated
    (TreeAutomaton.prune (unroll A n)) E O oracle
    (fun s => s.val.size.val) (fun s => s.val.position.val) final
    (fun s => s.val.size_pos) ?_ ?_
    (TreeAutomaton.prune_productive (unroll A n)) rfl ?_ ?_ ?_ ?_
  · intro s u hu
    exact accepts_size A (TreeAutomaton.prune_accepts_original _ hu)
  · intro d a children root hd hτ i
    exact child_size_lt A hτ i
  · intro s
    exact s.val.fits
  · intro d a children root hd hτ i
    exact child_after A hτ i
  · intro d a children root hd hτ i
    exact child_within A hτ i
  · intro d a children root hd hτ i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (siblings_before A hτ i j hlt)
    · exact Or.inr (siblings_before A hτ j i hgt)

/-- At the selected final state, the unrolled language is exactly the original
    language at q restricted to size n. -/
theorem specification_accepts_iff
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle (TreeAutomaton.prune (unroll A n)) E O)
    (q : Q) (t : Tree Sigma rho) (ht : A.Accepts q t) (hn : t.size = n)
    (u : Tree Sigma rho) :
    (specification A E O oracle q t ht hn).automaton.Accepts
        (specification A E O oracle q t ht hn).final u ↔
      A.Accepts q u ∧ u.size = n := by
  change (TreeAutomaton.prune (unroll A n)).Accepts _ u ↔ _
  rw [TreeAutomaton.prune_accepts_iff, accepts_iff]
  rfl

end TreeOccurrence

namespace TreeAutomaton

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- Merge final states by copying their incoming root transitions to none.
    All child states are original states tagged with some, so no extra node
    or epsilon transition is added to accepted trees. -/
def mergeFinal (A : TreeAutomaton Sigma Q rho) :
    TreeAutomaton Sigma (Option Q) rho where
  finiteLabels := A.finiteLabels
  finiteStates := by
    let : Finite Q := A.finiteStates
    infer_instance
  transition := fun a children root =>
    ∃ states : Fin _ → Q,
      (∀ i, children i = some (states i)) ∧
      match root with
      | some q => A.transition a states q
      | none => ∃ q, A.final q ∧ A.transition a states q
  final := fun q => q = none

theorem mergeFinal_accepts_original (A : TreeAutomaton Sigma Q rho)
    {q : Option Q} {t : Tree Sigma rho}
    (h : (mergeFinal A).Accepts q t) :
    match q with
    | some q => A.Accepts q t
    | none => t ∈ A.language := by
  have haux :
      (∀ p, q = some p → A.Accepts p t) ∧
        (q = none → t ∈ A.language) := by
    induction h with
    | @node a d hd c children root ht hc ih =>
        obtain ⟨states, hstates, htrans⟩ := ht
        have hchildren : ∀ i, A.Accepts (states i) (c i) := by
          intro i
          exact (ih i).1 (states i) (hstates i)
        constructor
        · intro p hp
          subst root
          exact Accepts.node htrans hchildren
        · intro hp
          subst root
          obtain ⟨p, hfinal, hτ⟩ := htrans
          exact ⟨p, hfinal, Accepts.node hτ hchildren⟩
  cases q with
  | none => exact haux.2 rfl
  | some p => exact haux.1 p rfl

theorem mergeFinal_accepts_some (A : TreeAutomaton Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (h : A.Accepts q t) :
    (mergeFinal A).Accepts (some q) t := by
  induction h with
  | @node a d hd c states root ht hc ih =>
      apply Accepts.node (states := fun i => some (states i))
      · exact ⟨states, fun i => rfl, ht⟩
      · exact ih

theorem mergeFinal_accepts_none (A : TreeAutomaton Sigma Q rho)
    {q : Q} {t : Tree Sigma rho} (hq : A.final q) (h : A.Accepts q t) :
    (mergeFinal A).Accepts none t := by
  cases h with
  | @node a d hd c states root ht hc =>
      apply Accepts.node (states := fun i => some (states i))
      · exact ⟨states, fun i => rfl, q, hq, ht⟩
      · exact fun i => mergeFinal_accepts_some A (hc i)

theorem mergeFinal_accepts_none_iff (A : TreeAutomaton Sigma Q rho)
    (t : Tree Sigma rho) :
    (mergeFinal A).Accepts none t ↔ t ∈ A.language := by
  constructor
  · exact mergeFinal_accepts_original A
  · rintro ⟨q, hq, ht⟩
    exact mergeFinal_accepts_none A hq ht

theorem mergeFinal_language (A : TreeAutomaton Sigma Q rho) :
    (mergeFinal A).language = A.language := by
  ext t
  constructor
  · rintro ⟨q, hq, ht⟩
    have hq' : q = none := hq
    subst q
    exact (mergeFinal_accepts_none_iff A t).mp ht
  · intro ht
    exact ⟨none, rfl, (mergeFinal_accepts_none_iff A t).mpr ht⟩

end TreeAutomaton

namespace TreeOccurrence

variable {Sigma : Type u} {Q : Type v} {rho n : Nat}

/-- The actual productive size/position-unrolled input to the sampler,
    including the single-final-state reduction. -/
noncomputable def languageSpecification
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal A) n)) E O)
    (t : Tree Sigma rho) (ht : t ∈ A.Ln n) :
    TreeAlgorithm.Specification Sigma (Productive (TreeAutomaton.mergeFinal A) n) rho :=
  specification (TreeAutomaton.mergeFinal A) E O oracle none t
    ((TreeAutomaton.mergeFinal_accepts_none_iff A t).mpr ht.1) ht.2

theorem languageSpecification_accepts_iff
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal A) n)) E O)
    (t : Tree Sigma rho) (ht : t ∈ A.Ln n) (u : Tree Sigma rho) :
    (languageSpecification A E O oracle t ht).automaton.Accepts
      (languageSpecification A E O oracle t ht).final u ↔ u ∈ A.Ln n := by
  rw [languageSpecification, specification_accepts_iff,
    TreeAutomaton.mergeFinal_accepts_none_iff]
  rfl

/-- The reduction also preserves the represented equivalence classes exactly. -/
theorem languageSpecification_classes_iff
    (A : TreeAutomaton Sigma Q rho)
    (E : Setoid (Tree Sigma rho)) (O : TreeOrder Sigma rho)
    (oracle : FirstMemberOracle
      (TreeAutomaton.prune (unroll (TreeAutomaton.mergeFinal A) n)) E O)
    (t : Tree Sigma rho) (ht : t ∈ A.Ln n) (g : TreeClass E) :
    ClassAccepted (languageSpecification A E O oracle t ht).automaton E
      (languageSpecification A E O oracle t ht).final g ↔
        ∃ u ∈ A.Ln n, Quotient.mk E u = g := by
  constructor
  · rintro ⟨u, hu, hg⟩
    exact ⟨u, (languageSpecification_accepts_iff A E O oracle t ht u).mp hu, hg⟩
  · rintro ⟨u, hu, hg⟩
    exact ⟨u, (languageSpecification_accepts_iff A E O oracle t ht u).mpr hu, hg⟩

end TreeOccurrence

end EquivalenceCounting
