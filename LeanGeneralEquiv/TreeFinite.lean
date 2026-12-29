import LeanGeneralEquiv.TreeConnections

set_option autoImplicit false

open scoped BigOperators

namespace EquivalenceCounting

universe u v

namespace TreeFinite

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- A node contributes its label and its arity. Children are emitted from
    right to left before their parent, so a stack decodes the word. -/
def nodeCode (t : Tree Sigma rho) : List (Sigma × Fin (rho + 1)) :=
  match t with
  | .node a d hd c =>
      (List.ofFn (fun i => nodeCode (c i))).reverse.flatten ++
        [(a, ⟨d, Nat.lt_succ_iff.mpr hd⟩)]
termination_by structural t

private theorem flatMap_eq_flatten_map {A B : Type*}
    (f : A → List B) (xs : List A) : xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem nodeCode_node (a : Sigma) (d : Nat) (hd : d ≤ rho)
    (c : Fin d → Tree Sigma rho) :
    nodeCode (.node a d hd c) =
      ((List.ofFn c).reverse.flatMap nodeCode) ++
        [(a, ⟨d, Nat.lt_succ_iff.mpr hd⟩)] := by
  rw [flatMap_eq_flatten_map, List.map_reverse, List.map_ofFn]
  rfl

def decodeStep (stack : List (Tree Sigma rho))
    (token : Sigma × Fin (rho + 1)) : List (Tree Sigma rho) :=
  if h : token.2.val ≤ stack.length then
    Tree.node token.1 token.2.val (Nat.le_of_lt_succ token.2.isLt)
      (fun i => stack[i.val]'(Nat.lt_of_lt_of_le i.isLt h)) ::
        stack.drop token.2.val
  else stack

private theorem fold_codes
    (trees : List (Tree Sigma rho))
    (h : ∀ t ∈ trees, ∀ stack,
      (nodeCode t).foldl decodeStep stack = t :: stack)
    (stack : List (Tree Sigma rho)) :
    (trees.flatMap nodeCode).foldl decodeStep stack = trees.reverse ++ stack := by
  revert h
  induction trees generalizing stack with
  | nil => intro h; rfl
  | cons t ts ih =>
      intro h
      rw [List.flatMap_cons, List.foldl_append, h t (by simp)]
      rw [ih (t :: stack) (fun t ht => h t (by simp [ht]))]
      simp [List.reverse_cons, List.append_assoc]

theorem decode_nodeCode (t : Tree Sigma rho)
    (stack : List (Tree Sigma rho)) :
    (nodeCode t).foldl decodeStep stack = t :: stack := by
  induction t generalizing stack with
  | node a d hd c ih =>
      have hchildren :
          (((List.ofFn c).reverse).flatMap nodeCode).foldl decodeStep stack =
            List.ofFn c ++ stack := by
        rw [fold_codes]
        · simp
        · intro t ht stack
          have hmem : t ∈ List.ofFn c := List.mem_reverse.mp ht
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
          exact ih i stack
      rw [nodeCode_node, List.foldl_append, hchildren]
      simp only [List.foldl_cons, List.foldl_nil]
      have hlen : d ≤ (List.ofFn c ++ stack).length := by simp
      unfold decodeStep
      rw [dite_eq_left hlen]
      have hfun :
          (fun i : Fin d =>
            (List.ofFn c ++ stack)[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen)) = c := by
        funext i
        simp
      rw [hfun]
      simp

theorem nodeCode_injective : Function.Injective (nodeCode (Sigma := Sigma) (rho := rho)) := by
  intro s t h
  have hf := congrArg (fun code => code.foldl decodeStep []) h
  rw [decode_nodeCode, decode_nodeCode] at hf
  exact (List.cons.inj hf).1

private theorem length_flatMap_eq_sum {A B : Type*}
    (f : A → List B) (xs : List A) :
    (xs.flatMap f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem nodeCode_length (t : Tree Sigma rho) : (nodeCode t).length = t.size := by
  induction t with
  | node a d hd c ih =>
      rw [nodeCode_node]
      change
        ((((List.ofFn c).reverse).flatMap nodeCode) ++
          [(a, (⟨d, Nat.lt_succ_iff.mpr hd⟩ : Fin (rho + 1)))]).length =
        1 + ∑ i : Fin d, (c i).size
      rw [List.length_append, length_flatMap_eq_sum]
      simp only [List.map_reverse, List.sum_reverse, List.map_ofFn,
        List.length_singleton]
      have hmap :
          (fun i : Fin d => (nodeCode (c i)).length) =
            (fun i : Fin d => (c i).size) := funext ih
      change
        (List.ofFn (fun i : Fin d => (nodeCode (c i)).length)).sum + 1 =
          1 + ∑ i : Fin d, (c i).size
      rw [hmap, List.sum_ofFn]
      exact Nat.add_comm _ _

/-- Fixed-size trees embed into fixed-length words over node tokens. -/
def sizedCode (n : Nat) (t : {t : Tree Sigma rho // t.size = n}) :
    Fin n → Sigma × Fin (rho + 1) :=
  fun i => (nodeCode t.val)[i.val]'(by
    simpa only [nodeCode_length, t.property] using i.isLt)

theorem sizedCode_injective (n : Nat) :
    Function.Injective (sizedCode (Sigma := Sigma) (rho := rho) n) := by
  intro s t h
  apply Subtype.ext
  apply nodeCode_injective
  apply List.ext_getElem
  · simp only [nodeCode_length, s.property, t.property]
  · intro i hi hi'
    have hin : i < n := by simpa only [nodeCode_length, s.property] using hi
    exact congrFun h ⟨i, hin⟩

instance sizedFinite [Finite Sigma] (n : Nat) :
    Finite {t : Tree Sigma rho // t.size = n} :=
  Finite.of_injective (sizedCode n) (sizedCode_injective n)

instance boundedFinite [Finite Sigma] (n : Nat) :
    Finite {t : Tree Sigma rho // t.size ≤ n} := by
  apply Finite.of_injective
    (fun t : {t : Tree Sigma rho // t.size ≤ n} =>
      (⟨⟨t.val.size, Nat.lt_succ_iff.mpr t.property⟩, ⟨t.val, rfl⟩⟩ :
        (s : Fin (n + 1)) × {t : Tree Sigma rho // t.size = s.val}))
  intro s t h
  have hv : s.val = t.val := by
    exact congrArg (fun x : (s : Fin (n + 1)) ×
      {t : Tree Sigma rho // t.size = s.val} => x.2.val) h
  exact Subtype.ext hv

open Classical in
noncomputable def treesOfSize [Finite Sigma] (n : Nat) :
    Finset (Tree Sigma rho) := by
  letI : Fintype {t : Tree Sigma rho // t.size = n} := Fintype.ofFinite _
  exact Finset.univ.image (fun t : {t : Tree Sigma rho // t.size = n} => t.val)

theorem mem_treesOfSize [Finite Sigma] (n : Nat) (t : Tree Sigma rho) :
    t ∈ treesOfSize (Sigma := Sigma) (rho := rho) n ↔ t.size = n := by
  classical
  let : Fintype {u : Tree Sigma rho // u.size = n} :=
    Fintype.ofFinite _
  unfold treesOfSize
  constructor
  · intro h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    simpa only [hs] using s.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩

theorem sized_card_le [Finite Sigma] (n : Nat) :
    Nat.card {t : Tree Sigma rho // t.size = n} ≤
      TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho n := by
  let : Fintype Sigma := Fintype.ofFinite Sigma
  let : Fintype {t : Tree Sigma rho // t.size = n} := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective
    (sizedCode (Sigma := Sigma) (rho := rho) n) (sizedCode_injective n)
  simpa only [TreeProcess.Concentration.treeCodeCap,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin] using h

theorem treesOfSize_card [Finite Sigma] (n : Nat) :
    (treesOfSize (Sigma := Sigma) (rho := rho) n).card =
      Nat.card {t : Tree Sigma rho // t.size = n} := by
  classical
  let : Fintype {t : Tree Sigma rho // t.size = n} :=
    Fintype.ofFinite _
  unfold treesOfSize
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  rw [Finset.card_univ]
  exact (Nat.card_eq_fintype_card
    (α := {t : Tree Sigma rho // t.size = n})).symm

theorem treesOfSize_card_le [Finite Sigma] (n : Nat) :
    (treesOfSize (Sigma := Sigma) (rho := rho) n).card ≤
      TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho n := by
  rw [treesOfSize_card]
  exact sized_card_le n

open Classical in
noncomputable def acceptedTrees
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    Finset (Tree Sigma rho) := by
  letI : Finite Sigma := M.automaton.finiteLabels
  exact (treesOfSize (M.size q)).filter (fun t => M.automaton.Accepts q t)

open Classical in
theorem mem_acceptedTrees
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q)
    (t : Tree Sigma rho) :
    t ∈ acceptedTrees M q ↔ M.automaton.Accepts q t := by
  let : Finite Sigma := M.automaton.finiteLabels
  unfold acceptedTrees
  rw [Finset.mem_filter, mem_treesOfSize]
  exact ⟨fun h => h.2, fun h => ⟨M.accepts_size q t h, h⟩⟩

theorem acceptedTrees_nonempty
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    (acceptedTrees M q).Nonempty := by
  obtain ⟨t, ht⟩ := M.productive q
  exact ⟨t, (mem_acceptedTrees M q t).mpr ht⟩

open Classical in
noncomputable def acceptedClasses
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    Finset (TreeClass M.equivalence) :=
  (acceptedTrees M q).image (fun t => Quotient.mk M.equivalence t)

theorem mem_acceptedClasses
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q)
    (g : TreeClass M.equivalence) :
    g ∈ acceptedClasses M q ↔ M.automaton.ClassAccepted M.equivalence q g := by
  simp only [acceptedClasses, Finset.mem_image, mem_acceptedTrees,
    TreeAutomaton.ClassAccepted]

theorem acceptedClasses_card
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    (acceptedClasses M q).card = classCount M.equivalence (acceptedTrees M q) := rfl

open Classical in
theorem acceptedClasses_card_pos
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    0 < (acceptedClasses M q).card := by
  apply Finset.card_pos.mpr
  obtain ⟨t, ht⟩ := acceptedTrees_nonempty M q
  exact ⟨Quotient.mk M.equivalence t,
    Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩

open Classical in
theorem acceptedClasses_card_le
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    (acceptedClasses M q).card ≤
      TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho (M.size q) := by
  let : Finite Sigma := M.automaton.finiteLabels
  calc
    (acceptedClasses M q).card ≤ (acceptedTrees M q).card :=
      Finset.card_image_le
    _ ≤ (treesOfSize (Sigma := Sigma) (rho := rho) (M.size q)).card := by
      apply Finset.card_le_card
      intro t ht
      apply (mem_treesOfSize _ _).mpr
      exact M.accepts_size q t ((mem_acceptedTrees M q t).mp ht)
    _ ≤ _ := treesOfSize_card_le _

theorem acceptedClasses_card_le_global
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q)
    {n : Nat} (hn : M.size q ≤ n) :
    (acceptedClasses M q).card ≤
      TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho n := by
  let : Finite Sigma := M.automaton.finiteLabels
  let : Fintype Sigma := Fintype.ofFinite Sigma
  have hnonempty : Nonempty Sigma := by
    obtain ⟨t, ht⟩ := M.productive q
    cases t with
    | node a d hd c => exact ⟨a⟩
  have hSigma : 0 < Nat.card Sigma := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_pos_iff.mpr hnonempty
  have hbase : 1 ≤ Nat.card Sigma * (rho + 1) :=
    Nat.mul_pos hSigma (Nat.succ_pos rho)
  exact (acceptedClasses_card_le M q).trans (pow_le_pow_right₀ hbase hn)

theorem acceptedClasses_card_le_final
    (M : TreeAlgorithm.Specification Sigma Q rho) (q : Q) :
    (acceptedClasses M q).card ≤
      TreeProcess.Concentration.treeCodeCap (Nat.card Sigma) rho (M.size M.final) := by
  apply acceptedClasses_card_le_global M q
  have h := M.interval_fits q
  omega

end TreeFinite

end EquivalenceCounting
