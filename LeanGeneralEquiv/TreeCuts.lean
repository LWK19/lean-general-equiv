import LeanGeneralEquiv.TreeFrontier
import LeanGeneralEquiv.TreeScaleBounds

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho k : Nat}

open Classical in
noncomputable def stateCut (M : Specification Sigma Q rho)
    (states : Fin k → Q) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) : TreeContext Sigma rho k :=
  if hq : ∃ i, states i = q then .hole (Classical.choose hq)
  else .node (selectedRoot M ht).label (selectedRoot M ht).arity
    (selectedRoot M ht).arity_le (fun i => stateCut M states
      ((selectedRoot M ht).children i) (selectedChildren M ht i)
      (selectedChildren_accepts M ht i))
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
noncomputable def cutActive (M : Specification Sigma Q rho)
    (states : Fin k → Q) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) : Finset Q :=
  if hq : ∃ i, states i = q then {q}
  else Finset.univ.biUnion (fun i => cutActive M states
    ((selectedRoot M ht).children i) (selectedChildren M ht i)
    (selectedChildren_accepts M ht i))
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
theorem cutActive_below (M : Specification Sigma Q rho)
    (states : Fin k → Q) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (p : Q)
    (hp : p ∈ cutActive M states q t ht) : Below M p q := by
  rw [cutActive] at hp
  split_ifs at hp with hq
  · have he := Finset.mem_singleton.mp hp
    subst p
    exact Below.refl _
  · obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact Below.child (selectedRoot M ht) (selectedRoot_mem M ht) i
      (cutActive_below M states _ _ (selectedChildren_accepts M ht i) p hp)
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

open Classical in
theorem cutActive_range (M : Specification Sigma Q rho)
    (states : Fin k → Q) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (p : Q)
    (hp : p ∈ cutActive M states q t ht) : ∃ i, states i = p := by
  rw [cutActive] at hp
  split_ifs at hp with hq
  · simpa only [Finset.mem_singleton.mp hp] using hq
  · obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact cutActive_range M states _ _ (selectedChildren_accepts M ht i) p hp
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem cutActive_children_disjoint (M : Specification Sigma Q rho)
    (states : Fin k → Q) {q : Q} {t : Tree Sigma rho}
    (ht : M.automaton.Accepts q t) :
    ((Finset.univ : Finset (Fin (selectedRoot M ht).arity)) : Set _).PairwiseDisjoint
      (fun i => cutActive M states ((selectedRoot M ht).children i)
        (selectedChildren M ht i) (selectedChildren_accepts M ht i)) := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  exact no_shared_below_children M (selectedRoot_mem M ht) i j hij
    (cutActive_below M states _ _ (selectedChildren_accepts M ht i) p hpi)
    (cutActive_below M states _ _ (selectedChildren_accepts M ht j) p hpj)

open Classical in
theorem stateCut_holeCount (M : Specification Sigma Q rho)
    (states : Fin k → Q) (hinj : Function.Injective states)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) (i : Fin k) :
    (stateCut M states q t ht).holeCount i =
      ∑ p ∈ cutActive M states q t ht, if states i = p then 1 else 0 := by
  rw [stateCut, cutActive]
  split_ifs with hq
  · have hchosen := Classical.choose_spec hq
    have he : i = Classical.choose hq ↔ states i = q := by
      constructor
      · intro h; simpa only [h] using hchosen
      · intro h; exact hinj (h.trans hchosen.symm)
    simp only [TreeContext.holeCount, Finset.sum_singleton, he]
  · change (∑ j, (stateCut M states ((selectedRoot M ht).children j)
        (selectedChildren M ht j) (selectedChildren_accepts M ht j)).holeCount i) = _
    rw [Finset.sum_biUnion (cutActive_children_disjoint M states ht)]
    apply Finset.sum_congr rfl
    intro j hj
    exact stateCut_holeCount M states hinj _ _
      (selectedChildren_accepts M ht j) i
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) _

theorem stateCut_accepts (M : Specification Sigma Q rho)
    (states : Fin k → Q) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) :
    ContextAccepts M.automaton states q (stateCut M states q t ht) := by
  rw [stateCut]
  split_ifs with hq
  · have he := Classical.choose_spec hq
    simpa only [he] using
      (ContextAccepts.hole (A := M.automaton) (states := states) (Classical.choose hq))
  · apply ContextAccepts.node (M.incoming_sound q _ (selectedRoot_mem M ht))
    intro i
    exact stateCut_accepts M states _ _ (selectedChildren_accepts M ht i)
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

def StateIntervalsDisjoint (M : Specification Sigma Q rho) (states : Fin k → Q) : Prop :=
  ∀ i j, i ≠ j →
    M.position (states i) + M.size (states i) ≤ M.position (states j) ∨
      M.position (states j) + M.size (states j) ≤ M.position (states i)

theorem states_eq_of_below (M : Specification Sigma Q rho)
    (states : Fin k → Q) (hsep : StateIntervalsDisjoint M states)
    (i j : Fin k) (hb : Below M (states i) (states j)) : i = j := by
  by_contra hij
  have hw := hb.within
  have hi := M.size_pos (states i)
  have hj := M.size_pos (states j)
  rcases hsep i j hij with h | h <;> omega

open Classical in
theorem cutActive_contains_site (M : Specification Sigma Q rho)
    (states : Fin k → Q) (hsep : StateIntervalsDisjoint M states)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (i : Fin k) (x : CanonicalSite Sigma Q rho)
    (hx : x ∈ TreeProcess.sites (samplingTree M r q t ht))
    (hstate : x.2.1 = states i) : states i ∈ cutActive M states q t ht := by
  classical
  let : DecidableEq (CanonicalSite Sigma Q rho) :=
    fun a b => Classical.propDecidable (a = b)
  rw [cutActive]
  split_ifs with hq
  · obtain ⟨j, hj⟩ := hq
    have hb := samplingTree_support_below M r q t ht (false, x)
      ((TreeProcess.support_mem_iff_decEq _ _ _ _).mp
        ((TreeProcess.mem_support_iff_site _ false x).mpr hx))
    have hb' : Below M (states i) (states j) := by
      simpa only [hstate, hj] using hb
    have hij := states_eq_of_below M states hsep i j hb'
    exact Finset.mem_singleton.mpr (by simpa only [hij] using hj)
  · rw [samplingTree, TreeProcess.sites] at hx
    rcases Finset.mem_insert.mp hx with hroot | hchild
    · subst x
      exact False.elim (hq ⟨i, hstate.symm⟩)
    · obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hchild
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        cutActive_contains_site M states hsep r _ _
          (selectedChildren_accepts M ht j) i x hx hstate⟩
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) j

theorem stateCut_once (M : Specification Sigma Q rho)
    (states : Fin k → Q) (hinj : Function.Injective states)
    (hsep : StateIntervalsDisjoint M states)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (hoccurs : ∀ i, ∃ x ∈ TreeProcess.sites (samplingTree M r q t ht),
      x.2.1 = states i) :
    (stateCut M states q t ht).UsesEachHoleOnce := by
  intro i
  rw [stateCut_holeCount M states hinj]
  have hi : states i ∈ cutActive M states q t ht := by
    obtain ⟨x, hx, he⟩ := hoccurs i
    exact cutActive_contains_site M states hsep r q t ht i x hx he
  rw [Finset.sum_eq_single (states i)]
  · simp
  · intro p hp hpi
    simp [Ne.symm hpi]
  · exact fun hnot => False.elim (hnot hi)

theorem stateCut_plug (M : Specification Sigma Q rho)
    (states : Fin k → Q) (originals : Fin k → Tree Sigma rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (hmatch : ∀ (p : Q) (u : Tree Sigma rho) (hu : M.automaton.Accepts p u),
      Tree.Subtree (samplingTree M r p u hu) (samplingTree M r q t ht) →
      ∀ i, states i = p → originals i = u) :
    (stateCut M states q t ht).plug originals = t := by
  rw [stateCut]
  split_ifs with hq
  · exact hmatch q t ht (Tree.Subtree.refl _) (Classical.choose hq)
      (Classical.choose_spec hq)
  · change Tree.node (selectedRoot M ht).label (selectedRoot M ht).arity
      (selectedRoot M ht).arity_le
      (fun j => (stateCut M states ((selectedRoot M ht).children j)
        (selectedChildren M ht j) (selectedChildren_accepts M ht j)).plug originals) = t
    have hchildren :
        (fun j => (stateCut M states ((selectedRoot M ht).children j)
          (selectedChildren M ht j) (selectedChildren_accepts M ht j)).plug originals) =
        selectedChildren M ht := by
      funext j
      apply stateCut_plug M states originals r _ _ (selectedChildren_accepts M ht j)
      intro p u hu hsub i hi
      apply hmatch p u hu _ i hi
      have hparent : samplingTree M r q t ht =
          Tree.node (r, q, t) (selectedRoot M ht).arity (selectedRoot M ht).arity_le
            (fun j => samplingTree M r ((selectedRoot M ht).children j)
              (selectedChildren M ht j) (selectedChildren_accepts M ht j)) := by
        rw [samplingTree]
      rw [hparent]
      exact Tree.Subtree.child j hsub
    rw [hchildren]
    exact selectedChildren_node M ht
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) j

/-- Extract the actual marked context; all holes retain the fixed original
    canonical subtree, even when this target belongs to a different class. -/
theorem exists_stateCut (M : Specification Sigma Q rho)
    (states : Fin k → Q) (hinj : Function.Injective states)
    (hsep : StateIntervalsDisjoint M states)
    (originals : Fin k → Tree Sigma rho)
    (horiginals : ∀ i, M.automaton.Accepts (states i) (originals i))
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (hsub : ∀ i, Tree.Subtree (samplingTree M r (states i) (originals i) (horiginals i))
      (samplingTree M r q t ht)) :
    ∃ c : TreeContext Sigma rho k,
      ContextAccepts M.automaton states q c ∧ c.UsesEachHoleOnce ∧ c.plug originals = t := by
  refine ⟨stateCut M states q t ht, stateCut_accepts M states q t ht, ?_, ?_⟩
  · apply stateCut_once M states hinj hsep r q t ht
    intro i
    refine ⟨(r, states i, originals i), ?_, rfl⟩
    simpa only [samplingTree_root] using TreeProcess.subtree_root_mem_sites (hsub i)
  · apply stateCut_plug M states originals r q t ht
    intro p u hu hlocal i hi
    have hx := TreeProcess.subtree_root_mem_sites hlocal
    have hy := TreeProcess.subtree_root_mem_sites (hsub i)
    simp only [samplingTree_root] at hx hy
    have he := samplingTree_sites_state_injective M r q t ht hx hy hi.symm
    have htree : u = originals i := congrArg (fun x : CanonicalSite Sigma Q rho => x.2.2) he
    exact htree.symm

end EquivalenceCounting.TreeAlgorithm
