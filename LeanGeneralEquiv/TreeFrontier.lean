import LeanGeneralEquiv.TreeSamplerBridge
import LeanGeneralEquiv.TreeUniformDependence

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting

universe u v

namespace TreeProcess

variable {I : Type u} {rho : Nat}

open Classical in
noncomputable def sites (t : Tree I rho) : Finset I :=
  match t with
  | .node x d _ c => insert x (Finset.univ.biUnion (fun i : Fin d => sites (c i)))
termination_by structural t

open Classical in
theorem mem_support_iff_site (t : Tree I rho) (b : Bool) (x : I) :
    (b, x) ∈ support t ↔ x ∈ sites t := by
  induction t with
  | node y d hd c ih =>
      cases b <;> simp [support, sites, localCoins, ih]

theorem root_mem_sites (t : Tree I rho) : root t ∈ sites t := by
  cases t with
  | node x d hd c => simp [root, sites]

open Classical in
/-- The first sites of the first tree also occurring in the second tree. -/
noncomputable def commonFrontier (s t : Tree I rho) : Finset (Tree I rho) :=
  match s with
  | .node x d hd c =>
      if x ∈ sites t then {.node x d hd c}
      else Finset.univ.biUnion (fun i : Fin d => commonFrontier (c i) t)
termination_by structural s

open Classical in
theorem commonFrontier_support_subset (s t : Tree I rho)
    (z : Tree I rho) (hz : z ∈ commonFrontier s t) :
    support z ⊆ support s := by
  induction s with
  | node x d hd c ih =>
      unfold commonFrontier at hz
      split_ifs at hz with hx
      · have he := Finset.mem_singleton.mp hz
        subst z
        exact Finset.Subset.refl _
      · obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
        intro δ hδ
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, ih i hz hδ⟩)

open Classical in
theorem commonFrontier_subtree_left (s t : Tree I rho)
    (z : Tree I rho) (hz : z ∈ commonFrontier s t) : Tree.Subtree z s := by
  induction s with
  | node x d hd c ih =>
      unfold commonFrontier at hz
      split_ifs at hz with hx
      · have he := Finset.mem_singleton.mp hz
        subst z
        exact Tree.Subtree.refl _
      · obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
        exact Tree.Subtree.child i (ih i hz)

open Classical in
theorem site_has_subtree (t : Tree I rho) (x : I) (hx : x ∈ sites t) :
    ∃ z, Tree.Subtree z t ∧ root z = x := by
  induction t with
  | node y d hd c ih =>
      rcases Finset.mem_insert.mp hx with hroot | hchild
      · refine ⟨Tree.node y d hd c, Tree.Subtree.refl _, ?_⟩
        exact hroot.symm
      · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hchild
        obtain ⟨z, hz, he⟩ := ih i hx
        exact ⟨z, Tree.Subtree.child i hz, he⟩

open Classical in
theorem subtree_root_mem_sites {s t : Tree I rho} (h : Tree.Subtree s t) :
    root s ∈ sites t := by
  induction h with
  | refl => exact root_mem_sites _
  | child i h ih =>
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, ih⟩)

open Classical in
theorem commonFrontier_root_mem (s t : Tree I rho)
    (z : Tree I rho) (hz : z ∈ commonFrontier s t) :
    root z ∈ sites t := by
  induction s with
  | node x d hd c ih =>
      unfold commonFrontier at hz
      split_ifs at hz with hx
      · have he := Finset.mem_singleton.mp hz
        subst z
        exact hx
      · obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
        exact ih i hz

open Classical in
theorem commonFrontier_valid (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) (z : Tree I rho)
    (hz : z ∈ commonFrontier s t) : WellFormed K z := by
  induction s with
  | node x d hd c ih =>
      cases hs with
      | node hc hr hdj hm =>
          unfold commonFrontier at hz
          split_ifs at hz with hx
          · have he := Finset.mem_singleton.mp hz
            subst z
            exact WellFormed.node hc hr hdj hm
          · obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
            exact ih i (hc i) hz

open Classical in
theorem commonFrontier_disjoint (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) :
    ((commonFrontier s t : Finset (Tree I rho)) : Set (Tree I rho)).PairwiseDisjoint
      (fun z => support z) := by
  induction s with
  | node x d hd c ih =>
      cases hs with
      | node hc hr hdj hm =>
          unfold commonFrontier
          split_ifs with hx
          · intro a ha b hb hab
            have ha' : a = Tree.node x d hd c := Finset.mem_singleton.mp ha
            have hb' : b = Tree.node x d hd c := Finset.mem_singleton.mp hb
            exact False.elim (hab (ha'.trans hb'.symm))
          · intro a ha b hb hab
            obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hb
            by_cases hij : i = j
            · subst j
              exact ih i (hc i) hai hbj hab
            · apply Finset.disjoint_left.mpr
              intro δ hδa hδb
              exact (Finset.disjoint_left.mp (hdj i j hij))
                (commonFrontier_support_subset (c i) t a hai hδa)
                (commonFrontier_support_subset (c j) t b hbj hδb)

open Classical in
theorem commonFrontier_covers (s t : Tree I rho) :
    support s ∩ support t ⊆
      (commonFrontier s t).biUnion (fun z => support z) := by
  induction s with
  | node x d hd c ih =>
      intro δ hδ
      obtain ⟨hδs, hδt⟩ := Finset.mem_inter.mp hδ
      unfold commonFrontier
      split_ifs with hx
      · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_singleton_self _, hδs⟩
      · rcases Finset.mem_union.mp hδs with hlocal | hchild
        · have hδx : δ.2 = x := by
            simp only [localCoins, Finset.mem_insert, Finset.mem_singleton] at hlocal
            rcases hlocal with rfl | rfl <;> rfl
          have hsite := (mem_support_iff_site t δ.1 δ.2).mp hδt
          exact False.elim (hx (by simpa only [hδx] using hsite))
        · obtain ⟨i, hi, hδi⟩ := Finset.mem_biUnion.mp hchild
          obtain ⟨z, hz, hδz⟩ := Finset.mem_biUnion.mp
            (ih i (Finset.mem_inter.mpr ⟨hδi, hδt⟩))
          exact Finset.mem_biUnion.mpr ⟨z,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩, hδz⟩

open Classical in
theorem commonFrontier_shared (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) :
    SharedFrontier K (support s) (support t) (commonFrontier s t) id where
  valid := commonFrontier_valid K s t hs
  disjoint := commonFrontier_disjoint K s t hs
  covers := commonFrontier_covers s t

open Classical in
theorem hatSupport_subset_support (t : Tree I rho) : hatSupport t ⊆ support t := by
  cases t with
  | node x d hd c =>
      intro δ hδ
      rcases Finset.mem_union.mp hδ with hlocal | hchild
      · have he : δ = (false, x) := Finset.mem_singleton.mp hlocal
        subst δ
        exact Finset.mem_union_left _ (by simp [localCoins])
      · exact Finset.mem_union_right _ hchild

open Classical in
theorem commonFrontier_hatShared (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) :
    SharedFrontier K (hatSupport s) (hatSupport t) (commonFrontier s t) id where
  valid := commonFrontier_valid K s t hs
  disjoint := commonFrontier_disjoint K s t hs
  covers := by
    intro δ hδ
    obtain ⟨hs', ht'⟩ := Finset.mem_inter.mp hδ
    exact commonFrontier_covers s t (Finset.mem_inter.mpr
      ⟨hatSupport_subset_support s hs', hatSupport_subset_support t ht'⟩)

open Classical in
theorem root_draw_mem_support (b : Bool) (t : Tree I rho) :
    (b, root t) ∈ support t :=
  (mem_support_iff_site t b (root t)).mpr (root_mem_sites t)

theorem commonFrontier_root_mem_left (s t : Tree I rho)
    (z : Tree I rho) (hz : z ∈ commonFrontier s t) : root z ∈ sites s :=
  (mem_support_iff_site s false (root z)).mp
    (commonFrontier_support_subset s t z hz (root_draw_mem_support false z))

open Classical in
theorem commonFrontier_root_injective (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) :
    Set.InjOn root (commonFrontier s t : Set (Tree I rho)) := by
  intro a ha b hb he
  by_contra hab
  have hdis := commonFrontier_disjoint K s t hs ha hb hab
  apply (Finset.disjoint_left.mp hdis) (root_draw_mem_support false a)
  simpa only [he] using root_draw_mem_support false b

open Classical in
theorem sites_card_le_size (s : Tree I rho) : (sites s).card ≤ s.size := by
  induction s with
  | node x d hd c ih =>
      have hinsert := Finset.card_insert_le x
        (Finset.univ.biUnion (fun i : Fin d => sites (c i)))
      have hchildren :
          (Finset.univ.biUnion (fun i : Fin d => sites (c i))).card ≤
            ∑ i : Fin d, (sites (c i)).card := Finset.card_biUnion_le
      have hsum : (∑ i : Fin d, (sites (c i)).card) ≤
          ∑ i : Fin d, (c i).size := Finset.sum_le_sum (fun i _ => ih i)
      change (insert x (Finset.univ.biUnion (fun i : Fin d => sites (c i)))).card ≤
        1 + ∑ i : Fin d, (c i).size
      omega

open Classical in
theorem commonFrontier_card_le_size (K : Kernel I) (s t : Tree I rho)
    (hs : WellFormed K s) : (commonFrontier s t).card ≤ s.size := by
  have himage : (commonFrontier s t).image root ⊆ sites s := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact commonFrontier_root_mem_left s t z hz
  have hcard : ((commonFrontier s t).image root).card =
      (commonFrontier s t).card :=
    Finset.card_image_iff.mpr (commonFrontier_root_injective K s t hs)
  rw [← hcard]
  exact (Finset.card_le_card himage).trans (sites_card_le_size s)

theorem support_mem_iff_decEq
    {J : Type*} {rho : Nat}
    (d₁ d₂ : DecidableEq J)
    (t : Tree J rho) (δ : Draw J) :
    δ ∈ @support J d₁ rho t ↔
      δ ∈ @support J d₂ rho t := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

theorem wellFormed_iff_decEq
    {J : Type*} {rho : Nat}
    (d₁ d₂ : DecidableEq J)
    (K : Kernel J) (t : Tree J rho) :
    @WellFormed J d₁ rho K t ↔
      @WellFormed J d₂ rho K t := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

theorem sharedFrontier_iff_decEq
    {J L : Type*} {rho : Nat} [DecidableEq L]
    (d₁ d₂ : DecidableEq J)
    (K : Kernel J) (s t : Tree J rho)
    (D : Finset L) (forest : L → Tree J rho) :
    (letI : DecidableEq J := d₁
     SharedFrontier K (support s) (support t) D forest) ↔
    (letI : DecidableEq J := d₂
     SharedFrontier K (support s) (support t) D forest) := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

theorem hatSharedFrontier_iff_decEq
    {J L : Type*} {rho : Nat} [DecidableEq L]
    (d₁ d₂ : DecidableEq J)
    (K : Kernel J) (s t : Tree J rho)
    (D : Finset L) (forest : L → Tree J rho) :
    (letI : DecidableEq J := d₁
     SharedFrontier K (hatSupport s) (hatSupport t) D forest) ↔
    (letI : DecidableEq J := d₂
     SharedFrontier K (hatSupport s) (hatSupport t) D forest) := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  rfl

end TreeProcess

namespace TreeAlgorithm

variable {Sigma : Type u} {Q : Type v} {rho : Nat}

theorem samplingTree_sites_state_injective (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    Set.InjOn (fun x : CanonicalSite Sigma Q rho => x.2.1)
      (TreeProcess.sites (samplingTree M r q t ht) : Set (CanonicalSite Sigma Q rho)) := by
  let : DecidableEq (CanonicalSite Sigma Q rho) :=
    fun a b => Classical.propDecidable (a = b)
  intro x hx y hy heq
  rw [samplingTree, TreeProcess.sites] at hx hy
  rcases Finset.mem_insert.mp hx with hrootx | hchildx
  · subst x
    rcases Finset.mem_insert.mp hy with hrooty | hchildy
    · exact hrooty.symm
    · obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.mp hchildy
      have hmem :=
        (TreeProcess.mem_support_iff_site _ false y).mpr hy
      have hbelow := samplingTree_support_below M r _ _
        (selectedChildren_accepts M ht j) (false, y)
        ((TreeProcess.support_mem_iff_decEq _ _ _ _).mp hmem)
      have hpos := hbelow.within.1
      have hstrict := M.child_after q _ (selectedRoot_mem M ht) j
      change q = y.2.1 at heq
      rw [← heq] at hpos
      omega
  · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hchildx
    rcases Finset.mem_insert.mp hy with hrooty | hchildy
    · subst y
      have hbelow := samplingTree_support_below M r _ _
        (selectedChildren_accepts M ht i) (false, x)
        ((TreeProcess.support_mem_iff_decEq _ _ _ _).mp
        ((TreeProcess.mem_support_iff_site _ false x).mpr hx))
      have hpos := hbelow.within.1
      have hstrict := M.child_after q _ (selectedRoot_mem M ht) i
      change x.2.1 = q at heq
      rw [heq] at hpos
      omega
    · obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.mp hchildy
      by_cases hij : i = j
      · subst j
        exact samplingTree_sites_state_injective M r _ _
          (selectedChildren_accepts M ht i) hx hy heq
      · have hbx := samplingTree_support_below M r _ _
          (selectedChildren_accepts M ht i) (false, x)
          ((TreeProcess.support_mem_iff_decEq _ _ _ _).mp
          ((TreeProcess.mem_support_iff_site _ false x).mpr hx))
        have hby := samplingTree_support_below M r _ _
          (selectedChildren_accepts M ht j) (false, y)
          ((TreeProcess.support_mem_iff_decEq _ _ _ _).mp
          ((TreeProcess.mem_support_iff_site _ false y).mpr hy))
        have hby' : Below M x.2.1 ((selectedRoot M ht).children j) := by
          have hxy : x.2.1 = y.2.1 := heq
          rw [hxy]
          exact hby
        exact False.elim
          (no_shared_below_children M (selectedRoot_mem M ht)
            i j hij hbx hby')
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem samplingTree_size (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    (samplingTree M r q t ht).size = t.size := by
  rw [samplingTree, Tree.size_node]
  have hchildren :
      (∑ i, (samplingTree M r ((selectedRoot M ht).children i)
        (selectedChildren M ht i) (selectedChildren_accepts M ht i)).size) =
      ∑ i, (selectedChildren M ht i).size := by
    apply Finset.sum_congr rfl
    intro i hi
    exact samplingTree_size M r _ _ (selectedChildren_accepts M ht i)
  rw [hchildren]
  exact congrArg Tree.size (selectedChildren_node M ht)
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem samplingFrontier_state_injective (M : Specification Sigma Q rho)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho) :
    Set.InjOn (fun z : Tree (CanonicalSite Sigma Q rho) rho => (TreeProcess.root z).2.1)
      (TreeProcess.commonFrontier (samplingTree M r q t ht) other :
        Set (Tree (CanonicalSite Sigma Q rho) rho)) := by
  intro a ha b hb heq
  apply TreeProcess.commonFrontier_root_injective (canonicalKernel M h hh)
    (samplingTree M r q t ht) other
    ((TreeProcess.wellFormed_iff_decEq _ _ _ _).mp
      (samplingTree_wellFormed M h hh r q t ht))
    ha hb
  exact samplingTree_sites_state_injective M r q t ht
    (TreeProcess.commonFrontier_root_mem_left _ _ a ha)
    (TreeProcess.commonFrontier_root_mem_left _ _ b hb) heq

theorem samplingFrontier_card_le (M : Specification Sigma Q rho)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho) :
    (TreeProcess.commonFrontier (samplingTree M r q t ht) other).card ≤ M.size q := by
  have hc := TreeProcess.commonFrontier_card_le_size (canonicalKernel M h hh)
    (samplingTree M r q t ht) other
    ((TreeProcess.wellFormed_iff_decEq _ _ _ _).mp
      (samplingTree_wellFormed M h hh r q t ht))
  rw [samplingTree_size, M.accepts_size q t ht] at hc
  exact hc

open Classical in
noncomputable def samplingFrontierStates (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho) : Finset Q :=
  (TreeProcess.commonFrontier (samplingTree M r q t ht) other).image
    (fun z => (TreeProcess.root z).2.1)

open Classical in
theorem samplingFrontierStates_card (M : Specification Sigma Q rho)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho) :
    (samplingFrontierStates M r q t ht other).card =
      (TreeProcess.commonFrontier (samplingTree M r q t ht) other).card :=
  Finset.card_image_iff.mpr (samplingFrontier_state_injective M h hh r q t ht other)

theorem samplingFrontier_below (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho)
    (z : Tree (CanonicalSite Sigma Q rho) rho)
    (hz : z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht) other) :
    Below M (TreeProcess.root z).2.1 q := by
  apply samplingTree_support_below M r q t ht (false, TreeProcess.root z)
  exact (TreeProcess.support_mem_iff_decEq _ _ _ _).mp
    (TreeProcess.commonFrontier_support_subset _ _ z hz
      (TreeProcess.root_draw_mem_support false z))

open Classical in
theorem samplingFrontier_intervals_disjoint (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho)
    (a b : Tree (CanonicalSite Sigma Q rho) rho)
    (ha : a ∈ TreeProcess.commonFrontier (samplingTree M r q t ht) other)
    (hb : b ∈ TreeProcess.commonFrontier (samplingTree M r q t ht) other)
    (hab : a ≠ b) :
    M.position (TreeProcess.root a).2.1 + M.size (TreeProcess.root a).2.1 ≤
        M.position (TreeProcess.root b).2.1 ∨
      M.position (TreeProcess.root b).2.1 + M.size (TreeProcess.root b).2.1 ≤
        M.position (TreeProcess.root a).2.1 := by
  rw [samplingTree, TreeProcess.commonFrontier] at ha hb
  split_ifs at ha hb with hroot
  · have hae := Finset.mem_singleton.mp ha
    have hbe := Finset.mem_singleton.mp hb
    exact False.elim (hab (hae.trans hbe.symm))
  · obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, hj, hbj⟩ := Finset.mem_biUnion.mp hb
    by_cases hij : i = j
    · subst j
      exact samplingFrontier_intervals_disjoint M r _ _
        (selectedChildren_accepts M ht i) other a b hai hbj hab
    · have hba := (samplingFrontier_below M r _ _
        (selectedChildren_accepts M ht i) other a hai).within
      have hbb := (samplingFrontier_below M r _ _
        (selectedChildren_accepts M ht j) other b hbj).within
      rcases M.siblings_separated q _ (selectedRoot_mem M ht) i j hij with h | h
      · left; omega
      · right; omega
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem samplingTree_eq_of_root_eq (M : Specification Sigma Q rho)
    (r r' : Nat) (q q' : Q) (t t' : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (ht' : M.automaton.Accepts q' t')
    (he : TreeProcess.root (samplingTree M r q t ht) =
      TreeProcess.root (samplingTree M r' q' t' ht')) :
    samplingTree M r q t ht = samplingTree M r' q' t' ht' := by
  simp only [samplingTree_root, Prod.mk.injEq] at he
  obtain ⟨hr, hq, htree⟩ := he
  subst r'
  subst q'
  subst t'
  rfl

theorem samplingTree_subtree_canonical (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (z : Tree (CanonicalSite Sigma Q rho) rho)
    (hz : Tree.Subtree z (samplingTree M r q t ht)) :
    ∃ (p : Q) (u : Tree Sigma rho) (hu : M.automaton.Accepts p u),
      z = samplingTree M r p u hu := by
  rw [samplingTree] at hz
  cases hz with
  | refl =>
      refine ⟨q, t, ht, ?_⟩
      rw [samplingTree]
  | child i hz =>
      exact samplingTree_subtree_canonical M r _ _
        (selectedChildren_accepts M ht i) z hz
termination_by M.size q
decreasing_by exact M.child_size_lt q _ (selectedRoot_mem M ht) i

theorem samplingTree_site_subtree (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (x : CanonicalSite Sigma Q rho)
    (hx : x ∈ TreeProcess.sites (samplingTree M r q t ht)) :
    ∃ ha : M.automaton.Accepts x.2.1 x.2.2,
      Tree.Subtree (samplingTree M r x.2.1 x.2.2 ha) (samplingTree M r q t ht) := by
  obtain ⟨z, hz, hroot⟩ := TreeProcess.site_has_subtree _ _ hx
  obtain ⟨p, u, hu, hze⟩ := samplingTree_subtree_canonical M r q t ht z hz
  have he : (r, p, u) = x := by
    simpa only [hze, samplingTree_root] using hroot
  cases he
  exact ⟨hu, by simpa only [hze] using hz⟩

theorem samplingTree_site_accepts (M : Specification Sigma Q rho)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (x : CanonicalSite Sigma Q rho)
    (hx : x ∈ TreeProcess.sites (samplingTree M r q t ht)) :
    M.automaton.Accepts x.2.1 x.2.2 :=
  Classical.choose (samplingTree_site_subtree M r q t ht x hx)

theorem samplingFrontier_subtree_right (M : Specification Sigma Q rho)
    (r : Nat) (q q' : Q) (t t' : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (ht' : M.automaton.Accepts q' t')
    (z : Tree (CanonicalSite Sigma Q rho) rho)
    (hz : z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht)
      (samplingTree M r q' t' ht')) :
    Tree.Subtree z (samplingTree M r q' t' ht') := by
  have hzleft := TreeProcess.commonFrontier_subtree_left _ _ z hz
  have hzsite := TreeProcess.commonFrontier_root_mem _ _ z hz
  obtain ⟨p, u, hu, hze⟩ := samplingTree_subtree_canonical M r q t ht z hzleft
  obtain ⟨w, hw, hroot⟩ := TreeProcess.site_has_subtree _ _ hzsite
  obtain ⟨p', u', hu', hwe⟩ := samplingTree_subtree_canonical M r q' t' ht' w hw
  have heq : w = z := by
    rw [hwe, hze]
    apply samplingTree_eq_of_root_eq M r r p' p u' u hu' hu
    simpa only [hwe, hze] using hroot
  simpa only [heq] using hw

open Classical in
theorem frozenMember_dependent (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q q' : Q) (t t' : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (ht' : M.automaton.Accepts q' t')
    (hf : IsFirstMember M.automaton M.equivalence M.treeOrder q t)
    (hf' : IsFirstMember M.automaton M.equivalence M.treeOrder q' t') :
    (law : Measure (Outcome Sigma Q rho)).real
        {ω | frozenMember M h ω r q t ∧ frozenMember M h ω r q' t'} ≤
      1 / (h q * h q') *
        ∏ z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht)
          (samplingTree M r q' t' ht'), h (TreeProcess.root z).2.1 := by
  have he : {ω | frozenMember M h ω r q t ∧ frozenMember M h ω r q' t'} =
      uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r q t ht)) ∩
      uniformEvent (canonicalKernel M h hh) (selectedIndex M)
        (TreeProcess.support (samplingTree M r q' t' ht')) := by
    ext ω
    exact and_congr (frozenMember_iff_uniformEvent M hcongr h hh ω r q t ht hf)
      (frozenMember_iff_uniformEvent M hcongr h hh ω r q' t' ht' hf')
  rw [he]
  have hb := uniform_dependent (canonicalKernel M h hh) (selectedIndex M)
    (samplingTree M r q t ht) (samplingTree M r q' t' ht')
    (samplingTree_wellFormed M h hh r q t ht)
    (samplingTree_wellFormed M h hh r q' t' ht')
    (TreeProcess.commonFrontier (samplingTree M r q t ht)
      (samplingTree M r q' t' ht')) id
    ((TreeProcess.sharedFrontier_iff_decEq _ _
      (canonicalKernel M h hh)
      (samplingTree M r q t ht)
      (samplingTree M r q' t' ht')
      (TreeProcess.commonFrontier (samplingTree M r q t ht)
        (samplingTree M r q' t' ht')) id).mp
      (TreeProcess.commonFrontier_shared (canonicalKernel M h hh) _ _
        ((TreeProcess.wellFormed_iff_decEq _ _ _ _).mp
          (samplingTree_wellFormed M h hh r q t ht))))
  simpa only [canonicalKernel, samplingTree_root, id_eq] using hb

theorem fixedEnvironment_dependent (M : Specification Sigma Q rho)
    (hcongr : TreeCongruence M.equivalence)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q q' : Q) (t t' : Tree Sigma rho)
    (ht : M.automaton.Accepts q t) (ht' : M.automaton.Accepts q' t')
    (hf : IsFirstMember M.automaton M.equivalence M.treeOrder q t)
    (hf' : IsFirstMember M.automaton M.equivalence M.treeOrder q' t') :
    (law : Measure (Outcome Sigma Q rho)).real
        {ω | t ∈ (fixedEnvironment M P ω h q).S r ∧
          t' ∈ (fixedEnvironment M P ω h q').S r} ≤
      1 / (h q * h q') *
        ∏ z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht)
          (samplingTree M r q' t' ht'), h (TreeProcess.root z).2.1 := by
  have he : {ω | t ∈ (fixedEnvironment M P ω h q).S r ∧
          t' ∈ (fixedEnvironment M P ω h q').S r} =
      {ω | frozenMember M h ω r q t ∧ frozenMember M h ω r q' t'} := by
    ext ω
    exact and_congr (fixedEnvironment_member_iff M P h ω q r t)
      (fixedEnvironment_member_iff M P h ω q' r t')
  rw [he]
  exact frozenMember_dependent M hcongr h hh r q q' t t' ht ht' hf hf'

end TreeAlgorithm

end EquivalenceCounting
