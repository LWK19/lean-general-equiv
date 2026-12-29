import LeanGeneralEquiv.TreeFixedMoments
import LeanGeneralEquiv.TreeCuts
import LeanGeneralEquiv.TreeFrontier
import LeanGeneralEquiv.TreeCanonicalBank
import LeanGeneralEquiv.TreeScaleBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting.TreeDependenceSum

universe u v

variable {G : Type u} {Z : Type v}

/-- The contribution of scales equal to one disappears from the product. -/
theorem prod_eq_active (s : Finset Z) (R : Z → ℝ)
    (hR : ∀ z ∈ s, 1 ≤ R z) :
    (∏ z ∈ s, R z) = ∏ z ∈ s.filter (fun z => 1 < R z), R z := by
  symm
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro z hz hznot
  have hnot : ¬ 1 < R z := by
    intro h
    exact hznot (Finset.mem_filter.mpr ⟨hz, h⟩)
  exact le_antisymm (le_of_not_gt hnot) (hR z hz)

open Classical in
/-- Regroup a finite sum by its frontier, counting each input once. -/
theorem sum_by_frontier
    (bank : Finset G) (sites : Finset Z) (frontier : G → Finset Z)
    (weight : Finset Z → ℝ)
    (hsub : ∀ g ∈ bank, frontier g ⊆ sites) :
    (∑ g ∈ bank, weight (frontier g)) =
      ∑ U ∈ sites.powerset,
        ((bank.filter (fun g => frontier g = U)).card : ℝ) * weight U := by
  calc
    (∑ g ∈ bank, weight (frontier g)) =
        ∑ g ∈ bank, ∑ U ∈ sites.powerset,
          if frontier g = U then weight U else 0 := by
      apply Finset.sum_congr rfl
      intro g hg
      have hmem : frontier g ∈ sites.powerset :=
        Finset.mem_powerset.mpr (hsub g hg)
      symm
      calc
        (∑ U ∈ sites.powerset,
          if frontier g = U then weight U else 0) =
            (if frontier g = frontier g then weight (frontier g) else 0) := by
          apply Finset.sum_eq_single (frontier g)
          · intro U hU hne
            exact ite_eq_right (Ne.symm hne)
          · intro hnot
            exact False.elim (hnot hmem)
        _ = weight (frontier g) := ite_eq_left rfl
    _ = ∑ U ∈ sites.powerset, ∑ g ∈ bank,
          if frontier g = U then weight U else 0 := Finset.sum_comm
    _ = ∑ U ∈ sites.powerset,
        ((bank.filter (fun g => frontier g = U)).card : ℝ) * weight U := by
      apply Finset.sum_congr rfl
      intro U hU
      rw [← Finset.sum_filter]
      simp

/-- Product growth and the small-scale bound for one fixed frontier. -/
theorem one_frontier_bound
    (group : Finset G) (U : Finset Z) (R C : Z → ℝ)
    (n : Nat) (A B Cq : ℝ)
    (hn : 0 < n) (hB : 0 < B)
    (hR : ∀ z ∈ U, 0 ≤ R z)
    (hsmall : ∀ z ∈ U, R z ≤ C z / ((n : ℝ) * B))
    (hgrowth : (group.card : ℝ) * (∏ z ∈ U, C z) ≤
      A * B ^ U.card * Cq) :
    (group.card : ℝ) * (∏ z ∈ U, R z) ≤
      A * Cq * (1 / (n : ℝ)) ^ U.card := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprod : (∏ z ∈ U, R z) ≤
      ∏ z ∈ U, C z / ((n : ℝ) * B) :=
    Finset.prod_le_prod₀ hR hsmall
  calc
    (group.card : ℝ) * (∏ z ∈ U, R z) ≤
        (group.card : ℝ) * (∏ z ∈ U, C z / ((n : ℝ) * B)) :=
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = ((group.card : ℝ) * (∏ z ∈ U, C z)) /
        (((n : ℝ) * B) ^ U.card) := by
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const]
      ring
    _ ≤ (A * B ^ U.card * Cq) / (((n : ℝ) * B) ^ U.card) :=
      div_le_div_of_nonneg_right hgrowth (pow_pos (mul_pos hnR hB) _).le
    _ = A * Cq * (1 / (n : ℝ)) ^ U.card := by
      rw [mul_pow, div_pow]
      field_simp [ne_of_gt hnR, ne_of_gt hB]
      ; ring

/-- There are at most size n possible marked sites in the fixed tree. -/
theorem powerset_weight_le_exp
    (sites : Finset Z) (n : Nat) (hn : 0 < n) (hcard : sites.card ≤ n) :
    (∑ U ∈ sites.powerset, (1 / (n : ℝ)) ^ U.card) ≤ Real.exp 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ 1 / (n : ℝ) := (one_div_pos.mpr hnR).le
  have hbase : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    simpa only [add_comm] using Real.add_one_le_exp (1 / (n : ℝ))
  have hp : ∀ k : Nat, (1 + 1 / (n : ℝ)) ^ k ≤
      Real.exp (1 / (n : ℝ)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        exact mul_le_mul ih hbase (by positivity) (by positivity)
  have hcast : (sites.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  calc
    (∑ U ∈ sites.powerset, (1 / (n : ℝ)) ^ U.card) =
        (1 + 1 / (n : ℝ)) ^ sites.card := by
      simpa only [Finset.prod_const] using
        (Finset.prod_one_add (f := fun _ : Z => (1 / (n : ℝ))) sites).symm
    _ ≤ Real.exp (1 / (n : ℝ)) ^ sites.card := hp _
    _ = Real.exp ((sites.card : ℝ) * (1 / (n : ℝ))) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have hd : (sites.card : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_iff₀ hnR).mpr (by simpa only [one_mul] using hcast)
      simpa only [div_eq_mul_inv, one_mul] using hd

open Classical in
/-- The finite-fiber summation argument. The growth premise is precisely the
    per-fiber application of ProductGrowthBound, before any probability bound. -/
theorem weighted_frontier_sum
    (bank : Finset G) (sites : Finset Z) (frontier : G → Finset Z)
    (R C : Z → ℝ) (n : Nat) (A B Cq : ℝ)
    (hn : 0 < n) (hA : 0 ≤ A) (hB : 0 < B) (hCq : 0 ≤ Cq)
    (hcard : sites.card ≤ n)
    (hsub : ∀ g ∈ bank, frontier g ⊆ sites)
    (hR : ∀ z ∈ sites, 0 ≤ R z)
    (hsmall : ∀ z ∈ sites, R z ≤ C z / ((n : ℝ) * B))
    (hgrowth : ∀ U ∈ sites.powerset,
      ((bank.filter (fun g => frontier g = U)).card : ℝ) * (∏ z ∈ U, C z) ≤
        A * B ^ U.card * Cq) :
    (∑ g ∈ bank, ∏ z ∈ frontier g, R z) ≤ Real.exp 1 * A * Cq := by
  rw [sum_by_frontier bank sites frontier (fun U => ∏ z ∈ U, R z) hsub]
  calc
    (∑ U ∈ sites.powerset,
        ((bank.filter (fun g => frontier g = U)).card : ℝ) * (∏ z ∈ U, R z)) ≤
      ∑ U ∈ sites.powerset, A * Cq * (1 / (n : ℝ)) ^ U.card := by
        apply Finset.sum_le_sum
        intro U hU
        have hUs := Finset.mem_powerset.mp hU
        exact one_frontier_bound _ U R C n A B Cq hn hB
          (fun z hz => hR z (hUs hz))
          (fun z hz => hsmall z (hUs hz)) (hgrowth U hU)
    _ = A * Cq * (∑ U ∈ sites.powerset, (1 / (n : ℝ)) ^ U.card) := by
      rw [Finset.mul_sum]
    _ ≤ A * Cq * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (powerset_weight_le_exp sites n hn hcard)
        (mul_nonneg hA hCq)
    _ = Real.exp 1 * A * Cq := by ring

end EquivalenceCounting.TreeDependenceSum

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
theorem classCount_eq_card_of_canonical_subset
    (M : Specification Sigma Q rho) (q : Q)
    (Y : Finset (Tree Sigma rho)) (hY : Y ⊆ canonicalBank M q) :
    classCount M.equivalence Y = Y.card := by
  unfold classCount
  apply Finset.card_image_of_injOn
  intro s hs t ht heq
  exact firstMember_unique M.automaton M.equivalence M.treeOrder
    ((mem_canonicalBank M q s).mp (hY hs))
    ((mem_canonicalBank M q t).mp (hY ht)) (Quotient.exact heq)

theorem stateClassCount_eq_canonicalBank_card
    (M : Specification Sigma Q rho) (q : Q) :
    stateClassCount M q = (canonicalBank M q).card := by
  rw [canonicalBank_card]
  rfl

/-- Product growth for a fiber of canonical accepted representatives. -/
theorem canonical_context_product_growth
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {q : Q} {k : Nat} (states : Fin k → Q)
    (classes : Fin k → TreeClass M.equivalence)
    (Y : Finset (Tree Sigma rho)) (hY : Y ⊆ canonicalBank M q)
    (contexts : Tree Sigma rho → TreeContext Sigma rho k)
    (originals : Tree Sigma rho → Fin k → Tree Sigma rho)
    (hcontext : ∀ y ∈ Y, ContextAccepts M.automaton states q (contexts y))
    (honce : ∀ y ∈ Y, (contexts y).UsesEachHoleOnce)
    (hrecover : ∀ y ∈ Y, (contexts y).plug (originals y) = y)
    (horiginal : ∀ y ∈ Y, ∀ i,
      M.automaton.Accepts (states i) (originals y i))
    (hclass : ∀ y ∈ Y, ∀ i,
      Quotient.mk M.equivalence (originals y i) = classes i) :
    (Y.card : ℝ) * (∏ i, (stateClassCount M (states i) : ℝ)) ≤
      A (M.size q) * B (M.size q) ^ k * (stateClassCount M q : ℝ) := by
  have h := context_product_growth M hgrowth states classes Y contexts originals
    (fun y hy => ((mem_canonicalBank M q y).mp (hY hy)).1)
    hcontext honce hrecover horiginal hclass
  rw [classCount_eq_card_of_canonical_subset M q Y hY] at h
  exact h

end EquivalenceCounting.TreeAlgorithm

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

noncomputable def activeSites (_ : Specification Sigma Q rho) (h : Q → ℝ)
    (s : Tree (CanonicalSite Sigma Q rho) rho) : Finset (CanonicalSite Sigma Q rho) :=
  (TreeProcess.sites s).filter (fun x => 1 < h x.2.1)

open Classical in
noncomputable def activeSharedSites (_ : Specification Sigma Q rho) (h : Q → ℝ)
    (s t : Tree (CanonicalSite Sigma Q rho) rho) : Finset (CanonicalSite Sigma Q rho) :=
  ((TreeProcess.commonFrontier s t).image TreeProcess.root).filter
    (fun x => 1 < h x.2.1)

open Classical in
theorem activeSharedSites_subset (M : Specification Sigma Q rho) (h : Q → ℝ)
    (s t : Tree (CanonicalSite Sigma Q rho) rho) :
    activeSharedSites M h s t ⊆ activeSites M h s := by
  intro x hx
  obtain ⟨hx, hactive⟩ := Finset.mem_filter.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_filter.mpr
    ⟨TreeProcess.commonFrontier_root_mem_left s t z hz, hactive⟩

theorem activeSites_card_le (M : Specification Sigma Q rho) (h : Q → ℝ)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t) :
    (activeSites M h (samplingTree M r q t ht)).card ≤ M.size q := by
  apply (Finset.card_filter_le _ _).trans
  have hs := TreeProcess.sites_card_le_size (samplingTree M r q t ht)
  simpa only [samplingTree_size, M.accepts_size q t ht] using hs

open Classical in
theorem frontier_product_eq_activeSites
    (M : Specification Sigma Q rho) (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (other : Tree (CanonicalSite Sigma Q rho) rho) :
    (∏ z ∈ TreeProcess.commonFrontier (samplingTree M r q t ht) other,
        h (TreeProcess.root z).2.1) =
      ∏ x ∈ activeSharedSites M h (samplingTree M r q t ht) other, h x.2.1 := by
  let F := TreeProcess.commonFrontier (samplingTree M r q t ht) other
  have hinj := TreeProcess.commonFrontier_root_injective (canonicalKernel M h hh)
    (samplingTree M r q t ht) other
    ((TreeProcess.wellFormed_iff_decEq _ _ _ _).mp
      (samplingTree_wellFormed M h hh r q t ht))
  have heq : (∏ z ∈ F, h (TreeProcess.root z).2.1) =
      ∏ x ∈ F.image TreeProcess.root, h x.2.1 := by
    symm
    apply Finset.prod_image
    exact hinj
  rw [heq]
  apply TreeDependenceSum.prod_eq_active
  intro x hx
  exact (one_le_normalizer M (scaleEnvironment h) x.2.1).trans (hh x.2.1)

open Classical in
/-- A total frontier key; the unused branch is outside the accepted bank. -/
noncomputable def partnerFrontier
    (M : Specification Sigma Q rho) (h : Q → ℝ) (r : Nat)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (u : Tree Sigma rho) : Finset (CanonicalSite Sigma Q rho) :=
  if hu : M.automaton.Accepts q u then
    activeSharedSites M h (samplingTree M r q t ht) (samplingTree M r q u hu)
  else ∅

theorem partnerFrontier_subset
    (M : Specification Sigma Q rho) (h : Q → ℝ) (r : Nat)
    (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (u : Tree Sigma rho) :
    partnerFrontier M h r q t ht u ⊆ activeSites M h (samplingTree M r q t ht) := by
  unfold partnerFrontier
  split_ifs with hu
  · exact activeSharedSites_subset M h _ _
  · exact Finset.empty_subset _

end EquivalenceCounting.TreeAlgorithm

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
private theorem sharedSite_subtree
    (M : Specification Sigma Q rho) (r : Nat) (q q' : Q)
    (t t' : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (ht' : M.automaton.Accepts q' t') (x : CanonicalSite Sigma Q rho)
    (hx : x ∈ (TreeProcess.commonFrontier (samplingTree M r q t ht)
      (samplingTree M r q' t' ht')).image TreeProcess.root) :
    ∃ hu : M.automaton.Accepts x.2.1 x.2.2,
      Tree.Subtree (samplingTree M r x.2.1 x.2.2 hu) (samplingTree M r q' t' ht') := by
  obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
  obtain ⟨p, u, hu, hze⟩ := samplingTree_subtree_canonical M r q t ht z
    (TreeProcess.commonFrontier_subtree_left _ _ z hz)
  have he : (r, p, u) = x := by
    simpa only [hze, samplingTree_root] using hzx
  rcases x with ⟨rx, px, ux⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨hr, hp, huEq⟩ := he
  subst rx
  subst px
  subst ux
  refine ⟨hu, ?_⟩
  simpa only [hze] using
    samplingFrontier_subtree_right M r q q' t t' ht ht' z hz

open Classical in
/-- Each actual frontier fiber satisfies the quantitative product-growth bound.
    The marked contexts are constructed from the canonical accepting runs. -/
theorem partnerFrontier_fiber_growth
    (M : Specification Sigma Q rho) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    (h : Q → ℝ) (r : Nat) (q : Q) (t : Tree Sigma rho)
    (ht : M.automaton.Accepts q t)
    (bank : Finset (Tree Sigma rho)) (hbank : bank ⊆ canonicalBank M q)
    (U : Finset (CanonicalSite Sigma Q rho)) :
    (((bank.filter (fun u => partnerFrontier M h r q t ht u = U)).card : Nat) : ℝ) *
        (∏ x ∈ U, (stateClassCount M x.2.1 : ℝ)) ≤
      A (M.size q) * B (M.size q) ^ U.card * (stateClassCount M q : ℝ) := by
  let Y := bank.filter (fun u => partnerFrontier M h r q t ht u = U)
  by_cases hempty : Y = ∅
  · change (Y.card : ℝ) * _ ≤ _
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    have hA : 0 ≤ A (M.size q) := (zero_le_one.trans (hgrowth.1 _))
    have hB : 0 ≤ B (M.size q) := (zero_le_one.trans (hgrowth.2.1 _))
    positivity
  obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hY : Y ⊆ canonicalBank M q :=
    (Finset.filter_subset _ _).trans hbank
  have hacc : ∀ y ∈ Y, M.automaton.Accepts q y :=
    fun y hy => ((mem_canonicalBank M q y).mp (hY hy)).1
  have hkey : ∀ (y : Tree Sigma rho) (hy : y ∈ Y),
      U = activeSharedSites M h (samplingTree M r q t ht)
        (samplingTree M r q y (hacc y hy)) := by
    intro y hy
    have he := (Finset.mem_filter.mp hy).2
    simpa only [partnerFrontier, dite_eq_left (hacc y hy)] using he.symm
  let K := {x : CanonicalSite Sigma Q rho // x ∈ U}
  let k := Fintype.card K
  let e : K ≃ Fin k := Fintype.equivFin K
  let site : Fin k → CanonicalSite Sigma Q rho := fun i => (e.symm i).val
  let states : Fin k → Q := fun i => (site i).2.1
  let originals : Fin k → Tree Sigma rho := fun i => (site i).2.2
  have hsite : ∀ i, site i ∈ U := fun i => (e.symm i).property
  have hsiteinj : Function.Injective site := by
    intro i j he
    apply e.symm.injective
    exact Subtype.ext he
  have hshared : ∀ (y : Tree Sigma rho) (hy : y ∈ Y), ∀ i,
      site i ∈ activeSharedSites M h (samplingTree M r q t ht)
        (samplingTree M r q y (hacc y hy)) := by
    intro y hy i
    rw [← hkey y hy]
    exact hsite i
  have hdata : ∀ (y : Tree Sigma rho) (hy : y ∈ Y), ∀ i,
      ∃ hu : M.automaton.Accepts (states i) (originals i),
        Tree.Subtree (samplingTree M r (states i) (originals i) hu)
          (samplingTree M r q y (hacc y hy)) := by
    intro y hy i
    exact sharedSite_subtree M r q q t y ht (hacc y hy) (site i)
      (Finset.mem_filter.mp (hshared y hy i)).1
  have horiginals : ∀ i, M.automaton.Accepts (states i) (originals i) :=
    fun i => Classical.choose (hdata y₀ hy₀ i)
  have hsrc : ∀ i, site i ∈ TreeProcess.sites (samplingTree M r q t ht) := by
    intro i
    exact (Finset.mem_filter.mp
      (activeSharedSites_subset M h _ _ (hshared y₀ hy₀ i))).1
  have hstates : Function.Injective states := by
    intro i j hij
    apply hsiteinj
    exact samplingTree_sites_state_injective M r q t ht (hsrc i) (hsrc j) hij
  have hsep : StateIntervalsDisjoint M states := by
    intro i j hij
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp
      (Finset.mem_filter.mp (hshared y₀ hy₀ i)).1
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp
      (Finset.mem_filter.mp (hshared y₀ hy₀ j)).1
    have hab : a ≠ b := by
      intro he
      apply hij
      apply hsiteinj
      exact hae.symm.trans ((congrArg TreeProcess.root he).trans hbe)
    have hs := samplingFrontier_intervals_disjoint M r q t ht
      (samplingTree M r q y₀ (hacc y₀ hy₀)) a b ha hb hab
    simpa only [hae, hbe, states] using hs
  have hcuts : ∀ y ∈ Y, ∃ c : TreeContext Sigma rho k,
      ContextAccepts M.automaton states q c ∧ c.UsesEachHoleOnce ∧ c.plug originals = y := by
    intro y hy
    apply exists_stateCut M states hstates hsep originals horiginals r q y (hacc y hy)
    intro i
    exact Classical.choose_spec (hdata y hy i)
  let contexts : Tree Sigma rho → TreeContext Sigma rho k := fun y =>
    if hy : y ∈ Y then Classical.choose (hcuts y hy) else TreeContext.ofTree y
  have hb := canonical_context_product_growth M hgrowth states
    (fun i => Quotient.mk M.equivalence (originals i)) Y hY contexts (fun _ => originals)
    (by intro y hy; simpa only [contexts, dite_eq_left hy]
    using (Classical.choose_spec (hcuts y hy)).1)
    (by intro y hy; simpa only [contexts, dite_eq_left hy]
    using (Classical.choose_spec (hcuts y hy)).2.1)
    (by intro y hy; simpa only [contexts, dite_eq_left hy]
    using (Classical.choose_spec (hcuts y hy)).2.2)
    (fun _ _ i => horiginals i) (by intros; rfl)
  have hk : k = U.card := by simp only [k, K, Fintype.card_coe]
  have hp : (∏ i : Fin k, (stateClassCount M (states i) : ℝ)) =
      ∏ x ∈ U, (stateClassCount M x.2.1 : ℝ) := by
    apply Finset.prod_bij (fun i _ => site i)
    · intro i hi
      exact hsite i
    · intro i hi j hj he
      exact hsiteinj he
    · intro x hx
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp only [site, Equiv.symm_apply_apply]
    · intro i hi
      rfl
  rw [hp, hk] at hb
  exact hb

end EquivalenceCounting.TreeAlgorithm

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

/-- Actual canonical-tree dependence sum. No fiber bound or context is assumed:
    partnerFrontier_fiber_growth constructs the contexts and applies growth. -/
theorem partnerFrontier_sum_bound
    (M : Specification Sigma Q rho) {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : M.automaton.Accepts q t)
    (bank : Finset (Tree Sigma rho)) (hbank : bank ⊆ canonicalBank M q)
    (n : Nat) (A B : ℝ) (hn : 0 < n) (hsize : M.size q ≤ n)
    (hA : growthA (M.size q) ≤ A) (hB : growthB (M.size q) ≤ B)
    (hscale : ∀ z, h z = 1 ∨ h z ≤ (stateClassCount M z : ℝ) / ((n : ℝ) * B)) :
    (∑ u ∈ bank, ∏ x ∈ partnerFrontier M h r q t ht u, h x.2.1) ≤
      Real.exp 1 * A * (stateClassCount M q : ℝ) := by
  have hAge : 1 ≤ A := (hgrowth.1 _).trans hA
  have hBge : 1 ≤ B := (hgrowth.2.1 _).trans hB
  have hCq : (0 : ℝ) ≤ (stateClassCount M q : ℝ) := Nat.cast_nonneg _
  apply TreeDependenceSum.weighted_frontier_sum bank
    (activeSites M h (samplingTree M r q t ht)) (partnerFrontier M h r q t ht)
    (fun x => h x.2.1) (fun x => (stateClassCount M x.2.1 : ℝ))
    n A B (stateClassCount M q : ℝ) hn (zero_le_one.trans hAge)
    (zero_lt_one.trans_le hBge) hCq
    ((activeSites_card_le M h r q t ht).trans hsize)
    (fun u _ => partnerFrontier_subset M h r q t ht u)
    (fun x _ => (validScales_pos M hh x.2.1).le)
  · intro x hx
    have hactive := (Finset.mem_filter.mp hx).2
    rcases hscale x.2.1 with he | hsmall
    · rw [he] at hactive
      exact False.elim (lt_irrefl _ hactive)
    · exact hsmall
  · intro U hU
    have hfiber := partnerFrontier_fiber_growth M hgrowth h r q t ht bank hbank U
    have hBpow : growthB (M.size q) ^ U.card ≤ B ^ U.card := by
      induction U.card with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ]
          exact mul_le_mul ih hB
            (zero_le_one.trans (hgrowth.2.1 _))
            (pow_nonneg (zero_le_one.trans hBge) _)
    have hupper :
        growthA (M.size q) * growthB (M.size q) ^ U.card *
            (stateClassCount M q : ℝ) ≤
          A * B ^ U.card * (stateClassCount M q : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hA hBpow
          (pow_nonneg (zero_le_one.trans (hgrowth.2.1 _)) _)
          (zero_le_one.trans hAge)) hCq
    convert hfiber.trans hupper using 1 ;
      congr 3 ; ext u ; simp only [Finset.mem_filter]

end EquivalenceCounting.TreeAlgorithm

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
theorem dependenceWeight_sum_bound
    (M : Specification Sigma Q rho) {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (h : Q → ℝ) (hh : ValidScales M h)
    (r : Nat) (q : Q) (t : Tree Sigma rho) (ht : t ∈ canonicalBank M q)
    (n : Nat) (A B : ℝ) (hn : 0 < n) (hsize : M.size q ≤ n)
    (hA : growthA (M.size q) ≤ A) (hB : growthB (M.size q) ≤ B)
    (hscale : ∀ z, h z = 1 ∨ h z ≤ (stateClassCount M z : ℝ) / ((n : ℝ) * B)) :
    (∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t') ≤
      Real.exp 1 * A * ((TreeFinite.acceptedClasses M q).card : ℝ) := by
  have hacc := ((mem_canonicalBank M q t).mp ht).1
  have heq : (∑ t' ∈ (canonicalBank M q).erase t, dependenceWeight M h r q t t') =
      ∑ t' ∈ (canonicalBank M q).erase t,
        ∏ x ∈ partnerFrontier M h r q t hacc t', h x.2.1 := by
    apply Finset.sum_congr rfl
    intro u hu
    have huacc := ((mem_canonicalBank M q u).mp (Finset.mem_erase.mp hu).2).1
    simp only [dependenceWeight, dite_eq_left hacc, dite_eq_left huacc,
      partnerFrontier, frontier_product_eq_activeSites M h hh r q t hacc]
  rw [heq]
  have hb := partnerFrontier_sum_bound M hgrowth h hh r q t hacc
    ((canonicalBank M q).erase t) (Finset.erase_subset _ _) n A B hn hsize hA hB hscale
  exact hb

theorem fixedPreliminaryCount_variance
    (M : Specification Sigma Q rho) (hcongr : TreeCongruence M.equivalence)
    {growthA growthB : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence growthA growthB)
    (P : Parameters) (h : Q → ℝ) (hh : ValidScales M h)
    (q : Q) (r : Nat) (n : Nat) (A B : ℝ) (hn : 0 < n) (hsize : M.size q ≤ n)
    (hA : growthA (M.size q) ≤ A) (hB : growthB (M.size q) ≤ B)
    (hscale : ∀ z, h z = 1 ∨ h z ≤ (stateClassCount M z : ℝ) / ((n : ℝ) * B)) :
    ProbabilityTheory.variance (fixedPreliminaryCount M P h q r)
        (law : MeasureTheory.Measure (Outcome Sigma Q rho)) ≤
      ((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q +
        Real.exp 1 * A *
          (((TreeFinite.acceptedClasses M q).card : ℝ) / fixedNormalizer M h q) ^ 2 := by
  apply fixedPreliminaryCount_variance_of_dependence_sum M hcongr P h hh q r A
  intro t ht
  exact dependenceWeight_sum_bound M hgrowth h hh r q t ht n A B hn hsize hA hB hscale

end EquivalenceCounting.TreeAlgorithm
