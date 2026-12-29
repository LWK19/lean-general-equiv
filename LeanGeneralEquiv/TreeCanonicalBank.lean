import LeanGeneralEquiv.TreeFinite
import LeanGeneralEquiv.TreeMoments

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

open Classical in
theorem finite_firstMember
    (O : TreeOrder Sigma rho) (s : Finset (Tree Sigma rho))
    (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ u ∈ s, ¬ O.lt u t := by
  revert hs
  induction s using Finset.induction_on with
  | empty =>
      intro hs
      obtain ⟨t, ht⟩ := hs
      change t ∈ (∅ : Finset (Tree Sigma rho)) at ht
      simp at ht
  | @insert a s ha ih =>
      intro hs
      by_cases h : s.Nonempty
      · obtain ⟨t, ht, hmin⟩ := ih h
        by_cases hat : O.lt a t
        · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
          intro u hu hlt
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact O.irrefl _ hlt
          · exact hmin u hu (O.trans hlt hat)
        · refine ⟨t, Finset.mem_insert_of_mem ht, ?_⟩
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hat
          · exact hmin u hu
      · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst s
        refine ⟨a, by simp, ?_⟩
        intro u hu
        have heq : u = a := by simpa using hu
        subst u
        exact O.irrefl a

namespace TreeAlgorithm

open Classical in
theorem firstMembersExist (M : Specification Sigma Q rho) :
    FirstMembersExist M.automaton M.equivalence M.treeOrder := by
  intro q t ht
  let candidates := (TreeFinite.acceptedTrees M q).filter (fun u => M.equivalence.r u t)
  have hnonempty : candidates.Nonempty := by
    exact ⟨t, Finset.mem_filter.mpr
      ⟨(TreeFinite.mem_acceptedTrees M q t).mpr ht, M.equivalence.iseqv.refl t⟩⟩
  obtain ⟨u, hu, hmin⟩ := finite_firstMember M.treeOrder candidates hnonempty
  rcases Finset.mem_filter.mp hu with ⟨huacc, hueq⟩
  refine ⟨u, hueq, (TreeFinite.mem_acceptedTrees M q u).mp huacc, ?_⟩
  intro v hv hveq hlt
  exact hmin v (Finset.mem_filter.mpr
    ⟨(TreeFinite.mem_acceptedTrees M q v).mpr hv,
      M.equivalence.iseqv.trans hveq hueq⟩) hlt

noncomputable def canonicalBank
    (M : Specification Sigma Q rho) (q : Q) : Finset (Tree Sigma rho) :=
  (TreeFinite.acceptedTrees M q).filter (fun t => M.oracle.test q t = true)

theorem mem_canonicalBank
    (M : Specification Sigma Q rho) (q : Q) (t : Tree Sigma rho) :
    t ∈ canonicalBank M q ↔
      IsFirstMember M.automaton M.equivalence M.treeOrder q t := by
  unfold canonicalBank
  rw [Finset.mem_filter, TreeFinite.mem_acceptedTrees]
  constructor
  · rintro ⟨hacc, horacle⟩
    exact (M.oracle.correct q t hacc).mp horacle
  · intro h
    exact ⟨h.1, (M.oracle.correct q t h.1).mpr h⟩

open Classical in
theorem canonicalBank_classes
    (M : Specification Sigma Q rho) (q : Q) :
    (canonicalBank M q).image (fun t => Quotient.mk M.equivalence t) =
      TreeFinite.acceptedClasses M q := by
  ext g
  constructor
  · intro hg
    obtain ⟨t, ht, htg⟩ := Finset.mem_image.mp hg
    apply (TreeFinite.mem_acceptedClasses M q g).mpr
    exact ⟨t, ((mem_canonicalBank M q t).mp ht).1, htg⟩
  · intro hg
    obtain ⟨t, ht, htg⟩ := (TreeFinite.mem_acceptedClasses M q g).mp hg
    obtain ⟨u, hueq, hu⟩ := firstMembersExist M q t ht
    exact Finset.mem_image.mpr ⟨u, (mem_canonicalBank M q u).mpr hu,
      (Quotient.sound hueq).trans htg⟩

open Classical in
theorem canonicalBank_card
    (M : Specification Sigma Q rho) (q : Q) :
    (canonicalBank M q).card = (TreeFinite.acceptedClasses M q).card := by
  rw [← canonicalBank_classes M q]
  symm
  apply Finset.card_image_of_injOn
  intro s hs t ht heq
  exact firstMember_unique M.automaton M.equivalence M.treeOrder
    ((mem_canonicalBank M q s).mp hs) ((mem_canonicalBank M q t).mp ht)
    (Quotient.exact heq)

theorem uncapped_sample_subset_canonicalBank
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) :
    (uncappedEnvironment M P ω q).S r ⊆ canonicalBank M q := by
  intro t ht
  exact (mem_canonicalBank M q t).mpr (uncapped_samplesCanonical M P ω q r t ht)

theorem uncapped_sample_card_eq_count
    (M : Specification Sigma Q rho) (P : Parameters) (q : Q) (r : Nat)
    (ω : Outcome Sigma Q rho) :
    (((uncappedEnvironment M P ω q).S r).card : ℝ) =
      TreeMoments.count (canonicalBank M q)
        (fun t => {ω | t ∈ (uncappedEnvironment M P ω q).S r}) ω := by
  exact TreeMoments.sample_card_eq_count (canonicalBank M q)
    (fun ω => (uncappedEnvironment M P ω q).S r)
    (fun ω => uncapped_sample_subset_canonicalBank M P ω q r) ω

end TreeAlgorithm
end EquivalenceCounting
