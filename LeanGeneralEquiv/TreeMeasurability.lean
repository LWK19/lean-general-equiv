import LeanGeneralEquiv.TreeSamplerBridge
import LeanGeneralEquiv.TreeCanonicalBank
import LeanGeneralEquiv.TreeLocality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v w
variable {Sigma : Type u} {Q : Type v} {rho : Nat}
variable {Ω : Type w} [MeasurableSpace Ω]

theorem medianOf_le_iff {n : Nat} (hn : 0 < n)
    (values : Fin n → ℝ) (a : ℝ) :
    medianOf values ≤ a ↔
      n / 2 < (Finset.univ.filter (fun i => values i ≤ a)).card := by
  let σ := Tuple.sort values
  have hc : (Finset.univ.filter (fun i => values (σ i) ≤ a)).card =
      (Finset.univ.filter (fun i => values i ≤ a)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun i => if values i ≤ a then 1 else 0)
  have h := (Tuple.lt_card_le_iff_apply_le_of_monotone
    (j := (⟨n / 2, Nat.div_lt_self hn one_lt_two⟩ : Fin n))
    (f := fun i => values (σ i)) (a := a) (Tuple.monotone_sort values)).symm
  rw [hc] at h
  simpa only [medianOf, dite_eq_left hn, σ] using h

theorem measurable_medianOf {n : Nat} (F : Fin n → Ω → ℝ)
    (hF : ∀ i, Measurable (F i)) :
    Measurable (fun ω => medianOf (fun i => F i ω)) := by
  by_cases hn : 0 < n
  · apply measurable_of_Iic
    intro a
    let E : Fin n → Set Ω := fun i => {ω | F i ω ≤ a}
    have hE : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (E i) :=
      fun i _ => measurableSet_le (hF i) measurable_const
    have heq : (fun ω => medianOf (fun i => F i ω)) ⁻¹' Set.Iic a =
        {ω | ((n / 2 : Nat) : ℝ) < TreeMoments.count Finset.univ E ω} := by
      ext ω
      change medianOf (fun i => F i ω) ≤ a ↔
        ((n / 2 : Nat) : ℝ) < TreeMoments.count Finset.univ E ω
      rw [medianOf_le_iff hn, TreeMoments.count_eq_card_filter]
      change n / 2 < (Finset.univ.filter (fun i => F i ω ≤ a)).card ↔
        ((n / 2 : Nat) : ℝ) <
          ((Finset.univ.filter (fun i => F i ω ≤ a)).card : ℝ)
      constructor <;> intro h <;> exact_mod_cast h
    rw [heq]
    exact measurableSet_lt measurable_const (TreeMoments.count_measurable _ E hE)
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    -- simpa [medianOf] using (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))
    simp [medianOf]

theorem measurable_nextMultiple (a : ℝ) (x : Ω → ℝ) (hx : Measurable x) :
    Measurable (fun ω => nextMultiple a (x ω)) := by
  have hceil : Measurable (fun r : ℝ => Nat.ceil r) :=
    (show Monotone (fun r : ℝ => Nat.ceil r) from fun _ _ h => Nat.ceil_mono h).measurable
  have hn : Measurable (fun ω => max 1 (Nat.ceil (x ω / a))) :=
    measurable_const.max (hceil.comp (hx.div_const a))
  have hcast : Measurable (fun k : Nat => (k : ℝ)) := measurable_of_countable _
  exact measurable_const.mul (hcast.comp hn)

theorem measurable_roundUp (eps : ℝ) (x : Ω → ℝ) (hx : Measurable x) :
    Measurable (fun ω => roundUp eps (x ω)) :=
  (measurable_nextMultiple 1 x hx).min
    ((measurable_nextMultiple (1 - eps) x hx).min
      (measurable_nextMultiple (1 + eps) x hx))

theorem measurable_sample_card {I : Type*} (bank : Finset I)
    (sample : Ω → Finset I) (hsub : ∀ ω, sample ω ⊆ bank)
    (hmeas : ∀ t ∈ bank, MeasurableSet {ω | t ∈ sample ω}) :
    Measurable (fun ω => ((sample ω).card : ℝ)) := by
  have heq : (fun ω => ((sample ω).card : ℝ)) =
      TreeMoments.count bank (fun t => {ω | t ∈ sample ω}) := by
    funext ω
    exact TreeMoments.sample_card_eq_count bank sample hsub ω
  rw [heq]
  exact TreeMoments.count_measurable _ _ hmeas

theorem measurable_transitionScale
    (env : Ω → Environment Sigma Q rho)
    (hR : ∀ p, Measurable (fun ω => (env ω p).R))
    (τ : IncomingTransition Sigma Q rho) :
    Measurable (fun ω => transitionScale (env ω) τ) :=
  Finset.measurable_prod Finset.univ (fun i _ => hR (τ.children i))

theorem measurable_normalizer
    (M : Specification Sigma Q rho) (env : Ω → Environment Sigma Q rho)
    (hR : ∀ p, Measurable (fun ω => (env ω p).R)) (q : Q) :
    Measurable (fun ω => normalizer M (env ω) q) := by
  have hfold : ∀ l : List (IncomingTransition Sigma Q rho),
      Measurable (fun ω => (l.map (transitionScale (env ω))).foldr max 1) := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons τ l ih => exact (measurable_transitionScale env hR τ).max ih
  exact hfold (M.incoming q)

theorem measurableSet_candidates_member
    (M : Specification Sigma Q rho) (env : Ω → Environment Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω))
    (hS : ∀ p r t, MeasurableSet {ω | t ∈ (env ω p).S r})
    (τ : IncomingTransition Sigma Q rho) (r : Nat) (t : Tree Sigma rho) :
    MeasurableSet {ω | t ∈ candidates (env ω) r τ} := by
  by_cases hvia : acceptsVia M τ t
  · obtain ⟨c, hc, hct⟩ := hvia
    have heq : {ω | t ∈ candidates (env ω) r τ} =
        ⋂ i : Fin τ.arity, {ω | c i ∈ (env ω (τ.children i)).S r} := by
      ext ω
      change t ∈ candidates (env ω) r τ ↔ _
      rw [← hct, mem_candidates_node]
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    exact MeasurableSet.iInter (fun i => hS _ r _)
  · have heq : {ω | t ∈ candidates (env ω) r τ} = ∅ := by
      ext ω
      constructor
      · intro ht
        change t ∈ candidates (env ω) r τ at ht
        obtain ⟨c, hc, hct⟩ := (mem_candidates (env ω) r τ t).mp ht
        exact hvia ⟨c, fun i => hacc ω _ r _ (hc i), hct⟩
      · intro ht
        exact False.elim ht
    rw [heq]
    exact MeasurableSet.empty

theorem measurableSet_union_member
    (M : Specification Sigma Q rho) (env : Ω → Environment Sigma Q rho)
    (source : Ω → Outcome Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω))
    (hR : ∀ p, Measurable (fun ω => (env ω p).R))
    (hS : ∀ p r t, MeasurableSet {ω | t ∈ (env ω p).S r})
    (hsource : ∀ d, Measurable (fun ω => source ω d))
    (q : Q) (r : Nat) (m : Ω → ℝ) (hm : Measurable m)
    (t : Tree Sigma rho) :
    MeasurableSet {ω | t ∈ union M (env ω) (source ω) q r (m ω)} := by
  let E : Fin (M.incoming q).length → Set Ω := fun i =>
    {ω | t ∈ candidates (env ω) r ((M.incoming q)[i.val]) ∧
      source ω (Draw.normalization r q i.val t) <
        transitionScale (env ω) ((M.incoming q)[i.val]) / m ω ∧
      M.oracle.test q t = true ∧ ¬ earlierAccepts M q i.val t}
  have heq : {ω | t ∈ union M (env ω) (source ω) q r (m ω)} = ⋃ i, E i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨i, hi, hc, hn, ho, he⟩ := (mem_union M _ _ q r _ t).mp ht
      exact ⟨⟨i, hi⟩, hc, hn, ho, he⟩
    · rintro ⟨i, hc, hn, ho, he⟩
      exact (mem_union M _ _ q r _ t).mpr ⟨i.val, i.isLt, hc, hn, ho, he⟩
  rw [heq]
  apply MeasurableSet.iUnion
  intro i
  by_cases hkeep : M.oracle.test q t = true ∧ ¬ earlierAccepts M q i.val t
  · have hEq : E i =
        {ω | t ∈ candidates (env ω) r ((M.incoming q)[i.val])} ∩
        {ω | source ω (Draw.normalization r q i.val t) <
          transitionScale (env ω) ((M.incoming q)[i.val]) / m ω} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, hkeep.1,
        hkeep.2, not_false_eq_true, true_and, and_true]
    rw [hEq]
    exact (measurableSet_candidates_member M env hacc hS _ r t).inter
      (measurableSet_lt (hsource _) ((measurable_transitionScale env hR _).div hm))
  · have hEq : E i = ∅ := by ext ω; simp [E, hkeep]
    rw [hEq]
    exact MeasurableSet.empty

def EnvironmentMeasurable
    (env : Outcome Sigma Q rho → Environment Sigma Q rho) : Prop :=
  (∀ q, Measurable (fun ω => (env ω q).N)) ∧
    (∀ q, Measurable (fun ω => (env ω q).R)) ∧
    ∀ q r t, MeasurableSet {ω | t ∈ (env ω q).S r}

theorem estimateAndSample_measurable
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Outcome Sigma Q rho → Environment Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω))
    (henv : EnvironmentMeasurable env) (q : Q) :
    Measurable (fun ω => (estimateAndSample M P ω (env ω) q).N) ∧
      Measurable (fun ω => (estimateAndSample M P ω (env ω) q).R) ∧
      ∀ r t, MeasurableSet {ω | t ∈ (estimateAndSample M P ω (env ω) q).S r} := by
  let m : Outcome Sigma Q rho → ℝ := fun ω => normalizer M (env ω) q
  let hats := fun (r : Nat) (ω : Outcome Sigma Q rho) => union M (env ω) ω q r (m ω)
  have hm : Measurable m := measurable_normalizer M env henv.2.1 q
  have hhats : ∀ r t, MeasurableSet {ω | t ∈ hats r ω} := by
    intro r t
    exact measurableSet_union_member M env id hacc henv.2.1 henv.2.2
      (fun d => measurable_pi_apply d) q r m hm t
  have hcard : ∀ r, Measurable (fun ω => ((hats r ω).card : ℝ)) := by
    intro r
    apply measurable_sample_card (TreeFinite.acceptedTrees M q) (hats r)
    · intro ω t ht
      exact (TreeFinite.mem_acceptedTrees M q t).mpr
        (union_firstMember M (env ω) ω q r _ (hacc ω) ht).1
    · intro t ht
      exact hhats r t
  have hblock : ∀ b : Fin P.gamma,
      Measurable (fun ω => blockMean P (fun r => hats r ω) b) := by
    intro b
    exact (Finset.measurable_sum (Finset.range P.beta)
      (fun j hj => hcard (P.beta * b.val + j))).div_const _
  have hmedian : Measurable (fun ω => medianOfMeans P (fun r => hats r ω)) :=
    measurable_medianOf _ hblock
  have hN : Measurable (fun ω => (estimateAndSample M P ω (env ω) q).N) :=
    measurable_roundUp P.epsilon _ (hm.mul hmedian)
  have hR : Measurable (fun ω => (estimateAndSample M P ω (env ω) q).R) :=
    hm.max (hN.div_const _)
  refine ⟨hN, hR, ?_⟩
  intro r t
  have heq : {ω | t ∈ (estimateAndSample M P ω (env ω) q).S r} =
      {ω | t ∈ hats r ω} ∩
      {ω | ω (Draw.final r q t) < m ω / (estimateAndSample M P ω (env ω) q).R} := by
    ext ω
    simp only [estimateAndSample, hats, m, Finset.mem_filter,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [heq]
  exact (hhats r t).inter (measurableSet_lt (measurable_pi_apply _) (hm.div hR))

open Classical in
theorem updateEnvironment_measurable
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Outcome Sigma Q rho → Environment Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω))
    (henv : EnvironmentMeasurable env) (q : Q) :
    EnvironmentMeasurable (fun ω => Function.update (env ω) q
      (estimateAndSample M P ω (env ω) q)) := by
  have hs := estimateAndSample_measurable M P env hacc henv q
  refine ⟨?_, ?_, ?_⟩
  · intro p
    by_cases hp : p = q
    · subst p
      simpa [Function.update] using hs.1
    · simpa [Function.update, hp] using henv.1 p
  · intro p
    by_cases hp : p = q
    · subst p
      simpa [Function.update] using hs.2.1
    · simpa [Function.update, hp] using henv.2.1 p
  · intro p r t
    by_cases hp : p = q
    · subst p
      simpa [Function.update] using hs.2.2 r t
    · simpa [Function.update, hp] using henv.2.2 p r t

open Classical in
theorem updateEnvironment_accepted
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Outcome Sigma Q rho → Environment Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω)) (q : Q) :
    ∀ ω, SamplesAccepted M (Function.update (env ω) q
      (estimateAndSample M P ω (env ω) q)) := by
  intro ω p r t ht
  by_cases hp : p = q
  · subst p
    have hmem : t ∈ (estimateAndSample M P ω (env ω) q).S r := by
      simpa [Function.update] using ht
    exact (estimateAndSample_firstMember M P ω (env ω) q (hacc ω) r hmem).1
  · exact hacc ω p r t (by simpa only [Function.update_of_ne hp] using ht)

open Classical in
theorem runEnvironment_measurable
    (M : Specification Sigma Q rho) (P : Parameters) (schedule : List Q)
    (env : Outcome Sigma Q rho → Environment Sigma Q rho)
    (hacc : ∀ ω, SamplesAccepted M (env ω)) (henv : EnvironmentMeasurable env) :
    EnvironmentMeasurable
      (fun ω => TreeReplay.run (estimateAndSample M P ω) schedule (env ω)) := by
  induction schedule generalizing env with
  | nil => exact henv
  | cons q qs ih =>
      exact ih (fun ω => Function.update (env ω) q (estimateAndSample M P ω (env ω) q))
        (updateEnvironment_accepted M P env hacc q)
        (updateEnvironment_measurable M P env hacc henv q)

theorem prefixEnvironment_measurable
    (M : Specification Sigma Q rho) (P : Parameters) (pre : List Q) :
    EnvironmentMeasurable (fun ω =>
      TreeReplay.run (estimateAndSample M P ω) pre initialEnvironment) := by
  apply runEnvironment_measurable M P pre (fun _ => initialEnvironment)
  · intro ω p r t ht
    change t ∈ (∅ : Finset (Tree Sigma rho)) at ht
    simp at ht
  · refine ⟨fun _ => measurable_const, fun _ => measurable_const, ?_⟩
    intro q r t
    have heq : {ω : Outcome Sigma Q rho | t ∈ (initialEnvironment q).S r} = ∅ := by
      ext ω
      simp [initialEnvironment, emptyEntry]
    rw [heq]
    exact MeasurableSet.empty

theorem uncappedEnvironment_measurable
    (M : Specification Sigma Q rho) (P : Parameters) :
    EnvironmentMeasurable (uncappedEnvironment M P) :=
  prefixEnvironment_measurable M P M.schedule

theorem adaptiveWeight_measurable
    (M : Specification Sigma Q rho) (P : Parameters)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    Measurable (adaptiveWeight M P q r t) := by
  have h := uncappedEnvironment_measurable M P
  exact (h.2.1 q).piecewise (h.2.2 q r t) measurable_const

end EquivalenceCounting.TreeAlgorithm
