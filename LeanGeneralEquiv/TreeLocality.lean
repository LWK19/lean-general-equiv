import LeanGeneralEquiv.TreeSamplerBridge
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm
universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

def drawState : Draw Sigma Q rho → Q
  | .normalization _ q _ _ => q
  | .final _ q _ => q

@[ext] theorem entry_ext (x y : Entry Sigma rho)
    (hN : x.N = y.N) (hR : x.R = y.R) (hS : x.S = y.S) : x = y := by
  cases x
  cases y
  cases hN
  cases hR
  cases hS
  rfl

private theorem candidates_congr_children
    (env env' : Environment Sigma Q rho)
    (τ : IncomingTransition Sigma Q rho) (r : Nat)
    (h : ∀ i, env (τ.children i) = env' (τ.children i)) :
    candidates env r τ = candidates env' r τ := by
  ext t
  rw [mem_candidates, mem_candidates]
  constructor
  · rintro ⟨c, hc, hct⟩
    refine ⟨c, ?_, hct⟩
    intro i
    rw [← h i]
    exact hc i
  · rintro ⟨c, hc, hct⟩
    refine ⟨c, ?_, hct⟩
    intro i
    rw [h i]
    exact hc i

private theorem transitionScale_congr_children
    (env env' : Environment Sigma Q rho)
    (τ : IncomingTransition Sigma Q rho)
    (h : ∀ i, env (τ.children i) = env' (τ.children i)) :
    transitionScale env τ = transitionScale env' τ := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [h i]

theorem union_congr_children_source (M : Specification Sigma Q rho)
    (env env' : Environment Sigma Q rho) (ω ω' : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (m : ℝ)
    (hchildren : ∀ τ ∈ M.incoming q, ∀ i, env (τ.children i) = env' (τ.children i))
    (hsource : ∀ δ, drawState δ = q → ω δ = ω' δ) :
    union M env ω q r m = union M env' ω' q r m := by
  ext t
  rw [mem_union, mem_union]
  have he : ∀ i (hi : i < (M.incoming q).length),
      candidates env r ((M.incoming q)[i]) = candidates env' r ((M.incoming q)[i]) ∧
      transitionScale env ((M.incoming q)[i]) = transitionScale env' ((M.incoming q)[i]) := by
    intro i hi
    exact ⟨candidates_congr_children env env' _ r
        (hchildren _ (List.getElem_mem hi)),
      transitionScale_congr_children env env' _ (hchildren _ (List.getElem_mem hi))⟩
  constructor
  · rintro ⟨i, hi, hc, hn, ho, hf⟩
    refine ⟨i, hi, ?_, ?_, ho, hf⟩
    · simpa only [(he i hi).1] using hc
    · simpa only [hsource (Draw.normalization r q i t) rfl, (he i hi).2] using hn
  · rintro ⟨i, hi, hc, hn, ho, hf⟩
    refine ⟨i, hi, ?_, ?_, ho, hf⟩
    · simpa only [(he i hi).1] using hc
    · simpa only [hsource (Draw.normalization r q i t) rfl, (he i hi).2] using hn

/-- An execution step reads child entries and draws at its own destination. -/
theorem estimateAndSample_congr_inputs (M : Specification Sigma Q rho)
    (P : Parameters) (env env' : Environment Sigma Q rho)
    (ω ω' : Outcome Sigma Q rho) (q : Q)
    (hchildren : ∀ τ ∈ M.incoming q, ∀ i, env (τ.children i) = env' (τ.children i))
    (hsource : ∀ δ, drawState δ = q → ω δ = ω' δ) :
    estimateAndSample M P ω env q = estimateAndSample M P ω' env' q := by
  have hm : normalizer M env q = normalizer M env' q :=
    normalizer_ext M env env' q (fun τ hτ i => congrArg Entry.R (hchildren τ hτ i))
  have hhats : (fun r => union M env ω q r (normalizer M env q)) =
      (fun r => union M env' ω' q r (normalizer M env' q)) := by
    funext r
    rw [hm]
    exact union_congr_children_source M env env' ω ω' q r _ hchildren hsource
  have hN : (estimateAndSample M P ω env q).N =
      (estimateAndSample M P ω' env' q).N := by
    change roundUp P.epsilon (normalizer M env q * medianOfMeans P _) =
      roundUp P.epsilon (normalizer M env' q * medianOfMeans P _)
    rw [hhats, hm]
  have hR : (estimateAndSample M P ω env q).R =
      (estimateAndSample M P ω' env' q).R := by
    rw [estimateAndSample_scale, estimateAndSample_scale, hm, hN]
  apply entry_ext _ _ hN hR
  funext r
  ext t
  change t ∈ (union M env ω q r (normalizer M env q)).filter
      (fun t => ω (Draw.final r q t) < normalizer M env q /
        (estimateAndSample M P ω env q).R) ↔
    t ∈ (union M env' ω' q r (normalizer M env' q)).filter
      (fun t => ω' (Draw.final r q t) < normalizer M env' q /
        (estimateAndSample M P ω' env' q).R)
  rw [Finset.mem_filter, Finset.mem_filter,
    congrFun hhats r, hm, hR, hsource (Draw.final r q t) rfl]

private theorem replay_congr_steps
    {State Value : Type*}
    (F G : (State → Value) → State → Value)
    (schedule : List State) (env : State → Value)
    (hstep : ∀ current p, p ∈ schedule → F current p = G current p) :
    TreeReplay.run F schedule env = TreeReplay.run G schedule env := by
  classical
  revert hstep
  induction schedule generalizing env with
  | nil =>
      intro hstep
      rfl
  | cons p ps ih =>
      intro hstep
      have hhead : F env p = G env p :=
        hstep env p (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ current q, q ∈ ps → F current q = G current q :=
        fun current q hq =>
          hstep current q (List.mem_cons.mpr (Or.inr hq))
      change
        TreeReplay.run F ps (Function.update env p (F env p)) =
          TreeReplay.run G ps (Function.update env p (G env p))
      exact (ih _ htail).trans
        (congrArg
          (fun value : Value =>
            TreeReplay.run G ps (Function.update env p value))
          hhead)

/-- An arbitrary prefix only reads draws whose destinations occur in it. -/
theorem run_congr_destination_sources (M : Specification Sigma Q rho)
    (P : Parameters) (ω ω' : Outcome Sigma Q rho)
    (schedule : List Q) (env : Environment Sigma Q rho)
    (hsource : ∀ δ, drawState δ ∈ schedule → ω δ = ω' δ) :
    TreeReplay.run (estimateAndSample M P ω) schedule env =
      TreeReplay.run (estimateAndSample M P ω') schedule env := by
  apply replay_congr_steps
  intro current p hp
  exact estimateAndSample_congr_inputs M P current current ω ω' p
    (fun _ _ _ => rfl)
    (fun δ hδ => hsource δ (hδ.symm ▸ hp))

open Classical in
/-- Updating a draw at a future destination does not change the prefix environment. -/
theorem run_update_outside_prefix (M : Specification Sigma Q rho)
    (P : Parameters) (ω : Outcome Sigma Q rho)
    (pre : List Q) (env : Environment Sigma Q rho)
    (δ : Draw Sigma Q rho) (x : ℝ) (hδ : drawState δ ∉ pre) :
    TreeReplay.run (estimateAndSample M P (Function.update ω δ x)) pre env =
      TreeReplay.run (estimateAndSample M P ω) pre env := by
  apply run_congr_destination_sources
  intro δ' hδ'
  have hne : δ' ≠ δ := by
    intro heq
    subst δ'
    exact hδ hδ'
  simp [Function.update, hne]

theorem Below.trans {M : Specification Sigma Q rho} {p q z : Q}
    (hpq : Below M p q) (hqz : Below M q z) : Below M p z := by
  induction hqz with
  | refl => exact hpq
  | child τ hτ i h ih => exact Below.child τ hτ i ih

/-- Agreement on all draws in the ancestor region of q. -/
def RegionAgreement (M : Specification Sigma Q rho) (q : Q)
    (ω ω' : Outcome Sigma Q rho) : Prop :=
  ∀ δ, Below M (drawState δ) q → ω δ = ω' δ

open Classical in
theorem run_congr_region (M : Specification Sigma Q rho)
    (P : Parameters) (ω ω' : Outcome Sigma Q rho)
    (schedule : List Q) (q : Q)
    (env env' : Environment Sigma Q rho)
    (henv : ∀ p, Below M p q → env p = env' p)
    (hsource : RegionAgreement M q ω ω') :
    ∀ p, Below M p q →
      TreeReplay.run (estimateAndSample M P ω) schedule env p =
        TreeReplay.run (estimateAndSample M P ω') schedule env' p := by
  induction schedule generalizing env env' with
  | nil => exact henv
  | cons z zs ih =>
      rw [TreeReplay.run_cons, TreeReplay.run_cons]
      apply ih
      intro p hp
      by_cases hpz : p = z
      · subst p
        simp only [Function.update]
        apply estimateAndSample_congr_inputs M P env env' ω ω' z
        · intro τ hτ i
          exact henv _ ((Below.child τ hτ i (Below.refl _)).trans hp)
        · intro δ hδ
          apply hsource δ
          simpa only [hδ] using hp
      · simpa only [Function.update_of_ne hpz] using henv p hp

/-- A stored adaptive entry only depends on draws in its own occurrence region. -/
theorem uncappedEnvironment_congr_region (M : Specification Sigma Q rho)
    (P : Parameters) (ω ω' : Outcome Sigma Q rho) (q : Q)
    (hsource : RegionAgreement M q ω ω') :
    uncappedEnvironment M P ω q = uncappedEnvironment M P ω' q :=
  run_congr_region M P ω ω' M.schedule q initialEnvironment initialEnvironment
    (fun _ _ => rfl) hsource q (Below.refl q)

/-- The regions below distinct siblings share no source coordinates. -/
theorem sibling_regions_disjoint (M : Specification Sigma Q rho)
    {q : Q} {τ : IncomingTransition Sigma Q rho} (hτ : τ ∈ M.incoming q)
    (i j : Fin τ.arity) (hij : i ≠ j) :
    Disjoint {δ : Draw Sigma Q rho | Below M (drawState δ) (τ.children i)}
      {δ : Draw Sigma Q rho | Below M (drawState δ) (τ.children j)} := by
  apply Set.disjoint_left.mpr
  intro δ hi hj
  exact no_shared_below_children M hτ i j hij hi hj


open Classical in
/-- Fill coordinates outside a selected source set with zero. -/
noncomputable def extendCoordinates (S : Set (Draw Sigma Q rho))
    (x : S → ℝ) : Outcome Sigma Q rho :=
  fun δ => if hδ : δ ∈ S then x ⟨δ, hδ⟩ else 0

theorem measurable_extendCoordinates (S : Set (Draw Sigma Q rho)) :
    Measurable (extendCoordinates S) := by
  apply Measurable.of_eval
  intro δ
  by_cases hδ : δ ∈ S
  · simpa only [extendCoordinates, dite_eq_left hδ] using
      (measurable_pi_apply (⟨δ, hδ⟩ : S))
  · simpa only [extendCoordinates, dite_eq_right hδ] using
      (measurable_const : Measurable (fun _ : S → ℝ => (0 : ℝ)))

/-- Independence follows from measurable dependence on disjoint actual source coordinates. -/
theorem indepFun_of_disjoint_sources
    (S T : Set (Draw Sigma Q rho)) (hST : Disjoint S T)
    (f g : Outcome Sigma Q rho → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hflocal : ∀ ω ω', (∀ δ ∈ S, ω δ = ω' δ) → f ω = f ω')
    (hglocal : ∀ ω ω', (∀ δ ∈ T, ω δ = ω' δ) → g ω = g ω') :
    ProbabilityTheory.IndepFun f g (law : Measure (Outcome Sigma Q rho)) := by
  let F : (S → ℝ) → ℝ := fun x => f (extendCoordinates S x)
  let G : (T → ℝ) → ℝ := fun x => g (extendCoordinates T x)
  have hF : Measurable F := hf.comp (measurable_extendCoordinates S)
  have hG : Measurable G := hg.comp (measurable_extendCoordinates T)
  have hfactors : (fun ω : Outcome Sigma Q rho => F (fun δ : S => ω δ)) = f := by
    funext ω
    apply hflocal
    intro δ hδ
    simp only [extendCoordinates, dite_eq_left hδ]
  have hgactors : (fun ω : Outcome Sigma Q rho => G (fun δ : T => ω δ)) = g := by
    funext ω
    apply hglocal
    intro δ hδ
    simp only [extendCoordinates, dite_eq_left hδ]
  have hcoords : ProbabilityTheory.iIndepFun
      (fun δ : Draw Sigma Q rho => fun ω : Outcome Sigma Q rho => ω δ)
      (law : Measure (Outcome Sigma Q rho)) := by
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : Draw Sigma Q rho => uniformCoin)
      (X := fun _ : Draw Sigma Q rho => fun x : ℝ => x)
      (fun _ => measurable_id)
  have hrestrict := ProbabilityTheory.iIndepFun.indepFun_set S T hST hcoords
    (fun δ => measurable_pi_apply δ)
  have hind := hrestrict.comp hF hG
  simpa only [Function.comp_def, hfactors, hgactors] using hind

open Classical in
private theorem measurable_product {J : Type*}
    (f : J → Outcome Sigma Q rho → ℝ) (hf : ∀ j, Measurable (f j))
    (s : Finset J) : Measurable (fun ω => ∏ j ∈ s, f j ω) := by
  induction s using Finset.induction_on with
  -- | empty => simpa using (measurable_const : Measurable (fun _ : Outcome Sigma Q rho => (1 : ℝ)))
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hf j).mul ih

open Classical in
/-- Factor a finite product of adaptive variables supported on disjoint regions. -/
theorem integral_prod_of_disjoint_sources {J : Type*}
    (S : J → Set (Draw Sigma Q rho))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (f : J → Outcome Sigma Q rho → ℝ) (hf : ∀ j, Measurable (f j))
    (hlocal : ∀ j ω ω', (∀ δ ∈ S j, ω δ = ω' δ) → f j ω = f j ω')
    (s : Finset J) :
    (∫ ω, ∏ j ∈ s, f j ω ∂(law : Measure (Outcome Sigma Q rho))) =
      ∏ j ∈ s, ∫ ω, f j ω ∂(law : Measure (Outcome Sigma Q rho)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      let T : Set (Draw Sigma Q rho) := ⋃ j ∈ s, S j
      have hd : Disjoint (S i) T := by
        apply Set.disjoint_left.mpr
        intro δ hδi hδT
        obtain ⟨j, hj, hδj⟩ := Set.mem_iUnion₂.mp hδT
        have hij : i ≠ j := by
          intro heq
          subst j
          exact hi hj
        exact Set.disjoint_left.mp (hdisjoint i j hij) hδi hδj
      have hprodlocal : ∀ ω ω', (∀ δ ∈ T, ω δ = ω' δ) →
          (∏ j ∈ s, f j ω) = ∏ j ∈ s, f j ω' := by
        intro ω ω' hω
        apply Finset.prod_congr rfl
        intro j hj
        apply hlocal j ω ω'
        intro δ hδ
        exact hω δ (Set.mem_iUnion₂.mpr ⟨j, hj, hδ⟩)
      have hind := indepFun_of_disjoint_sources (S i) T hd (f i)
        (fun ω => ∏ j ∈ s, f j ω) (hf i) (measurable_product f hf s)
        (hlocal i) hprodlocal
      simp only [Finset.prod_insert hi]
      rw [hind.integral_fun_mul_eq_mul_integral
        (hf i).aestronglyMeasurable (measurable_product f hf s).aestronglyMeasurable, ih]

open Classical in
/-- The adaptive weighted indicator used to bound the total number of samples. -/
noncomputable def adaptiveWeight (M : Specification Sigma Q rho)
    (P : Parameters) (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ω : Outcome Sigma Q rho) : ℝ :=
  if t ∈ (uncappedEnvironment M P ω q).S r then
    (uncappedEnvironment M P ω q).R else 0

theorem adaptiveWeight_congr_region (M : Specification Sigma Q rho)
    (P : Parameters) (q : Q) (r : Nat) (t : Tree Sigma rho)
    (ω ω' : Outcome Sigma Q rho) (hω : RegionAgreement M q ω ω') :
    adaptiveWeight M P q r t ω = adaptiveWeight M P q r t ω' := by
  unfold adaptiveWeight
  rw [uncappedEnvironment_congr_region M P ω ω' q hω]

/-- The product of child weights factors once measurability has been established. -/
theorem integral_child_adaptiveWeights (M : Specification Sigma Q rho)
    (P : Parameters) {q : Q} (τ : IncomingTransition Sigma Q rho)
    (hτ : τ ∈ M.incoming q) (r : Nat) (c : Fin τ.arity → Tree Sigma rho)
    (hm : ∀ i, Measurable (adaptiveWeight M P (τ.children i) r (c i))) :
    (∫ ω, ∏ i, adaptiveWeight M P (τ.children i) r (c i) ω
      ∂(law : Measure (Outcome Sigma Q rho))) =
    ∏ i, ∫ ω, adaptiveWeight M P (τ.children i) r (c i) ω
      ∂(law : Measure (Outcome Sigma Q rho)) := by
  apply integral_prod_of_disjoint_sources
    (fun i => {δ : Draw Sigma Q rho | Below M (drawState δ) (τ.children i)})
    (fun i j hij => sibling_regions_disjoint M hτ i j hij)
    (fun i => adaptiveWeight M P (τ.children i) r (c i)) hm
  intro i ω ω' hω
  exact adaptiveWeight_congr_region M P _ r _ ω ω' hω

end EquivalenceCounting.TreeAlgorithm
