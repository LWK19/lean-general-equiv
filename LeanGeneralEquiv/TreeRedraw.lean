import LeanGeneralEquiv.TreeAdaptive
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

abbrev RemainingDraws (d : Draw Sigma Q rho) :=
  {e : Draw Sigma Q rho // e ≠ d} → ℝ

def eraseDraw (d : Draw Sigma Q rho) (ω : Outcome Sigma Q rho) : RemainingDraws d :=
  fun e => ω e.val


open Classical in
noncomputable def restoreDraw (d : Draw Sigma Q rho)
    (other : RemainingDraws d) (x : ℝ) : Outcome Sigma Q rho :=
  fun e => if h : e = d then x else other ⟨e, h⟩

theorem measurable_eraseDraw (d : Draw Sigma Q rho) : Measurable (eraseDraw d) :=
  Measurable.of_eval (fun e => measurable_pi_apply e.val)

theorem measurable_restoreDraw (d : Draw Sigma Q rho) :
    Measurable (fun z : RemainingDraws d × ℝ => restoreDraw d z.1 z.2) := by
  apply Measurable.of_eval
  intro e
  by_cases h : e = d
  · simpa only [restoreDraw, dite_eq_left h] using
      (measurable_snd : Measurable (fun z : RemainingDraws d × ℝ => z.2))
  · let e' : {e : Draw Sigma Q rho // e ≠ d} := ⟨e, h⟩
    have heval :
        Measurable (fun other : RemainingDraws d => other e') :=
      measurable_pi_apply e'
    have hfst :
        Measurable (fun z : RemainingDraws d × ℝ => z.1) :=
      measurable_fst
    simpa only [restoreDraw, dite_eq_right h, e', Function.comp_def] using
      heval.comp hfst

open Classical in
@[simp] theorem restoreDraw_erase
    (d : Draw Sigma Q rho) (ω : Outcome Sigma Q rho) (x : ℝ) :
    restoreDraw d (eraseDraw d ω) x = Function.update ω d x := by
  funext e
  by_cases h : e = d <;> simp [restoreDraw, eraseDraw, Function.update, h]

@[simp] theorem restoreDraw_original
    (d : Draw Sigma Q rho) (ω : Outcome Sigma Q rho) :
    restoreDraw d (eraseDraw d ω) (ω d) = ω := by
  rw [restoreDraw_erase]
  funext e
  by_cases h : e = d <;> simp [Function.update, h]

/-- Every uniform source coordinate is independent of all its other coordinates together. -/
theorem eraseDraw_independent
    (d : Draw Sigma Q rho) :
    IndepFun (eraseDraw d) (fun ω : Outcome Sigma Q rho => ω d)
      (law : Measure (Outcome Sigma Q rho)) := by
  let S : Set (Draw Sigma Q rho) := {e | e ≠ d}
  let T : Set (Draw Sigma Q rho) := {d}
  have hdis : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro e heS heT
    exact heS (Set.mem_singleton_iff.mp heT)
  have hind : iIndepFun
      (fun (e : Draw Sigma Q rho) (ω : Outcome Sigma Q rho) => ω e)
      (law : Measure (Outcome Sigma Q rho)) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have h := iIndepFun.indepFun_set S T hdis hind (fun e => measurable_pi_apply e)
  have hx : Measurable (fun u : T → ℝ => u ⟨d, by simp [T]⟩) :=
    measurable_pi_apply _
  have hc := h.comp measurable_id hx
  change IndepFun
    (fun ω : Outcome Sigma Q rho =>
      fun e : {e : Draw Sigma Q rho // e ≠ d} => ω e.val)
    (fun ω : Outcome Sigma Q rho => ω d)
    (law : Measure (Outcome Sigma Q rho)) at hc
  unfold eraseDraw
  exact hc

/-- Splitting off a source coordinate gives the genuine product law. -/
theorem eraseDraw_joint_law
    (d : Draw Sigma Q rho) :
    Measure.map (fun ω : Outcome Sigma Q rho => (eraseDraw d ω, ω d)) law =
      (Measure.map (eraseDraw d) law).prod uniformCoin := by
  have h := ProbabilityTheory.IndepFun.map_prod_eq_prod_map_map
    (measurable_eraseDraw d).aemeasurable (measurable_pi_apply d).aemeasurable
    (eraseDraw_independent d)
  rw [h]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : Draw Sigma Q rho => uniformCoin) d

open Classical in
theorem measurable_updateDraw (d : Draw Sigma Q rho) :
    Measurable (fun z : Outcome Sigma Q rho × ℝ =>
      Function.update z.1 d z.2) := by
  classical
  apply Measurable.of_eval
  intro e
  by_cases h : e = d
  · subst e
    simpa [Function.update] using
      (measurable_snd :
        Measurable (fun z : Outcome Sigma Q rho × ℝ => z.2))
  · have heval :
        Measurable (fun ω : Outcome Sigma Q rho => ω e) :=
      measurable_pi_apply e
    have hfst :
        Measurable (fun z : Outcome Sigma Q rho × ℝ => z.1) :=
      measurable_fst
    simpa only [Function.update, dite_eq_right h, Function.comp_def] using
      heval.comp hfst

open Classical in
theorem measurable_redraw_mean
    (d : Draw Sigma Q rho) (f : Outcome Sigma Q rho → ℝ) (hf : Measurable f) :
    Measurable (fun ω => ∫ x, f (Function.update ω d x) ∂uniformCoin) :=
  ((hf.comp (measurable_updateDraw d)).stronglyMeasurable.integral_prod_right').measurable

open Classical in
theorem integrable_redraw_mean
    (d : Draw Sigma Q rho) (f : Outcome Sigma Q rho → ℝ)
    (hmeas : Measurable f) (hint : Integrable f law) :
    Integrable (fun ω => ∫ x, f (Function.update ω d x) ∂uniformCoin) law := by
  let joint : Outcome Sigma Q rho → RemainingDraws d × ℝ :=
    fun ω => (eraseDraw d ω, ω d)
  let F : RemainingDraws d × ℝ → ℝ :=
    fun z => f (restoreDraw d z.1 z.2)
  have hjmeas : Measurable joint :=
    (measurable_eraseDraw d).prodMk (measurable_pi_apply d)
  have hFmeas : Measurable F := hmeas.comp (measurable_restoreDraw d)
  have hFint : Integrable F (Measure.map joint law) := by
    apply (integrable_map_measure hFmeas.aestronglyMeasurable hjmeas.aemeasurable).mpr
    simpa only [Function.comp_def, F, joint, restoreDraw_original] using hint
  have hjlaw : Measure.map joint law =
      (Measure.map (eraseDraw d) law).prod uniformCoin := eraseDraw_joint_law d
  have hFprod : Integrable F ((Measure.map (eraseDraw d) law).prod uniformCoin) := by
    rw [← hjlaw]
    exact hFint
  have hinner := hFprod.integral_prod_left
  have hpull := hinner.comp_measurable (measurable_eraseDraw d)
  simpa only [Function.comp_def, F, restoreDraw_erase] using hpull

open Classical in
/-- Integrate a fresh root uniform last, while keeping every other source coordinate fixed. -/
theorem integral_redraw
    (d : Draw Sigma Q rho) (f : Outcome Sigma Q rho → ℝ)
    (hmeas : Measurable f) (hint : Integrable f law) :
    (∫ ω, f ω ∂law) =
      ∫ ω, ∫ x, f (Function.update ω d x) ∂uniformCoin ∂law := by
  let joint : Outcome Sigma Q rho → RemainingDraws d × ℝ :=
    fun ω => (eraseDraw d ω, ω d)
  let F : RemainingDraws d × ℝ → ℝ :=
    fun z => f (restoreDraw d z.1 z.2)
  have hjmeas : Measurable joint :=
    (measurable_eraseDraw d).prodMk (measurable_pi_apply d)
  have hFmeas : Measurable F := hmeas.comp (measurable_restoreDraw d)
  have hFint : Integrable F (Measure.map joint law) := by
    apply (integrable_map_measure hFmeas.aestronglyMeasurable hjmeas.aemeasurable).mpr
    simpa only [Function.comp_def, F, joint, restoreDraw_original] using hint
  have hjlaw : Measure.map joint law =
      (Measure.map (eraseDraw d) law).prod uniformCoin := eraseDraw_joint_law d
  have hFprod : Integrable F ((Measure.map (eraseDraw d) law).prod uniformCoin) := by
    rw [← hjlaw]
    exact hFint
  calc
    (∫ ω, f ω ∂law) = ∫ z, F z ∂Measure.map joint law := by
      rw [integral_map hjmeas.aemeasurable hFmeas.aestronglyMeasurable]
      simp only [F, joint, restoreDraw_original]
    _ = ∫ z, F z ∂((Measure.map (eraseDraw d) law).prod uniformCoin) := by rw [hjlaw]
    _ = ∫ other, ∫ x, F (other, x) ∂uniformCoin ∂Measure.map (eraseDraw d) law :=
      integral_prod F hFprod
    _ = ∫ ω, ∫ x, f (Function.update ω d x) ∂uniformCoin ∂law := by
      rw [integral_map (measurable_eraseDraw d).aemeasurable
        (hFmeas.stronglyMeasurable.integral_prod_right').aestronglyMeasurable]
      simp only [F, restoreDraw_erase]

open Classical in
/-- The order agrees with the sampler: normalization first, final retention last. -/
theorem integral_redraw_twice
    (d e : Draw Sigma Q rho) (f : Outcome Sigma Q rho → ℝ)
    (hmeas : Measurable f) (hint : Integrable f law) :
    (∫ ω, f ω ∂law) =
      ∫ ω, ∫ x, ∫ y,
        f (Function.update (Function.update ω d x) e y)
          ∂uniformCoin ∂uniformCoin ∂law := by
  calc
    (∫ ω, f ω ∂law) =
        ∫ ω, ∫ y, f (Function.update ω e y) ∂uniformCoin ∂law :=
      integral_redraw e f hmeas hint
    _ = ∫ ω, ∫ x, ∫ y,
        f (Function.update (Function.update ω d x) e y)
          ∂uniformCoin ∂uniformCoin ∂law :=
      integral_redraw d (fun ω => ∫ y, f (Function.update ω e y) ∂uniformCoin)
        (measurable_redraw_mean e f hmeas) (integrable_redraw_mean e f hmeas hint)

end EquivalenceCounting.TreeAlgorithm
