import LeanGeneralEquiv.TreeAmplification
import LeanGeneralEquiv.TreeSamplerBridge

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

open Classical in
/-- Final-retention coordinates do not occur in `Union`. -/
@[simp] theorem union_update_final
    (M : Specification Sigma Q rho) (env : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho) (q p : Q) (r s : Nat)
    (m x : ℝ) (t : Tree Sigma rho) :
    union M env (Function.update ω (Draw.final s p t) x) q r m =
      union M env ω q r m := by
  simp [union, Function.update]

open Classical in
/-- The estimated count is computed before every final-retention draw at this step. -/
@[simp] theorem estimate_N_update_final
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q p : Q) (s : Nat) (t : Tree Sigma rho) (x : ℝ) :
    (estimateAndSample M P (Function.update ω (Draw.final s p t) x) env q).N =
      (estimateAndSample M P ω env q).N := by
  simp only [estimateAndSample, union_update_final]

open Classical in
/-- In particular, the final scale is fixed while its final uniform coordinate varies. -/
@[simp] theorem estimate_R_update_final
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q p : Q) (s : Nat) (t : Tree Sigma rho) (x : ℝ) :
    (estimateAndSample M P (Function.update ω (Draw.final s p t) x) env q).R =
      (estimateAndSample M P ω env q).R := by
  rw [estimateAndSample_scale, estimateAndSample_scale, estimate_N_update_final]

open Classical in
/-- Membership after redrawing a single final coordinate, for the actual algorithm. -/
theorem estimate_mem_update_final
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho) (x : ℝ) :
    t ∈ (estimateAndSample M P (Function.update ω (Draw.final r q t) x) env q).S r ↔
      t ∈ union M env ω q r (normalizer M env q) ∧
        x < normalizer M env q / (estimateAndSample M P ω env q).R := by
  classical
  have hupdate :
      Function.update ω (Draw.final r q t) x (Draw.final r q t) = x := by
    simp [Function.update]
  simp only [estimateAndSample, union_update_final, Finset.mem_filter,
    hupdate]

open Classical in
/-- Local adaptive weighted unbiasedness after integrating the final coordinate. -/
theorem estimate_weighted_final_integral
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho) :
    (∫ x,
      (if t ∈ (estimateAndSample M P
          (Function.update ω (Draw.final r q t) x) env q).S r
        then (estimateAndSample M P
          (Function.update ω (Draw.final r q t) x) env q).R else 0)
        ∂uniformCoin) =
      if t ∈ union M env ω q r (normalizer M env q)
        then normalizer M env q else 0 := by
  simp_rw [estimate_R_update_final, estimate_mem_update_final]
  by_cases ht : t ∈ union M env ω q r (normalizer M env q)
  · simpa only [ht, true_and, ite_true] using
      final_retention_weighted_integral
        (estimateAndSample M P ω env q).R (normalizer M env q)
        (normalizer_pos M env q) (normalizer_le_scale M P ω env q)
  · simp [ht]

open Classical in
/-- Both actual root draws cancel, even though the estimated scale depends on the first draw. -/
theorem estimate_weighted_two_draw_integral
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q : Q) (r : Nat) (t : Tree Sigma rho)
    (henv : SamplesAccepted M env) (hR : ∀ p, 0 ≤ (env p).R)
    (hfirst : IsFirstMember M.automaton M.equivalence M.treeOrder q t) :
    (∫ x, ∫ y,
      (let ω' := Function.update
        (Function.update ω (Draw.normalization r q (selectedIndex M q t) t) x)
        (Draw.final r q t) y
      if t ∈ (estimateAndSample M P ω' env q).S r
        then (estimateAndSample M P ω' env q).R else 0)
        ∂uniformCoin ∂uniformCoin) =
      if ∀ i, selectedChildren M hfirst.1 i ∈
          (env ((selectedRoot M hfirst.1).children i)).S r
        then transitionScale env (selectedRoot M hfirst.1) else 0 := by
  have horacle : M.oracle.test q t = true := (M.oracle.correct q t hfirst.1).mpr hfirst
  have hchild0 : 0 ≤ transitionScale env (selectedRoot M hfirst.1) := by
    unfold transitionScale
    exact Finset.prod_nonneg (fun i _ => hR _)
  have hchildm : transitionScale env (selectedRoot M hfirst.1) ≤
      normalizer M env q :=
    transitionScale_le_normalizer M env q _ (selectedRoot_mem M hfirst.1)
  dsimp only
  simp_rw [estimate_weighted_final_integral]
  simp only [mem_union_selected M env _ q r _ henv t hfirst.1,
    Function.update, horacle, and_true]
  by_cases hc : ∀ i, selectedChildren M hfirst.1 i ∈
      (env ((selectedRoot M hfirst.1).children i)).S r
  · simpa [hc] using
      normalization_weighted_integral
        (transitionScale env (selectedRoot M hfirst.1))
        (normalizer M env q)
        (normalizer_pos M env q) hchild0 hchildm
  · simp [hc]

open Classical in
/-- Replacing a root final draw cannot alter any other sample's membership at this step. -/
theorem estimate_other_mem_update_final
    (M : Specification Sigma Q rho) (P : Parameters)
    (env : Environment Sigma Q rho) (ω : Outcome Sigma Q rho)
    (q : Q) (r s : Nat) (t u : Tree Sigma rho) (x : ℝ)
    (hneq : Draw.final r q u ≠ Draw.final s q t) :
    u ∈ (estimateAndSample M P (Function.update ω (Draw.final s q t) x) env q).S r ↔
      u ∈ (estimateAndSample M P ω env q).S r := by
  simp only [estimateAndSample, union_update_final, Finset.mem_filter]
  simp only [Function.update, dite_eq_right hneq]

end EquivalenceCounting.TreeAlgorithm
