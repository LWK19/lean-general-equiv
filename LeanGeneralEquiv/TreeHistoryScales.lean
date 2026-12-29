import LeanGeneralEquiv.TreeHistory
import LeanGeneralEquiv.TreeScaleBounds

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

theorem deriveScales_recurrence
    (M : Specification Sigma Q rho) (P : Parameters) (N : Q → ℝ) (q : Q) :
    deriveScales M P M.schedule N q =
      max (scaleNormalizer M (deriveScales M P M.schedule N) q)
        (N q / (P.kappa : ℝ)) := by
  obtain ⟨pre, post, hs⟩ := List.append_of_mem (M.schedule_complete q)
  let env : Q → ℝ := TreeReplay.run (deriveScaleStep M P N) pre (fun _ => 1)
  have hchildren : ∀ τ ∈ M.incoming q, ∀ i,
      (scaleEnvironment env (τ.children i) : Entry Sigma rho).R =
        deriveScales M P M.schedule N (τ.children i) := by
    intro τ hτ i
    exact (deriveFullScales_prefix M P N pre (q :: post) hs
      (τ.children i) (child_in_prefix M pre post q hs hτ i)).symm
  have hm : normalizer M (scaleEnvironment env) q =
      fixedNormalizer M (deriveScales M P M.schedule N) q :=
    normalizer_ext M _ _ q hchildren
  have hnodup : (pre ++ q :: post).Nodup := hs ▸ M.schedule_nodup
  have hnot : q ∉ post :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hq : deriveScales M P M.schedule N q =
      deriveScaleStep M P N env q := by
    unfold deriveScales
    rw [hs, TreeReplay.run_result_at _ pre post _ q hnot]
  rw [hq]
  change max (normalizer M (scaleEnvironment env) q) (N q / (P.kappa : ℝ)) = _
  rw [hm]
  rfl

theorem derived_scale_bound
    (M : Specification Sigma Q rho) (P : Parameters) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    (N : Q → ℝ) {n : Nat} {Amax Bmax : ℝ}
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : ∀ q, A (M.size q) ≤ Amax) (hBq : ∀ q, B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ 1 + P.epsilon) (heps : P.epsilon ≤ 1)
    (hkappa : 0 < P.kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ (P.kappa : ℝ))
    (hN0 : ∀ z, 0 ≤ N z)
    (hN : ∀ z, N z ≤ (1 + P.epsilon) * (stateClassCount M z : ℝ))
    (q : Q) :
    deriveScales M P M.schedule N q = 1 ∨
      deriveScales M P M.schedule N q ≤
        (stateClassCount M q : ℝ) / ((n : ℝ) * Bmax) := by
  exact scale_bound_global M hgrowth (deriveScales M P M.schedule N) N
    P.epsilon (P.kappa : ℝ) (deriveScales_recurrence M P N)
    q hn hA hB (hAq q) (hBq q) heps0 heps
    (by exact_mod_cast hkappa) hlarge (fun z _ => hN0 z) (fun z _ => hN z)

open Classical in
theorem goodPrefixHistories_scale_bound [Fintype Q]
    (M : Specification Sigma Q rho) (P : Parameters) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {n U : Nat} {Amax Bmax : ℝ} (pre : List Q) {h : Q → ℝ}
    (hh : h ∈ goodPrefixHistories M P (stateClassCount M) U pre)
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : ∀ q, A (M.size q) ≤ Amax) (hBq : ∀ q, B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ P.epsilon) (heps : P.epsilon ≤ 1)
    (hkappa : 0 < P.kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ (P.kappa : ℝ))
    (q : Q) : h q = 1 ∨ h q ≤ (stateClassCount M q : ℝ) / ((n : ℝ) * Bmax) := by
  obtain ⟨N, hgrid, hupper, hgood, houtside, rfl⟩ := (Finset.mem_filter.mp hh).2
  apply derived_scale_bound M P hgrowth N hn hA hB hAq hBq
    (by linarith) heps hkappa hlarge
  · intro z
    by_cases hz : z ∈ pre
    · exact (mul_nonneg (by linarith : 0 ≤ 1 - P.epsilon)
        (Nat.cast_nonneg _)).trans (hgood z hz).1
    · rw [houtside z hz]
      norm_num
  · intro z
    by_cases hz : z ∈ pre
    · exact (hgood z hz).2
    · rw [houtside z hz]
      have hC : (1 : ℝ) ≤ (stateClassCount M z : ℝ) := by
        exact_mod_cast (show 1 ≤ stateClassCount M z from stateClassCount_pos M z)
      have h := mul_le_mul (show (1 : ℝ) ≤ 1 + P.epsilon by linarith)
        hC zero_le_one (show 0 ≤ 1 + P.epsilon by linarith)
      simpa only [one_mul] using h

theorem goodPrefixHistories_normalizer_le_count [Fintype Q]
    (M : Specification Sigma Q rho) (P : Parameters) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {n U : Nat} {Amax Bmax : ℝ} (pre : List Q) {h : Q → ℝ}
    (hh : h ∈ goodPrefixHistories M P (stateClassCount M) U pre)
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : ∀ q, A (M.size q) ≤ Amax) (hBq : ∀ q, B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ P.epsilon) (heps : P.epsilon ≤ 1)
    (hkappa : 0 < P.kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ (P.kappa : ℝ))
    (q : Q) : fixedNormalizer M h q ≤ (stateClassCount M q : ℝ) := by
  have hvalid := goodPrefixHistories_valid M P (stateClassCount M) U pre hh
  have hC : (1 : ℝ) ≤ (stateClassCount M q : ℝ) := by
    exact_mod_cast (show 1 ≤ stateClassCount M q from stateClassCount_pos M q)
  rcases goodPrefixHistories_scale_bound M P hgrowth pre hh hn hA hB hAq hBq
      heps0 heps hkappa hlarge q with hone | hsmall
  · exact (hvalid q).trans (by simpa only [hone] using hC)
  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hden : (1 : ℝ) ≤ (n : ℝ) * Bmax := by
      simpa only [one_mul] using mul_le_mul hnr hB zero_le_one (zero_le_one.trans hnr)
    have hdiv : (stateClassCount M q : ℝ) / ((n : ℝ) * Bmax) ≤ (stateClassCount M q : ℝ) := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr
      simpa only [mul_one]
        using mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg (stateClassCount M q))
    exact (hvalid q).trans (hsmall.trans hdiv)

theorem goodPrefixHistories_mean_ge_one [Fintype Q]
    (M : Specification Sigma Q rho) (P : Parameters) {A B : Nat → ℝ}
    (hgrowth : ProductGrowthBound M.equivalence A B)
    {n U : Nat} {Amax Bmax : ℝ} (pre : List Q) {h : Q → ℝ}
    (hh : h ∈ goodPrefixHistories M P (stateClassCount M) U pre)
    (hn : 0 < n) (hA : 1 ≤ Amax) (hB : 1 ≤ Bmax)
    (hAq : ∀ q, A (M.size q) ≤ Amax) (hBq : ∀ q, B (M.size q) ≤ Bmax)
    (heps0 : 0 ≤ P.epsilon) (heps : P.epsilon ≤ 1)
    (hkappa : 0 < P.kappa)
    (hlarge : 2 * (n : ℝ) * Amax * Bmax ^ 2 ≤ (P.kappa : ℝ))
    (q : Q) : (1 : ℝ) ≤ (stateClassCount M q : ℝ) / fixedNormalizer M h q := by
  apply (le_div_iff₀ (fixedNormalizer_pos M h q)).mpr
  simpa only [one_mul] using goodPrefixHistories_normalizer_le_count M P hgrowth
    pre hh hn hA hB hAq hBq heps0 heps hkappa hlarge q

end EquivalenceCounting.TreeAlgorithm
