import LeanGeneralEquiv.TreeScaleBounds
import LeanGeneralEquiv.TreeCanonicalBank

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v
variable {Sigma : Type u} {Q : Type v} {rho : Nat}

private theorem foldMax_map_mono {T : Type*} (xs : List T) (f g : T → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).foldr max 1 ≤ (xs.map g).foldr max 1 := by
  revert h
  induction xs with
  | nil => intro _; exact le_refl _
  | cons x xs ih =>
      intro h
      change max (f x) ((xs.map f).foldr max 1) ≤ max (g x) ((xs.map g).foldr max 1)
      exact max_le_max (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem normalizer_le_scaleNormalizer
    (M : Specification Sigma Q rho) (env : Environment Sigma Q rho)
    (b : Q → ℝ) (h0 : ∀ p, 0 ≤ (env p).R) (hle : ∀ p, (env p).R ≤ b p) (q : Q) :
    normalizer M env q ≤ scaleNormalizer M b q := by
  apply foldMax_map_mono
  intro τ hτ
  exact Finset.prod_le_prod₀ (fun i _ => h0 _) (fun i _ => hle _)

private theorem foldMaxNat_one_le (xs : List Nat) : 1 ≤ xs.foldr max 1 := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih => exact ih.trans (le_max_right _ _)

private theorem cast_foldMaxNat (xs : List Nat) :
    ((xs.foldr max 1 : Nat) : ℝ) =
      (xs.map (fun (x : Nat) => (x : ℝ))).foldr max 1 := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.foldr_nil, Nat.cast_one]
  | cons x xs ih =>
      simp only [List.foldr_cons, List.map_cons, Nat.cast_max, ih]

noncomputable def boundNormalizer
    (M : Specification Sigma Q rho) (b : Q → Nat) (q : Q) : Nat :=
  ((M.incoming q).attach.map (fun τ => ∏ i : Fin τ.val.arity, b (τ.val.children i))).foldr max 1

theorem boundNormalizer_pos
    (M : Specification Sigma Q rho) (b : Q → Nat) (q : Q) : 0 < boundNormalizer M b q :=
  foldMaxNat_one_le _

theorem boundNormalizer_cast
    (M : Specification Sigma Q rho) (b : Q → Nat) (q : Q) :
    (boundNormalizer M b q : ℝ) =
      scaleNormalizer M (fun p => (b p : ℝ)) q := by
  unfold boundNormalizer scaleNormalizer
  rw [cast_foldMaxNat]
  simp only [List.map_map, Function.comp_def, Nat.cast_prod]
  rw [List.attach_map_val
    (f := fun τ : IncomingTransition Sigma Q rho =>
      ∏ i : Fin τ.arity, (b (τ.children i) : ℝ))]

/-- A finite deterministic bound; it is used for integrability, not runtime. -/
noncomputable def deterministicBound (M : Specification Sigma Q rho) (q : Q) : Nat :=
  ((M.incoming q).attach.map (fun τ =>
    ∏ i : Fin τ.val.arity, deterministicBound M (τ.val.children i))).foldr max 1 *
      (stateClassCount M q + 2)
termination_by M.size q
decreasing_by exact M.child_size_lt q τ.val τ.property i

theorem deterministicBound_eq (M : Specification Sigma Q rho) (q : Q) :
    deterministicBound M q =
      boundNormalizer M (deterministicBound M) q * (stateClassCount M q + 2) := by
  rw [deterministicBound]
  rfl

theorem deterministicBound_pos (M : Specification Sigma Q rho) (q : Q) :
    0 < deterministicBound M q := by
  rw [deterministicBound_eq]
  exact Nat.mul_pos (boundNormalizer_pos M _ q) (by omega)

theorem medianOf_le {g : Nat} (v : Fin g → ℝ) (C : ℝ)
    (hg : 0 < g) (hv : ∀ i, v i ≤ C) : medianOf v ≤ C := by
  unfold medianOf
  rw [dite_eq_left hg]
  exact hv _

theorem medianOfMeans_le (P : Parameters)
    (hats : Nat → Finset (Tree Sigma rho)) (C : ℝ)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma)
    (hhats : ∀ r, ((hats r).card : ℝ) ≤ C) :
    medianOfMeans P hats ≤ C := by
  apply medianOf_le _ C hgamma
  intro b
  unfold blockMean
  apply (div_le_iff₀ (by exact_mod_cast hbeta : (0 : ℝ) < (P.beta : ℝ))).mpr
  calc
    (∑ j ∈ Finset.range P.beta, ((hats (P.beta * b.val + j)).card : ℝ))
        ≤ ∑ _j ∈ Finset.range P.beta, C := Finset.sum_le_sum (fun j _ => hhats _)
    _ = C * (P.beta : ℝ) := by simp [mul_comm]

theorem union_card_le_stateClassCount
    (M : Specification Sigma Q rho) (env : Environment Sigma Q rho)
    (ω : Outcome Sigma Q rho) (q : Q) (r : Nat) (m : ℝ)
    (henv : SamplesCanonical M env) :
    (union M env ω q r m).card ≤ stateClassCount M q := by
  have hsub : union M env ω q r m ⊆ canonicalBank M q := by
    intro t ht
    exact (mem_canonicalBank M q t).mpr
      (union_firstMember M env ω q r m (fun p r t ht => (henv p r t ht).1) ht)
  have h := Finset.card_le_card hsub
  rw [canonicalBank_card, TreeFinite.acceptedClasses_card] at h
  exact h

theorem estimateAndSample_deterministicBound
    (M : Specification Sigma Q rho) (P : Parameters)
    (ω : Outcome Sigma Q rho) (env : Environment Sigma Q rho) (q : Q)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (hcanonical : SamplesCanonical M env)
    (hR0 : ∀ p, 0 ≤ (env p).R)
    (hR : ∀ p, (env p).R ≤ (deterministicBound M p : ℝ)) :
    (estimateAndSample M P ω env q).R ≤ (deterministicBound M q : ℝ) := by
  let b := boundNormalizer M (deterministicBound M) q
  let C := stateClassCount M q
  let m := normalizer M env q
  have hb : 1 ≤ b := boundNormalizer_pos M _ q
  have hC : 1 ≤ C := stateClassCount_pos M q
  have hm : m ≤ (b : ℝ) := by
    rw [show (b : ℝ) = scaleNormalizer M (fun p => (deterministicBound M p : ℝ)) q
      from boundNormalizer_cast M _ q]
    exact normalizer_le_scaleNormalizer M env _ hR0 hR q
  have hm0 : 0 ≤ m := (normalizer_pos M env q).le
  have hhats : ∀ r, ((union M env ω q r m).card : ℝ) ≤ (C : ℝ) := by
    intro r
    exact_mod_cast union_card_le_stateClassCount M env ω q r m hcanonical
  have hmed := medianOfMeans_le P (fun r => union M env ω q r m) (C : ℝ) hbeta hgamma hhats
  have hraw : m * medianOfMeans P (fun r => union M env ω q r m) ≤
      (1 : ℝ) * ((b * C : Nat) : ℝ) := by
    calc
      _ ≤ m * (C : ℝ) := mul_le_mul_of_nonneg_left hmed hm0
      _ ≤ (b : ℝ) * (C : ℝ) := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg C)
      _ = _ := by simp
  have hrawCount : 1 ≤ b * C := by simpa only [Nat.one_mul] using Nat.mul_le_mul hb hC
  have hN : (estimateAndSample M P ω env q).N ≤ ((b * C : Nat) : ℝ) := by
    change roundUp P.epsilon
      (m * medianOfMeans P (fun r => union M env ω q r m)) ≤ _
    refine (min_le_left _ _).trans ?_
    simpa only [one_mul] using
      (nextMultiple_upper (by norm_num : (0 : ℝ) < 1) hrawCount hraw)
  have hkR : (1 : ℝ) ≤ (P.kappa : ℝ) := by exact_mod_cast hkappa
  have hk0 : (0 : ℝ) < (P.kappa : ℝ) := zero_lt_one.trans_le hkR
  have hNdiv : (estimateAndSample M P ω env q).N / (P.kappa : ℝ) ≤ ((b * C : Nat) : ℝ) := by
    apply (div_le_iff₀ hk0).mpr
    apply hN.trans
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hkR (Nat.cast_nonneg (b * C))
  have htarget : (deterministicBound M q : ℝ) = (b : ℝ) * ((C : ℝ) + 2) := by
    rw [deterministicBound_eq]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, b, C]
  rw [estimateAndSample_scale, htarget]
  apply max_le
  · have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have hbc : ((b * C : Nat) : ℝ) ≤ (b : ℝ) * ((C : ℝ) + 2) := by
      rw [Nat.cast_mul]
      nlinarith
    exact hNdiv.trans hbc

theorem run_deterministicBound
    (M : Specification Sigma Q rho) (P : Parameters) (ω : Outcome Sigma Q rho)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (schedule : List Q) (env : Environment Sigma Q rho)
    (henv : SamplesCanonical M env ∧
      ∀ p, 0 ≤ (env p).R ∧ (env p).R ≤ (deterministicBound M p : ℝ)) :
    SamplesCanonical M (TreeReplay.run (estimateAndSample M P ω) schedule env) ∧
      ∀ p, 0 ≤ (TreeReplay.run (estimateAndSample M P ω) schedule env p).R ∧
        (TreeReplay.run (estimateAndSample M P ω) schedule env p).R ≤
        (deterministicBound M p : ℝ) := by
  revert henv
  induction schedule generalizing env with
  | nil => intro henv; exact henv
  | cons q qs ih =>
      intro henv
      rw [TreeReplay.run_cons]
      apply ih
      refine ⟨update_samplesCanonical M P ω env q henv.1, ?_⟩
      intro p
      by_cases hp : p = q
      · subst p
        simp only [Function.update]
        exact ⟨(zero_le_one.trans (one_le_scale M P ω env q)),
          estimateAndSample_deterministicBound M P ω env q hbeta hgamma hkappa henv.1
            (fun p => (henv.2 p).1) (fun p => (henv.2 p).2)⟩
      · simpa [Function.update, hp] using henv.2 p

theorem uncapped_R_le_deterministicBound
    (M : Specification Sigma Q rho) (P : Parameters) (ω : Outcome Sigma Q rho)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma)
    (hkappa : 1 ≤ P.kappa) (q : Q) :
    0 ≤ (uncappedEnvironment M P ω q).R ∧
      (uncappedEnvironment M P ω q).R ≤ (deterministicBound M q : ℝ) := by
  apply (run_deterministicBound M P ω hbeta hgamma hkappa
    M.schedule initialEnvironment ?_).2 q
  refine ⟨?_, ?_⟩
  · intro p r t ht
    change t ∈ (∅ : Finset (Tree Sigma rho)) at ht
    simp at ht
  · intro p
    change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (deterministicBound M p : ℝ)
    refine ⟨zero_le_one, ?_⟩
    exact_mod_cast
      (show 1 ≤ deterministicBound M p from deterministicBound_pos M p)

open Classical in
theorem uncapped_weighted_membership_bound
    (M : Specification Sigma Q rho) (P : Parameters)
    (hbeta : 0 < P.beta) (hgamma : 0 < P.gamma) (hkappa : 1 ≤ P.kappa)
    (q : Q) (r : Nat) (t : Tree Sigma rho) (ω : Outcome Sigma Q rho) :
    |if t ∈ (uncappedEnvironment M P ω q).S r
      then (uncappedEnvironment M P ω q).R else 0| ≤
        (deterministicBound M q : ℝ) := by
  have hR := uncapped_R_le_deterministicBound M P ω hbeta hgamma hkappa q
  split_ifs with ht
  · simpa only [abs_of_nonneg hR.1] using hR.2
  · simp only [abs_zero]
    exact Nat.cast_nonneg _

end EquivalenceCounting.TreeAlgorithm
