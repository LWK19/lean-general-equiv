import LeanGeneralEquiv.TreeConnections
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace EquivalenceCounting
namespace TreeProcess.Concentration

variable {Ω : Type*} [MeasurableSpace Ω]

theorem prob_nonneg (ν : Measure Ω) (E : Set Ω) : 0 ≤ prob ν E :=
  ENNReal.toReal_nonneg

theorem prob_union_le
    (ν : Measure Ω) [IsProbabilityMeasure ν] (E F : Set Ω) :
    prob ν (E ∪ F) ≤ prob ν E + prob ν F := by
  unfold prob
  calc
    (ν (E ∪ F)).toReal ≤ (ν E + ν F).toReal :=
      ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν E, measure_ne_top ν F⟩)
        (measure_union_le E F)
    _ = (ν E).toReal + (ν F).toReal :=
      ENNReal.toReal_add (measure_ne_top ν E) (measure_ne_top ν F)

/-- Markov's inequality for the real-valued sample count. -/
theorem budget_probability_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (b : ℝ) (hb : 0 < b)
    (hX : Integrable X ν) (hX0 : ∀ ω, 0 ≤ X ω)
    (hE : MeasurableSet {ω | b ≤ X ω}) :
    prob ν {ω | b ≤ X ω} ≤ (∫ ω, X ω ∂ν) / b := by
  let E : Set Ω := {ω | b ≤ X ω}
  have hind : Integrable (E.indicator (fun _ : Ω => b)) ν :=
    (integrable_const b).indicator hE
  have hpoint : ∀ ω, E.indicator (fun _ : Ω => b) ω ≤ X ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      change b ≤ X ω at hω
      exact hω
    · simpa only [Set.indicator_of_notMem hω] using hX0 ω
  have hmono := integral_mono_ae hind hX (Filter.Eventually.of_forall hpoint)
  have hconst :
      (∫ ω, E.indicator (fun _ : Ω => b) ω ∂ν) = b * prob ν E := by
    rw [integral_indicator hE]
    simp [E, prob, Measure.real, mul_comm]
  rw [hconst] at hmono
  change prob ν E ≤ (∫ ω, X ω ∂ν) / b
  exact (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using hmono)

theorem power_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact mul_le_mul ih hab ha (pow_nonneg (ha.trans hab) n)

open Classical in
/-- A lower scale on good histories bounds expected sample count without conditioning. -/
theorem guarded_sample_sum_integral_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {T : Type*} (s : Finset T) (events : T → Set Ω) (good : Set Ω)
    (R : Ω → ℝ) (c : ℝ) (hc : 0 < c)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hlower : ∀ ω ∈ good, c ≤ R ω)
    (hgood : MeasurableSet good)
    (hevents : ∀ t ∈ s, MeasurableSet (events t))
    (hweighted : ∀ t ∈ s, Integrable ((events t).indicator R) ν)
    (hmean : ∀ t ∈ s, (∫ ω, (events t).indicator R ω ∂ν) ≤ 1) :
    (∫ ω, ∑ t ∈ s,
      (if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) ∂ν) ≤
        (s.card : ℝ) / c := by
  have hint : ∀ t ∈ s, Integrable
      (fun ω => if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) ν := by
    intro t ht
    have hconst : Integrable (fun _ : Ω => (1 : ℝ)) ν :=
      integrable_const _
    have heq :
        (fun ω : Ω => if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) =
          (good ∩ events t).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ good ∩ events t
      · have hω' : ω ∈ good ∧ ω ∈ events t := hω
        rw [ite_eq_left hω', Set.indicator_of_mem hω]
      · have hω' : ¬ (ω ∈ good ∧ ω ∈ events t) := hω
        rw [ite_eq_right hω', Set.indicator_of_notMem hω]
    rw [heq]
    exact hconst.indicator (hgood.inter (hevents t ht))
  have hterm : ∀ t ∈ s,
      (∫ ω, (if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) ∂ν) ≤ 1 / c := by
    intro t ht
    have hp : ∀ ω,
        (if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) ≤
          c⁻¹ * (events t).indicator R ω := by
      intro ω
      by_cases he : ω ∈ events t
      · rw [Set.indicator_of_mem he]
        by_cases hg : ω ∈ good
        · simp only [hg, he, and_self, ite_true]
          have h := hlower ω hg
          have hcR : (1 : ℝ) ≤ R ω / c :=
            (le_div_iff₀ hc).mpr (by simpa using h)
          simpa only [one_mul, div_eq_mul_inv, mul_comm] using hcR
        · simp only [hg, false_and, ite_false]
          exact mul_nonneg (inv_nonneg.mpr hc.le) (hR0 ω)
      · simp only [he, and_false, ite_false, Set.indicator_of_notMem he, mul_zero,
          le_refl]
    calc
      _ ≤ ∫ ω, c⁻¹ * (events t).indicator R ω ∂ν :=
        integral_mono_ae (hint t ht) ((hweighted t ht).const_mul c⁻¹)
          (Filter.Eventually.of_forall hp)
      _ = c⁻¹ * (∫ ω, (events t).indicator R ω ∂ν) := integral_const_mul _ _
      _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left (hmean t ht) (inv_nonneg.mpr hc.le)
      _ = 1 / c := by simp only [mul_one, one_div]
  rw [integral_finsetSum s hint]
  calc
    (∑ t ∈ s, ∫ ω,
      (if ω ∈ good ∧ ω ∈ events t then (1 : ℝ) else 0) ∂ν) ≤
        ∑ _t ∈ s, 1 / c := Finset.sum_le_sum (fun t ht => hterm t ht)
    _ = (s.card : ℝ) / c := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

private theorem power_le_one
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : Nat) : p ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih hp0).trans (by simpa using hp1)

private theorem power_antitone
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n m : Nat} (hnm : n ≤ m) : p ^ m ≤ p ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add]
  calc
    p ^ n * p ^ d ≤ p ^ n * 1 :=
      mul_le_mul_of_nonneg_left (power_le_one hp0 hp1 d) (pow_nonneg hp0 _)
    _ = p ^ n := mul_one _

open Classical in
/-- The elementary majority bound used for independent outer runs. -/
theorem majority_failure_sq_le
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : Nat} (E : Fin g → Set Ω)
    (hInter : ∀ F : Finset (Fin g),
      prob ν (⋂ i ∈ F, E i) ≤ (3 / 16 : ℝ) ^ F.card) :
    (prob ν {ω | g ≤
      2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}) ^ 2 ≤
      (3 / 4 : ℝ) ^ g := by
  let k := (g + 1) / 2
  let A : Set Ω := {ω | g ≤
    2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}
  have hcover : A ⊆
      ⋃ F ∈ (Finset.univ : Finset (Fin g)).powersetCard k,
        ⋂ i ∈ F, E i := by
    intro ω hω
    have hk : k ≤ (Finset.univ.filter (fun i => ω ∈ E i)).card := by
      dsimp [A, k] at *
      omega
    obtain ⟨F, hsub, hcard⟩ := Finset.exists_subset_card_eq hk
    apply Set.mem_iUnion₂.mpr
    refine ⟨F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
    apply Set.mem_iInter₂.mpr
    intro i hi
    exact (Finset.mem_filter.mp (hsub hi)).2
  have hcount :
      (((Finset.univ : Finset (Fin g)).powersetCard k).card : ℝ) ≤ 2 ^ g := by
    have hc : ((Finset.univ : Finset (Fin g)).powersetCard k).card ≤ 2 ^ g := by
      calc
        _ ≤ ((Finset.univ : Finset (Fin g)).powerset).card := by
          rw [Finset.powersetCard_eq_filter]
          exact Finset.card_filter_le _ _
        _ = 2 ^ g := by simp
    exact_mod_cast hc
  have hbound : prob ν A ≤ (2 : ℝ) ^ g * (3 / 16 : ℝ) ^ k := by
    calc
      prob ν A ≤ prob ν
          (⋃ F ∈ (Finset.univ : Finset (Fin g)).powersetCard k,
            ⋂ i ∈ F, E i) := prob_mono ν hcover
      _ ≤ ∑ F ∈ (Finset.univ : Finset (Fin g)).powersetCard k,
          prob ν (⋂ i ∈ F, E i) := prob_biUnion_le ν _ _
      _ ≤ ∑ F ∈ (Finset.univ : Finset (Fin g)).powersetCard k,
          (3 / 16 : ℝ) ^ F.card := Finset.sum_le_sum (fun F _ => hInter F)
      _ = ∑ _F ∈ (Finset.univ : Finset (Fin g)).powersetCard k,
          (3 / 16 : ℝ) ^ k := by
        apply Finset.sum_congr rfl
        intro F hF
        rw [(Finset.mem_powersetCard.mp hF).2]
      _ = (((Finset.univ : Finset (Fin g)).powersetCard k).card : ℝ) *
          (3 / 16 : ℝ) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ g * (3 / 16 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
  have hsquare : (prob ν A) ^ 2 ≤
      ((2 : ℝ) ^ g * (3 / 16 : ℝ) ^ k) ^ 2 := by
    have hp := prob_nonneg ν A
    have hnonneg : 0 ≤ (2 : ℝ) ^ g * (3 / 16 : ℝ) ^ k := by positivity
    nlinarith
  have hkg : g ≤ 2 * k := by dsimp [k]; omega
  have hpower : (3 / 16 : ℝ) ^ (2 * k) ≤ (3 / 16 : ℝ) ^ g :=
    power_antitone (by norm_num) (by norm_num) hkg
  have htwo : ((2 : ℝ) ^ g) ^ 2 = (4 : ℝ) ^ g := by
    rw [← pow_mul, Nat.mul_comm g 2, pow_mul]
    norm_num
  have hp : ((3 / 16 : ℝ) ^ k) ^ 2 = (3 / 16 : ℝ) ^ (2 * k) := by
    rw [← pow_mul, Nat.mul_comm k 2]
  calc
    (prob ν A) ^ 2 ≤ ((2 : ℝ) ^ g * (3 / 16 : ℝ) ^ k) ^ 2 := hsquare
    _ = (4 : ℝ) ^ g * (3 / 16 : ℝ) ^ (2 * k) := by rw [mul_pow, htwo, hp]
    _ ≤ (4 : ℝ) ^ g * (3 / 16 : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = (3 / 4 : ℝ) ^ g := by rw [← mul_pow]; norm_num

open Classical in
theorem majority_failure_le_delta
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {g : Nat} (E : Fin g → Set Ω)
    (hInter : ∀ F : Finset (Fin g),
      prob ν (⋂ i ∈ F, E i) ≤ (3 / 16 : ℝ) ^ F.card)
    (delta : ℝ) (hdelta : 0 < delta)
    (hsize : 8 * Real.log delta⁻¹ ≤ (g : ℝ)) :
    prob ν {ω | g ≤
      2 * (Finset.univ.filter (fun i => ω ∈ E i)).card} ≤ delta := by
  have hsq := majority_failure_sq_le ν E hInter
  have hbase : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hpow : (3 / 4 : ℝ) ^ g ≤ Real.exp (-(g : ℝ) / 4) := by
    calc
      (3 / 4 : ℝ) ^ g ≤ (Real.exp (-(1 / 4 : ℝ))) ^ g :=
        power_mono_nonneg (by norm_num) hbase g
      _ = Real.exp (-(g : ℝ) / 4) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hexp : Real.exp (-(g : ℝ) / 4) ≤ delta ^ 2 := by
    calc
      Real.exp (-(g : ℝ) / 4) ≤ Real.exp (-(2 * Real.log delta⁻¹)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = Real.exp ((2 : ℝ) * Real.log delta) := by
        rw [Real.log_inv]
        congr 1
        ring
      _ = (Real.exp (Real.log delta)) ^ 2 := by
        simpa using Real.exp_nat_mul (Real.log delta) 2
      _ = delta ^ 2 := by rw [Real.exp_log hdelta]
  have hfinal := hsq.trans (hpow.trans hexp)
  have hp := prob_nonneg ν
    {ω | g ≤ 2 * (Finset.univ.filter (fun i => ω ∈ E i)).card}
  nlinarith

end TreeProcess.Concentration

namespace TreeAlgorithm

variable {Sigma : Type*} {Q : Type*} {rho : Nat}

open TreeProcess.Concentration

/-- A weighted final-retention draw cancels its adaptive sampling scale. -/
theorem final_retention_weighted_integral
    (R m : ℝ) (hm : 0 < m) (hmR : m ≤ R) :
    (∫ x, (if x < m / R then R else 0) ∂uniformCoin) = m := by
  have hR : 0 < R := hm.trans_le hmR
  have hp0 : 0 ≤ m / R := div_nonneg hm.le hR.le
  have hp1 : m / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa using hmR)
  have hset : MeasurableSet {x : ℝ | x < m / R} :=
    measurableSet_lt measurable_id measurable_const
  have heq : (fun x : ℝ => if x < m / R then R else 0) =
      ({x : ℝ | x < m / R} : Set ℝ).indicator (fun _ => R) := by
    funext x
    by_cases hx : x < m / R <;> simp [hx]
  rw [heq, integral_indicator hset]
  simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul,
    Measure.real, uniformCoin_lt hp0 hp1, ENNReal.toReal_ofReal hp0]
  field_simp [ne_of_gt hR]

/-- The normalizing draw cancels the product normalizer. -/
theorem normalization_weighted_integral
    (childMass m : ℝ) (hm : 0 < m)
    (hc0 : 0 ≤ childMass) (hcm : childMass ≤ m) :
    (∫ x, (if x < childMass / m then m else 0) ∂uniformCoin) = childMass := by
  have hp0 : 0 ≤ childMass / m := div_nonneg hc0 hm.le
  have hp1 : childMass / m ≤ 1 :=
    (div_le_iff₀ hm).mpr (by simpa using hcm)
  have hset : MeasurableSet {x : ℝ | x < childMass / m} :=
    measurableSet_lt measurable_id measurable_const
  have heq : (fun x : ℝ => if x < childMass / m then m else 0) =
      ({x : ℝ | x < childMass / m} : Set ℝ).indicator (fun _ => m) := by
    funext x
    by_cases hx : x < childMass / m <;> simp [hx]
  rw [heq, integral_indicator hset]
  simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul,
    Measure.real, uniformCoin_lt hp0 hp1, ENNReal.toReal_ofReal hp0]
  field_simp [ne_of_gt hm]

open Classical in
/-- `R` may depend on the normalization draw; it is fixed only during the final draw. -/
theorem adaptive_two_stage_weighted_integral
    (R : ℝ → ℝ) (childMass m : ℝ) (active : Prop)
    (hm : 0 < m) (hc0 : 0 ≤ childMass) (hcm : childMass ≤ m)
    (hR : ∀ x, m ≤ R x) :
    (∫ x, ∫ y,
      (if active ∧ x < childMass / m ∧ y < m / R x then R x else 0)
        ∂uniformCoin ∂uniformCoin) =
      if active then childMass else 0 := by
  have hinner : ∀ x,
      (∫ y,
        (if active ∧ x < childMass / m ∧ y < m / R x then R x else 0)
          ∂uniformCoin) =
        if active ∧ x < childMass / m then m else 0 := by
    intro x
    by_cases ha : active
    · by_cases hx : x < childMass / m
      · simpa only [ha, hx, true_and, ite_true] using
          final_retention_weighted_integral (R x) m hm (hR x)
      · simp [hx]
    · simp [ha]
  simp_rw [hinner]
  by_cases ha : active
  · simpa only [ha, true_and, ite_true] using
      normalization_weighted_integral childMass m hm hc0 hcm
  · simp [ha]

open Classical in
/-- Fubini turns the local adaptive cancellation into an ordinary expectation. -/
theorem adaptive_two_stage_weighted_expectation
    (R : ℝ → ℝ) (childMass m : ℝ) (active : Prop)
    (hm : 0 < m) (hc0 : 0 ≤ childMass) (hcm : childMass ≤ m)
    (hR : ∀ x, m ≤ R x)
    (hint : Integrable
      (fun z : ℝ × ℝ =>
        if active ∧ z.1 < childMass / m ∧ z.2 < m / R z.1 then R z.1 else 0)
      (uniformCoin.prod uniformCoin)) :
    (∫ z : ℝ × ℝ,
      (if active ∧ z.1 < childMass / m ∧ z.2 < m / R z.1 then R z.1 else 0)
        ∂(uniformCoin.prod uniformCoin)) =
      if active then childMass else 0 := by
  rw [integral_prod _ hint]
  exact adaptive_two_stage_weighted_integral R childMass m active hm hc0 hcm hR

/-- Finite independent outer-run events have their ordinary product probability. -/
theorem runsLaw_intersection
    (E : Set (Outcome Sigma Q rho)) (hE : MeasurableSet E)
    {g : Nat} (F : Finset (Fin g)) :
    prob (runsLaw : Measure (RunOutcomes Sigma Q rho))
        (⋂ i ∈ F, {ω | ω i.val ∈ E}) =
      (prob (law : Measure (Outcome Sigma Q rho)) E) ^ F.card := by
  have hset :
      (⋂ i ∈ F, {ω : RunOutcomes Sigma Q rho | ω i.val ∈ E}) =
        ((F.image Fin.val : Finset Nat) : Set Nat).pi (fun _ => E) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi,
      Finset.mem_coe, Finset.mem_image]
    constructor
    · intro h n hn
      obtain ⟨i, hi, rfl⟩ := hn
      exact h i hi
    · intro h i hi
      exact h i.val ⟨i, hi, rfl⟩
  have hprob :
      (runsLaw : Measure (RunOutcomes Sigma Q rho))
          (⋂ i ∈ F, {ω | ω i.val ∈ E}) =
        ∏ _i ∈ F.image Fin.val, (law : Measure (Outcome Sigma Q rho)) E := by
    rw [hset]
    unfold runsLaw
    exact Measure.infinitePi_pi
      (fun _ : Nat => (law : Measure (Outcome Sigma Q rho))) (fun _ _ => hE)
  unfold prob
  rw [hprob, ENNReal.toReal_prod]
  simp only [Finset.prod_const,
    Finset.card_image_of_injective F Fin.val_injective]

/-- The outer median, with exactly the repetition count used by `standardParameters`. -/
theorem independent_runs_median_failure_le
    (Y : Outcome Sigma Q rho → ℝ) (lo hi delta : ℝ)
    (hdelta : 0 < delta)
    (hE : MeasurableSet {ω | Y ω ∉ Set.Icc lo hi})
    (hfail : prob (law : Measure (Outcome Sigma Q rho))
      {ω | Y ω ∉ Set.Icc lo hi} ≤ 3 / 16) :
    prob (runsLaw : Measure (RunOutcomes Sigma Q rho))
      {ω | medianOf
        (fun j : Fin (Nat.ceil (8 * Real.log delta⁻¹)) => Y (ω j.val)) ∉
          Set.Icc lo hi} ≤ delta := by
  let g := Nat.ceil (8 * Real.log delta⁻¹)
  let E : Fin g → Set (RunOutcomes Sigma Q rho) :=
    fun i => {ω | Y (ω i.val) ∉ Set.Icc lo hi}
  have hInter : ∀ F : Finset (Fin g),
      prob (runsLaw : Measure (RunOutcomes Sigma Q rho)) (⋂ i ∈ F, E i) ≤
        (3 / 16 : ℝ) ^ F.card := by
    intro F
    change prob (runsLaw : Measure (RunOutcomes Sigma Q rho))
        (⋂ i ∈ F, {ω | ω i.val ∈ {x | Y x ∉ Set.Icc lo hi}}) ≤ _
    rw [runsLaw_intersection _ hE F]
    exact power_mono_nonneg ENNReal.toReal_nonneg hfail F.card
  apply le_trans (prob_mono (runsLaw : Measure (RunOutcomes Sigma Q rho)) ?_)
    (majority_failure_le_delta
      (runsLaw : Measure (RunOutcomes Sigma Q rho)) E hInter delta hdelta
      (Nat.le_ceil _))
  intro ω hω
  have hmed : TreeProcess.Concentration.IsMedian
      (medianOf (fun j : Fin g => Y (ω j.val)))
      (fun j : Fin g => Y (ω j.val)) :=
    TreeProcess.Concentration.isMedian_medianOf _
  simpa only [E, Set.mem_ofPred_eq] using
    (TreeProcess.Concentration.half_outside_of_median_not_mem hmed hω)

/-- The stopping test contributes only on a bad estimate history or a large guarded count. -/
theorem core_failure_guarded_subset
    (M : Specification Sigma Q rho) (P : Parameters)
    (interval : Set ℝ) (good : Set (Outcome Sigma Q rho))
    (guarded : Outcome Sigma Q rho → ℝ)
    (haccurate : ∀ ω ∈ good, uncappedEstimate M P ω ∈ interval)
    (hcount : ∀ ω ∈ good,
      ((unboundedState M P ω).numberSamples : ℝ) ≤ guarded ω) :
    {ω | coreEstimate M P ω ∉ interval} ⊆
      goodᶜ ∪ {ω | (P.budget : ℝ) ≤ guarded ω} := by
  intro ω hbad
  by_cases hgood : ω ∈ good
  · right
    have hlarge : P.budget ≤ (unboundedState M P ω).numberSamples := by
      by_contra h
      have hs : (unboundedState M P ω).numberSamples < P.budget := Nat.lt_of_not_ge h
      exact hbad ((coreEstimate_eq_uncapped_of_small M P ω hs).symm ▸
        haccurate ω hgood)
    exact (by exact_mod_cast hlarge : (P.budget : ℝ) ≤
      ((unboundedState M P ω).numberSamples : ℝ)).trans (hcount ω hgood)
  · exact Or.inl hgood

/-- Markov and the first-failure estimate bound imply the ordinary core guarantee. -/
theorem core_failure_probability_le
    (M : Specification Sigma Q rho) (P : Parameters)
    (interval : Set ℝ) (good : Set (Outcome Sigma Q rho))
    (guarded : Outcome Sigma Q rho → ℝ)
    (haccurate : ∀ ω ∈ good, uncappedEstimate M P ω ∈ interval)
    (hcount : ∀ ω ∈ good,
      ((unboundedState M P ω).numberSamples : ℝ) ≤ guarded ω)
    (hbad : prob (law : Measure (Outcome Sigma Q rho)) goodᶜ ≤ 1 / 16)
    (hbudget : 0 < P.budget)
    (hint : Integrable guarded (law : Measure (Outcome Sigma Q rho)))
    (hzero : ∀ ω, 0 ≤ guarded ω)
    (hmeas : MeasurableSet {ω | (P.budget : ℝ) ≤ guarded ω})
    (hmean : (∫ ω, guarded ω ∂(law : Measure (Outcome Sigma Q rho))) ≤
      (P.budget : ℝ) / 16) :
    prob (law : Measure (Outcome Sigma Q rho))
      {ω | coreEstimate M P ω ∉ interval} ≤ 3 / 16 := by
  have hbudgetR : (0 : ℝ) < (P.budget : ℝ) := by exact_mod_cast hbudget
  have htail : prob (law : Measure (Outcome Sigma Q rho))
      {ω | (P.budget : ℝ) ≤ guarded ω} ≤ 1 / 16 := by
    calc
      _ ≤ (∫ ω, guarded ω ∂(law : Measure (Outcome Sigma Q rho))) /
          (P.budget : ℝ) :=
        budget_probability_le _ guarded _ hbudgetR hint hzero hmeas
      _ ≤ ((P.budget : ℝ) / 16) / (P.budget : ℝ) :=
        div_le_div_of_nonneg_right hmean hbudgetR.le
      _ = 1 / 16 := by field_simp [ne_of_gt hbudgetR]
  have hcover := core_failure_guarded_subset M P interval good guarded haccurate hcount
  calc
    _ ≤ prob (law : Measure (Outcome Sigma Q rho))
        (goodᶜ ∪ {ω | (P.budget : ℝ) ≤ guarded ω}) := prob_mono _ hcover
    _ ≤ prob (law : Measure (Outcome Sigma Q rho)) goodᶜ +
        prob (law : Measure (Outcome Sigma Q rho))
          {ω | (P.budget : ℝ) ≤ guarded ω} := prob_union_le _ _ _
    _ ≤ 3 / 16 := by linarith

/-- Composition with the exact `main` implementation; core facts are kept explicit. -/
theorem main_failure_of_core_bound
    (M : Specification Sigma Q rho) (n : Nat)
    (A B epsilon delta C : ℝ)
    (hn : n ≠ 0) (hdelta : 0 < delta) (hC : 0 ≤ C)
    (hmeas :
      let P := standardParameters n M.schedule.length (Nat.card Sigma) rho
        A B epsilon delta
      MeasurableSet {ω | coreEstimate M P ω ∉
        Set.Icc ((1 - P.epsilon) * C) ((1 + P.epsilon) * C)})
    (hcore :
      let P := standardParameters n M.schedule.length (Nat.card Sigma) rho
        A B epsilon delta
      prob (law : Measure (Outcome Sigma Q rho))
        {ω | coreEstimate M P ω ∉
          Set.Icc ((1 - P.epsilon) * C) ((1 + P.epsilon) * C)} ≤ 3 / 16) :
    prob (runsLaw : Measure (RunOutcomes Sigma Q rho))
      {ω | main M n A B epsilon delta ω ∉
        Set.Icc ((1 - epsilon) * C) ((1 + epsilon) * C)} ≤ delta := by
  let P := standardParameters n M.schedule.length (Nat.card Sigma) rho
    A B epsilon delta
  have houter := independent_runs_median_failure_le
    (coreEstimate M P) ((1 - P.epsilon) * C) ((1 + P.epsilon) * C)
    delta hdelta hmeas hcore
  have hmain : ∀ ω,
      main M n A B epsilon delta ω =
        medianOf (fun j : Fin P.runs => coreEstimate M P (ω j.val)) := by
    intro ω
    simp only [main, ite_eq_right hn,ite_eq_left (M.productive M.final)]
    rfl
  have heps : P.epsilon ≤ epsilon := min_le_left _ _
  have hlo : (1 - epsilon) * C ≤ (1 - P.epsilon) * C :=
    mul_le_mul_of_nonneg_right (by linarith) hC
  have hhi : (1 + P.epsilon) * C ≤ (1 + epsilon) * C :=
    mul_le_mul_of_nonneg_right (by linarith) hC
  apply le_trans (prob_mono (runsLaw : Measure (RunOutcomes Sigma Q rho)) ?_) houter
  intro ω hbad hgood
  apply hbad
  rw [hmain]
  exact ⟨hlo.trans hgood.1, hgood.2.trans hhi⟩

end TreeAlgorithm
end EquivalenceCounting
