import LeanGeneralEquiv.TreeConnections
import LeanGeneralEquiv.TreeFinite

set_option autoImplicit false
open scoped BigOperators

namespace EquivalenceCounting.TreeAlgorithm

universe u v

theorem standardParameters_epsilon_pos
    (n M S rho : Nat) (A B eps delta : ℝ) (heps : 0 < eps) :
    0 < (standardParameters n M S rho A B eps delta).epsilon :=
  lt_min heps (by norm_num)

theorem standardParameters_epsilon_le_half
    (n M S rho : Nat) (A B eps delta : ℝ) :
    (standardParameters n M S rho A B eps delta).epsilon ≤ 1 / 2 :=
  min_le_right _ _

theorem standardParameters_epsilon_le
    (n M S rho : Nat) (A B eps delta : ℝ) :
    (standardParameters n M S rho A B eps delta).epsilon ≤ eps :=
  min_le_left _ _

theorem standardParameters_epsilon_lt_one
    (n M S rho : Nat) (A B eps delta : ℝ) :
    (standardParameters n M S rho A B eps delta).epsilon < 1 :=
  (standardParameters_epsilon_le_half n M S rho A B eps delta).trans_lt (by norm_num)

theorem standardParameters_beta_eq
    (n M S rho : Nat) (A B eps delta : ℝ) :
    (standardParameters n M S rho A B eps delta).beta =
      TreeProcess.Concentration.repairedBeta (min eps (1 / 2)) A := rfl

theorem standardParameters_gamma_eq
    (n M S rho : Nat) (A B eps delta : ℝ) :
    (standardParameters n M S rho A B eps delta).gamma =
      Nat.ceil (4 * (n : ℝ) * (M : ℝ) *
        Real.log (16 * (M : ℝ) * (S : ℝ) *
          ((rho : ℝ) + 1))) := rfl

theorem standardParameters_beta_pos
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hA : 0 ≤ A) (heps : 0 < eps) :
    0 < (standardParameters n M S rho A B eps delta).beta := by
  rw [standardParameters_beta_eq]
  exact TreeProcess.Concentration.repairedBeta_pos (lt_min heps (by norm_num)) hA

theorem standardParameters_gamma_pos
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hn : 0 < n) (hM : 0 < M) (hS : 0 < S) :
    0 < (standardParameters n M S rho A B eps delta).gamma := by
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast hn
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M by omega)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast (show 1 ≤ S by omega)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hrho0 : (0 : ℝ) ≤ (rho : ℝ) := Nat.cast_nonneg rho
  have hMS : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul hMR hSR (by norm_num : (0 : ℝ) ≤ 1) hM0
  have hMSrho :
      (0 : ℝ) ≤ (M : ℝ) * (S : ℝ) * (rho : ℝ) :=
    mul_nonneg (mul_nonneg hM0 hS0) hrho0
  have hlog :
      0 < Real.log
        (16 * (M : ℝ) * (S : ℝ) * ((rho : ℝ) + 1)) := by
    apply Real.log_pos
    nlinarith [hMS, hMSrho]
  change 0 < Nat.ceil
    (4 * (n : ℝ) * (M : ℝ) *
      Real.log (16 * (M : ℝ) * (S : ℝ) * ((rho : ℝ) + 1)))
  rw [Nat.ceil_pos]
  exact mul_pos
    (mul_pos (mul_pos (by norm_num) hnR) hMpos) hlog

theorem standardParameters_kappa_pos
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B) :
    0 < (standardParameters n M S rho A B eps delta).kappa := by
  change 0 < Nat.ceil (2 * (n : ℝ) * A * B ^ 2)
  rw [Nat.ceil_pos]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

theorem standardParameters_kappa_lower
    (n M S rho : Nat) (A B eps delta : ℝ) :
    2 * (n : ℝ) * A * B ^ 2 ≤
      ((standardParameters n M S rho A B eps delta).kappa : ℝ) :=
  Nat.le_ceil _

theorem standardParameters_runs_pos
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hdelta : 0 < delta) (hdeltaOne : delta < 1) :
    0 < (standardParameters n M S rho A B eps delta).runs := by
  have hinv : (1 : ℝ) < delta⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hdelta).mpr (by simpa only [one_mul] using hdeltaOne)
  change 0 < Nat.ceil (8 * Real.log delta⁻¹)
  rw [Nat.ceil_pos]
  exact mul_pos (by norm_num) (Real.log_pos hinv)

theorem standardParameters_budget_eq
    (n M S rho : Nat) (A B eps delta : ℝ) :
    let P := standardParameters n M S rho A B eps delta
    P.budget = Nat.ceil
      (16 * (P.alpha : ℝ) * (P.kappa : ℝ) *
        (1 - P.epsilon)⁻¹ * (M : ℝ)) := rfl

theorem standardParameters_budget_lower
    (n M S rho : Nat) (A B eps delta : ℝ) :
    let P := standardParameters n M S rho A B eps delta
    16 * (P.alpha : ℝ) * (P.kappa : ℝ) *
      (1 - P.epsilon)⁻¹ * (M : ℝ) ≤ (P.budget : ℝ) :=
  Nat.le_ceil _

theorem standardParameters_gamma_lower
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hn : 0 < n) (hM : 0 < M) (hS : 0 < S) :
    TreeProcess.Concentration.repairedGamma
        (TreeProcess.Concentration.treeCodeCap S rho n) M ≤
      (standardParameters n M S rho A B eps delta).gamma := by
  let a : ℝ := 16 * (M : ℝ)
  let c : ℝ := (S : ℝ) * ((rho : ℝ) + 1)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S

  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 1 ≤ n by omega)
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show 1 ≤ M by omega)
  have hSR : (1 : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast (show 1 ≤ S by omega)
  have hrho : (1 : ℝ) ≤ (rho : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg rho : (0 : ℝ) ≤ (rho : ℝ))]

  have ha1 : 1 ≤ a := by
    dsimp [a]
    linarith
  have ha9 : 9 ≤ a := by
    dsimp [a]
    linarith
  have hc1 : 1 ≤ c := by
    dsimp [c]
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hSR hrho (by norm_num)
        (Nat.cast_nonneg S)

  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hloga0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlogc0 : 0 ≤ Real.log c := Real.log_nonneg hc1
  have hlog9 : Real.log (9 : ℝ) ≤ Real.log a :=
    Real.log_le_log (by norm_num) ha9

  have hnm : (1 : ℝ) ≤ (n : ℝ) * (M : ℝ) := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ _ := mul_le_mul hnR hMR (by norm_num)
        (Nat.cast_nonneg n)
  have hMnm : (M : ℝ) ≤ (n : ℝ) * (M : ℝ) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hnR (Nat.cast_nonneg M)

  have hfirst :
      Real.log a ≤ (n : ℝ) * (M : ℝ) * Real.log a := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hnm hloga0
  have hsecond :
      (M : ℝ) * Real.log 9 ≤
        (n : ℝ) * (M : ℝ) * Real.log a := by
    calc
      (M : ℝ) * Real.log 9 ≤ (M : ℝ) * Real.log a :=
        mul_le_mul_of_nonneg_left hlog9 (Nat.cast_nonneg M)
      _ ≤ _ := mul_le_mul_of_nonneg_right hMnm hloga0
  have hthird :
      0 ≤ (n : ℝ) * (M : ℝ) * Real.log c := by
    exact mul_nonneg (mul_nonneg hn0 hM0) hlogc0

  have hcast :
      (TreeProcess.Concentration.historyCap
          (TreeProcess.Concentration.treeCodeCap S rho n) M : ℝ) =
        ((9 : ℝ) * c ^ n) ^ M := by
    simp [TreeProcess.Concentration.historyCap,
      TreeProcess.Concentration.treeCodeCap, c]

  have hlogOld :
      Real.log (16 * (M : ℝ) *
        (TreeProcess.Concentration.historyCap
          (TreeProcess.Concentration.treeCodeCap S rho n) M : ℝ)) =
      Real.log a +
        (M : ℝ) * (Real.log 9 + (n : ℝ) * Real.log c) := by
    rw [hcast]
    change Real.log (a * ((9 : ℝ) * c ^ n) ^ M) = _
    rw [Real.log_mul (ne_of_gt ha0)
        (by positivity : ((9 : ℝ) * c ^ n) ^ M ≠ 0),
      Real.log_pow,
      Real.log_mul (by norm_num : (9 : ℝ) ≠ 0)
        (by positivity : c ^ n ≠ 0),
      Real.log_pow]

  have hlogNew :
      Real.log (16 * (M : ℝ) * (S : ℝ) *
          ((rho : ℝ) + 1)) =
        Real.log a + Real.log c := by
    have heq :
        16 * (M : ℝ) * (S : ℝ) * ((rho : ℝ) + 1) =
          a * c := by
      dsimp [a, c]
      ring
    rw [heq, Real.log_mul (ne_of_gt ha0) (ne_of_gt hc0)]

  change
    Nat.ceil (2 * Real.log
      (16 * (M : ℝ) *
        (TreeProcess.Concentration.historyCap
          (TreeProcess.Concentration.treeCodeCap S rho n) M : ℝ))) ≤
    Nat.ceil (4 * (n : ℝ) * (M : ℝ) *
      Real.log (16 * (M : ℝ) * (S : ℝ) *
        ((rho : ℝ) + 1)))
  apply Nat.ceil_mono
  rw [hlogOld, hlogNew]
  nlinarith [hfirst, hsecond, hthird]

theorem standardParameters_valid
    (n M S rho : Nat) (A B eps delta : ℝ)
    (hn : 0 < n) (hM : 0 < M) (hS : 0 < S)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (heps : 0 < eps) (hdelta : 0 < delta) (hdeltaOne : delta < 1) :
    let P := standardParameters n M S rho A B eps delta
    0 < P.epsilon ∧ P.epsilon ≤ 1 / 2 ∧ P.epsilon ≤ eps ∧
      0 < P.beta ∧ 0 < P.gamma ∧ 1 ≤ P.kappa ∧ 0 < P.alpha ∧
      0 < P.runs ∧ 0 < P.budget := by
  let P := standardParameters n M S rho A B eps delta
  have hε : 0 < P.epsilon := standardParameters_epsilon_pos n M S rho A B eps delta heps
  have hεhalf : P.epsilon ≤ 1 / 2 := standardParameters_epsilon_le_half n M S rho A B eps delta
  have hεle : P.epsilon ≤ eps := standardParameters_epsilon_le n M S rho A B eps delta
  have hβ : 0 < P.beta := standardParameters_beta_pos n M S rho A B eps delta
    (zero_le_one.trans hA) heps
  have hγ : 0 < P.gamma :=
    standardParameters_gamma_pos n M S rho A B eps delta hn hM hS
  have hκ : 0 < P.kappa := standardParameters_kappa_pos n M S rho A B eps delta hn
    (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hB)
  have hα : 0 < P.alpha := Nat.mul_pos hβ hγ
  have hξ : 0 < P.runs := standardParameters_runs_pos n M S rho A B eps delta hdelta hdeltaOne
  have hbudget : 0 < P.budget := by
    rw [show P.budget = Nat.ceil
      (16 * (P.alpha : ℝ) * (P.kappa : ℝ) *
        (1 - P.epsilon)⁻¹ * (M : ℝ)) from standardParameters_budget_eq n M S rho A B eps delta]
    rw [Nat.ceil_pos]
    have hαR : (0 : ℝ) < (P.alpha : ℝ) := by exact_mod_cast hα
    have hκR : (0 : ℝ) < (P.kappa : ℝ) := by exact_mod_cast hκ
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hεOne : 0 < 1 - P.epsilon := by linarith
    positivity
  exact ⟨hε, hεhalf, hεle, hβ, hγ, hκ, hα, hξ, hbudget⟩

theorem specification_sigmaCard_pos
    {Sigma : Type u} {Q : Type v} {rho : Nat}
    (M : Specification Sigma Q rho) : 0 < Nat.card Sigma := by
  let : Finite Sigma := M.automaton.finiteLabels
  let : Fintype Sigma := Fintype.ofFinite Sigma
  have hnonempty : Nonempty Sigma := by
    obtain ⟨t, ht⟩ := M.productive M.final
    cases t with
    | node a d hd c => exact ⟨a⟩
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_pos_iff.mpr hnonempty

theorem specification_schedule_length_pos
    {Sigma : Type u} {Q : Type v} {rho : Nat}
    (M : Specification Sigma Q rho) : 0 < M.schedule.length := by
  cases hs : M.schedule with
  | nil =>
      have h := M.schedule_complete M.final
      simp only [hs, List.not_mem_nil] at h
  | cons q qs => simp only [List.length_cons]; omega

end EquivalenceCounting.TreeAlgorithm
