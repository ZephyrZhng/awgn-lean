import AWGN.CapRate
import AWGN.TwoOutputs
import AWGN.LocalBounds

/-!
# Alternative proof of variance decay by concentration of two outputs

The main argument in `AWGN.VarianceDecay` averages over the second noise.
This alternative bounds the joint win probability using the sum of the two normalized
outputs. Its cap rate exceeds capacity. For the product of individual win
probabilities it suffices for each cap rate to exceed half capacity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace AWGN.Channel
open Competition

private theorem bound_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-(a*n)) + Real.exp (-(b*n)) + Real.exp (-(c*n)) ≤ Real.exp (-(κ*n)) := by
  let κ := min (min a b) c / 2
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/κ))] with n hn
  have hn' := (div_le_iff₀' hk).mp (show 2/κ ≤ n from hn)
  have h (r : ℝ) (hr : min (min a b) c ≤ r) :
      Real.exp (-(r*n)) ≤ Real.exp (-(2*κ*n)) := by
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by unfold κ; linarith) (by positivity)))
  refine (add_le_add (add_le_add (h a (min_le_of_left_le (min_le_left _ _)))
    (h b (min_le_of_left_le (min_le_right _ _)))) (h c (min_le_right _ _))).trans ?_
  have hh : 3 ≤ Real.exp (κ*n) := by linarith [Real.add_one_le_exp (κ*n)]
  have h' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(2*κ*n))).le
  rw [← Real.exp_add, show κ*n + -(2*κ*n) = -(κ*n) by ring] at h'
  linarith

theorem manuscriptVarianceEstimateOn {P : ℝ} (hP : 0 < P) (ε D : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      Competition.variance n m P ≤ Real.exp (-(κ*n)) := by
  have ht := typicalCosine_mem hP
  have hj := jointCosine_mem hP
  obtain ⟨l, hl, hl', hrl⟩ := cap_cutoff (k := (2:ℕ)) (R := capacity P) ht (by
    rw [typical_rate hP]
    norm_num [capacity]
    linarith [Real.log_pos (show 1 < 1+P by linarith)])
  obtain ⟨h, hh, hh', hrh⟩ := cap_cutoff (k := (1:ℕ)) (R := capacity P) hj (by
    rw [joint_rate hP]
    have h₀ := ht.1
    norm_num
    linarith [Real.log_pos (show 1 < 1+typicalCosine P^2 by nlinarith)])
  obtain ⟨η, hη, hg⟩ := two_outputs hP hl hl' hh hh'
  obtain ⟨a, ha, h₁⟩ := cap_rate_bound ε D 1 hh (hh'.trans hj.2) hrh
  obtain ⟨b, hb, h₂⟩ := cap_rate_bound ε D 2 hl (hl'.trans ht.2) hrl
  obtain ⟨c, hc, h₃⟩ := typical_noise hη
  obtain ⟨κ, hk, hk'⟩ := bound_three ha hb hc
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_ge_atTop 2, h₁, h₂, h₃, hk'] with n hn hq hp he hs
  intro _ m hm hw
  let μ := (stdGaussian (Space n)).prod (stdGaussian (Space n))
  let E := {x : Space n × Space n | ¬ TypicalNoise η x}
  have hE : MeasurableSet E := (measurableSet_typicalNoise η n).compl
  let B := (m:ℝ) * (capArea n h + capArea n l ^ 2)
  have hB : 0 ≤ B := by unfold B; have := capArea_nonneg n h; positivity
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator hE
  refine (Competition.variance_le n m P).trans ?_
  apply le_trans (b := ∫ x, B + E.indicator (fun _ => (1:ℝ)) x ∂μ)
  · refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
      ((integrable_const _).add hi) (Eventually.of_forall fun x => ?_)
    · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)))
    · dsimp only
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hB)
      rw [indicator_of_notMem hx, add_zero]
      obtain ⟨hx₁, hx₂, hx₃⟩ := hg n hn x (not_not.mp hx)
      apply (min_le_right _ _).trans
      exact mul_le_mul_of_nonneg_left (add_le_add hx₃
        (by rw [sq]; exact mul_le_mul hx₁ hx₂ measureReal_nonneg (capArea_nonneg n l)))
        (Nat.cast_nonneg m)
  · rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    unfold B
    rw [mul_add]
    have hq' := hq m hm hw
    rw [pow_one] at hq'
    exact (add_le_add (add_le_add hq' (hp m hm hw)) he).trans hs

theorem manuscriptVarianceEstimate {P : ℝ} (hP : 0 < P) (ε : ℝ) : VarianceEstimate P ε :=
  manuscriptVarianceEstimateOn hP ε 4

end AWGN.Channel
