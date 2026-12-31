import AWGN.CapRate
import AWGN.LocalBounds
import AWGN.Rare
import AWGN.VarianceBound

/-!
# Exponential decay of the one-message variance

The two-noise variance identity retains the probability that all other
competitors lose on the first noise sample. Averaging over the second
noise reduces the bound to a one-dimensional Gaussian tail, plus the
probability of drawing a competitor in a cap about the transmitted point.
We choose its height so the cap rate strictly exceeds capacity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace AWGN.Channel

/-- The first term bounds the pairwise error outside the exceptional cap.
The second is a union bound for drawing any of the `m` competitors in it. -/
theorem variance_le_cap {n : ℕ} [NeZero n] {P c : ℝ}
    (hP : 0 < P) (hc : c < 1) (m : ℕ) :
    Competition.variance n m P ≤
      Real.exp (-(P * (1 - c) / 4) * n) + m * capArea n c := by
  let B := cap (Competition.pole n) c
  have hB : MeasurableSet B := (isClosed_cap _ _).measurableSet
  rw [Competition.variance, show Competition.error (m := m) (n := n) P =
    Competitors.error (stdGaussian (Space n)) (Competition.hit n P) by rfl,
    ← cap_real_eq (Competition.pole n) c]
  exact Competitors.variance_error_of_rare (uniform n) (stdGaussian (Space n)) m
    (Competition.measurableSet_hit n P) B hB (Real.exp_pos _).le
    (fun v hv => Competition.rare hP hc v hv)

private theorem sum_exp_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-(a*n)) + Real.exp (-(b*n)) ≤ Real.exp (-(κ*n)) := by
  let κ := min a b / 2
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/κ)] with n hn
  have h (r : ℝ) (hr : min a b ≤ r) : Real.exp (-(r*n)) ≤ Real.exp (-(2*κ*n)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (by unfold κ; linarith) (Nat.cast_nonneg n)))
  have ht : 2 ≤ Real.exp (κ*n) := by
    linarith only [(div_le_iff₀' hk).mp hn, Real.add_one_le_exp (κ*n)]
  refine (add_le_add (h a (min_le_left _ _)) (h b (min_le_right _ _))).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exponential variance decay holds uniformly on every fixed window about
the cone center, with a fixed transmitted direction. -/
theorem varianceEstimateOn {P : ℝ} (hP : 0 < P) (ε D : ℝ) (_hD : 0 ≤ D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      Competition.variance n m P ≤ Real.exp (-(κ*n)) := by
  obtain ⟨ht, ht'⟩ := typicalCosine_mem hP
  obtain ⟨c, htc, hc⟩ := exists_between ht'
  have hr : capacity P < ((1 : ℕ) : ℝ) * capRate c := by
    rw [Nat.cast_one, one_mul, ← typical_rate hP]
    exact Cone.capRate_lt ht htc hc
  obtain ⟨b, hb, hcap⟩ := cap_rate_bound ε D 1 (ht.trans htc) hc hr
  have ha : 0 < P * (1 - c) / 4 := by have := sub_pos.mpr hc; positivity
  obtain ⟨κ, hk, hκ⟩ := sum_exp_bound ha hb
  refine ⟨κ, hk, ?_⟩
  filter_upwards [hcap, hκ] with n hsmall hbound
  intro _ m hm hw
  have h := hsmall m hm hw
  rw [pow_one] at h
  refine (variance_le_cap hP hc m).trans ?_
  rw [neg_mul]
  exact (add_le_add le_rfl h).trans hbound

theorem varianceEstimate {P : ℝ} (hP : 0 < P) (ε : ℝ) : VarianceEstimate P ε :=
  varianceEstimateOn hP ε 4 (by norm_num)

end AWGN.Channel
