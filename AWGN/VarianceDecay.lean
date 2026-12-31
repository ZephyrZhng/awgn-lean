import AWGN.LocalBounds
import AWGN.Rare
import AWGN.SizeBounds
import AWGN.SmallCap
import AWGN.VarianceBound

/-!
# Exponential decay of the one-message variance

A cap with sufficiently high fixed threshold contains any one competitor
with probability exponentially smaller than the reciprocal codebook size.
Outside that cap, a single competitor wins against the sent point with
exponentially small probability over the noise.

The key bound from `VarianceBound` retains the probability that the other
competitors all lose on the first noise sample. This gives a coefficient
of at most one for the second error, even for exponentially many competitors.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter

namespace AWGN.Channel

/-- Exponential variance decay holds uniformly on every fixed window, for
the distribution over competitors with a fixed transmitted direction. -/
theorem varianceEstimateOn {P : ℝ} (hP : 0 < P) (ε D : ℝ) (hD : 0 ≤ D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      Competition.variance n m P ≤ Real.exp (-(κ*n)) := by
  obtain ⟨R, hR, hsize⟩ := exists_rate_bound P ε D hD
  obtain ⟨c, _, hc, hcap⟩ := exists_cap_exponential (R+1) (by positivity)
  let a := P * (1-c) / 4
  have ha : 0 < a := by unfold a; have := sub_pos.mpr hc; positivity
  obtain ⟨κ, hk, hκ⟩ := combine_rates ha R
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hcap, hκ] with n hn hsmall hbound
  intro _ m _ hw
  let B := cap (Competition.pole n) c
  have hB : MeasurableSet B := (isClosed_cap _ _).measurableSet
  have h := Competitors.variance_error_of_rare (uniform n) (stdGaussian (Space n)) m
    (Competition.measurableSet_hit n P) B hB (Real.exp_pos (-a*n)).le
    (fun v hv => Competition.rare hP hc v hv)
  have hmass : (uniform n).real B = capArea n c := cap_real_eq _ _
  rw [hmass] at h
  rw [Competition.variance, show Competition.error (m := m) (n := n) P =
    Competitors.error (stdGaussian (Space n)) (Competition.hit n P) by rfl]
  exact h.trans (hbound m _ (Nat.cast_nonneg m) (hsize n hn m hw) hsmall)

theorem varianceEstimate {P : ℝ} (hP : 0 < P) (ε : ℝ) : VarianceEstimate P ε :=
  varianceEstimateOn hP ε 4 (by norm_num)

end AWGN.Channel
