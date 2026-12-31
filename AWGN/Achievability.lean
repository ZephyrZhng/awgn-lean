import AWGN.Ensemble
import AWGN.Expurgate

/-!
# From one transmitted pole to deterministic maximal-error codes

The random variable counting all score ties as losses dominates the actual
conditional error. Its law is independent of the transmitted index. This
permits selection of good messages using just the fixed-pole variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace AWGN.Competition

open Channel

variable {n m M : ℕ} [NeZero n] {P r : ℝ}

theorem score_second_moment (P : ℝ) (i : Fin (m+1)) :
    (∫ v, (scoreError P i v - meanError n m P)^2
      ∂Measure.pi (fun _ : Fin (m+1) => uniform n)) = variance n m P := by
  have hf : Measurable (fun x : ℝ => (x - meanError n m P)^2) := by fun_prop
  rw [← integral_map (measurable_scoreError P i).aemeasurable hf.aestronglyMeasurable,
    map_scoreError, integral_map (measurable_error P).aemeasurable hf.aestronglyMeasurable,
    variance, variance_eq_integral (measurable_error P).aemeasurable]
  rfl

theorem integrable_score_deviation (P e : ℝ) (i : Fin (m+1)) :
    Integrable (fun v => (scoreError P i v - e)^2)
      (Measure.pi (fun _ : Fin (m+1) => uniform n)) := by
  have hf := ((measurable_scoreError (n := n) P i).sub_const e).pow_const 2
  apply Integrable.of_bound hf.aestronglyMeasurable ((1 + |e|)^2)
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sub _ _).trans
  unfold scoreError
  rw [abs_of_nonneg measureReal_nonneg]
  exact add_le_add measureReal_le_one le_rfl

/-- A deterministic equal-power code with `M` messages can be selected from
the random ensemble of `m + 1` codewords under this finite variance test. -/
theorem spherical_expurgation (hP : 0 < P) (hM : 0 < M) (hr : 0 < r)
    (h : ((m:ℝ)+1)*variance n m P < ((m:ℝ)+1-M+1)*r^2) :
    M ∈ sizes .equal .maximal n P (meanError n m P + r) := by
  refine expurgate_of_majorant (μ := Measure.pi (fun _ : Fin (m+1) => uniform n))
    (v := variance n m P) (sphericalCode P) hM (sphericalCode_meetsPower hP)
    (scoreError P) (sphericalCode_error_le hP) (integrable_score_deviation P _)
    (fun i => (score_second_moment P i).le) hr ?_
  simpa only [Nat.cast_add, Nat.cast_one] using h

end AWGN.Competition
