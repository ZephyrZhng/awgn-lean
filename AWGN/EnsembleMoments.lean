import AWGN.Ties
import AWGN.Ensemble

/-!
# Error moments for actual nearest-neighbor decoding

The fixed-pole model gives the exact law of each message's conditional
error in a random spherical code. In particular, its mean is the mean
average error of that code and its variance is the per-message variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace AWGN.Competition
variable {n m : ℕ} [NeZero n] {P : ℝ}

local notation "ν[" n "," k "]" => Measure.pi (fun _ : Fin k ↦ uniform n)

theorem sphericalCode_error_aemeasurable (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    AEMeasurable (fun v ↦ (sphericalCode P v).error i) ν[n,m+1] :=
  (measurable_scoreError P i).aemeasurable.congr (sphericalCode_error_eq_ae hn hP i).symm

theorem sphericalCode_error_integrable (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    Integrable (fun v ↦ (sphericalCode P v).error i) ν[n,m+1] := by
  refine Integrable.of_bound (sphericalCode_error_aemeasurable hn hP i).aestronglyMeasurable
    1 (ae_of_all _ fun v ↦ ?_)
  have hb := (sphericalCode P v).error_mem_Icc i
  exact (Real.norm_of_nonneg hb.1).trans_le hb.2

/-- The conditional error of message `i` has the same law as in the fixed-pole
experiment with an independent list of `m` competitors. -/
theorem map_sphericalCode_error (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    (ν[n,m+1]).map (fun v ↦ (sphericalCode P v).error i) = (ν[n,m]).map (error P) :=
  (Measure.map_congr (sphericalCode_error_eq_ae hn hP i)).trans (map_scoreError P i)

theorem sphericalCode_error_mean (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    (∫ v, (sphericalCode P v).error i ∂ν[n,m+1]) = meanError n m P := by
  have h := integral_map (sphericalCode_error_aemeasurable hn hP i)
    (f := fun t : ℝ ↦ t) measurable_id'.aestronglyMeasurable
  rw [map_sphericalCode_error hn hP i, integral_map (measurable_error P).aemeasurable
    measurable_id'.aestronglyMeasurable] at h
  exact h.symm

/-- The ensemble mean of the code's actual average error, with the
least-index decoder used even on exceptional codebooks. -/
theorem sphericalCode_meanError (hn : 2 ≤ n) (hP : 0 < P) (m : ℕ) :
    (∫ v, (sphericalCode P v).averageError ∂ν[n,m+1]) = meanError n m P := by
  unfold Channel.Code.averageError
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ sphericalCode_error_integrable hn hP i)]
  simp only [sphericalCode_error_mean hn hP, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The conditional-error variance used in the expurgation argument is
exactly the variance of the nearest-neighbor decoder on every message. -/
theorem sphericalCode_variance (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    Var[fun v ↦ (sphericalCode P v).error i; ν[n,m+1]] = variance n m P := by
  have h := variance_map (X := id) measurable_id.aemeasurable
    (sphericalCode_error_aemeasurable hn hP i)
  rw [map_sphericalCode_error hn hP i,
    variance_map measurable_id.aemeasurable (measurable_error P).aemeasurable] at h
  exact h.symm

end AWGN.Competition
