import AWGN.BallBasic
import AWGN.ConeTransfer

/-!
# Optimal codes in the power ball

We maximize total success by compactness of the set of encoders. The
maximum of the likelihoods is continuous in the encoder and dominated
on every bounded set by an integrable radial exponential.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace Topology
namespace AWGN.Ball
open Channel

variable {n M : ℕ} {P : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

section
variable [NeZero M]

/-- Maximum likelihood ratio relative to the standard Gaussian. -/
def best (x : Fin M → Space n) (z : Space n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Real.exp (⟪z, x i⟫ - ‖x i‖ ^ 2 / 2))

theorem best_eq (x : Fin M → Space n) (z : Space n) :
    best x z = Real.exp (⟪z, x (nearest x z)⟫ - ‖x (nearest x z)‖ ^ 2 / 2) := by
  unfold best
  apply le_antisymm _ (Finset.le_sup' _ (Finset.mem_univ _))
  refine Finset.sup'_le _ _ fun i _ ↦ Real.exp_le_exp.mpr ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (nearest_le x z i) 2
  rw [norm_sub_sq_real, norm_sub_sq_real] at h
  linarith only [h]

theorem nearest_success (x : Fin M → Space n) :
    1 - (nearestCode x).averageError = (∫ z, best x z ∂γ[n]) / M := by
  simp_rw [Cone.success_integral, best_eq]
  rfl

theorem continuousOn_success (R : ℝ) :
    ContinuousOn (fun x : Fin M → Space n ↦ 1 - (nearestCode x).averageError)
      (Metric.closedBall 0 R) := by
  simp_rw [nearest_success]
  refine ContinuousOn.div_const (continuousOn_of_dominated ?_ ?_
    (Cone.integrable_exp_norm n R) ?_) _
  · intro x _
    exact (show Continuous (best x) from Continuous.finset_sup'_apply
      (f := fun i z ↦ Real.exp (⟪z, x i⟫ - ‖x i‖ ^ 2 / 2)) _ (by intros; fun_prop)).aestronglyMeasurable
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ae_of_all _ fun z ↦ ?_
    rw [best_eq, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mul_comm R]
    exact (sub_le_self _ (by positivity)).trans ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm x _).trans hx) (norm_nonneg _)))
  · refine ae_of_all _ fun z ↦ Continuous.continuousOn ?_
    exact Continuous.finset_sup'_apply
      (f := fun i (x : Fin M → Space n) ↦ Real.exp (⟪z, x i⟫ - ‖x i‖ ^ 2 / 2))
      _ (by intros; fun_prop)

/-- Compactness and domination give a joint optimizer over all measurable decoders. -/
theorem exists_optimal (hP : 0 ≤ P) : ∃ C : Code n M, Optimal P C := by
  let R := √(n * P)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨x, hx, hopt⟩ := (isCompact_closedBall (0 : Fin M → Space n) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR⟩ (continuousOn_success R)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hx
  refine ⟨nearestCode x, fun i ↦ (Real.le_sqrt (norm_nonneg _) (by positivity)).mp (hx i), ?_⟩
  intro D hD
  have hmem : D.encode ∈ Metric.closedBall (0 : Fin M → Space n) R := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    exact fun i ↦ Real.le_sqrt_of_sq_le (hD i)
  have he : 1 - (nearestCode D.encode).averageError ≤ 1 - (nearestCode x).averageError :=
    hopt hmem
  exact le_trans (by linarith only [he]) D.nearest_averageError_le

end

end AWGN.Ball
