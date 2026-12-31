import AWGN.ConeThreshold
import AWGN.EnsembleMoments
import AWGN.MeanEstimate

/-!
# The threshold for random spherical codes

The error here is the expected average error of a nearest-neighbor code
with independent uniform directions. A positive number of messages is
admissible if this expectation is at most `ε`. The mean is monotone and
tends to one, so the admissible set has a largest member at each dimension
`n ≥ 2`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace AWGN.Thresholds
open Cone Competition Channel Scalar

variable {n M m : ℕ} {P ε : ℝ}

/-- Ensemble error for `M` messages. Only positive sizes are admissible. -/
def ensembleError (n M : ℕ) (P : ℝ) : ℝ :=
  match M with
  | 0 => 0
  | m + 1 => ∫ v : Fin (m + 1) → Direction n, (sphericalCode P v).averageError
      ∂Measure.pi (fun _ ↦ uniform n)

/-- The largest positive size meeting the ensemble mean error requirement. -/
def randomSize (n : ℕ) (P ε : ℝ) : ℕ :=
  sSup {M : ℕ | 0 < M ∧ ensembleError n M P ≤ ε}

theorem ensembleError_eq [NeZero n] (hn : 2 ≤ n) (hP : 0 < P) (m : ℕ) :
    ensembleError n (m + 1) P = meanError n m P :=
  sphericalCode_meanError hn hP m

private def density (n : ℕ) (P x : ℝ) := weight n P (capQuantile n x)

private theorem miss_mem (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 - (1 - x) ^ m ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr hx.2) _)⟩

private theorem ensemble_integral (hn : 2 ≤ n) (hP : 0 < P) (m : ℕ) :
    ensembleError n (m + 1) P =
      ∫ x in Icc (0 : ℝ) 1, (1 - (1 - x) ^ m) * density n P x := by
  haveI : NeZero n := ⟨by omega⟩
  rw [ensembleError_eq hn hP m, meanError_eq hn]
  refine integral_area hn hP (f := fun x ↦ 1 - (1 - x) ^ m) (by fun_prop) ?_
  intro x hx
  rw [abs_of_nonneg (miss_mem m hx).1]
  exact (miss_mem m hx).2

private theorem int_miss (hn : 2 ≤ n) (P : ℝ) (m : ℕ) :
    IntegrableOn (fun x ↦ (1 - (1 - x) ^ m) * density n P x) (Icc (0 : ℝ) 1) :=
  (ContinuousOn.mul (by fun_prop) (continuousOn_area_density hn P)).integrableOn_Icc

theorem ensembleError_mono (hn : 2 ≤ n) (hP : 0 < P) :
    Monotone (fun M ↦ ensembleError n M P) := by
  apply monotone_nat_of_le_succ
  rintro (_ | m)
  · rw [ensemble_integral hn hP 0]
    simp [ensembleError]
  rw [ensemble_integral hn hP, ensemble_integral hn hP]
  apply integral_mono_ae (int_miss hn P _) (int_miss hn P _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1)
      (Nat.le_succ m)) _) (weight_pos _ _ _).le

theorem ensembleError_limit (hn : 2 ≤ n) (hP : 0 < P) :
    Tendsto (fun m ↦ ensembleError n (m + 1) P) atTop (𝓝 1) := by
  haveI : NeZero n := ⟨by omega⟩
  let D := density n P
  let F := fun m : ℕ ↦ fun x : ℝ ↦ (1 - (1 - x) ^ m) * D x
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hi : Integrable D μ := (continuousOn_area_density hn P).integrableOn_Icc
  have hm : ∀ᶠ m : ℕ in atTop, AEStronglyMeasurable (F m) μ :=
    Eventually.of_forall fun m ↦ (int_miss hn P m).aestronglyMeasurable
  have hb : ∀ᶠ m : ℕ in atTop, ∀ᵐ x ∂μ, ‖F m x‖ ≤ D x := by
    filter_upwards with m
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hp : 0 ≤ D x := (weight_pos _ _ _).le
    rw [Real.norm_of_nonneg (mul_nonneg (miss_mem m hx).1 hp)]
    exact mul_le_of_le_one_left hp (miss_mem m hx).2
  have hl : ∀ᵐ x ∂μ, Tendsto (fun m ↦ F m x) atTop (𝓝 (D x)) := by
    unfold μ
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hx.2) (sub_lt_self _ hx.1)
    simpa only [sub_zero, one_mul] using (h.const_sub 1).mul_const (D x)
  have htotal : (∫ x, D x ∂μ) = 1 := by
    have h := integral_area hn hP (f := fun _ ↦ 1) measurable_const (by simp)
    simpa [D, μ, density] using h.symm
  have h := tendsto_integral_filter_of_dominated_convergence D hm hb hi hl
  rw [htotal] at h
  exact h.congr' (Eventually.of_forall fun m ↦ (ensemble_integral hn hP m).symm)

/-- The supremum defining the random threshold is attained and maximal. -/
theorem random_greatest (hn : 2 ≤ n) (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    IsGreatest {M : ℕ | 0 < M ∧ ensembleError n M P ≤ ε} (randomSize n P ε) := by
  let S := {M : ℕ | 0 < M ∧ ensembleError n M P ≤ ε}
  have hne : S.Nonempty := by
    refine ⟨0 + 1, Nat.zero_lt_succ _, ?_⟩
    rw [ensemble_integral hn hP 0]
    simpa using he.1.le
  obtain ⟨m, hm⟩ := ((ensembleError_limit hn hP).eventually (lt_mem_nhds he.2)).exists
  have hb : BddAbove S := by
    refine ⟨m + 1, fun M hM ↦ le_of_not_gt fun h ↦ ?_⟩
    exact hm.not_ge ((ensembleError_mono hn hP h.le).trans hM.2)
  exact ⟨Nat.sSup_mem hne hb, fun _ h ↦ le_csSup hb h⟩

end AWGN.Thresholds
