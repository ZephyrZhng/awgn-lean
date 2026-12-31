import AWGN.ExponentialMax
import AWGN.Scalar
import AWGN.Variance

/-!
# A transmitted pole and independent competitors

Fix the transmitted direction to the first coordinate axis. Count all ties
against the transmitted point. The conditional probability of a competitor
scoring at least as highly is precisely the cap area used in the scalar lemma.
Two applications of Fubini convert the mean error into an integral of the
angular CDF against the law of an exponential maximum.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Real

namespace AWGN.Competition
open Scalar
variable {n m : ℕ}

def pole (n : ℕ) [NeZero n] : Direction n := axis 0

def received (P : ℝ) [NeZero n] (z : Space n) : Space n :=
  √(n * P) • (pole n : Space n) + z

variable [NeZero n]

theorem inner_pole (z : Space n) : ⟪z, (pole n : Space n)⟫ = axial z := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  simp [axial, hn, pole, axis, EuclideanSpace.inner_single_right]

theorem norm_noise_sq (z : Space n) : ‖z‖^2 = axial z ^ 2 + residual z := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : axial z ^ 2 = ∑ i : Fin n, if i = 0 then z i ^ 2 else 0 := by simp [axial, hn]
  rw [h, Scalar.residual, ← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [hi, Real.norm_eq_abs]
  · have hi' : i.val ≠ 0 := fun h' => hi (Fin.ext h')
    simp [hi, hi', Real.norm_eq_abs]

theorem received_inner (P : ℝ) (z : Space n) :
    ⟪received P z, (pole n : Space n)⟫ = √(n*P) + axial z := by
  rw [received, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_direction,
    inner_pole, one_pow, mul_one]

theorem received_norm (P : ℝ) (z : Space n) :
    ‖received P z‖ = √((√(n*P) + axial z)^2 + residual z) := by
  have he : ‖received P z‖^2 = (√(n*P) + axial z)^2 + residual z := by
    rw [received, norm_add_sq_real, norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_comm z, inner_pole, norm_noise_sq]
    ring
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- A single competing direction beats or ties the transmitted direction. -/
def wins (P : ℝ) (z : Space n) : Set (Direction n) :=
  {v | ⟪received P z, (pole n : Space n)⟫ ≤ ⟪received P z, (v : Space n)⟫}

theorem measurableSet_wins (P : ℝ) (z : Space n) : MeasurableSet (wins P z) :=
  measurableSet_le measurable_const (continuous_const.inner continuous_subtype_val).measurable

theorem win_probability (P : ℝ) {z : Space n} (hz : 0 < residual z) :
    (uniform n).real (wins P z) = capArea n (cosine P z) := by
  have hn : 0 < ‖received P z‖ := by rw [received_norm]; positivity
  let y : Direction n := ⟨‖received P z‖⁻¹ • received P z, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ hn.ne']⟩
  rw [← cap_real_eq y]
  congr 1
  ext v
  change _ ↔ cosine P z ≤ ⟪(v : Space n), ‖received P z‖⁻¹ • received P z⟫
  rw [real_inner_smul_right, real_inner_comm (received P z), ← div_eq_inv_mul,
    cosine, ← received_norm, div_le_div_iff_of_pos_right hn, ← received_inner]
  rfl

/-- Conditional error of one message for a fixed array of competitors.
Ties are included for all competitors. -/
def error (P : ℝ) (v : Fin m → Direction n) : ℝ :=
  (stdGaussian (Space n)).real {z | ∃ i, v i ∈ wins P z}

def meanError (n m : ℕ) [NeZero n] (P : ℝ) : ℝ :=
  ∫ v : Fin m → Direction n, error P v ∂Measure.pi (fun _ : Fin m => uniform n)

/-- The event defining the one-message error, with one competitor and one noise. -/
def hit (n : ℕ) [NeZero n] (P : ℝ) : Set (Direction n × Space n) :=
  {x | x.1 ∈ wins P x.2}

theorem measurableSet_hit (n : ℕ) [NeZero n] (P : ℝ) : MeasurableSet (hit n P) := by
  simp only [hit, wins, mem_setOf_eq, received]
  apply measurableSet_le <;> fun_prop

theorem measurable_error (P : ℝ) : Measurable (error (n := n) (m := m) P) :=
  Competitors.measurable_error (stdGaussian (Space n)) m (measurableSet_hit n P)

/-- Variance over the independent directions of the competitors. -/
def variance (n m : ℕ) [NeZero n] (P : ℝ) : ℝ :=
  Var[error P; Measure.pi (fun _ : Fin m => uniform n)]

theorem variance_le (n m : ℕ) [NeZero n] (P : ℝ) :
    variance n m P ≤
      ∫ z, min 1 (m * (Competitors.q (uniform n) (hit n P) z +
        Competitors.p (uniform n) (hit n P) z.1 * Competitors.p (uniform n) (hit n P) z.2))
        ∂(stdGaussian (Space n)).prod (stdGaussian (Space n)) := by
  rw [variance, show error (m := m) (n := n) P = Competitors.error (stdGaussian (Space n)) (hit n P) by rfl]
  exact Competitors.variance_error_le (uniform n) (stdGaussian (Space n)) m (measurableSet_hit n P)

private theorem swap_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    (∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ) =
      ∫ y, μ.real ((fun x => (x, y)) ⁻¹' s) ∂ν := by
  unfold Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _),
      ← Measure.prod_apply hs, Measure.prod_apply_symm hs,
      integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
        (Eventually.of_forall fun _ => measure_lt_top _ _)]

theorem meanError_eq (hn : 2 ≤ n) (m : ℕ) (P : ℝ) :
    meanError n m P =
      ∫ z : Space n, 1 - (1 - capArea n (cosine P z))^m ∂stdGaussian (Space n) := by
  let E := {x : (Fin m → Direction n) × Space n | ∃ i, x.1 i ∈ wins P x.2}
  have hE : MeasurableSet E := by
    rw [show E = ⋃ i, {x : (Fin m → Direction n) × Space n | x.1 i ∈ wins P x.2} from setOf_exists _]
    apply MeasurableSet.iUnion
    intro i
    simp only [wins, mem_setOf_eq, received]
    apply measurableSet_le <;> fun_prop
  refine (swap_sections (Measure.pi (fun _ : Fin m => uniform n)) (stdGaussian (Space n)) hE).trans ?_
  apply integral_congr_ae
  filter_upwards [residual_pos_ae hn] with z hz
  have he : (fun v => (v, z)) ⁻¹' E = (univ.pi (fun _ : Fin m => (wins P z)ᶜ))ᶜ := by
    ext v
    simp [E]
  rw [he, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => (measurableSet_wins P z).compl),
    Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, probReal_compl_eq_one_sub (measurableSet_wins P z),
    win_probability P hz, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem meanError_eq_integral_cdf (hn : 2 ≤ n) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ x : ℝ, 0 ≤ x → ν.real (Iio x) = (1 - Real.exp (-x))^m) (P : ℝ) :
    meanError n m P = ∫ w, angularCDF n P w ∂ν := by
  let E := {x : ℝ × Space n | angular P x.2 ≤ x.1}
  have hE : MeasurableSet E := measurableSet_le
    ((measurable_angular P).comp measurable_snd) measurable_fst
  rw [meanError_eq hn]
  refine Eq.trans ?_ (swap_sections ν (stdGaussian (Space n)) hE).symm
  apply integral_congr_ae
  filter_upwards [residual_pos_ae hn] with z hz
  have hp : 0 < capArea n (cosine P z) := by
    apply capArea_pos (by omega)
    unfold cosine
    rw [div_lt_one (by positivity)]
    exact (le_abs_self _).trans_lt (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hz))
  have hp' : capArea n (cosine P z) ≤ 1 := by
    rw [← cap_real_eq (pole n)]
    exact measureReal_le_one
  have ht : 0 ≤ angular P z := neg_nonneg.mpr (Real.log_nonpos hp.le hp')
  have he : (fun w => (w, z)) ⁻¹' E = (Iio (angular P z))ᶜ := by ext; simp [E]
  rw [he, probReal_compl_eq_one_sub measurableSet_Iio, hν _ ht, angular, neg_neg, Real.exp_log hp]

/-- The smoothing identity for the actual product law of independent
exponential variables. There are `m` competitors and one transmitted point. -/
theorem meanError_eq_exponentialMax (hn : 2 ≤ n) (m : ℕ) [NeZero m] (P : ℝ) :
    meanError n m P = ∫ w, angularCDF n P w ∂ExponentialMax.law m :=
  meanError_eq_integral_cdf hn (fun _ h => ExponentialMax.cdf_lt m h) P

end AWGN.Competition
