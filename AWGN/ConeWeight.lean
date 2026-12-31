import AWGN.Sphere
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Directional likelihood weight

The output likelihood ratio averaged over the independent Gaussian radius
is a constant times a moment-generating function. Completing a square against
a Gaussian quadratic exponential shows that this function is finite, and
therefore analytic, on the entire real line.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real ContDiff

namespace AWGN.Cone

/-- The likelihood weight at cosine `x` for a codeword of energy `n P`. -/
def weight (n : ℕ) (P x : ℝ) : ℝ :=
  Real.exp (-(n * P) / 2) *
    ∫ z : Space n, Real.exp (√(n * P) * ‖z‖ * x) ∂stdGaussian (Space n)

theorem integrable_exp_norm (n : ℕ) (A : ℝ) :
    Integrable (fun z : Space n => Real.exp (A * ‖z‖)) (stdGaussian (Space n)) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Space n))
  refine (h.const_mul (Real.exp (A ^ 2 / (4 * C)))).mono' (by fun_prop) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp,
    ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (A - 2 * C * ‖z‖)]

theorem integrable_exp_weight (n : ℕ) (P x : ℝ) :
    Integrable (fun z : Space n => Real.exp (√(n * P) * ‖z‖ * x)) (stdGaussian (Space n)) := by
  simp_rw [mul_right_comm (√(n * P)) _ x]
  exact integrable_exp_norm n _

theorem monotone_weight (n : ℕ) (P : ℝ) : Monotone (weight n P) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left
    (integral_mono (integrable_exp_weight n P x) (integrable_exp_weight n P y) fun z =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy (by positivity))) (Real.exp_pos _).le

private theorem weight_mgf (n : ℕ) (P : ℝ) : weight n P = fun x =>
    Real.exp (-(n * P) / 2) * mgf (fun z : Space n => √(n * P) * ‖z‖) (stdGaussian (Space n)) x := by
  ext x
  simp only [weight, mgf, mul_comm x]

theorem weight_pos (n : ℕ) (P x : ℝ) : 0 < weight n P x := by
  rw [weight_mgf]
  refine mul_pos (Real.exp_pos _) (mgf_pos ?_)
  simp_rw [mul_comm x]
  exact integrable_exp_weight n P x

theorem analyticOnNhd_weight (n : ℕ) (P : ℝ) :
    AnalyticOnNhd ℝ (weight n P) univ := by
  have h : integrableExpSet (fun z : Space n => √(n * P) * ‖z‖) (stdGaussian (Space n)) = univ := by
    apply eq_univ_of_forall
    intro x
    change Integrable (fun z : Space n => Real.exp (x * (√(n * P) * ‖z‖))) (stdGaussian (Space n))
    simp_rw [mul_comm x]
    exact integrable_exp_weight n P x
  rw [weight_mgf]
  intro x _
  exact analyticAt_const.mul (analyticAt_mgf (by rw [h, interior_univ]; exact mem_univ _))

theorem contDiff_weight (n : ℕ) (P : ℝ) : ContDiff ℝ ∞ (weight n P) :=
  (analyticOnNhd_weight n P).contDiff

theorem continuous_weight (n : ℕ) (P : ℝ) : Continuous (weight n P) :=
  (contDiff_weight n P).continuous

theorem differentiable_weight (n : ℕ) (P : ℝ) : Differentiable ℝ (weight n P) :=
  (contDiff_weight n P).differentiable (by simp)

end AWGN.Cone
