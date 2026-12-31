import AWGN.StudentFunctions
import AWGN.PairNoise

/-!
# Gaussian averages in the noncentral Student expansion

A linear combination of independent standard normal variables gives the
leading distribution function. Completing the square in the product of
two densities reduces each correction to a quadratic moment of a single
normal variable.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Real

namespace AWGN.Scalar

open AWGN.Gaussian AWGN.Channel

variable {P : ℝ}

local notation "γ" => gaussianReal 0 1

private theorem sigma_sq_add (hP : 0 < P) : sigma P ^ 2 = a P ^ 2 + 1 := by
  unfold sigma a
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_comm]

private theorem normalCDF_eq (u : ℝ) : normalCDF u = 1 - tail u := by
  rw [normalCDF, cdf_eq_real, tail, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

/-- The average conditional CDF is the CDF at the rescaled threshold. -/
theorem average_f (hP : 0 < P) (u : ℝ) :
    (∫ b, f P u b ∂γ) = normalCDF (u / sigma P) := by
  have hs : √((-a P) ^ 2 + (1 : ℝ) ^ 2) = sigma P := by
    rw [neg_sq, one_pow, ← sigma_sq_add hP, Real.sqrt_sq (sigma_pos hP).le]
  have h := integral_tail_affine (-a P) 1 u zero_lt_one
  simp only [hs, div_one, neg_mul, sub_neg_eq_add] at h
  have ht : Integrable (fun b => tail (u + a P * b)) γ := by
    have heq (x : ℝ) : tail x = 1 - normalCDF x := by rw [normalCDF_eq, sub_sub_cancel]
    refine Integrable.of_bound ?_ 1 ?_
    · simp_rw [heq]
      have hc := continuous_normalCDF
      exact (show Continuous (fun b => 1 - normalCDF (u + a P * b)) by
        fun_prop).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (tail_nonneg _)]
    exact measureReal_le_one
  simp_rw [f, normalCDF_eq]
  rw [integral_sub (integrable_const _) ht, h, integral_const, probReal_univ, one_smul]

/-- Complete the square. Against the product of the two densities, the
variable has mean `-a*u/σ²` and standard deviation `1/σ`, after extracting
the total mass `I`. This identity works for any weight. -/
theorem average_density_weight (hP : 0 < P) (u : ℝ) (w : ℝ → ℝ) :
    (∫ b, w b * density (u + a P * b) ∂γ) =
      I P u * ∫ t, w (-(a P * u) / sigma P ^ 2 + (1 / sigma P) * t) ∂γ := by
  have hs := sigma_pos hP
  let h := fun t => density t * w (-(a P * u) / sigma P ^ 2 + (1 / sigma P) * t)
  have heq (x : ℝ) : density x * (w x * density (u + a P * x)) =
      density (u / sigma P) * h (sigma P * x + a P * u / sigma P) := by
    have hd : density x * density (u + a P * x) =
        density (u / sigma P) * density (sigma P * x + a P * u / sigma P) := by
      apply density_mul_of_sq
      field_simp
      ring_nf
      grind [sigma_sq_add]
    unfold h
    rw [show -(a P * u) / sigma P ^ 2 + 1 / sigma P * (sigma P * x + a P * u / sigma P) =
      x by field_simp; ring]
    rw [mul_comm (w x), ← mul_assoc, hd, mul_assoc]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ x, density x * (w x * density (u + a P * x))) = I P u * ∫ t, h t
  simp_rw [heq]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun y => h (y + a P * u / sigma P)) (sigma P), integral_add_right_eq_self h,
    smul_eq_mul, abs_of_pos (by positivity), I]
  ring

private theorem normal_quadratic (μ s A B C : ℝ) :
    (∫ x, A * (μ + s * x) + B * (μ + s * x) ^ 2 + C ∂γ) =
      A * μ + B * (μ ^ 2 + s ^ 2) + C := by
  let L := A * s + 2 * B * μ * s
  let D := A * μ + B * μ ^ 2 + C
  have heq (x : ℝ) : A * (μ + s * x) + B * (μ + s * x) ^ 2 + C =
      D + L * x + (B * s ^ 2) * x ^ 2 := by unfold L D; ring
  have hL : MemLp (fun x : ℝ => x) 2 γ := by simpa using! memLp_id_gaussianReal 2
  have hsq : (∫ x, x ^ 2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  simp_rw [heq]
  have hi := (hL.integrable (by norm_num)).const_mul L
  have hi' : Integrable (fun x => D + L * x) γ := (integrable_const D).add hi
  rw [integral_add hi' (hL.integrable_sq.const_mul _),
    integral_add (integrable_const D) hi, integral_const_mul, integral_const_mul,
    integral_const, integral_id_gaussianReal, hsq, probReal_univ, one_smul]
  unfold D
  ring

/-- Average of the quadratic correction to the threshold. -/
theorem average_g (hP : 0 < P) (u : ℝ) :
    (∫ b, g P u b ∂γ) = I P u *
      (-(a P * u ^ 2) / (√2 * sigma P ^ 2) -
       √P / 4 * (1 / sigma P ^ 2 + a P ^ 2 * u ^ 2 / sigma P ^ 4)) := by
  unfold g
  rw [average_density_weight hP u (J P u)]
  congr 1
  have hJ (b : ℝ) : J P u b = (u / √2) * b + (-(√P / 4)) * b ^ 2 + 0 := by
    unfold J
    ring
  simp_rw [hJ]
  rw [normal_quadratic]
  ring

/-- The third derivative contributes `a³ I''(u)`. -/
theorem average_f3 (hP : 0 < P) (u : ℝ) :
    (∫ b, f3 P u b ∂γ) = I P u *
      (a P ^ 3 * (u ^ 2 / sigma P ^ 4 - 1 / sigma P ^ 2)) := by
  have hs := sigma_pos hP
  have heq (x : ℝ) :
      u + a P * (-(a P * u) / sigma P ^ 2 + 1 / sigma P * x) =
      u / sigma P ^ 2 + a P / sigma P * x := by
    field_simp
    linear_combination u * sigma_sq_add hP
  unfold f3
  rw [average_density_weight hP u (fun b => a P ^ 3 * ((u + a P * b) ^ 2 - 1))]
  congr 1
  simp_rw [heq]
  have hpoly (x : ℝ) : a P ^ 3 * (x ^ 2 - 1) = 0 * x + a P ^ 3 * x ^ 2 + -(a P ^ 3) := by
    ring
  simp_rw [hpoly]
  rw [normal_quadratic]
  have hd : (a P / sigma P) ^ 2 = 1 - 1 / sigma P ^ 2 := by
    rw [div_pow, sigma_sq_add hP]
    field_simp
    ring
  rw [hd]
  ring

/-- Both Gaussian correction averages, normalized by the common density. -/
theorem average_correction (hP : 0 < P) (u : ℝ) :
    (∫ b, g P u b ∂γ) + √2 / 3 * (∫ b, f3 P u b ∂γ) = I P u * correction P u := by
  rw [average_g hP, average_f3 hP, correction]
  ring

end AWGN.Scalar
