import AWGN.GaussianBounds

/-!
# Two independent Gaussian perturbations

With signal `x` fixed, the probability of exceeding a threshold after adding noise
is a scalar Gaussian tail. For its second moment we first compare two independent
noise exceedances with a single exceedance by their average. Integrating over the
common signal then requires only a two-dimensional Gaussian convolution.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set
open scoped Real

namespace AWGN.Gaussian

/-- Conditional probability of exceeding `u` given signal `x`, for noise
variance `δ > 0` and retained signal variance `1 - δ ≥ 0`. -/
def conditionalTail (δ u x : ℝ) : ℝ := tail ((u - √(1 - δ) * x) / √δ)

private theorem tail_measurable : Measurable tail := by
  have h : Antitone tail := fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)
  exact h.measurable

theorem measurable_conditionalTail (δ u : ℝ) : Measurable (conditionalTail δ u) :=
  tail_measurable.comp (show Measurable (fun x : ℝ => (u - √(1 - δ) * x) / √δ) by fun_prop)

local notation "γ" => gaussianReal 0 1

/-- A weighted sum of two independent standard normals has standard deviation
`√(a² + c²)`. This formulation as a pushforward avoids a choice of sample space. -/
private theorem map_weighted_sum (a c : ℝ) :
    ((γ).prod γ).map (fun z : ℝ × ℝ => a * z.1 + c * z.2) =
      (γ).map (√(a ^ 2 + c ^ 2) * ·) := by
  have h : ((γ).map (a * ·)) ∗ ((γ).map (c * ·)) = (γ).map (√(a ^ 2 + c ^ 2) * ·) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_map_const_mul,
      gaussianReal_conv_gaussianReal]
    simp only [mul_zero, zero_add, mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + c ^ 2)).symm
  rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- A half-plane probability under the product of two standard Gaussian laws. -/
private theorem prob_weighted_sum_gt (a c u : ℝ) (hc : 0 < c) :
    ((γ).prod γ).real {z : ℝ × ℝ | u < a * z.1 + c * z.2} = tail (u / √(a ^ 2 + c ^ 2)) := by
  have hpos : 0 < √(a ^ 2 + c ^ 2) := by positivity
  have hset : (fun x => √(a ^ 2 + c ^ 2) * x) ⁻¹' Ioi u = Ioi (u / √(a ^ 2 + c ^ 2)) := by
    ext x
    exact (div_lt_iff₀' hpos).symm
  change ((γ).prod γ).real ((fun z : ℝ × ℝ => a * z.1 + c * z.2) ⁻¹' Ioi u) = _
  rw [← map_measureReal_apply (by fun_prop) measurableSet_Ioi, map_weighted_sum,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi, hset]
  rfl

/-- Average the conditional tail over the signal. -/
private theorem integral_tail_affine (a c u : ℝ) (hc : 0 < c) :
    (∫ x, tail ((u - a * x) / c) ∂γ) = tail (u / √(a ^ 2 + c ^ 2)) := by
  let s := {z : ℝ × ℝ | u < a * z.1 + c * z.2}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have hsec (x : ℝ) : Ioi ((u - a * x) / c) = Prod.mk x ⁻¹' s := by
    ext y
    change (u - a * x) / c < y ↔ u < a * x + c * y
    rw [div_lt_iff₀' hc, sub_lt_iff_lt_add']
  simp_rw [tail, hsec]
  unfold Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _), ← Measure.prod_apply hs]
  exact prob_weighted_sum_gt a c u hc

/-- Conservation of the marginal exceedance probability under smoothing. -/
theorem mean_conditionalTail {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (u : ℝ) :
    (∫ x, conditionalTail δ u x ∂γ) = tail u := by
  unfold conditionalTail
  rw [integral_tail_affine _ _ _ (Real.sqrt_pos.mpr hδ),
    Real.sq_sqrt (by linarith : 0 ≤ 1 - δ), Real.sq_sqrt hδ.le, sub_add_cancel,
    Real.sqrt_one, div_one]

/-- If two independent standard normals exceed `x`, so does their average. -/
theorem tail_sq_le_average (x : ℝ) : tail x ^ 2 ≤ tail (x / √(1/2)) := by
  have havg := prob_weighted_sum_gt (1/2) (1/2) x (by norm_num)
  rw [show (1/2 : ℝ) ^ 2 + (1/2) ^ 2 = 1/2 by norm_num] at havg
  rw [← havg, sq, tail, ← measureReal_prod_prod]
  refine measureReal_mono ?_
  rintro ⟨y, z⟩ ⟨hy, hz⟩
  change x < y at hy
  change x < z at hz
  change x < 1 / 2 * y + 1 / 2 * z
  linarith

/-- Two conditionally independent noisy copies share the same signal. Their
average has total variance `(1 - δ) + δ / 2`, yielding this second moment bound. -/
theorem second_moment_conditionalTail {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (u : ℝ) :
    (∫ x, conditionalTail δ u x ^ 2 ∂γ) ≤ tail (u / √(1 - δ / 2)) := by
  let c := √δ * √(1/2)
  have hc : 0 < c := by unfold c; positivity
  have hd : (√(1 - δ)) ^ 2 + c ^ 2 = 1 - δ / 2 := by
    unfold c
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - δ), Real.sq_sqrt hδ.le,
      Real.sq_sqrt (by norm_num : 0 ≤ (1/2 : ℝ))]
    ring
  rw [← hd, ← integral_tail_affine _ _ _ hc]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  · refine Integrable.of_bound ?_ 1 ?_
    · exact (tail_measurable.comp (show Measurable
        (fun x : ℝ => (u - √(1 - δ) * x) / c) by fun_prop)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (tail_nonneg _)]
      exact measureReal_le_one
  · refine Filter.Eventually.of_forall fun x => ?_
    unfold conditionalTail
    refine (tail_sq_le_average _).trans ?_
    exact le_of_eq (congrArg tail (by unfold c; ring))

end AWGN.Gaussian
