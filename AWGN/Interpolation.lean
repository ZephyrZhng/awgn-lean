import AWGN.InterpolationDerivative
import AWGN.FaceSum
import AWGN.PairNoise

/-!
# Gaussian interpolation and comparison

Instead of differentiating the full joint density, differentiate the conditional
product and integrate by parts along each Gaussian regression direction. The
diagonal terms then cancel. Each remaining term is a correlation times a
nonnegative integral over a pair of faces. The latter is bounded by the
corresponding two-dimensional density, giving the derivative estimate and
hence the Gaussian comparison lemma.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped Real

namespace AWGN.Gaussian

variable {m : ℕ} {μ : Measure (Fin m → ℝ)}

/-- Two coordinates contribute a density while all other coordinates contribute
a conditional probability. The expression is used for distinct indices. -/
def edge (u : Fin m → ℝ) (r : ℝ) (i j : Fin m) (x : Fin m → ℝ) : ℝ :=
  miss u r ((Finset.univ.erase i).erase j) x *
    (density (offset r (u i) (x i)) * density (offset r (u j) (x j)))

theorem edge_mem_Icc (u : Fin m → ℝ) (r : ℝ) (i j : Fin m) (x : Fin m → ℝ) :
    edge u r i j x ∈ Icc 0 (density (offset r (u i) (x i)) * density (offset r (u j) (x j))) := by
  have h := miss_mem_Icc u r ((Finset.univ.erase i).erase j) x
  have hd := mul_nonneg (density_nonneg (offset r (u i) (x i)))
    (density_nonneg (offset r (u j) (x j)))
  exact ⟨mul_nonneg h.1 hd, mul_le_of_le_one_left hd h.2⟩

private theorem integrable_density_pair [IsProbabilityMeasure μ] (u : Fin m → ℝ) (r : ℝ)
    (i j : Fin m) :
    Integrable (fun x => density (offset r (u i) (x i)) * density (offset r (u j) (x j))) μ := by
  have hc : Continuous density := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_density t).continuousAt
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) (density 0 * density 0) ?_
  · unfold offset
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nonneg _) (density_nonneg _))]
  exact mul_le_mul (density_le_zero_value _) (density_le_zero_value _) (density_nonneg _)
    (density_nonneg _)

theorem integrable_edge [IsProbabilityMeasure μ] (u : Fin m → ℝ) (r : ℝ) (i j : Fin m) :
    Integrable (edge u r i j) μ := by
  have hc : Continuous density := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_density t).continuousAt
  apply (integrable_density_pair u r i j).mono'
  · unfold edge offset
    exact ((continuous_miss _ _ _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (edge_mem_Icc u r i j x).1]
  exact (edge_mem_Icc u r i j x).2

/-- After averaging, the pair contribution divided by the noise variance
lies between zero and the bivariate density with interpolated correlation. -/
theorem edge_integral_bounds (hG : IsGaussian μ) (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i j : Fin m) :
    (∫ x, edge u r i j x ∂μ) / (1 - r) ∈ Icc 0 (pairDensity (u i) (u j) (r * corr μ i j)) := by
  refine ⟨div_nonneg (integral_nonneg fun x => (edge_mem_Icc u r i j x).1)
    (sub_nonneg.mpr hr'.le), (div_le_iff₀' (sub_pos.mpr hr')).mpr ?_⟩
  rw [← integral_pair_density hG hm i j (u i) (u j) hr hr']
  exact integral_mono (integrable_edge u r i j) (integrable_density_pair u r i j)
    fun x => (edge_mem_Icc u r i j x).2

/-- Along the regression line the standardized thresholds move at a constant
rate proportional to the corresponding correlation. -/
private theorem hasDerivAt_offset_shift (μ : Measure (Fin m → ℝ))
    (u x : Fin m → ℝ) (r : ℝ) (i j : Fin m) (t : ℝ) :
    HasDerivAt (fun s => offset r (u j) (shift μ i x s j))
      (-(√r / √(1 - r)) * corr μ i j) t := by
  unfold offset shift
  convert! (((((hasDerivAt_id' t).const_mul (corr μ i j)).const_add (x j)).const_mul
    (√r)).const_sub (u j)).div_const (√(1 - r)) using 1
  ring

private theorem speed_identity {r : ℝ} (hr : 0 < r) (hr' : r < 1) (u x : ℝ) :
    2 * √r * √(1 - r) * speed r u x + x = (√r / √(1 - r)) * offset r u x := by
  have h₁ := Real.sqrt_pos.mpr hr
  have h₂ := Real.sqrt_pos.mpr (sub_pos.mpr hr')
  unfold speed offset
  field_simp
  rw [Real.sq_sqrt (sub_nonneg.mpr hr'.le)]
  linear_combination x * Real.sq_sqrt hr.le

/-- The derivative of a face along the regression line. It is written so
the term `x i * face ...` cancels directly in Gaussian integration by parts. -/
private def faceShiftDerivative (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ) (r : ℝ)
    (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  2 * √r * √(1 - r) * faceTerm u r i x + x i * face u r i x -
    √r / √(1 - r) * ∑ j ∈ Finset.univ.erase i, corr μ i j * edge u r i j x

private theorem hasDerivAt_face_shift (hm : StandardMarginals μ) (u x : Fin m → ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => face u r i (shift μ i x s))
      (faceShiftDerivative μ u r i (shift μ i x t)) t := by
  let y := shift μ i x t
  let A := √r / √(1 - r)
  let s := Finset.univ.erase i
  let z := fun j b => offset r (u j) (shift μ i x b j)
  have hmiss (j : Fin m) : HasDerivAt (fun b => 1 - tail (z j b))
      (density (z j t) * (-A * corr μ i j)) t := by
    simpa only [Function.comp_def, neg_mul, neg_neg] using!
      (((hasDerivAt_tail _).comp t (hasDerivAt_offset_shift μ u x r i j t)).const_sub 1)
  have hprod := HasDerivAt.fun_finsetProd (u := s) fun j _ => hmiss j
  have hd := (hasDerivAt_density _).comp t (hasDerivAt_offset_shift μ u x r i i t)
  rw [hm.corr_self, mul_one] at hd
  have hpair :
      (∑ j ∈ s, (∏ k ∈ s.erase j, (1 - tail (z k t))) •
        (density (z j t) * (-A * corr μ i j))) * density (z i t) =
      - (A * ∑ j ∈ s, corr μ i j * edge u r i j y) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change miss u r (s.erase j) y * (density (z j t) * (-A * corr μ i j)) * density (z i t) =
      -(A * (corr μ i j * (miss u r (s.erase j) y * (density (z i t) * density (z j t)))))
    ring
  have hsingle :
      (∏ j ∈ s, (1 - tail (z j t))) * (-z i t * density (z i t) * -A) =
      2 * √r * √(1 - r) * faceTerm u r i y + y i * face u r i y := by
    calc
      _ = A * z i t * face u r i y := by
        change miss u r s y * _ = _ * (miss u r s y * density (z i t))
        ring
      _ = _ := by
        rw [show A * z i t = _ from (speed_identity hr hr' (u i) (y i)).symm]
        unfold faceTerm
        ring
  convert! hprod.mul hd using 1
  exact ((congrArg₂ (· + ·) hpair hsingle).trans (neg_add_eq_sub _ _)).symm

/-- Integration by parts removes the diagonal term. Each off-diagonal
term appears with a factor of one half since the sum is ordered. -/
theorem integral_faceTerm (hG : IsGaussian μ) (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : Fin m) :
    (∫ x, faceTerm u r i x ∂μ) =
      (∑ j ∈ Finset.univ.erase i, corr μ i j * ((∫ x, edge u r i j x ∂μ) / (1 - r))) / 2 := by
  have hfb : ∀ᵐ x ∂μ, ‖face u r i x‖ ≤ density 0 := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (face_mem_Icc u r i x).1]
    exact (face_mem_Icc u r i x).2
  have hf := Integrable.of_bound (continuous_face u r i).aestronglyMeasurable _ hfb
  have hx : Integrable (fun x => x i * face u r i x) μ :=
    ((hm.memLp_two i).integrable (by norm_num)).mul_bdd hf.aestronglyMeasurable hfb
  have he (j : Fin m) := (integrable_edge (μ := μ) u r i j).const_mul (corr μ i j)
  have hsum := integrable_finsetSum (Finset.univ.erase i) (fun j _ => he j)
  have hd : Integrable (fun x => 2 * √r * √(1 - r) * faceTerm u r i x + x i * face u r i x) μ :=
    ((integrable_faceTerm hm u hr hr' i).const_mul (2 * √r * √(1 - r))).add hx
  have he' := hsum.const_mul (√r / √(1 - r))
  have hg : Integrable (faceShiftDerivative μ u r i) μ := hd.sub he'
  have h := integration_by_parts hG hm i (fun x t => hasDerivAt_face_shift hm u x hr hr' i t)
    hf hg hx
  unfold faceShiftDerivative at h
  rw [integral_sub hd he', integral_add _ hx, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun j _ => he j)] at h
  · simp_rw [integral_const_mul] at h
    have h₁ := Real.sqrt_pos.mpr hr
    have h₂ := Real.sqrt_pos.mpr (sub_pos.mpr hr')
    have hcoeff : 2 * √r * √(1 - r) = (√r / √(1 - r)) * (2 * (1 - r)) := by
      field_simp
      rw [Real.sq_sqrt (sub_nonneg.mpr hr'.le)]
    rw [hcoeff, mul_assoc] at h
    have h' : 2 * (1 - r) * (∫ x, faceTerm u r i x ∂μ) =
        ∑ j ∈ Finset.univ.erase i, corr μ i j * ∫ x, edge u r i j x ∂μ := by
      apply mul_left_cancel₀ (show √r / √(1 - r) ≠ 0 by positivity)
      linarith only [h]
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [← h']
    have := sub_pos.mpr hr'
    field_simp
  · exact (integrable_faceTerm hm u hr hr' i).const_mul _

/-- The complete derivative formula, including all signs of the correlations. -/
theorem hasDerivAt_interpolate_edges (hG : IsGaussian μ) (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (interpolate μ u)
      ((∑ i, ∑ j ∈ Finset.univ.erase i, corr μ i j * ((∫ x, edge u r i j x ∂μ) / (1 - r))) / 2)
      r := by
  have h := hasDerivAt_interpolate hm u hr hr'
  simp_rw [integral_faceTerm hG hm u hr hr', ← Finset.sum_div] at h
  exact h

/-- Derivative lower bound for arbitrary joint Gaussian vectors, including
vectors with singular covariance. -/
theorem interpolation : Interpolation := by
  intro m μ hG hm u _ r hr hr'
  have hr₀ : 0 < r := by linarith
  have h := hasDerivAt_interpolate_edges hG hm u hr₀ hr'
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv]
  exact negPair_le_sum μ u r _ fun i j _ => edge_integral_bounds hG hm u hr₀ hr' i j

/-- The Gaussian comparison lemma. -/
theorem comparison : Comparison := comparison_of_interpolation interpolation

end AWGN.Gaussian
