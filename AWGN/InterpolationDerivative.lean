import AWGN.Regression
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiating the Gaussian smoothing formula

Conditioning on the signal gives a product of one-dimensional distribution
functions. On every closed parameter interval inside `(0, 1)`, the derivatives
of this product are dominated by a constant times one plus the sum of the
absolute coordinates. This avoids differentiating a matrix inverse.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped Real

namespace AWGN.Gaussian

variable {m : ℕ} {μ : Measure (Fin m → ℝ)}

theorem hasDerivAt_tail (x : ℝ) : HasDerivAt tail (-density x) x := by
  have hc : Continuous density := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_density t).continuousAt
  have hi : Integrable density volume := integrable_gaussianPDFReal _ _
  have heq : tail = fun t => tail 0 - ∫ y in (0 : ℝ)..t, density y := by
    ext t
    rw [tail_eq_integral, tail_eq_integral, ← intervalIntegral.integral_Ioi_sub_Ioi'
      hi.integrableOn hi.integrableOn, sub_sub_cancel]
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (hd.const_sub (tail 0)).congr_of_eventuallyEq (EventuallyEq.of_eq heq)

theorem density_le_zero_value (x : ℝ) : density x ≤ density 0 := by
  rw [density_eq, density_eq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x]))
    (by positivity)

/-- Threshold seen by the independent standard noise. -/
def offset (r u x : ℝ) : ℝ := (u - √r * x) / √(1 - r)

/-- Change in the standardized threshold per unit change in the parameter. -/
def speed (r u x : ℝ) : ℝ := (u - x / √r) / (2 * (√(1 - r)) ^ 3)

theorem hasDerivAt_offset {r : ℝ} (hr : 0 < r) (hr' : r < 1) (u x : ℝ) :
    HasDerivAt (fun s => offset s u x) (speed r u x) r := by
  have h₁ := Real.sqrt_pos.mpr hr
  have h₂ := Real.sqrt_pos.mpr (sub_pos.mpr hr')
  have hnum := (((hasDerivAt_id' r).sqrt hr.ne').mul_const x).const_sub u
  have hden := ((hasDerivAt_id' r).const_sub 1).sqrt (sub_pos.mpr hr').ne'
  convert! hnum.div hden h₂.ne' using 1
  unfold speed
  field_simp
  rw [Real.sq_sqrt (sub_nonneg.mpr hr'.le)]
  linear_combination x * (Real.sq_sqrt hr.le)

/-- Product of the conditional miss probabilities on a subset of coordinates. -/
def miss (u : Fin m → ℝ) (r : ℝ) (s : Finset (Fin m)) (x : Fin m → ℝ) : ℝ :=
  ∏ j ∈ s, (1 - tail (offset r (u j) (x j)))

theorem miss_mem_Icc (u : Fin m → ℝ) (r : ℝ) (s : Finset (Fin m)) (x : Fin m → ℝ) :
    miss u r s x ∈ Icc (0 : ℝ) 1 := by
  have h (j : Fin m) : 0 ≤ 1 - tail (offset r (u j) (x j)) := sub_nonneg.mpr measureReal_le_one
  exact ⟨Finset.prod_nonneg (fun j _ => h j), Finset.prod_le_one (fun j _ => h j)
    (fun j _ => sub_le_self _ (tail_nonneg _))⟩

theorem continuous_miss (u : Fin m → ℝ) (r : ℝ) (s : Finset (Fin m)) :
    Continuous (miss u r s) := by
  have ht : Continuous tail := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_tail t).continuousAt
  unfold miss offset
  fun_prop

/-- Density for one coordinate times the miss probabilities for all the others. -/
def face (u : Fin m → ℝ) (r : ℝ) (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  miss u r (Finset.univ.erase i) x * density (offset r (u i) (x i))

theorem face_mem_Icc (u : Fin m → ℝ) (r : ℝ) (i : Fin m) (x : Fin m → ℝ) :
    face u r i x ∈ Icc (0 : ℝ) (density 0) := by
  have h := miss_mem_Icc u r (Finset.univ.erase i) x
  exact ⟨mul_nonneg h.1 (density_nonneg _),
    (mul_le_of_le_one_left (density_nonneg _) h.2).trans (density_le_zero_value _)⟩

theorem continuous_face (u : Fin m → ℝ) (r : ℝ) (i : Fin m) : Continuous (face u r i) := by
  have hd : Continuous density := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_density t).continuousAt
  unfold face
  exact (continuous_miss _ _ _).mul (hd.comp (by unfold offset; fun_prop))

/-- The coordinate terms of the derivative before averaging over the signal. -/
def faceTerm (u : Fin m → ℝ) (r : ℝ) (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  face u r i x * speed r (u i) (x i)

theorem continuous_faceTerm (u : Fin m → ℝ) (r : ℝ) (i : Fin m) :
    Continuous (faceTerm u r i) := by
  unfold faceTerm speed
  exact (continuous_face u r i).mul (by fun_prop)

theorem hasDerivAt_miss (u x : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (fun s => miss u s Finset.univ x) (∑ i, faceTerm u r i x) r := by
  have h (i : Fin m) : HasDerivAt (fun s => 1 - tail (offset s (u i) (x i)))
      (density (offset r (u i) (x i)) * speed r (u i) (x i)) r := by
    simpa [Function.comp_def] using
      (((hasDerivAt_tail _).comp r (hasDerivAt_offset hr hr' (u i) (x i))).const_sub 1)
  simpa only [faceTerm, face, miss, mul_assoc, smul_eq_mul] using
    HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => h i)

/-- Uniform bound for one summand on `[a,b] ⊂ (0,1)`. -/
private def majorant (u : Fin m → ℝ) (a b : ℝ) (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  density 0 * ((|u i| + |x i| / √a) / (2 * (√(1 - b)) ^ 3))

private theorem faceTerm_bound (u x : Fin m → ℝ) (i : Fin m) {a b r : ℝ}
    (ha : 0 < a) (hb : b < 1) (hr : r ∈ Icc a b) :
    ‖faceTerm u r i x‖ ≤ majorant u a b i x := by
  have hr₁ := ha.trans_le hr.1
  have hr₂ := hr.2.trans_lt hb
  rw [faceTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg (face_mem_Icc u r i x).1]
  apply mul_le_mul (face_mem_Icc u r i x).2 _ (norm_nonneg _) (density_nonneg _)
  rw [Real.norm_eq_abs, speed, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (√(1 - r)) ^ 3)]
  refine div_le_div₀ (by positivity) ?_ (by have := sub_pos.mpr hb; positivity) ?_
  · apply (abs_sub _ _).trans
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg r)]
    exact add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _)
      (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hr.1)) _
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (sub_le_sub_left hr.2 _)) _) (by norm_num)

private theorem integrable_majorant [IsProbabilityMeasure μ] (hm : StandardMarginals μ)
    (u : Fin m → ℝ) (a b : ℝ) (i : Fin m) : Integrable (majorant u a b i) μ := by
  have hi := (hm.memLp_two i).integrable (by norm_num)
  exact (((integrable_const _).add (hi.abs.div_const _)).div_const _).const_mul _

theorem integrable_faceTerm [IsProbabilityMeasure μ] (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : Fin m) :
    Integrable (faceTerm u r i) μ :=
  (integrable_majorant hm u r r i).mono' (continuous_faceTerm u r i).aestronglyMeasurable
    (Eventually.of_forall fun x => faceTerm_bound u x i hr hr' ⟨le_rfl, le_rfl⟩)

/-- The derivative of the rectangle probability as a finite sum of integrals.
No hypothesis on joint Gaussianity is needed yet. -/
theorem hasDerivAt_interpolate [IsProbabilityMeasure μ] (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    HasDerivAt (interpolate μ u) (∑ i, ∫ x, faceTerm u r i x ∂μ) r := by
  obtain ⟨a, ha, har⟩ := exists_between hr
  obtain ⟨b, hrb, hb⟩ := exists_between hr'
  let F := fun t => miss u t Finset.univ
  let F' := fun t (x : Fin m → ℝ) => ∑ i, faceTerm u t i x
  let B := fun x => ∑ i, majorant u a b i x
  have hmF (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (continuous_miss u t _).aestronglyMeasurable
  have hi : Integrable (F r) μ := by
    apply Integrable.of_bound (hmF r) 1
    filter_upwards with x
    have h := miss_mem_Icc u r Finset.univ x
    exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg h.1).trans_le h.2)
  have hmF' : AEStronglyMeasurable (F' r) μ :=
    (continuous_finsetSum _ (fun i _ => continuous_faceTerm u r i)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, ‖F' t x‖ ≤ B x := by
    filter_upwards with x t ht
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => faceTerm_bound u x i ha hb ht)
  have hiB : Integrable B μ := integrable_finsetSum _ fun i _ => integrable_majorant hm u a b i
  have hd : ∀ᵐ x ∂μ, ∀ t ∈ Icc a b, HasDerivAt (fun s => F s x) (F' t x) t :=
    Eventually.of_forall fun x _ ht => hasDerivAt_miss u x (ha.trans_le ht.1) (ht.2.trans_lt hb)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds har hrb) (Eventually.of_forall hmF) hi hmF' hbound hiB hd).2
  rw [← integral_finsetSum _ (fun i _ => integrable_faceTerm hm u hr hr' i)]
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hr'] with t ht
  have h₁ := interpolate_one_sub μ u (sub_pos.mpr ht)
  simpa only [sub_sub_cancel, F, miss, conditionalTail, offset] using h₁

end AWGN.Gaussian
