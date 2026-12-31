import AWGN.Products
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Averaging products of conditional miss probabilities

This proves the estimate in the smoothing step of the Gaussian comparison
argument once conditional independence has supplied the product formula.
The functions `q i` themselves need not be independent.
-/

open Filter MeasureTheory

namespace AWGN

variable {ι : Type*}

/-- Use the affine minorant of `exp (-x)` at a freely chosen mass `t`.
This variant applies even when the sum of the probabilities is random. -/
theorem prod_one_sub_ge_tangent (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (-t) * (1 + t - ∑ i ∈ s, p i) - (∑ i ∈ s, p i ^ 2) / 2 ≤
      ∏ i ∈ s, (1 - p i) := by
  have htan (x : ℝ) : Real.exp (-t) * (1 + t - x) ≤ Real.exp (-x) := by
    calc
      _ = Real.exp (-t) * (t - x + 1) := by ring
      _ ≤ Real.exp (-t) * Real.exp (t - x) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; ring_nf
  exact (sub_le_sub (htan _) le_rfl).trans (sub_le_comm.mp (prod_one_sub_error s hp).2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The smoothing lower bound with the second-moment correction. Integrating
the affine minorant at the expected mass implements the Jensen step directly. -/
theorem smoothing (s : Finset ι) (q : ι → Ω → ℝ)
    (hq : ∀ i ∈ s, Measurable (q i))
    (hp : ∀ᵐ ω ∂μ, ∀ i ∈ s, q i ω ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(∑ i ∈ s, ∫ ω, q i ω ∂μ)) - (∑ i ∈ s, ∫ ω, q i ω ^ 2 ∂μ) / 2 ≤
      ∫ ω, ∏ i ∈ s, (1 - q i ω) ∂μ := by
  have hq₁ : ∀ i ∈ s, Integrable (q i) μ := by
    intro i hi
    refine Integrable.of_bound (hq i hi).aestronglyMeasurable 1 ?_
    filter_upwards [hp] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hω i hi).1] using (hω i hi).2
  have hq₂ : ∀ i ∈ s, Integrable (fun ω => q i ω ^ 2) μ := by
    intro i hi
    refine Integrable.of_bound ((hq i hi).pow_const (2 : ℕ)).aestronglyMeasurable 1 ?_
    filter_upwards [hp] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact (mul_le_of_le_one_right (hω i hi).1 (hω i hi).2).trans (hω i hi).2
  have hprod : Integrable (fun ω => ∏ i ∈ s, (1 - q i ω)) μ := by
    have hm : Measurable (fun ω => ∏ i ∈ s, (1 - q i ω)) :=
      s.measurable_prod (f := fun i ω => 1 - q i ω)
        fun i hi => measurable_const.sub (hq i hi)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hp] with ω hω
    have hnn : ∀ i ∈ s, 0 ≤ 1 - q i ω := fun i hi => sub_nonneg.mpr (hω i hi).2
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg hnn)]
    exact Finset.prod_le_one hnn fun i hi => sub_le_self _ (hω i hi).1
  let t := ∑ i ∈ s, ∫ ω, q i ω ∂μ
  have hsum := integrable_finsetSum s hq₁
  have hsq := integrable_finsetSum s hq₂
  have hlin := (integrable_const (μ := μ) (1 + t)).sub' hsum
  have h := integral_mono_ae
    ((hlin.const_mul (Real.exp (-t))).sub' (hsq.div_const 2)) hprod
    (hp.mono fun ω hω => prod_one_sub_ge_tangent s (p := fun i => q i ω) hω t)
  simp only [integral_sub (hlin.const_mul _) (hsq.div_const _),
    integral_const_mul, integral_sub (integrable_const _) hsum, integral_div,
    integral_const, probReal_univ, one_smul, integral_finsetSum s hq₁,
    integral_finsetSum s hq₂] at h
  simpa [t] using h

end AWGN
