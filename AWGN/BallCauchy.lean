import AWGN.BallBasic

/-!
# Stability of a truncated first moment

For a unit second moment, Cauchy–Schwarz bounds the error incurred by
changing the truncation event by the square root of the probability of
the symmetric difference.
-/

noncomputable section
open MeasureTheory Set
open scoped Real symmDiff
namespace AWGN.Ball

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem abs_setIntegral_sub_le {f : X → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) (hsq : (∫ x, f x ^ 2 ∂μ) = 1)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    |(∫ x in s, f x ∂μ) - ∫ x in t, f x ∂μ| ≤ √(μ.real (s ∆ t)) := by
  let g := s.indicator (fun _ => (1:ℝ)) - t.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := (measurable_const.indicator hs).sub (measurable_const.indicator ht)
  have hg₂ : (fun x => g x ^ 2) = (s ∆ t).indicator (fun _ => (1:ℝ)) := by
    ext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [g,hx,hy,Set.mem_symmDiff]
  have hg' : Integrable (fun x => g x ^ 2) μ := by
    rw [hg₂]
    exact (integrable_const _).indicator (hs.symmDiff ht)
  have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi
  have hf' := h₂.integrable (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (μ := μ) (f := f) (g := g) (by simpa using h₂)
    (by simpa using (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg')
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, hsq, hg₂, Real.one_rpow, one_mul] at h
  rw [integral_indicator (hs.symmDiff ht), setIntegral_const, smul_eq_mul, mul_one] at h
  have he : s.indicator f - t.indicator f = fun x => f x * g x := by
    ext x
    by_cases hx : x ∈ s <;> by_cases hy : x ∈ t <;> simp [g,hx,hy]
  rw [← integral_indicator hs, ← integral_indicator ht, ← integral_sub (hf'.indicator hs)
    (hf'.indicator ht), ← Real.norm_eq_abs, Real.sqrt_eq_rpow]
  change ‖∫ x, (s.indicator f - t.indicator f) x ∂μ‖ ≤ _
  rw [he]
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul, Real.norm_eq_abs] using h

end AWGN.Ball
