import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Averaging the Gaussian lower bound using only a first moment

On the region where the affine lower bound for the exponential is positive,
the quadratic loss is bounded by a linear function of the tail sum. Everywhere
else, nonnegativity suffices. The exceptional set costs just its probability.
-/

noncomputable section
open MeasureTheory Set Filter

namespace AWGN

theorem exp_tangent (t s : ℝ) :
    Real.exp (-t) * (1 + t - s) ≤ Real.exp (-s) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) (Real.exp_pos (-t)).le
  rw [← Real.exp_add, show -t + (t-s) = -s by ring, show t-s+1 = 1+t-s by ring] at h
  exact h

theorem tangent_lower_bound {t s p α β : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (h : Real.exp (-s) - α*s - β*s^2 ≤ p) :
    Real.exp (-t) * (1+t) - (Real.exp (-t) + α + β*(1+t))*s ≤ p := by
  rcases le_total s (1+t) with hl | hl
  · linarith [exp_tangent t s, mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl hs) hb]
  · have h₁ := mul_le_mul_of_nonneg_left hl (Real.exp_pos (-t)).le
    have h₂ : 0 ≤ (α + β*(1+t))*s := by positivity
    linarith

theorem average_tangent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {bad : Set Ω} (hbad : MeasurableSet bad)
    {t α β : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {S p : Ω → ℝ} (hS : Integrable S μ) (hp : Integrable p μ)
    (hS₀ : ∀ x, 0 ≤ S x) (hp₀ : ∀ x, 0 ≤ p x)
    (h : ∀ᵐ x ∂μ, x ∉ bad →
      Real.exp (-S x) - α*S x - β*(S x)^2 ≤ p x) :
    Real.exp (-t) * (1+t) - (Real.exp (-t) + α + β*(1+t)) * (∫ x, S x ∂μ) ≤
      (∫ x, p x ∂μ) + μ.real bad := by
  let B := Real.exp (-t) + α + β*(1+t)
  let A := Real.exp (-t) * (1+t)
  have hA : A ≤ 1 := by simpa [A] using exp_tangent t 0
  have hB : 0 ≤ B := by unfold B; positivity
  have hi : Integrable (bad.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hbad
  have hle : (∫ x, A - B * S x ∂μ) ≤
      ∫ x, p x + bad.indicator (fun _ => (1 : ℝ)) x ∂μ := by
    apply integral_mono_ae ((integrable_const _).sub (hS.const_mul _)) (hp.add hi)
    filter_upwards [h] with x hx
    simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hx' : x ∈ bad
    · rw [indicator_of_mem hx']
      exact (sub_le_self A (mul_nonneg hB (hS₀ x))).trans (hA.trans (le_add_of_nonneg_left (hp₀ x)))
    · rw [indicator_of_notMem hx', add_zero]
      exact tangent_lower_bound ht (hS₀ x) (hp₀ x) ha hb (hx hx')
  rw [integral_sub (integrable_const _) (hS.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add hp hi, integral_indicator hbad, setIntegral_const, smul_eq_mul, mul_one] at hle
  exact hle

/-- Propagate a relative normalization error `e` and an exceptional probability
`q` into the error in the covered fraction. -/
theorem coverage_error {t q e p S C α β : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hmean : S ≤ (1+e)*t)
    (hmiss : p ≤ 1-C + e*t)
    (hav : Real.exp (-t) * (1+t) - (Real.exp (-t) + α + β*(1+t))*S ≤ p + q*t) :
    C ≤ 1 - Real.exp (-t) + (2*e+q)*t + (α + β*(1+t))*(1+e)*t := by
  have h₁ := mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ Real.exp (-t) + α + β*(1+t) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    (mul_nonneg he ht)
  linarith only [h₁, h₂, hmiss, hav]

end AWGN
