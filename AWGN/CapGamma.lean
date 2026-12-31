import AWGN.CapQuantile
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Exact gamma normalization of the cap density

The derivative proof uses the mean radius of a standard Gaussian in the
transverse space. Polar coordinates and the gamma integral identify this
normalizer with the gamma ratio in the spherical coordinate formula.
Integrating the derivative up to the pole gives the area, including in
dimension two where the integrand is unbounded near the endpoint.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace AWGN

variable {d n : ℕ}

private theorem gaussian_radial_power (k : ℕ) :
    (∫ r in Ioi (0:ℝ), r^k * Real.exp (-r^2/2)) =
      2 ^ (((k:ℝ)+1)/2) * (1/2) * Real.Gamma (((k:ℝ)+1)/2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := 1/2)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [one_div, Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_neg
    (by norm_num : (0:ℝ) ≤ 2), neg_div, neg_neg] at h
  rw [one_div]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards with r
  ring_nf

private def radialFactor (d : ℕ) : ℝ :=
  d * ((volume : Measure (Space d)).real (Metric.ball 0 1) * (√(2 * π))⁻¹ ^ d)

private theorem radial_integral [NeZero d] (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z : Space d, f ‖z‖ ∂stdGaussian (Space d)) =
      radialFactor d * ∫ r in Ioi (0:ℝ), r^(d-1) * Real.exp (-r^2/2) * f r := by
  let h := fun r : ℝ => (√(2 * π))⁻¹ ^ d * Real.exp (-r^2/2) * f r
  rw [integral_stdGaussian_eq _ (by fun_prop), integral_fun_norm_addHaar volume h,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, radialFactor]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  dsimp only [h, smul_eq_mul]
  ring

/-- Mean of the Euclidean norm of a standard Gaussian. -/
theorem Chi.meanNorm_eq_Gamma (hd : 0 < d) :
    Chi.meanNorm d = √2 * Real.Gamma (((d:ℝ)+1)/2) / Real.Gamma ((d:ℝ)/2) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have he : (((d-1 : ℕ) : ℝ)+1) = (d:ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  have h₀ := radial_integral (d := d) (fun _ => 1) measurable_const
  simp only [integral_const, probReal_univ, one_smul, mul_one, gaussian_radial_power, he] at h₀
  have h₁ := radial_integral (d := d) (fun r => r) measurable_id
  have hx (r : ℝ) : r^(d-1) * Real.exp (-r^2/2) * r = r^d * Real.exp (-r^2/2) := by
    rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hd]
  simp only [hx, gaussian_radial_power] at h₁
  rw [Chi.meanNorm, h₁, show ((d:ℝ)+1)/2 = (d:ℝ)/2 + 1/2 by ring,
    Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.sqrt_eq_rpow,
    eq_div_iff (Real.Gamma_pos_of_pos (half_pos hd')).ne']
  linear_combination -(√2 * Real.Gamma ((d:ℝ)/2 + 1/2)) * h₀

/-- The spherical-coordinate density constant, in its gamma-ratio form. -/
theorem capDensity_eq_Gamma (hn : 2 ≤ n) :
    capDensity n =
      Real.Gamma ((n:ℝ)/2) / (√π * Real.Gamma (((n:ℝ)-1)/2)) := by
  rw [capDensity, Chi.normalizer, Chi.meanNorm_eq_Gamma (by omega : 0 < n-1),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

/-- Closed cap area obtained by integrating the spherical coordinate density. -/
theorem capArea_eq_Gamma_integral (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    capArea n c = Real.Gamma ((n:ℝ)/2) / (√π * Real.Gamma (((n:ℝ)-1)/2)) *
      ∫ x in c..1, (1 - x^2)^(((n:ℝ)-3)/2) := by
  let f (x : ℝ) := capDensity n * (1 - x^2)^(((n:ℝ)-3)/2)
  have hd (x : ℝ) (hx : x ∈ Ioo c 1) : HasDerivAt (-(capArea n)) (f x) x := by
    simpa [f] using (hasDerivAt_capArea hn (c := x) ⟨hc.1.trans hx.1, hx.2⟩).neg
  have hcont : ContinuousOn (-(capArea n)) (Icc c 1) :=
    (continuous_capArea hn).neg.continuousOn
  have hi : IntervalIntegrable f volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.2.le]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hcont hd fun x hx => ?_
    have h₀ := hc.1.trans hx.1
    exact mul_nonneg (capDensity_pos hn).le (Real.rpow_nonneg (by nlinarith [hx.2]) _)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2.le hcont hd hi
  rw [← capDensity_eq_Gamma hn, ← intervalIntegral.integral_const_mul]
  simpa only [Pi.neg_apply, capArea_one hn, neg_zero, zero_sub, neg_neg] using he.symm

end AWGN
