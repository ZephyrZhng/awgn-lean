import AWGN.Comparison
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The two-coordinate density in Gaussian interpolation

The sum and difference of two centered jointly Gaussian coordinates with
equal variances are independent. One may be identically zero. We compute
the smoothed density in those coordinates by two scalar Gaussian integrals.
This avoids requiring a density for the original vector.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Real

namespace AWGN.Gaussian

private theorem density_mul_of_sq {x y u v : ℝ} (h : x^2 + y^2 = u^2 + v^2) :
    density x * density y = density u * density v := by
  simp only [density_eq]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp (-(u^2) / 2)), ← Real.exp_add, ← Real.exp_add]
  congr 2
  linarith

/-- Complete the square in a one-dimensional Gaussian smoothing integral. -/
theorem integral_density_affine (a u : ℝ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (he : d^2 = a^2 + b^2) :
    (∫ x, density ((u - a*x)/b) ∂gaussianReal 0 1) = b / d * density (u/d) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • density ((u - a*x)/b) =
      density ((d/b)*x + -(a*u/(b*d))) * density (u/d) := by
    rw [smul_eq_mul]
    apply density_mul_of_sq
    field_simp
    ring_nf
    grind
  simp_rw [h]
  rw [integral_mul_const, Measure.integral_comp_mul_left
    (fun x => density (x + -(a*u/(b*d)))) (d/b),
    integral_add_right_eq_self density, integral_gaussianPDFReal_eq_one _ one_ne_zero,
    smul_eq_mul, mul_one, inv_div, abs_of_pos (by positivity)]

variable {m : ℕ} {μ : Measure (Fin m → ℝ)}

/-- Smoothing a centered Gaussian functional. This includes variance zero. -/
private theorem smooth_functional [IsGaussian μ] (X : (Fin m → ℝ) →L[ℝ] ℝ)
    (hX : (∫ x, X x ∂μ) = 0) (a u : ℝ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (he : d^2 = a^2 * Var[X; μ] + b^2) :
    (∫ x, density ((u - a * X x)/b) ∂μ) = b / d * density (u/d) := by
  have hs : (gaussianReal 0 1).map (√Var[X; μ] * ·) = μ.map X := by
    rw [IsGaussian.map_eq_gaussianReal, hX, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt (variance_nonneg _ _)).trans
      (Real.coe_toNNReal _ (variance_nonneg _ _)).symm
  have hf : Measurable (fun x : ℝ => density ((u - a*x)/b)) :=
    (measurable_gaussianPDFReal _ _).comp (by fun_prop)
  rw [← integral_map X.continuous.measurable.aemeasurable hf.aestronglyMeasurable,
    ← hs, integral_map (by fun_prop) hf.aestronglyMeasurable]
  simp only [← mul_assoc]
  apply integral_density_affine _ _ hb hd
  rw [mul_pow, Real.sq_sqrt (variance_nonneg _ _), he]

private theorem prod_scaled_density (u v c s : ℝ) (hc : |c| < 1) (hs : 0 < s) :
    (√(2*s) / √(2*(1+c)) * density ((u+v)/√(2*(1+c)))) *
    (√(2*s) / √(2*(1-c)) * density ((u-v)/√(2*(1-c)))) = s * pairDensity u v c := by
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp hc
  have hp : 0 < 1+c := by linarith
  have hm : 0 < 1-c := by linarith
  have he : 1-c^2 = (1+c)*(1-c) := by ring
  rw [pairDensity_eq hc, mul_mul_mul_comm, div_mul_div_comm, Real.mul_self_sqrt (by positivity),
    ← Real.sqrt_mul (by positivity),
    show 2*(1+c)*(2*(1-c)) = 2^2 * (1-c^2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    density_eq, density_eq, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity),
    ← Real.exp_add, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have ha : -((u+v)^2 / (2*(1+c))) / 2 + -((u-v)^2 / (2*(1-c))) / 2 =
      -((u ^ 2 - 2 * c * u * v + v ^ 2) / (2 * (1 - c ^ 2))) := by
    rw [he]
    field_simp
    ring
  rw [ha, he]
  field_simp

private theorem rotate_density (x y u v a s : ℝ) (hs : 0 < s) :
    density ((u-a*x)/√s) * density ((v-a*y)/√s) =
      density ((u+v-a*(x+y))/√(2*s)) * density ((u-v-a*(x-y))/√(2*s)) := by
  apply density_mul_of_sq
  simp only [div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (show 0 ≤ 2*s by positivity)]
  field_simp
  ring

/-- Integrating the two noise derivatives gives the bivariate normal density
with correlation `r * corr μ i j`. The formula also holds when `i = j`. -/
theorem integral_pair_density (hG : IsGaussian μ) (hm : StandardMarginals μ)
    (i j : Fin m) (u v : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ x, density ((u - √r * x i) / √(1-r)) * density ((v - √r * x j) / √(1-r)) ∂μ) =
      (1-r) * pairDensity u v (r * corr μ i j) := by
  let e : Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k
  let X := e i + e j
  let Y := e i - e j
  have h2 (k : Fin m) : MemLp (e k) 2 μ := hm.memLp_two k
  have h0 (k : Fin m) : (∫ x, e k x ∂μ) = 0 := hm.integral_zero k
  have hv (k : Fin m) : Var[e k; μ] = 1 := by
    rw [variance_eq_integral (e k).continuous.aemeasurable, h0]
    simp only [sub_zero]
    exact hm.integral_sq k
  have hc (k l : Fin m) : cov[e k, e l; μ] = corr μ k l := by
    rw [covariance_eq_sub (h2 k) (h2 l), h0, zero_mul, sub_zero]
    rfl
  have hX : (∫ x, X x ∂μ) = 0 := by
    simp only [X, add_apply, integral_add ((h2 i).integrable (by norm_num))
      ((h2 j).integrable (by norm_num)), h0, add_zero]
  have hY : (∫ x, Y x ∂μ) = 0 := by
    simp only [Y, sub_apply, integral_sub ((h2 i).integrable (by norm_num))
      ((h2 j).integrable (by norm_num)), h0, sub_zero]
  have hVX : Var[X; μ] = 1 + 2 * corr μ i j + 1 := by
    change Var[(⇑(e i) + ⇑(e j)); μ] = _
    rw [variance_add (h2 i) (h2 j), hv, hv, hc]
  have hVY : Var[Y; μ] = 1 - 2 * corr μ i j + 1 := by
    change Var[(⇑(e i) - ⇑(e j)); μ] = _
    rw [variance_sub (h2 i) (h2 j), hv, hv, hc]
  have hind : IndepFun X Y μ := by
    apply HasGaussianLaw.indepFun_of_covariance_eq_zero
    · constructor
      change IsGaussian (μ.map (X.prod Y))
      infer_instance
    · change cov[⇑(e i) + ⇑(e j), ⇑(e i) - ⇑(e j); μ] = 0
      rw [covariance_add_left (h2 i) (h2 j) ((h2 i).sub (h2 j)),
        covariance_sub_right (h2 i) (h2 i) (h2 j), covariance_sub_right (h2 j) (h2 i) (h2 j),
        hc, hc, hc, hc, hm.corr_self, hm.corr_self, corr_comm μ j i]
      ring
  have hρ : |r * corr μ i j| < 1 := by
    have he := variance_nonneg Y μ
    rw [hVY] at he
    rw [abs_mul, abs_of_pos hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le
      (abs_le.mpr ⟨hm.neg_one_le_corr i j, by linarith⟩)) hr'
  have hs := sub_pos.mpr hr'
  have hp : 0 < 2 * (1 + r * corr μ i j) := by linarith [(abs_lt.mp hρ).1]
  have hn : 0 < 2 * (1 - r * corr μ i j) := by linarith [(abs_lt.mp hρ).2]
  have hb : 0 < √(2*(1-r)) := by positivity
  let f (z x : ℝ) := density ((z - √r * x)/√(2*(1-r)))
  have hf (z : ℝ) : Measurable (f z) := (measurable_gaussianPDFReal _ _).comp (by fun_prop)
  simp_rw [rotate_density _ _ _ _ _ _ hs]
  refine (hind.integral_comp_mul_comp X.continuous.aemeasurable Y.continuous.aemeasurable
    (hf (u+v)).aestronglyMeasurable (hf (u-v)).aestronglyMeasurable).trans ?_
  have hx := smooth_functional X hX (√r) (u+v) hb (Real.sqrt_pos.mpr hp)
    (by rw [Real.sq_sqrt hp.le, Real.sq_sqrt hr.le, hVX, Real.sq_sqrt (by positivity)]; ring)
  have hy := smooth_functional Y hY (√r) (u-v) hb (Real.sqrt_pos.mpr hn)
    (by rw [Real.sq_sqrt hn.le, Real.sq_sqrt hr.le, hVY, Real.sq_sqrt (by positivity)]; ring)
  exact (congrArg₂ (· * ·) hx hy).trans (prod_scaled_density _ _ _ _ hρ hs)

end AWGN.Gaussian
