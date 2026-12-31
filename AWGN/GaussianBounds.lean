import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Standard Gaussian tail and density bounds

These estimates concern only one- and two-dimensional densities. They do not
assume a Gaussian interpolation formula for an arbitrary covariance matrix.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped Real

namespace AWGN.Gaussian

/-- Standard Gaussian density with respect to Lebesgue measure. -/
abbrev density := gaussianPDFReal 0 1

/-- Upper tail, i.e. the probability that a standard Gaussian exceeds `x`. -/
def tail (x : ℝ) := (gaussianReal 0 1).real (Ioi x)

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x := measureReal_nonneg

theorem tail_eq_integral (x : ℝ) :
    tail x = ∫ t in Ioi x, density t := by
  rw [tail, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg 0 1)

theorem density_eq (x : ℝ) :
    density x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [density, gaussianPDFReal]

theorem density_nonneg (x : ℝ) : 0 ≤ density x := gaussianPDFReal_nonneg _ _ _

theorem hasDerivAt_density (x : ℝ) :
    HasDerivAt density (-x * density x) x := by
  rw [show density = fun t => (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) from funext density_eq]
  convert! (((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 2).exp.const_mul (√(2 * π))⁻¹)
    using 1
  ring

theorem tendsto_density_atTop : Tendsto density atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const
      (by norm_num)
  simpa only [show density = fun t => (√(2 * π))⁻¹ * Real.exp (-t ^ 2 / 2) from funext density_eq,
    Function.comp_def, mul_zero] using
    (Real.tendsto_exp_atBot.comp h).const_mul (√(2 * π))⁻¹

/-- Inverse Mills ratio estimate on the range of thresholds in the comparison
lemma. We integrate the derivative of `-density t / t` over the upper ray. -/
theorem density_le_two_mul_tail {x : ℝ} (hx : 1 ≤ x) :
    density x ≤ 2 * x * tail x := by
  let g (t : ℝ) := -density t / t
  let d (t : ℝ) := density t * (1 + 1 / t ^ 2)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd : ∀ t ∈ Ici x, HasDerivAt g (d t) t := by
    intro t ht
    have ht0 := hx0.trans_le (mem_Ici.mp ht)
    convert! (hasDerivAt_density t).neg.div (hasDerivAt_id' t) ht0.ne' using 1
    dsimp [d]
    field_simp
    ring
  have hd0 : ∀ t ∈ Ioi x, 0 ≤ d t := by
    intro t _
    exact mul_nonneg (density_nonneg _) (by positivity)
  have hg : Tendsto g atTop (𝓝 0) := tendsto_density_atTop.neg.div_atTop tendsto_id
  have hInt := integrableOn_Ioi_deriv_of_nonneg' hd hd0 hg
  have hId := integral_Ioi_of_hasDerivAt_of_nonneg' hd hd0 hg
  rw [tail_eq_integral, mul_comm (2 : ℝ) x, mul_assoc, ← div_le_iff₀' hx0]
  calc
    density x / x = ∫ t in Ioi x, d t := by rw [hId]; simp only [g, zero_sub, neg_div, neg_neg]
    _ ≤ ∫ t in Ioi x, 2 * density t := by
      refine setIntegral_mono_on hInt
        ((integrable_gaussianPDFReal 0 1).const_mul 2).integrableOn measurableSet_Ioi ?_
      intro t ht
      have ht1 := hx.trans (mem_Ioi.mp ht).le
      have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (density_nonneg t)
      linarith [one_div_le_one_div_of_le zero_lt_one ht2]
    _ = _ := by rw [integral_const_mul]

/-- Moving the threshold to the right costs at least the ratio of the two
endpoint densities, by translation of the integration variable. -/
theorem tail_shift (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    tail (x + y) ≤ Real.exp (-x * y - y ^ 2 / 2) * tail x := by
  have hset : (fun t : ℝ => t + y) ⁻¹' Ioi (x + y) = Ioi x := by
    ext t
    simp
  have hemb : MeasurableEmbedding (fun t : ℝ => t + y) :=
    (MeasurableEquiv.addRight y).measurableEmbedding
  rw [tail_eq_integral, tail_eq_integral,
    ← (measurePreserving_add_right volume y).setIntegral_preimage_emb hemb density, hset,
    ← integral_const_mul]
  apply setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).comp_add_right y).integrableOn
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn measurableSet_Ioi
  intro t ht
  calc
    density (t + y) = Real.exp (-t * y - y ^ 2 / 2) * density t := by
      rw [density_eq, density_eq, mul_left_comm, ← Real.exp_add]
      ring_nf
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (density_nonneg _)
      exact Real.exp_le_exp.mpr
        (sub_le_sub (mul_le_mul_of_nonneg_right (neg_le_neg (mem_Ioi.mp ht).le) hy) le_rfl)

/-- The tail estimate for the average of two standard Gaussian copies
with correlation `1 - δ`. -/
theorem tail_two_copies {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    tail (x / √(1 - δ / 2)) ≤ Real.exp (-δ * x ^ 2 / 4) * tail x := by
  let a := 1 - δ / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  have hax : x ≤ x / √a :=
    (le_div_iff₀ (Real.sqrt_pos.mpr ha)).2
      (mul_le_of_le_one_right hx (Real.sqrt_le_one.mpr ha'))
  have hratio : 1 + δ / 2 ≤ 1 / a := by
    rw [le_div_iff₀ ha]
    dsimp [a]
    nlinarith [sq_nonneg δ]
  have hsquare : x ^ 2 * (1 + δ / 2) ≤ (x / √a) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, div_eq_mul_one_div (x ^ 2) a]
    exact mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  have ht := tail_shift x (sub_nonneg.mpr hax)
  rw [add_sub_cancel] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (tail_nonneg _))
  exact Real.exp_le_exp.mpr (by linarith)

/-- Bivariate standard normal density with correlation `ρ`, written relative to
the product density. Only the nonsingular range `|ρ| < 1` is used. -/
def pairDensity (x y ρ : ℝ) : ℝ :=
  density x * density y / √(1 - ρ ^ 2) *
    Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))

/-- Check the factorization against the explicit quadratic-form formula. -/
theorem pairDensity_eq {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    pairDensity x y ρ =
      (2 * π * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := by
  have hsq : 0 < 1 - ρ ^ 2 := by
    have h := pow_lt_one₀ (abs_nonneg ρ) hρ (by decide : 2 ≠ 0)
    rw [sq_abs] at h
    linarith
  have hden : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  unfold pairDensity
  rw [density_eq, density_eq, mul_mul_mul_comm, hden, ← Real.exp_add,
    div_eq_mul_inv, mul_right_comm _ (Real.exp _), ← mul_inv, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Uniform bound on the unfavorable boundary term in the Gaussian
interpolation argument. `ρ` may be `-1`, but the interpolation time must
be strictly below one. -/
theorem neg_corr_pairDensity_le {x y r ρ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hr : 1 / 2 ≤ r) (hr' : r < 1) (hρ : -1 ≤ ρ) (hρ' : ρ < 0) :
    |ρ| * pairDensity x y (r * ρ) ≤
      (8 / Real.exp 1) * (tail x * tail y) := by
  let b := r * |ρ|
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hb0 : 0 ≤ b := mul_nonneg hr0.le (abs_nonneg _)
  have hb1 : b < 1 := by
    apply lt_of_le_of_lt _ hr'
    exact mul_le_of_le_one_right hr0.le (by rw [abs_of_neg hρ']; linarith)
  let a := 1 - b ^ 2
  have ha : 0 < a := sub_pos.mpr (pow_lt_one₀ hb0 hb1 (by decide))
  have ha1 : √a ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  let w := b * x * y / a
  have hw : 0 ≤ w := by unfold w; positivity
  have he :
      Real.exp (-(((-b) ^ 2 * (x ^ 2 + y ^ 2) - 2 * (-b) * x * y) /
          (2 * (1 - (-b) ^ 2)))) ≤ Real.exp (-w) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, neg_sq]
    change b * x * y / a ≤ _ / (2 * a)
    rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg b)
      (add_nonneg (sq_nonneg x) (sq_nonneg y))) ha.le]
  have he' : w * Real.exp (-w) ≤ 1 / Real.exp 1 := by
    rw [one_div, ← Real.exp_neg]
    exact Real.mul_exp_neg_le_exp_neg_one _
  have hcoef : 4 / r * √a * (w * Real.exp (-w)) ≤ 8 / Real.exp 1 := by
    calc
      _ ≤ 8 * 1 * (1 / Real.exp 1) := by
        have hr4 : 4 / r ≤ 8 := (div_le_iff₀ hr0).mpr (by linarith)
        gcongr
      _ = _ := by ring
  have htx := tail_nonneg x
  have hty := tail_nonneg y
  have hfactor : density x * density y ≤ (2 * x * tail x) * (2 * y * tail y) :=
    mul_le_mul (density_le_two_mul_tail hx) (density_le_two_mul_tail hy)
      (density_nonneg _) (by positivity)
  have hb : r * ρ = -b := by simp [b, abs_of_neg hρ']
  rw [hb, pairDensity]
  calc
    _ ≤ |ρ| * ((2 * x * tail x * (2 * y * tail y) / √(1 - (-b) ^ 2)) * Real.exp (-w)) := by
      gcongr
    _ = 4 / r * √a * (w * Real.exp (-w)) * (tail x * tail y) := by
      rw [neg_sq]
      change |ρ| * (_ / √a * _) = _
      have ha0 := Real.sqrt_pos.mpr ha
      unfold w
      field_simp
      rw [Real.sq_sqrt ha.le]
      unfold b
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (mul_nonneg htx hty)

end AWGN.Gaussian
