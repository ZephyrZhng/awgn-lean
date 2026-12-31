import AWGN.Noise
import AWGN.Smoothing
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Reduction of Gaussian comparison to a derivative bound

The law of the original vector may be singular. We construct the interpolated
rectangle probabilities on a product space, adding independent standard
normals. Only the derivative bound on the half-open interval needs a joint
Gaussian hypothesis. The continuity argument at the right endpoint uses just
the one-dimensional marginals.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Topology
open scoped Real

namespace AWGN.Gaussian

variable {m : ℕ} {μ : Measure (Fin m → ℝ)}

/-- Each coordinate of the vector under `μ` is a standard normal. -/
def StandardMarginals (μ : Measure (Fin m → ℝ)) : Prop :=
  ∀ i, μ.map (fun x => x i) = gaussianReal 0 1

/-- Independent standard normal noise, one copy per coordinate. -/
abbrev noiseLaw (m : ℕ) := Measure.pi (fun _ : Fin m => gaussianReal 0 1)

/-- The event defining the interpolation, with signal and noise kept separate. -/
def rectangle (u : Fin m → ℝ) (r : ℝ) : Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
  {xz | ∀ i, √r * xz.1 i + √(1 - r) * xz.2 i ≤ u i}

theorem measurableSet_rectangle (u : Fin m → ℝ) (r : ℝ) : MeasurableSet (rectangle u r) := by
  rw [rectangle, setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

/-- The rectangle probability `F(r)` under independent perturbation. -/
def interpolate (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ) (r : ℝ) : ℝ :=
  (μ.prod (noiseLaw m)).real (rectangle u r)

theorem interpolate_one (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ) :
    interpolate μ u 1 = μ.real {x | ∀ i, x i ≤ u i} := by
  have hset : rectangle u 1 = {x | ∀ i, x i ≤ u i} ×ˢ (univ : Set (Fin m → ℝ)) := by
    ext xz
    simp [rectangle]
  rw [interpolate, hset, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  rfl

/-- Continuity at full signal holds also for a singular joint distribution. -/
theorem continuousAt_interpolate_one [IsProbabilityMeasure μ] (hm : StandardMarginals μ)
    (u : Fin m → ℝ) : ContinuousAt (interpolate μ u) 1 := by
  have havoid : ∀ᵐ x ∂μ, ∀ i, x i ≠ u i := by
    rw [ae_all_iff]
    intro i
    haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    apply ae_of_ae_map (f := fun x : Fin m → ℝ => x i)
      (measurable_pi_apply i).aemeasurable (p := fun t => t ≠ u i)
    rw [hm i]
    exact Measure.ae_ne _ _
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (f := fun r => (μ.prod (noiseLaw m)) (rectangle u r))
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ (measurableSet_rectangle u 1)
    (measurableSet_rectangle u)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae havoid] with xz hx
  have hstable : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i,
      √r * xz.1 i + √(1 - r) * xz.2 i ≤ u i ↔ xz.1 i ≤ u i := by
    rw [eventually_all]
    intro i
    have hc : Tendsto (fun r : ℝ => √r * xz.1 i + √(1 - r) * xz.2 i) (𝓝 1) (𝓝 (xz.1 i)) := by
      simpa using (show Continuous (fun r : ℝ => √r * xz.1 i + √(1 - r) * xz.2 i) by
        fun_prop).tendsto 1
    rcases lt_or_gt_of_ne (hx i) with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with r hr
      exact iff_of_true (le_of_lt hr) h.le
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with r hr
      exact iff_of_false (not_le.mpr hr) (not_le.mpr h)
  filter_upwards [hstable] with r hr
  simpa [rectangle] using forall_congr' hr

/-- Cross moments are correlations because each marginal has mean zero
and variance one. -/
def corr (μ : Measure (Fin m → ℝ)) (i j : Fin m) : ℝ := ∫ x, x i * x j ∂μ

theorem StandardMarginals.integral (hm : StandardMarginals μ) (i : Fin m)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (x i) ∂μ) = ∫ t, f t ∂gaussianReal 0 1 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable, hm i]

theorem StandardMarginals.memLp_two (hm : StandardMarginals μ) (i : Fin m) :
    MemLp (fun x => x i) 2 μ := by
  have hid : MemLp id 2 (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal 2
  exact hid.comp_measurePreserving (show MeasurePreserving (fun x => x i) μ
    (gaussianReal 0 1) from ⟨measurable_pi_apply i, hm i⟩)

theorem StandardMarginals.integral_zero (hm : StandardMarginals μ) (i : Fin m) :
    (∫ x, x i ∂μ) = 0 :=
  (hm.integral i measurable_id').trans integral_id_gaussianReal

theorem StandardMarginals.integral_sq (hm : StandardMarginals μ) (i : Fin m) :
    (∫ x, x i ^ 2 ∂μ) = 1 := by
  rw [hm.integral i (show Measurable (fun t : ℝ => t ^ 2) by fun_prop)]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem StandardMarginals.corr_self (hm : StandardMarginals μ) (i : Fin m) :
    corr μ i i = 1 := by
  simpa only [corr, sq] using hm.integral_sq i

theorem corr_comm (μ : Measure (Fin m → ℝ)) (i j : Fin m) : corr μ i j = corr μ j i := by
  simp only [corr, mul_comm]

theorem StandardMarginals.neg_one_le_corr (hm : StandardMarginals μ) (i j : Fin m) :
    -1 ≤ corr μ i j := by
  have hmul : Integrable (fun x => x i * x j) μ := (hm.memLp_two i).integrable_mul (hm.memLp_two j)
  have h := integral_mono hmul.neg
    (((hm.memLp_two i).integrable_sq.add (hm.memLp_two j).integrable_sq).div_const 2)
    (show ∀ x : Fin m → ℝ, -(x i * x j) ≤ (x i ^ 2 + x j ^ 2) / 2 from
      fun x => by nlinarith [sq_nonneg (x i + x j)])
  simp only [Pi.neg_apply, Pi.add_apply, integral_neg, integral_div, integral_add
    (hm.memLp_two i).integrable_sq (hm.memLp_two j).integrable_sq, hm.integral_sq] at h
  unfold corr
  linarith

/-- Conditioning on the signal turns the remaining rectangle measure into
a product of one-dimensional noise probabilities. -/
theorem interpolate_one_sub (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    interpolate μ u (1 - δ) = ∫ x, ∏ i, (1 - conditionalTail δ (u i) (x i)) ∂μ := by
  have hs := measurableSet_rectangle u (1 - δ)
  rw [interpolate, Measure.real, Measure.prod_apply hs,
    ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with x
  have hsection : Prod.mk x ⁻¹' rectangle u (1 - δ) =
      univ.pi (fun i => (Ioi ((u i - √(1 - δ) * x i) / √δ))ᶜ) := by
    ext z
    simp only [mem_preimage, rectangle, mem_setOf_eq, mem_univ_pi, sub_sub_cancel, mem_compl_iff,
      mem_Ioi, not_lt, le_div_iff₀' (Real.sqrt_pos.mpr hδ), le_sub_iff_add_le']
  rw [hsection, noiseLaw, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun _ _ => probReal_compl_eq_one_sub measurableSet_Ioi

/-- Lower bound after smoothing. The marginal assumption alone suffices
for this step, even if the joint law is non-Gaussian. -/
theorem smoothed_bound [IsProbabilityMeasure μ] (hm : StandardMarginals μ)
    (u : Fin m → ℝ) {a δ : ℝ} (ha : 0 ≤ a) (hu : ∀ i, a ≤ u i)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    Real.exp (-(∑ i, tail (u i))) - Real.exp (-δ * a ^ 2 / 4) * (∑ i, tail (u i)) / 2 ≤
      interpolate μ u (1 - δ) := by
  let q := fun i (x : Fin m → ℝ) => conditionalTail δ (u i) (x i)
  have hq (i : Fin m) : Measurable (q i) :=
    (measurable_conditionalTail δ (u i)).comp (measurable_pi_apply i)
  have hp (x : Fin m → ℝ) (i : Fin m) : q i x ∈ Icc (0 : ℝ) 1 :=
    ⟨tail_nonneg _, measureReal_le_one⟩
  have hm₁ (i : Fin m) : (∫ x, q i x ∂μ) = tail (u i) :=
    (hm.integral i (measurable_conditionalTail δ (u i))).trans (mean_conditionalTail hδ hδ' _)
  have hm₂ (i : Fin m) :
      (∫ x, q i x ^ 2 ∂μ) ≤ Real.exp (-δ * a ^ 2 / 4) * tail (u i) := by
    unfold q
    rw [hm.integral i ((measurable_conditionalTail δ (u i)).pow_const 2)]
    apply (second_moment_conditionalTail hδ hδ' _).trans
    apply (tail_two_copies (ha.trans (hu i)) hδ.le hδ').trans
    apply mul_le_mul_of_nonneg_right _ (tail_nonneg _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ ha (hu i) _) (neg_nonpos.mpr hδ.le)) (by norm_num)
  rw [interpolate_one_sub μ u hδ]
  apply le_trans _ (smoothing (μ := μ) Finset.univ q (fun i _ => hq i)
    (Eventually.of_forall fun x i _ => hp x i))
  simp_rw [hm₁]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hm₂ i

/-- Contribution of a single negatively correlated pair to the derivative
bound. The ordering selects each unordered pair exactly once. -/
def negPair (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ) (r : ℝ) (i j : Fin m) : ℝ :=
  if i < j ∧ corr μ i j < 0 then
    |corr μ i j| * pairDensity (u i) (u j) (r * corr μ i j)
  else 0

/-- Sum over ordered pairs after symmetrizing. This is where the constant
`8 / e` in the pointwise inequality becomes `4 / e`. -/
theorem sum_negPair_le (hm : StandardMarginals μ) {u : Fin m → ℝ} (hu : ∀ i, 1 ≤ u i)
    {r : ℝ} (hr : 1 / 2 ≤ r) (hr' : r < 1) :
    (∑ i, ∑ j, negPair μ u r i j) ≤ (4 / Real.exp 1) * (∑ i, tail (u i)) ^ 2 := by
  have hpair (i j : Fin m) : negPair μ u r i j + negPair μ u r j i ≤
      (8 / Real.exp 1) * (tail (u i) * tail (u j)) := by
    unfold negPair
    by_cases h : i < j ∧ corr μ i j < 0
    · rw [if_pos h, if_neg (fun h' => h.1.not_gt h'.1), add_zero]
      exact neg_corr_pairDensity_le (hu i) (hu j) hr hr' (hm.neg_one_le_corr i j) h.2
    rw [if_neg h, zero_add]
    by_cases h' : j < i ∧ corr μ j i < 0
    · rw [if_pos h', mul_comm (tail (u i))]
      exact neg_corr_pairDensity_le (hu j) (hu i) hr hr' (hm.neg_one_le_corr j i) h'.2
    rw [if_neg h']
    exact mul_nonneg (by positivity) (mul_nonneg (tail_nonneg _) (tail_nonneg _))
  have hsum : (∑ i, ∑ j, (negPair μ u r i j + negPair μ u r j i)) ≤
      (8 / Real.exp 1) * (∑ i, tail (u i)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
  simp_rw [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => negPair μ u r j i)] at hsum
  rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_div_assoc] at hsum
  linarith only [hsum]

/-- The derivative inequality on the portion of the domain used below.
It is proved by Gaussian integration by parts in `AWGN.Interpolation`. -/
def Interpolation : Prop :=
  ∀ {m : ℕ} (μ : Measure (Fin m → ℝ)), IsGaussian μ → StandardMarginals μ →
    ∀ u : Fin m → ℝ, (∀ i, 1 ≤ u i) →
    ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      DifferentiableAt ℝ (interpolate μ u) r ∧
        -(∑ i, ∑ j, negPair μ u r i j) ≤ deriv (interpolate μ u) r

/-- The Gaussian comparison lemma with arbitrary thresholds and no
nonsingularity requirement. -/
def Comparison : Prop :=
  ∀ {m : ℕ} (μ : Measure (Fin m → ℝ)), IsGaussian μ → StandardMarginals μ →
    ∀ (u : Fin m → ℝ) (a δ : ℝ), 1 ≤ a → (∀ i, a ≤ u i) → 0 < δ → δ ≤ 1 / 2 →
      let S := ∑ i, tail (u i)
      Real.exp (-S) - (1 / 2) * Real.exp (-δ * a ^ 2 / 4) * S - (4 / Real.exp 1) * δ * S ^ 2 ≤
        μ.real {x | ∀ i, x i ≤ u i}

/-- Given the derivative estimate, the mean value theorem and continuity at
one transfer the smoothed lower bound to the original vector. -/
theorem comparison_of_interpolation (hi : Interpolation) : Comparison := by
  intro m μ hG hm u a δ ha hu hδ hδ'
  have hu₁ (i : Fin m) := ha.trans (hu i)
  have hf := hi μ hG hm u hu₁
  have hc : ContinuousOn (interpolate μ u) (Icc (1 - δ) 1) := by
    intro r hr
    rcases hr.2.eq_or_lt with heq | hlt
    · subst r
      exact (continuousAt_interpolate_one hm u).continuousWithinAt
    exact (hf r (by linarith [hr.1]) hlt).1.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hderiv⟩ := exists_hasDerivAt_eq_slope (interpolate μ u)
    (deriv (interpolate μ u)) (show 1 - δ < 1 by linarith) hc
    (fun r hr => (hf r (by linarith [hr.1]) hr.2).1.hasDerivAt)
  have hr₁ : 1 / 2 ≤ r := by linarith [hr.1]
  have hder := (neg_le_neg (sum_negPair_le hm hu₁ hr₁ hr.2)).trans (hf r hr₁ hr.2).2
  rw [hderiv, sub_sub_cancel, interpolate_one] at hder
  have hs := smoothed_bound hm u (by linarith : 0 ≤ a) hu hδ hδ'
  dsimp only
  linarith only [hs, (le_div_iff₀ hδ).mp hder]

end AWGN.Gaussian
