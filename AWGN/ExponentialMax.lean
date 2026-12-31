import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Maximum of independent standard exponentials

The maximum of `m = M - 1` exponentials gives the random code smoothing
kernel. Its mean is exactly the harmonic number `Hₘ`.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set Filter Topology

namespace AWGN.ExponentialMax

private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

def maximum (m : ℕ) [NeZero m] (x : Fin m → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

theorem measurable_maximum (m : ℕ) [NeZero m] : Measurable (maximum m) := by
  apply measurable_of_Iic
  intro x
  have h : maximum m ⁻¹' Iic x = {y | ∀ i, y i ≤ x} := by
    ext y
    simp [maximum, Finset.sup'_le_iff]
  rw [h, setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

/-- Distribution of the maximum under the independent product law. -/
def law (m : ℕ) [NeZero m] : Measure ℝ :=
  (Measure.pi (fun _ : Fin m => expMeasure 1)).map (maximum m)

instance (m : ℕ) [NeZero m] : IsProbabilityMeasure (law m) :=
  Measure.isProbabilityMeasure_map (measurable_maximum m).aemeasurable

theorem cdf (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 ≤ x) :
    (law m).real (Iic x) = (1 - Real.exp (-x)) ^ m := by
  have h : maximum m ⁻¹' Iic x = univ.pi (fun _ => Iic x) := by
    ext y
    simp [maximum, Finset.sup'_le_iff]
    rfl
  rw [law, map_measureReal_apply (measurable_maximum m) measurableSet_Iic, h,
    Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have hc := cdf_expMeasure_eq zero_lt_one x
  rw [cdf_eq_real, Measure.real, if_pos hx, one_mul] at hc
  simp [hc]

theorem cdf_lt (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 ≤ x) :
    (law m).real (Iio x) = (1 - Real.exp (-x)) ^ m := by
  have h : maximum m ⁻¹' Iio x = univ.pi (fun _ => Iio x) := by
    ext y
    simp [maximum, Finset.sup'_lt_iff]
  have hn : expMeasure 1 {x} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
  rw [law, map_measureReal_apply (measurable_maximum m) measurableSet_Iio, h,
    Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have hc := cdf_expMeasure_eq zero_lt_one x
  rw [cdf_eq_real, Measure.real, if_pos hx, one_mul] at hc
  simp [measure_congr (Iio_ae_eq_Iic' hn), hc]

/-- Integrating one additional power adds precisely the next harmonic term. -/
theorem tail_integral (m : ℕ) :
    IntegrableOn (fun x => 1 - (1 - Real.exp (-x)) ^ m) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), 1 - (1 - Real.exp (-x)) ^ m) = (harmonic m : ℝ) := by
  induction m with
  | zero => simp [harmonic_zero]
  | succ m ih =>
    let f := fun x : ℝ => (1 - Real.exp (-x)) ^ (m + 1) / ((m : ℝ) + 1)
    let g := fun x : ℝ => (1 - Real.exp (-x)) ^ m * Real.exp (-x)
    have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) : HasDerivAt f (g x) x := by
      unfold f g
      convert! (((((hasDerivAt_id' x).neg.exp).const_sub 1).fun_pow (m + 1)).div_const
        ((m : ℝ) + 1)) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.neg_apply]
      field_simp
    have hg (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ g x :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))) _)
        (Real.exp_nonneg _)
    have ht : Tendsto f atTop (𝓝 (1 / ((m : ℝ) + 1))) := by
      simpa [f] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
        Real.tendsto_exp_neg_atTop_nhds_zero).pow (m + 1)).div_const ((m : ℝ) + 1)
    have hi := integrableOn_Ioi_deriv_of_nonneg' hd hg ht
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd hg ht
    have heq : (fun x : ℝ => 1 - (1 - Real.exp (-x)) ^ (m + 1)) =
        fun x => (1 - (1 - Real.exp (-x)) ^ m) + g x := by
      ext x
      unfold g
      rw [pow_succ]
      ring
    rw [heq, integral_add ih.1 hi, ih.2, h, harmonic_succ]
    exact ⟨ih.1.add hi, by simp [f, one_div]⟩

theorem tail_integral_sum (m : ℕ) :
    (∫ x in Ioi (0 : ℝ), 1 - (1 - Real.exp (-x)) ^ m) =
      ∑ j ∈ Finset.range m, (1 : ℝ) / (j + 1) := by
  rw [(tail_integral m).2]
  simp [harmonic, one_div]

/-- The remainder after centering at `log M + γ` is bounded by `1 / M`,
including the case of no competing codeword. -/
theorem harmonic_error (m : ℕ) :
    |(harmonic m : ℝ) - (Real.log (m + 1) + Real.eulerMascheroniConstant)| ≤
      1 / (m + 1 : ℝ) := by
  have h₁ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have h₂ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (m + 1)
  unfold Real.eulerMascheroniSeq at h₁
  simp [Real.eulerMascheroniSeq', harmonic_succ, ← one_div] at h₂
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem nonneg_ae (m : ℕ) [NeZero m] : 0 ≤ᵐ[law m] (fun x : ℝ => x) := by
  have h : (law m) (Iio 0) = 0 := by
    rw [← measureReal_eq_zero_iff, cdf_lt m le_rfl]
    simp [NeZero.ne m]
  rw [EventuallyLE, ae_iff]
  simpa using! h

theorem survival (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 ≤ x) :
    (law m).real {y | x < y} = 1 - (1 - Real.exp (-x)) ^ m := by
  rw [← cdf m hx, ← probReal_compl_eq_one_sub measurableSet_Iic]
  simp [Ioi]

/-- The maximum is integrable and has mean `Hₘ`. -/
theorem mean (m : ℕ) [NeZero m] :
    Integrable (fun x : ℝ => x) (law m) ∧ (∫ x, x ∂law m) = (harmonic m : ℝ) := by
  have heq : (fun x => (law m).real {y | x < y}) =ᵐ[volume.restrict (Ioi 0)]
      fun x => 1 - (1 - Real.exp (-x)) ^ m := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact survival m (le_of_lt hx)
  have hi : Integrable (fun x : ℝ => x) (law m) := by
    refine ⟨measurable_id'.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (nonneg_ae m),
      lintegral_eq_lintegral_meas_lt _ (nonneg_ae m) measurable_id'.aemeasurable]
    have ht := (tail_integral m).1.congr heq.symm
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun _ => measureReal_nonneg))).mp ht.hasFiniteIntegral
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hfin
  refine ⟨hi, ?_⟩
  rw [hi.integral_eq_integral_meas_lt (nonneg_ae m), integral_congr_ae heq]
  exact (tail_integral m).2

theorem mean_error (m : ℕ) [NeZero m] :
    |(∫ x, x ∂law m) - (Real.log (m + 1) + Real.eulerMascheroniConstant)| ≤
      1 / (m + 1 : ℝ) := by
  rw [(mean m).2]
  exact harmonic_error m

end AWGN.ExponentialMax
