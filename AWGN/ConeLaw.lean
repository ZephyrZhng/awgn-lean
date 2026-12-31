import AWGN.ConeTransfer
import AWGN.CapQuantile
import AWGN.Competition

/-!
# Distribution of the received direction's cap area

For a transmitted signal along the pole, the probability of beating it with
one uniform competitor is the area of a cap at the received cosine. Its law
is the uniform area rank tilted by the likelihood ratio of the output
direction. Integrating the resulting density gives the angular CDF.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Real RealInnerProductSpace

namespace AWGN.Cone

open AWGN.Competition AWGN.Scalar

variable {n : ℕ} {P : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

private theorem measurable_area (n : ℕ) (P : ℝ) :
    Measurable (fun z : Space n => capArea n (cosine P z)) := by
  apply (capArea_antitone n).measurable.comp
  have ha := measurable_axial (n := n)
  have hr := measurable_residual (n := n)
  unfold cosine
  fun_prop

theorem continuousOn_area_density (hn : 2 ≤ n) (P : ℝ) :
    ContinuousOn (fun q => weight n P (capQuantile n q)) (Icc (0 : ℝ) 1) :=
  (continuous_weight n P).comp_continuousOn (continuousOn_capQuantile hn)

private theorem cosine_projection [NeZero n] (P : ℝ) {z : Space n} (hz : 0 < residual z) :
    cosine P z =
      ⟪(radialProjection (z + √(n * P) • (pole n : Space n)) : Space n), (pole n : Space n)⟫ := by
  have h : 0 < ‖received P z‖ := by rw [received_norm]; positivity
  rw [add_comm z, ← received, radialProjection_eq (norm_pos_iff.mp h), real_inner_smul_left,
    ← div_eq_inv_mul, received_norm, received_inner]
  rfl

/-- Evaluate the probability of any measurable set of cap areas by the
directional likelihood ratio and the uniform area-rank transformation. -/
theorem area_probability (hn : 2 ≤ n) [NeZero n] (hP : 0 < P) {S : Set ℝ}
    (hS : MeasurableSet S) :
    (γ[n]).real {z | capArea n (cosine P z) ∈ S} =
      ∫ q in Icc (0 : ℝ) 1, S.indicator (fun t => weight n P (capQuantile n t)) q := by
  let R := fun u : Direction n => capArea n ⟪(u : Space n), (pole n : Space n)⟫
  let D := fun q => weight n P (capQuantile n q)
  have hm : Measurable R :=
    ((continuous_capArea hn).comp (continuous_subtype_val.inner continuous_const)).measurable
  have hmap : (uniform n).map R = volume.restrict (Icc (0 : ℝ) 1) :=
    map_capArea_inner hn (pole n)
  have hi : AEStronglyMeasurable (S.indicator D) ((uniform n).map R) := by
    rw [hmap]
    exact ((continuousOn_area_density hn P).aestronglyMeasurable measurableSet_Icc).indicator hS
  refine (measureReal_congr ?_).trans ((output_direction hP (pole n)
    (hS.preimage hm)).trans ?_)
  · filter_upwards [residual_pos_ae hn] with z hz
    change (capArea n (cosine P z) ∈ S) =
      (R (radialProjection (z + √(n * P) • (pole n : Space n))) ∈ S)
    rw [cosine_projection P hz]
  rw [← integral_indicator (hS.preimage hm), ← hmap, integral_map hm.aemeasurable hi]
  apply integral_congr_ae
  filter_upwards with u
  have hR : capQuantile n (R u) = ⟪(u : Space n), (pole n : Space n)⟫ :=
    capQuantile_capArea hn (inner_direction_mem u (pole n))
  simp only [Set.indicator, mem_preimage, D, hR]
  rfl

/-- The cap-area pushforward has Lebesgue density `w(pₙ⁻¹(q))` on `[0,1]`. -/
theorem map_area (hn : 2 ≤ n) [NeZero n] (hP : 0 < P) :
    (γ[n]).map (fun z => capArea n (cosine P z)) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun q => ENNReal.ofReal (weight n P (capQuantile n q))) := by
  ext S hS
  have hi : IntegrableOn (fun q => weight n P (capQuantile n q)) (Icc (0 : ℝ) 1) :=
    (continuousOn_area_density hn P).integrableOn_Icc
  rw [Measure.map_apply (measurable_area n P) hS, ← ofReal_measureReal]
  change ENNReal.ofReal ((γ[n]).real {z | capArea n (cosine P z) ∈ S}) = _
  rw [area_probability hn hP hS, withDensity_apply _ hS, integral_indicator hS]
  exact ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall fun _ => (weight_pos _ _ _).le)

/-- Integration against the law of the cap area, for bounded measurable
test functions. -/
theorem integral_area (hn : 2 ≤ n) [NeZero n] (hP : 0 < P) {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ q ∈ Icc (0 : ℝ) 1, |f q| ≤ 1) :
    (∫ z : Space n, f (capArea n (cosine P z)) ∂γ[n]) =
      ∫ q in Icc (0 : ℝ) 1, f q * weight n P (capQuantile n q) := by
  have hm := measurable_area n P
  let μ := (γ[n]).map (fun z => capArea n (cosine P z))
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hi : Integrable f μ := by
    refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
    unfold μ
    rw [ae_map_iff hm.aemeasurable (measurableSet_le hf.norm measurable_const)]
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact hb _ (capArea_mem n _)
  have hw := (continuousOn_area_density hn P).aestronglyMeasurable
    (μ := volume) measurableSet_Icc
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, map_area hn hP,
    integral_withDensity_eq_integral_toReal_smul₀ hw.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun q => by
    dsimp only
    rw [ENNReal.toReal_ofReal (weight_pos _ _ _).le, smul_eq_mul, mul_comm])

/-- Express the CDF of the negative log area via the area density. The
area rank is positive almost surely, and a single endpoint has Lebesgue
measure zero. -/
theorem angularCDF_log_div (hn : 2 ≤ n) [NeZero n] (hP : 0 < P)
    {M t : ℝ} (hM : 0 < M) (ht : t ∈ Ioc (0 : ℝ) M) :
    angularCDF n P (Real.log (M / t)) =
      1 - ∫ q in Icc (0 : ℝ) (t / M), weight n P (capQuantile n q) := by
  have hq : 0 < t / M := div_pos ht.1 hM
  have hq' : t / M ≤ 1 := (div_le_one hM).mpr ht.2
  have he : {z : Space n | angular P z ≤ Real.log (M / t)} =ᵐ[γ[n]]
      {z | capArea n (cosine P z) ∈ Iio (t / M)}ᶜ := by
    filter_upwards [residual_pos_ae hn] with z hz
    have hc : cosine P z < 1 := by
      unfold cosine
      rw [div_lt_one (by positivity)]
      apply (le_abs_self _).trans_lt
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hz)
    have ha := capArea_pos (by omega : 0 < n) hc
    change (-Real.log (capArea n (cosine P z)) ≤ Real.log (M / t)) =
      (¬capArea n (cosine P z) < t / M)
    rw [← inv_div t M, Real.log_inv, neg_le_neg_iff, Real.log_le_log_iff hq ha, not_lt]
  have hset : MeasurableSet {z : Space n | capArea n (cosine P z) ∈ Iio (t / M)} :=
    measurableSet_Iio.preimage (measurable_area n P)
  have hinter : Icc (0 : ℝ) 1 ∩ Iio (t / M) = Ico 0 (t / M) := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hq'⟩, h.2⟩⟩
  rw [angularCDF, measureReal_congr he]
  change (γ[n]).real ({z : Space n | capArea n (cosine P z) ∈ Iio (t / M)}ᶜ) = _
  rw [probReal_compl_eq_one_sub hset,
    area_probability hn hP measurableSet_Iio, setIntegral_indicator measurableSet_Iio,
    hinter, setIntegral_congr_set Ico_ae_eq_Icc]

end AWGN.Cone
