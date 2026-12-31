import AWGN.ChiMoments
import AWGN.Invariant
import AWGN.InterpolationDerivative
import AWGN.Optimum
import AWGN.Decoder
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exact density of a spherical coordinate

The direction of an isotropic Gaussian is uniform. Splitting off its first
coordinate expresses the cap area as an average of a scalar Gaussian tail.
We differentiate first in the threshold multiplier. Rescaling the remaining
Gaussian coordinates computes the derivative in terms of their mean norm.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Real RealInnerProductSpace Topology

namespace AWGN

variable {n : ℕ}

/-! ## Uniform directions of Gaussian vectors -/

theorem gaussian_ne_zero_ae (n : ℕ) [NeZero n] :
    ∀ᵐ z ∂stdGaussian (Space n), z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  exact nonpos_iff_eq_zero.mp ((Channel.stdGaussian_le_volume n {0}).trans_eq (measure_singleton _))

/-- Radial projection, extended at zero on the first coordinate axis.
Its value there has no effect on the Gaussian law. -/
def radialProjection [NeZero n] (z : Space n) : Direction n := by
  classical
  exact if hz : z ≠ 0 then ⟨‖z‖⁻¹ • z, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩ else axis 0

theorem radialProjection_eq [NeZero n] {z : Space n} (hz : z ≠ 0) :
    (radialProjection z : Space n) = ‖z‖⁻¹ • z := by
  simp [radialProjection, hz]

theorem measurable_radialProjection (n : ℕ) [NeZero n] :
    Measurable (radialProjection (n := n)) := by
  apply measurable_of_measurable_on_compl_singleton 0
  apply Measurable.subtype_mk
  have he : (fun z : {z : Space n | z ≠ 0} ↦ (radialProjection z.1 : Space n)) =
      fun z ↦ ‖z.1‖⁻¹ • z.1 := funext fun z ↦ radialProjection_eq z.2
  change Measurable (fun z : {z : Space n | z ≠ 0} ↦ (radialProjection z.1 : Space n))
  rw [he]
  fun_prop

theorem map_radialProjection_stdGaussian (n : ℕ) [NeZero n] :
    (stdGaussian (Space n)).map radialProjection = uniform n := by
  have hm := measurable_radialProjection n
  haveI := Measure.isProbabilityMeasure_map (μ := stdGaussian (Space n)) hm.aemeasurable
  suffices h : ∀ e : Space n ≃ₗᵢ[ℝ] Space n,
      ((stdGaussian (Space n)).map radialProjection).map (rotate e) =
        (stdGaussian (Space n)).map radialProjection by
    simpa using eq_smul_uniform_of_map_rotate h
  intro e
  have he : rotate e ∘ radialProjection =ᵐ[stdGaussian (Space n)] radialProjection ∘ e := by
    filter_upwards [gaussian_ne_zero_ae n] with z hz
    apply Subtype.ext
    change e (radialProjection z) = (radialProjection (e z) : Space n)
    rw [radialProjection_eq hz, radialProjection_eq (map_ne_zero_iff e e.injective |>.mpr hz),
      e.norm_map, map_smul]
  rw [Measure.map_map (measurable_rotate e) hm, Measure.map_congr he,
    ← Measure.map_map hm e.continuous.measurable, stdGaussian_map e]

/-! ## Splitting off the first coordinate -/

/-- Append a transverse vector after a distinguished first coordinate. -/
def joinAxial (p : ℝ × Space n) : Space (n + 1) :=
  toLp 2 ((0 : Fin (n + 1)).insertNth (α := fun _ ↦ ℝ) p.1 p.2.ofLp)

theorem joinAxial_preserving (n : ℕ) :
    MeasurePreserving joinAxial ((gaussianReal 0 1).prod (stdGaussian (Space n)))
      (stdGaussian (Space (n + 1))) := by
  have h (m : ℕ) : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (stdGaussian (Space m)) :=
    ⟨(PiLp.volume_preserving_toLp (Fin m)).measurable, map_pi_eq_stdGaussian⟩
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) 0).symm
  exact (h (n + 1)).comp (hp.comp ((MeasurePreserving.id _).prod (h n).symm))

theorem joinAxial_norm_sq (t : ℝ) (z : Space n) :
    ‖joinAxial (t, z)‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ 0, EuclideanSpace.norm_sq_eq]
  simp only [joinAxial, ofLp_toLp, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    Real.norm_eq_abs, sq_abs]

theorem joinAxial_zero (t : ℝ) (z : Space n) :
    joinAxial (t, z) 0 = t := by simp [joinAxial]

/-- Spherical-coordinate distribution in terms of independent axial and
transverse Gaussian variables. -/
theorem capArea_succ_eq [NeZero n] (c : ℝ) :
    capArea (n + 1) c = ∫ z : Space n, (gaussianReal 0 1).real
      {t : ℝ | c ≤ t / √(t ^ 2 + ‖z‖ ^ 2)} ∂stdGaussian (Space n) := by
  let v : Direction (n + 1) := axis 0
  let E : Set (ℝ × Space n) := joinAxial ⁻¹' (radialProjection ⁻¹' cap v c)
  have hE : MeasurableSet E := ((isClosed_cap v c).measurableSet.preimage
    (measurable_radialProjection _)).preimage (joinAxial_preserving n).measurable
  have he : capArea (n + 1) c = ((gaussianReal 0 1).prod (stdGaussian (Space n))).real E := by
    rw [← cap_real_eq v, ← map_radialProjection_stdGaussian,
      map_measureReal_apply (measurable_radialProjection _) (isClosed_cap v c).measurableSet,
      ← (joinAxial_preserving n).map_eq, map_measureReal_apply (joinAxial_preserving n).measurable
        ((isClosed_cap v c).measurableSet.preimage (measurable_radialProjection _))]
  rw [he]
  unfold Measure.real
  rw [Measure.prod_apply_symm hE,
    ← integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  refine integral_congr_ae ?_
  filter_upwards [gaussian_ne_zero_ae n] with z hz
  congr 2
  ext t
  have hs : 0 < ‖joinAxial (t, z)‖ ^ 2 := by
    rw [joinAxial_norm_sq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hz) _)
  have hne : joinAxial (t, z) ≠ 0 :=
    fun h ↦ by rw [h, norm_zero, zero_pow (by decide)] at hs; exact lt_irrefl _ hs
  change c ≤ ⟪(radialProjection (joinAxial (t, z)) : Space (n + 1)), (v : Space (n + 1))⟫ ↔ _
  rw [radialProjection_eq hne, real_inner_smul_left, ← div_eq_inv_mul]
  have hi : ⟪joinAxial (t, z), (v : Space (n + 1))⟫ = t := by
    simp [v, axis, EuclideanSpace.inner_single_right, joinAxial_zero]
  change _ ↔ c ≤ t / √(t ^ 2 + ‖z‖ ^ 2)
  rw [hi, ← joinAxial_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem capArea_one (hn : 2 ≤ n) : capArea n 1 = 0 := by
  cases n with
  | zero => omega
  | succ d =>
    haveI : NeZero d := ⟨by omega⟩
    rw [capArea_succ_eq]
    apply integral_eq_zero_of_ae
    filter_upwards [gaussian_ne_zero_ae d] with z hz
    have hlt (t : ℝ) : t / √(t ^ 2 + ‖z‖ ^ 2) < 1 := by
      have hs := pow_pos (norm_pos_iff.mpr hz) 2
      rw [div_lt_one (by positivity)]
      refine (le_abs_self _).trans_lt ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hs)
    simp [not_le.mpr (hlt _)]

/-- At height one the cap shrinks to a null set. -/
theorem continuousAt_capArea_one (hn : 2 ≤ n) : ContinuousAt (capArea n) 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let v : Direction n := axis 0
  let F := fun c : ℝ ↦ (cap v c).indicator (1 : Direction n → ℝ)
  have he (c : ℝ) : (∫ u, F c u ∂uniform n) = capArea n c :=
    (integral_indicator_one (isClosed_cap v c).measurableSet).trans (cap_real_eq v c)
  have ha : ∀ᵐ u ∂uniform n, u ∉ cap v 1 := by
    rw [ae_iff]
    simp only [not_not, setOf_mem_eq]
    exact (measureReal_eq_zero_iff).mp ((cap_real_eq v 1).trans (capArea_one hn))
  have hm (c : ℝ) : AEStronglyMeasurable (F c) (uniform n) :=
    (measurable_one.indicator (isClosed_cap v c).measurableSet).aestronglyMeasurable
  have hb (c : ℝ) : ∀ᵐ u ∂uniform n, ‖F c u‖ ≤ (1 : ℝ) := by
    refine ae_of_all _ fun u ↦ ?_
    by_cases hu : u ∈ cap v c <;> simp [F, hu]
  have ht : ∀ᵐ u ∂uniform n, Tendsto (fun c ↦ F c u) (𝓝 1) (𝓝 (F 1 u)) := by
    filter_upwards [ha] with u hu
    have hlt : ⟪(u : Space n), (v : Space n)⟫ < 1 := lt_of_not_ge hu
    apply tendsto_const_nhds.congr'
    filter_upwards [lt_mem_nhds hlt] with c hc
    have hc' : u ∉ cap v c := not_le.mpr hc
    simp [F, hu, hc']
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const _) ht
  simp only [he] at h
  exact h

/-! ## Threshold multiplier -/

private theorem one_sub_sq_pos {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - c ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr hc.2)]

private theorem threshold_iff {c r : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) (hr : 0 < r) (t : ℝ) :
    c ≤ t / √(t ^ 2 + r ^ 2) ↔ c / √(1 - c ^ 2) * r ≤ t := by
  let g := fun x : ℝ ↦ x / √(x ^ 2 + r ^ 2)
  have hg : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro x
    have hx : 0 < x ^ 2 + r ^ 2 := by positivity
    have hd := (hasDerivAt_id' x).fun_div
      ((((hasDerivAt_id' x).fun_pow 2).add_const (r ^ 2)).sqrt hx.ne')
      (Real.sqrt_pos.mpr hx).ne'
    unfold g
    rw [hd.deriv]
    apply div_pos _ (by positivity)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt hx.le]
  have hs := one_sub_sq_pos hc
  have he : g (c / √(1 - c ^ 2) * r) = c := by
    have ht : √((c / √(1 - c ^ 2) * r) ^ 2 + r ^ 2) = r / √(1 - c ^ 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, div_pow,
        div_pow, Real.sq_sqrt hs.le]
      field_simp
      ring
    unfold g
    rw [ht]
    field_simp
  exact (show c ≤ g t ↔ _ by nth_rw 1 [← he]; exact hg.le_iff_le)

/-- Conditioning on the transverse radius leaves an ordinary Gaussian
upper tail, valid for both signs of the threshold. -/
theorem capArea_eq_integral_tail [NeZero n] {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    capArea (n + 1) c =
      ∫ z : Space n, Gaussian.tail (c / √(1 - c ^ 2) * ‖z‖) ∂stdGaussian (Space n) := by
  rw [capArea_succ_eq]
  refine integral_congr_ae ?_
  filter_upwards [gaussian_ne_zero_ae n] with z hz
  simp_rw [threshold_iff hc (norm_pos_iff.mpr hz)]
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-! ## Differentiation and Gaussian rescaling -/

private theorem hasDerivAt_integral_tail (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ z : Space n, Gaussian.tail (s * ‖z‖) ∂stdGaussian (Space n))
      (∫ z : Space n, -Gaussian.density (t * ‖z‖) * ‖z‖ ∂stdGaussian (Space n)) t := by
  let F := fun s (z : Space n) ↦ Gaussian.tail (s * ‖z‖)
  let F' := fun s (z : Space n) ↦ -Gaussian.density (s * ‖z‖) * ‖z‖
  have hF (s : ℝ) : Continuous (F s) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (Gaussian.hasDerivAt_tail t).continuousAt).comp
      (continuous_const.mul continuous_norm)
  have hF' : Continuous (F' t) := by
    have hd : Continuous Gaussian.density :=
      continuous_iff_continuousAt.mpr fun t ↦ (Gaussian.hasDerivAt_density t).continuousAt
    exact (hd.comp (continuous_const.mul continuous_norm)).neg.mul continuous_norm
  have hi : Integrable (F t) (stdGaussian (Space n)) := by
    refine Integrable.of_bound (hF t).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F t z from Gaussian.tail_nonneg _)]
    exact measureReal_le_one
  have hb : Integrable (fun z ↦ Gaussian.density 0 * ‖z‖) (stdGaussian (Space n)) :=
    IsGaussian.integrable_id.norm.const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := t) univ_mem
    (Eventually.of_forall fun s ↦ (hF s).aestronglyMeasurable) hi hF'.aestronglyMeasurable
    ?_ hb ?_).2
  · refine ae_of_all _ fun z s _ ↦ ?_
    unfold F'
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Gaussian.density_nonneg _), norm_norm]
    exact mul_le_mul_of_nonneg_right (Gaussian.density_le_zero_value _) (norm_nonneg _)
  · refine ae_of_all _ fun z s _ ↦ ?_
    simpa only [Function.comp_def, one_mul, F, F'] using
      (Gaussian.hasDerivAt_tail _).comp s ((hasDerivAt_id' s).mul_const ‖z‖)

/-- Integrate against the standard Gaussian using the Euclidean volume density. -/
theorem integral_stdGaussian_eq (f : Space n → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂stdGaussian (Space n)) =
      ∫ z, (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / 2) * f z := by
  have h := PiLp.volume_preserving_toLp (Fin n)
  have hlaw : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (Channel.density 0) :=
    Channel.density_law (n := n) 0
  have hm : Measurable (Channel.density (0 : Channel.Signal n)) := by
    rw [show Channel.density (0 : Channel.Signal n) = _ from funext (Channel.density_eq _)]
    fun_prop
  have ht : ∀ᵐ y ∂volume, Channel.density (0 : Channel.Signal n) y < ⊤ :=
    ae_of_all _ fun y ↦ by rw [Channel.density_eq]; exact ENNReal.ofReal_lt_top
  rw [← map_pi_eq_stdGaussian, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,
    hlaw, integral_withDensity_eq_integral_toReal_smul hm ht]
  conv_rhs =>
    rw [← h.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Channel.density_eq, sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- The density constant in dimension `n`, expressed by the mean of a
chi variable with `n - 1` degrees of freedom. -/
def capDensity (n : ℕ) : ℝ := Chi.normalizer n

private theorem scaled_density_integral (n : ℕ) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    (∫ z : Space n, -Gaussian.density (c / √(1 - c ^ 2) * ‖z‖) * ‖z‖
        ∂stdGaussian (Space n)) =
      -capDensity (n + 1) * √(1 - c ^ 2) ^ (n + 1) := by
  let r := √(1 - c ^ 2)
  let a := (√(2 * Real.pi))⁻¹
  let g := fun z : Space n ↦ a ^ n * Real.exp (-‖z‖ ^ 2 / 2) * ‖z‖
  have hr : 0 < r := Real.sqrt_pos.mpr (one_sub_sq_pos hc)
  have hr' : r ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (one_sub_sq_pos hc).le
  have hscale : (∫ z, g (r⁻¹ • z)) = r ^ n * Chi.meanNorm n := by
    rw [Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, finrank_euclideanSpace_fin,
      smul_eq_mul, Chi.meanNorm, integral_stdGaussian_eq _ (by fun_prop)]
  have hd : Measurable Gaussian.density :=
    (continuous_iff_continuousAt.mpr fun t ↦ (Gaussian.hasDerivAt_density t).continuousAt).measurable
  rw [integral_stdGaussian_eq (fun z : Space n ↦
    -Gaussian.density (c / √(1 - c ^ 2) * ‖z‖) * ‖z‖) (by fun_prop)]
  calc
    _ = ∫ z, -a * r * g (r⁻¹ • z) := by
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      dsimp only
      rw [Gaussian.density_eq]
      have hn : ‖r⁻¹ • z‖ = ‖z‖ / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_eq_inv_mul]
      have he : -‖r⁻¹ • z‖ ^ 2 / 2 =
          -‖z‖ ^ 2 / 2 + -(c / r * ‖z‖) ^ 2 / 2 := by
        rw [hn, div_pow, mul_pow, div_pow]
        field_simp
        rw [hr']
        ring
      unfold g
      rw [he, Real.exp_add, hn]
      change a ^ n * _ * (-(a * Real.exp (-(c / r * ‖z‖) ^ 2 / 2)) * ‖z‖) = _
      field_simp
    _ = _ := by
      rw [integral_const_mul, hscale, pow_succ]
      simp only [capDensity, Chi.normalizer, Nat.succ_sub_one, r, a, div_eq_mul_inv]
      ring

private theorem hasDerivAt_multiplier {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ x / √(1 - x ^ 2)) (1 / √(1 - c ^ 2) ^ 3) c := by
  have hs := one_sub_sq_pos hc
  have hr := Real.sqrt_pos.mpr hs
  have h := (hasDerivAt_id' c).fun_div ((((hasDerivAt_id' c).fun_pow 2).const_sub 1).sqrt hs.ne')
    hr.ne'
  convert! h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
  field_simp
  rw [Real.sq_sqrt hs.le]
  ring

/-- Exact derivative of the spherical cap area in every dimension `n ≥ 2`. -/
theorem hasDerivAt_capArea (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (capArea n) (-capDensity n * (1 - c ^ 2) ^ (((n : ℝ) - 3) / 2)) c := by
  cases n with
  | zero => omega
  | succ d =>
    haveI : NeZero d := ⟨by omega⟩
    have h := (hasDerivAt_integral_tail d _).comp c (hasDerivAt_multiplier hc)
    rw [scaled_density_integral d hc] at h
    have he : (1 - c ^ 2) ^ (((↑(d + 1) : ℝ) - 3) / 2) =
        √(1 - c ^ 2) ^ (d + 1) / √(1 - c ^ 2) ^ 3 := by
      have hs := one_sub_sq_pos hc
      rw [show ((↑(d + 1) : ℝ) - 3) / 2 = 1 / 2 * ↑(d + 1) - 1 / 2 * (↑(3 : ℕ) : ℝ) by
        norm_num; ring, Real.rpow_sub hs, Real.rpow_mul_natCast hs.le,
        Real.rpow_mul_natCast hs.le, Real.sqrt_eq_rpow]
    rw [he, ← mul_div_assoc, div_eq_mul_one_div]
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    exact capArea_eq_integral_tail hx

end AWGN
