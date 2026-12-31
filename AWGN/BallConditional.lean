import AWGN.ChiInterpolation
import AWGN.GaussianAverages
import AWGN.StudentSmooth

/-!
# Conditional truncation at a moving Gaussian threshold

After removing the small perturbation in the information density, condition
on the transverse Gaussian vector. Integrating the axial coordinate gives a
Gaussian tail for the mass and a Gaussian density for the first moment.
The chi-square interpolation applies to both test functions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology

namespace AWGN.Ball

open Channel Scalar Gaussian

variable {d : ℕ} {P : ℝ}

local notation "γ" => gaussianReal 0 1
local notation "γ[" d "]" => stdGaussian (Space d)
local notation "ρ[" d "]" => Measure.prod γ γ[d]

def linearEvent (d : ℕ) (P b : ℝ) : Set (ℝ × Space d) :=
  {w | b + a P * B w.2 < w.1}

theorem measurableSet_linearEvent (d : ℕ) (P b : ℝ) :
    MeasurableSet (linearEvent d P b) := by
  unfold linearEvent B
  apply measurableSet_lt <;> fun_prop

theorem axial_memLp :
    MemLp (fun x : ℝ => x) 2 γ := by simpa using! memLp_id_gaussianReal 2

theorem axial_second : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

private theorem truncated_gaussian (b : ℝ) : (∫ x in Ioi b, x ∂γ) = density b := by
  have hi := axial_memLp.integrable (by norm_num)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hi
  have hi' : Integrable (fun x => density x * x) volume := by
    simpa only [toReal_gaussianPDF, smul_eq_mul] using! hi
  have hd (x : ℝ) (_ : x ∈ Ici b) : HasDerivAt (fun t => -density t) (density x * x) x := by
    convert! (hasDerivAt_density x).neg using 1
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi'.integrableOn tendsto_density_atTop.neg
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  rw [← integral_indicator measurableSet_Ioi] at he
  refine Eq.trans (integral_congr_ae ?_) (show _ = density b by simpa using he)
  filter_upwards with x
  by_cases hx : x ∈ Ioi b <;> simp [hx]

private theorem linear_mass (d : ℕ) (P b : ℝ) :
    (ρ[d]).real (linearEvent d P b) = 1 - ∫ z : Space d, f P b (B z) ∂γ[d] := by
  have hm := measurableSet_linearEvent d P b
  have hi : Integrable (fun z : Space d => f P b (B z)) γ[d] := by
    refine Integrable.of_bound ?_ 1 ?_
    · have hc := continuous_normalCDF
      unfold f B
      fun_prop
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f P b (B z) from cdf_nonneg _ _)]
    exact cdf_le_one _ _
  rw [Measure.real, Measure.prod_apply_symm hm,
    ← integral_toReal (measurable_measure_prodMk_right hm).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  have h1 : (∫ _ : Space d, (1 : ℝ) ∂γ[d]) = 1 := by simp
  rw [← h1, ← integral_sub (integrable_const _) hi]
  apply integral_congr_ae
  filter_upwards with z
  change (γ).real (Ioi (b + a P * B z)) = 1 - normalCDF _
  rw [normalCDF, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private theorem linear_first (d : ℕ) (P b : ℝ) :
    (∫ w in linearEvent d P b, w.1 ∂ρ[d]) =
      ∫ z : Space d, density (b + a P * B z) ∂γ[d] := by
  have hm := measurableSet_linearEvent d P b
  have hi : Integrable (fun w : ℝ × Space d => w.1) ρ[d] :=
    (axial_memLp.integrable (by norm_num)).comp_fst _
  rw [← integral_indicator hm, integral_prod_symm _ (hi.indicator hm)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← truncated_gaussian, ← integral_indicator measurableSet_Ioi]
  rfl

private theorem tendsto_coarse {g g₁ g₂ : ℝ → ℝ} {K : ℝ} (hg : Chi.Smooth2 g g₁ g₂ K) :
    Tendsto (fun d : ℕ => ∫ z : Space d, g (B z) ∂γ[d]) atTop (𝓝 (∫ x, g x ∂γ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun d : ℕ => √(2/(d : ℝ)) * K / 2) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt.mul_const K).div_const 2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [Real.dist_eq]
  exact Chi.coarse hd hg

theorem tendsto_linear_mass (hP : 0 < P) (b : ℝ) :
    Tendsto (fun d : ℕ => (ρ[d]).real (linearEvent d P b)) atTop
      (𝓝 (1 - normalCDF (b / sigma P))) := by
  obtain ⟨K, _, hs⟩ := student_smooth hP (|b| + 1) (by positivity)
  obtain ⟨_, _, _, _, _, _, hf, _⟩ := hs b (by linarith)
  simp_rw [linear_mass, ← average_f hP]
  exact tendsto_const_nhds.sub (tendsto_coarse hf)

/-- The derivative of the conditional CDF in the standardized radius is
`a` times the conditional density, so the same interpolation suffices. -/
theorem tendsto_linear_first (hP : 0 < P) (b : ℝ) :
    Tendsto (fun d : ℕ => ∫ w in linearEvent d P b, w.1 ∂ρ[d]) atTop
      (𝓝 (density (b / sigma P) / sigma P)) := by
  obtain ⟨K, _, hs⟩ := student_smooth hP (|b| + 1) (by positivity)
  obtain ⟨f₁, f₂, _, _, _, _, hf, hd, h₃, _⟩ := hs b (by linarith)
  have h₁ : Chi.Smooth2 f₁ f₂ (f3 P b) K :=
    ⟨hf.deriv₁, hd, continuous_iff_continuousAt.mpr fun x => (h₃.deriv x).continuousAt,
      hf.bound₁, hf.bound₂, h₃.bound⟩
  have he (x : ℝ) : f₁ x = a P * density (b + a P * x) := by
    have hh := (hasDerivAt_cdf _).comp x (((hasDerivAt_id' x).const_mul (a P)).const_add b)
    rw [mul_one, mul_comm] at hh
    exact (hf.deriv x).unique hh
  have hav := average_density_weight hP b (fun _ => 1)
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one, I] at hav
  have ha : 0 < a P := by unfold a; positivity
  have ht := (tendsto_coarse h₁).div_const (a P)
  simp_rw [he, integral_const_mul, mul_div_cancel_left₀ _ ha.ne', hav] at ht
  simp_rw [linear_first]
  exact ht

end AWGN.Ball
