import AWGN.Comparison
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Regression and integration by parts

An arbitrary joint Gaussian vector with standard marginals decomposes as the
sum of a chosen coordinate times a deterministic vector of correlations, and
an independent residual. This lets us integrate by parts in one real variable
even when the joint law has no density.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Topology

namespace AWGN.Gaussian

variable {m : ℕ} {μ : Measure (Fin m → ℝ)}

/-- The component of the signal orthogonal to coordinate `i`. -/
def residual (μ : Measure (Fin m → ℝ)) (i : Fin m) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j => x j - corr μ i j * x i

theorem measurable_residual (μ : Measure (Fin m → ℝ)) (i : Fin m) :
    Measurable (residual μ i) := by
  unfold residual
  fun_prop

theorem StandardMarginals.covariance [IsProbabilityMeasure μ]
    (hm : StandardMarginals μ) (i j : Fin m) :
    cov[fun x => x i, fun x => x j; μ] = corr μ i j := by
  rw [covariance_eq_sub (hm.memLp_two i) (hm.memLp_two j), hm.integral_zero, zero_mul, sub_zero]
  rfl

/-- The whole residual vector is independent of the chosen coordinate. -/
theorem indep_residual (hG : IsGaussian μ) (hm : StandardMarginals μ) (i : Fin m) :
    IndepFun (fun x => x i) (residual μ i) μ := by
  let L : (Fin m → ℝ) →L[ℝ] (Unit → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i).prod
      (ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj j - corr μ i j • ContinuousLinearMap.proj i)
  have h : HasGaussianLaw (fun x => ((fun _ : Unit => x i), residual μ i x)) μ :=
    IsGaussian.hasGaussianLaw_id.map L
  have hi := h.indepFun_of_covariance_eval (X := fun _ : Unit => fun x => x i)
    (Y := fun j x => residual μ i x j)
  refine (hi ?_).comp (measurable_pi_apply ()) measurable_id
  intro _ j
  unfold residual
  rw [covariance_fun_sub_right (hm.memLp_two i) (hm.memLp_two j)
      ((hm.memLp_two i).const_mul _), covariance_const_mul_right, hm.covariance, hm.covariance,
    hm.corr_self, mul_one, sub_self]

/-- One-dimensional Gaussian integration by parts, stated using Gaussian
integrability throughout. -/
theorem gaussian_integration_by_parts {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hf : Integrable f (gaussianReal 0 1))
    (hg : Integrable g (gaussianReal 0 1))
    (hx : Integrable (fun t => t * f t) (gaussianReal 0 1)) :
    (∫ t, g t ∂gaussianReal 0 1) = ∫ t, t * f t ∂gaussianReal 0 1 := by
  have hmul {v : ℝ → ℝ} (hv : Integrable v (gaussianReal 0 1)) :
      Integrable (density * v) volume := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at hv
    simpa only [toReal_gaussianPDF, smul_eq_mul] using! hv
  have hneg : (fun t => -t * density t) * f = -(density * fun t => t * f t) := by
    ext t
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hasDerivAt_density t) (fun t _ => hd t) (hmul hg)
    (hneg.symm ▸ (hmul hx).neg) (hmul hf)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq (t : ℝ) : -t * density t * f t = -(density t * (t * f t)) :=
    congrFun hneg t
  simpa only [heq, integral_neg, neg_neg, smul_eq_mul] using! h

/-- The line in the direction of the `i`th row of the correlation matrix. -/
def shift (μ : Measure (Fin m → ℝ)) (i : Fin m) (x : Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun j => x j + corr μ i j * t

theorem shift_residual (μ : Measure (Fin m → ℝ)) (i : Fin m) (x : Fin m → ℝ) :
    shift μ i (residual μ i x) (x i) = x := by
  ext j
  exact sub_add_cancel _ _

/-- Gaussian integration by parts for the full vector. Only derivatives
along a row of its correlation matrix occur. -/
theorem integration_by_parts (hG : IsGaussian μ) (hm : StandardMarginals μ)
    (i : Fin m) {f g : (Fin m → ℝ) → ℝ}
    (hd : ∀ x t, HasDerivAt (fun s => f (shift μ i x s)) (g (shift μ i x t)) t)
    (hf : Integrable f μ) (hg : Integrable g μ) (hx : Integrable (fun x => x i * f x) μ) :
    (∫ x, g x ∂μ) = ∫ x, x i * f x ∂μ := by
  let ν := μ.map (residual μ i)
  let P := ν.prod (gaussianReal 0 1)
  let S := fun z : (Fin m → ℝ) × ℝ => shift μ i z.1 z.2
  have hS : MeasurePreserving S P μ := by
    have hSm : Measurable S := by unfold S shift; fun_prop
    have hmap := (indep_residual hG hm i).symm.map_prod_eq_prod_map_map
      (measurable_residual μ i).aemeasurable (measurable_pi_apply i).aemeasurable
    rw [hm i] at hmap
    refine ⟨hSm, ?_⟩
    unfold P ν
    rw [← hmap, Measure.map_map hSm ((measurable_residual μ i).prodMk (measurable_pi_apply i))]
    simpa only [Function.comp_def, S, shift_residual] using! Measure.map_id (μ := μ)
  have hInt {v : (Fin m → ℝ) → ℝ} (hv : Integrable v μ) :
      (∫ x, v x ∂μ) = ∫ y, ∫ t, v (S (y, t)) ∂gaussianReal 0 1 ∂ν := by
    refine Eq.trans ?_ (integral_prod (v ∘ S) (hS.integrable_comp_of_integrable hv))
    have hm' : AEStronglyMeasurable v (P.map S) := by rw [hS.map_eq]; exact hv.aestronglyMeasurable
    have h := integral_map hS.measurable.aemeasurable hm'
    rw [hS.map_eq] at h
    exact h
  have hz : ∀ᵐ y ∂ν, y i = 0 := by
    rw [show ν = μ.map (residual μ i) from rfl,
      ae_map_iff (measurable_residual μ i).aemeasurable (measurableSet_eq_fun
        (measurable_pi_apply i) measurable_const)]
    exact Eventually.of_forall fun x => by simp [residual, hm.corr_self]
  rw [hInt hg, hInt hx]
  apply integral_congr_ae
  filter_upwards [hz, (hS.integrable_comp_of_integrable hf).prod_right_ae,
    (hS.integrable_comp_of_integrable hg).prod_right_ae,
    (hS.integrable_comp_of_integrable hx).prod_right_ae] with y hy hyf hyg hyx
  have heq (t : ℝ) : S (y, t) i = t := by simp [S, shift, hy, hm.corr_self]
  simp only [Function.comp_apply, heq] at hyx ⊢
  exact gaussian_integration_by_parts (hd y) hyf hyg hyx

end AWGN.Gaussian
