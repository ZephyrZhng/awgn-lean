import AWGN.Sphere
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tangential Gaussian perturbations

The exceptional directions for any fixed pole lie in a proper subspace when
the ambient dimension is at least two. Off that null set, the finitely many
standardized linear forms are jointly Gaussian with standard normal marginals.
No linear independence of the projected poles is required.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Pointwise

namespace AWGN.Tangent

variable {n m : ℕ}

/-- Orthogonal projection onto the tangent space of the sphere at `u`. -/
def proj (u : Direction n) (z : Space n) : Space n :=
  z - ⟪(u : Space n), z⟫ • (u : Space n)

/-- In the covering proof the step length is `s = a / n`. -/
def step (u : Direction n) (s : ℝ) (z : Space n) : Space n :=
  (u : Space n) + s • proj u z

theorem inner_proj (u : Direction n) (z : Space n) : ⟪(u : Space n), proj u z⟫ = 0 := by
  simp [proj, inner_sub_right, real_inner_smul_right]

theorem norm_step_sq (u : Direction n) (s : ℝ) (z : Space n) :
    ‖step u s z‖ ^ 2 = 1 + s ^ 2 * ‖proj u z‖ ^ 2 := by
  rw [step, norm_add_sq_real, real_inner_smul_right, inner_proj, norm_direction, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem step_ne_zero (u : Direction n) (s : ℝ) (z : Space n) : step u s z ≠ 0 := by
  have h : 0 < ‖step u s z‖ ^ 2 := by rw [norm_step_sq]; positivity
  intro he
  simp [he] at h

/-- The normalized step lies on the sphere for every realization. -/
def direction (u : Direction n) (s : ℝ) (z : Space n) : Direction n :=
  ⟨‖step u s z‖⁻¹ • step u s z, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (step_ne_zero u s z))]⟩

theorem norm_proj_sq (u v : Direction n) :
    ‖proj u v‖ ^ 2 = 1 - ⟪(u : Space n), (v : Space n)⟫ ^ 2 := by
  rw [proj, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (v : Space n),
    norm_smul, norm_direction, norm_direction, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem norm_proj_le_one (u v : Direction n) : ‖proj u v‖ ≤ 1 := by
  nlinarith [norm_proj_sq u v, sq_nonneg ⟪(u : Space n), (v : Space n)⟫]

theorem uniform_subspace_null (S : Submodule ℝ (Space n)) (hS : S ≠ ⊤) :
    uniform n {u | (u : Space n) ∈ S} = 0 := by
  have hc : IsClosed {u : Direction n | (u : Space n) ∈ S} :=
    S.closed_of_finiteDimensional.preimage continuous_subtype_val
  unfold uniform
  rw [cond_apply MeasurableSet.univ, univ_inter, Measure.toSphere_apply' _ hc.measurableSet]
  have hs : volume (Ioo (0 : ℝ) 1 •
      (Subtype.val '' {u : Direction n | (u : Space n) ∈ S})) = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume S hS)
    intro x hx
    obtain ⟨r, _, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
    exact S.smul_mem r hu
  rw [hs, mul_zero, mul_zero]

theorem ae_proj_ne_zero (hn : 2 ≤ n) (v : Fin m → Direction n) :
    ∀ᵐ u ∂uniform n, ∀ i, proj u (v i) ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have hv : (v i : Space n) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hproper : ℝ ∙ (v i : Space n) ≠ ⊤ := by
    intro he
    have h := finrank_span_singleton (K := ℝ) hv
    rw [he, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  rw [ae_iff]
  refine measure_mono_null ?_ (uniform_subspace_null _ hproper)
  intro u hu
  have h := sub_eq_zero.mp (not_not.mp (show ¬ proj u (v i) ≠ 0 from hu))
  have hne : ⟪(u : Space n), (v i : Space n)⟫ ≠ 0 := by
    intro hz
    exact hv (h.trans (by rw [hz, zero_smul]))
  exact Submodule.mem_span_singleton.mpr ⟨⟪(u : Space n), (v i : Space n)⟫⁻¹,
    by conv_lhs => rhs; rw [h]
       rw [inv_smul_smul₀ hne]⟩

def normal (u v : Direction n) : Space n := ‖proj u v‖⁻¹ • proj u v

theorem norm_normal {u v : Direction n} (hv : proj u v ≠ 0) : ‖normal u v‖ = 1 := by
  rw [normal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

def scores (u : Direction n) (v : Fin m → Direction n) : Space n →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i => innerSL ℝ (normal u (v i))

def law (u : Direction n) (v : Fin m → Direction n) : Measure (Fin m → ℝ) :=
  (stdGaussian (Space n)).map (scores u v)

instance law_isGaussian (u : Direction n) (v : Fin m → Direction n) :
    IsGaussian (law u v) := by unfold law; infer_instance

theorem marginal {u : Direction n} {v : Fin m → Direction n} (i : Fin m)
    (hv : proj u (v i) ≠ 0) : (law u v).map (fun x => x i) = gaussianReal 0 1 := by
  rw [law, Measure.map_map (measurable_pi_apply i) (scores u v).continuous.measurable]
  change (stdGaussian (Space n)).map (innerSL ℝ (normal u (v i))) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, norm_normal hv]
  simp

theorem inner_step (u : Direction n) (v : Fin m → Direction n) (s : ℝ)
    (z : Space n) (i : Fin m) (hv : proj u (v i) ≠ 0) :
    ⟪step u s z, (v i : Space n)⟫ = ⟪(u : Space n), (v i : Space n)⟫ +
      s * ‖proj u (v i)‖ * scores u v z i := by
  rw [step, inner_add_left, real_inner_smul_left, scores, ContinuousLinearMap.pi_apply,
    innerSL_apply_apply, normal, real_inner_smul_left, mul_assoc, ← mul_assoc ‖_‖,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  simp only [proj, inner_sub_left, real_inner_smul_left]
  rw [real_inner_comm (v i : Space n) z]
  ring

def threshold (u v : Direction n) (s b : ℝ) : ℝ :=
  (b - ⟪(u : Space n), (v : Space n)⟫) / (s * ‖proj u v‖)

theorem threshold_le_iff (u : Direction n) (v : Fin m → Direction n) {s : ℝ}
    (hs : 0 < s) (b : ℝ) (z : Space n) (i : Fin m) (hv : proj u (v i) ≠ 0) :
    threshold u (v i) s b ≤ scores u v z i ↔ b ≤ ⟪step u s z, (v i : Space n)⟫ := by
  rw [threshold, div_le_iff₀ (mul_pos hs (norm_pos_iff.mpr hv)), inner_step u v s z i hv,
    sub_le_iff_le_add', mul_comm (scores u v z i)]

end AWGN.Tangent
