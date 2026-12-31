import AWGN.StudentFunctions
import AWGN.InterpolationDerivative
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Global first-order Taylor bounds for the standard normal CDF -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace AWGN.Scalar
open Channel Gaussian

theorem hasDerivAt_cdf (x : ℝ) : HasDerivAt normalCDF (density x) x := by
  have h : normalCDF = fun y => 1 - tail y := by
    ext y
    rw [normalCDF, cdf_eq_real, tail, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      sub_sub_cancel]
  rw [h]
  simpa using (hasDerivAt_tail x).const_sub 1

private theorem density_const_le : (√(2*π))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))

theorem density_le_one (x : ℝ) : density x ≤ 1 := by
  rw [density_eq]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le density_const_le).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

theorem abs_mul_density_le_one (x : ℝ) : |-x * density x| ≤ 1 := by
  rw [abs_mul, abs_neg, abs_of_nonneg (density_nonneg _), density_eq,
    neg_div, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) density_const_le).trans ?_
  apply le_trans _ (Real.add_one_le_exp _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

theorem lipschitz_of_deriv {F G : ℝ → ℝ} {K : ℝ} (h : ∀ x, HasDerivAt F (G x) x)
    (hb : ∀ x, |G x| ≤ K) (x y : ℝ) : |F x - F y| ≤ K * |x-y| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h t).hasDerivWithinAt) (fun t _ => by rw [Real.norm_eq_abs]; exact hb t)
    (mem_univ y) (mem_univ x)

theorem density_lipschitz (x y : ℝ) : |density x - density y| ≤ |x-y| := by
  simpa using lipschitz_of_deriv hasDerivAt_density abs_mul_density_le_one x y

theorem cdf_lipschitz (x y : ℝ) : |normalCDF x - normalCDF y| ≤ |x-y| := by
  simpa using lipschitz_of_deriv hasDerivAt_cdf
    (fun t => (abs_of_nonneg (density_nonneg t)).trans_le (density_le_one t)) x y

theorem cdf_taylor (x h : ℝ) :
    |normalCDF (x+h) - (normalCDF x + h * density x)| ≤ h^2 := by
  let F := fun t : ℝ => normalCDF (x+t*h) - t*h*density x
  have hd (t : ℝ) : HasDerivAt F ((density (x+t*h) - density x)*h) t := by
    have he := (hasDerivAt_id' t).mul_const h
    convert! ((hasDerivAt_cdf _).comp t (he.const_add x)).sub
      (he.mul_const (density x)) using 1
    ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖(density (x+t*h) - density x)*h‖ ≤ h^2 := by
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs, sq]
    refine mul_le_mul_of_nonneg_right ((density_lipschitz _ _).trans ?_) (abs_nonneg _)
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
  have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hbound
  simp only [F, Real.norm_eq_abs, one_mul, zero_mul, add_zero, sub_zero] at hb
  rw [add_comm (normalCDF x), ← sub_sub]
  exact hb

end AWGN.Scalar
