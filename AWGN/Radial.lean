import AWGN.Tangent
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Exponential integrability of tangent Gaussian lengths

Rotate the pole to a coordinate axis and factor the signed exponential
moment over the other coordinates. This gives a bound uniform in the pole
and dimension without appealing to a separate chi-square distribution.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace Real

namespace AWGN.Tangent

variable {n : ℕ}

/-- Exact exponential moment of a centered Gaussian square. -/
private theorem centered_square_mgf {s : ℝ} (hs : s < 1/2) :
    (∫ x, Real.exp (s * (x ^ 2 - 1)) ∂gaussianReal 0 1) =
      Real.exp (-s) / √(1 - 2 * s) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hf (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (s * (x ^ 2 - 1)) =
      ((√(2 * π))⁻¹ * Real.exp (-s)) * Real.exp (-((1 - 2*s)/2) * x ^ 2) := by
    rw [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero,
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [hf]
  rw [integral_const_mul, integral_gaussian,
    show π / ((1 - 2*s)/2) = 2*π / (1 - 2*s) by rw [div_div_eq_mul_div, mul_comm],
    Real.sqrt_div (by positivity : 0 ≤ 2 * π)]
  have hpos : 0 < 1 - 2*s := by linarith
  field_simp

/-- A quadratic bound on the log moment, valid for both signs of `s`. -/
private theorem centered_square_mgf_bounds {s : ℝ} (hs : s ≤ 1/4) :
    (∫ x, Real.exp (s * (x ^ 2 - 1)) ∂gaussianReal 0 1) ∈
      Ioc 0 (Real.exp (4*s^2)) := by
  have hpos : 0 < 1 - 2*s := by linarith
  rw [centered_square_mgf (by linarith : s < 1/2)]
  refine ⟨by positivity, le_of_sq_le_sq ?_ (Real.exp_pos _).le⟩
  rw [div_pow, Real.sq_sqrt hpos.le, div_le_iff₀ hpos]
  have hden : 1 ≤ Real.exp (2*s + 8*s^2) * (1 - 2*s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hpos.le)
    linarith [mul_nonneg (sq_nonneg s) (by linarith : 0 ≤ 1 - 4*s)]
  calc
    Real.exp (-s) ^ 2 ≤ Real.exp (-s) ^ 2 * (Real.exp (2*s + 8*s^2) * (1 - 2*s)) :=
      le_mul_of_one_le_right (sq_nonneg _) hden
    _ = _ := by
      rw [← mul_assoc, sq (Real.exp (-s)), sq (Real.exp (4*s^2)), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf

/-- The pole coordinate contributes nothing to the tangent length. -/
private def coordTerm (j i : Fin n) (x : ℝ) : ℝ :=
  (x ^ 2 - 1) - if j = i then x ^ 2 - 1 else 0

private theorem axis_sum (j : Fin n) (x : Fin n → ℝ) :
    ‖proj (axis j) (toLp 2 x)‖ ^ 2 - ((n : ℝ) - 1) = ∑ i, coordTerm j i (x i) := by
  rw [proj, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_direction, mul_one,
    Real.norm_eq_abs, sq_abs, real_inner_comm (axis j : Space n), EuclideanSpace.real_norm_sq_eq]
  simp [coordTerm, Finset.sum_sub_distrib, axis, EuclideanSpace.inner_single_left]
  ring

private theorem coord_mgf_bounds (j i : Fin n) {s : ℝ} (hs : s ≤ 1/4) :
    (∫ x, Real.exp (s * coordTerm j i x) ∂gaussianReal 0 1) ∈
      Ioc 0 (Real.exp (4 * s ^ 2)) := by
  by_cases he : j = i
  · simp [coordTerm, he, Real.one_le_exp_iff]
    positivity
  · simpa [coordTerm, he] using centered_square_mgf_bounds hs

private theorem integral_axis_mgf (j : Fin n) (s : ℝ) :
    (∫ z, Real.exp (s * (‖proj (axis j) z‖ ^ 2 - ((n : ℝ) - 1))) ∂stdGaussian (Space n)) =
      ∏ i, ∫ x, Real.exp (s * coordTerm j i x) ∂gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by unfold proj; fun_prop)]
  simp_rw [axis_sum, Finset.mul_sum, Real.exp_sum]
  exact integral_fintype_prod_eq_prod (fun i x => Real.exp (s * coordTerm j i x))

/-- Rotational invariance reduces the signed moment to independent
one-dimensional Gaussian integrals. -/
private theorem radial_mgf (hn : 1 ≤ n) (u : Direction n) (s : ℝ) :
    (∫ z, Real.exp (s * (‖proj u z‖ ^ 2 - ((n : ℝ) - 1))) ∂stdGaussian (Space n)) =
      ∏ i, ∫ x, Real.exp (s * coordTerm ⟨0, hn⟩ i x) ∂gaussianReal 0 1 := by
  let j : Fin n := ⟨0, hn⟩
  let e := (ℝ ∙ ((axis j : Space n) - (u : Space n)))ᗮ.reflection
  have he : e (axis j) = (u : Space n) :=
    Submodule.reflection_sub ((norm_direction _).trans (norm_direction u).symm)
  have hp (x : Space n) : ‖proj u (e x)‖ = ‖proj (axis j) x‖ := by
    unfold proj
    rw [← he, e.inner_map_map, ← map_smul, ← map_sub, e.norm_map]
  rw [← integral_axis_mgf, ← stdGaussian_map e, integral_map (by fun_prop)
    (by unfold proj; fun_prop)]
  simp_rw [hp, stdGaussian_map e]
  rfl

private theorem radial_mgf_bounds (hn : 1 ≤ n) (u : Direction n) {s : ℝ}
    (hs : s ≤ 1/4) (hns : n * (4 * s ^ 2) ≤ 1) :
    Integrable (fun z => Real.exp (s * (‖proj u z‖ ^ 2 - ((n : ℝ) - 1))))
      (stdGaussian (Space n)) ∧
    (∫ z, Real.exp (s * (‖proj u z‖ ^ 2 - ((n : ℝ) - 1))) ∂stdGaussian (Space n)) ≤
      Real.exp 1 := by
  have h := radial_mgf hn u s
  have hcoord := fun i => coord_mgf_bounds (⟨0, hn⟩ : Fin n) i hs
  constructor
  · by_contra hfail
    rw [integral_undef hfail] at h
    exact (Finset.prod_pos (fun i _ => (hcoord i).1)).ne h
  · rw [h]
    refine (Finset.prod_le_prod (fun i _ => (hcoord i).1.le) (fun i _ => (hcoord i).2)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hns

/-- Uniform exponential moment of the absolute fluctuation about dimension
`n - 1`. Integrability is given explicitly for subsequent comparisons. -/
theorem radial_moment (hn : 1 ≤ n) (u : Direction n) :
    Integrable (fun z => Real.exp (|‖proj u z‖ ^ 2 - ((n : ℝ) - 1)| / (8 * √(n : ℝ))))
      (stdGaussian (Space n)) ∧
    (∫ z, Real.exp (|‖proj u z‖ ^ 2 - ((n : ℝ) - 1)| / (8 * √(n : ℝ)))
      ∂stdGaussian (Space n)) ≤ 2 * Real.exp 1 := by
  let s := (8 * √(n : ℝ))⁻¹
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hroot := Real.one_le_sqrt.mpr hn'
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1/4 := by
    unfold s
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  have hns : n * (4 * s ^ 2) ≤ 1 := by
    unfold s
    rw [inv_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
    norm_num
  obtain ⟨hi, hi'⟩ := radial_mgf_bounds hn u hs' hns
  obtain ⟨hj, hj'⟩ := radial_mgf_bounds hn u (show -s ≤ 1/4 by linarith)
    (by rwa [neg_sq])
  have hle (x : ℝ) : Real.exp (|x| / (8 * √(n : ℝ))) ≤
      Real.exp (s * x) + Real.exp (-s * x) := by
    rw [div_eq_inv_mul]
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  constructor
  · refine (hi.add hj).mono' (by unfold proj; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hle _
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) (hi.add hj)
      (ae_of_all _ fun _ => hle _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi hj, two_mul]
    exact add_le_add hi' hj'

end AWGN.Tangent
