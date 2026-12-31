import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform quadratic expansions of logarithms

Write the relative change in a logarithm as `a*x + b*x²`. A single bound
on `|a| + |b|` controls the linear variation and the cubic Taylor remainder.
We use this with `x = 1/√n` for the log-cap expansion.
-/

noncomputable section
namespace AWGN.Scalar

private theorem log_one_add_cubic {t : ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (1+t) - t + t^2/2| ≤ 2 * |t|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at h
  norm_num [Finset.sum_range_succ] at h
  rw [show Real.log (1+t) - t + t^2/2 = -t + t^2/2 + Real.log (1+t) by ring]
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |t|)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ |t|^3 by positivity)]

private theorem log_one_add_abs {t : ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (1+t)| ≤ 2 * |t| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 0
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, abs_neg, sub_neg_eq_add, pow_one] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < 1 - |t|)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg t)]

theorem log_quadratic {x a b B : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hab : |a| + |b| ≤ B) (hs : B*x ≤ 1/2) :
    let t := a*x + b*x^2
    |t| ≤ 1/2 ∧ |Real.log (1+t)| ≤ 2*B*x ∧
      |Real.log (1+t) - (a*x + (b - a^2/2)*x^2)| ≤ (2*B^3+B^2)*x^3 := by
  intro t
  have hB := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hab
  have ht : |t| ≤ B*x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (sq_nonneg x)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hab hx)
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ x) (abs_nonneg _))
  have ht' := ht.trans hs
  refine ⟨ht', (log_one_add_abs ht').trans (by linarith), ?_⟩
  have hsq : |b * (2*a + b*x) / 2| ≤ B^2 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h : |2*a + b*x| ≤ 2 * B := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith only [hab, abs_nonneg b, mul_le_of_le_one_right (abs_nonneg b) hx']
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    exact (mul_le_mul (show |b| ≤ B by linarith [abs_nonneg a]) h (abs_nonneg _) hB).trans_eq
      (by ring)
  have hrem := (log_one_add_cubic ht').trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 3) (by norm_num))
  rw [show Real.log (1+t) - (a*x + (b - a^2/2)*x^2) =
    (Real.log (1+t) - t + t^2/2) - b * (2*a + b*x) / 2 * x^3 by unfold t; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x^3), add_mul]
  exact add_le_add (by rw [mul_pow] at hrem; linarith)
    (mul_le_mul_of_nonneg_right hsq (by positivity))

end AWGN.Scalar
