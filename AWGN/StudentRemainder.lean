import AWGN.StudentWindow

/-!
# Combining the errors in the noncentral Student expansion

The standardized chi-square interpolation uses `d=n-1`. Replacing its
coefficient by `√2/√n` after taking the third derivative contributes
at most a constant times `1/n`, uniformly in the offset.
-/

noncomputable section
open scoped Real

namespace AWGN.Scalar

private theorem scale_bounds {n d : ℝ} (hd : 1 ≤ d) (he : n = d+1) :
    √(2/d) ≤ 2/√n ∧ |√(2/d) - √2/√n| ≤ 2/n := by
  have hd₀ : 0 < d := by linarith
  have hn : 0 < n := by linarith
  have h : 2/d ≤ 4/n := by rw [div_le_div_iff₀ hd₀ hn]; linarith
  constructor
  · rw [Real.sqrt_le_iff, div_pow, Real.sq_sqrt hn.le]
    exact ⟨by positivity, by norm_num; exact h⟩
  · rw [← Real.sqrt_div (by norm_num)]
    have hle := Real.sqrt_le_sqrt (show 2/n ≤ 2/d from
      div_le_div_of_nonneg_left (by norm_num) hd₀ (by linarith))
    have hsq : (√(2/d) - √(2/n))^2 ≤ 2/d - 2/n := by
      nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 2/d),
        Real.sq_sqrt (by positivity : 0 ≤ 2/n),
        mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (2/n))]
    have hdiff : 2/d - 2/n = (2/d)/n := by field_simp; linarith
    rw [hdiff] at hsq
    have hfinal : (√(2/d) - √(2/n))^2 ≤ (2/n)^2 :=
      hsq.trans ((div_le_div_of_nonneg_right h hn.le).trans_eq (by ring))
    exact (sq_le_sq.mp hfinal).trans_eq (abs_of_pos (by positivity))

/-- The four errors come from the conditional CDF, the fine interpolation
for `f`, the coarse interpolation for `g`, and the change of coefficient. -/
theorem student_remainder {n d A K T F G f₀ g₀ f₃ : ℝ}
    (hd : 1 ≤ d) (he : n = d+1) (hK : 0 ≤ K)
    (ht : |T - (F + 1/√n * G)| ≤ A/n)
    (hf : |F - f₀ - √(2/d)/3 * f₃| ≤ 2*K/d)
    (hg : |G - g₀| ≤ √(2/d)*K/2) (h₃ : |f₃| ≤ K) :
    |T - (f₀ + 1/√n * (g₀ + √2/3 * f₃))| ≤ (A+6*K)/n := by
  have hd₀ : 0 < d := by linarith
  have hn : 0 < n := by linarith
  obtain ⟨hc,hc'⟩ := scale_bounds hd he
  have hf' := hf.trans (show 2*K/d ≤ 4*K/n by
    rw [div_le_div_iff₀ hd₀ hn]
    linarith [mul_le_mul_of_nonneg_left (show n ≤ 2*d by linarith) hK])
  have hg' : |1/√n*(G-g₀)| ≤ K/n := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1/√n)]
    refine (mul_le_mul_of_nonneg_left (hg.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hK) (by norm_num))) (by positivity : 0 ≤ 1/√n)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hn.le, mul_comm]
  have hc₃ : |(√(2/d) - √2/√n)*f₃| ≤ 2*K/n := by
    rw [abs_mul]
    exact (mul_le_mul hc' h₃ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [abs_le] at ht hf' hg' hc₃ ⊢
  rw [add_div, mul_div_assoc]
  rw [mul_div_assoc 4] at hf'
  rw [mul_div_assoc 2, show √2/√n = 1/√n * √2 by ring] at hc₃
  have hK' : 0 ≤ K/n := by positivity
  constructor <;> linarith only [ht, hf', hg', hc₃, hK']

end AWGN.Scalar
