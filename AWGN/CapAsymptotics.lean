import AWGN.Scalar
import AWGN.CapDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform asymptotic estimates for a spherical cap

Integrating the cap density by parts leaves a nonnegative remainder bounded
relative to the cap area. Comparing the Gaussian mean radius with the square
root of its dimension then controls the logarithm of the normalizing factor.
All bounds are valid up to, but excluding, height one.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace AWGN.Scalar

open AWGN.Chi

variable {n : ℕ} {c : ℝ}

/-- The leading term from integration by parts, retaining the exact
spherical density constant. -/
def capMainTerm (n : ℕ) (x : ℝ) : ℝ :=
  normalizer n * (1 - x ^ 2) ^ (((n : ℝ) - 1) / 2) / (((n : ℝ) - 1) * x)

private def density (n : ℕ) (x : ℝ) : ℝ :=
  normalizer n * (1 - x ^ 2) ^ (((n : ℝ) - 3) / 2)

private theorem main_term_derivative (hn : 2 ≤ (n : ℝ)) (hc : 0 < c) (hc' : c < 1) :
    HasDerivAt (capMainTerm n) (-(density n c) - capMainTerm n c / c) c := by
  have hbase : 0 < 1 - c ^ 2 := by nlinarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hnum := ((((hasDerivAt_id' c).fun_pow 2).const_sub 1).rpow_const
    (p := ((n : ℝ) - 1) / 2) (Or.inl hbase.ne')).const_mul (normalizer n)
  have hden := (hasDerivAt_id' c).const_mul ((n : ℝ) - 1)
  convert! hnum.div hden (mul_pos hn₁ hc).ne' using 1
  unfold capMainTerm density
  rw [show ((n : ℝ) - 1) / 2 - 1 = ((n : ℝ) - 3) / 2 by ring]
  norm_num
  field_simp

private theorem main_term_factor (hn : 2 ≤ (n : ℝ)) (hc : 0 < c) (hc' : c ≤ 1) :
    capMainTerm n c = (1 - c ^ 2) / (((n : ℝ) - 1) * c) * density n c := by
  unfold capMainTerm density
  rcases hc'.eq_or_lt with h | h
  · subst c
    simp [Real.zero_rpow (by linarith : ((n : ℝ) - 1) / 2 ≠ 0)]
  have hbase : 0 < 1 - c ^ 2 := by nlinarith
  rw [show ((n : ℝ) - 1) / 2 = ((n : ℝ) - 3) / 2 + 1 by ring,
    Real.rpow_add_one hbase.ne']
  ring

private theorem density_nonneg (hd : 0 ≤ normalizer n) (hc : 0 < c) (hc' : c ≤ 1) :
    0 ≤ density n c :=
  mul_nonneg hd (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - c ^ 2) _)

private theorem remainder_bound (hn : 2 ≤ (n : ℝ)) (hd : 0 ≤ normalizer n)
    (hc : 0 < c) {x : ℝ} (hx : x ∈ Icc c 1) :
    capMainTerm n x / x ∈ Icc 0 (1 / (((n : ℝ) - 1) * c ^ 2) * density n x) := by
  have hx₀ := hc.trans_le hx.1
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hb : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.2]
  have hd₁ := density_nonneg hd hx₀ hx.2
  rw [main_term_factor hn hx₀ hx.2, ← div_mul_eq_mul_div, div_div,
    mul_assoc, ← sq]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right
    (div_le_div₀ zero_le_one (sub_le_self _ (sq_nonneg _)) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hx.1 _) hn₁.le)) hd₁⟩

private theorem main_term_continuous (hn : 2 ≤ (n : ℝ)) (hc : 0 < c) :
    ContinuousOn (capMainTerm n) (Icc c 1) := by
  have hbase : ContinuousOn (fun x : ℝ => 1 - x ^ 2) (Icc c 1) := by fun_prop
  exact (continuousOn_const.mul
    (hbase.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ ((n : ℝ) - 1) / 2)))).div
    (by fun_prop) (fun _ hx => mul_ne_zero (by linarith) (hc.trans_le hx.1).ne')

/-- The exact integration by parts formula and its relative error bound.
Only the cap derivative on the open interval and continuity at one are used. -/
private theorem cap_integral_aux (hn : 2 ≤ (n : ℝ)) (hd : 0 ≤ normalizer n)
    (hD : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt (capArea n) (-density n x) x)
    (hcont : ContinuousAt (capArea n) 1) (hone : capArea n 1 = 0)
    (hc : 0 < c) (hc' : c < 1) :
    (∫ x in c..1, capMainTerm n x / x) = capMainTerm n c - capArea n c ∧
    capMainTerm n c - capArea n c ∈ Icc 0 (1 / (((n : ℝ) - 1) * c ^ 2) * capArea n c) := by
  have hca : ContinuousOn (capArea n) (Icc c 1) := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · subst x; exact hcont.continuousWithinAt
    exact (hD x (hc.trans_le hx.1) h).continuousAt.continuousWithinAt
  have hcm := main_term_continuous hn hc
  have hR : IntervalIntegrable (fun x => capMainTerm n x / x) volume c 1 :=
    (hcm.div continuousOn_id fun _ hx => (hc.trans_le hx.1).ne').intervalIntegrable_of_Icc hc'.le
  have hderiv (x : ℝ) (hx : x ∈ Ioo c 1) : HasDerivAt (-(capArea n)) (density n x) x := by
    simpa using (hD x (hc.trans hx.1) hx.2).neg
  have hDint : IntervalIntegrable (density n) volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc'.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hca.neg hderiv fun _ hx =>
      density_nonneg hd (hc.trans hx.1) hx.2.le
  have hcap : (∫ x in c..1, density n x) = capArea n c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc'.le hca.neg hderiv hDint
    simpa [hone] using h
  have hone' : capMainTerm n 1 = 0 := by
    rw [main_term_factor hn zero_lt_one le_rfl]
    simp
  have heq : (∫ x in c..1, capMainTerm n x / x) = capMainTerm n c - capArea n c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc'.le (hca.sub hcm)
      (fun x hx => show HasDerivAt (capArea n - capMainTerm n) (capMainTerm n x / x) x from by
        simpa using (hD x (hc.trans hx.1) hx.2).sub
          (main_term_derivative hn (hc.trans hx.1) hx.2)) hR
    simpa [hone, hone'] using h
  refine ⟨heq, ?_⟩
  rw [← heq]
  constructor
  · exact intervalIntegral.integral_nonneg hc'.le (fun _ hx => (remainder_bound hn hd hc hx).1)
  rw [← hcap, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hc'.le hR (hDint.const_mul _)
    fun _ hx => (remainder_bound hn hd hc hx).2

private theorem normalizer_product (hn : 4 ≤ (n : ℝ))
    (hd : normalizer n * √(2 * Real.pi) ∈ Icc
      (√((n : ℝ) - 1) - 1 / √((n : ℝ) - 1)) (√((n : ℝ) - 1))) :
    normalizer n * √(2 * Real.pi * n) ∈ Icc ((n : ℝ) - 2) (n : ℝ) := by
  have hm : 0 < (n : ℝ) - 1 := by linarith
  have hs := Real.sqrt_le_sqrt (sub_le_self (n : ℝ) zero_le_one)
  have ht := Real.one_le_sqrt.mpr (show 1 ≤ (n : ℝ) - 1 by linarith)
  have hpos : 0 ≤ normalizer n * √(2 * Real.pi) := by
    apply le_trans _ hd.1
    exact sub_nonneg.mpr ((div_le_self zero_le_one ht).trans ht)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), ← mul_assoc]
  constructor
  · calc
      _ = (√((n : ℝ) - 1) - 1 / √((n : ℝ) - 1)) * √((n : ℝ) - 1) := by
        rw [sub_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hm).ne', ← sq, Real.sq_sqrt hm.le]
        ring
      _ ≤ normalizer n * √(2 * Real.pi) * √((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hd.1 (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hpos
  · apply (mul_le_mul_of_nonneg_right (hd.2.trans hs) (Real.sqrt_nonneg _)).trans
    rw [← sq, Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem log_normalizer_error {N x : ℝ} (hN : 4 ≤ N)
    (hx : x ∈ Icc (N - 2) N) :
    |Real.log (N - 1) - Real.log x| ≤ 2 / N := by
  have hN₀ : 0 < N := by linarith
  have hbound (a b : ℝ) (ha : 0 < a) (hb : N / 2 ≤ b) (hab : a - b ≤ 1) :
      Real.log a - Real.log b ≤ 2 / N := by
    have hb₀ : 0 < b := by linarith
    rw [← Real.log_div ha.ne' hb₀.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos ha hb₀)).trans
    rw [div_sub_one hb₀.ne']
    apply (div_le_div_of_nonneg_right hab hb₀.le).trans
    rw [div_le_div_iff₀ hb₀ hN₀]
    linarith
  rw [abs_sub_le_iff]
  constructor
  · apply hbound <;> linarith [hx.1]
  · apply hbound <;> linarith [hx.1, hx.2]

private theorem log_relative_error {N l p q : ℝ} (hN : 4 ≤ N)
    (hl : 0 < l) (hc : l ≤ c) (hp : 0 < p)
    (hq : q - p ∈ Icc 0 (1 / ((N - 1) * c ^ 2) * p)) :
    |Real.log q - Real.log p| ≤ (2 / l ^ 2) / N := by
  have hN₀ : 0 < N := by linarith
  have hN₁ : 0 < N - 1 := by linarith
  have hc₀ := hl.trans_le hc
  have hpq := sub_nonneg.mp hq.1
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp hpq)),
    ← Real.log_div (hp.trans_le hpq).ne' hp.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hpq) hp)).trans
  rw [div_sub_one hp.ne']
  apply ((div_le_iff₀ hp).mpr hq.2).trans
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul (show N ≤ 2 * (N - 1) by linarith)
    (pow_le_pow_left₀ hl.le hc 2) (sq_nonneg _) (by linarith)]

private theorem log_cap_decomposition (hn : 4 ≤ (n : ℝ)) (hd : 0 < normalizer n)
    (hc : 0 < c) (hc' : c < 1) :
    -Real.log (capArea n c) - (-((n : ℝ) - 1) / 2 * Real.log (1 - c ^ 2) +
        Real.log (2 * Real.pi * n) / 2 + Real.log c) =
      (Real.log (capMainTerm n c) - Real.log (capArea n c)) +
        (Real.log ((n : ℝ) - 1) - Real.log (normalizer n * √(2 * Real.pi * n))) := by
  have hbase : 0 < 1 - c ^ 2 := by nlinarith
  have hn' : 0 < (n : ℝ) - 1 := by linarith
  have hn₀ : 0 < (n : ℝ) := by linarith
  rw [capMainTerm, Real.log_div (by positivity) (by positivity),
    Real.log_mul hd.ne' (by positivity), Real.log_rpow hbase,
    Real.log_mul hn'.ne' hc.ne', Real.log_mul hd.ne' (by positivity),
    Real.log_sqrt (by positivity)]
  ring

/-- Exact integration by parts for a positive cap height. The remainder
lies between zero and `pₙ(c) / ((n-1)c²)`, including dimension two where
the density is unbounded near one. -/
theorem cap_integration_by_parts (hn : 2 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    (∫ x in c..1, capMainTerm n x / x) = capMainTerm n c - capArea n c ∧
    capMainTerm n c - capArea n c ∈ Icc 0 (1 / (((n : ℝ) - 1) * c ^ 2) * capArea n c) := by
  have hd : 0 ≤ normalizer n :=
    div_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)
  apply cap_integral_aux (by exact_mod_cast hn) hd _
    (continuousAt_capArea_one hn) (capArea_one hn) hc hc'
  intro x hx hx'
  rw [density, ← neg_mul]
  exact hasDerivAt_capArea hn ⟨by linarith, hx'⟩

/-- The logarithmic derivative has the correct relative estimate, without
having to differentiate an asymptotic expression. -/
theorem cap_log_derivative (hn : 2 ≤ n) (hc : 0 < c) (hc' : c < 1) :
    let b := ((n : ℝ) - 1) * c / (1 - c ^ 2)
    (-deriv (capArea n) c) / capArea n c ∈ Icc b (b * (1 + 1 / (((n : ℝ) - 1) * c ^ 2))) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hbase : 0 < 1 - c ^ 2 := by nlinarith
  have hp := capArea_pos (by omega : 0 < n) hc'
  have h := (cap_integration_by_parts hn hc hc').2
  have hr : capMainTerm n c / capArea n c ∈ Icc 1 (1 + 1 / (((n : ℝ) - 1) * c ^ 2)) := by
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [h.1]),
      (div_le_iff₀ hp).mpr (by linarith [h.2])⟩
  let b := ((n : ℝ) - 1) * c / (1 - c ^ 2)
  have hb : 0 < b := by unfold b; positivity
  have heq : -deriv (capArea n) c / capArea n c = b * (capMainTerm n c / capArea n c) := by
    rw [(hasDerivAt_capArea hn (show c ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hc'⟩)).deriv,
      capDensity, neg_mul, neg_neg, main_term_factor hn' hc hc'.le]
    unfold b density
    field_simp
  rw [heq]
  exact ⟨le_mul_of_one_le_right hb.le hr.1, mul_le_mul_of_nonneg_left hr.2 hb.le⟩

/-- Uniform expansion of the negative logarithm of the cap area, with an
explicit `1/n` remainder valid throughout the interval `[l,1)`. -/
theorem log_cap_approx_explicit {l : ℝ} (hl : 0 < l) (hn : 4 ≤ n)
    (hc : l ≤ c) (hc' : c < 1) :
    |(-Real.log (capArea n c)) - (-((n : ℝ) - 1) / 2 * Real.log (1 - c ^ 2) +
        Real.log (2 * Real.pi * n) / 2 + Real.log c)| ≤ (2 / l ^ 2 + 2) / n := by
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₂ : 2 ≤ n := by omega
  have hd := normalizer_product hn' (normalizer_bounds hn₂)
  have hd₀ : 0 < normalizer n := pos_of_mul_pos_left
    (by linarith [hd.1] : 0 < normalizer n * √(2 * Real.pi * n)) (Real.sqrt_nonneg _)
  have h := (cap_integration_by_parts hn₂ (hl.trans_le hc) hc').2
  rw [log_cap_decomposition hn' hd₀ (hl.trans_le hc) hc', add_div]
  exact (abs_add_le _ _).trans (add_le_add
    (log_relative_error hn' hl hc (capArea_pos (by omega : 0 < n) hc') h)
    (log_normalizer_error hn' hd))

theorem log_cap_approx {l : ℝ} (hl : 0 < l) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ c : ℝ, l ≤ c → c < 1 →
      |(-Real.log (capArea n c)) - (-((n : ℝ) - 1) / 2 * Real.log (1 - c ^ 2) +
        Real.log (2 * Real.pi * n) / 2 + Real.log c)| ≤ K / n := by
  refine ⟨2 / l ^ 2 + 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4] with n hn c hc hc'
  exact log_cap_approx_explicit hl hn hc hc'

end AWGN.Scalar
