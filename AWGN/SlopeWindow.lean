import AWGN.CoverWindow
import AWGN.ConeSlope
import AWGN.StudentEstimate

/-!
# The slope bound on the middle interval

We use differences of distribution functions, so no approximation of
derivatives of the noncentral Student law is required.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace AWGN.Cone
open Channel Scalar

variable {P ε : ℝ}

theorem eventually_log_ge (A : ℝ) : ∀ᶠ n : ℕ in atTop, A ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)

theorem log_sq_small : Tendsto (fun n : ℕ => Real.log n ^ 2 / √(n:ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_two] using
    (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem slope_form (hP : 0 < P) (ε : ℝ) (n : ℕ) :
    slope n P ε = (coefficient P ε / alpha P) / √(n:ℝ) := by
  rw [slope_eq n hP, div_right_comm]

theorem slope_nonneg (hP : 0 < P) (ε : ℝ) (n : ℕ) : 0 ≤ slope n P ε := by
  rw [slope_form hP]
  exact div_nonneg (div_pos (coefficient_pos hP _) (alpha_pos hP)).le (Real.sqrt_nonneg _)

theorem uniform_scalar (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x - coneCenter n P ε| ≤ 3 * Real.log n →
      |angularCDF n P x - (ε + slope n P ε * (x - coneCenter n P ε))| ≤ slope n P ε := by
  obtain ⟨C,hC,h⟩ := scalarEstimate hP hε 3 (by norm_num)
  have hp := div_pos (coefficient_pos hP ε) (alpha_pos hP)
  have hh := (log_sq_small.const_mul (10*C)).eventually_lt_const
    (show 10*C*0 < coefficient P ε / alpha P by simpa)
  filter_upwards [h, hh, eventually_log_ge 1, eventually_gt_atTop 0] with n hc he hl hn
  intro x hx
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have ha := hc _ hx
  rw [add_sub_cancel] at ha
  apply ha.trans
  have hsq : 1 + (x - coneCenter n P ε)^2 ≤ 10 * Real.log n ^ 2 := by
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2, sq_abs (x - coneCenter n P ε)]
  rw [slope_form hP]
  calc
    _ ≤ C * (10 * Real.log n ^ 2 / n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn₀.le) hC
    _ = 10*C*(Real.log n ^ 2 / √(n:ℝ)) / √(n:ℝ) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_div, ← sq, Real.sq_sqrt hn₀.le]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right he.le (Real.sqrt_nonneg _)

theorem slope_window (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D →
        ∀ t ∈ Icc (1/(n:ℝ)) (Real.log n),
          t * (curvature n M P).real (Icc t M) ≤ 6 * slope n P ε := by
  filter_upwards [uniform_scalar hP hε, window_size hP ε D, eventually_log_ge D,
    eventually_log_ge 1, eventually_ge_atTop 2] with n h hs hd hl hn
  intro _ M _ hw t ht
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm := NeZero.pos M
  have hm₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have ht' : t ∈ Ioc (0:ℝ) M := ⟨ht₀, ht.2.trans (hs M hm hw)⟩
  apply (curvature_slope hn hP ht').trans
  have he := Real.log_div hm₀.ne' ht₀.ne'
  have hb := abs_le.mp (window_log hn₀ ht)
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have ha := abs_le.mp hw
  have h₀ := h (Real.log (M/t)) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₁ := h (Real.log (M/t)+Real.log 2)
    (abs_le.mpr ⟨by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)],by linarith⟩)
  linarith only [(abs_le.mp h₀).1, (abs_le.mp h₁).2,
    mul_le_mul_of_nonneg_left h₂ (slope_nonneg hP ε n)]

end AWGN.Cone
