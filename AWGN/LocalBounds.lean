import AWGN.MeanEstimate
import AWGN.FinalStep
import AWGN.Achievability

/-!
# Operational error bounds on a fixed window

Expurgation is applied at a slightly enlarged size. We first account for
its logarithmic displacement and the change of scale from `1/n` to
`slope n P ε * remainder n`. The resulting bounds concern deterministic
codes and can be used directly by `fourthOrder_of_localErrorBounds`.
-/

noncomputable section

open Filter Set Topology
open scoped Real

namespace AWGN.Channel

open AWGN.Scalar AWGN.Competition

variable {P ε : ℝ}

/-- Exponential decay of the conditional error variance. The larger window
allows for the extra competitors present before expurgation. -/
def VarianceEstimate (P ε : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
    |Real.log ((m : ℝ) + 1) - coneCenter n P ε| ≤ 4 →
      Competition.variance n m P ≤ Real.exp (-(κ * n))

/-- Uniform peak-power converse relative to the mean spherical-code error. -/
def PeakEstimate (P ε : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
    |Real.log ((m : ℝ) + 1) - coneCenter n P ε| ≤ 2 →
      ∀ C : Code n (m + 1), C.meetsPower .peak P →
        meanError n m P - A * slope n P ε * remainder n ≤ C.averageError

private theorem sqrt_remainder {n : ℕ} (hn : 1 ≤ (n : ℝ)) (hl : 1 ≤ Real.log n) :
    1 / √(n : ℝ) ≤ remainder n ∧ 1 / (n : ℝ) ≤ remainder n := by
  have hlog := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hs : 1 / √(n : ℝ) ≤ remainder n := by
    unfold remainder
    rw [Real.sqrt_eq_rpow]
    exact div_le_div₀ (zero_le_one.trans hlog) hlog (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
  refine ⟨hs, le_trans ?_ hs⟩
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  nlinarith [Real.one_le_sqrt.mpr hn, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Convert the error on the probability scale to the scale of the
logarithmic code size. -/
private theorem slope_remainder {n : ℕ} (hP : 0 < P) (ε : ℝ) (hn : 0 < (n : ℝ))
    (hrem : 1 / √(n : ℝ) ≤ remainder n) (A : ℝ) (hA : 0 ≤ A) :
    A / n ≤ (A / (coefficient P ε / alpha P)) * slope n P ε * remainder n := by
  have hc := coefficient_pos hP ε
  have ha := alpha_pos hP
  rw [slope_eq n hP]
  apply le_trans _ (mul_le_mul_of_nonneg_left hrem
    (show 0 ≤ A / (coefficient P ε / alpha P) * (coefficient P ε / √(n : ℝ) / alpha P)
      by positivity))
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]

/-- The enlarged size stays within the window used by the variance and
mean estimates. -/
private theorem enlarged_window {n M : ℕ} {L : ℝ} (hn : 2 ≤ n) (hM : n ≤ M)
    (hwin : |Real.log M - L| ≤ 2) :
    n ≤ enlargedSize n M ∧ |Real.log (enlargedSize n M) - L| ≤ 4 ∧
      Real.log (enlargedSize n M) - Real.log M ≤ 2 / n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlow : (M : ℝ) ≤ enlargedSize n M :=
    (le_mul_of_one_le_left (Nat.cast_nonneg M) (show 1 ≤ 1 + 1 / (n : ℝ) by simp)).trans
      (Nat.le_ceil _)
  have hs := log_enlargedSize (by omega : 1 ≤ n) hM
  have hu := div_le_self (by norm_num : (0 : ℝ) ≤ 2) hn'
  refine ⟨hM.trans (by exact_mod_cast hlow), abs_le.mpr ?_, hs.2⟩
  constructor <;> linarith [(abs_le.mp hwin).1, (abs_le.mp hwin).2, hs.1, hs.2]

/-- Derive the deterministic local coding estimates from the scalar
approximation, variance decay and the peak converse, using spherical expurgation. -/
theorem localErrorBounds_of_estimates (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hs : ScalarEstimate P ε) (hv : VarianceEstimate P ε) (hpeak : PeakEstimate P ε) :
    LocalErrorBounds P ε := by
  obtain ⟨A, hA, ha⟩ := meanError_estimate hP hε hs 4
  obtain ⟨κ, hκ, hv⟩ := hv
  obtain ⟨B, hB, hb⟩ := hpeak
  let K := (A + 1) / (coefficient P ε / alpha P)
  have hc := coefficient_pos hP ε
  have hp := alpha_pos hP
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K + B + 2, by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 2, hlog, eventually_log_le_coneCenter hP ε 2, ha, hv, hb,
    eventually_expurgation_condition hκ] with n hn hl hg hmean hvar hcon hdel
  letI : NeZero n := ⟨by omega⟩
  intro M hM hwin
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hnM : n ≤ M := by
    have h : Real.log n ≤ Real.log M := by linarith [(abs_le.mp hwin).1]
    exact_mod_cast (Real.log_le_log_iff hn₀ (Nat.cast_pos.mpr hM)).mp h
  have hslope : 0 ≤ slope n P ε := by rw [slope_eq n hP]; positivity
  have hr := sqrt_remainder hn₁ hl
  have hscale : (A + 1) / n ≤ K * slope n P ε * remainder n :=
    slope_remainder hP ε hn₀ hr.1 _ (by positivity)
  rw [add_div] at hscale
  have hpos := mul_nonneg hslope (remainder_nonneg n)
  have hBpos := mul_nonneg hB hpos
  constructor
  · obtain ⟨hen, hewin, hegap⟩ := enlarged_window hn hnM hwin
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (show enlargedSize n M ≠ 0 by omega)
    have hm₀ : 0 < m := by omega
    have hcast : (enlargedSize n M : ℝ) = (m : ℝ) + 1 := by rw [hm]; simp
    rw [hcast] at hewin hegap
    have hd := hdel M
    rw [hcast] at hd
    have hcond := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hvar m hm₀ hewin) (by positivity)) hd
    obtain ⟨_, C, hpower, herr⟩ := spherical_expurgation hP hM (by positivity) hcond
    refine ⟨C, hpower, fun i => (herr i).trans ?_⟩
    have hupper := (abs_le.mp (hmean m hm₀ hewin)).2
    have hshift : Real.log ((m : ℝ) + 1) - Real.log M ≤ 2 * remainder n := by
      apply hegap.trans
      simpa only [← mul_div_assoc, mul_one] using
        mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hupper, hscale, hBpos, mul_le_mul_of_nonneg_left hshift hslope]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have hm₀ : 0 < m := by omega
    rw [Nat.cast_succ] at hwin ⊢
    intro C hpower
    apply le_trans _ (hcon m hm₀ hwin C hpower)
    have hlower := (abs_le.mp (hmean m hm₀ (hwin.trans (by norm_num)))).1
    linarith only [hlower, hscale, hpos, show 0 < 1 / (n : ℝ) by positivity]

end AWGN.Channel
