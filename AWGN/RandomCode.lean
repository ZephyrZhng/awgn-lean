import AWGN.VarianceDecay

/-!
# Achievability on fixed windows

The mean-error calculation and the exponentially small variance have different
roles. The variance alone permits expurgation at the enlarged size. The
scalar estimate compares the means at the original and enlarged sizes.
This proof uses no assumption on the performance of arbitrary peak-power codes.
-/

noncomputable section
open Filter Set
namespace AWGN.Channel
open Scalar Competition

variable {P ε : ℝ}

/-- The maximal error can be brought within `O(1/n)` of the competitor mean
at the *original* code size. The parameter `m` counts competitors. -/
theorem maximal_error_of_scalar (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hs : ScalarEstimate P ε) (D : ℝ) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      m+1 ∈ sizes .equal .maximal n P (meanError n m P + A/n) := by
  obtain ⟨A, hA, hmean⟩ := meanError_estimate hP hε hs (D+2)
  obtain ⟨κ, hκ, hv⟩ := varianceEstimateOn hP ε (D+2) (by positivity)
  let L := coefficient P ε / alpha P
  have hL : 0 < L := div_pos (coefficient_pos hP _) (alpha_pos hP)
  refine ⟨2*A + 2*L + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_le_coneCenter hP ε D,
    hmean, hv, eventually_expurgation_condition hκ] with n hn hg ha hvar hcond
  intro _ m hm hw
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hM : n ≤ m+1 := by
    have h : (n:ℝ) ≤ (m:ℝ)+1 :=
      (Real.log_le_log_iff hn₀ (by positivity)).mp (by linarith [(abs_le.mp hw).1])
    exact_mod_cast h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show enlargedSize n (m+1) ≠ 0 by
      unfold enlargedSize
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hcast : (enlargedSize n (m+1) : ℝ) = (k:ℝ)+1 := by rw [hk, Nat.cast_succ]
  have hlog := log_enlargedSize (by omega : 1 ≤ n) hM
  rw [hcast, Nat.cast_succ] at hlog
  have hk₀ : 0 < k := by
    have hle : (↑(m+1 : ℕ) : ℝ) ≤ enlargedSize n (m+1) :=
      (le_mul_of_one_le_left (by positivity)
        (show (1:ℝ) ≤ 1 + 1 / n by simp)).trans (Nat.le_ceil _)
    rw [hk, Nat.cast_le] at hle
    omega
  have he : |Real.log ((k:ℝ)+1) - coneCenter n P ε| ≤ D+2 := by
    have h₂ : 2 / (n:ℝ) ≤ 2 := div_le_self (by norm_num) hn₁
    exact abs_le.mpr ⟨by linarith [hlog.1, (abs_le.mp hw).1],
      by linarith [hlog.2, (abs_le.mp hw).2]⟩
  have hd := hcond (m+1)
  rw [hcast] at hd
  obtain ⟨hpos, C, hpow, herr⟩ := spherical_expurgation hP (Nat.succ_pos m) (by positivity)
    ((mul_le_mul_of_nonneg_left (hvar k hk₀ he) (by positivity)).trans_lt hd)
  refine ⟨hpos, C, hpow, fun i => (herr i).trans ?_⟩
  have hhi := (abs_le.mp (ha k hk₀ he)).2
  have hlo := (abs_le.mp (ha m hm (hw.trans (by linarith)))).1
  have hsl : slope n P ε ≤ L :=
    (le_abs_self _).trans (slope_le hP (by omega) ε)
  have hgap := mul_le_mul hsl hlog.2 hlog.1 hL.le
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
  rw [← mul_div_assoc, mul_comm L, mul_div_assoc] at hgap
  linarith only [hhi, hlo, hgap]

end AWGN.Channel
