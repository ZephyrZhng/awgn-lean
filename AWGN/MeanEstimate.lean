import AWGN.ExponentialTail
import AWGN.Competition

/-!
# Averaging the scalar estimate on a logarithmic window

An exponential envelope extends the estimate to all thresholds. Its cost is
uniform in the blocklength for an exponential maximum centered at `log m`.
Thus one can integrate the scalar estimate with an explicit error, including
the change from the harmonic number to `log (m + 1) + γ`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real

namespace AWGN.Competition
open Scalar Channel

variable {n m : ℕ} {P ε : ℝ}

private theorem envelope {s F L C : ℝ} (hn : 1 ≤ n) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hF : F ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hL : |slope n P ε| ≤ L)
    (hloc : |s| ≤ 4 * Real.log n →
      |F - (ε + slope n P ε * s)| ≤ C * ((1 + s^2) / n)) :
    |F - (ε + slope n P ε * s)| ≤ (17*C + 1 + 4*L) / n * Real.exp (|s|/2) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let E := Real.exp (|s|/4)
  have h₁ : 1 ≤ E := Real.one_le_exp (by positivity)
  have h₂ : |s| ≤ 4*E := by unfold E; linarith [Real.add_one_le_exp (|s|/4)]
  have h₃ : Real.exp (|s|/2) = E ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hL₀ := (abs_nonneg _).trans hL
  rw [h₃, div_mul_eq_mul_div]
  by_cases hs : |s| ≤ 4 * Real.log n
  · refine (hloc hs).trans ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at hsq
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn'.le
    refine (mul_le_mul_of_nonneg_left (show 1 + s^2 ≤ 17*E^2 by nlinarith) hC).trans ?_
    linarith only [mul_nonneg (show 0 ≤ 1+4*L by positivity) (sq_nonneg E)]
  · have hEn : (n : ℝ) ≤ E := (Real.log_le_iff_le_exp hn').mp (by linarith)
    have h₄ : |F-ε| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [hF.2, hε.1], by linarith [hF.1, hε.2]⟩
    have h₅ : |F - (ε + slope n P ε * s)| ≤ (1 + 4*L)*E := by
      rw [← sub_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [h₄, h₁, mul_le_mul hL h₂ (abs_nonneg _) hL₀]
    rw [le_div_iff₀ hn']
    have hE₀ := zero_le_one.trans h₁
    refine (mul_le_mul h₅ hEn hn'.le (by positivity)).trans ?_
    linarith only [mul_nonneg hC (sq_nonneg E)]

theorem slope_le (hP : 0 < P) (hn : 1 ≤ n) (ε : ℝ) :
    |slope n P ε| ≤ coefficient P ε / alpha P := by
  have hc := coefficient_pos hP ε
  have ha := alpha_pos hP
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  rw [slope_eq n hP, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (div_le_self hc.le hs) ha.le

private theorem global_bound (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hs : ScalarEstimate P ε) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      ∀ w : ℝ, |angularCDF n P w - (ε + slope n P ε * (w - coneCenter n P ε))| ≤
        K / n * Real.exp (|w - Real.log m| / 2) := by
  obtain ⟨C,hC,h⟩ := hs 4 (by norm_num)
  let L := coefficient P ε / alpha P
  have hL : 0 < L := div_pos (coefficient_pos hP _) (alpha_pos hP)
  refine ⟨(17*C + 1 + 4*L)*Real.exp ((1+D)/2), by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n h hn
  intro m hm hwin w
  have hF : angularCDF n P w ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : |Real.log m - Real.log ((m:ℝ)+1)| ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (by positivity) (by linarith))), ← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have h₂ : |w - coneCenter n P ε| ≤ |w - Real.log m| + (1+D) :=
    (abs_sub_le _ (Real.log m) _).trans (add_le_add le_rfl
      ((abs_sub_le _ (Real.log ((m:ℝ)+1)) _).trans (add_le_add h₁ hwin)))
  refine (envelope (s := w - coneCenter n P ε) hn he hF hC (slope_le hP hn ε)
    (fun hw => by simpa using h _ hw)).trans ?_
  rw [show (17*C+1+4*L)*Real.exp ((1+D)/2) / n * Real.exp (|w - Real.log m| / 2) =
    (17*C+1+4*L)/n * (Real.exp ((1+D)/2) * Real.exp (|w - Real.log m| / 2)) by ring,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private theorem cdf_integrable (n : ℕ) (P : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (angularCDF n P) μ := by
  have hmono : Monotone (angularCDF n P) :=
    fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)
  apply Integrable.of_bound hmono.measurable.aestronglyMeasurable 1
  filter_upwards with w
  unfold angularCDF
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem integrated [NeZero n] [NeZero m] (hn : 2 ≤ n) (hP : 0 < P)
    (hnm : (n:ℝ) ≤ (m:ℝ)+1) {K : ℝ} (hK : 0 ≤ K)
    (hg : ∀ w : ℝ, |angularCDF n P w - (ε + slope n P ε * (w - coneCenter n P ε))| ≤
        K / n * Real.exp (|w - Real.log m| / 2))
    (ht : Integrable (fun x : ℝ => Real.exp (|x - Real.log m|/2)) (ExponentialMax.law m) ∧
      (∫ x, Real.exp (|x - Real.log m|/2) ∂ExponentialMax.law m) ≤ 5) :
    |meanError n m P - (ε + slope n P ε * (Real.log ((m:ℝ)+1) - center n P ε))| ≤
      (5*K + coefficient P ε / alpha P) / n := by
  let ν := ExponentialMax.law m
  let W := ∫ x, x ∂ν
  let L := coneCenter n P ε
  let lam := slope n P ε
  let g := fun w => ε + lam * (w - L)
  have hi : Integrable (fun x : ℝ => x) ν := (ExponentialMax.mean m).1
  have hg' : Integrable g ν :=
    (integrable_const _).add ((show Integrable (fun w => w - L) ν from hi.sub (integrable_const _)).const_mul lam)
  have hgi : (∫ w, g w ∂ν) = ε + lam * (W - L) := by
    unfold g
    rw [integral_add (integrable_const _) ((show Integrable (fun w => w - L) ν from hi.sub (integrable_const _)).const_mul lam),
      integral_const_mul, integral_sub hi (integrable_const _)]
    simp [W]
  have h₁ : |meanError n m P - (ε + lam * (W - L))| ≤ 5*K/n := by
    rw [meanError_eq_exponentialMax hn, ← hgi,
      ← integral_sub (cdf_integrable n P ν) hg']
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono ((cdf_integrable n P ν).sub hg').abs
      (ht.1.const_mul (K/n)) hg).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq (by ring)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₂ : |(ε + lam * (W - L)) -
      (ε + lam * (Real.log ((m:ℝ)+1) - center n P ε))| ≤ coefficient P ε / alpha P / n := by
    rw [show (ε + lam * (W - L)) - (ε + lam * (Real.log ((m:ℝ)+1) - center n P ε)) =
      lam * (W - (Real.log ((m:ℝ)+1) + Real.eulerMascheroniConstant)) by
        unfold Channel.center L; ring, abs_mul]
    have hu : |W - (Real.log ((m:ℝ)+1) + Real.eulerMascheroniConstant)| ≤ 1 / n :=
      (ExponentialMax.mean_error m).trans (one_div_le_one_div_of_le hn' hnm)
    have hh := slope_le hP (show 1 ≤ n by omega) ε
    exact (mul_le_mul hh hu (abs_nonneg _) ((abs_nonneg _).trans hh)).trans_eq (by ring)
  rw [add_div]
  exact (abs_sub_le _ (ε + lam * (W - L)) _).trans (add_le_add h₁ h₂)

/-- The mean over `m` independent spherical competitors has the random-code
expansion on every fixed window about the cone center. The analytic input
is exactly the scalar estimate on logarithmic windows. -/
theorem meanError_estimate (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1)
    (hs : ScalarEstimate P ε) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      |meanError n m P - (ε + slope n P ε * (Real.log ((m:ℝ)+1) - center n P ε))| ≤
        A / n := by
  obtain ⟨K, hK, hg⟩ := global_bound hP he hs D
  have ha := alpha_pos hP
  have hc := coefficient_pos hP ε
  refine ⟨5*K + coefficient P ε / alpha P, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hg, eventually_log_le_coneCenter hP ε D]
    with n hn hgn hlog
  intro _ m hm hwin
  letI : NeZero m := ⟨hm.ne'⟩
  have hnm : (n:ℝ) ≤ (m:ℝ)+1 :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp (by linarith [(abs_le.mp hwin).1])
  exact integrated hn hP hnm hK (hgn m hm hwin) (ExponentialMax.exp_moment m)

end AWGN.Competition
