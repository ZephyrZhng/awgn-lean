import AWGN.PartialCovering

/-!
# Parameters for tangent-space smoothing

The choice of perturbation size and the fraction of independent noise must
control both the threshold shift and the errors in the comparison lemma.
All estimates below are uniform for thresholds in a fixed interval.
-/

noncomputable section

open Filter Set Topology
open scoped Real

namespace AWGN.Tangent

/-- The inequalities used by the tangent-space comparison argument, at
dimension `n` and uniformly for cap thresholds in `[l,h]`. -/
structure Scale (n : ℕ) (l h a δ B : ℝ) : Prop where
  hn : 2 ≤ n
  hnl : 8 ≤ (n : ℝ) * l ^ 2
  ha : 0 < a
  hu : 1 ≤ l * a / 8
  hd : 0 < δ
  hd' : δ ≤ 1 / 2
  hrate : a ^ 2 / √(n : ℝ) = coverRate n
  hsmall : coverRate n ≤ (1 - (1 + h) / 2) / 16
  hb : ∀ c ∈ Icc l h, c + 3 * l * a ^ 2 / (8 * (n : ℝ)) ≤
      c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1)) ∧
      c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1)) ≤ (1 + h) / 2
  hα : (1 / 2) * Real.exp (-δ * (l * a / 8) ^ 2 / 4) ≤ B * coverRate n
  hβ : (4 / Real.exp 1) * δ ≤ B * coverRate n
  hq : Real.exp (-(l ^ 3 / 32) * a ^ 2) ≤ B * coverRate n

/-- Squaring removes both fractional powers from the expression for the rate. -/
theorem coverRate_sq_mul_sqrt {n : ℕ} (hn : 1 ≤ (n : ℝ)) :
    coverRate n ^ 2 * √(n : ℝ) = Real.log n := by
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(n : ℝ) := by
    rw [← Real.rpow_mul_natCast hn₀.le, Real.sqrt_eq_rpow]
    norm_num
  rw [coverRate, div_pow, h, ← Real.sqrt_eq_rpow, Real.sq_sqrt (Real.log_nonneg hn),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn₀).ne']

/-- The deterministic normalization raises each threshold by at least
`3 l a² / (8 n)` and keeps it uniformly away from one. -/
private theorem threshold_bounds {n l h a : ℝ} (hn : 8 ≤ n) (hl : 0 < l) (hh : h < 1)
    (hsmall : a ^ 2 / n ≤ (1 - (1 + h) / 2) / 16) (c : ℝ) (hc : c ∈ Icc l h) :
    c + 3 * l * a ^ 2 / (8 * n) ≤ c * √(1 + (a / n) ^ 2 * (n - 1)) ∧
      c * √(1 + (a / n) ^ 2 * (n - 1)) ≤ (1 + h) / 2 := by
  have hn₀ : 0 < n := by linarith
  have hc₀ := hl.trans_le hc.1
  have hh₀ := hc₀.trans_le hc.2
  let z := a ^ 2 / n
  have hz₀ : 0 ≤ z := by unfold z; positivity
  have hz : z ≤ 1 / 2 := by unfold z; linarith
  have heq : (a / n) ^ 2 * (n - 1) = z * ((n - 1) / n) := by
    unfold z
    field_simp
  have hb₁ : 7 / 8 * z ≤ (a / n) ^ 2 * (n - 1) := by
    rw [heq, mul_comm (7 / 8)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hn₀).mpr (by linarith)) hz₀
  have hb₂ : (a / n) ^ 2 * (n - 1) ≤ z := by
    rw [heq]
    exact mul_le_of_le_one_right hz₀ ((div_le_iff₀ hn₀).mpr (by linarith))
  constructor
  · have h₁ : 1 + 3 * z / 8 ≤ √(1 + (a / n) ^ 2 * (n - 1)) := by
      exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hz hz₀])
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hc₀.le)
    rw [show 3 * l * a ^ 2 / (8 * n) = 3 * l * z / 8 by unfold z; ring]
    nlinarith [mul_le_mul_of_nonneg_right hc.1 hz₀]
  have h₂ : √(1 + (a / n) ^ 2 * (n - 1)) ≤ 1 + z := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg z]⟩
  apply (mul_le_mul_of_nonneg_left h₂ hc₀.le).trans
  have hz' : z ≤ (1 - (1 + h) / 2) / 16 := hsmall
  nlinarith [hc.2, mul_le_of_le_one_left hz₀ (hc.2.trans hh.le)]

/-- Choose `a² = √n η` and `δ = 1024 η / l²`, where `η = coverRate n`. Then
`η a² = log n`. The comparison exponential is `exp (-4 log n)`, and both
exponential errors are at most `1/n`. -/
theorem exists_scale {l h : ℝ} (hl : 0 < l) (hlh : l < h) (hh : h < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ a δ : ℝ, Scale n l h a δ B := by
  let K := 1024 / l ^ 2
  have hK : 0 < K := by unfold K; positivity
  let B := 1 + (4 / Real.exp 1) * K
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B, lt_of_lt_of_le zero_lt_one hB, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8, hlog.eventually_ge_atTop 1,
    tendsto_coverRate.eventually (gt_mem_nhds (show 0 < l ^ 2 / 2048 by positivity)),
    tendsto_coverRate.eventually (gt_mem_nhds (show 0 < l ^ 3 / 32 by positivity)),
    tendsto_coverRate.eventually (gt_mem_nhds (show 0 < (1 - (1 + h) / 2) / 16 by linarith))]
    with n hn hlogn hsmall₁ hsmall₂ hsmall₃
  let η := coverRate n
  let a := √(η * √(n : ℝ))
  have hnr : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hη : 0 < η := by
    unfold η coverRate
    have : 0 < Real.log n := by linarith
    positivity
  have ha : 0 < a := by unfold a; positivity
  have ha₂ : a ^ 2 = η * √(n : ℝ) := Real.sq_sqrt (by positivity)
  have hrate : a ^ 2 / √(n : ℝ) = η := by
    rw [ha₂, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hn₀).ne']
  have hηa : η * a ^ 2 = Real.log n := by
    rw [ha₂, ← mul_assoc, ← sq]
    exact coverRate_sq_mul_sqrt (by linarith)
  have hlow : 1 ≤ η * a ^ 2 := hηa.trans_ge hlogn
  have hδ : K * η ≤ 1 / 2 := by
    unfold K
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < l ^ 2)]
    change η < _ at hsmall₁
    linarith
  have hlu : 64 ≤ l ^ 2 * a ^ 2 := by
    change η < _ at hsmall₁
    nlinarith only [hlow, mul_le_mul_of_nonneg_right hsmall₁.le (sq_nonneg a)]
  have hz : a ^ 2 / (n : ℝ) ≤ η := by
    rw [← hrate]
    have hsn := Real.one_le_sqrt.mpr (show 1 ≤ (n : ℝ) by linarith)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [Real.sq_sqrt hn₀.le])
  have ha' : a ^ 2 ≤ (n : ℝ) := by
    apply (div_le_one hn₀).mp
    exact hz.trans (hsmall₃.le.trans (by linarith))
  have hexp : Real.exp (-Real.log n) ≤ B * η := by
    rw [Real.exp_neg, Real.exp_log hn₀]
    apply le_trans _ (le_mul_of_one_le_left hη.le hB)
    rw [inv_le_iff_one_le_mul₀' hn₀, mul_comm]
    exact hlow.trans (mul_le_mul_of_nonneg_left ha' hη.le)
  refine ⟨a, K * η, by
    refine ⟨by omega, ?_, ha, ?_, by positivity, hδ, hrate, hsmall₃.le,
      threshold_bounds hnr hl hh (hz.trans hsmall₃.le), ?_, ?_, ?_⟩
    · nlinarith only [hlu, mul_le_mul_of_nonneg_left ha' (sq_nonneg l)]
    · nlinarith [show 0 < l * a by positivity, sq_nonneg (l * a + 8)]
    · have heq : -(K * η) * (l * a / 8) ^ 2 / 4 = -4 * Real.log n := by
        rw [← hηa]
        unfold K
        field_simp
        ring
      rw [heq]
      apply (mul_le_of_le_one_left (Real.exp_nonneg _) (by norm_num)).trans
      exact (Real.exp_le_exp.mpr (by linarith : -4 * Real.log n ≤ -Real.log n)).trans hexp
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hη.le
    · apply le_trans _ hexp
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, ← hηa]
      exact mul_le_mul_of_nonneg_right hsmall₂.le (sq_nonneg _)⟩

end AWGN.Tangent
