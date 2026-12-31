import AWGN.ConeFunction
import AWGN.SlopeWindow

/-!
# Curvature on a fixed interval

Only a positive lower bound is needed for the shape theorem. At the
midpoint, the difference of the two secants is controlled by the strict
concavity of log. This keeps the length of both secants fixed.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology
namespace AWGN.Shape
open Channel Cone Scalar
variable {P ε u w : ℝ}

theorem fixed_area (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ 2 →
      |g n M P t - (1 - ε - slope n P ε * (Real.log M - coneCenter n P ε - Real.log t))| ≤
        δ * slope n P ε := by
  let K := 2 + |Real.log t|
  obtain ⟨C,hC,ha⟩ := scalarEstimate hP hε 1 zero_lt_one
  have hsmall := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop
    (C*(1+K^2))
  have hp := mul_pos hδ (div_pos (coefficient_pos hP ε) (alpha_pos hP))
  filter_upwards [ha, eventually_log_ge K, eventually_log_ge t, window_size hP ε 2,
    hsmall.eventually_lt_const hp, eventually_ge_atTop 2] with n hs hk ht' hw hb hn
  intro _ M _ hm
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let s := Real.log M - coneCenter n P ε - Real.log t
  have hs' : |s| ≤ K := (abs_sub _ _).trans (add_le_add_left hm _)
  have hx := hs s (by rw [one_mul]; exact hs'.trans hk)
  have he : Real.log (M/t) = coneCenter n P ε + s := by
    rw [Real.log_div hM.ne' ht.ne']; unfold s; ring
  rw [g_eq_cdf hn hP (show t ∈ Ioc (0:ℝ) M from
    ⟨ht,ht'.trans (hw M (NeZero.pos M) hm)⟩), he]
  change |1 - angularCDF n P _ - (1 - ε - slope n P ε * s)| ≤ _
  rw [show 1 - angularCDF n P (coneCenter n P ε + s) - (1 - ε - slope n P ε * s) =
    -(angularCDF n P (coneCenter n P ε + s) - (ε + slope n P ε * s)) by ring, abs_neg]
  refine hx.trans ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs' 2
  rw [sq_abs] at hsq
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hsq 1) hn₀.le) hC).trans ?_
  rw [slope_form hP, ← mul_div_assoc, ← mul_div_assoc]
  have hd := div_le_div_of_nonneg_right hb.le (Real.sqrt_nonneg (n:ℝ))
  simpa only [Function.comp_apply, div_div, ← sq, Real.sq_sqrt hn₀.le] using hd

theorem curvature_pos (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (hu : 0 < u) (huw : u < w) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ 2 →
      b * slope n P ε ≤ (curvature n M P).real (Icc u w) := by
  let a := (u+w)/2
  have ha : u < a := by unfold a; linarith
  have haw : a < w := by unfold a; linarith
  have h₁ := hu.trans ha
  have h₂ := hu.trans huw
  let L := 2 * Real.log a - Real.log u - Real.log w
  have hL : 0 < L := by
    have h := Real.log_lt_log (mul_pos hu h₂)
      (show u*w < a*a by unfold a; nlinarith [sq_pos_of_pos (sub_pos.mpr huw)])
    rw [Real.log_mul hu.ne' h₂.ne', Real.log_mul h₁.ne' h₁.ne'] at h
    unfold L
    linarith
  have hd : 0 < L/8 := by positivity
  have hd' := sub_pos.mpr huw
  refine ⟨L/(w-u), by positivity, ?_⟩
  filter_upwards [fixed_area hP hε hu hd, fixed_area hP hε h₁ hd, fixed_area hP hε h₂ hd,
    window_size hP ε 2, eventually_log_ge w, eventually_ge_atTop 2] with n hu' ha' hw' hs hl hn
  intro _ M _ hm
  have hw := hl.trans (hs _ (NeZero.pos M) hm)
  have hl' := (secants hn P hu.le ha.le (haw.le.trans hw)).2
  have hr' := (secants hn P h₁.le haw.le hw).1
  have h₃ := (abs_le.mp (hu' M hm)).2
  have h₄ := (abs_le.mp (ha' M hm)).1
  have h₅ := (abs_le.mp (hw' M hm)).2
  rw [curvature_Icc hn P hu.le huw.le hw, div_mul_eq_mul_div, div_le_iff₀ hd']
  unfold L at *
  rw [show w-a = (w-u)/2 by unfold a; ring] at hr'
  rw [show a-u = (w-u)/2 by unfold a; ring] at hl'
  linarith only [hl', hr', h₃, h₄, h₅]

end AWGN.Shape
