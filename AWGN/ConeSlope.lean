import AWGN.ConeLaw
import AWGN.ConeMeasure

/-!
# A dyadic bound on the curvature tail

The area density is decreasing. Its integral from half an area to that
area therefore controls its value at the right endpoint. The change of
variables from area to log area turns this into a fixed-width CDF increment.
-/

noncomputable section

open MeasureTheory Set

namespace AWGN.Cone

/-- Integrating a decreasing density on the right half of `[0,q]` gives
a lower bound in terms of its right endpoint value. -/
private theorem dyadic {D : ℝ → ℝ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousOn D (Icc (0 : ℝ) 1)) (hd : AntitoneOn D (Icc (0 : ℝ) 1)) :
    q * D q ≤ 2 * ((∫ s in Icc 0 q, D s) - ∫ s in Icc 0 (q / 2), D s) := by
  have ha : 0 ≤ q / 2 := by linarith [hq.1]
  have hb : q / 2 ≤ q := by linarith [hq.1]
  have hi₁ : IntervalIntegrable D volume 0 (q / 2) :=
    (hc.mono (Icc_subset_Icc_right (hb.trans hq.2))).intervalIntegrable_of_Icc ha
  have hi₂ : IntervalIntegrable D volume (q / 2) q :=
    (hc.mono (Icc_subset_Icc ha hq.2)).intervalIntegrable_of_Icc hb
  have hbound : (∫ _ in q / 2..q, D q) ≤ ∫ s in q / 2..q, D s :=
    intervalIntegral.integral_mono_on hb intervalIntegrable_const hi₂
      fun s hs => hd ⟨ha.trans hs.1, hs.2.trans hq.2⟩ hq hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hq.1, ← intervalIntegral.integral_of_le ha,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  linarith only [hbound]

/-- Bound the mass of the curvature measure above `t` using only the
angular CDF at two thresholds separated by `log 2`. -/
theorem curvature_slope {n M : ℕ} [NeZero n] [NeZero M] {P t : ℝ}
    (hn : 2 ≤ n) (hP : 0 < P) (ht : t ∈ Ioc (0 : ℝ) M) :
    t * (curvature n M P).real (Icc t M) ≤
      2 * (Scalar.angularCDF n P (Real.log (M / t) + Real.log 2) -
        Scalar.angularCDF n P (Real.log (M / t))) := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hq : t / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1.le hM.le, (div_le_one hM).mpr ht.2⟩
  have ht' : t / 2 ∈ Ioc (0 : ℝ) M := by
    constructor <;> linarith [ht.1, ht.2]
  have hlog : Real.log (M / t) + Real.log 2 = Real.log (M / (t / 2)) := by
    rw [← Real.log_mul (div_pos hM ht.1).ne' (by norm_num), div_div_eq_mul_div, div_mul_eq_mul_div]
  have hmono : AntitoneOn (fun q => weight n P (capQuantile n q)) (Icc 0 1) :=
    fun _ hx _ hy h => monotone_weight n P ((strictAntiOn_capQuantile hn).antitoneOn hx hy h)
  rw [curvature_tail hn P ⟨ht.1.le, ht.2⟩, hlog, angularCDF_log_div hn hP hM ht',
    angularCDF_log_div hn hP hM ht, sub_sub_sub_cancel_left,
    show t / 2 / (M : ℝ) = t / M / 2 by ring]
  apply (mul_le_mul_of_nonneg_left (sub_le_self _ (gPrime_pos n M P M).le) ht.1.le).trans
  rw [gPrime, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact dyadic hq (continuousOn_area_density hn P) hmono

end AWGN.Cone
