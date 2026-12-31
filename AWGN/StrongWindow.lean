import AWGN.CoverWindow

/-!
# Quantiles at a fixed exponential rate
-/

noncomputable section
open Filter Set
open scoped Topology Real
namespace AWGN.Strong
open Channel

def power (P s : ℝ) := P * (1-s)^2 / (1 - P/(1+P)*s)

variable {P : ℝ} {M : ℕ → ℕ}

theorem eventually_size (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (capacity P))) (v : ℝ) :
    ∀ᶠ n in atTop, v < (M n:ℝ) := by
  have hc : 0 < capacity P := half_pos (Real.log_pos (by linarith))
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
    (max v 0)).eventually_lt hM hc
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hl := (div_lt_div_iff_of_pos_right hn₀).mp hn
  have hm : 0 < (M n:ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (Nat.cast_nonneg _), Real.log_zero] at hl
    exact (not_lt_of_ge (le_max_right _ _)) hl
  linarith [le_max_left v 0, Real.log_le_sub_one_of_pos hm]

theorem quantile_squeeze (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (capacity P)))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) {l h : ℝ}
    (hl : 0 < l) (hl' : l < typicalCosine P) (hh : typicalCosine P < h) (hh' : h < 1) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc u v, capQuantile n (t / M n) ∈ Icc l h := by
  have ht := typicalCosine_mem hP
  have hl₁ := hl'.trans ht.2
  have hh₀ := ht.1.trans hh
  have hc (x : ℝ) := hM.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (Real.log x))
  have h₁ := (tendsto_capRate hl hl₁).eventually_lt (hc v)
    (by rw [sub_zero, ← typical_rate hP]; exact Cone.capRate_lt hl hl' ht.2)
  have h₂ := (hc u).eventually_lt (tendsto_capRate hh₀ hh')
    (by rw [sub_zero, ← typical_rate hP]; exact Cone.capRate_lt ht.1 hh hh')
  filter_upwards [h₁, h₂, eventually_size hP hM v, eventually_ge_atTop 2] with n hn₁ hn₂ hs hn
  intro t ht'
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (M n:ℝ) := hu.trans (huv.trans hs)
  haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp hm₀).ne'⟩
  have ht₀ := hu.trans_le ht'.1
  have hq := Cone.area_fraction_mem (show t ∈ Icc (0:ℝ) (M n) from ⟨ht₀.le, ht'.2.trans hs.le⟩)
  simp only [← sub_div, div_lt_div_iff_of_pos_right hn₀] at hn₁ hn₂
  have hq₀ := div_pos ht₀ hm₀
  constructor
  · rw [← (strictAntiOn_capArea hn).le_iff_ge (capQuantile_mem hn hq)
      (show l ∈ Icc (-1:ℝ) 1 from ⟨by linarith,hl₁.le⟩), capArea_capQuantile hn hq,
      ← Real.log_le_log_iff hq₀ (Scalar.capArea_pos (by omega) hl₁),
      Real.log_div ht₀.ne' hm₀.ne']
    linarith [Real.log_le_log ht₀ ht'.2]
  · rw [← capArea_le_iff_capQuantile_le hn (show h ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith,hh'.le⟩) hq, ← Real.log_le_log_iff (Scalar.capArea_pos (by omega) hh') hq₀,
      Real.log_div ht₀.ne' hm₀.ne']
    linarith [Real.log_le_log hu ht'.1]

theorem quantile_uniform (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (capacity P)))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc u v,
      |capQuantile n (t / M n) - √(P / (1+P))| < δ := by
  intro δ hd
  obtain ⟨ha,hb⟩ := typicalCosine_mem hP
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt ha (sub_lt_self (typicalCosine P) hd))
  obtain ⟨h,hh,hh'⟩ := exists_between (lt_min hb (lt_add_of_pos_right (typicalCosine P) hd))
  filter_upwards [quantile_squeeze hP hM hu huv (max_lt_iff.mp hl).1 hl' hh
    (lt_min_iff.mp hh').1] with n hn t ht
  change |capQuantile n (t / M n) - typicalCosine P| < δ
  exact abs_lt.mpr ⟨by linarith [(max_lt_iff.mp hl).2, (hn t ht).1],
    by linarith [(lt_min_iff.mp hh').2, (hn t ht).2]⟩

end AWGN.Strong
