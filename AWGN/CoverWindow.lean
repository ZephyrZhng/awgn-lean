import AWGN.CapRate
import AWGN.Covered

/-!
# Locating the moving cap quantile

For all sizes in a bounded log-window and all masses between `1/n` and
`log n`, the quantile eventually lies between *any* pair of fixed interior
points flanking the typical cosine. Thus the uniformity in the number and
heights of the caps in the partial covering theorem applies here.
-/

noncomputable section
open Filter Set
open scoped Real Topology
namespace AWGN.Cone
open Channel

variable {P : ℝ}

theorem capRate_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    capRate a < capRate b := by
  have h := Real.log_lt_log (show 0 < 1-b^2 by nlinarith)
    (show 1-b^2 < 1-a^2 by nlinarith)
  unfold capRate
  linarith

theorem window_size (hP : 0 < P) (ε D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → |Real.log M - coneCenter n P ε| ≤ D →
      Real.log n ≤ M := by
  filter_upwards [Scalar.eventually_log_le_coneCenter hP ε D,
    eventually_gt_atTop 0] with n hn hn' M hm hw
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hm₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have h : (n:ℝ) ≤ M := (Real.log_le_log_iff hn₀ hm₀).mp (by linarith [(abs_le.mp hw).1])
  linarith [Real.log_le_sub_one_of_pos hn₀]

theorem window_log {n : ℕ} {t : ℝ} (hn : 0 < (n:ℝ))
    (ht : t ∈ Icc (1/(n:ℝ)) (Real.log n)) : |Real.log t| ≤ Real.log n := by
  have hl := Real.log_le_log (by positivity) ht.1
  rw [Real.log_div one_ne_zero hn.ne', Real.log_one, zero_sub] at hl
  exact abs_le.mpr ⟨hl, Real.log_le_log (lt_of_lt_of_le (by positivity) ht.1)
    (ht.2.trans (by linarith [Real.log_le_sub_one_of_pos hn]))⟩

theorem quantile_window (hP : 0 < P) (ε D : ℝ) {l h : ℝ}
    (hl : 0 < l) (hl' : l < typicalCosine P) (hh : typicalCosine P < h) (hh' : h < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → |Real.log M - coneCenter n P ε| ≤ D →
      ∀ t ∈ Icc (1/(n:ℝ)) (Real.log n), capQuantile n (t / M) ∈ Icc l h := by
  have ht := typicalCosine_mem hP
  have hl₁ := hl'.trans ht.2
  have hh₀ := ht.1.trans hh
  have hL := tendsto_capRate hl hl₁
  have hH := tendsto_capRate hh₀ hh'
  have hC := tendsto_coneCenter_div P ε
  have hR := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop D).add tendsto_log_nat_div
  simp only [zero_add] at hR
  have h₁ := hL.eventually_lt (hC.sub hR)
    (by rw [sub_zero, ← typical_rate hP]; exact capRate_lt hl hl' ht.2)
  have h₂ := (hC.add hR).eventually_lt hH
    (by rw [add_zero, ← typical_rate hP]; exact capRate_lt ht.1 hh hh')
  filter_upwards [h₁, h₂, window_size hP ε D, eventually_ge_atTop 2] with n hn₁ hn₂ hs hn
  intro M hm hw t ht'
  haveI : NeZero M := ⟨hm.ne'⟩
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₀ : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht'.1
  have hq := area_fraction_mem (show t ∈ Icc (0:ℝ) M from ⟨ht₀.le, ht'.2.trans (hs M hm hw)⟩)
  have hlog := abs_le.mp (window_log hn₀ ht')
  simp only [← add_div, ← sub_div, div_lt_div_iff_of_pos_right hn₀] at hn₁ hn₂
  have hq₀ := div_pos ht₀ hm₀
  constructor
  · rw [← (strictAntiOn_capArea hn).le_iff_ge (capQuantile_mem hn hq)
      (show l ∈ Icc (-1:ℝ) 1 from ⟨by linarith,hl₁.le⟩), capArea_capQuantile hn hq,
      ← Real.log_le_log_iff hq₀ (Scalar.capArea_pos (by omega) hl₁),
      Real.log_div ht₀.ne' hm₀.ne']
    linarith [hlog.2, (abs_le.mp hw).1]
  · rw [← capArea_le_iff_capQuantile_le hn (show h ∈ Icc (-1:ℝ) 1 from
      ⟨by linarith,hh'.le⟩) hq, ← Real.log_le_log_iff (Scalar.capArea_pos (by omega) hh') hq₀,
      Real.log_div ht₀.ne' hm₀.ne']
    linarith [hlog.1, (abs_le.mp hw).2]

theorem gap_middle (hP : 0 < P) (ε D : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D → ∀ (v : Fin M → Direction n),
      ∀ t ∈ Icc (1/(n:ℝ)) (Real.log n),
        covered v t - baseline M t ≤ A * coverRate n * (t+t^2) := by
  obtain ⟨ha,hb⟩ := typicalCosine_mem hP
  obtain ⟨l, hl, hl'⟩ := exists_between ha
  obtain ⟨h, hh, hh'⟩ := exists_between hb
  obtain ⟨A,hA,hc⟩ := coveringUpper l h hl (hl'.trans hh) hh'
  refine ⟨A,hA,?_⟩
  filter_upwards [quantile_window hP ε D hl hl' hh hh', hc, window_size hP ε D,
    eventually_ge_atTop 2] with n hq hcov hs hn
  intro M _ hw v t ht
  have hm := NeZero.pos M
  have ht' : t ∈ Icc (0:ℝ) M :=
    ⟨le_trans (by positivity) ht.1, ht.2.trans (hs M hm hw)⟩
  have hb' := hcov M hm v (fun _ => capQuantile n (t/M)) (fun _ => hq M hm hw t ht)
  rw [total_quantile hn ht'] at hb'
  rw [covered_eq hn v ht']
  linarith [baseline_ge ht']

end AWGN.Cone
