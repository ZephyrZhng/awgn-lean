import AWGN.ShapeError
import AWGN.ShapeSlope
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Local uniformity of the optimal coverage profile

A small weighted error gives a good point in every fixed positive interval.
Monotonicity then traps the entire graph on a neighborhood of each point
between two nearby values. This argument works at zero, and does not
require distinct centers for the coverage conclusion.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace AWGN.Shape
open Channel Cone
variable {P ε : ℝ}
variable {d M : ℕ → ℕ} [∀ k, NeZero (d k)] [∀ k, NeZero (M k)]

private def profile (t : ℝ) := 1 - Real.exp (-t)

private theorem continuous_profile : Continuous profile := by unfold profile; fun_prop

private theorem monotone_covered {n m : ℕ} [NeZero n] (v : Fin m → Direction n) :
    Monotone (covered v) := by
  intro a b hab
  exact measureReal_mono fun _ ⟨i,hi⟩ ↦ ⟨i, hi.trans hab⟩

private theorem baseline_mono {m : ℕ} {s t : ℝ} (h : s ≤ t) (ht : t ≤ m)
    [NeZero m] : baseline m s ≤ baseline m t := by
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)).mpr ht))
  exact sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity)) _

omit [∀ k, NeZero (M k)] in
private theorem baseline_limit (hM : Tendsto M atTop atTop) (t : ℝ) :
    Tendsto (fun k ↦ baseline (M k) t) atTop (𝓝 (profile t)) := by
  simpa only [Function.comp_def, profile, baseline, neg_div, sub_eq_add_neg] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.tendsto_one_add_div_pow_exp (-t)).comp hM)

private theorem from_right (v : ∀ k, Fin (M k) → Direction (d k)) (hM : Tendsto M atTop atTop)
    (hnear : ∀ u w : ℝ, 0 < u → u < w → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∃ t ∈ Icc u w, |covered (v k) t - baseline (M k) t| < η)
    {x a : ℝ} (hx : 0 ≤ x) (ha : profile x < a) :
    ∃ r : ℝ, x < r ∧ ∀ᶠ k in atTop, covered (v k) r < a := by
  have hr : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  have he := (continuous_profile.tendsto x).eventually_lt_const ha
  obtain ⟨w, hxw, hw⟩ := (hr.and (he.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r, hxr, hrw⟩ := exists_between hxw
  let η := (a - profile w) / 2
  have hη : 0 < η := by unfold η; linarith
  have hη' : profile w < a - η := by unfold η; linarith
  refine ⟨r, hxr, ?_⟩
  have hM' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hM
  filter_upwards [hnear r w (hx.trans_lt hxr) hrw η hη,
    (baseline_limit hM w).eventually_lt_const hη', hM'.eventually (eventually_ge_atTop w)]
      with k hk hb hmk
  obtain ⟨t, hrt, ht⟩ := hk
  refine (monotone_covered (v k) hrt.1).trans_lt ?_
  linarith only [hb, baseline_mono hrt.2 hmk, (abs_sub_lt_iff.mp ht).1]

private theorem from_left (v : ∀ k, Fin (M k) → Direction (d k)) (hM : Tendsto M atTop atTop)
    (hnear : ∀ u w : ℝ, 0 < u → u < w → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∃ t ∈ Icc u w, |covered (v k) t - baseline (M k) t| < η)
    {x a : ℝ} (hx : 0 ≤ x) (ha : a < profile x) :
    ∃ r : ℝ, r < x ∧ ∀ᶠ k in atTop, a < covered (v k) r := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [profile] at ha
    exact ⟨-1, by norm_num, Eventually.of_forall fun k ↦ ha.trans_le measureReal_nonneg⟩
  have hr : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨u, hux, hu, hu'⟩ := (hr.and (((lt_mem_nhds h).and
    ((continuous_profile.tendsto x).eventually_const_lt ha)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨r, hur, hrx⟩ := exists_between hux
  let η := (profile u - a) / 2
  have hη : 0 < η := by unfold η; linarith
  refine ⟨r, hrx, ?_⟩
  have hM' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hM
  filter_upwards [hnear u r hu hur η hη, hM'.eventually (eventually_ge_atTop r)] with k hk hmk
  obtain ⟨t, hrt, ht⟩ := hk
  refine lt_of_lt_of_le ?_ (monotone_covered (v k) hrt.2)
  have hb : profile u ≤ baseline (M k) u := baseline_ge ⟨hu.le, hur.le.trans hmk⟩
  linarith only [hb, baseline_mono hrt.1 (hrt.2.trans hmk), (abs_sub_lt_iff.mp ht).2, hη,
    show 2 * η = profile u - a by unfold η; ring]

private theorem uniform_of_close (v : ∀ k, Fin (M k) → Direction (d k))
    (hM : Tendsto M atTop atTop)
    (hnear : ∀ u w : ℝ, 0 < u → u < w → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∃ t ∈ Icc u w, |covered (v k) t - baseline (M k) t| < η) :
    TendstoLocallyUniformlyOn (fun k ↦ covered (v k)) profile atTop (Ici 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ x hx
  obtain ⟨l, hl, hl'⟩ := from_left v hM hnear hx (show profile x - δ/2 < profile x by linarith)
  obtain ⟨r, hr, hr'⟩ := from_right v hM hnear hx (show profile x < profile x + δ/2 by linarith)
  have hcont := Metric.tendsto_nhds.mp (continuous_profile.tendsto x) (δ/2) (by positivity)
  refine ⟨Ioo l r ∩ {y | dist (profile y) (profile x) < δ/2},
    mem_nhdsWithin_of_mem_nhds (inter_mem (Ioo_mem_nhds hl hr) hcont), ?_⟩
  filter_upwards [hl', hr'] with k h₁ h₂
  rintro y ⟨hy, hxy⟩
  rw [mem_setOf_eq] at hxy
  rw [Real.dist_eq, abs_sub_lt_iff] at hxy ⊢
  constructor
  · linarith only [hxy.1, h₁, monotone_covered (v k) hy.1.le]
  · linarith only [hxy.2, h₂, monotone_covered (v k) hy.2.le]

/-- Local uniform convergence of the covered fraction. The blocklengths
can follow any sequence tending to infinity. -/
theorem coverage (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (hd : Tendsto d atTop atTop)
    (v : ∀ k, Fin (M k) → Direction (d k))
    (hsize : Tendsto (fun k ↦ Real.log (M k) - center (d k) P ε) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, achieves P ε (v k)) :
    TendstoLocallyUniformlyOn (fun k ↦ covered (v k))
      (fun t ↦ 1 - Real.exp (-t)) atTop (Ici 0) := by
  have hsize' := hsize.abs
  rw [abs_zero] at hsize'
  have hwin := hsize'.eventually_lt_const zero_lt_one
  have hM : Tendsto (fun k ↦ (M k : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd))
    filter_upwards [hd.eventually (window_size hP ε 2), hwin] with k hk hw
    exact hk (M k) (NeZero.pos _) (window hw.le)
  apply uniform_of_close v ((tendsto_natCast_atTop_iff (R := ℝ)).mp hM)
  intro u w hu huw η hη
  obtain ⟨b, hb, hcurv⟩ := curvature_pos hP hε hu huw
  obtain ⟨A, _, hA⟩ := weighted_error hP hε
  have hsmall := ((tendsto_remainder.comp hd).const_mul A).add hsize'
  rw [mul_zero, zero_add] at hsmall
  filter_upwards [hd.eventually (eventually_ge_atTop 2), hd.eventually hA,
    hd.eventually hcurv, hsmall.eventually_lt_const (mul_pos hb hη), hwin, he,
    hM.eventually (eventually_ge_atTop w)] with k hn ha hc hs hw hv hmk
  refine exists_close hn (v k) hu.le hmk hη (hc _ (window hw.le)) ?_
  have hp : 0 < Scalar.slope (d k) P ε := by
    rw [slope_form hP]
    exact div_pos (div_pos (Scalar.coefficient_pos hP ε) (Scalar.alpha_pos hP))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos _)))
  refine (ha _ hw.le _ hv).trans_lt ?_
  rw [mul_right_comm b]
  exact mul_lt_mul_of_pos_right hs hp

end AWGN.Shape
