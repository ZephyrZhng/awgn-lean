import AWGN.RaySuccess
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform comparison with a fractional moment

Pointwise convergence of the rescaled cone probabilities implies uniform
convergence on compact positive intervals by monotonicity. Near zero both
functions are small. Beyond a large cutoff their ratios to the argument
are small by concavity. The resulting affine error bound integrates to a
uniform constant because the endpoint of a Voronoi ray has unit mean.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology

namespace AWGN.Ray
open Cone

variable {n m : ℕ} {q s δ : ℝ} {M : ℕ → ℕ}

private def ratio (n m : ℕ) (q t : ℝ) : ℝ := g n m q t / g n m q 1

private theorem denominator_pos [NeZero m] (hn : 2 ≤ n) (q : ℝ) : 0 < g n m q 1 :=
  g_pos hn q ⟨zero_lt_one, by exact_mod_cast (NeZero.pos m)⟩

private theorem ratio_mono [NeZero m] (hn : 2 ≤ n) (q : ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ m) : ratio n m q x ≤ ratio n m q y := by
  apply div_le_div_of_nonneg_right _ (denominator_pos hn q).le
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hxy) (gPrime_pos _ _ _ _).le).trans
    (secants hn q hx hxy hy).1)

private theorem ratio_nonneg [NeZero m] (hn : 2 ≤ n) (q : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) m) : 0 ≤ ratio n m q x := by
  simpa [ratio] using ratio_mono hn q le_rfl hx.1 hx.2

private theorem decreasing_quotient [NeZero m] (hn : 2 ≤ n) (q : ℝ) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ m) :
    ratio n m q y / y ≤ ratio n m q x / x := by
  have h₁ := (secants hn q le_rfl hx.le (hxy.trans hy)).1
  rw [sub_zero, g_zero, sub_zero] at h₁
  have h₂ := (secants hn q hx.le hxy hy).2
  unfold ratio
  rw [div_right_comm, div_right_comm (g n m q x)]
  apply div_le_div_of_nonneg_right _ (denominator_pos hn q).le
  rw [div_le_div_iff₀ (hx.trans_le hxy) hx]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left h₂ hx.le]

private theorem locally_uniform (hM : Tendsto M atTop atTop) (hs : 0 < s)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => ratio n (M n) q t) atTop (𝓝 (t^s))) :
    TendstoLocallyUniformlyOn (fun n => ratio n (M n) q) (fun x => x^s) atTop (Ioi 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  change 0 < x at hx
  have hc := Metric.tendsto_nhds.mp ((Real.continuous_rpow_const hs.le).tendsto x)
    (ε/3) (by positivity)
  obtain ⟨l, hl, hl'⟩ := (((lt_mem_nhds hx).and hc).filter_mono
    (nhdsWithin_le_nhds (s := Iio x)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨r, hrx, hr⟩ := ((hc.filter_mono
    (nhdsWithin_le_nhds (s := Ioi x))).and self_mem_nhdsWithin).exists
  have h₁ : 0 < l := hl.1
  have h₂ : l < x := hl'
  have h₃ : x < r := hr
  refine ⟨Ioo l r ∩ {y | dist (y^s) (x^s) < ε/3},
    mem_nhdsWithin_of_mem_nhds (inter_mem (Ioo_mem_nhds h₂ h₃) hc), ?_⟩
  filter_upwards [eventually_ge_atTop 2, hM.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hM).eventually (eventually_ge_atTop r),
    Metric.tendsto_nhds.mp (hlim l h₁) (ε/3) (by positivity),
    Metric.tendsto_nhds.mp (hlim r (hx.trans h₃)) (ε/3) (by positivity)]
    with n hn hm hmr hl₁ hr₁
  haveI : NeZero (M n) := ⟨hm.ne'⟩
  rintro y ⟨hy, hxy⟩
  have hlo := ratio_mono hn q h₁.le hy.1.le (hy.2.le.trans hmr)
  have hhi := ratio_mono hn q (h₁.trans hy.1).le hy.2.le hmr
  have hxl := hl.2
  simp only [mem_setOf_eq, Real.dist_eq, abs_sub_lt_iff] at hxy hl₁ hr₁ hxl hrx ⊢
  constructor <;> linarith

private theorem affine_error (hM : Tendsto M atTop atTop) (hs : 0 < s) (hs' : s < 1)
    (hlim : ∀ t : ℝ, 0 < t → Tendsto (fun n => ratio n (M n) q t) atTop (𝓝 (t^s)))
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) (M n),
      |ratio n (M n) q x - x^s| ≤ δ + δ*x := by
  have hl := (Real.continuous_rpow_const hs.le).tendsto (0:ℝ)
  rw [Real.zero_rpow hs.ne'] at hl
  have hu₀ : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hu'⟩ := (hu₀.and
    ((hl.eventually_lt_const hδ).filter_mono nhdsWithin_le_nhds)).exists
  have hr : Tendsto (fun x : ℝ => x ^ (s-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hs')
  obtain ⟨w, huw, hw'⟩ :=
    ((eventually_gt_atTop u).and (hr.eventually_lt_const hδ)).exists
  have hw := hu.trans huw
  have ht := hw'
  rw [Real.rpow_sub_one hw.ne'] at ht
  have hcomp := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_Icc (a := u) (b := w))).mp
    ((locally_uniform hM hs hlim).mono (fun _ hx => hu.trans_le hx.1))
  filter_upwards [eventually_ge_atTop 2, hM.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hM).eventually (eventually_ge_atTop w),
    (hlim u hu).eventually_le_const hu', ((hlim w hw).div_const w).eventually_le_const ht,
    Metric.tendstoUniformlyOn_iff.mp hcomp δ hδ] with n hn hm hmw h₁ h₂ hc x hx
  haveI : NeZero (M n) := ⟨hm.ne'⟩
  have hA := ratio_nonneg hn q hx
  have hB := Real.rpow_nonneg hx.1 s
  have hδx := mul_nonneg hδ.le hx.1
  rcases le_or_gt x u with hu₀ | hu₀
  · have ha := (ratio_mono hn q hx.1 hu₀ (huw.le.trans hmw)).trans h₁
    have hb := (Real.rpow_le_rpow hx.1 hu₀ hs.le).trans hu'.le
    rw [abs_le]
    constructor <;> linarith only [hA, hB, ha, hb, hδx]
  rcases le_or_gt x w with hw₀ | hw₀
  · have hh := hc x ⟨hu₀.le, hw₀⟩
    rw [Real.dist_eq, abs_sub_comm] at hh
    exact hh.le.trans (le_add_of_nonneg_right hδx)
  have hpos := hw.trans hw₀
  have ha := (div_le_iff₀ hpos).mp
    ((decreasing_quotient hn q hw hw₀.le hx.2).trans h₂)
  have hb := (Real.rpow_le_rpow_of_nonpos hw hw₀.le (sub_nonpos.mpr hs'.le)).trans hw'.le
  rw [Real.rpow_sub_one hpos.ne', div_le_iff₀ hpos] at hb
  rw [abs_le]
  constructor <;> linarith only [hA, hB, ha, hb, hδ]

private theorem integrable_power [NeZero n] [NeZero m] (v : Fin m → Direction n)
    (hs : 0 < s) : Integrable (fun b => b^s) (law v) := by
  refine Integrable.of_bound (Real.continuous_rpow_const hs.le).aestronglyMeasurable
    ((m:ℝ)^s) ?_
  filter_upwards [ae_mem v] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hb.1 s)]
  exact Real.rpow_le_rpow hb.1 hb.2 hs.le

/-- Uniform conversion of the cone success ratio to a fractional moment.
No rate condition beyond growth of the message count and pointwise
convergence of the cone ratios is used in this step. -/
theorem comparison (hM : Tendsto M atTop atTop) (hq : 0 < q) (hs : 0 < s) (hs' : s < 1)
    (hlim : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => g n (M n) q t / g n (M n) q 1) atTop (𝓝 (t^s)))
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] [NeZero (M n)], ∀ v : Fin (M n) → Direction n,
      Function.Injective v →
      |(1 - (Channel.nearestCode (fun i ↦ √(n * q) • (v i : Space n))).averageError) /
        g n (M n) q 1 - (∫ b, b^s ∂law v)| ≤ δ := by
  filter_upwards [eventually_ge_atTop 2, affine_error hM hs hs' hlim (half_pos hδ)]
    with n hn h _ _ v hv
  rw [success_eq hn hq v hv, ← integral_div,
    ← integral_sub ((integrable_g hn q v).div_const _) (integrable_power v hs)]
  have hi : Integrable (fun b => |ratio n (M n) q b - b^s|) (law v) :=
    (((integrable_g hn q v).div_const _).sub (integrable_power v hs)).abs
  have hj : Integrable (fun b => δ/2 + δ/2*b) (law v) :=
    (integrable_const _).add ((integrable_id v).const_mul _)
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi hj ?_).trans ?_)
  · filter_upwards [ae_mem v] with b hb
    exact h b hb
  · rw [integral_add (integrable_const _) ((integrable_id v).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, mean_eq_one hn v hv, mul_one,
      add_halves]

end AWGN.Ray
