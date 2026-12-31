import AWGN.ShapeCoverage
import AWGN.Ray

/-!
# Shape of decoding cells at the fourth-order threshold

Secant slopes of the coverage profile bound the probability that a
uniform tangent ray reaches a given area rank. Passing to the limit
between the left and right secants identifies the exponential law.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Real Topology

namespace AWGN.Shape
open Channel Cone

section
variable {n M : ℕ} [NeZero n] [NeZero M] {u w : ℝ}

private theorem integrable_min (v : Fin M → Direction n) (hu : 0 ≤ u) :
    Integrable (fun b ↦ min u b) (Ray.law v) := by
  refine Integrable.of_bound (by fun_prop) u ?_
  filter_upwards [Ray.ae_mem v] with b hb
  rw [Real.norm_of_nonneg (le_min hu hb.1)]
  exact min_le_left _ _

/-- Each secant of the covered fraction lies between the strict survival
probabilities at its two endpoints. Atoms are allowed. -/
theorem secant (hn : 2 ≤ n) (v : Fin M → Direction n) (hv : Function.Injective v)
    (hu : 0 ≤ u) (huw : u < w) :
    (Ray.law v).real (Ioi w) ≤ slope (covered v) u w ∧
      slope (covered v) u w ≤ (Ray.law v).real (Ioi u) := by
  have hw := hu.trans huw.le
  have h : Integrable (fun b ↦ min w b - min u b) (Ray.law v) :=
    (integrable_min v hw).sub (integrable_min v hu)
  have he (a : ℝ) : (Ray.law v).real (Ioi a) * (w - u) =
      ∫ b, (Ioi a).indicator (fun _ ↦ w - u) b ∂Ray.law v := by
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul]
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr huw), div_le_iff₀ (sub_pos.mpr huw),
    Ray.coverage_eq hn v hv hw, Ray.coverage_eq hn v hv hu,
    ← integral_sub (integrable_min v hw) (integrable_min v hu), he, he]
  constructor
  · refine integral_mono ((integrable_const _).indicator measurableSet_Ioi) h fun b ↦ ?_
    by_cases hb : w < b
    · rw [indicator_of_mem (show b ∈ Ioi w from hb), min_eq_left hb.le, min_eq_left (huw.trans hb).le]
    rw [indicator_of_notMem (show b ∉ Ioi w from hb)]
    exact sub_nonneg.mpr (min_le_min_right b huw.le)
  · refine integral_mono h ((integrable_const _).indicator measurableSet_Ioi) fun b ↦ ?_
    by_cases hb : u < b
    · rw [indicator_of_mem (show b ∈ Ioi u from hb), min_eq_left hb.le]
      exact sub_le_sub (min_le_left _ _) le_rfl
    rw [indicator_of_notMem (show b ∉ Ioi u from hb), min_eq_right (le_of_not_gt hb),
      min_eq_right ((le_of_not_gt hb).trans huw.le), sub_self]

end

variable {d M : ℕ → ℕ} [∀ k, NeZero (d k)] [∀ k, NeZero (M k)] {P ε : ℝ}

/-- Tail convergence for every nonnegative threshold, including zero. -/
theorem ray_tail (hd : Tendsto d atTop atTop) (v : ∀ k, Fin (M k) → Direction (d k))
    (hv : ∀ᶠ k in atTop, Function.Injective (v k))
    (hc : TendstoLocallyUniformlyOn (fun k ↦ covered (v k))
      (fun x ↦ 1 - Real.exp (-x)) atTop (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k ↦ (Ray.law (v k)).real (Ioi t)) atTop (𝓝 (Real.exp (-t))) := by
  let F := fun x : ℝ ↦ 1 - Real.exp (-x)
  have hder : HasDerivAt F (Real.exp (-t)) t := by
    simpa [F] using (hasDerivAt_id' t).neg.exp.const_sub 1
  have hsec (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Tendsto (fun k ↦ slope (covered (v k)) x y) atTop (𝓝 (slope F x y)) := by
    simp only [slope_def_field]
    exact ((hc.tendsto_at hy).sub (hc.tendsto_at hx)).div_const _
  rw [tendsto_order]
  constructor
  · intro a ha
    have hr : ∀ᶠ y in 𝓝[>] t, t < y := self_mem_nhdsWithin
    obtain ⟨y, hty, hy⟩ := (hr.and ((hder.tendsto_slope.eventually_const_lt ha).filter_mono
      (nhdsGT_le_nhdsNE t))).exists
    filter_upwards [hd.eventually (eventually_ge_atTop 2), hv,
      (hsec t y ht (ht.trans hty.le)).eventually_const_lt hy] with k hn hkv hs
    exact hs.trans_le (secant hn (v k) hkv ht hty).2
  · intro a ha
    rcases ht.eq_or_lt with h | h
    · subst t
      simp only [neg_zero, Real.exp_zero] at ha
      exact Eventually.of_forall fun k ↦ lt_of_le_of_lt measureReal_le_one ha
    have hl : ∀ᶠ y in 𝓝[<] t, y < t := self_mem_nhdsWithin
    obtain ⟨y, hyt, hy, hsy⟩ := (hl.and (((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).and
      ((hder.tendsto_slope.eventually_lt_const ha).filter_mono (nhdsLT_le_nhdsNE t)))).exists
    rw [slope_comm] at hsy
    filter_upwards [hd.eventually (eventually_ge_atTop 2), hv,
      (hsec y t hy.le ht).eventually_lt_const hsy] with k hn hkv hs
    exact (secant hn (v k) hkv hy.le hyt).1.trans_lt hs

/-- Convergence in distribution in the real CDF formulation. Here
convergence holds at every point of the limiting law. -/
theorem ray_cdf (hd : Tendsto d atTop atTop) (v : ∀ k, Fin (M k) → Direction (d k))
    (hv : ∀ᶠ k in atTop, Function.Injective (v k))
    (hc : TendstoLocallyUniformlyOn (fun k ↦ covered (v k))
      (fun x ↦ 1 - Real.exp (-x)) atTop (Ici 0)) (t : ℝ) :
    Tendsto (fun k ↦ cdf (Ray.law (v k)) t) atTop (𝓝 (cdf (expMeasure 1) t)) := by
  rw [cdf_expMeasure_eq zero_lt_one, one_mul]
  split
  next ht =>
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (ray_tail hd v hv hc ht)).congr ?_
    intro k
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, sub_sub_cancel]
  next ht =>
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr ?_
    intro k
    rw [cdf_eq_real, eq_comm]
    apply (measureReal_eq_zero_iff).mpr
    change (Ray.law (v k)) {b | b ≤ t} = 0
    have h : ∀ᵐ b ∂Ray.law (v k), ¬ b ≤ t :=
      (Ray.ae_mem (v k)).mono fun b hb hbt ↦ ht (hb.1.trans hbt)
    simpa only [not_not] using ae_iff.mp h

/-- The shape corollary for any sequence of spherical encoders with
distinct directions. Both hypotheses on the codebooks only need to
hold eventually. -/
theorem shape (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (hd : Tendsto d atTop atTop)
    (v : ∀ k, Fin (M k) → Direction (d k))
    (hv : ∀ᶠ k in atTop, Function.Injective (v k))
    (hsize : Tendsto (fun k ↦ Real.log (M k) - center (d k) P ε) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, achieves P ε (v k)) :
    TendstoLocallyUniformlyOn (fun k ↦ covered (v k))
      (fun t ↦ 1 - Real.exp (-t)) atTop (Ici 0) ∧
    ∀ t : ℝ, Tendsto (fun k ↦ cdf (Ray.law (v k)) t) atTop (𝓝 (cdf (expMeasure 1) t)) := by
  have hc := coverage hP hε hd v hsize he
  exact ⟨hc, ray_cdf hd v hv hc⟩

/-- The operational version allows an arbitrary measurable decoder.
The geometry is that of the nearest-neighbor regions of its encoder. -/
theorem shape_of_code (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (hd : Tendsto d atTop atTop)
    (C : ∀ k, Code (d k) (M k)) (v : ∀ k, Fin (M k) → Direction (d k))
    (hx : ∀ᶠ k in atTop, ∀ i, (C k).encode i = √(d k * P) • (v k i : Space (d k)))
    (hv : ∀ᶠ k in atTop, Function.Injective (C k).encode)
    (hsize : Tendsto (fun k ↦ Real.log (M k) - center (d k) P ε) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, (C k).averageError ≤ ε) :
    TendstoLocallyUniformlyOn (fun k ↦ covered (v k))
      (fun t ↦ 1 - Real.exp (-t)) atTop (Ici 0) ∧
    ∀ t : ℝ, Tendsto (fun k ↦ cdf (Ray.law (v k)) t) atTop (𝓝 (cdf (expMeasure 1) t)) := by
  refine shape hP hε hd v ?_ hsize ?_
  · filter_upwards [hx, hv] with k hk hkv
    intro i j hij
    apply hkv
    rw [hk i, hk j, hij]
  · filter_upwards [hx, he] with k hk hke
    exact achieves_of_code (C k) hk hke

end AWGN.Shape
