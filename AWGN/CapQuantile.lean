import AWGN.CapAsymptotics

/-!
# Spherical cap quantiles

The closed cap area is a continuous strictly decreasing bijection from
`[-1,1]` onto `[0,1]`. Its inverse is continuous on the closed interval and
differentiable in the interior. Evaluating the area at a uniform spherical
coordinate gives exactly Lebesgue measure restricted to `[0,1]`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Real RealInnerProductSpace

namespace AWGN

variable {n : ℕ} {c q : ℝ}

theorem inner_direction_mem (x v : Direction n) :
    ⟪(x : Space n), (v : Space n)⟫ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : Space n) (v : Space n)
  rw [norm_direction, norm_direction, mul_one] at h
  exact abs_le.mp h

theorem capArea_mem (n : ℕ) (c : ℝ) : capArea n c ∈ Icc (0 : ℝ) 1 := by
  refine ⟨capArea_nonneg _ _, ?_⟩
  unfold capArea
  split
  · rename_i hn
    haveI : NeZero n := ⟨hn.ne'⟩
    exact measureReal_le_one
  · exact zero_le_one

theorem capArea_neg_one (hn : 2 ≤ n) : capArea n (-1) = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let v : Direction n := axis 0
  have h : cap v (-1) = univ := eq_univ_of_forall fun x => (inner_direction_mem x v).1
  rw [← cap_real_eq v, h, probReal_univ]

private theorem continuousAt_capArea_neg_one (hn : 2 ≤ n) : ContinuousAt (capArea n) (-1) := by
  haveI : NeZero n := ⟨by omega⟩
  let v : Direction n := axis 0
  let w : Direction n := ⟨-(v : Space n), by simp⟩
  have hle (t : ℝ) : 1 - capArea n (-t) ≤ capArea n t := by
    rw [← cap_real_eq w, ← cap_real_eq v, ← probReal_compl_eq_one_sub
      (isClosed_cap w (-t)).measurableSet]
    refine measureReal_mono ?_
    intro x hx
    change ¬ -t ≤ ⟪(x : Space n), -(v : Space n)⟫ at hx
    rw [inner_neg_right, neg_le_neg_iff] at hx
    exact (lt_of_not_ge hx).le
  have hlo : Tendsto (fun t => 1 - capArea n (-t)) (𝓝 (-1)) (𝓝 1) := by
    have h := (continuousAt_capArea_one hn).tendsto.comp
      (show Tendsto (fun t : ℝ => -t) (𝓝 (-1)) (𝓝 1) by simpa using
        (continuous_neg.tendsto (-1 : ℝ)))
    simpa [Function.comp_def, capArea_one hn] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [ContinuousAt, capArea_neg_one hn]
  exact hlo.squeeze tendsto_const_nhds hle (fun x => (capArea_mem n x).2)

theorem continuous_capArea (hn : 2 ≤ n) : Continuous (capArea n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy x (-1) with h | rfl | h
  · refine continuousAt_const.congr (f := fun _ => (1 : ℝ)) ?_
    filter_upwards [gt_mem_nhds h] with y hy
    exact le_antisymm ((capArea_neg_one hn).symm.le.trans (capArea_antitone n hy.le))
      (capArea_mem n y).2
  · exact continuousAt_capArea_neg_one hn
  rcases lt_trichotomy x 1 with h' | rfl | h'
  · exact (hasDerivAt_capArea hn ⟨h,h'⟩).continuousAt
  · exact continuousAt_capArea_one hn
  · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [lt_mem_nhds h'] with y hy
    exact le_antisymm (capArea_nonneg n y)
      ((capArea_antitone n hy.le).trans (capArea_one hn).le)

theorem capDensity_pos (hn : 2 ≤ n) : 0 < capDensity n := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  unfold capDensity Chi.normalizer Chi.meanNorm
  refine div_pos ?_ (by positivity)
  apply (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ norm_nonneg) (Chi.integrable_norm (n - 1))).mpr
  have heq : Function.support (fun z : Space (n - 1) => ‖z‖) =ᵐ[stdGaussian (Space (n - 1))] univ := by
    filter_upwards [gaussian_ne_zero_ae (n - 1)] with z hz
    exact propext ⟨fun _ => mem_univ z, fun _ => norm_ne_zero_iff.mpr hz⟩
  rw [measure_congr heq, measure_univ]
  exact zero_lt_one

theorem deriv_capArea_neg (hn : 2 ≤ n) (hc : c ∈ Ioo (-1 : ℝ) 1) :
    deriv (capArea n) c < 0 := by
  rw [(hasDerivAt_capArea hn hc).deriv]
  have h : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (capDensity_pos hn)) (Real.rpow_pos_of_pos h _)

theorem strictAntiOn_capArea (hn : 2 ≤ n) : StrictAntiOn (capArea n) (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_capArea hn).continuousOn ?_
  rw [interior_Icc]
  exact fun _ hc => deriv_capArea_neg hn hc

/-- Inverse cap height, specified on probabilities in `[0,1]`. -/
def capQuantile (n : ℕ) : ℝ → ℝ := Function.invFunOn (capArea n) (Icc (-1) 1)

private theorem capQuantile_spec (hn : 2 ≤ n) (hq : q ∈ Icc (0 : ℝ) 1) :
    capQuantile n q ∈ Icc (-1 : ℝ) 1 ∧ capArea n (capQuantile n q) = q := by
  have h := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
    (continuous_capArea hn).continuousOn
  rw [capArea_neg_one hn, capArea_one hn] at h
  exact Function.invFunOn_pos (h hq)

theorem capQuantile_mem (hn : 2 ≤ n) (hq : q ∈ Icc (0 : ℝ) 1) :
    capQuantile n q ∈ Icc (-1 : ℝ) 1 := (capQuantile_spec hn hq).1

theorem capArea_capQuantile (hn : 2 ≤ n) (hq : q ∈ Icc (0 : ℝ) 1) :
    capArea n (capQuantile n q) = q := (capQuantile_spec hn hq).2

theorem capQuantile_capArea (hn : 2 ≤ n) (hc : c ∈ Icc (-1 : ℝ) 1) :
    capQuantile n (capArea n c) = c :=
  (strictAntiOn_capArea hn).injOn (capQuantile_mem hn (capArea_mem _ _)) hc
    (capArea_capQuantile hn (capArea_mem _ _))

theorem capQuantile_zero (hn : 2 ≤ n) : capQuantile n 0 = 1 := by
  simpa only [capArea_one hn] using
    capQuantile_capArea hn (show (1 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)

theorem capQuantile_one (hn : 2 ≤ n) : capQuantile n 1 = -1 := by
  simpa only [capArea_neg_one hn] using
    capQuantile_capArea hn (show (-1 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)

theorem strictAntiOn_capQuantile (hn : 2 ≤ n) : StrictAntiOn (capQuantile n) (Icc 0 1) := by
  intro a ha b hb h
  rw [← (strictAntiOn_capArea hn).lt_iff_gt (capQuantile_mem hn ha) (capQuantile_mem hn hb),
    capArea_capQuantile hn ha, capArea_capQuantile hn hb]
  exact h

theorem capQuantile_mem_Ioo (hn : 2 ≤ n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    capQuantile n q ∈ Ioo (-1 : ℝ) 1 := by
  have hq' := Ioo_subset_Icc_self hq
  have hl := strictAntiOn_capQuantile hn hq' (right_mem_Icc.mpr zero_le_one) hq.2
  have hu := strictAntiOn_capQuantile hn (left_mem_Icc.mpr zero_le_one) hq' hq.1
  rw [capQuantile_one hn] at hl
  rw [capQuantile_zero hn] at hu
  exact ⟨hl,hu⟩

theorem continuousOn_capQuantile (hn : 2 ≤ n) :
    ContinuousOn (capQuantile n) (Icc 0 1) := by
  apply continuousOn_iff_isClosed.mpr
  intro s hs
  refine ⟨capArea n '' (Icc (-1) 1 ∩ s),
    ((isCompact_Icc.inter_right hs).image (continuous_capArea hn)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    exact ⟨⟨_, ⟨capQuantile_mem hn hy', hy⟩, capArea_capQuantile hn hy'⟩, hy'⟩
  · rintro ⟨⟨x, ⟨hx,hx'⟩, rfl⟩, hy⟩
    exact ⟨show capQuantile n (capArea n x) ∈ s by rwa [capQuantile_capArea hn hx], hy⟩

theorem hasDerivAt_capQuantile (hn : 2 ≤ n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (capQuantile n) (deriv (capArea n) (capQuantile n q))⁻¹ q := by
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 q := Icc_mem_nhds hq.1 hq.2
  have hc := capQuantile_mem_Ioo hn hq
  exact HasDerivAt.of_local_left_inverse ((continuousOn_capQuantile hn).continuousAt hmem)
    (hasDerivAt_capArea hn hc).differentiableAt.hasDerivAt (deriv_capArea_neg hn hc).ne
    (eventually_mem_set.mpr hmem |>.mono fun _ h => capArea_capQuantile hn h)

theorem deriv_capQuantile_neg (hn : 2 ≤ n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    deriv (capQuantile n) q < 0 := by
  rw [(hasDerivAt_capQuantile hn hq).deriv]
  exact inv_lt_zero.mpr (deriv_capArea_neg hn (capQuantile_mem_Ioo hn hq))

theorem capArea_le_iff_capQuantile_le (hn : 2 ≤ n) (hc : c ∈ Icc (-1 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    capArea n c ≤ q ↔ capQuantile n q ≤ c := by
  rw [← (strictAntiOn_capArea hn).le_iff_ge hc (capQuantile_mem hn hq),
    capArea_capQuantile hn hq]

/-- The area rank of a uniform direction with respect to a fixed pole
has the uniform law on the unit interval. -/
theorem map_capArea_inner (hn : 2 ≤ n) (v : Direction n) :
    (uniform n).map (fun x : Direction n => capArea n ⟪(x : Space n), (v : Space n)⟫) =
      volume.restrict (Icc (0 : ℝ) 1) := by
  haveI : NeZero n := ⟨by omega⟩
  let F := fun x : Direction n => capArea n ⟪(x : Space n), (v : Space n)⟫
  have hF : Measurable F :=
    ((continuous_capArea hn).comp (continuous_subtype_val.inner continuous_const)).measurable
  have hf (x : Direction n) : F x ∈ Icc (0 : ℝ) 1 := capArea_mem _ _
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hF measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have h : F ⁻¹' Iic t = ∅ :=
      eq_empty_of_forall_notMem fun x hx => ht.not_ge ((hf x).1.trans hx)
    have h' : Iic t ∩ Icc 0 1 = ∅ :=
      eq_empty_of_forall_notMem fun _ hx => ht.not_ge (hx.2.1.trans hx.1)
    rw [h, h', measure_empty, measure_empty]
  rcases le_or_gt t 1 with ht' | ht'
  · have h : F ⁻¹' Iic t = cap v (capQuantile n t) := by
      ext x
      exact capArea_le_iff_capQuantile_le hn (inner_direction_mem x v) ⟨ht,ht'⟩
    have h' : Iic t ∩ Icc 0 1 = Icc 0 t := by
      ext x
      exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans ht'⟩⟩
    rw [h, h', Real.volume_Icc, sub_zero, ← ofReal_measureReal,
      cap_real_eq, capArea_capQuantile hn ⟨ht,ht'⟩]
  · have h : F ⁻¹' Iic t = univ := eq_univ_of_forall fun x => (hf x).2.trans ht'.le
    have h' : Iic t ∩ Icc 0 1 = Icc 0 1 := inter_eq_right.mpr fun _ hx => hx.2.trans ht'.le
    rw [h, h', measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

end AWGN
