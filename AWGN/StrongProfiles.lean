import AWGN.StrongWindow
import AWGN.StrongKernel

/-!
# Integrating the upper and lower coverage profiles

The upper envelope allows all configurations at each fixed area. The
lower profile is the mean coverage of independent random centers. The
covering theorem identifies both pointwise limits. A common integrable
majorant then gives the same gamma limit for both fractional transforms.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace AWGN.Strong
open Channel Cone

/-- Optimal covered fraction, with the centers allowed to depend on the area. -/
def upper (n M : ℕ) (t : ℝ) : ℝ :=
  sSup (range (fun v : Fin M → Direction n ↦ covered v t))

/-- Random coverage, continued by one above the full sphere. -/
def lower (M : ℕ) (t : ℝ) : ℝ := if t ≤ M then baseline M t else 1

variable {n : ℕ} {s P : ℝ}

section
variable {M : ℕ} {t : ℝ}

theorem covered_le_upper [NeZero n] (v : Fin M → Direction n) (t : ℝ) :
    covered v t ≤ upper n M t :=
  le_csSup ⟨1, by rintro _ ⟨w, rfl⟩; exact measureReal_le_one⟩ (mem_range_self v)

theorem upper_nonneg (n M : ℕ) (t : ℝ) : 0 ≤ upper n M t :=
  Real.sSup_nonneg (by rintro _ ⟨v, rfl⟩; exact measureReal_nonneg)

theorem measurable_upper (n M : ℕ) [NeZero n] : Measurable (upper n M) := by
  apply Monotone.measurable
  intro a b hab
  refine Real.sSup_le ?_ (upper_nonneg n M b)
  rintro _ ⟨v, rfl⟩
  refine le_trans ?_ (covered_le_upper v b)
  exact measureReal_mono fun _ ⟨i, hi⟩ ↦ ⟨i, hi.trans hab⟩

theorem upper_le [NeZero M] (hn : 2 ≤ n) (ht : 0 ≤ t) : upper n M t ≤ min t 1 := by
  haveI : NeZero n := ⟨by omega⟩
  refine Real.sSup_le ?_ (le_min ht zero_le_one)
  rintro _ ⟨v, rfl⟩
  have hb : covered v t ≤ 1 := measureReal_le_one
  refine le_min ?_ hb
  rcases le_total t (M : ℝ) with h | h
  · exact covered_le hn v ⟨ht, h⟩
  · exact hb.trans ((show (1 : ℝ) ≤ M by exact_mod_cast NeZero.pos M).trans h)

theorem measurable_lower (M : ℕ) : Measurable (lower M) :=
  Measurable.ite measurableSet_Iic (measurable_baseline M) measurable_const

theorem lower_nonneg (M : ℕ) [NeZero M] (ht : 0 ≤ t) : 0 ≤ lower M t := by
  rw [lower]
  split
  next h =>
    have hq := area_fraction_mem (show t ∈ Icc (0 : ℝ) M from ⟨ht, h⟩)
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1))
  exact zero_le_one

theorem lower_le (M : ℕ) [NeZero M] (ht : 0 ≤ t) : lower M t ≤ min t 1 := by
  rw [lower]
  split
  next h =>
    have hq := area_fraction_mem (show t ∈ Icc (0 : ℝ) M from ⟨ht, h⟩)
    refine le_min ?_ (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hq.2) _))
    have hl := one_add_mul_le_pow (show -2 ≤ -(t/M) by linarith [hq.2]) M
    rw [mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M : ℝ) ≠ 0)] at hl
    simp only [← sub_eq_add_neg] at hl
    unfold baseline
    linarith only [hl]
  next h =>
    exact le_min ((show (1 : ℝ) ≤ M by exact_mod_cast NeZero.pos M).trans (le_of_not_ge h)) le_rfl

private theorem norm_bound {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → f t ∈ Icc 0 (min t 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖f t * kernel s t‖ ≤ min t 1 * kernel s t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := (mem_Ioi.mp ht).le
  have hk := kernel_nonneg hs ht'
  rw [Real.norm_of_nonneg (mul_nonneg (hf t ht').1 hk)]
  exact mul_le_mul_of_nonneg_right (hf t ht').2 hk

theorem integrable_upper (M : ℕ) [NeZero M] (hn : 2 ≤ n) (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ upper n M t * kernel s t) (Ioi (0 : ℝ)) := by
  haveI : NeZero n := ⟨by omega⟩
  exact (integrable_kernel_min hs zero_le_one).mono'
    ((measurable_upper _ _).mul (measurable_kernel _)).aestronglyMeasurable
    (norm_bound (fun t ht ↦ ⟨upper_nonneg n M t, upper_le hn ht⟩) hs)

theorem integrable_lower (M : ℕ) [NeZero M] (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ lower M t * kernel s t) (Ioi (0 : ℝ)) :=
  (integrable_kernel_min hs zero_le_one).mono'
    ((measurable_lower _).mul (measurable_kernel _)).aestronglyMeasurable
    (norm_bound (fun _ ht ↦ ⟨lower_nonneg M ht, lower_le M ht⟩) hs)

end

variable {M : ℕ → ℕ}

theorem size_tendsto (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P))) :
    Tendsto M atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  exact tendsto_atTop.2 fun a ↦ (eventually_size hP hM a).mono fun _ ha ↦ ha.le

/-- The finite-dimensional optimum at each positive area has the limiting
random profile, by the unequal-heights covering theorem. -/
theorem upper_pointwise (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ upper n (M n) t) atTop (𝓝 (1 - Real.exp (-t))) := by
  let c (n : ℕ) (_ : Fin (M n)) := capQuantile n (t / M n)
  obtain ⟨ha, hb⟩ := typicalCosine_mem hP
  obtain ⟨l, hl, hl'⟩ := exists_between ha
  obtain ⟨h, hh, hh'⟩ := exists_between hb
  have hsize := eventually_size hP hM t
  have hc := quantile_squeeze hP hM ht (show t < t + 1 by linarith) hl hl' hh hh'
  have hwin : ∀ᶠ n in atTop, 0 < M n ∧ ∀ i, c n i ∈ Icc l h := by
    filter_upwards [hc, hsize] with n hn hs
    exact ⟨Nat.cast_pos.mp (ht.trans hs), fun _ ↦ hn t ⟨le_rfl, by linarith⟩⟩
  have htotal : Tendsto (fun n ↦ total n (c n)) atTop (𝓝 t) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hsize] with n hn hs
    haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp (ht.trans hs)).ne'⟩
    exact (total_quantile hn (show t ∈ Icc (0 : ℝ) (M n) from ⟨ht.le, hs.le⟩)).symm
  refine (coveringLimit l h hl (hl'.trans hh) hh' M c t hwin htotal).congr' ?_
  filter_upwards [eventually_ge_atTop 2, hsize] with n hn hs
  haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp (ht.trans hs)).ne'⟩
  have he : (fun v : Fin (M n) → Direction n ↦ covered v t) = AWGN.coverage (n := n) (c n) :=
    funext fun v ↦ covered_eq hn v ⟨ht.le, hs.le⟩
  rw [upper, he]
  rfl

theorem lower_pointwise (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P))) (t : ℝ) :
    Tendsto (fun n ↦ lower (M n) t) atTop (𝓝 (1 - Real.exp (-t))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-t)).comp (size_tendsto hP hM)
  refine ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr' ?_
  filter_upwards [eventually_size hP hM t] with n hn
  simp only [lower, if_pos hn.le, baseline, Function.comp_apply, neg_div, sub_eq_add_neg]

private theorem profile_limit (F : ℕ → ℝ → ℝ) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : ∀ᶠ n in atTop, Measurable (F n))
    (hb : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → F n t ∈ Icc 0 (min t 1))
    (hp : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ F n t) atTop (𝓝 (1 - Real.exp (-t)))) :
    Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), F n t * kernel s t)
      atTop (𝓝 (Real.Gamma (1+s))) := by
  rw [← kernel_gamma hs]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ min t 1 * kernel s t)
    (hm.mono fun n hn ↦ (hn.mul (measurable_kernel _)).aestronglyMeasurable)
    (hb.mono fun n hn ↦ norm_bound hn hs) (integrable_kernel_min hs zero_le_one) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hp t ht).mul_const _

theorem upper_limit (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), upper n (M n) t * kernel s t)
      atTop (𝓝 (Real.Gamma (1+s))) := by
  refine profile_limit (fun n ↦ upper n (M n)) hs ?_ ?_ (fun _ ht ↦ upper_pointwise hP hM ht)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    haveI : NeZero n := ⟨hn.ne'⟩
    exact measurable_upper n _
  · filter_upwards [eventually_ge_atTop 2, (size_tendsto hP hM).eventually
      (eventually_gt_atTop 0)] with n hn hm
    haveI : NeZero (M n) := ⟨hm.ne'⟩
    exact fun t ht ↦ ⟨upper_nonneg _ _ t, upper_le hn ht⟩

theorem lower_limit (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∫ t in Ioi (0 : ℝ), lower (M n) t * kernel s t)
      atTop (𝓝 (Real.Gamma (1+s))) := by
  refine profile_limit (fun n ↦ lower (M n)) hs (Eventually.of_forall fun _ ↦ measurable_lower _)
    ?_ (fun t _ ↦ lower_pointwise hP hM t)
  filter_upwards [(size_tendsto hP hM).eventually (eventually_gt_atTop 0)] with n hm
  haveI : NeZero (M n) := ⟨hm.ne'⟩
  exact fun _ ht ↦ ⟨lower_nonneg _ ht, lower_le _ ht⟩

end AWGN.Strong
