import AWGN.ExponentialMax

/-!
# Uniform tails of the exponential maximum

The upper tail follows from Bernoulli's inequality and the lower tail
from `1 - p ≤ exp (-p)`. The resulting two-sided bound gives a uniform
exponential moment after centering at `log m`.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Set Filter Topology

namespace AWGN.ExponentialMax

theorem upper_tail (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 ≤ x) :
    (law m).real (Ioi (Real.log m + x)) ≤ Real.exp (-x) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ m)
  have ht := add_nonneg (Real.log_nonneg hm₁) hx
  rw [show (law m).real (Ioi (Real.log m + x)) = _ from survival m ht]
  have h := one_add_mul_le_pow (show -2 ≤ -Real.exp (-(Real.log m + x)) from by
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]) m
  rw [← sub_eq_add_neg, mul_neg, neg_add, Real.exp_add, Real.exp_neg (Real.log m),
    Real.exp_log hm, ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul] at h
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log m), Real.exp_log hm]
  linarith

theorem lower_tail (m : ℕ) [NeZero m] (x : ℝ) :
    (law m).real (Iio (Real.log m - x)) ≤ Real.exp (-Real.exp x) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hu : 0 ≤ Real.log m - x
  · rw [cdf_lt m hu]
    apply (pow_le_pow_left₀
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))
      (Real.one_sub_le_exp_neg _) m).trans
    rw [← Real.exp_nat_mul, neg_sub, Real.exp_sub, Real.exp_log hm, mul_neg,
      mul_div_cancel₀ _ hm.ne']
  apply (measureReal_mono (Iio_subset_Iio (not_le.mp hu).le)).trans
  rw [cdf_lt m le_rfl]
  simpa [NeZero.ne m] using Real.exp_nonneg (-Real.exp x)

theorem abs_tail (m : ℕ) [NeZero m] {x : ℝ} (hx : 0 ≤ x) :
    (law m).real {w | x < |w - Real.log m|} ≤ 2 * Real.exp (-x) := by
  have hsub : {w : ℝ | x < |w - Real.log m|} ⊆ Ioi (Real.log m + x) ∪ Iio (Real.log m - x) := by
    intro w hw
    change x < |w - Real.log m| at hw
    rcases lt_abs.mp hw with h | h
    · exact Or.inl (by rw [mem_Ioi]; linarith)
    · exact Or.inr (by rw [mem_Iio]; linarith)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  exact add_le_add (upper_tail m hx)
    ((lower_tail m x).trans (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp x])))

private theorem transformed_tail (m : ℕ) [NeZero m] {t : ℝ} (ht : 1 ≤ t) :
    (law m).real {w | t < Real.exp (|w - Real.log m| / 2)} ≤ 2 * t ^ (-2 : ℝ) := by
  have ht₀ : 0 < t := by linarith
  have h : {w : ℝ | t < Real.exp (|w - Real.log m| / 2)} =
      {w | 2 * Real.log t < |w - Real.log m|} := by
    ext w
    simp only [mem_setOf_eq, ← Real.log_lt_iff_lt_exp ht₀, lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  rw [h]
  have heq : Real.exp (-(2 * Real.log t)) = t ^ (-2 : ℝ) := by
    rw [Real.rpow_def_of_pos ht₀]
    congr 1
    ring
  rw [← heq]
  exact abs_tail m (mul_nonneg (by norm_num) (Real.log_nonneg ht))

/-- Uniform exponential integrability of the centered maximum. The
layer-cake integral contributes at most one below `1` and two above. -/
theorem exp_moment_le_three (m : ℕ) [NeZero m] :
    Integrable (fun x : ℝ => Real.exp (|x - Real.log m| / 2)) (law m) ∧
    (∫ x, Real.exp (|x - Real.log m| / 2) ∂law m) ≤ 3 := by
  let F := fun x : ℝ => Real.exp (|x - Real.log m| / 2)
  let G := fun t : ℝ => (law m).real {x | t < F x}
  have hG : Antitone G := fun _ _ h => measureReal_mono fun _ hx => lt_of_le_of_lt h hx
  have hG₀ (t : ℝ) : 0 ≤ G t := measureReal_nonneg
  have hsmall : IntegrableOn G (Ioc 0 1) := by
    have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp)
    apply h.mono' hG.measurable.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ t)]
    exact measureReal_le_one
  have hpow : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), G t ≤ 2 * t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact transformed_tail m (le_of_lt ht)
  have hlarge : IntegrableOn G (Ioi 1) := by
    apply hpow.mono' hG.measurable.aestronglyMeasurable
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ t)]
    exact ht
  have hi := hsmall.union hlarge
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hi
  have hnn : 0 ≤ᵐ[law m] F := Eventually.of_forall fun _ => Real.exp_nonneg _
  have hm : Measurable F := by unfold F; fun_prop
  have hF : Integrable F (law m) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_eq_lintegral_meas_lt _ hnn hm.aemeasurable]
    have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG₀)).mp hi.hasFiniteIntegral
    simpa only [G, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hfin
  refine ⟨hF, ?_⟩
  change (∫ x, F x ∂law m) ≤ _
  rw [hF.integral_eq_integral_meas_lt hnn]
  change (∫ t in Ioi (0 : ℝ), G t) ≤ _
  have hdis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union hdis measurableSet_Ioi hsmall hlarge]
  have h₁ : (∫ t in Ioc (0 : ℝ) 1, G t) ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
    integral_mono hsmall (integrableOn_const (by simp)) (fun _ => measureReal_le_one)
  apply (add_le_add h₁ (integral_mono_ae hlarge hpow hbound)).trans
  rw [setIntegral_const, Real.volume_real_Ioc, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
  norm_num

theorem exp_moment (m : ℕ) [NeZero m] :
    Integrable (fun x : ℝ => Real.exp (|x - Real.log m| / 2)) (law m) ∧
    (∫ x, Real.exp (|x - Real.log m| / 2) ∂law m) ≤ 5 :=
  ⟨(exp_moment_le_three m).1, (exp_moment_le_three m).2.trans (by norm_num)⟩

end AWGN.ExponentialMax
