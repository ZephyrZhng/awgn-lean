import AWGN.ConeFubini
import AWGN.ConeLaw
import AWGN.Covered
import AWGN.Competition

/-!
# Mean success of the spherical ensemble and the curvature moment

On the uniform area interval the weight `(m+1)(1-q)^m` is the density
of the smallest of `m+1` independent ranks. Its integral up to `t/(m+1)`
is the random coverage profile. Integrating the same slope identity
against a constant weight gives the first moment of the curvature.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace AWGN.Cone

variable {n M : ℕ} {P t : ℝ}

local notation "U" => volume.restrict (Icc (0 : ℝ) 1)

private def rankDensity (m : ℕ) (q : ℝ) : ℝ := ((m+1 : ℕ) : ℝ) * (1-q)^m

private theorem continuous_rankDensity (m : ℕ) : Continuous (rankDensity m) := by
  unfold rankDensity
  fun_prop

private theorem integral_rankDensity (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ q in Icc (0 : ℝ) x, rankDensity m q) = 1 - (1-x)^(m+1) := by
  let F := fun y : ℝ => 1 - (1-y)^(m+1)
  have hd (y : ℝ) : HasDerivAt F (rankDensity m y) y := by
    simpa [F, rankDensity] using!
      ((((hasDerivAt_id' y).const_sub 1).pow (m+1)).const_sub 1)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((continuous_rankDensity m).intervalIntegrable _ _)]
  simp [F]

private theorem rankDensity_mass (m : ℕ) :
    (∫ q, rankDensity m q ∂U) = 1 := by
  rw [integral_rankDensity m zero_le_one]
  simp

private theorem rank_sublevel [NeZero M] (ht : t ∈ Icc (0:ℝ) M) (f : ℝ → ℝ) :
    (∫ q in {q : ℝ | M * q ≤ t}, f q ∂U) = ∫ q in Icc (0 : ℝ) (t/M), f q := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hs : {q : ℝ | M * q ≤ t} ∩ Icc (0 : ℝ) 1 = Icc 0 (t / M) := by
    ext q
    simp only [mem_inter_iff, mem_setOf_eq, mem_Icc, ← le_div_iff₀' hM]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (area_fraction_mem ht).2⟩⟩
  rw [Measure.restrict_restrict (measurableSet_le (by fun_prop) measurable_const), hs]

/-- Apply the curvature identity after changing from Gaussian noise to a
uniform area rank. The density in the inner integral includes the scale
factor `M` of the total-area coordinate. -/
private theorem integral_rank [NeZero n] [NeZero M] (hn : 2 ≤ n) (hP : 0 < P)
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ q ∈ Icc (0:ℝ) 1, |f q| ≤ 1) :
    (∫ z : Space n, f (capArea n (Scalar.cosine P z)) ∂stdGaussian (Space n)) =
      (∫ q, (M : ℝ) * f q ∂U) * gPrime n M P M +
      ∫ t in Icc (0:ℝ) M, (∫ q in Icc (0:ℝ) (t/M), (M : ℝ) * f q) ∂curvature n M P := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hj : ∀ᵐ q ∂U, (M : ℝ) * q ∈ Icc (0:ℝ) M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact ⟨mul_nonneg hM.le hq.1, mul_le_of_le_one_right hM.le hq.2⟩
  have hi : Integrable (fun q => (M : ℝ) * f q) U :=
    (continuous_const.mul hf).integrableOn_Icc
  rw [integral_area hn hP hf.measurable hb]
  refine Eq.trans ?_ ((integral_gPrime (M := M)
    (J := fun q : ℝ => M * q) hn P (by fun_prop) hj hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards with q
    dsimp only [gPrime]
    rw [mul_div_cancel_left₀ _ hM.ne']
    field_simp
  · congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact rank_sublevel ht _

/-- The mean success for `m` independent competitors uses the random
coverage profile of `m+1` centers, including the transmitted center. -/
theorem mean_coverage [NeZero n] (hn : 2 ≤ n) (hP : 0 < P) (m : ℕ) :
    1 - Competition.meanError n m P =
      gPrime n (m+1) P (m+1 : ℕ) +
      ∫ t in Icc (0:ℝ) (m+1 : ℕ), baseline (m+1) t ∂curvature n (m+1) P := by
  let f (q : ℝ) := (1-q)^m
  have hf : Continuous f := by unfold f; fun_prop
  have hb (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : |f q| ≤ 1 := by
    have h := sub_nonneg.mpr hq.2
    dsimp [f]
    rw [abs_of_nonneg (pow_nonneg h _)]
    exact pow_le_one₀ h (sub_le_self _ hq.1)
  have hm : Measurable (fun z : Space n => capArea n (Scalar.cosine P z)) := by
    apply (capArea_antitone n).measurable.comp
    have ha := Scalar.measurable_axial (n := n)
    have hr := Scalar.measurable_residual (n := n)
    unfold Scalar.cosine
    fun_prop
  have hi : Integrable (fun z : Space n => f (capArea n (Scalar.cosine P z)))
      (stdGaussian (Space n)) := by
    refine Integrable.of_bound (hf.measurable.comp hm).aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact hb _ (capArea_mem n _)
  rw [Competition.meanError_eq hn, integral_sub (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, sub_sub_cancel, integral_rank (M := m+1) hn hP hf hb]
  change (∫ q, rankDensity m q ∂U) * _ + _ = _
  rw [rankDensity_mass, one_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact integral_rankDensity m (area_fraction_mem ht).1

/-- The first moment is the mass left after the endpoint slope term. -/
theorem curvature_moment_eq [NeZero n] [NeZero M] (hn : 2 ≤ n) (hP : 0 < P) :
    (∫ t in Icc (0:ℝ) M, t ∂curvature n M P) = 1 - M * gPrime n M P M := by
  have he := integral_rank (M := M) hn hP (f := fun _ => 1) continuous_const (by simp)
  rw [integral_const, probReal_univ, one_smul] at he
  simp only [mul_one] at he
  rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul] at he
  apply eq_sub_iff_add_eq.mpr
  rw [he, add_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [setIntegral_const, Real.volume_real_Icc, sub_zero,
    max_eq_left (area_fraction_mem ht).1, smul_eq_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

theorem curvature_moment [NeZero n] [NeZero M] (hn : 2 ≤ n) (hP : 0 < P) :
    (∫ t in Icc (0:ℝ) M, t ∂curvature n M P) ≤ 1 := by
  rw [curvature_moment_eq hn hP]
  exact sub_le_self _ (mul_nonneg (by positivity) (gPrime_pos _ _ _ _).le)

end AWGN.Cone
