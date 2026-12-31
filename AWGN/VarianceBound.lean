import AWGN.Variance

/-!
# Concentration from small one-competitor probabilities

The two-copy variance identity retains a factor `(1 - p)^(m-1)` in the
difference of powers. It compensates for the number of competitors when
integrating over the second noise. An exceptional set of competitors costs
at most its measure times the number of competitors.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace AWGN.Competitors

/-- Keep the common upper bound on both bases in the power difference. -/
private theorem scaled_power_gap {a b c q : ℝ} (ha : a ∈ Icc (0 : ℝ) c)
    (hb : b ∈ Icc (0 : ℝ) c) (hq : 0 ≤ q) (hab : a - b ≤ q) (k : ℕ) :
    a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1 : ℝ) * c ^ k * q := by
  have hc := ha.1.trans ha.2
  induction k with
  | zero => simpa using hab
  | succ k ih =>
    have h₁ := (mul_le_mul_of_nonneg_right ih ha.1).trans
      (mul_le_mul_of_nonneg_left ha.2 (by positivity))
    have h₂ := (mul_le_mul_of_nonneg_left hab (pow_nonneg hb.1 (k + 1))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.1 hb.2 _) hq)
    rw [pow_succ a (k + 1), pow_succ b (k + 1), Nat.cast_succ]
    rw [pow_succ c k] at h₂ ⊢
    linarith

/-- The probability of exactly one hit is bounded by the probability of
at least one hit. -/
private theorem single_hit_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    (k + 1 : ℝ) * (1 - p) ^ k * p ≤ 1 - (1 - p) ^ (k + 1) := by
  have h₀ := sub_nonneg.mpr hp.2
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih h₀
    have h₂ := mul_le_of_le_one_right hp.1
      (show (1 - p) ^ (k + 1) ≤ 1 from pow_le_one₀ h₀ (sub_le_self _ hp.1))
    rw [Nat.cast_succ, pow_succ _ (k + 1)]
    rw [pow_succ _ k] at h₁ h₂ ⊢
    linarith

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {hit : Set (X × Y)}

private theorem measurable_q (hh : MeasurableSet hit) : Measurable (q μ hit) := by
  have h : MeasurableSet {w : X × (Y × Y) |
      (w.1, w.2.1) ∈ hit ∧ (w.1, w.2.2) ∈ hit} :=
    (hh.preimage (show Measurable (fun w : X × (Y × Y) => (w.1, w.2.1)) by fun_prop)).inter
      (hh.preimage (show Measurable (fun w : X × (Y × Y) => (w.1, w.2.2)) by fun_prop))
  exact (measurable_measure_prodMk_right h).ennreal_toReal

/-- Integrating over the second noise exposes the win probability for
each fixed competitor. Only exceptional competitors pay the trivial bound. -/
theorem integral_q_le (hh : MeasurableSet hit) (B : Set X) (hB : MeasurableSet B)
    {d : ℝ} (hd : 0 ≤ d) (hrare : ∀ x ∉ B, ν.real (Prod.mk x ⁻¹' hit) ≤ d) (y : Y) :
    (∫ y', q μ hit (y, y') ∂ν) ≤ p μ hit y * d + μ.real B := by
  let S := {x | (x, y) ∈ hit}
  let E := (S ×ˢ (univ : Set Y)) ∩ hit
  have hS : MeasurableSet S := measurable_prodMk_right hh
  have hE : MeasurableSet E := (hS.prod MeasurableSet.univ).inter hh
  have swap : (∫ y', q μ hit (y, y') ∂ν) = ∫ x, ν.real (Prod.mk x ⁻¹' E) ∂μ := by
    have heq (y' : Y) : q μ hit (y, y') = μ.real ((fun x => (x, y')) ⁻¹' E) := by
      unfold q
      congr 1
      ext x
      simp [E, S]
    simp_rw [heq]
    unfold Measure.real
    rw [integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
          (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
        ← Measure.prod_apply_symm hE, Measure.prod_apply hE,
        integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
          (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  have hi := (integrable_const (μ := μ) d).indicator hS
  have hj := (integrable_const (μ := μ) (1 : ℝ)).indicator hB
  rw [swap]
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    (hi.add hj) (ae_of_all _ fun x => ?_)) ?_
  · simp only [Pi.add_apply]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact measureReal_le_one.trans (le_add_of_nonneg_left (indicator_nonneg (fun _ _ => hd) _))
    rw [indicator_of_notMem hx, add_zero]
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      exact (measureReal_mono (preimage_mono inter_subset_right)).trans (hrare x hx)
    · have hempty : Prod.mk x ⁻¹' E = ∅ := by ext; simp [E, hs]
      rw [hempty, measureReal_empty, indicator_of_notMem hs]
  · simp only [Pi.add_apply, integral_add hi hj, integral_indicator_const _ hS,
      integral_indicator_const _ hB, smul_eq_mul, mul_one]
    exact le_rfl

private def gap (hit : Set (X × Y)) (m : ℕ) (z : Y × Y) : ℝ :=
  (1 - p μ hit z.1 - p μ hit z.2 + q μ hit z) ^ m -
    ((1 - p μ hit z.1) * (1 - p μ hit z.2)) ^ m

private theorem bases (hh : MeasurableSet hit) (z : Y × Y) :
    1 - p μ hit z.1 - p μ hit z.2 + q μ hit z ∈ Icc 0 (1 - p μ hit z.1) ∧
    (1 - p μ hit z.1) * (1 - p μ hit z.2) ∈ Icc 0 (1 - p μ hit z.1) := by
  have h := measureReal_union_add_inter (μ := μ) (s := {x | (x, z.1) ∈ hit})
    (measurable_prodMk_right (y := z.2) hh)
  have h₀ (y : Y) : 0 ≤ 1 - p μ hit y := sub_nonneg.mpr measureReal_le_one
  have hq : q μ hit z ≤ p μ hit z.2 := measureReal_mono inter_subset_right
  refine ⟨⟨?_, by linarith⟩, mul_nonneg (h₀ _) (h₀ _),
    mul_le_of_le_one_right (h₀ _) (sub_le_self _ measureReal_nonneg)⟩
  have hu : μ.real ({x | (x, z.1) ∈ hit} ∪ {x | (x, z.2) ∈ hit}) ≤ 1 := measureReal_le_one
  unfold p q
  change μ.real ({x | (x, z.1) ∈ hit} ∪ {x | (x, z.2) ∈ hit}) +
      μ.real ({x | (x, z.1) ∈ hit} ∩ {x | (x, z.2) ∈ hit}) =
      μ.real {x | (x, z.1) ∈ hit} + μ.real {x | (x, z.2) ∈ hit} at h
  linarith

private theorem integrable_gap (hh : MeasurableSet hit) (m : ℕ) :
    Integrable (gap μ hit m) (ν.prod ν) := by
  have hp : Measurable (p μ hit) := (measurable_measure_prodMk_right hh).ennreal_toReal
  have hq := measurable_q μ hh
  refine Integrable.of_bound (by unfold gap; fun_prop) 1 ?_
  filter_upwards with z
  obtain ⟨ha, hb⟩ := bases μ hh z
  have h1 : 1 - p μ hit z.1 ≤ 1 := sub_le_self _ measureReal_nonneg
  rw [Real.norm_eq_abs, gap, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (pow_nonneg hb.1 _)).trans (pow_le_one₀ ha.1 (ha.2.trans h1)),
    (sub_le_self _ (pow_nonneg ha.1 _)).trans (pow_le_one₀ hb.1 (hb.2.trans h1))⟩

private theorem gap_le (hh : MeasurableSet hit) (k : ℕ) (z : Y × Y) :
    gap μ hit (k + 1) z ≤ (k + 1 : ℝ) * (1 - p μ hit z.1) ^ k * q μ hit z := by
  obtain ⟨ha, hb⟩ := bases μ hh z
  apply scaled_power_gap ha hb (show 0 ≤ q μ hit z from measureReal_nonneg)
  linarith [mul_nonneg (show 0 ≤ p μ hit z.1 from measureReal_nonneg)
    (show 0 ≤ p μ hit z.2 from measureReal_nonneg)]

/-- Outside an exceptional set of centers, suppose that any single competitor
wins with probability at most `d` over the noise. This bounds the total error
variance by `d` plus the union bound for drawing any exceptional competitor. -/
theorem variance_error_of_rare (m : ℕ) (hh : MeasurableSet hit)
    (B : Set X) (hB : MeasurableSet B) {d : ℝ} (hd : 0 ≤ d)
    (hrare : ∀ x ∉ B, ν.real (Prod.mk x ⁻¹' hit) ≤ d) :
    Var[error ν hit; centers μ m] ≤ d + m * μ.real B := by
  rw [variance_error μ ν m hh]
  cases m with
  | zero => simpa using hd
  | succ k =>
    have hi := integrable_gap μ ν hh (k + 1)
    change (∫ z, gap μ hit (k + 1) z ∂ν.prod ν) ≤ _
    rw [integral_prod _ hi, Nat.cast_succ]
    refine (integral_mono_ae hi.integral_prod_left
      (integrable_const (d + (k + 1 : ℝ) * μ.real B)) ?_).trans (by simp)
    filter_upwards [hi.prod_right_ae] with y hy
    have hq : Integrable (fun y' => q μ hit (y, y')) ν := by
      refine Integrable.of_bound ((measurable_q μ hh).comp
        (measurable_const.prodMk measurable_id')).aestronglyMeasurable 1 ?_
      exact ae_of_all _ fun _ => by
        rw [Real.norm_of_nonneg (show 0 ≤ q μ hit _ from measureReal_nonneg)]
        exact measureReal_le_one
    have hp : p μ hit y ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have h₀ := sub_nonneg.mpr hp.2
    have hw : 0 ≤ (k + 1 : ℝ) * (1 - p μ hit y) ^ k := by positivity
    refine (integral_mono hy (hq.const_mul ((k + 1 : ℝ) * (1 - p μ hit y) ^ k))
      (fun y' => gap_le μ hh k (y, y'))).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_q_le μ ν hh B hB hd hrare y) hw).trans ?_
    rw [mul_add, ← mul_assoc]
    refine add_le_add (mul_le_of_le_one_left hd ?_) (mul_le_mul_of_nonneg_right ?_
      measureReal_nonneg)
    · exact (single_hit_le hp k).trans (sub_le_self _ (pow_nonneg h₀ _))
    · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h₀ (sub_le_self _ hp.1))

end AWGN.Competitors
