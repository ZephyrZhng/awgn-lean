import AWGN.Invariant
import AWGN.CapLogRatio
import AWGN.Radial

/-!
# Cost of replacing the random norm of the tangent step

The normalized direction and the norm are independent. At fixed norm the
two events correspond to nested caps about the same pole. Their symmetric
difference has area equal to the absolute difference of the cap areas.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Real symmDiff

namespace AWGN.Tangent

variable {n : ℕ} [NeZero n]

local notation "ρ" => Measure.prod (uniform n) (stdGaussian (Space n))

/-- Two caps with a common pole are nested, in either order. -/
theorem cap_symmDiff (v : Direction n) (c y : ℝ) :
    (uniform n).real (cap v c ∆ cap v y) = |capArea n y - capArea n c| := by
  rcases le_total y c with h | h
  · have hs : cap v c ⊆ cap v y := fun _ hx ↦ h.trans hx
    rw [symmDiff_of_le hs, measureReal_sdiff hs (isClosed_cap _ _).measurableSet, cap_real_eq,
      cap_real_eq, abs_of_nonneg (sub_nonneg.mpr (capArea_antitone n h))]
  · have hs : cap v y ⊆ cap v c := fun _ hx ↦ h.trans hx
    rw [symmDiff_of_ge hs, measureReal_sdiff hs (isClosed_cap _ _).measurableSet, cap_real_eq,
      cap_real_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (capArea_antitone n h))]

/-- Exact error for an arbitrary deterministic replacement threshold `b`. -/
theorem normalization_eq (v : Direction n) (c b s : ℝ) :
    (ρ).real (((fun x ↦ direction x.1 s x.2) ⁻¹' cap v c) ∆
      {x | b ≤ ⟪step x.1 s x.2, (v : Space n)⟫}) =
      ∫ x, |capArea n (b / ‖step x.1 s x.2‖) - capArea n c| ∂ρ := by
  let f := fun x : Direction n × Space n ↦ (direction x.1 s x.2, ‖step x.1 s x.2‖)
  let E := {p : Direction n × ℝ | p.1 ∈ cap v c} ∆
    {p : Direction n × ℝ | b / p.2 ≤ ⟪(p.1 : Space n), (v : Space n)⟫}
  have hE : MeasurableSet E := by
    apply MeasurableSet.symmDiff ((isClosed_cap _ _).measurableSet.preimage measurable_fst)
    exact measurableSet_le (measurable_const.div measurable_snd) (by fun_prop)
  have hf : Measurable f := (measurable_direction s).prodMk (measurable_step s).norm
  have h_event : f ⁻¹' E = ((fun x ↦ direction x.1 s x.2) ⁻¹' cap v c) ∆
      {x | b ≤ ⟪step x.1 s x.2, (v : Space n)⟫} := by
    unfold E
    rw [Set.preimage_symmDiff]
    congr 1
    ext ⟨u, z⟩
    change b / ‖step u s z‖ ≤ ⟪‖step u s z‖⁻¹ • step u s z, (v : Space n)⟫ ↔
      b ≤ ⟪step u s z, (v : Space n)⟫
    rw [real_inner_smul_left, ← div_eq_inv_mul,
      div_le_div_iff_of_pos_right (norm_pos_iff.mpr (step_ne_zero _ _ _))]
  have hsections (r : ℝ) :
      (uniform n).real ((fun u ↦ (u, r)) ⁻¹' E) = |capArea n (b / r) - capArea n c| := by
    unfold E
    rw [Set.preimage_symmDiff]
    exact cap_symmDiff v c (b / r)
  have hmeasure : Measurable (fun r ↦ |capArea n (b / r) - capArea n c|) :=
    (((capArea_antitone n).measurable.comp
      (measurable_const.div measurable_id)).sub measurable_const).abs
  rw [← h_event, ← map_measureReal_apply hf hE]
  unfold f
  rw [map_direction_norm]
  have hm := (measurable_step (n := n) s).norm
  conv_rhs => rw [← integral_map hm.aemeasurable hmeasure.aestronglyMeasurable]
  simp_rw [← hsections]
  unfold Measure.real
  rw [Measure.prod_apply_symm hE, integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]

/-- The map from squared radius to the cap threshold is Lipschitz on
radii at least one. No tail truncation is needed. -/
private theorem threshold_stability {q r c : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    |c * r / q - c| ≤ |r ^ 2 - q ^ 2| := by
  have hq' : 0 < q := by linarith
  calc
    _ = c * |r - q| / q := by
      rw [show c * r / q - c = c * (r - q) / q by field_simp]
      rw [abs_div, abs_mul, abs_of_pos hq', abs_of_nonneg hc.1]
    _ ≤ c * |r - q| := div_le_self (mul_nonneg hc.1 (abs_nonneg _)) hq
    _ ≤ |r - q| := mul_le_of_le_one_left (abs_nonneg _) hc.2
    _ ≤ |r ^ 2 - q ^ 2| := by
      rw [sq_sub_sq, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by simpa [abs_of_pos (by linarith : 0 < r + q)]
        using (show 1 ≤ r + q by linarith))

omit [NeZero n] in
private theorem norm_step_ge_one (u : Direction n) (s : ℝ) (z : Space n) :
    1 ≤ ‖step u s z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_step_sq, one_pow]
  exact le_add_of_nonneg_right (by positivity)

private theorem threshold_fluctuation {c h s : ℝ} (v : Direction n) (z : Space n)
    (hh : h < 1) (hc : c ∈ Icc 0 h)
    (hb : c * √(1 + s ^ 2 * ((n : ℝ) - 1)) ≤ h) :
    let y := c * √(1 + s ^ 2 * ((n : ℝ) - 1)) / ‖step v s z‖
    y ∈ Icc 0 h ∧ |y - c| ≤ s ^ 2 * |‖proj v z‖ ^ 2 - ((n : ℝ) - 1)| := by
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (NeZero.one_le (n := n))
  have hnn : 0 ≤ 1 + s ^ 2 * ((n : ℝ) - 1) :=
    add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hn))
  have hq := norm_step_ge_one v s z
  have hr : 1 ≤ √(1 + s ^ 2 * ((n : ℝ) - 1)) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hn)))
  have hb' := mul_nonneg hc.1 (Real.sqrt_nonneg (1 + s ^ 2 * ((n : ℝ) - 1)))
  refine ⟨⟨div_nonneg hb' (norm_nonneg _), (div_le_self hb' hq).trans hb⟩, ?_⟩
  refine (threshold_stability hq hr ⟨hc.1, hc.2.trans hh.le⟩).trans ?_
  rw [Real.sq_sqrt hnn, norm_step_sq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _), abs_sub_comm]

/-- Use half of the available exponential moment to absorb the linear
factor in the relative cap-area bound. -/
private theorem mul_exp_le {x d t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (ht' : t ≤ 1/2) (hle : d ≤ t * x) :
    d * Real.exp d ≤ 2 * t * Real.exp x := by
  have hd' := hle.trans (mul_le_mul_of_nonneg_right ht' hx)
  have he : x ≤ 2 * Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  calc
    d * Real.exp d ≤ t * (2 * Real.exp (x / 2)) * Real.exp (x / 2) :=
      mul_le_mul (hle.trans (mul_le_mul_of_nonneg_left he ht))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, add_halves]
      ring

private theorem pointwise_bound {c h a : ℝ} (u : Direction n) (z : Space n)
    (hh : h < 1) (hc : c ∈ Icc 0 h)
    (hb : c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1)) ≤ h)
    (hη : a ^ 2 / √(n : ℝ) ≤ (1 - h) / 16) :
    let b := c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1))
    let x := |‖proj u z‖ ^ 2 - ((n : ℝ) - 1)| / (8 * √(n : ℝ))
    |capArea n (b / ‖step u (a / n) z‖) - capArea n c| ≤
      (16 * (a ^ 2 / √(n : ℝ)) / (1 - h) * capArea n c) * Real.exp x := by
  intro b x
  let y := b / ‖step u (a / n) z‖
  let t := 8 * (a ^ 2 / √(n : ℝ)) / (1 - h)
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hgap := sub_pos.mpr hh
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 / 2 := (div_le_iff₀ hgap).mpr (by linarith)
  obtain ⟨hy, hfluc⟩ := threshold_fluctuation u z hh hc hb
  have hdx : (n : ℝ) * |y - c| / (1 - h) ≤ t * x := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfluc hn.le) hgap.le).trans ?_
    unfold t x
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt hn.le]
    ring
  refine (CapLogRatio.abs_capArea_sub_le n hh hc hy).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_exp_le (by unfold x; positivity) ht ht' hdx) (capArea_nonneg n c)).trans ?_
  unfold t
  exact le_of_eq (by ring)

private theorem integrable_cap_error (v : Direction n) (b c s : ℝ) :
    Integrable (fun x ↦ |capArea n (b / ‖step x.1 s x.2‖) - capArea n c|) ρ := by
  have hm := ((capArea_antitone n).measurable.comp
    (measurable_const (a := b) |>.div (measurable_step (n := n) s).norm))
  refine Integrable.of_bound ((hm.sub measurable_const).abs.aestronglyMeasurable) 1 ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (abs_nonneg _), ← cap_symmDiff v]
  exact measureReal_le_one

/-- Relative error in replacing the norm of the step by the square root
of its second moment. The constant is independent of the pole and the cap
area. This permits summing the estimate over exponentially many caps. -/
theorem normalization_bound {c h a : ℝ} (v : Direction n) (ha : 0 < a) (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hb : c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1)) ≤ h)
    (hη : a ^ 2 / √(n : ℝ) ≤ (1 - h) / 16) :
    let b := c * √(1 + (a / n) ^ 2 * ((n : ℝ) - 1))
    (ρ).real (((fun x ↦ direction x.1 (a / n) x.2) ⁻¹' cap v c) ∆
      {x | b ≤ ⟪step x.1 (a / n) x.2, (v : Space n)⟫}) ≤
      (32 * Real.exp 1 / (1 - h) * (a ^ 2 / √(n : ℝ))) * capArea n c := by
  intro b
  let K := 16 * (a ^ 2 / √(n : ℝ)) / (1 - h) * capArea n c
  have hK : 0 ≤ K := mul_nonneg (div_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (pow_nonneg ha.le _) (Real.sqrt_nonneg _)))
    (sub_pos.mpr hh).le) (capArea_nonneg n _)
  rw [normalization_eq, integral_prod _ (integrable_cap_error v b c (a / n))]
  have hbound : (∫ _ : Direction n, K * (2 * Real.exp 1) ∂uniform n) =
      32 * Real.exp 1 / (1 - h) * (a ^ 2 / √(n : ℝ)) * capArea n c := by
    rw [integral_const, probReal_univ, one_smul]
    unfold K
    ring
  rw [← hbound]
  apply integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (integrable_const _)
  refine ae_of_all _ fun u ↦ ?_
  obtain ⟨hi, hm⟩ := radial_moment (NeZero.one_le (n := n)) u
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
    (hi.const_mul K) (ae_of_all _ fun z ↦ pointwise_bound u z hh hc hb hη)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm hK


end AWGN.Tangent
