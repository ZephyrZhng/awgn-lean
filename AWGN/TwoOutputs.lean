import AWGN.Concentration
import AWGN.CapDensity

/-!
# Two noisy outputs sharing a transmitted codeword

The two individual winning regions are caps around the received directions.
Their intersection is contained in a cap around the normalized sum of those
directions. We work with the actual sum of unit directions, even when the
two output lengths differ.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real RealInnerProductSpace Topology

namespace AWGN.Competition
open Scalar

variable {n : ℕ} {P l h : ℝ}

/-! ## Uniform choice of the five tolerances -/

/-- Two axial coordinates followed by three squared lengths, all normalized. -/
private abbrev Statistics := ℝ × ℝ × ℝ × ℝ × ℝ

private def stats (x : Space n × Space n) : Statistics :=
  (axial x.1 / √(n : ℝ), axial x.2 / √(n : ℝ), ‖x.1‖ ^ 2 / n, ‖x.2‖ ^ 2 / n,
    ‖x.1 + x.2‖ ^ 2 / n)

private def center : Statistics := (0, 0, 1, 1, 2)

private theorem stats_mem_ball {δ : ℝ} (hδ : 0 < δ) {x : Space n × Space n}
    (hx : TypicalNoise (δ / 2) x) : stats x ∈ Metric.ball center δ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
  have h : δ / 2 < δ := half_lt_self hδ
  simp only [Metric.mem_ball, stats, center, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero,
    abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨h₁.trans_lt h, h₂.trans_lt h, h₃.trans_lt h, h₄.trans_lt h, h₅.trans_lt h⟩

private def lengthScale (P a b : ℝ) : ℝ := √(P + 2 * √P * a + b)

private def height (P a b : ℝ) : ℝ := (√P + a) / lengthScale P a b

private def height₁ (P : ℝ) (x : Statistics) := height P x.1 x.2.2.1
private def height₂ (P : ℝ) (x : Statistics) := height P x.2.1 x.2.2.2.1

/-- Inner product of the output directions, from the polarization identity. -/
private def correlation (P : ℝ) (x : Statistics) : ℝ :=
  (P + √P * (x.1 + x.2.1) + (x.2.2.2.2 - x.2.2.1 - x.2.2.2.1) / 2) /
    (lengthScale P x.1 x.2.2.1 * lengthScale P x.2.1 x.2.2.2.1)

private def sumHeight (P : ℝ) (x : Statistics) : ℝ :=
  (height₁ P x + height₂ P x) / √(2 + 2 * correlation P x)

private theorem geometry_near_center (hP : 0 < P) (hl' : l < √(P / (1 + P)))
    (hh' : h < √(2 * (√(P / (1 + P))) ^ 2 / (1 + (√(P / (1 + P))) ^ 2))) :
    ∀ᶠ x in 𝓝 center, l < height₁ P x ∧ l < height₂ P x ∧ h < sumHeight P x := by
  let a := √(P / (1 + P))
  have ha : 0 < a := by unfold a; positivity
  have hr : 0 < lengthScale P 0 1 := by unfold lengthScale; positivity
  have hc₁ : ContinuousAt (height₁ P) center := by
    unfold height₁ height
    apply ContinuousAt.div
    · fun_prop
    · unfold lengthScale; fun_prop
    · exact hr.ne'
  have hc₂ : ContinuousAt (height₂ P) center := by
    unfold height₂ height
    apply ContinuousAt.div
    · fun_prop
    · unfold lengthScale; fun_prop
    · exact hr.ne'
  have hc₃ : ContinuousAt (correlation P) center := by
    unfold correlation
    apply ContinuousAt.div
    · fun_prop
    · unfold lengthScale; fun_prop
    · exact (mul_pos hr hr).ne'
  have h₁ : height₁ P center = a := by
    simp [height₁, height, center, lengthScale, a, Real.sqrt_div hP.le, add_comm P 1]
  have h₂ : height₂ P center = a := h₁
  have h₃ : correlation P center = a ^ 2 := by
    simp only [correlation, center, lengthScale, mul_zero, add_zero, a,
      Real.sq_sqrt (by positivity : 0 ≤ P / (1 + P)), Real.mul_self_sqrt (by positivity : 0 ≤ P + 1)]
    rw [add_comm P 1]
    ring
  have hg : 0 < √(2 + 2 * correlation P center) := by rw [h₃]; positivity
  have hc : ContinuousAt (sumHeight P) center := by
    unfold sumHeight
    exact (hc₁.add hc₂).div (continuousAt_const.add (continuousAt_const.mul hc₃)).sqrt hg.ne'
  have hsum : h < sumHeight P center := by
    unfold sumHeight
    rw [h₁, h₂, h₃]
    refine lt_of_lt_of_eq hh' ?_
    change √(2 * a ^ 2 / (1 + a ^ 2)) = _
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 2 + 2 * a ^ 2)]
    field_simp
    ring
  exact (hc₁.tendsto.eventually_const_lt (h₁ ▸ hl')).and
    ((hc₂.tendsto.eventually_const_lt (h₂ ▸ hl')).and (hc.tendsto.eventually_const_lt hsum))

/-! ## Deterministic geometry of the two caps -/

variable [NeZero n]

/-- Dividing both received vectors by the same positive `√n` preserves
the competitors and keeps all expressions on a constant scale. -/
private def scaled (P : ℝ) (z : Space n) :=
  √P • (pole n : Space n) + (√(n : ℝ))⁻¹ • z

private theorem received_eq_scaled (P : ℝ) (z : Space n) :
    received P z = √(n : ℝ) • scaled P z := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [received, scaled, smul_add, smul_smul, smul_inv_smul₀ (by positivity),
    Real.sqrt_mul hn.le]

private theorem scaled_inner (P : ℝ) (z : Space n) :
    ⟪scaled P z, (pole n : Space n)⟫ = √P + axial z / √(n : ℝ) := by
  rw [scaled, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_direction, inner_pole, one_pow, mul_one, div_eq_inv_mul]

private theorem scaled_norm (hP : 0 < P) (z : Space n) :
    ‖scaled P z‖ = lengthScale P (axial z / √(n : ℝ)) (‖z‖ ^ 2 / n) := by
  have h : ‖scaled P z‖ ^ 2 =
      P + 2 * √P * (axial z / √(n : ℝ)) + ‖z‖ ^ 2 / n := by
    rw [scaled, norm_add_sq_real, norm_smul, norm_smul, norm_direction, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hP.le,
      Real.sq_sqrt (Nat.cast_nonneg n), real_inner_smul_left, real_inner_smul_right,
      real_inner_comm z, inner_pole]
    ring
  rw [lengthScale, ← h, Real.sqrt_sq (norm_nonneg _)]

private theorem scaled_pair (hP : 0 < P) (z w : Space n) :
    ⟪scaled P z, scaled P w⟫ =
      P + √P * (axial z / √(n : ℝ) + axial w / √(n : ℝ)) +
        (‖z + w‖ ^ 2 / n - ‖z‖ ^ 2 / n - ‖w‖ ^ 2 / n) / 2 := by
  rw [scaled, scaled, inner_add_right, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_direction,
    one_pow, mul_one, Real.mul_self_sqrt hP.le, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_pole, real_inner_comm w (pole n : Space n), inner_pole, norm_add_sq_real]
  have he : (√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ * ⟪z, w⟫) = ⟪z, w⟫ / n := by
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]
  rw [he]
  ring

private theorem wins_subset (hP : 0 < P) (z : Space n)
    (hu : scaled P z ≠ 0) :
    wins P z ⊆ cap (radialProjection (scaled P z))
      (height P (axial z / √(n : ℝ)) (‖z‖ ^ 2 / n)) := by
  intro v hv
  change ⟪received P z, (pole n : Space n)⟫ ≤ ⟪received P z, (v : Space n)⟫ at hv
  rw [received_eq_scaled, real_inner_smul_left, real_inner_smul_left] at hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hs := le_of_mul_le_mul_left hv (Real.sqrt_pos.mpr hn)
  change _ ≤ ⟪(v : Space n), (radialProjection (scaled P z) : Space n)⟫
  rw [radialProjection_eq hu, real_inner_smul_right, real_inner_comm (scaled P z),
    ← div_eq_inv_mul, height, ← scaled_norm hP, ← scaled_inner]
  exact div_le_div_of_nonneg_right hs (norm_nonneg _)

private theorem correlation_eq (hP : 0 < P) {z w : Space n}
    (hz : scaled P z ≠ 0) (hw : scaled P w ≠ 0) :
    correlation P (stats (z, w)) =
      ⟪(radialProjection (scaled P z) : Space n), (radialProjection (scaled P w) : Space n)⟫ := by
  rw [radialProjection_eq hz, radialProjection_eq hw, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, ← mul_inv, ← div_eq_inv_mul,
    scaled_pair hP, scaled_norm hP, scaled_norm hP]
  rfl

/-- An intersection of caps lies in the cap whose pole is the normalized
sum of their centers. Positivity of the claimed height excludes antipodes. -/
private theorem caps_inter_le (u w : Direction n) {a b : ℝ}
    (hh : 0 < h) (ht : h < (a + b) / √(2 + 2 * ⟪(u : Space n), (w : Space n)⟫)) :
    (uniform n).real (cap u a ∩ cap w b) ≤ capArea n h := by
  have he : √(2 + 2 * ⟪(u : Space n), (w : Space n)⟫) = ‖(u : Space n) + (w : Space n)‖ := by
    have hs : ‖(u : Space n) + (w : Space n)‖ ^ 2 = 2 + 2 * ⟪(u : Space n), (w : Space n)⟫ := by
      rw [norm_add_sq_real, norm_direction, norm_direction]
      ring
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [he] at ht
  have hu : (u : Space n) + (w : Space n) ≠ 0 := by
    intro hc
    rw [hc, norm_zero, div_zero] at ht
    exact hh.not_ge ht.le
  rw [← cap_real_eq (radialProjection ((u : Space n) + (w : Space n)))]
  refine measureReal_mono ?_
  rintro v ⟨hv, hw⟩
  change h ≤ ⟪(v : Space n), (radialProjection ((u : Space n) + (w : Space n)) : Space n)⟫
  rw [radialProjection_eq hu, real_inner_smul_right, inner_add_right, ← div_eq_inv_mul]
  exact ht.le.trans (div_le_div_of_nonneg_right (add_le_add hv hw) (norm_nonneg _))

/-- A fixed tolerance works in every dimension. Both marginal cap heights
are above `l`, and the cap containing the intersection has height above `h`.
The two individual probabilities correspond to the two independent noise
realizations, with a single shared competitor for the joint probability. -/
theorem two_outputs (hP : 0 < P) (hl : 0 < l) (hl' : l < √(P / (1 + P)))
    (hh : 0 < h) (hh' : h < √(2 * (√(P / (1 + P))) ^ 2 / (1 + (√(P / (1 + P))) ^ 2))) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ x : Space n × Space n,
      TypicalNoise η x →
      Competitors.p (uniform n) (hit n P) x.1 ≤ capArea n l ∧
      Competitors.p (uniform n) (hit n P) x.2 ≤ capArea n l ∧
      Competitors.q (uniform n) (hit n P) x ≤ capArea n h := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (geometry_near_center hP hl' hh')
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro n _ _ x hx
  obtain ⟨h₁, h₂, h₃⟩ := hball (stats_mem_ball hδ hx)
  have hpos (z : Space n)
      (hz : l < height P (axial z / √(n : ℝ)) (‖z‖ ^ 2 / n)) : scaled P z ≠ 0 := by
    intro he
    rw [height, ← scaled_norm hP, he, norm_zero, div_zero] at hz
    exact hl.not_ge hz.le
  have hz := hpos x.1 h₁
  have hw := hpos x.2 h₂
  have hc₁ := wins_subset hP x.1 hz
  have hc₂ := wins_subset hP x.2 hw
  refine ⟨?_, ?_, ?_⟩
  · refine (measureReal_mono (μ := uniform n) hc₁).trans ?_
    rw [cap_real_eq]
    exact capArea_antitone n h₁.le
  · refine (measureReal_mono (μ := uniform n) hc₂).trans ?_
    rw [cap_real_eq]
    exact capArea_antitone n h₂.le
  · refine (measureReal_mono (μ := uniform n) (Set.inter_subset_inter hc₁ hc₂)).trans ?_
    apply caps_inter_le _ _ hh
    rw [← correlation_eq hP hz hw]
    exact h₃


end AWGN.Competition
