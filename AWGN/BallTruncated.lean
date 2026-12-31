import AWGN.BallChange
import AWGN.BallPerturbation
import AWGN.ConditionalStudent

/-!
# Truncation of the Gaussian information density

At full power the information threshold, in coordinates aligned with the
transmitted vector, is a linear event perturbed by three small coefficients.
The bound on the coefficients is uniform in the logarithmic size window.
Rotational invariance transfers the mass and the truncated first moment to
these coordinates for every signal direction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology RealInnerProductSpace

namespace AWGN.Ball

open Channel Scalar

variable {n d : ℕ} {P : ℝ}

local notation "γ[" d "]" => stdGaussian (Space d)
local notation "ρ[" d "]" => Measure.prod (gaussianReal 0 1) γ[d]

private def offset (n : ℕ) (P ε L : ℝ) :=
  (L - coneCenter n P ε + coneConstant P (normalQuantile ε) + Real.log n / 2) /
    √(n : ℝ) / alpha P

private def radialCoeff (n : ℕ) (P : ℝ) := a P * (√(1 - 1 / (n : ℝ)) - 1)

private def axialCoeff (n : ℕ) (P : ℝ) := (√P / 2) / √(n : ℝ)

private theorem coefficients (hP : 0 < P) (ε D : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℝ, |L - coneCenter n P ε| ≤ D →
      |offset n P ε L| + |radialCoeff n P| + 2 * |axialCoeff n P| ≤ ξ := by
  have ha := alpha_pos hP
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n / √(n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.sqrt_eq_rpow]
      using (isLittleO_log_rpow_rpow_atTop 1
        (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  let C := coneConstant P (normalQuantile ε)
  have hc : Tendsto (fun n : ℕ =>
      ((D + |C|) / √(n : ℝ) + Real.log n / √(n : ℝ) / 2) / alpha P) atTop (𝓝 0) := by
    simpa using ((ht.const_div_atTop (D + |C|)).add (hl.div_const 2)).div_const (alpha P)
  have hr : Tendsto (fun n : ℕ => radialCoeff n P) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
    simpa [radialCoeff] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt.sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (a P)
  have hs : Tendsto (fun n : ℕ => axialCoeff n P) atTop (𝓝 0) :=
    ht.const_div_atTop (√P/2)
  have hh := (hc.add hr.abs).add (hs.abs.const_mul 2)
  simp only [abs_zero, mul_zero, add_zero] at hh
  filter_upwards [hh.eventually_le_const hξ, eventually_ge_atTop 1] with n hn hn' L hL
  refine le_trans (add_le_add_left (add_le_add_left ?_ _) _) hn
  unfold offset
  rw [abs_div, abs_of_pos ha, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [div_right_comm (Real.log n), ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn')
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add_left hL _))
    (abs_of_nonneg (div_nonneg hlog (by norm_num : (0 : ℝ) ≤ 2))).le)

private theorem threshold_eq (hP : 0 < P) (hn : 0 < n) (ε κ L : ℝ) :
    L - 2 * κ * √(n:ℝ) =
      n * capacity P + √(n:ℝ) * alpha P *
        (sigma P * (normalQuantile ε - 2 * κ / √(dispersion P)) + offset n P ε L) := by
  have ha := alpha_pos hP
  have hs := sigma_pos hP
  have hn' : 0 < (n : ℝ) := by positivity
  unfold offset coneCenter
  rw [Real.sqrt_mul hn'.le, ← alpha_mul_sigma hP]
  dsimp only
  field_simp
  ring

private theorem radial_eq (hP : 0 < P) (d : ℕ) :
    a P + radialCoeff (d + 1) P = axialCoeff (d + 1) P * √(2 * (d:ℝ)) := by
  unfold radialCoeff axialCoeff a
  rw [show 1 - 1 / ((d+1 : ℕ) : ℝ) = (d : ℝ) / ((d+1 : ℕ) : ℝ) by
    push_cast
    field_simp
    ring, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem info_eq (hP : 0 < P) (hd : 0 < d) (u : Direction (d+1))
    (w : ℝ × Space d) (z : Space (d+1))
    (hi : ⟪z, (u : Space (d+1))⟫ = w.1) (hn : ‖z‖^2 = w.1^2 + ‖w.2‖^2) :
    info P √(((d+1 : ℕ) : ℝ)*P) u z =
      ((d+1 : ℕ) : ℝ) * capacity P + √((d+1 : ℕ) : ℝ) * alpha P *
        (w.1 - ((a P + radialCoeff (d+1) P) * B w.2 + axialCoeff (d+1) P * (w.1^2 - 1))) := by
  rw [info, hi, hn, radial_eq hP, B, mul_assoc (axialCoeff _ _) (√(2 * (d:ℝ))),
    mul_div_cancel₀ _ (by positivity : √(2 * (d:ℝ)) ≠ 0)]
  rw [Real.sq_sqrt (by positivity), Real.sqrt_mul (by positivity)]
  unfold axialCoeff alpha
  push_cast
  field_simp
  ring_nf
  rw [Real.sq_sqrt hP.le]
  ring

private theorem coordinates (d : ℕ) (u : Direction (d+1)) :
    ∃ T : ℝ × Space d → Space (d+1), MeasurePreserving T ρ[d] γ[d+1] ∧
      (∀ w, ⟪T w, (u : Space (d+1))⟫ = w.1) ∧
      (∀ w, ‖T w‖^2 = w.1^2 + ‖w.2‖^2) := by
  let p : Direction (d+1) := axis 0
  let e := (ℝ ∙ ((p : Space (d+1)) - (u : Space (d+1))))ᗮ.reflection
  have he : e p = (u : Space (d+1)) :=
    Submodule.reflection_sub ((norm_direction p).trans (norm_direction u).symm)
  have hp : MeasurePreserving e γ[d+1] γ[d+1] := ⟨by fun_prop, stdGaussian_map e⟩
  refine ⟨e ∘ joinAxial, hp.comp (joinAxial_preserving d), ?_, ?_⟩
  · rintro ⟨x, z⟩
    rw [Function.comp_apply, ← he, e.inner_map_map]
    simp [p, axis, EuclideanSpace.inner_single_right, joinAxial_zero]
  · rintro ⟨x, z⟩
    rw [Function.comp_apply, e.norm_map, joinAxial_norm_sq]

private theorem integral_coordinates {T : ℝ × Space d → Space (d+1)}
    (hp : MeasurePreserving T ρ[d] γ[d+1]) (u : Direction (d+1))
    (hi : ∀ w, ⟪T w, (u : Space (d+1))⟫ = w.1)
    {E : Set (Space (d+1))} (hE : MeasurableSet E) :
    (∫ z in E, ⟪z, (u : Space (d+1))⟫ ∂γ[d+1]) = ∫ w in T ⁻¹' E, w.1 ∂ρ[d] := by
  rw [← integral_indicator hE, ← hp.map_eq, integral_map hp.measurable.aemeasurable
    (by fun_prop), ← integral_indicator (hE.preimage hp.measurable)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : T w ∈ E <;> simp [Set.indicator, hw, hi]

/-- Both limits in the truncated information estimate, uniformly over
signal directions and all message counts in the prescribed window. -/
theorem truncated (hP : 0 < P) (ε κ D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ M : ℕ, 0 < M →
      |Real.log M - coneCenter n P ε| ≤ D → ∀ u : Direction n,
      let zκ := normalQuantile ε - 2 * κ / √(dispersion P)
      let E := {z | Real.log M - 2 * κ * √(n:ℝ) ≤ info P √(n*P) u z}
      |(γ[n]).real E - (1 - normalCDF zκ)| ≤ δ ∧
      |(∫ z in E, ⟪z, (u : Space n)⟫ ∂γ[n]) - gaussianPDFReal 0 1 zκ / sigma P| ≤ δ := by
  let zκ := normalQuantile ε - 2 * κ / √(dispersion P)
  obtain ⟨ξ, hξ, he⟩ := perturbed_linear hP (sigma P * zκ) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop (N+2), coefficients hP ε D hξ]
    with n hn hc
  cases n with
  | zero => omega
  | succ d =>
    intro _ M _ hL u
    let E := {z | Real.log M - 2 * κ * √((d+1 : ℕ) : ℝ) ≤ info P √(((d+1 : ℕ) : ℝ)*P) u z}
    have hE : MeasurableSet E :=
      measurableSet_le measurable_const (continuous_info _ _ _).measurable
    obtain ⟨T, hp, hi, hnorm⟩ := coordinates d u
    have he' := hN d (by omega) (T ⁻¹' E) (hE.preimage hp.measurable)
      _ _ _ (hc _ hL)
    rw [mul_div_cancel_left₀ _ (sigma_pos hP).ne', hp.measureReal_preimage hE.nullMeasurableSet,
      ← integral_coordinates hp u hi hE] at he'
    refine he' ?_
    intro w
    change Real.log M - 2 * κ * √((d+1 : ℕ) : ℝ) ≤
      info P √(((d+1 : ℕ) : ℝ)*P) u (T w) ↔ _
    rw [info_eq hP (by omega : 0 < d) u w (T w) (hi w) (hnorm w),
      threshold_eq hP (Nat.succ_pos d) ε κ (Real.log M), add_le_add_iff_left,
      mul_le_mul_iff_right₀ (mul_pos (by positivity) (alpha_pos hP))]
    unfold zκ
    constructor <;> intro h <;> linarith only [h]

end AWGN.Ball
