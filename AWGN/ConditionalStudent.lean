import AWGN.CapDensity
import AWGN.StudentFunctions
import AWGN.NormalTaylor

/-!
# Conditioning the noncentral Student statistic

Separate the axial Gaussian from the transverse radius. A global algebraic
expansion of the radius controls the conditional threshold even at radius zero.
A fourth moment estimate then bounds the integrated Taylor error uniformly in
the compact range of offsets.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology

namespace AWGN.Scalar

open Channel

variable {d : ℕ} {P u H : ℝ}

local notation "γ[" d "]" => stdGaussian (Space d)

/-! ## Exact conditional law -/

theorem axial_joinAxial (t : ℝ) (z : Space d) : axial (joinAxial (t, z)) = t := by
  rw [axial, dif_pos (Nat.succ_pos d)]
  exact joinAxial_zero _ _

theorem residual_joinAxial (t : ℝ) (z : Space d) :
    residual (joinAxial (t, z)) = ‖z‖ ^ 2 := by
  have h : ∀ y : Space (d + 1), ‖y‖ ^ 2 = axial y ^ 2 + residual y := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, residual, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [axial, Real.norm_eq_abs]
  have he := h (joinAxial (t, z))
  rw [axial_joinAxial, joinAxial_norm_sq] at he
  exact (add_left_cancel he).symm

/-- The exact Gaussian threshold given a realization of the other `d`
coordinates. We write the ratio of the radius to `√d` without squaring. -/
def conditionalArg (P u : ℝ) (z : Space d) : ℝ :=
  let R := √((d + 1 : ℝ) * P)
  (R + u) * (‖z‖ / √(d : ℝ)) - R

theorem studentCDF_eq_integral [NeZero d] (P u : ℝ) :
    studentCDF (d + 1) P (√((d + 1 : ℝ) * P) + u) =
      ∫ z : Space d, normalCDF (conditionalArg P u z) ∂γ[d] := by
  let v := √((d + 1 : ℝ) * P) + u
  let E := {z : Space (d + 1) | student P z ≤ v}
  have hE : MeasurableSet E := measurableSet_le (measurable_student _) measurable_const
  have hjoin := joinAxial_preserving d
  have hm := hE.preimage hjoin.measurable
  change (γ[d + 1]).real E = _
  rw [← hjoin.map_eq, map_measureReal_apply hjoin.measurable hE, Measure.real,
    Measure.prod_apply_symm hm, ← integral_toReal (measurable_measure_prodMk_right hm).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards [gaussian_ne_zero_ae d] with z hz
  change (gaussianReal 0 1).real ((fun t ↦ (t, z)) ⁻¹' (joinAxial ⁻¹' E)) =
    cdf (gaussianReal 0 1) _
  rw [cdf_eq_real]
  congr 1
  ext t
  change student P (joinAxial (t, z)) ≤ v ↔ t ≤ conditionalArg P u z
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hz' := norm_pos_iff.mpr hz
  simp only [student, axial_joinAxial, residual_joinAxial, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [div_le_iff₀ (by positivity), add_comm, ← le_sub_iff_add_le]
  rfl

/-! ## Fourth moment of the standardized squared radius -/

theorem integrable_B_fourth (d : ℕ) : Integrable (fun z : Space d ↦ B z ^ 4) γ[d] := by
  simp only [B, div_pow]
  exact (Chi.integrable_centered_pow d 4).div_const _

theorem B_fourth_le (hd : 0 < d) :
    (∫ z : Space d, B z ^ 4 ∂γ[d]) ≤ 15 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  simp only [B, div_pow]
  rw [integral_div, Chi.fourth_sq, show √(2 * d : ℝ) ^ 4 = (2 * d : ℝ) ^ 2 by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ## A global second-order bound for the square root

Write `s = √n`, `r = √(n-1)`, `Y = ‖z‖/r`, and `q = B/√2`. The identity
`r(Y-1)(Y+1) = 2q` holds on the entire support. Rather than bound a third
derivative near zero, we subtract the quadratic approximation directly.
-/

private theorem radius_coefficients {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (he : s ^ 2 = r ^ 2 + 1) :
    s / r ≤ 2 ∧ s ^ 2 * (s / r - 1) ∈ Icc (0 : ℝ) 1 := by
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  have hsr := one_le_mul_of_one_le_of_one_le hr hs
  have hid : s ^ 2 * (s / r - 1) = s ^ 2 / (r * (s + r)) := by
    field_simp
    nlinarith
  rw [hid]
  refine ⟨(div_le_iff₀ hr').mpr ?_, by positivity, (div_le_one (by positivity)).mpr ?_⟩
  · nlinarith
  · nlinarith

private theorem argument_error {r s Y q p W : ℝ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (he : s ^ 2 = r ^ 2 + 1)
    (hY : 0 ≤ Y) (hq : (Y - 1) * (Y + 1) * r = 2 * q)
    (hp : 0 ≤ p) (hu : |u| ≤ H)
    (hw : 1 ≤ W) (hw₁ : |q| ≤ W) (hw₂ : q ^ 2 ≤ W) :
    s ^ 2 * |(s * p + u) * Y - s * p -
      (u + p * q + 1 / s * (u * q - p / 2 * q ^ 2))| ≤
      (26 * p + 10 * H) * W ^ 2 := by
  let A := s * (Y - 1)
  let E := s ^ 2 * (s / r - 1)
  let D := s * (A - q)
  have hr' : 0 < r := by linarith
  have hs' : 0 < s := by linarith
  have hw' : 0 ≤ W := by linarith
  have hw'' := le_self_pow₀ hw (by decide : 2 ≠ 0)
  obtain ⟨hsr, hE₀, hE₁⟩ := radius_coefficients hr hs he
  have hA : |A| ≤ 4 * |q| := by
    have hid : A * (Y + 1) = s / r * (2 * q) := by
      unfold A
      rw [← hq]
      field_simp
    calc
      _ ≤ |A| * |Y + 1| := le_mul_of_one_le_right (abs_nonneg _)
        (by rw [abs_of_pos (by positivity : 0 < Y + 1)]; linarith)
      _ = s / r * (2 * |q|) := by
        rw [← abs_mul, hid, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < s / r),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hsr (abs_nonneg q)]
  have hD : |D| ≤ 10 * W := by
    have hid : D = E / s * q - A ^ 2 / 2 := by
      unfold D A E
      field_simp
      linear_combination s * hq
    have hE : |E / s| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hE₀ hs'.le)]
      exact (div_le_one hs').mpr (hE₁.trans hs)
    have hsq : A ^ 2 ≤ (4 * q) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_mul 4 q, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; exact hA)
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A ^ 2 / 2)]
    linarith only [hsq, hw₁, hw₂, mul_le_mul_of_nonneg_right hE (abs_nonneg q), hw']
  have hmain : |E * q - D * (A + q) / 2| ≤ 26 * W ^ 2 := by
    have hA' : |A + q| ≤ 5 * W :=
      (abs_add_le _ _).trans (by linarith only [hA, hw₁])
    have h₁ : |E * q| ≤ W := by
      rw [abs_mul, abs_of_nonneg hE₀]
      exact (mul_le_of_le_one_left (abs_nonneg q) hE₁).trans hw₁
    have h₂ := mul_le_mul hD hA' (abs_nonneg _) (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul D, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h₁, h₂, hw'']
  have hidentity :
      s ^ 2 * ((s * p + u) * Y - s * p -
        (u + p * q + 1 / s * (u * q - p / 2 * q ^ 2))) =
        p * (E * q - D * (A + q) / 2) + u * D := by
    unfold D E A
    field_simp
    linear_combination s ^ 2 * p * hq
  rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul, hidentity]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul u, abs_of_nonneg hp]
  have hHD := mul_le_mul hu (hD.trans (mul_le_mul_of_nonneg_left hw'' (by norm_num)))
    (abs_nonneg _) ((abs_nonneg _).trans hu)
  linarith only [mul_le_mul_of_nonneg_left hmain hp, hHD]

private theorem q_bounds (b : ℝ) : |b / √2| ≤ 1 + b ^ 2 ∧ (b / √2) ^ 2 ≤ 1 + b ^ 2 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < √(2 : ℝ)), div_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · refine (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans ?_
    nlinarith [sq_abs b, sq_nonneg (|b| - 1)]
  · nlinarith

private theorem J_eq (P u b : ℝ) :
    J P u b = u * (b / √2) - √P / 2 * (b / √2) ^ 2 := by
  rw [J, div_pow, Real.sq_sqrt (by norm_num)]
  ring

private theorem J_bound (P : ℝ) (hu : |u| ≤ H) (b : ℝ) :
    |J P u b| ≤ (H + √P) * (1 + b ^ 2) := by
  have hH := (abs_nonneg _).trans hu
  rw [J_eq, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul hu (q_bounds b).1 (abs_nonneg _) hH
  · rw [abs_of_nonneg (by positivity : 0 ≤ √P / 2 * (b / √2) ^ 2)]
    exact mul_le_mul (by linarith [Real.sqrt_nonneg P]) (q_bounds b).2
      (sq_nonneg _) (Real.sqrt_nonneg _)

/-- An error estimate on the entire support of the conditional argument.
The square of `1+B²` also bounds the quadratic remainder of the CDF. -/
theorem conditionalArg_bound (hd : 0 < d) (hP : 0 < P) (hu : |u| ≤ H) (z : Space d) :
    (d + 1 : ℝ) * |conditionalArg P u z -
      (u + a P * B z + 1 / √(d + 1 : ℝ) * J P u (B z))| ≤
      (26 * √P + 10 * H) * (1 + B z ^ 2) ^ 2 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr := Real.one_le_sqrt.mpr hd'
  have hs : 1 ≤ √(d + 1 : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have he : √(d + 1 : ℝ) ^ 2 = √(d : ℝ) ^ 2 + 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hq : (‖z‖ / √(d : ℝ) - 1) * (‖z‖ / √(d : ℝ) + 1) * √(d : ℝ) =
      2 * (B z / √2) := by
    rw [B, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]
  have h := argument_error hr hs he (by positivity) hq (Real.sqrt_nonneg P) hu
    (le_add_of_nonneg_right (sq_nonneg _)) (q_bounds _).1 (q_bounds _).2
  have ha : a P * B z = √P * (B z / √2) := by
    rw [a, Real.sqrt_div hP.le]
    ring
  rw [Real.sq_sqrt (by positivity)] at h
  unfold conditionalArg
  rw [Real.sqrt_mul (by positivity : 0 ≤ (d + 1 : ℝ)), J_eq, ha]
  exact h

private def errorScale (P H : ℝ) : ℝ := 26 * √P + 10 * H + (H + √P) ^ 2

private theorem cdf_error_bound (hd : 0 < d) (hP : 0 < P) (hu : |u| ≤ H) (z : Space d) :
    |normalCDF (conditionalArg P u z) -
      (f P u (B z) + 1 / √(d + 1 : ℝ) * g P u (B z))| ≤
    (2 * errorScale P H / (d + 1 : ℝ)) * (1 + B z ^ 4) := by
  let x := u + a P * B z
  let h := 1 / √(d + 1 : ℝ) * J P u (B z)
  have hN : 0 < (d + 1 : ℝ) := by positivity
  have hH := (abs_nonneg _).trans hu
  have hscale : 0 ≤ errorScale P H := by unfold errorScale; positivity
  have hq : (d + 1 : ℝ) * h ^ 2 ≤ (H + √P) ^ 2 * (1 + B z ^ 2) ^ 2 := by
    unfold h
    rw [mul_pow, div_pow, Real.sq_sqrt hN.le, one_pow, ← mul_assoc, mul_div_cancel₀ _ hN.ne',
      one_mul, ← mul_pow]
    exact sq_le_sq.mpr ((J_bound P hu _).trans (le_abs_self _))
  have hg : f P u (B z) + 1 / √(d + 1 : ℝ) * g P u (B z) =
      normalCDF x + h * Gaussian.density x := by
    unfold f h g x
    rw [mul_assoc]
  rw [hg]
  refine (abs_sub_le _ (normalCDF (x + h)) _).trans
    ((add_le_add (cdf_lipschitz _ _) (cdf_taylor _ _)).trans ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀' hN, mul_add]
  refine (add_le_add (conditionalArg_bound hd hP hu z) hq).trans ?_
  rw [← add_mul, mul_comm 2 (errorScale P H), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - B z ^ 2)]) hscale

/-! ## Averaged conditional estimate -/

private theorem normalCDF_integrable {k : Space d → ℝ} (hk : Measurable k) :
    Integrable (fun z ↦ normalCDF (k z)) γ[d] := by
  refine Integrable.of_bound (continuous_normalCDF.measurable.comp hk).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun z ↦ ?_
  change ‖normalCDF (k z)‖ ≤ 1
  rw [normalCDF, cdf_eq_real, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private theorem g_B_integrable (P u : ℝ) (d : ℕ) :
    Integrable (fun z : Space d ↦ g P u (B z)) γ[d] := by
  have hs : Integrable (fun z : Space d ↦ B z ^ 2) γ[d] := by
    simp only [B, div_pow]
    exact (Chi.integrable_centered_pow d 2).div_const _
  have hm : Measurable Gaussian.density :=
    (continuous_iff_continuousAt.mpr fun t ↦ (Gaussian.hasDerivAt_density t).continuousAt).measurable
  have h : Integrable (fun z : Space d ↦ (|u| + √P) * (1 + B z ^ 2)) γ[d] :=
    ((integrable_const _).add hs).const_mul _
  refine h.mono' (by unfold g J B; fun_prop) (ae_of_all _ fun z ↦ ?_)
  simp only [Real.norm_eq_abs, g, abs_mul, abs_of_nonneg (Gaussian.density_nonneg _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (density_le_one _)).trans (J_bound P le_rfl _)

private theorem conditionalStudent_succ (hd : 0 < d) (hP : 0 < P) (hu : |u| ≤ H) :
    |studentCDF (d + 1) P (√((d + 1 : ℝ) * P) + u) -
      ((∫ z : Space d, f P u (B z) ∂γ[d]) +
        1 / √(d + 1 : ℝ) * (∫ z : Space d, g P u (B z) ∂γ[d]))| ≤
      32 * errorScale P H / (d + 1 : ℝ) := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have hi : Integrable (fun z : Space d ↦ normalCDF (conditionalArg P u z)) γ[d] :=
    normalCDF_integrable (by unfold conditionalArg; fun_prop)
  have hf : Integrable (fun z : Space d ↦ f P u (B z)) γ[d] :=
    normalCDF_integrable (k := fun z ↦ u + a P * B z) (by unfold B; fun_prop)
  have hg := (g_B_integrable P u d).const_mul (1 / √(d + 1 : ℝ))
  have hw : Integrable (fun z : Space d ↦ 1 + B z ^ 4) γ[d] :=
    (integrable_const _).add (integrable_B_fourth d)
  have hfg : Integrable (fun z : Space d ↦ f P u (B z) +
      1 / √(d + 1 : ℝ) * g P u (B z)) γ[d] := hf.add hg
  rw [studentCDF_eq_integral, ← integral_const_mul, ← integral_add hf hg,
    ← integral_sub hi hfg]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hi.sub hfg).abs
    (hw.const_mul (2 * errorScale P H / (d + 1 : ℝ))) (cdf_error_bound hd hP hu)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_B_fourth _),
    integral_const, probReal_univ, one_smul]
  have hH := (abs_nonneg _).trans hu
  have hk : 0 ≤ errorScale P H := by unfold errorScale; positivity
  calc
    _ ≤ 2 * errorScale P H / (d + 1 : ℝ) * (1 + 15) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (B_fourth_le hd)) (by positivity)
    _ = _ := by ring

/-- Uniform expansion of the actual noncentral Student CDF before the
chi-square interpolation step. The constant is independent of `n` and `u`. -/
theorem conditionalStudent (hP : 0 < P) (H : ℝ) (hH : 0 < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ H →
      |studentCDF n P (√(n * P) + u) -
        ((∫ z, f P u (B z) ∂γ[n - 1]) +
          1 / √(n : ℝ) * (∫ z, g P u (B z) ∂γ[n - 1]))| ≤ K / n := by
  refine ⟨32 * errorScale P H, by unfold errorScale; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn u hu
  cases n with
  | zero => omega
  | succ d =>
    simpa only [Nat.cast_add, Nat.cast_one, Nat.succ_sub_one] using!
      conditionalStudent_succ (d := d) (by omega) hP hu


end AWGN.Scalar
