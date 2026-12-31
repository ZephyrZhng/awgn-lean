import AWGN.Competition
import AWGN.GaussianBounds

/-!
# A distant competitor wins with exponentially small probability

Project the Gaussian noise onto the unit chord pointing from the pole to
the competitor. A tie or a win requires the noise to reach the perpendicular
bisector. The one-dimensional tail bound is uniform off a fixed cap.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Competition

variable {n : ℕ} [NeZero n] {P c : ℝ}

omit [NeZero n] in
private theorem projection_tail {u : Space n} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (Space n)).real ((innerSL ℝ u) ⁻¹' Ici t) ≤ Real.exp (-t ^ 2 / 2) := by
  have hlaw : (stdGaussian (Space n)).map (innerSL ℝ u) = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, hu]
    simp
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← map_measureReal_apply (innerSL ℝ u).continuous.measurable measurableSet_Ici,
    hlaw, ← measureReal_congr Ioi_ae_eq_Ici]
  have h := Gaussian.tail_shift 0 ht
  simp only [zero_add, neg_zero, zero_mul, zero_sub, ← neg_div] at h
  exact h.trans (mul_le_of_le_one_right (Real.exp_pos _).le
    (show Gaussian.tail 0 ≤ 1 from measureReal_le_one))

/-- A fixed competitor outside the cap of height `c` beats or ties the pole
with probability at most `exp(-nP(1-c)/4)`. -/
theorem rare (hP : 0 < P) (hc : c < 1) (v : Direction n) (hv : v ∉ cap (pole n) c) :
    (stdGaussian (Space n)).real (Prod.mk v ⁻¹' hit n P) ≤
      Real.exp (-(P * (1 - c) / 4) * n) := by
  let d := (v : Space n) - (pole n : Space n)
  let q := ⟪(v : Space n), (pole n : Space n)⟫
  have hq : q < c := lt_of_not_ge hv
  have hd : ‖d‖ ^ 2 = 2 * (1 - q) := by
    unfold d q
    rw [norm_sub_sq_real, norm_direction, norm_direction]
    ring
  have hd' : 0 < ‖d‖ := by
    have hp : 0 < ‖d‖ ^ 2 := by rw [hd]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h] at hp; norm_num at hp)
  let u := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hd'.ne']
  let R := √(n * P)
  have hR : R ^ 2 = n * P := Real.sq_sqrt (by positivity)
  let t := R * ‖d‖ / 2
  have ht : 0 ≤ t := by unfold t R; positivity
  have hsub : Prod.mk v ⁻¹' hit n P ⊆ (innerSL ℝ u) ⁻¹' Ici t := by
    intro z hz
    change ⟪R • (pole n : Space n) + z, (pole n : Space n)⟫ ≤
      ⟪R • (pole n : Space n) + z, (v : Space n)⟫ at hz
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_direction, real_inner_comm (v : Space n)] at hz
    change t ≤ ⟪‖d‖⁻¹ • d, z⟫
    rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hd', real_inner_comm z]
    unfold t d
    rw [inner_sub_right]
    unfold d q at hd
    linarith only [hz, congrArg (fun x ↦ R * x) hd]
  refine (measureReal_mono hsub).trans ((projection_tail hu ht).trans ?_)
  apply Real.exp_le_exp.mpr
  unfold t
  rw [div_pow, mul_pow, hR, hd]
  linarith only [mul_le_mul_of_nonneg_left hq.le (mul_nonneg (Nat.cast_nonneg n) hP.le)]

end AWGN.Competition
