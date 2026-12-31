import AWGN.BallCauchy
import AWGN.BallChange
import AWGN.BallStationary
import AWGN.BallWindow

/-!
# Interior optimality and reference-cell size

On a regular decoding cell, the two success events have small symmetric
difference. The truncated moment must then be positive. An interior
optimum would have zero derivative in that very direction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace symmDiff
namespace AWGN.Ball
open Channel Scalar
variable {P ε κ : ℝ} {n M : ℕ}
local notation "γ[" n "]" => stdGaussian (Space n)

theorem symmetric_difference {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S E : Set X} (hs : MeasurableSet S) (he : MeasurableSet E)
    {a b : ℝ} (hs₀ : 1 - a - κ ≤ μ.real S)
    (he₀ : μ.real E ≤ 1 - b + κ) (hmiss : μ.real (S \ E) ≤ κ) :
    μ.real (S ∆ E) ≤ a - b + 4*κ := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := S) he
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := E) hs
  rw [inter_comm] at h₂
  rw [measureReal_symmDiff_eq hs he]
  linarith

theorem regular_full [NeZero n] (hP : 0 < P) (hκ : 0 < κ)
    (hmargin : √(ε - normalCDF (shiftedQuantile P ε κ) + 4*κ) <
      gaussianPDFReal 0 1 (shiftedQuantile P ε κ) / sigma P - κ)
    (hsmall : Real.exp (-(κ*√n)) + 4/(n*P) ≤ κ)
    (C : Code n M) (hC : Optimal P C) (i : Fin M)
    (hgood : 1 - ε - κ ≤ (γ[n]).real (success C i))
    (htr : ∀ u : Direction n,
      let zκ := shiftedQuantile P ε κ
      let E := {z | Real.log M - 2*κ*√n ≤ info P √(n*P) u z}
      |(γ[n]).real E - (1-normalCDF zκ)| ≤ κ ∧
      |(∫ z in E, ⟪z, (u : Space n)⟫ ∂γ[n]) - gaussianPDFReal 0 1 zκ / sigma P| ≤ κ)
    (hcell : (reference n P).real (cell C i) ≤ Real.exp (κ*√n) / M) :
    ‖C.encode i‖ ^ 2 = n*P := by
  let u := radialProjection (C.encode i)
  let E := {z | Real.log M - 2*κ*√n ≤ info P √(n*P) u z}
  have he : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_info _ _ _).measurable
  have hx : C.encode i = ‖C.encode i‖ • (u : Space n) := by
    by_cases hz : C.encode i = 0
    · rw [hz, norm_zero, zero_smul]
    unfold u
    rw [radialProjection_eq hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have hpeak : ‖C.encode i‖ ^ 2 ≤ n*P := hC.1 i
  have hr : ‖C.encode i‖ ≤ √(n*P) := by
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hpeak
  have hmiss := («change» hP hκ C i u hx (norm_nonneg _) hr hcell).trans hsmall
  obtain ⟨hprob,hmoment⟩ := htr u
  have hdiff := symmetric_difference (measurableSet_success C i) he hgood
    (show (γ[n]).real E ≤ 1 - normalCDF (shiftedQuantile P ε κ) + κ by
      unfold E; linarith [(abs_le.mp hprob).2]) hmiss
  have hc := abs_setIntegral_sub_le (by fun_prop) (integrable_inner_sq u)
    (integral_inner_sq u) (measurableSet_success C i) he
  have hlt := lt_of_le_of_lt (hc.trans (Real.sqrt_le_sqrt hdiff)) hmargin
  refine hpeak.eq_or_lt.resolve_right fun hlt' => ?_
  rw [stationary hP hC i u hlt'] at hlt
  unfold E at hlt
  linarith only [(abs_lt.mp hlt).1, (abs_le.mp hmoment).1]

end AWGN.Ball
