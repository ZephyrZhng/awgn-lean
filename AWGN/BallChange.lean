import AWGN.BallBasic
import AWGN.CapDensity

/-!
# A Gaussian change of measure for peak-power decoding

We compare the conditional received law to a centered Gaussian of variance
`1 + P` per coordinate. A cell of small reference mass can contribute little
success below the information threshold, even if the transmitted signal lies
strictly inside the power ball.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Ball
open Channel

variable {n M : ℕ} {P r κ : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

/-- Information density at the received signal `r • u + z`. -/
def info (P r : ℝ) (u : Direction n) (z : Space n) : ℝ :=
  n * capacity P + (r ^ 2 + 2 * r * ⟪z, (u : Space n)⟫ - P * ‖z‖ ^ 2) / (2 * (1 + P))

/-- The auxiliary output law, with variance `1 + P` in each direction. -/
def reference (n : ℕ) (P : ℝ) : Measure (Space n) :=
  (γ[n]).map (fun z ↦ √(1 + P) • z)

instance (n : ℕ) (P : ℝ) : IsProbabilityMeasure (reference n P) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem continuous_info (P r : ℝ) (u : Direction n) : Continuous (info P r u) := by
  unfold info
  fun_prop

private theorem density_ratio (hP : 0 < P) (r : ℝ) (u : Direction n) (z : Space n) :
    Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-info P r u z) =
      (√(1 + P) ^ n)⁻¹ *
        Real.exp (-‖(√(1 + P))⁻¹ • (r • (u : Space n) + z)‖ ^ 2 / 2) := by
  have h : 0 < 1 + P := by positivity
  have hs := Real.sqrt_pos.mpr h
  have hn : (√(1 + P) ^ n)⁻¹ = Real.exp (-(n * capacity P)) := by
    rw [capacity, ← Real.log_sqrt h.le, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hs]
  rw [hn, ← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  rw [info, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hs, mul_pow, inv_pow, Real.sq_sqrt h.le, norm_add_sq_real,
    norm_smul, Real.norm_eq_abs, norm_direction, mul_one, sq_abs, real_inner_smul_left,
    real_inner_comm (u : Space n)]
  field_simp
  ring

/-- Express integration against the reference law in the noise coordinates of a
signal. The Jacobian of the scaling contributes the capacity term in `info`. -/
theorem integral_reference (hP : 0 < P) (r : ℝ) (u : Direction n)
    {f : Space n → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂reference n P) =
      ∫ z, Real.exp (-info P r u z) * f (r • (u : Space n) + z) ∂γ[n] := by
  let s := √(1 + P)
  let x := r • (u : Space n)
  let g := fun w : Space n ↦ (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-‖w‖ ^ 2 / 2) * f (s • w)
  have hs : 0 < s := by unfold s; positivity
  have htr : (∫ z, g (s⁻¹ • (x + z))) = s ^ n * ∫ w, g w := by
    rw [integral_add_left_eq_self (fun z ↦ g (s⁻¹ • z)),
      Measure.integral_comp_inv_smul_of_nonneg volume g hs.le,
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hi := (continuous_info P r u).measurable
  rw [reference, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_stdGaussian_eq _ (by fun_prop), integral_stdGaussian_eq _ (by fun_prop)]
  calc
    _ = (s ^ n)⁻¹ * ∫ z, g (s⁻¹ • (x + z)) := by
      rw [htr, inv_mul_cancel_left₀ (pow_ne_zero n hs.ne')]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun z ↦ ?_
      dsimp only [g]
      rw [smul_inv_smul₀ hs.ne']
      have h := density_ratio hP r u z
      unfold s x
      linear_combination -((√(2 * Real.pi))⁻¹ ^ n * f (r • (u : Space n) + z)) * h

/-- The projection onto any unit direction has second moment one. -/
theorem integral_inner_sq (u : Direction n) :
    (∫ z, ⟪z, (u : Space n)⟫ ^ 2 ∂γ[n]) = 1 := by
  have h := variance_dual_stdGaussian (innerSL ℝ (u : Space n))
  rw [variance_eq_integral (innerSL ℝ (u : Space n)).continuous.aemeasurable,
    integral_strongDual_stdGaussian, innerSL_apply_norm, norm_direction] at h
  simpa only [innerSL_apply_apply, sub_zero, one_pow, real_inner_comm (u : Space n)] using h

theorem integrable_inner_sq (u : Direction n) :
    Integrable (fun z ↦ ⟪z, (u : Space n)⟫ ^ 2) γ[n] := by
  by_contra h
  exact one_ne_zero ((integral_inner_sq u).symm.trans (integral_undef h))

private theorem projection_bound [NeZero n] (hP : 0 < P) (u : Direction n) :
    (γ[n]).real {z | ⟪z, (u : Space n)⟫ < -√(n * P) / 2} ≤ 4 / (n * P) := by
  have hn := NeZero.pos n
  have h : 0 < n * P := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_inner_sq u) (n * P / 4)
  rw [integral_inner_sq] at hm
  refine le_trans (measureReal_mono (μ := γ[n])
    (s₂ := {z | n * P / 4 ≤ ⟪z, (u : Space n)⟫ ^ 2}) ?_) ?_
  · intro z hz
    change ⟪z, (u : Space n)⟫ < -√(n * P) / 2 at hz
    have hb := pow_le_pow_left₀ (show 0 ≤ √(n * P) / 2 by positivity)
      (show √(n * P) / 2 ≤ -⟪z, (u : Space n)⟫ by linarith) 2
    rw [neg_sq, div_pow, Real.sq_sqrt h.le] at hb
    norm_num at hb
    exact hb
  · exact (le_div_iff₀ h).mpr (by linarith)

/-- On the success set below a threshold, the reference law controls the
conditional probability with likelihood factor `exp τ`. -/
theorem success_below (hP : 0 < P) (C : Code n M) (i : Fin M) (u : Direction n)
    (hx : C.encode i = r • (u : Space n)) (τ : ℝ) :
    (γ[n]).real (success C i ∩ {z | info P r u z < τ}) ≤
      Real.exp τ * (reference n P).real (cell C i) := by
  have hu := integral_reference hP r u (f := fun _ ↦ 1) measurable_const
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hu
  have hi : Integrable (fun z ↦ Real.exp (-info P r u z)) γ[n] := by
    by_contra h'
    exact one_ne_zero (hu.trans (integral_undef h'))
  have hS := measurableSet_success C i
  have hA := hS.inter (measurableSet_lt (continuous_info P r u).measurable measurable_const
    (g := fun _ ↦ τ))
  have hq : (reference n P).real (cell C i) =
      ∫ z, (success C i).indicator (fun w ↦ Real.exp (-info P r u w)) z ∂γ[n] := by
    rw [← integral_indicator_one (measurableSet_cell C i),
      integral_reference hP r u (measurable_one.indicator (measurableSet_cell C i))]
    apply integral_congr_ae
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : r • (u : Space n) + z ∈ cell C i <;> simp [Set.indicator, success, hx, hz]
  rw [hq, ← integral_indicator_one hA, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hi.indicator hS).const_mul _) ?_
  · exact ae_of_all _ fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  refine ae_of_all _ fun z ↦ ?_
  by_cases hz : z ∈ success C i
  · simp only [Set.indicator, mem_inter_iff, mem_setOf_eq, hz, true_and, if_true, Pi.one_apply]
    rw [← Real.exp_add]
    split
    · exact Real.one_le_exp_iff.mpr (by linarith)
    · exact (Real.exp_pos _).le
  · simp [hz]

/-- Outside the lower projection tail, moving to full radius can only
increase the information density. -/
theorem info_le {R : ℝ} (hP : 0 < P) (hr : 0 ≤ r) (hr' : r ≤ R)
    (u : Direction n) {z : Space n} (hz : -R / 2 ≤ ⟪z, (u : Space n)⟫) :
    info P r u z ≤ info P R u z := by
  unfold info
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : 0 ≤ R + r + 2 * ⟪z, (u : Space n)⟫ := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr') h]

/-- An index with a small reference cell is unlikely to be both decoded correctly
and below the boundary information threshold. The last summand bounds the tail
of the one-dimensional projection by its second moment. -/
theorem «change» [NeZero n] (hP : 0 < P) (_hκ : 0 < κ) (C : Code n M) (i : Fin M)
    (u : Direction n) (hx : C.encode i = r • (u : Space n)) (hr : 0 ≤ r)
    (hr' : r ≤ √(n * P))
    (hcell : (reference n P).real (cell C i) ≤ Real.exp (κ * √n) / M) :
    (γ[n]).real (success C i \ {z | Real.log M - 2 * κ * √n ≤ info P √(n * P) u z}) ≤
      Real.exp (-(κ * √n)) + 4 / (n * P) := by
  let τ := Real.log M - 2 * κ * √n
  let A := success C i ∩ {z | info P r u z < τ}
  let B := {z | ⟪z, (u : Space n)⟫ < -√(n * P) / 2}
  have hsub : success C i \ {z | τ ≤ info P √(n * P) u z} ⊆ A ∪ B := by
    rintro z ⟨hz, h⟩
    rcases lt_or_ge ⟪z, (u : Space n)⟫ (-√(n * P) / 2) with hl | hl
    · exact Or.inr hl
    exact Or.inl ⟨hz, (info_le hP hr hr' u hl).trans_lt (lt_of_not_ge h)⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le A B).trans
    (add_le_add ?_ (projection_bound hP u)))
  refine (success_below hP C i u hx τ).trans
    ((mul_le_mul_of_nonneg_left hcell (Real.exp_pos τ).le).trans_eq ?_)
  have hM : 0 < (M : ℝ) := by exact_mod_cast i.pos
  rw [← mul_div_assoc, ← Real.exp_add, show τ + κ * √n = Real.log M + -(κ * √n)
    by unfold τ; ring, Real.exp_add, Real.exp_log hM, mul_div_cancel_left₀ _ hM.ne']

end AWGN.Ball
