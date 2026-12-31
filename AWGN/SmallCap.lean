import AWGN.CapRatio

/-!
# Caps with arbitrarily fast exponential decay

For a cap with height `1 - k²`, compressing the axial coordinate by `k`
takes the truncated solid cone into the positive half of a ball of radius
`2k`. Comparing volumes gives an estimate with an adjustable decay rate.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Pointwise

namespace AWGN

/-- A finite-dimensional estimate at a height close to one.
The factor `k` is the determinant of the compression. -/
theorem capArea_near_one {n : ℕ} [NeZero n] {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    k * capArea n (1 - k ^ 2) ≤ (2 * k) ^ n := by
  let i : Fin n := 0
  have hc : 0 < 1 - k ^ 2 := by nlinarith
  have hcone : squeezeAxis i k '' capCone (axis i) (1 - k ^ 2) ⊆
      (2 * k) • capCone (axis i) 0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_smul.mp hy
    change 1 - k ^ 2 ≤ ⟪(x : Space n), (axis i : Space n)⟫ at hx
    have hnorm : ‖squeezeAxis i k x‖ ≤ 2 * k := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [squeezeAxis_sq]
      have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hx 2) hc.le
      nlinarith only [hsq, sq_nonneg k,
        mul_nonneg (sq_nonneg (k ^ 2)) (show 0 ≤ 3 - k ^ 2 by linarith)]
    rw [map_smul]
    have hpos : 0 < ⟪r • squeezeAxis i k x, (axis i : Space n)⟫ := by
      rw [real_inner_smul_left, squeezeAxis_inner]
      exact mul_pos hr.1 (mul_pos hk (hc.trans_le hx))
    apply mem_scaled_capCone hpos
    · rw [zero_mul]
      exact hpos.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    exact (mul_le_mul_of_nonneg_left hnorm hr.1.le).trans_lt
      (mul_lt_of_lt_one_left (by positivity) hr.2)
  have h := capArea_le_of_cone_image (by positivity : 0 ≤ 2 * k) (abs_nonneg _)
    _ (Measure.addHaar_image_linearMap _ _ _) hcone
  rw [det_squeezeAxis, abs_of_pos hk] at h
  have hcap : capArea n 0 ≤ 1 := by
    rw [← cap_real_eq (axis i)]
    exact measureReal_le_one
  exact h.trans (mul_le_of_le_one_right (by positivity) hcap)

/-- A single positive threshold below one gives any prescribed exponential
decay rate for all sufficiently large dimensions. -/
theorem exists_cap_exponential (L : ℝ) (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n : ℕ in atTop, capArea n c ≤ Real.exp (-L * n) := by
  let k := Real.exp (-(L + 1)) / 2
  have hk : 0 < k := by unfold k; positivity
  have hk' : k < 1 := by
    unfold k
    linarith [Real.exp_le_one_iff.mpr (show -(L + 1) ≤ 0 by linarith)]
  refine ⟨1 - k ^ 2, by nlinarith, by nlinarith, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (-Real.log k)] with n hn hlog
  letI : NeZero n := ⟨hn.ne'⟩
  apply le_of_mul_le_mul_left _ hk
  apply (capArea_near_one hk hk').trans
  rw [show 2 * k = Real.exp (-(L + 1)) by unfold k; ring, ← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp (Real.log k + -L * n) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_log hk]

end AWGN
