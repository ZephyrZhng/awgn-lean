import AWGN.SlopeWindow

/-!
# The choice of a uniform margin in the peak-power argument

We use the same small positive tolerance κ for each vanishing error.
In particular the estimate on symmetric difference accumulates at most
4κ in addition to the limiting Gaussian tail difference.
-/

noncomputable section
open ProbabilityTheory Filter Set
open scoped Real Topology
namespace AWGN.Ball
open Channel Scalar Cone

variable {P ε κ : ℝ}

def shiftedQuantile (P ε κ : ℝ) :=
  normalQuantile ε - 2 * κ / √(dispersion P)

/-- The mass of a unit projection on the threshold event has a strictly
positive limit at κ = 0, while the Cauchy–Schwarz loss vanishes there. -/
theorem exists_margin (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ κ : ℝ, 0 < κ ∧
      √(ε - normalCDF (shiftedQuantile P ε κ) + 4*κ) <
        gaussianPDFReal 0 1 (shiftedQuantile P ε κ) / sigma P - κ := by
  have hc : Continuous (shiftedQuantile P ε) := by unfold shiftedQuantile; fun_prop
  have hcdf := continuous_normalCDF.comp hc
  have hd : Continuous (fun k => gaussianPDFReal 0 1 (shiftedQuantile P ε k)) := by
    unfold gaussianPDFReal
    fun_prop
  have ho := isOpen_lt (f := fun k => √(ε - normalCDF (shiftedQuantile P ε k) + 4*k))
    (g := fun k => gaussianPDFReal 0 1 (shiftedQuantile P ε k) / sigma P - k)
    (by exact (((continuous_const.sub hcdf).add (continuous_const.mul continuous_id))).sqrt)
    ((hd.div_const _).sub continuous_id)
  have hz : shiftedQuantile P ε 0 = normalQuantile ε := by simp [shiftedQuantile]
  have he := ho.eventually_mem (x := 0) (by
    simp only [mem_setOf_eq, hz, normalCDF_normalQuantile hε, sub_self, mul_zero, add_zero,
      Real.sqrt_zero, sub_zero]
    exact div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (sigma_pos hP))
  have hp : ∀ᶠ k in 𝓝[>] (0:ℝ), 0 < k := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem exp_sqrt_small (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(κ*√n)) ≤ 1/(n:ℝ) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop 2 hκ).tendsto_div_nhds_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const zero_lt_one] with n hn he
  change √(n:ℝ) ^ 2 / Real.exp (κ * √n) < 1 at he
  rw [Real.sq_sqrt (Nat.cast_nonneg n), div_lt_one (Real.exp_pos _)] at he
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hn) he.le

theorem eventually_change_small (P : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(κ*√n)) + 4/(n*P) ≤ κ := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (1 + 4/P)
  filter_upwards [exp_sqrt_small hκ, h.eventually_lt_const hκ] with n he ht
  rw [add_div, div_div, mul_comm P] at ht
  exact (add_le_add_left he _).trans ht.le

theorem replacement_window (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → |Real.log M - coneCenter n P ε| ≤ D →
      1 - ε - κ ≤ 1 - angularCDF n P (Real.log ((n:ℝ)*M)) - 1/(n:ℝ) := by
  have ht : Tendsto (fun n : ℕ => Real.log n / √(n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (ht.const_mul (4 * (coefficient P ε / alpha P))).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  simp only [mul_zero, add_zero] at hl
  filter_upwards [uniform_scalar hP hε, eventually_log_ge D, eventually_log_ge 1,
    eventually_gt_atTop 0, hl.eventually_lt_const hκ] with n h hd h₁ hn hsmall
  intro M hm hw
  have he := Real.log_mul (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'
    (Nat.cast_pos.mpr hm : 0 < (M:ℝ)).ne'
  have hb : |Real.log ((n:ℝ)*M) - coneCenter n P ε| ≤ 3*Real.log n :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).2]⟩
  have hs : 4 * slope n P ε * Real.log n + 1/(n:ℝ) < κ := by
    rw [slope_form hP]
    have heq : 4 * (coefficient P ε / alpha P / √(n:ℝ)) * Real.log n =
        4 * (coefficient P ε / alpha P) * (Real.log n / √(n:ℝ)) := by ring
    rw [heq]
    exact hsmall
  have hp := slope_nonneg hP ε n
  linarith only [hs,(abs_le.mp (h _ hb)).2,mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hp,
    mul_le_mul_of_nonneg_left h₁ hp]

end AWGN.Ball
