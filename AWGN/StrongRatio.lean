import AWGN.StrongSlope
import AWGN.ConeFunction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power-law limit for cone success probabilities

Apply the Cauchy mean value theorem to the logarithms of the slope and
the area. This integrates the logarithmic derivative estimate, including
the one-sided estimate at small areas. Its integrable power envelope
then allows dominated convergence in the cone success integral.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace AWGN.Strong
open Cone Channel

variable {n m : ℕ} {P s q a b t : ℝ} {M : ℕ → ℕ}

/-- Integrated logarithmic slope between two interior areas. -/
private theorem log_ratio [NeZero m] (hn : 2 ≤ n) (q : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < m) :
    ∃ x ∈ Icc a b, Real.log (gPrime n m q b) - Real.log (gPrime n m q a) =
      (Real.log b - Real.log a) * (-logSlope n m q x) := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hf := ((continuousOn_gPrime (M := m) hn q).mono
    (Icc_subset_Icc ha.le hb.le)).log (fun y _ ↦ (gPrime_pos n m q y).ne')
  have hd (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt (fun x ↦ Real.log (gPrime n m q x))
        (deriv (gPrime n m q) y / gPrime n m q y) y :=
    (differentiableAt_gPrime hn q ⟨ha.trans hy.1, hy.2.trans hb⟩).hasDerivAt.log
      (gPrime_pos n m q y).ne'
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ hab hf hd Real.log
    (fun y ↦ y⁻¹) (Real.continuousOn_log.mono (fun _ hy ↦ (ha.trans_le hy.1).ne'))
    (fun _ hy ↦ Real.hasDerivAt_log (ha.trans hy.1).ne')
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  have hx' := ha.trans hx.1
  rw [← div_eq_mul_inv, eq_div_iff hx'.ne'] at h
  rw [logSlope]
  linear_combination -h

/-- Each finite-dimensional derivative ratio has an exact power
representation with exponent evaluated at an intermediate area. -/
theorem prime_ratio_eq [NeZero m] (hn : 2 ≤ n) (q : ℝ) (ht : 0 < t)
    (hm : max t 1 < (m : ℝ)) :
    ∃ x ∈ Icc (min t 1) (max t 1),
      gPrime n m q t / gPrime n m q 1 = t ^ (-logSlope n m q x) := by
  obtain ⟨x, hx, he⟩ := log_ratio hn q (lt_min ht zero_lt_one)
    ((min_le_left t 1).trans (le_max_left t 1)) hm
  refine ⟨x, hx, ?_⟩
  have ht' := gPrime_pos n m q t
  have h₁ := gPrime_pos n m q 1
  rw [Real.rpow_def_of_pos ht, ← Real.exp_log (div_pos ht' h₁),
    Real.log_div ht'.ne' h₁.ne']
  apply congrArg Real.exp
  rcases le_total t 1 with h | h
  · rw [min_eq_left h, max_eq_right h, Real.log_one, zero_sub] at he
    linarith
  · rw [min_eq_right h, max_eq_left h, Real.log_one, sub_zero] at he
    exact he

theorem prime_ratio_power (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun n ↦ gPrime n (M n) (power P s) t / gPrime n (M n) (power P s) 1)
      atTop (𝓝 (t ^ (s - 1))) := by
  have hlo := lt_min ht zero_lt_one
  have hhi := (min_le_left t 1).trans (le_max_left t 1)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_const_rpow (b := s - 1) ht.ne') ε hε
  filter_upwards [eventually_ge_atTop 2, eventually_size hP hM (max t 1),
    logSlope_uniform hP hM hs hlo (lt_add_of_le_of_pos hhi zero_lt_one) δ hδ]
    with n hn hm h
  haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp ((lt_max_of_lt_left ht).trans hm)).ne'⟩
  obtain ⟨x, hx, he⟩ := prime_ratio_eq hn (power P s) ht hm
  rw [he]
  refine hclose ?_
  rw [Real.dist_eq, show -logSlope n (M n) (power P s) x - (s - 1) =
    -(logSlope n (M n) (power P s) x - (1 - s)) by ring, abs_neg]
  exact h x ⟨hx.1, hx.2.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem prime_ratio_upper (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ x ∈ Ioc (0 : ℝ) 1,
      gPrime n (M n) (power P s) x / gPrime n (M n) (power P s) 1 ≤ x ^ (s / 2 - 1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_size hP hM 1, logSlope_upper hP hM hs]
    with n hn hm h x hx
  haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp (zero_lt_one.trans hm)).ne'⟩
  obtain ⟨y, hy, he⟩ := prime_ratio_eq hn (power P s) hx.1
    (show max x 1 < (M n : ℝ) by rw [max_eq_right hx.2]; exact hm)
  rw [min_eq_left hx.2, max_eq_right hx.2] at hy
  rw [he]
  apply Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2
  linarith [h y ⟨hx.1.trans_le hy.1, hy.2⟩]

private theorem integral_power (ha : 0 < a) (ht : 0 < t) :
    (∫ x in Ioc (0 : ℝ) t, x ^ (a - 1)) = t ^ a / a := by
  rw [← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- Integrating from zero is justified by the one-sided estimate on
`(0,1]` and the decreasing derivative on `[1,t]`. -/
theorem normalized_success (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun n ↦ g n (M n) (power P s) t / gPrime n (M n) (power P s) 1)
      atTop (𝓝 (t ^ s / s)) := by
  let q := power P s
  let F := fun n x ↦ gPrime n (M n) q x / gPrime n (M n) q 1
  let μ := volume.restrict (Ioc 0 t)
  have hi : Integrable (fun x ↦ x ^ (s / 2 - 1) + 1) μ := by
    have hs' := half_pos hs.1
    exact (Integrable.of_integral_ne_zero
      ((integral_power hs' ht).trans_ne (by positivity))).add (integrable_const _)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ := by
    filter_upwards [eventually_ge_atTop 2, eventually_size hP hM t] with n hn hmt
    haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp (ht.trans hmt)).ne'⟩
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (interval_gPrime (M := M n) hn q le_rfl ht.le hmt.le)
    exact (h.div_const _).aestronglyMeasurable
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ x ^ (s / 2 - 1) + 1 := by
    filter_upwards [eventually_ge_atTop 2, eventually_size hP hM t, prime_ratio_upper hP hM hs]
      with n hn hmt hu
    haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp (ht.trans hmt)).ne'⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with x hx
    have h₁ := gPrime_pos n (M n) q 1
    rw [Real.norm_of_nonneg (div_pos (gPrime_pos n (M n) q x) h₁).le]
    rcases le_total x 1 with h | h
    · exact (hu x ⟨hx.1, h⟩).trans (le_add_of_nonneg_right zero_le_one)
    have hm' := hx.2.trans hmt.le
    have hmono := antitoneOn_gPrime (M := M n) hn q ⟨zero_le_one, h.trans hm'⟩
      ⟨hx.1.le, hm'⟩ h
    exact ((div_le_one h₁).mpr hmono).trans (le_add_of_nonneg_left
      (Real.rpow_nonneg hx.1.le _))
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (x ^ (s - 1))) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))] with x hx
    exact prime_ratio_power hP hM hs hx.1
  have h := tendsto_integral_filter_of_dominated_convergence _ hm hb hi hl
  simp only [F, μ, integral_power hs.1 ht, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_div] at h
  exact h

/-- At any fixed positive area the cone probability, normalized by the
cone of unit relative area, tends to the prescribed power. -/
theorem ratio_power (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun n ↦ g n (M n) (power P s) t / g n (M n) (power P s) 1)
      atTop (𝓝 (t ^ s)) := by
  have h := (normalized_success hP hM hs ht).div (normalized_success hP hM hs zero_lt_one)
    (div_ne_zero (by simp) hs.1.ne')
  simp only [Real.one_rpow, div_div_div_cancel_right₀ hs.1.ne', div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_size hP hM 0] with n hm
  haveI : NeZero (M n) := ⟨(Nat.cast_pos.mp hm).ne'⟩
  exact div_div_div_cancel_right₀ (gPrime_pos n (M n) (power P s) 1).ne' _ _

end AWGN.Strong
