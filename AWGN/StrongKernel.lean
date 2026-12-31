import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The integral transform for fractional moments

For 0 < s < 1 the kernel s(1-s)t^(s-2) maps the truncated identity at b
to b^s. The same transform maps the limiting covered fraction to Γ(1+s).
-/

noncomputable section
open MeasureTheory Filter Set
namespace AWGN.Strong

def kernel (s t : ℝ) := s*(1-s)* t^(s-2)

theorem kernel_nonneg {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : 0 ≤ t) : 0 ≤ kernel s t :=
  mul_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)) (Real.rpow_nonneg ht _)

theorem measurable_kernel (s : ℝ) : Measurable (kernel s) := by unfold kernel; fun_prop

variable {s b : ℝ}

theorem kernel_tail (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 < b) :
    (∫ t in Ioi b, kernel s t) = s * b^(s-1) := by
  have h := sub_neg.mpr hs.2
  unfold kernel
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hb,
    show s-2+1 = s-1 by ring]
  field_simp [h.ne]
  ring

theorem kernel_min (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b) :
    (∫ t in Ioi (0:ℝ), min t b * kernel s t) = b ^ s := by
  have hs₀ := hs.1
  have hs₁ := sub_pos.mpr hs.2
  rcases hb.eq_or_lt with rfl|hb
  · rw [Real.zero_rpow hs₀.ne']
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [min_eq_right (le_of_lt ht), zero_mul]
    rfl
  have hpow : b * b^(s-1) = b^s := by
    rw [mul_comm, ← Real.rpow_add_one hb.ne', sub_add_cancel]
  have h₁ : (∫ t in Ioc (0:ℝ) b, min t b * kernel s t) = (1-s)*b^s := by
    have he : EqOn (fun t => min t b * kernel s t) (fun t => s*(1-s)*t^(s-1)) (Ioc (0:ℝ) b) := by
      intro t ht
      dsimp only
      rw [min_eq_left ht.2, kernel, show s-1 = s-2+1 by ring, Real.rpow_add_one ht.1.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc he, integral_const_mul,
      ← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hs₀.ne', sub_zero]
    field_simp
  have h₂ : (∫ t in Ioi b, min t b * kernel s t) = s*b^s := by
    have he : EqOn (fun t => min t b * kernel s t) (fun t => b * kernel s t) (Ioi b) := by
      intro t ht
      exact congrArg (· * kernel s t) (min_eq_right (le_of_lt ht))
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, kernel_tail hs hb,
      mul_left_comm, hpow]
  have hi₁ := Integrable.of_integral_ne_zero (h₁.trans_ne (by positivity))
  have hi₂ := Integrable.of_integral_ne_zero (h₂.trans_ne (by positivity))
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union (s := Ioc 0 b) (t := Ioi b) (disjoint_left.mpr
    (fun _ h h' => not_lt_of_ge h.2 h')) measurableSet_Ioi hi₁ hi₂, h₁,h₂]
  ring

theorem integrable_kernel_min (hs : s ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b) :
    IntegrableOn (fun t => min t b * kernel s t) (Ioi (0:ℝ)) := by
  rcases hb.eq_or_lt with rfl|hb
  · apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [min_eq_right ((mem_Ioi.mp ht).le)]
  exact Integrable.of_integral_ne_zero ((kernel_min hs hb.le).trans_ne (by positivity))

/-- The transform of the exponential coverage profile. -/
theorem kernel_gamma (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in Ioi (0:ℝ), (1 - Real.exp (-t)) * kernel s t) = Real.Gamma (1+s) := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let F (x t : ℝ) := if x < t then Real.exp (-x) * kernel s t else 0
  have ha (x : ℝ) (hx : 0 < x) : (∫ t, F x t ∂ν) = s * (Real.exp (-x) * x^(s-1)) := by
    have he : F x = (Ioi x).indicator (fun t => Real.exp (-x) * kernel s t) := by
      ext t
      simp [F,indicator]
    unfold ν
    rw [he, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx.le), integral_const_mul,
      kernel_tail hs hx]
    ring
  have hb (t : ℝ) (ht : 0 < t) :
      (∫ x, F x t ∂ν) = (1 - Real.exp (-t)) * kernel s t := by
    have he : (fun x => F x t) = (Iio t).indicator (fun x => Real.exp (-x) * kernel s t) := by
      ext x
      simp [F,indicator]
    unfold ν
    rw [he, setIntegral_indicator measurableSet_Iio, show Ioi (0:ℝ) ∩ Iio t = Ioo 0 t by rfl,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_mul_const, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_neg Real.exp, integral_exp, neg_zero, Real.exp_zero]
  have hgi : Integrable (fun x => s * (Real.exp (-x) * x^(s-1))) ν := by
    have he : (∫ x, s * (Real.exp (-x) * x^(s-1)) ∂ν) = s * Real.Gamma s := by
      rw [integral_const_mul,Real.Gamma_eq_integral hs.1]
    exact Integrable.of_integral_ne_zero
      (he.trans_ne (mul_pos hs.1 (Real.Gamma_pos_of_pos hs.1)).ne')
  have hF : Integrable (Function.uncurry F) (ν.prod ν) := by
    have hm : Measurable (Function.uncurry F) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((measurable_fst.neg.exp).mul ((measurable_kernel s).comp measurable_snd)) measurable_const
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, hgi.congr ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx₀ := mem_Ioi.mp hx
      exact Integrable.of_integral_ne_zero ((ha _ hx₀).trans_ne (mul_pos hs.1
        (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx₀ _))).ne')
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [Function.uncurry]
    rw [← ha x hx]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    symm
    apply Real.norm_of_nonneg
    unfold F
    split
    · exact mul_nonneg (Real.exp_pos _).le (kernel_nonneg hs (mem_Ioi.mp ht).le)
    exact le_rfl
  have h := integral_integral_swap (f := F) hF
  have h₁ := integral_congr_ae (μ := ν) (f := fun x => ∫ t, F x t ∂ν)
    (g := fun x => s * (Real.exp (-x) * x^(s-1)))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => ha x hx)
  have h₂ := integral_congr_ae (μ := ν) (f := fun t => ∫ x, F x t ∂ν)
    (g := fun t => (1 - Real.exp (-t)) * kernel s t)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb t ht)
  rw [h₁, h₂, integral_const_mul] at h
  rw [add_comm, Real.Gamma_add_one hs.1.ne', Real.Gamma_eq_integral hs.1]
  exact h.symm

end AWGN.Strong
