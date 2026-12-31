import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integrating the positive part of the coverage gain

For the cone comparison, the measure below records the decrease of the
slope of the success function. A first moment estimate controls the two
outer ranges together. On the middle range we integrate a quadratic
envelope by Fubini using only bounds for the tails of the measure.
-/

noncomputable section

open MeasureTheory Filter Set

namespace AWGN.Cone

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {a b M L η : ℝ}

private theorem integral_linear (a t : ℝ) (hat : a ≤ t) :
    (∫ s in Icc a t, 1 + 2 * s) = (t + t ^ 2) - (a + a ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hat]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x + x ^ 2)
  · intro x _
    simpa using! (hasDerivAt_id' x).add ((hasDerivAt_id' x).fun_pow 2)
  exact (show Continuous (fun s : ℝ => 1 + 2 * s) by fun_prop).intervalIntegrable _ _

private theorem integral_log (L : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in Icc a b, (1 + 2 * s) * (L / s)) =
      L * (Real.log b + 2 * b) - L * (Real.log a + 2 * a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => L * (Real.log x + 2 * x))
  · rw [uIcc_of_le hab]
    intro x hx
    have hx₀ := ha.trans_le hx.1
    convert! ((Real.hasDerivAt_log hx₀.ne').add
      ((hasDerivAt_id' x).const_mul 2)).const_mul L using 1
    field_simp
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  exact (by fun_prop : ContinuousOn (fun s : ℝ => 1 + 2 * s) (Icc a b)).mul
    (continuousOn_const.div continuousOn_id fun _ hx => (ha.trans_le hx.1).ne')

/-- Bound the quadratic moment on a window using the tail bound
`s ν([s,M]) ≤ L`. The measure is allowed to have atoms at either endpoint. -/
theorem middle_moment (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b) (hM : b ≤ M)
    (hlog : Real.log a = -b) (hL : 0 ≤ L)
    (htail : ∀ s ∈ Icc a b, s * ν.real (Icc s M) ≤ L) :
    (∫ t in Icc a b, t + t ^ 2 ∂ν) ≤ 6 * L * b := by
  have hab := ha'.trans hb
  let D := Icc a b
  let W := fun (t s : ℝ) => if s ≤ t then 1 + 2 * s else 0
  have hW : Integrable (Function.uncurry W) ((ν.restrict D).prod (volume.restrict D)) := by
    have hi : Integrable (fun s => 1 + 2 * s) (volume.restrict D) :=
      (show Continuous (fun s : ℝ => 1 + 2 * s) by fun_prop).integrableOn_Icc
    have heq : Function.uncurry W =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => 1 + 2 * p.2) := by
      ext p
      simp [Function.uncurry, W, Set.indicator]
    rw [heq]
    exact (hi.comp_snd _).indicator (measurableSet_le measurable_snd measurable_fst)
  have left (t : ℝ) (ht : t ∈ D) :
      (∫ s in D, W t s) = (t + t ^ 2) - (a + a ^ 2) := by
    have heq : W t = (Iic t).indicator (fun s => 1 + 2 * s) := by
      ext s
      simp [W, Set.indicator]
    have hD : D ∩ Iic t = Icc a t := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Iic, hD]
    exact integral_linear a t ht.1
  have right (s : ℝ) (hs : s ∈ D) :
      (∫ t in D, W t s ∂ν) ≤ (1 + 2 * s) * (L / s) := by
    have hs₀ := ha.trans_le hs.1
    have heq : (fun t => W t s) = (Ici s).indicator (fun _ => 1 + 2 * s) := by
      ext t
      simp [W, Set.indicator]
    rw [heq, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hsub : D ∩ Ici s ⊆ Icc s M := fun _ h => ⟨h.2, h.1.2.trans hM⟩
    exact (measureReal_mono hsub).trans ((le_div_iff₀' hs₀).mpr (htail s hs))
  have hlarge : (∫ s in D, ∫ t in D, W t s ∂ν) ≤ 4 * L * b := by
    have hci : ContinuousOn (fun s => (1 + 2 * s) * (L / s)) D :=
      (by fun_prop : ContinuousOn (fun s : ℝ => 1 + 2 * s) D).mul
        (continuousOn_const.div continuousOn_id fun _ hs => (ha.trans_le hs.1).ne')
    apply (setIntegral_mono_on hW.integral_prod_right hci.integrableOn_Icc
      measurableSet_Icc right).trans
    rw [integral_log L ha hab, hlog]
    have hlogb := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)
    nlinarith [mul_le_mul_of_nonneg_left hlogb hL, mul_nonneg ha.le hL]
  have hsmall : (a + a ^ 2) * ν.real D ≤ 2 * L * b := by
    have hsub : D ⊆ Icc a M := Icc_subset_Icc_right hM
    have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν) hsub) ha.le).trans
      (htail a ⟨le_rfl, hab⟩)
    rw [show (a + a ^ 2) * ν.real D = (1 + a) * (a * ν.real D) by ring]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + a)).trans
    nlinarith [mul_le_mul_of_nonneg_left ha' hL, mul_le_mul_of_nonneg_left hb hL]
  rw [← integral_integral_swap (f := W) hW] at hlarge
  have hleft : (∫ t in D, (∫ s in D, W t s) ∂ν) =
      (∫ t in D, t + t ^ 2 ∂ν) - (a + a ^ 2) * ν.real D := by
    have hi : IntegrableOn (fun t => t + t ^ 2) D ν :=
      (show Continuous (fun t : ℝ => t + t ^ 2) by fun_prop).integrableOn_Icc
    rw [setIntegral_congr_fun (show MeasurableSet D from measurableSet_Icc) (show EqOn (fun t => ∫ s in D, W t s)
      (fun t => (t + t ^ 2) - (a + a ^ 2)) D from fun _ ht => left _ ht),
      integral_sub hi (integrable_const _), setIntegral_const, smul_eq_mul, mul_comm (ν.real D)]
  rw [hleft] at hlarge
  change (∫ t in D, t + t ^ 2 ∂ν) ≤ _
  linarith only [hsmall, hlarge]

/-- The integrated positive gain. Outside the middle window, both
pointwise envelopes are at most `t/n`. This controls both outer ranges
at once and makes the endpoint convention immaterial. -/
theorem positive_gain {n : ℕ} {f : ℝ → ℝ}
    (hn : 1 ≤ Real.log n) (hL : 0 ≤ L) (hη : 0 ≤ η) (hM : Real.log n ≤ M)
    (htail : ∀ s ∈ Icc (1 / (n : ℝ)) (Real.log n), s * ν.real (Icc s M) ≤ L)
    (hmoment : (∫ t in Icc 0 M, t ∂ν) ≤ 1) (hf : Measurable f)
    (hsmall : ∀ t ∈ Icc 0 M, f t ≤ t ^ 2 / 2)
    (hlarge : ∀ t ∈ Icc 0 M, f t ≤ Real.exp (-t))
    (hmiddle : ∀ t ∈ Icc (1 / (n : ℝ)) (Real.log n), f t ≤ η * (t + t ^ 2)) :
    (∫ t in Icc 0 M, max (f t) 0 ∂ν) ≤ 2 / (n : ℝ) + 6 * η * L * Real.log n := by
  have hn₁ : 1 ≤ (n : ℝ) := by
    have : n ≠ 0 := by intro e; norm_num [e] at hn
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr this)
  have hn₀ := zero_lt_one.trans_le hn₁
  let a := 1 / (n : ℝ)
  let D := Icc a (Real.log n)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := div_le_self zero_le_one hn₁
  have hD : MeasurableSet D := measurableSet_Icc
  have hsub : D ⊆ Icc 0 M := Icc_subset_Icc ha.le hM
  let W := D.indicator (fun t => t + t ^ 2)
  have hmajor (t : ℝ) (ht : t ∈ Icc 0 M) : max (f t) 0 ≤ a * t + η * W t := by
    have ht₀ := ht.1
    by_cases h : t ∈ D
    · rw [show W t = t + t ^ 2 from indicator_of_mem h _]
      exact max_le ((hmiddle t h).trans (le_add_of_nonneg_left (mul_nonneg ha.le ht₀)))
        (by positivity)
    rw [show W t = 0 from indicator_of_notMem h _, mul_zero, add_zero]
    apply max_le _ (mul_nonneg ha.le ht₀)
    rcases lt_or_ge t a with hta | hta
    · exact (hsmall t ht).trans (by nlinarith [mul_le_mul_of_nonneg_right hta.le ht₀])
    have htb : Real.log n < t := lt_of_not_ge fun h' => h ⟨hta, h'⟩
    apply (hlarge t ht).trans
    calc
      _ ≤ Real.exp (-Real.log n) := Real.exp_le_exp.mpr (neg_le_neg htb.le)
      _ = a := by rw [Real.exp_neg, Real.exp_log hn₀]; exact (one_div _).symm
      _ ≤ a * t := le_mul_of_one_le_right ha.le (hn.trans htb.le)
  have hW : IntegrableOn W (Icc 0 M) ν :=
    (show Continuous (fun t : ℝ => t + t ^ 2) by fun_prop).integrableOn_Icc.indicator hD
  have ht : IntegrableOn (fun t : ℝ => t) (Icc 0 M) ν := continuous_id.integrableOn_Icc
  have hi : IntegrableOn (fun t => a * t + η * W t) (Icc 0 M) ν :=
    (ht.const_mul a).add (hW.const_mul η)
  have hf' : IntegrableOn (fun t => max (f t) 0) (Icc 0 M) ν := by
    apply hi.mono' (hf.max measurable_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hmajor t ht
  apply (setIntegral_mono_on hf' hi measurableSet_Icc hmajor).trans
  rw [integral_add (ht.const_mul a) (hW.const_mul η), integral_const_mul, integral_const_mul,
    show W = D.indicator (fun t => t + t ^ 2) from rfl, setIntegral_indicator hD,
    inter_eq_right.mpr hsub]
  have hm := middle_moment ha ha' hn hM (by simp [a]) hL htail
  apply add_le_add
  · exact (mul_le_of_le_one_right ha.le hmoment).trans
      (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hn₀.le)
  exact (mul_le_mul_of_nonneg_left hm hη).trans_eq (by ring)

end AWGN.Cone
