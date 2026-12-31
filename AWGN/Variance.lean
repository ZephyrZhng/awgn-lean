import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variance over the competing codewords

Keep the transmitted codeword fixed. One competitor wins on a measurable
set of center-noise pairs. Two independent noises with the same competitors
give the second moment of the conditional success probability.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace AWGN.Competitors

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

abbrev centers (m : ℕ) := Measure.pi (fun _ : Fin m => μ)

def error (hit : Set (X × Y)) {m : ℕ} (v : Fin m → X) : ℝ :=
  ν.real {y | ∃ i, (v i, y) ∈ hit}

def p (hit : Set (X × Y)) (y : Y) : ℝ := μ.real {x | (x,y) ∈ hit}

def q (hit : Set (X × Y)) (z : Y × Y) : ℝ :=
  μ.real ({x | (x,z.1) ∈ hit} ∩ {x | (x,z.2) ∈ hit})

private def missed (m : ℕ) (hit : Set (X × Y)) : Set ((Fin m → X) × Y) :=
  {w | ∀ i, (w.1 i, w.2) ∉ hit}

private def success (m : ℕ) (hit : Set (X × Y)) (v : Fin m → X) : ℝ :=
  ν.real (Prod.mk v ⁻¹' missed m hit)

variable {hit : Set (X × Y)}

private theorem measurable_missed (m : ℕ) (hh : MeasurableSet hit) :
    MeasurableSet (missed m hit) := by
  rw [missed, setOf_forall]
  exact MeasurableSet.iInter fun i => (hh.preimage
    (show Measurable (fun w : (Fin m → X) × Y => (w.1 i, w.2)) by fun_prop)).compl

private theorem error_eq (m : ℕ) (hh : MeasurableSet hit) :
    (error ν hit : (Fin m → X) → ℝ) = fun v => 1 - success ν m hit v := by
  ext v
  have h : {y | ∃ i, (v i, y) ∈ hit} = (Prod.mk v ⁻¹' missed m hit)ᶜ := by
    ext y
    simp [missed]
  rw [error, h, probReal_compl_eq_one_sub (measurable_prodMk_left (measurable_missed m hh))]
  rfl

theorem measurable_error (m : ℕ) (hh : MeasurableSet hit) :
    Measurable (error ν hit : (Fin m → X) → ℝ) := by
  rw [error_eq ν m hh]
  exact measurable_const.sub (measurable_measure_prodMk_left
    (measurable_missed m hh)).ennreal_toReal

private theorem mean_success (m : ℕ) (hh : MeasurableSet hit) :
    (∫ v, success ν m hit v ∂centers μ m) = ∫ y, (1 - p μ hit y) ^ m ∂ν := by
  have hs := measurable_missed m hh
  unfold success Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
      ← Measure.prod_apply hs, Measure.prod_apply_symm hs,
      ← integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with y
  have heq : (fun v => (v,y)) ⁻¹' missed m hit =
      univ.pi (fun _ : Fin m => {x | (x,y) ∈ hit}ᶜ) := by
    ext v
    rw [mem_univ_pi]
    rfl
  rw [heq, centers, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact congrArg (· ^ m) (probReal_compl_eq_one_sub (μ := μ) (measurable_prodMk_right hh))

theorem mean_error (m : ℕ) (hh : MeasurableSet hit) :
    (∫ v, error ν hit v ∂centers μ m) = 1 - ∫ y, (1 - p μ hit y) ^ m ∂ν := by
  have hi : Integrable (success ν m hit) (centers μ m) := by
    apply Integrable.of_bound (measurable_measure_prodMk_left
      (measurable_missed m hh)).ennreal_toReal.aestronglyMeasurable 1
    exact ae_of_all _ fun _ => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact measureReal_le_one
  rw [error_eq ν m hh, integral_sub (integrable_const _) hi, mean_success μ ν m hh]
  simp

private def either (hit : Set (X × Y)) : Set (X × (Y × Y)) :=
  {w | (w.1,w.2.1) ∈ hit ∨ (w.1,w.2.2) ∈ hit}

private theorem measurable_either (hh : MeasurableSet hit) : MeasurableSet (either hit) :=
  (hh.preimage (show Measurable (fun w : X × (Y × Y) => (w.1,w.2.1)) by fun_prop)).union
    (hh.preimage (show Measurable (fun w : X × (Y × Y) => (w.1,w.2.2)) by fun_prop))

private theorem p_either (hh : MeasurableSet hit) (z : Y × Y) :
    1 - p μ (either hit) z = 1 - p μ hit z.1 - p μ hit z.2 + q μ hit z := by
  have h : p μ (either hit) z + q μ hit z = p μ hit z.1 + p μ hit z.2 :=
    measureReal_union_add_inter (μ := μ) (s := {x | (x,z.1) ∈ hit})
      (measurable_prodMk_right (y := z.2) hh)
  linarith

private theorem integrable_pow (m : ℕ) (hh : MeasurableSet hit) :
    Integrable (fun y => (1 - p μ hit y) ^ m) ν := by
  have hp : Measurable (p μ hit) := (measurable_measure_prodMk_right hh).ennreal_toReal
  refine Integrable.of_bound ((measurable_const.sub hp).pow_const m).aestronglyMeasurable 1 ?_
  filter_upwards with y
  have h : 0 ≤ 1 - p μ hit y := sub_nonneg.mpr measureReal_le_one
  rw [Real.norm_of_nonneg (pow_nonneg h _)]
  exact pow_le_one₀ h (sub_le_self _ measureReal_nonneg)

private theorem powers (m : ℕ) (hh : MeasurableSet hit) :
    Integrable (fun z : Y × Y => ((1 - p μ hit z.1) * (1 - p μ hit z.2)) ^ m) (ν.prod ν) := by
  simp_rw [mul_pow]
  exact (integrable_pow μ ν m hh).mul_prod (integrable_pow μ ν m hh)

/-- The two-copy variance identity, with `p` the one-noise hit probability
and `q` the probability that a single competitor wins on both noises. -/
theorem variance_error (m : ℕ) (hh : MeasurableSet hit) :
    Var[error ν hit; centers μ m] =
      ∫ z, (1 - p μ hit z.1 - p μ hit z.2 + q μ hit z) ^ m -
        ((1 - p μ hit z.1) * (1 - p μ hit z.2)) ^ m ∂ν.prod ν := by
  have hi : MemLp (success ν m hit) 2 (centers μ m) := by
    apply MemLp.of_bound (measurable_measure_prodMk_left
      (measurable_missed m hh)).ennreal_toReal.aestronglyMeasurable 1
    exact ae_of_all _ fun _ => by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact measureReal_le_one
  have hs (v : Fin m → X) : (success ν m hit ^ 2) v = success (ν.prod ν) m (either hit) v := by
    have heq : Prod.mk v ⁻¹' missed m (either hit) =
        (Prod.mk v ⁻¹' missed m hit) ×ˢ (Prod.mk v ⁻¹' missed m hit) := by
      ext z
      simp [missed, either, forall_and]
    rw [Pi.pow_apply, sq, success, success, heq, measureReal_prod_prod]
  rw [error_eq ν m hh, variance_const_sub hi.aestronglyMeasurable, variance_eq_sub hi]
  simp_rw [hs, ← p_either μ hh]
  rw [mean_success μ (ν.prod ν) m (measurable_either hh), mean_success μ ν m hh,
      integral_sub (integrable_pow μ _ m (measurable_either hh)) (powers μ ν m hh)]
  simp_rw [mul_pow]
  rw [sq, integral_prod_mul (fun y => (1 - p μ hit y) ^ m) (fun y => (1 - p μ hit y) ^ m)]

private theorem power_gap {a b d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hab : a - b ≤ d) (m : ℕ) :
    a ^ m - b ^ m ≤ min 1 (m * d) := by
  refine le_min ((sub_le_self _ (pow_nonneg hb.1 _)).trans (pow_le_one₀ ha.1 ha.2)) ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    have h₁ := (mul_le_mul_of_nonneg_right ih ha.1).trans
      (mul_le_of_le_one_right (by positivity) ha.2)
    have h₂ := (mul_le_mul_of_nonneg_left hab (pow_nonneg hb.1 m)).trans
      (mul_le_of_le_one_left hd (pow_le_one₀ hb.1 hb.2))
    linarith

theorem variance_error_le (m : ℕ) (hh : MeasurableSet hit) :
    Var[error ν hit; centers μ m] ≤
      ∫ z, min 1 (m * (q μ hit z + p μ hit z.1 * p μ hit z.2)) ∂ν.prod ν := by
  rw [variance_error μ ν m hh]
  simp_rw [← p_either μ hh]
  have hp : Measurable (p μ hit) := (measurable_measure_prodMk_right hh).ennreal_toReal
  have hq : Measurable (q μ hit) := by
    have heq : q μ hit = fun z => 1 - p μ (either hit) z -
        (1 - p μ hit z.1 - p μ hit z.2) := by
      ext z
      rw [p_either μ hh]
      ring
    have hp' : Measurable (p μ (either hit)) :=
      (measurable_measure_prodMk_right (measurable_either hh)).ennreal_toReal
    rw [heq]
    fun_prop
  have hnonneg (z : Y × Y) : 0 ≤ q μ hit z + p μ hit z.1 * p μ hit z.2 :=
    add_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
  apply integral_mono ((integrable_pow μ _ m (measurable_either hh)).sub (powers μ ν m hh))
  · refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hnonneg z)))]
    exact min_le_left _ _
  · intro z
    have hb (y : Y) : 1 - p μ hit y ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self _ measureReal_nonneg⟩
    refine power_gap (a := 1 - p μ (either hit) z)
      ⟨sub_nonneg.mpr measureReal_le_one, sub_le_self _ measureReal_nonneg⟩
      ⟨mul_nonneg (hb _).1 (hb _).1,
       (mul_le_of_le_one_right (hb _).1 (hb _).2).trans (hb _).2⟩ (hnonneg z) ?_ m
    rw [p_either μ hh]
    linarith [mul_nonneg (show 0 ≤ p μ hit z.1 from measureReal_nonneg)
      (show 0 ≤ p μ hit z.2 from measureReal_nonneg)]

end AWGN.Competitors
