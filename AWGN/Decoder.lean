import AWGN.Channel
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Maximum likelihood decoding

The nearest-neighbor decoder uses the least index among all minimizers.
Repeated codewords are allowed. Optimality concerns the uniform prior.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real ENNReal

namespace AWGN.Channel

variable {n M : ℕ}


private def nearestSet (x : Fin M → Signal n) (y : Signal n) : Finset (Fin M) :=
  Finset.univ.filter fun i ↦ ∀ j, ‖y - x i‖ ≤ ‖y - x j‖

private theorem mem_nearestSet (x : Fin M → Signal n) (y : Signal n) (i : Fin M) :
    i ∈ nearestSet x y ↔ ∀ j, ‖y - x i‖ ≤ ‖y - x j‖ := by
  simp [nearestSet]

variable [NeZero M]

private theorem nearestSet_nonempty (x : Fin M → Signal n) (y : Signal n) :
    (nearestSet x y).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j ↦ ‖y - x j‖) Finset.univ_nonempty
  exact ⟨i, (mem_nearestSet _ _ _).2 fun j ↦ hi j (Finset.mem_univ _)⟩

/-- Break all distance ties by the least index. -/
def nearest (x : Fin M → Signal n) (y : Signal n) : Fin M :=
  (nearestSet x y).min' (nearestSet_nonempty x y)

theorem nearest_le (x : Fin M → Signal n) (y : Signal n) (j : Fin M) :
    ‖y - x (nearest x y)‖ ≤ ‖y - x j‖ :=
  (mem_nearestSet _ _ _).1 (Finset.min'_mem _ (nearestSet_nonempty x y)) j

theorem measurable_nearest (x : Fin M → Signal n) : Measurable (nearest x) := by
  have hm (i : Fin M) : MeasurableSet {y | i ∈ nearestSet x y} := by
    simp_rw [mem_nearestSet, Set.setOf_forall]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le (by fun_prop) (by fun_prop)
  refine measurable_to_countable' fun i ↦ ?_
  have he : nearest x ⁻¹' {i} =
      {y | i ∈ nearestSet x y} ∩ ⋂ j : Fin M, ⋂ _ : j < i, {y | j ∈ nearestSet x y}ᶜ := by
    ext y
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq,
      mem_iInter, mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨Finset.min'_mem _ _, fun j hj h ↦ hj.not_ge (Finset.min'_le _ j h)⟩
    · rintro ⟨hi, h⟩
      exact le_antisymm (Finset.min'_le _ i hi)
        (le_of_not_gt fun hj ↦ h _ hj (Finset.min'_mem _ (nearestSet_nonempty x y)))
  rw [he]
  exact (hm i).inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hm j).compl)

/-- The code with this encoder and its canonical nearest-neighbor decoder. -/
def nearestCode (x : Fin M → Signal n) : Code n M :=
  ⟨x, nearest x, measurable_nearest x⟩

open WithLp

/-- The channel output density in the coordinate basis. -/
def density (x : Signal n) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal (x i) 1 (y i))

/-- The independent Gaussian output law in coordinates, expressed relative to volume. -/
theorem density_law (x : Signal n) :
    Measure.pi (fun i ↦ gaussianReal (x i) 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (density x) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ y, density x y ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
    (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_fintype_prod_eq_prod
    (fun i ↦ gaussianPDFReal (x i) 1), ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ ↦ (gaussianReal_apply_eq_integral (x i) one_ne_zero _).symm
  · exact fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg _ _)
  · exact Integrable.fintype_prod (f := fun i ↦ gaussianPDFReal (x i) 1)
      fun _ ↦ (integrable_gaussianPDFReal _ _).restrict
  · exact ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _

theorem density_eq (x : Signal n) (y : Fin n → ℝ) :
    density x y = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n *
      Real.exp (-(‖toLp 2 y - x‖ ^ 2) / 2)) := by
  simp only [density, gaussianPDFReal, NNReal.coe_one, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs]

private theorem prob_cell (x : Signal n) {S : Set (Signal n)} (hS : MeasurableSet S) :
    (stdGaussian (Signal n)) {z | x + z ∈ S} =
      ∫⁻ y, (toLp 2 ⁻¹' S).indicator (density x) y := by
  have ht := (PiLp.volume_preserving_toLp (Fin n)).measurable
  have he := measurePreserving_pi (fun _ : Fin n ↦ gaussianReal 0 1)
    (fun i ↦ gaussianReal (x i) 1) (f := fun i t ↦ x i + t)
    (fun i ↦ ⟨by fun_prop, by rw [gaussianReal_map_const_add, zero_add]⟩)
  change (stdGaussian (Signal n)) ((x + ·) ⁻¹' S) = _
  rw [lintegral_indicator (hS.preimage ht), ← withDensity_apply _ (hS.preimage ht),
    ← density_law, ← he.map_eq, Measure.map_apply he.measurable (hS.preimage ht),
    ← map_pi_eq_stdGaussian, Measure.map_apply ht (hS.preimage (by fun_prop : Measurable (x + ·)))]
  rfl

omit [NeZero M] in
/-- Total success is the integral of the density selected by the decoder. -/
theorem Code.total_success (C : Code n M) :
    (∑ i, (stdGaussian (Signal n)) (C.errorEvent i)ᶜ) =
      ∫⁻ y, density (C.encode (C.decode (toLp 2 y))) y := by
  let S := fun i ↦ C.decode ⁻¹' {i}
  let f := fun i ↦ (toLp 2 ⁻¹' S i).indicator (density (C.encode i))
  have hm (i : Fin M) : MeasurableSet (S i) :=
    (measurableSet_singleton i).preimage C.measurable_decode
  have hf (i : Fin M) : Measurable (f i) := by
    apply Measurable.indicator _ ((hm i).preimage (PiLp.volume_preserving_toLp (Fin n)).measurable)
    simp_rw [show density (C.encode i) = _ from funext (density_eq (C.encode i))]
    fun_prop
  have he (i : Fin M) : (stdGaussian (Signal n)) (C.errorEvent i)ᶜ = ∫⁻ y, f i y := by
    have hs : (C.errorEvent i)ᶜ = {z | C.encode i + z ∈ S i} := by
      ext z
      simp [Code.errorEvent, S]
    rw [hs]
    exact prob_cell _ (hm i)
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun i _ ↦ hf i)]
  apply lintegral_congr
  intro y
  rw [Finset.sum_eq_single (C.decode (toLp 2 y))]
  · exact Set.indicator_of_mem (show y ∈ toLp 2 ⁻¹' S (C.decode (toLp 2 y)) from rfl) _
  · intro i _ hi
    exact Set.indicator_of_notMem (show y ∉ toLp 2 ⁻¹' S i from Ne.symm hi) _
  · simp

/-- With a uniform message prior the nearest-neighbor decoder minimizes
average error among all measurable decoders for the same encoder. -/
theorem Code.nearest_averageError_le (C : Code n M) :
    (nearestCode C.encode).averageError ≤ C.averageError := by
  let D := nearestCode C.encode
  let μ := stdGaussian (Signal n)
  have h : (∑ i, μ (C.errorEvent i)ᶜ) ≤ ∑ i, μ (D.errorEvent i)ᶜ := by
    rw [C.total_success, D.total_success]
    apply lintegral_mono
    intro y
    simp only [density_eq]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg
      (pow_le_pow_left₀ (norm_nonneg _) (nearest_le C.encode (toLp 2 y) _) 2)) (by norm_num)
  have he (B : Code n M) :
      (∑ i, μ (B.errorEvent i)ᶜ).toReal = M - ∑ i, B.error i := by
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hi (i : Fin M) : (μ (B.errorEvent i)ᶜ).toReal = 1 - B.error i :=
      probReal_compl_eq_one_sub (B.measurableSet_errorEvent i)
    simp [hi, Finset.sum_sub_distrib]
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) h
  rw [he, he] at hr
  exact div_le_div_of_nonneg_right (by linarith only [hr] : (∑ i, D.error i) ≤ ∑ i, C.error i)
    (Nat.cast_nonneg M)


end AWGN.Channel
