import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Average

/-!
# Independent centers and uncovered mass

The random construction at the end of the proof of the partial covering theorem
uses only joint measurability and the same hit probability at every test point.
Here `hit i v x` means that center `v` covers point `x` for the `i`-th set.
The hit probability may vary with `i`. Independence is encoded by the product
measure on the tuple of centers.
-/

open MeasureTheory

namespace AWGN

variable {X : Type*} [MeasurableSpace X] {m : ℕ}

/-- The joint event that a tuple of centers misses the test point. -/
private theorem measurableSet_missed
    (hit : Fin m → X → X → Prop)
    (hmeas : ∀ i, MeasurableSet {z : X × X | hit i z.1 z.2}) :
    MeasurableSet {z : (Fin m → X) × X | ∀ i, ¬hit i (z.1 i) z.2} := by
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  have h : Measurable (fun z : (Fin m → X) × X => (z.1 i, z.2)) :=
    measurable_fst.eval.prodMk measurable_snd
  exact (h (hmeas i)).compl

/-- Integrating the real mass of the sections of a measurable event in either order
computes the same joint probability. -/
private theorem integral_section_comm {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    {s : Set (Y × X)} (hs : MeasurableSet s) :
    (∫ v, μ.real (Prod.mk v ⁻¹' s) ∂ν) =
      ∫ x, ν.real ((fun v => (v, x)) ⁻¹' s) ∂μ := by
  unfold Measure.real
  rw [integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
      ← Measure.prod_apply hs, Measure.prod_apply_symm hs,
      integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]

variable (μ : Measure X) [IsProbabilityMeasure μ]
    (hit : Fin m → X → X → Prop) (p : Fin m → ℝ)
    (hmeas : ∀ i, MeasurableSet {z : X × X | hit i z.1 z.2})
    (hprob : ∀ i x, μ.real {v | hit i v x} = p i)

include hmeas hprob

/-- At a fixed point, missing every set is a rectangular event in the center space. -/
theorem prob_missed_eq_prod (x : X) :
    (Measure.pi (fun _ : Fin m => μ)).real {v : Fin m → X | ∀ i, ¬hit i (v i) x} =
      ∏ i, (1 - p i) := by
  have heq : {v : Fin m → X | ∀ i, ¬hit i (v i) x} =
      Set.univ.pi (fun i => {v | hit i v x}ᶜ) := by
    ext v
    rw [Set.mem_univ_pi]
    rfl
  rw [heq, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi : MeasurableSet {v | hit i v x} := measurable_prodMk_right (hmeas i)
  change μ.real {v | hit i v x}ᶜ = 1 - p i
  rw [probReal_compl_eq_one_sub hi, hprob i x]

/-- The expected uncovered mass for independent centers, with possibly unequal
hit probabilities, is the product of the individual miss probabilities. -/
theorem expected_uncovered_eq_prod :
    (∫ v : Fin m → X, μ.real {x | ∀ i, ¬hit i (v i) x} ∂Measure.pi (fun _ : Fin m => μ)) =
      ∏ i, (1 - p i) := by
  calc
    _ = ∫ x, (Measure.pi (fun _ : Fin m => μ)).real
        {v : Fin m → X | ∀ i, ¬hit i (v i) x} ∂μ :=
      integral_section_comm _ _ (measurableSet_missed hit hmeas)
    _ = ∏ i, (1 - p i) := by
      simp_rw [prob_missed_eq_prod μ hit p hmeas hprob]
      rw [integral_const, probReal_univ, one_smul]

/-- Some deterministic placement leaves at most the expected mass uncovered. -/
theorem exists_uncovered_le_prod :
    ∃ v : Fin m → X, μ.real {x | ∀ i, ¬hit i (v i) x} ≤ ∏ i, (1 - p i) := by
  rw [← expected_uncovered_eq_prod μ hit p hmeas hprob]
  apply exists_le_integral
  have hm : Measurable (fun v : Fin m → X => μ.real {x | ∀ i, ¬hit i (v i) x}) :=
    (measurable_measure_prodMk_left (ν := μ)
      (measurableSet_missed hit hmeas)).ennreal_toReal
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun v => ?_
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

end AWGN
