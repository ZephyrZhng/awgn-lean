import AWGN.RayGeometry

/-!
# The random area at the end of a Voronoi ray

Sample an index by normalized counting measure and independently sample
an ambient uniform direction. Project it onto the tangent space at the
selected codeword and renormalize. This agrees with first projecting
standard Gaussian noise, as shown in `AWGN.RayIndependence`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace AWGN.Ray

variable {n M : ℕ}

def indexLaw (M : ℕ) : Measure (Fin M) := (M : ℝ≥0∞)⁻¹ • Measure.count

instance [NeZero M] : IsProbabilityMeasure (indexLaw M) := by
  constructor
  have h : (Measure.count : Measure (Fin M)) univ = (M : ℝ≥0∞) := by
    simp
  rw [indexLaw, Measure.smul_apply, smul_eq_mul, h, ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (NeZero.ne M)) (by finiteness)]

theorem integral_index (M : ℕ) (f : Fin M → ℝ) :
    (∫ i, f i ∂indexLaw M) = (∑ i, f i) / M := by
  rw [indexLaw, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_inv_mul]

variable [NeZero M]

def sample (v : Fin M → Direction n) (x : Fin M × Direction n) : ℝ :=
  boundary v x.1 (Tangent.normal (v x.1) x.2)

theorem measurable_sample (v : Fin M → Direction n) : Measurable (sample v) := by
  apply measurable_from_prod_countable_right
  intro i
  apply (measurable_boundary v i).comp
  unfold Tangent.normal Tangent.proj
  fun_prop

def law (v : Fin M → Direction n) : Measure ℝ :=
  ((indexLaw M).prod (uniform n)).map (sample v)

instance [NeZero n] (v : Fin M → Direction n) : IsProbabilityMeasure (law v) :=
  Measure.isProbabilityMeasure_map (measurable_sample v).aemeasurable

theorem ae_mem (v : Fin M → Direction n) : ∀ᵐ t ∂law v, t ∈ Icc (0 : ℝ) M := by
  rw [law, ae_map_iff (p := fun t => t ∈ Icc (0:ℝ) M)
    (measurable_sample v).aemeasurable measurableSet_Icc]
  exact Eventually.of_forall fun _ => boundary_mem _ _ _

theorem integral_min [NeZero n] (v : Fin M → Direction n) {t : ℝ} (ht : 0 ≤ t) :
    (∫ b, min t b ∂law v) =
      (∑ i, ∫ x, min t (boundary v i (Tangent.normal (v i) x)) ∂uniform n) / M := by
  have hi : Integrable (fun x => min t (sample v x)) ((indexLaw M).prod (uniform n)) := by
    refine Integrable.of_bound (measurable_const.min (measurable_sample v)).aestronglyMeasurable
      t (Eventually.of_forall fun x => ?_)
    rw [sample, Real.norm_eq_abs, abs_of_nonneg (le_min ht (boundary_mem _ _ _).1)]
    exact min_le_left _ _
  rw [law, integral_map (measurable_sample v).aemeasurable (by fun_prop),
    integral_prod _ hi, integral_index]
  rfl

end AWGN.Ray
