import AWGN.ConeComparison
import AWGN.RaySuccess

/-!
# Shannon's cone-packing bound

The fraction covered by caps of total area `t` is at most `min t 1`.
Integrating this elementary bound against the curvature measure gives
the cone-packing converse for an arbitrary equal-power decoder.
-/

noncomputable section
open MeasureTheory Set
namespace AWGN.Cone

variable {n M : ℕ} [NeZero n] [NeZero M] {P : ℝ}

/-- The probability of correct decoding cannot exceed that of the
circular cone of normalized area `1/M` about a transmitted signal. -/
theorem shannon_bound (hn : 2 ≤ n) (hP : 0 < P) (C : Channel.Code n M)
    (hC : C.meetsPower .equal P) :
    1 - C.averageError ≤ g n M P 1 := by
  obtain ⟨v, _, hs⟩ := equal_success_coverage_le hn hP C hC
  haveI := isFiniteMeasure_curvature (M := M) hn P
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hi : IntegrableOn (fun t : ℝ ↦ min t 1) (Icc (0 : ℝ) M) (curvature n M P) :=
    (show Continuous (fun t : ℝ ↦ min t 1) by fun_prop).integrableOn_Icc
  refine hs.trans ?_
  rw [Ray.g_decomposition hn P (show (1 : ℝ) ∈ Icc (0 : ℝ) M from ⟨zero_le_one, hM⟩), one_mul]
  refine add_le_add le_rfl (integral_mono_ae (integrable_covered v _) hi ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact le_min (covered_le hn v ht) measureReal_le_one

/-- Equivalent CDF formulation at threshold `log M`. -/
theorem angularCDF_le_averageError (hn : 2 ≤ n) (hP : 0 < P) (C : Channel.Code n M)
    (hC : C.meetsPower .equal P) :
    Scalar.angularCDF n P (Real.log M) ≤ C.averageError := by
  have h := shannon_bound hn hP C hC
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [g_eq_cdf hn hP (show (1 : ℝ) ∈ Ioc (0 : ℝ) M from ⟨one_pos, hM⟩), div_one] at h
  linarith only [h]

end AWGN.Cone
