import AWGN.CapExpansion
import AWGN.ChiInterpolation
import AWGN.ConditionalStudent
import AWGN.GaussianAverages
import AWGN.StudentRemainder
import AWGN.StudentSmooth

/-!
# The scalar lemma

Apply the fine chi-square interpolation to the conditional normal CDF and
the coarse interpolation to its first correction. Completing the Gaussian
square identifies both averages. The log-cap estimate then transfers the
Student expansion to the angular statistic.
-/

noncomputable section
open Filter Set ProbabilityTheory MeasureTheory
open scoped Real
namespace AWGN.Scalar

theorem noncentralEstimate {P : ℝ} (hP : 0 < P) : NoncentralEstimate P := by
  intro H hH
  obtain ⟨K,hK,hsm⟩ := student_smooth hP H hH
  obtain ⟨A,hA,ht⟩ := conditionalStudent hP H hH
  refine ⟨A+6*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,ht] with n hn ht' u hu
  obtain ⟨f₁, f₂, f₄, f₅, g₁, g₂, hf, hd, hf₃, hg⟩ := hsm u hu
  have hdn : 0 < n-1 := by omega
  have he : (n:ℝ) = ((n-1:ℕ):ℝ)+1 := by exact_mod_cast (show n = n-1+1 by omega)
  have hm : |∫ x, f3 P u x ∂gaussianReal 0 1| ≤ K := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (f := f3 P u)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf₃.bound x)
  rw [← average_f hP, ← average_correction hP]
  exact student_remainder (by exact_mod_cast hdn) he hK (ht' u hu)
    (Chi.fine hdn hf hd hf₃) (Chi.coarse hdn hg) hm

theorem studentEstimate {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    StudentEstimate P ε :=
  studentEstimate_of_noncentral hP hε (noncentralEstimate hP)

/-- The uniform expansion of the angular CDF on each logarithmic window. -/
theorem scalarEstimate {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ScalarEstimate P ε :=
  scalarEstimate_of_bounds hP (studentEstimate hP hε) (capEstimate hP ε)

end AWGN.Scalar
