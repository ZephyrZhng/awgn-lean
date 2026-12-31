import AWGN.ManuscriptVariance
import AWGN.StudentEstimate
import AWGN.RandomCode

/-!
# Reduction of the fourth-order channel theorem to the peak-power converse

The scalar and variance estimates enter here as proved theorems. The
input `PeakEstimate`, supplied by `AWGN.Main`, bounds the error of peak-power codes
relative to the random spherical competitor mean.
-/

open Set Filter

namespace AWGN.Channel

/-- The random-coding expansion on every fixed window. The argument `m`
counts the competitors of the transmitted point. -/
theorem random_mean {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      |Competition.meanError n m P -
        (ε + Scalar.slope n P ε * (Real.log ((m:ℝ)+1) - center n P ε))| ≤ A/n :=
  Competition.meanError_estimate hP hε (Scalar.scalarEstimate hP hε) D

/-- Maximal error at the original size after expurgation. -/
theorem random_maximal {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (D : ℝ) (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      m+1 ∈ sizes .equal .maximal n P (Competition.meanError n m P + A/n) :=
  maximal_error_of_scalar hP hε (Scalar.scalarEstimate hP hε) D hD

/-- Conditional reduction at fixed power and error probability. -/
theorem fourthOrder_of_peak {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hPeak : PeakEstimate P ε) : ∀ p e, FourthOrder p e P ε := by
  apply fourthOrder_of_localErrorBounds hP
  exact localErrorBounds_of_estimates hP hε (Scalar.scalarEstimate hP hε)
    (manuscriptVarianceEstimate hP ε) hPeak

theorem fourthOrderTheorem_of_peak
    (h : ∀ P ε : ℝ, 0 < P → ε ∈ Ioo (0 : ℝ) 1 → PeakEstimate P ε) :
    FourthOrderTheorem :=
  fun P ε hP hε => fourthOrder_of_peak hP hε (h P ε hP hε)

end AWGN.Channel
