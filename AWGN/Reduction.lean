import AWGN.VarianceDecay

/-!
# Three open estimates for the fourth-order channel theorem

This file is the entry point for the remaining channel work. Each estimate is
a proposition about an explicitly defined probability or a class of codes.
All three are hypotheses. The proof from them to the final expansion includes
the passage to maximal error and rounding of the message count.
-/

open Set

namespace AWGN.Channel

/-- Conditional reduction at a fixed power and error probability. -/
theorem fourthOrder_of_estimates {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hStudent : Scalar.StudentEstimate P ε) (hCap : Scalar.CapEstimate P ε)
    (hPeak : PeakEstimate P ε) :
    ∀ p e, FourthOrder p e P ε := by
  apply fourthOrder_of_localErrorBounds hP
  exact localErrorBounds_of_estimates hP hε
    (Scalar.scalarEstimate_of_bounds hP hStudent hCap) (varianceEstimate hP ε) hPeak

/-- The global statement follows if the three estimates hold for each fixed
`P > 0` and `0 < ε < 1`. No uniformity in these two parameters is required. -/
theorem fourthOrderTheorem_of_estimates
    (h : ∀ P ε : ℝ, 0 < P → ε ∈ Ioo (0 : ℝ) 1 →
      Scalar.StudentEstimate P ε ∧ Scalar.CapEstimate P ε ∧
      PeakEstimate P ε) :
    FourthOrderTheorem := by
  intro P ε hP hε
  obtain ⟨hs, hc, hp⟩ := h P ε hP hε
  exact fourthOrder_of_estimates hP hε hs hc hp

end AWGN.Channel
