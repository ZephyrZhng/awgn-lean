import AWGN.Ball
import AWGN.ConeComparison
import AWGN.Reduction

/-!
# Fourth-order expansion of Gaussian channel capacity

The converse for arbitrary peak-power codes follows from the comparison
inequality at equal power and the small cost of moving to the sphere.
Together with the spherical achievability bound this proves the expansion
simultaneously for both per-codeword power constraints and both error
criteria. There are no auxiliary estimates among the hypotheses.
-/

noncomputable section
open Filter Set
open scoped Real

namespace AWGN.Channel
open Scalar

theorem peakEstimate {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) :
    PeakEstimate P ε := by
  obtain ⟨κ,hκ,hb⟩ := Ball.peak_to_equal hP hε 2
  obtain ⟨A,hA,he⟩ := Cone.equal_converse hP hε 2
  have hc := coefficient_pos hP ε
  have hp := alpha_pos hP
  refine ⟨A + 1 / (coefficient P ε / alpha P), by positivity, ?_⟩
  filter_upwards [hb, he, Ball.exp_sqrt_small hκ, Cone.eventually_log_ge 1,
    eventually_ge_atTop 1] with n hball heq hex hl hn
  intro _ m _ hw C hC
  obtain ⟨S,hS,hcost⟩ := hball (m+1) (by rwa [Nat.cast_succ]) C hC
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := slope_remainder hP ε (zero_lt_one.trans_le hn₁)
    (sqrt_remainder hn₁ hl).1 1 zero_le_one
  linarith only [heq m hw S hS, hcost, hex, hs]

/-- The main channel theorem with the power and error arguments explicit. -/
theorem fourthOrder {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∀ p e, FourthOrder p e P ε :=
  fourthOrder_of_peak hP hε (peakEstimate hP hε)

/-- The manuscript's four channel expansions. -/
theorem fourthOrderTheorem : FourthOrderTheorem :=
  fun _ _ hP hε => fourthOrder hP hε

end AWGN.Channel
