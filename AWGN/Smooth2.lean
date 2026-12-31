import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Test functions with bounded derivatives through order two -/

namespace AWGN.Chi

/-- A function and its first two derivatives with a common uniform bound. -/
structure Smooth2 (f f₁ f₂ : ℝ → ℝ) (K : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt f (f₁ x) x
  deriv₁ : ∀ x, HasDerivAt f₁ (f₂ x) x
  cont₂ : Continuous f₂
  bound : ∀ x, |f x| ≤ K
  bound₁ : ∀ x, |f₁ x| ≤ K
  bound₂ : ∀ x, |f₂ x| ≤ K

end AWGN.Chi
