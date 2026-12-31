import AWGN.Scalar
import AWGN.GaussianBounds

/-!
# Functions in the noncentral Student expansion

The standardized squared radius `B` has `d = n-1` degrees of freedom.
The conditional CDF has leading term `f` and first correction `g/√n`.
The third derivative `f3` enters the chi-square interpolation correction.
-/

noncomputable section
open scoped Real
namespace AWGN.Scalar

def B {d : ℕ} (z : Space d) : ℝ := (‖z‖^2 - (d:ℝ)) / √(2*d)

def f (P u b : ℝ) : ℝ := Channel.normalCDF (u + a P*b)

def J (P u b : ℝ) : ℝ := u*b/√2 - √P/4*b^2

def g (P u b : ℝ) : ℝ := J P u b * Gaussian.density (u+a P*b)

def f3 (P u b : ℝ) : ℝ :=
  (a P)^3 * ((u+a P*b)^2-1) * Gaussian.density (u+a P*b)

def I (P u : ℝ) : ℝ := Gaussian.density (u / sigma P) / sigma P

end AWGN.Scalar
