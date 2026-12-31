import AWGN
import Lean.Util.CollectAxioms

/-!
Walk the declarations by defining module, including private declarations and
declarations outside the AWGN namespace. Reject new axioms and all dependencies
other than the three usual ambient axioms. Fail closed if no theorems are found.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`AWGN).isPrefixOf mod do continue
    modules := modules + 1
    for ci in md.constants do
      declarations := declarations + 1
      match ci with
      | .axiomInfo _ => throwError "New axiom {ci.name} in {mod}"
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      for ax in ← collectAxioms ci.name do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed axiom {ax} used by {ci.name} in {mod}"
  if proofs == 0 then throwError "No AWGN theorems found"
  logInfo m!"Axiom check passed for {declarations} declarations in {modules} modules, including {proofs} theorem declarations."

-- Check the exported conclusions against the statements used in the library.
example : AWGN.Gaussian.Comparison := AWGN.Gaussian.comparison
example : AWGN.PartialCoveringTheorem := AWGN.partialCoveringTheorem

#print axioms AWGN.Gaussian.comparison
#print axioms AWGN.partialCoveringTheorem
#print axioms AWGN.Channel.isGreatest_optimum
#print axioms AWGN.Channel.fourthOrder_iff_two_sizes
#print axioms AWGN.Scalar.scalarEstimate_of_bounds
#print axioms AWGN.Competition.meanError_eq_exponentialMax
#print axioms AWGN.Competition.spherical_expurgation
#print axioms AWGN.Channel.fourthOrderTheorem_of_peak

-- Re-state the two results without the named propositions. Here the order
-- of quantifiers is important. In particular A cannot depend on m.
open Filter Set Topology AWGN
open scoped Real

example (l h : ℝ) (hl : 0 < l) (hlh : l < h) (hh : h < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      ∀ (v : Fin m → Direction n) (c : Fin m → ℝ), (∀ i, c i ∈ Icc l h) →
        coverage c v ≤ 1 - Real.exp (-(∑ i, capArea n (c i))) +
          A * ((∑ i, capArea n (c i)) + (∑ i, capArea n (c i)) ^ 2) *
            (√(Real.log n) / (n:ℝ) ^ (1/4 : ℝ)) := by
  simpa only [total, coverRate, Real.sqrt_eq_rpow] using coveringUpper l h hl hlh hh

example (l h : ℝ) (hl : 0 < l) (hlh : l < h) (hh : h < 1)
    (m : ℕ → ℕ) (c : (n : ℕ) → Fin (m n) → ℝ) (t : ℝ)
    (hc : ∀ᶠ n in atTop, 0 < m n ∧ ∀ i, c n i ∈ Icc l h)
    (ht : Tendsto (fun n => ∑ i, capArea n (c n i)) atTop (𝓝 t)) :
    Tendsto (fun n => sSup (Set.range (coverage (n := n) (c n)))) atTop
      (𝓝 (1 - Real.exp (-t))) :=
  coveringLimit l h hl hlh hh m c t hc ht
#print axioms AWGN.Channel.varianceEstimate
#print axioms AWGN.Channel.maximal_error_of_scalar
#print axioms AWGN.Scalar.capEstimate
#print axioms AWGN.Scalar.scalarEstimate
#print axioms AWGN.Channel.random_mean
#print axioms AWGN.Channel.random_maximal
#print axioms AWGN.Channel.manuscriptVarianceEstimate
#print axioms AWGN.Cone.comparison_identity
#print axioms AWGN.Cone.comparison_positive
#print axioms AWGN.Cone.equal_converse
