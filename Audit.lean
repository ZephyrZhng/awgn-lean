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
