import AWGN
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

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

-- Follow references in proof bodies, including private auxiliary lemmas.
-- This catches a change of proof even if the exported statement stays the same.
run_cmd do
  let env ← getEnv
  let mut refs : NameMap (Array Name) := {}
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`AWGN).isPrefixOf mod do continue
    for ci in md.constants do
      if let some v := ci.value? (allowOpaque := true) then
        refs := refs.insert ci.name v.getUsedConstants
  let checks := [
    (``AWGN.partialCoveringTheorem, [``AWGN.Gaussian.hasDerivAt_interpolate_edges,
      ``AWGN.CapLogRatio.abs_capArea_sub_le, ``AWGN.CapLogRatio.coverage_exception_le]),
    (``AWGN.Paper.random_code, [``AWGN.Chi.fine, ``AWGN.Competition.spherical_expurgation,
      ``AWGN.Channel.variance_le_cap]),
    (``AWGN.Channel.fourthOrderTheorem, [``AWGN.Scalar.scalarEstimate,
      ``AWGN.Channel.variance_le_cap, ``AWGN.Cone.comparison_positive,
      ``AWGN.Ball.replacement, ``AWGN.Ball.stationary]),
    (``AWGN.Shape.shape_of_code, [``AWGN.Shape.weighted_error, ``AWGN.Shape.curvature_pos,
      ``AWGN.Shape.secant]),
    (``AWGN.Strong.strong, [``AWGN.Strong.moment_bounds, ``AWGN.Strong.upper_limit,
      ``AWGN.Strong.lower_limit, ``AWGN.Strong.prime_ratio_eq, ``AWGN.Ray.comparison])]
  for (root, steps) in checks do
    let mut seen : NameSet := {}
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      if seen.contains name then continue
      seen := seen.insert name
      if let some deps := refs.find? name then
        for dep in deps do
          if refs.contains dep then pending := dep :: pending
    for step in steps do
      unless seen.contains step do
        throwError "Review the proof guide. {root} no longer uses {step}."
    logInfo m!"Checked {steps.length} proof dependencies of {root}."

-- Check the exported conclusions against the statements used in the library.
example : AWGN.Gaussian.Comparison := AWGN.Gaussian.comparison
example : AWGN.PartialCoveringTheorem := AWGN.partialCoveringTheorem

#print axioms AWGN.Gaussian.comparison
#print axioms AWGN.capArea_eq_Gamma_integral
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

#print axioms AWGN.Ball.ball
#print axioms AWGN.Channel.peakEstimate
#print axioms AWGN.Channel.fourthOrderTheorem

-- State the bound without using any of the named expansion, center,
-- remainder, normal quantile, or asymptotic-optimum definitions.
open AWGN.Channel ProbabilityTheory
example (P ε : ℝ) (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1)
    (z : ℝ) (hz : cdf (gaussianReal 0 1) z = ε)
    (p : PowerConstraint) (e : ErrorCriterion) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ,
      IsGreatest (sizes p e n P ε) M ∧
      |Real.log M - (n * (Real.log (1+P) / 2) +
        √(n * (P * (P+2) / (2*(P+1)^2))) * z + Real.log n / 2 +
        ((P^3 + 4*P^2 + 6*P + 6) / (6*(1+P)^2*(P+2)) * z^2 +
          P*(5*P+9) / (6*(1+P)*(P+2)) + Real.log (2*π*P/(1+P)^2)/2)
        - Real.eulerMascheroniConstant)| ≤
          D * (Real.log n ^ (3/2 : ℝ) / (n:ℝ) ^ (1/4 : ℝ)) := by
  have he : normalQuantile ε = z := by rw [← hz]; exact normalQuantile_normalCDF z
  rw [← he]
  exact fourthOrderTheorem P ε hP hε p e
#print axioms AWGN.Competition.sphericalCode_meanError
#print axioms AWGN.Competition.sphericalCode_variance

#print axioms AWGN.Ray.coverage_eq
#print axioms AWGN.Ray.mean_eq_one
#print axioms AWGN.Ray.success_eq
#print axioms AWGN.Shape.shape_of_code
#print axioms AWGN.Strong.ratio_power
#print axioms AWGN.Strong.strong

open MeasureTheory
-- The hypothesis is about the given decoder. The two conclusions concern
-- only the nearest-neighbor geometry of its encoder.
example {d M : ℕ → ℕ} [∀ k, NeZero (d k)] [∀ k, NeZero (M k)] {P ε : ℝ}
    (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (hd : Tendsto d atTop atTop)
    (C : ∀ k, Code (d k) (M k)) (v : ∀ k, Fin (M k) → Direction (d k))
    (hx : ∀ᶠ k in atTop, ∀ i, (C k).encode i = √(d k * P) • (v k i : Space (d k)))
    (hv : ∀ᶠ k in atTop, Function.Injective (C k).encode)
    (hsize : Tendsto (fun k ↦ Real.log (M k) -
      (coneCenter (d k) P ε - Real.eulerMascheroniConstant)) atTop (𝓝 0))
    (he : ∀ᶠ k in atTop, (C k).averageError ≤ ε) :
    TendstoLocallyUniformlyOn (fun k ↦ Cone.covered (v k))
      (fun t ↦ 1 - Real.exp (-t)) atTop (Ici 0) ∧
    ∀ t : ℝ, Tendsto (fun k ↦ cdf (Ray.law (v k)) t) atTop (𝓝 (cdf (expMeasure 1) t)) :=
  Shape.shape_of_code hP hε hd C v hx hv hsize he

-- Expand both optimizations, including distinctness of the codewords, and
-- the prescribed relation between the channel power and the coding rate.
example {M : ℕ → ℕ} [∀ n, NeZero (M n)] {P s : ℝ} (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (Real.log (1+P) / 2)))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    let q := P * (1-s)^2 / (1 - P/(1+P)*s)
    Tendsto (fun n => sSup ((fun v : Fin (M n) → Direction n => ∫ b, b^s ∂Ray.law v)
      '' {v | Function.Injective v})) atTop (𝓝 (Real.Gamma (1+s))) ∧
    Tendsto (fun n => sSup ((fun v : Fin (M n) → Direction n =>
      1 - (nearestCode (fun i => √(n*q) • (v i : Space n))).averageError)
      '' {v | Function.Injective v}) / Cone.g n (M n) q 1) atTop (𝓝 (Real.Gamma (1+s))) :=
  Strong.strong hP hM hs
#print axioms AWGN.Cone.shannon_bound
#print axioms AWGN.Ball.eventually_injective
#print axioms AWGN.Ball.minimum_gap
#print axioms AWGN.Ball.equal_minimum_estimate
#print axioms AWGN.Cone.optimum_le_coneSize
#print axioms AWGN.Thresholds.cone_geometry
#print axioms AWGN.Thresholds.random_greatest
#print axioms AWGN.Thresholds.taricco_gap
#print axioms AWGN.Paper.random_code
#print axioms AWGN.Paper.message_variance
#print axioms AWGN.Paper.comparison_integrable
#print axioms AWGN.Paper.comparison
#print axioms AWGN.Paper.comparison_le
#print axioms AWGN.Paper.positive_part
#print axioms AWGN.Paper.cone_gap
#print axioms AWGN.Paper.random_gap

example {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1)
    (p : PowerConstraint) (e : ErrorCriterion) :
    Tendsto (fun n => Real.log (Thresholds.coneSize n P ε) - Real.log (optimum p e n P ε))
      atTop (𝓝 Real.eulerMascheroniConstant) ∧
    Tendsto (fun n => Real.log (optimum p e n P ε) - Real.log (Thresholds.randomSize n P ε))
      atTop (𝓝 0) :=
  ⟨Paper.cone_gap hP hε p e, Paper.random_gap hP hε p e⟩
#print axioms AWGN.Channel.fourthOrder_distinct
#print axioms AWGN.Strong.above_capacity
