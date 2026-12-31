# Fourth-order asymptotics for the AWGN channel

Lean 4 formalization of *Fourth-Order Asymptotics for the Additive White Gaussian Noise Channel*.

**Both theorems and both geometric corollaries are proved in Lean.** Start with [Main.lean](AWGN/Main.lean) for the channel theorem and [CoveringTheorem.lean](AWGN/CoveringTheorem.lean) for partial covering.

For every fixed $P>0$ and $0<\varepsilon<1$, let $z=\Phi^{-1}(\varepsilon)$. The largest feasible size $M^*$ exists and satisfies

$$
\log M^* = n C(P) + \sqrt{n V(P)}\,z + \tfrac12\log n
+ K(P,z) - \gamma + O\!\left(\frac{(\log n)^{3/2}}{n^{1/4}}\right).
$$

Here $C(P)=\tfrac12\log(1+P)$ and $V(P)=P(P+2)/(2(1+P)^2)$. The logarithm is natural. The result covers equal or peak energy per codeword, each paired with average or maximal error. [Channel.lean](AWGN/Channel.lean) defines the AWGN experiment, decoder, feasible sizes and exact constant $K$. [Audit.lean](Audit.lean) checks the formula again with the centering, constant and remainder written out explicitly.

The [gap theorems](AWGN/Paper.lean) state the main consequence directly. For every constraint pair,

$$
\log M_{\rm cone}-\log M^* \longrightarrow \gamma,
\qquad
\log M^*-\log M_{\rm rc} \longrightarrow 0.
$$

Here $M_{\rm cone}$ is the reciprocal normalized solid angle at the target success probability, and $M_{\rm rc}$ is the largest message count meeting the expected average error target under independent uniform spherical coding.

## Proof guide

All declaration names below are relative to the namespace `AWGN`.

| Manuscript result | Lean proof |
| --- | --- |
| Gaussian comparison, including singular joint laws | [`Gaussian.comparison`](AWGN/Interpolation.lean) |
| Spherical covering bound and limiting optimal coverage | [`partialCoveringTheorem`](AWGN/CoveringTheorem.lean) |
| Uniform scalar CDF estimate | [`Scalar.scalarEstimate`](AWGN/StudentEstimate.lean) |
| Random code mean and maximal-error achievability | [`Paper.random_code`](AWGN/Paper.lean) |
| Cone quantile and its expansion | [`Thresholds.cone_unique` and `cone_expansion`](AWGN/ConeThreshold.lean) |
| Largest random-code size and the $O(1/\sqrt n)$ gap estimate | [`Thresholds.random_greatest`](AWGN/RandomThreshold.lean) and [`Thresholds.taricco_gap`](AWGN/Thresholds.lean) |
| Two-output variance estimate | [`Channel.manuscriptVarianceEstimateOn`](AWGN/ManuscriptVariance.lean) |
| Equal-power identity, positive part and converse | [`Cone.comparison_identity`, `comparison_positive` and `equal_converse`](AWGN/ConeComparison.lean) |
| Comparison with the ordinary second derivative of $g$ | [`Paper.comparison` and `Paper.positive_part`](AWGN/Paper.lean) |
| Shannon's cone-packing bound | [`Cone.optimum_le_coneSize`](AWGN/ConeSizeBound.lean) |
| Interior codeword count and transfer to equal power | [`Ball.ball` and `Ball.peak_to_equal`](AWGN/Ball.lean) |
| Existence of the largest feasible size at positive blocklength | [`Channel.isGreatest_optimum`](AWGN/Optimum.lean) |
| All four channel expansions | [`Channel.fourthOrderTheorem`](AWGN/Main.lean) |
| Gap between the two minimum average errors | [`Ball.minimum_gap`](AWGN/MinimumError.lean) |
| Shape of near-optimal codes | [`Shape.shape_of_code`](AWGN/Shape.lean) |
| Optimal moments and normalized success above capacity | [`Strong.strong`](AWGN/Strong.lean) |

### Code conventions

A measurable decoder represents its cells by the inverse images of the message indices. The base model permits repeated words and empty cells. [DistinctCodes.lean](AWGN/DistinctCodes.lean) proves the same expansion with an injective encoder and a surjective decoder. The [strict error margin](AWGN/StrictError.lean) lets us [perturb the codewords](AWGN/Distinct.lean) on the sphere while preserving the decoder. [BallDistinct.lean](AWGN/BallDistinct.lean) also proves that every optimal peak-power code in the relevant window eventually has distinct codewords and nonempty cells.

## Spherical covering

For fixed $0<l<h<1$, arbitrary centers and heights $c_i\in[l,h]$, let $t=\sum_i p_n(c_i)$ be the total normalized area with multiplicity. The proved upper bound is

$$
\mu_n\Big(\bigcup_i \mathrm{Cap}(v_i,c_i)\Big)
\le 1-e^{-t}+A_{l,h}(t+t^2)\frac{\sqrt{\log n}}{n^{1/4}}.
$$

The constant and the dimension cutoff precede the choice of the number, positions and heights of the caps. For triangular arrays with $t\to t_0$, the attained maximum tends to $1-e^{-t_0}$. [PartialCovering.lean](AWGN/PartialCovering.lean) gives the precise quantifiers. [Audit.lean](Audit.lean) checks both conclusions again with the named propositions expanded.

The Gaussian comparison proof differentiates the conditional product and applies regression and Gaussian integration by parts. The covering proof uses normalized polar surface measure on the Euclidean sphere. [CapLogRatio.lean](AWGN/CapLogRatio.lean) controls changes in area through the logarithmic derivatives of the cap area and density. [CapRatio.lean](AWGN/CapRatio.lean) retains an independent geometric argument by compression and translation. [Invariant.lean](AWGN/Invariant.lean) proves rotation invariance, uniformity of the perturbed direction and independence from its length. [Normalization.lean](AWGN/Normalization.lean) bounds the resulting error relative to each cap's area. [Averaging.lean](AWGN/Averaging.lean) uses only the first moment of the conditional tail sum. For the matching lower bound, [Covering.lean](AWGN/Covering.lean) uses independent centers and proves attainment by upper semicontinuity.

## Channel argument

1. [CapAsymptotics.lean](AWGN/CapAsymptotics.lean) proves the cap integration-by-parts estimate and controls its normalizing constant with Gaussian radial moments. [ChiInterpolation.lean](AWGN/ChiInterpolation.lean) interpolates between the centered transverse energy and a standard Gaussian. The [Student expansion](AWGN/StudentEstimate.lean) and [cap expansion](AWGN/CapExpansion.lean) yield the scalar estimate on logarithmic windows.
2. [Competition.lean](AWGN/Competition.lean) represents the mean using the maximum of $m$ independent exponentials, where $m+1$ is the number of messages. Its [harmonic-number formula](AWGN/ExponentialMax.lean) produces the Euler constant. The competitor event counts ties as losses and bounds the error of the [measurable nearest decoder](AWGN/Decoder.lean). [EnsembleMoments.lean](AWGN/EnsembleMoments.lean) proves equality almost surely and identifies the mean and variance for the actual decoder. The [two-output proof](AWGN/TwoOutputs.lean) and [concentration estimates](AWGN/Concentration.lean) give exponential variance decay before [expurgation](AWGN/RandomCode.lean). [VarianceDecay.lean](AWGN/VarianceDecay.lean) retains an independent shorter proof.
3. [ConeTransfer.lean](AWGN/ConeTransfer.lean) proves the likelihood formula for the output direction. [ConeMeasure.lean](AWGN/ConeMeasure.lean) constructs the finite measure with density $-g''$ and proves the endpoint identities. Fubini gives deterministic and random success from the same integral. [CoverWindow.lean](AWGN/CoverWindow.lean) and [SlopeWindow.lean](AWGN/SlopeWindow.lean) control the central interval. [PositiveGain.lean](AWGN/PositiveGain.lean) integrates the bounds.
4. A [peak-power optimum](AWGN/BallOptimizer.lean) exists. [Reassigning one cone](AWGN/BallReplacement.lean) gives the per-message lower bound by retaining the old decisions off the cone. The [change of measure](AWGN/BallChange.lean) uses the second-moment bound $4/(nP)$ for the exceptional axial tail. The [truncated moments](AWGN/BallTruncated.lean) and [Cauchy–Schwarz](AWGN/BallCauchy.lean) contradict [stationarity](AWGN/BallStationary.lean) for a regular interior point. [BallCount.lean](AWGN/BallCount.lean) moves the remaining points to distinct unused positions on the sphere.
5. [FinalStep.lean](AWGN/FinalStep.lean) applies integer rounding to the strongest achievability and weakest converse tests. [Main.lean](AWGN/Main.lean) supplies every estimate required by this reduction.

## Geometry of decoding regions

[RayGeometry.lean](AWGN/RayGeometry.lean) describes the last angle along a semicircle at which the transmitted direction wins. The [law of the scaled cap area](AWGN/RayLaw.lean) averages over the message and a uniform tangent direction. [Ray.lean](AWGN/Ray.lean) and [RaySuccess.lean](AWGN/RaySuccess.lean) prove the three ray identities, including $H(t)=\mathbb{E}[\min(t,B_n)]$ and $\mathbb{E}[B_n]=1$.

* **Shape.** [Shape.lean](AWGN/Shape.lean) proves locally uniform convergence of coverage to $1-e^{-t}$ and convergence of the CDF of $B_n$ to the standard exponential CDF at every real argument. The argument uses the [weighted discrepancy](AWGN/ShapeError.lean) and a [fixed pair of midpoint secants](AWGN/ShapeSlope.lean) to show that every positive interval carries enough curvature.
* **Above capacity.** For $0<s<1$, $q=P(1-s)^2/(1-Ps/(1+P))$ and $\log M/n\to C(P)$, [Strong.lean](AWGN/Strong.lean) proves that the optimal fractional moment and the optimal success divided by $g_q(1)$ both tend to $\Gamma(1+s)$. Both optimizations require distinct directions. [StrongProfiles.lean](AWGN/StrongProfiles.lean) integrates the optimal and random coverage profiles by dominated convergence. [TiltedRadius.lean](AWGN/TiltedRadius.lean) estimates the radial tilt by integration by parts, [StrongRatio.lean](AWGN/StrongRatio.lean) integrates the logarithmic derivative, and [RayComparison.lean](AWGN/RayComparison.lean) makes the final comparison uniform over codes.

## Reproduce the checks

The project pins Lean 4.32.0 in [lean-toolchain](lean-toolchain) and Mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` in [lakefile.toml](lakefile.toml). Keep the committed [Lake manifest](lake-manifest.json) when reproducing the build. From a fresh checkout with Elan, Git and Bash available, run

```bash
lake exe cache get
bash check.sh
```

[check.sh](check.sh) checks the module inventory, builds with warnings treated as errors, runs the axiom audit and replays the project modules through Lean's kernel. [Audit.lean](Audit.lean) examines declarations by defining module, including private declarations. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. This checks formal dependencies. Matching mathematical definitions to the manuscript is a separate review. The expanded statements in the audit are intended to make that review easier.

The manuscript used for the statement comparison was `awgn.tex` with SHA-256 `928977f08a0ca343d20da31c9d6a2a55b71674a9e4b4e6b29c592d26f6569c8e`. The Lean project builds independently of the manuscript.
