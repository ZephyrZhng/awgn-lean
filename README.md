# Precise Four-Term Asymptotic Expansion of the Additive White Gaussian Noise Channel Capacity

Lean 4 formalization of Yihan Zhang’s paper on the additive white Gaussian noise (AWGN) channel.

**Both theorems and both geometric corollaries are proved in Lean.** Start with [Main.lean](AWGN/Main.lean) for the channel theorem and [CoveringTheorem.lean](AWGN/CoveringTheorem.lean) for partial covering.

For every fixed $P>0$ and $0<\varepsilon<1$, let $z=\Phi^{-1}(\varepsilon)$. The largest feasible size $M^*$ exists and satisfies

$$
\log M^* = n C(P) + \sqrt{n V(P)}\,z + \tfrac12\log n
+ K(P,\varepsilon) - \gamma_{\mathrm E} + O\!\left(\frac{(\log n)^{3/2}}{n^{1/4}}\right).
$$

Here $C(P)=\tfrac12\log(1+P)$ and $V(P)=P(P+2)/(2(1+P)^2)$. The logarithm is natural and $\gamma_{\mathrm E}$ is the Euler–Mascheroni constant. The result covers equal or peak energy per codeword, each paired with average or maximal error. [Channel.lean](AWGN/Channel.lean) defines the AWGN experiment, decoder, feasible sizes and exact constant $K(P,\varepsilon)$, implemented as `coneConstant P z`. [Audit.lean](Audit.lean) checks the formula again with the centering, constant and remainder written out explicitly.

The [gap theorems](AWGN/Paper.lean) state the main consequence directly. For every constraint pair,

$$
\log M_{\rm cone}-\log M^* \longrightarrow \gamma_{\mathrm E},
\qquad
\log M^*-\log M_{\rm rc} \longrightarrow 0.
$$

Here $M_{\rm cone}$ is the reciprocal normalized solid angle at the target success probability, and $M_{\rm rc}$ is the largest message count meeting the expected average error target under independent uniform spherical coding.

## Proof guide

The numbers refer to the manuscript identified below. All Lean names are relative to `AWGN`. The code uses `Channel.coneCenter` for $L_n$, `Channel.center` for $L_n-\gamma_{\mathrm E}$, `Scalar.slope` for $\lambda_n$ and `Channel.remainder` for $b_n$. A code with $M$ messages has $m=M-1$ competitors for each transmitted message.

| Manuscript | Lean declarations |
| --- | --- |
| Theorem 1, (5)–(6) · Four capacity expansions | [`Channel.fourthOrderTheorem`](AWGN/Main.lean), [`Channel.fourthOrder_distinct`](AWGN/DistinctCodes.lean) |
| Theorem 2, (7) · Uniform bound and limiting optimal coverage | [`partialCoveringTheorem`](AWGN/CoveringTheorem.lean) |
| Lemma 3, (8)–(11) · Gaussian comparison, including singular laws | [`Gaussian.comparison` and `Gaussian.hasDerivAt_interpolate_edges`](AWGN/Interpolation.lean) |
| Cap formula and (12)–(15) · Area, normalization and exceptional set | [`capArea_eq_Gamma_integral`](AWGN/CapGamma.lean), [`Tangent.normalization_bound`](AWGN/Normalization.lean), [`CapLogRatio.coverage_exception_le`](AWGN/CapLogRatio.lean) |
| Lemma 4, (16)–(24) · Scalar CDF and cone quantile | [`Chi.fine`](AWGN/ChiInterpolation.lean), [`Scalar.scalarEstimate`](AWGN/StudentEstimate.lean), [`Thresholds.cone_unique` and `Thresholds.cone_expansion`](AWGN/ConeThreshold.lean) |
| Lemma 5, (25)–(26) · Random code and maximal error | [`Paper.random_code` and `Paper.message_variance`](AWGN/Paper.lean), [`Channel.varianceEstimateOn`](AWGN/VarianceDecay.lean) |
| Random threshold and the quantitative gap in (3) | [`Thresholds.random_greatest`](AWGN/RandomThreshold.lean), [`Thresholds.taricco_gap`](AWGN/Thresholds.lean) |
| Lemma 6, (27)–(32) · Signed comparison and positive part | [`Paper.comparison_integrable`, `Paper.comparison`, `Paper.comparison_le` and `Paper.positive_part`](AWGN/Paper.lean) |
| (33)–(34) · Truncated linear functions, cone bound and slope | [`Ray.g_decomposition`](AWGN/RaySuccess.lean), [`Cone.shannon_bound`](AWGN/ConeBound.lean), [`Cone.optimum_le_coneSize`](AWGN/ConeSizeBound.lean), [~Cone.slope_window~](AWGN/SlopeWindow.lean) |
| (35) · Minimum average error at equal power | [`Ball.equal_minimum_estimate`](AWGN/EqualWindow.lean) |
| Lemma 7, (36)–(41) · Interior count and transfer to equal power | [`Ball.ball` and `Ball.peak_to_equal`](AWGN/Ball.lean), [`Ball.minimum_gap`](AWGN/MinimumError.lean) |
| Existence of the largest feasible message count | [`Channel.isGreatest_optimum`](AWGN/Optimum.lean) |
| (42) · Three ray identities | [`Ray.coverage_eq` and `Ray.mean_eq_one`](AWGN/Ray.lean), [`Ray.success_eq`](AWGN/RaySuccess.lean) |
| Corollary 8, (43) · Shape of near-optimal codes | [`Shape.weighted_error`](AWGN/ShapeError.lean), [`Shape.curvature_pos`](AWGN/ShapeSlope.lean), [`Shape.shape_of_code`](AWGN/Shape.lean) |
| Corollary 9, (44)–(46) · Optimal moments and normalized success above capacity | [`Strong.strong`](AWGN/Strong.lean), [`Strong.ratio_power`](AWGN/StrongRatio.lean), [`Strong.logSlope_uniform`](AWGN/StrongSlope.lean) |

### Code conventions

A measurable decoder represents its cells by the inverse images of the message indices. The base model permits repeated words and empty cells. The comparison identity uses the nearest decoder with least-index tie breaking. For any other Borel decoder, the same integral bounds the gain from above. The shape result concerns the spherical Voronoi regions of the encoder even when a different decoder meets the error target. [DistinctCodes.lean](AWGN/DistinctCodes.lean) proves the same expansion with an injective encoder and a surjective decoder. The [strict error margin](AWGN/StrictError.lean) lets us [perturb the codewords](AWGN/Distinct.lean) on the sphere while preserving the decoder. [BallDistinct.lean](AWGN/BallDistinct.lean) also proves that every optimal peak-power code in the relevant window eventually has distinct codewords and nonempty cells.

## Spherical covering

For fixed $0<l<h<1$, arbitrary centers and heights $c_i\in[l,h]$, let $t=\sum_i p_n(c_i)$ be the total normalized area with multiplicity. The proved upper bound is

$$
\mu_n\Big(\bigcup_i \mathrm{Cap}(v_i,c_i)\Big)
\le 1-e^{-t}+A_{l,h}(t+t^2)\frac{\sqrt{\log n}}{n^{1/4}}.
$$

The constant and the dimension cutoff precede the choice of the number, positions and heights of the caps. For triangular arrays with $t\to t_0$, the attained maximum tends to $1-e^{-t_0}$. [PartialCovering.lean](AWGN/PartialCovering.lean) gives the precise quantifiers. [Audit.lean](Audit.lean) checks both conclusions again with the named propositions expanded.

The Gaussian comparison proof differentiates a product of conditional Gaussian CDFs. [Regression](AWGN/Regression.lean) reduces integration by parts to a single standard Gaussian coordinate. [CapDensity.lean](AWGN/CapDensity.lean) derives the cap density by conditioning on the transverse Gaussian radius. [CapGamma.lean](AWGN/CapGamma.lean) identifies the exact gamma ratio, including dimension two. The covering proof uses normalized polar surface measure on the Euclidean sphere. [CapLogRatio.lean](AWGN/CapLogRatio.lean) controls changes in area through the logarithmic derivatives of the cap area and density. [CapRatio.lean](AWGN/CapRatio.lean) retains an independent geometric argument by compression and translation. [Invariant.lean](AWGN/Invariant.lean) proves rotation invariance, uniformity of the perturbed direction and independence from its length. [Normalization.lean](AWGN/Normalization.lean) bounds the resulting error relative to each cap's area. [Averaging.lean](AWGN/Averaging.lean) uses only the first moment of the conditional tail sum. For the matching lower bound, [Covering.lean](AWGN/Covering.lean) uses independent centers and proves attainment by upper semicontinuity.

## Channel argument

1. [CapAsymptotics.lean](AWGN/CapAsymptotics.lean) proves the cap integration-by-parts estimate and controls its normalizing constant with Gaussian radial moments. [ChiInterpolation.lean](AWGN/ChiInterpolation.lean) interpolates between the centered transverse energy and a standard Gaussian. Two [Student CDF](AWGN/StudentEstimate.lean) values bracket the angular CDF using the [cap expansion](AWGN/CapExpansion.lean). The [global error bound](AWGN/MeanEstimate.lean) then allows averaging over a random threshold.
2. [Competition.lean](AWGN/Competition.lean) represents the mean using the maximum of $m$ independent exponentials, where $m+1$ is the number of messages. Its [harmonic-number formula](AWGN/ExponentialMax.lean) produces the Euler–Mascheroni constant. The competitor event counts ties as losses and bounds the error of the [measurable nearest decoder](AWGN/Decoder.lean). [EnsembleMoments.lean](AWGN/EnsembleMoments.lean) proves equality almost surely and identifies the mean and variance for the actual decoder.

   Given the transmitted word and the first noise sample, let $p$ be the probability that one random competitor beats or ties the transmitted word. The [variance proof](AWGN/VarianceBound.lean) keeps the factor $(1-p)^{m-1}$ when bounding the difference of two powers. The bound $mp(1-p)^{m-1}\le 1$ and the [pairwise Gaussian tail](AWGN/Rare.lean) give, for $\sqrt{P/(1+P)}<c<1$,

   $$
   \operatorname{Var}(e_i)\le e^{-nP(1-c)/4}+m\,p_n(c).
   $$

   The [cap rate](AWGN/CapRate.lean) exceeds capacity at $c$, so both terms decay exponentially in the fixed window. [Expurgation](AWGN/RandomCode.lean) returns the enlarged code to size $M$. The earlier [two-output concentration argument](AWGN/ManuscriptVariance.lean) remains available as an independent proof.
3. [ConeTransfer.lean](AWGN/ConeTransfer.lean) proves the likelihood formula for the output direction. [ConeMeasure.lean](AWGN/ConeMeasure.lean) constructs the finite measure with density $-g''$ and proves the endpoint identities. Fubini gives deterministic and random success from the same integral. Its specialization to a truncated interval yields (33), used again for the ray success identity. [CoverWindow.lean](AWGN/CoverWindow.lean) and [SlopeWindow.lean](AWGN/SlopeWindow.lean) control the central interval. [PositiveGain.lean](AWGN/PositiveGain.lean) integrates the bounds.
4. A [peak-power optimum](AWGN/BallOptimizer.lean) exists. [Reassigning one cone](AWGN/BallReplacement.lean) gives the per-message lower bound by retaining the old decisions off the cone. The [change of measure](AWGN/BallChange.lean) uses the second-moment bound $4/(nP)$ for the exceptional axial tail. The [truncated moments](AWGN/BallTruncated.lean) and [Cauchy–Schwarz](AWGN/BallCauchy.lean) contradict [stationarity](AWGN/BallStationary.lean) for a regular interior point. [BallCount.lean](AWGN/BallCount.lean) moves the remaining points to distinct unused positions on the sphere.
5. [FinalStep.lean](AWGN/FinalStep.lean) uses $\lceil e^{x_-}\rceil$ for achievability and $\lfloor e^{x_+}\rfloor+1$ for the converse, with $x_\pm=L_n-\gamma_{\mathrm E}\pm D b_n$. [Main.lean](AWGN/Main.lean) supplies every estimate required by this reduction.

## Geometry of decoding regions

[RayGeometry.lean](AWGN/RayGeometry.lean) describes the last angle along a semicircle at which the transmitted direction wins. The [law of the scaled cap area](AWGN/RayLaw.lean) averages over the message and a uniform tangent direction. [Ray.lean](AWGN/Ray.lean) and [RaySuccess.lean](AWGN/RaySuccess.lean) prove the three ray identities, including $H(t)=\mathbb{E}[\min(t,B_n)]$ and $\mathbb{E}[B_n]=1$.

* **Shape.** [Shape.lean](AWGN/Shape.lean) proves locally uniform convergence of coverage to $1-e^{-t}$ and convergence of the CDF of $B_n$ to the standard exponential CDF at every real argument. The argument uses the [weighted discrepancy](AWGN/ShapeError.lean) and a [fixed pair of midpoint secants](AWGN/ShapeSlope.lean) to show that every positive interval carries enough curvature.
* **Above capacity.** For $0<s<1$, $q=P(1-s)^2/(1-Ps/(1+P))$ and $\log M/n\to C(P)$, [Strong.lean](AWGN/Strong.lean) proves that the optimal fractional moment and the optimal success divided by $g_q(1)$ both tend to $\Gamma(1+s)$. Both optimizations require distinct directions. Success uses maximum likelihood decoding. [StrongProfiles.lean](AWGN/StrongProfiles.lean) integrates the optimal and random coverage profiles by dominated convergence. [TiltedRadius.lean](AWGN/TiltedRadius.lean) estimates the radial tilt by integration by parts, [StrongRatio.lean](AWGN/StrongRatio.lean) applies Cauchy’s mean value theorem to the logarithms of the slope and the area, then integrates the resulting derivative ratio, and [RayComparison.lean](AWGN/RayComparison.lean) makes the final comparison uniform over codes.

## Reproduce the checks

The project pins Lean 4.32.0 in [lean-toolchain](lean-toolchain) and Mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` in [lakefile.toml](lakefile.toml). Keep the committed [Lake manifest](lake-manifest.json) when reproducing the build. From a fresh checkout with Elan, Git and Bash available, run

```bash
lake exe cache get
bash check.sh
```

[check.sh](check.sh) checks the module inventory, builds with warnings treated as errors, runs the axiom audit and replays the project modules through Lean's kernel. [Audit.lean](Audit.lean) examines declarations by defining module, including private declarations. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also traces references in proof bodies to check selected steps of the covering theorem, the random-code lemma, the channel theorem and both corollaries. The expanded statements make the definitions and quantifiers easier to compare. The correspondence with the prose is reviewed separately.

The proof guide refers to `awgn.tex` with SHA-256 `c655eb37181e10b941f318181037b334b385ce898d083bd2714420570dfdf587`. The Lean project builds independently of the manuscript.
