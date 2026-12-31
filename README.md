# Precise Four-Term Asymptotic Expansion of the Additive White Gaussian Noise Channel Capacity

This repository contains the Lean 4 proofs of both theorems and both corollaries in Yihan Zhang’s paper on the additive white Gaussian noise (AWGN) channel.

Fix a signal-to-noise ratio $P>0$ and an error probability $0<\varepsilon<1$. As the blocklength grows, the logarithm of Shannon’s cone-packing bound exceeds the logarithm of the largest feasible code size by $\gamma_{\mathrm E}+o(1)$ nats, where $\gamma_{\mathrm E}$ is the Euler–Mascheroni constant. The proof uses a geometric result on how much of a sphere a family of caps can cover.

* [The channel theorem](AWGN/Main.lean) gives the expansion under all four combinations of power constraint and error criterion.
* [The covering theorem](AWGN/CoveringTheorem.lean) bounds the covered fraction uniformly over all choices of the cap centers.
* [The two corollaries](#geometry-of-decoding-regions) concern near-optimal codes and decoding above capacity.

See the [proof guide](#proof-guide) for the correspondence with the paper or [reproduce the checks](#reproduce-the-checks) from a fresh checkout.

## Channel theorem

Let $z=\Phi^{-1}(\varepsilon)$. The largest feasible size $M^\star$ exists and satisfies

$$
\log M^\star = n C(P) + \sqrt{n V(P)}\,z + \tfrac12\log n + K(P,\varepsilon) - \gamma_{\mathrm E} + O\!\left(\frac{(\log n)^{3/2}}{n^{1/4}}\right).
$$

Here $C(P)=\tfrac12\log(1+P)$ and $V(P)=P(P+2)/(2(1+P)^2)$. All logarithms are natural. Under the equal power constraint every codeword has squared norm $nP$. Under the maximal power constraint every squared norm is at most $nP$. Each constraint can be paired with either average or maximal probability of error.

[Channel.lean](AWGN/Channel.lean) defines the AWGN experiment, decoder, feasible sizes and exact constant $K(P,\varepsilon)$, implemented as `coneConstant P z`. [Audit.lean](Audit.lean) checks the formula again with the centering, constant and remainder written out explicitly.

The [gap theorems](AWGN/Paper.lean) state the main consequence directly. For every constraint pair,

$$
\log M_{\rm cone}-\log M^\star \longrightarrow \gamma_{\mathrm E},
\qquad
\log M^\star-\log M_{\rm rc} \longrightarrow 0.
$$

Here $M_{\rm cone}$ is the reciprocal normalized solid angle at the target success probability, and $M_{\rm rc}$ is the largest message count meeting the expected average error target under independent uniform spherical coding.

## Proof guide

The numbers refer to the manuscript identified at the end of this page. All Lean names are relative to `AWGN`. The code uses `Channel.coneCenter` for $L_n$, `Channel.center` for $L_n-\gamma_{\mathrm E}$, `Scalar.slope` for $\lambda_n$ and `Channel.remainder` for $(\log n)^{3/2}/n^{1/4}$. A code with $M$ messages has $m=M-1$ competitors for each transmitted message.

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
| (33) and a consequence of (34) · Truncation, cone bound and curvature | [`Ray.g_decomposition`](AWGN/RaySuccess.lean), [`Cone.shannon_bound`](AWGN/ConeBound.lean), [`Cone.optimum_le_coneSize`](AWGN/ConeSizeBound.lean), [`Cone.slope_window`](AWGN/SlopeWindow.lean) |
| (35) · Minimum average error at equal power | [`Ball.equal_minimum_estimate`](AWGN/EqualWindow.lean) |
| Lemma 7, (36)–(41) · Interior count and transfer to equal power | [`Ball.ball` and `Ball.peak_to_equal`](AWGN/Ball.lean), [`Ball.minimum_gap`](AWGN/MinimumError.lean) |
| Existence of the largest feasible message count | [`Channel.isGreatest_optimum`](AWGN/Optimum.lean) |
| (42) · Three ray identities | [`Ray.coverage_eq` and `Ray.mean_eq_one`](AWGN/Ray.lean), [`Ray.success_eq`](AWGN/RaySuccess.lean) |
| Corollary 8, (43) · Shape of near-optimal codes | [`Shape.weighted_error`](AWGN/ShapeError.lean), [`Shape.curvature_pos`](AWGN/ShapeSlope.lean), [`Shape.shape_of_code`](AWGN/Shape.lean) |
| Corollary 9, (44)–(46) · Optimal moments and normalized success above capacity | [`Strong.strong`](AWGN/Strong.lean), [`Strong.ratio_power`](AWGN/StrongRatio.lean), [`Strong.logSlope_uniform`](AWGN/StrongSlope.lean) |

### Code conventions

The decoding region of a message is its inverse image under the decoding function. The base model permits repeated words and empty cells. The comparison identity uses the nearest decoder with least-index tie breaking. For any other Borel decoder, the same integral bounds the gain from above.

[DistinctCodes.lean](AWGN/DistinctCodes.lean) proves the same expansion with an injective encoder and a surjective decoder. The [strict error margin](AWGN/StrictError.lean) lets us [perturb the codewords](AWGN/Distinct.lean) on the sphere while preserving the decoder. [BallDistinct.lean](AWGN/BallDistinct.lean) also proves that every optimal peak-power code in the relevant window eventually has distinct codewords and nonempty cells.

## Spherical covering

Let $\mu_n$ be uniform probability measure on the unit sphere in $\mathbb{R}^n$. A cap with center $v$ and height $c$ consists of the points $u$ with $\langle u,v\rangle\ge c$. Write $p_n(c)$ for its normalized area. For fixed $0<l<h<1$, choose any $M\ge 1$ centers $v_1,\ldots,v_M$ and heights $c_1,\ldots,c_M\in[l,h]$. With $t=\sum_{i=1}^M p_n(c_i)$, the theorem gives

$$
\mu_n\Big(\bigcup_{i=1}^M \mathrm{Cap}(v_i,c_i)\Big)
\le 1-e^{-t}+A_{l,h}(t+t^2)\frac{\sqrt{\log n}}{n^{1/4}}.
$$

The constant and the minimum dimension depend only on $l$ and $h$. For a sequence of prescribed cap heights with $t\to t_0$, the attained maximum tends to $1-e^{-t_0}$. [PartialCovering.lean](AWGN/PartialCovering.lean) gives the precise quantifiers. [Audit.lean](Audit.lean) checks both conclusions again with the named propositions expanded.

The Gaussian comparison proof differentiates a product of conditional Gaussian CDFs. [Regression](AWGN/Regression.lean) reduces integration by parts to a single standard Gaussian coordinate. [CapDensity.lean](AWGN/CapDensity.lean) derives the cap density by conditioning on the transverse Gaussian radius. [CapGamma.lean](AWGN/CapGamma.lean) identifies the exact gamma ratio, including dimension two.

The covering proof uses normalized polar surface measure on the Euclidean sphere. [CapLogRatio.lean](AWGN/CapLogRatio.lean) controls changes in area through the logarithmic derivatives of the cap area and density. [CapRatio.lean](AWGN/CapRatio.lean) retains an independent geometric argument by compression and translation. [Invariant.lean](AWGN/Invariant.lean) proves rotation invariance, uniformity of the perturbed direction and independence from its length. [Normalization.lean](AWGN/Normalization.lean) bounds the resulting error relative to each cap's area. [Averaging.lean](AWGN/Averaging.lean) uses only the first moment of the conditional tail sum. For the matching lower bound, [Covering.lean](AWGN/Covering.lean) uses independent centers and proves attainment by upper semicontinuity.

## Channel argument

1. [CapAsymptotics.lean](AWGN/CapAsymptotics.lean) proves the cap integration-by-parts estimate and controls its normalizing constant with Gaussian radial moments. [ChiInterpolation.lean](AWGN/ChiInterpolation.lean) interpolates between the centered transverse energy and a standard Gaussian. Two [Student CDF](AWGN/StudentEstimate.lean) values bracket the angular CDF using the [cap expansion](AWGN/CapExpansion.lean). The [global error bound](AWGN/MeanEstimate.lean) then allows averaging over a random threshold.
2. [Competition.lean](AWGN/Competition.lean) represents the mean using the maximum of $m$ independent exponentials, where $m+1$ is the number of messages. Its [harmonic-number formula](AWGN/ExponentialMax.lean) produces the Euler–Mascheroni constant. The competitor event counts ties as losses and bounds the error of the [measurable nearest decoder](AWGN/Decoder.lean). [Ties.lean](AWGN/Ties.lean) proves that ties have probability zero for distinct directions and that the spherical ensemble has distinct directions almost surely. [EnsembleMoments.lean](AWGN/EnsembleMoments.lean) identifies the mean and variance of the actual decoder’s error probability.

   Given the transmitted word and the first noise sample, let $S$ be the cap of directions for which a competitor beats or ties the transmitted word. The [variance proof](AWGN/VarianceBound.lean) retains the factor $(1-\mu_n(S))^{m-1}$ when bounding the difference of two powers. The product $m\mu_n(S)(1-\mu_n(S))^{m-1}$ is the conditional probability that exactly one competitor falls in $S$. Bounding this probability by one and using the [pairwise Gaussian tail](AWGN/Rare.lean) gives, for $\sqrt{P/(1+P)}<c<1$,

   $$
   \operatorname{Var}(e_i)\le e^{-nP(1-c)/4}+m\,p_n(c).
   $$

   The [cap rate](AWGN/CapRate.lean) exceeds capacity at $c$, so both terms decay exponentially in the fixed window. [Expurgation](AWGN/RandomCode.lean) returns the enlarged code to size $M$. The earlier [two-output concentration argument](AWGN/ManuscriptVariance.lean) remains available as an independent proof.
3. [ConeTransfer.lean](AWGN/ConeTransfer.lean) proves the likelihood formula for the output direction. [ConeMeasure.lean](AWGN/ConeMeasure.lean) constructs the finite measure with density $-g''$ and proves the endpoint identities. Fubini gives deterministic and random success from the same integral. Its specialization to a truncated interval yields (33), used again for the ray success identity. [CoverWindow.lean](AWGN/CoverWindow.lean) and [SlopeWindow.lean](AWGN/SlopeWindow.lean) control the central interval. In particular, on $1/n\le t\le\log n$ the formalization uses the consequence $t\int_t^M(-g''(u))\,du\le 6\lambda_n$ of (34). [PositiveGain.lean](AWGN/PositiveGain.lean) integrates the bounds.
4. A [peak-power optimum](AWGN/BallOptimizer.lean) exists. [Reassigning one cone](AWGN/BallReplacement.lean) gives the per-message lower bound by retaining the old decisions off the cone. The [change of measure](AWGN/BallChange.lean) uses the second-moment bound $4/(nP)$ for the exceptional axial tail. The [truncated moments](AWGN/BallTruncated.lean) and [Cauchy–Schwarz](AWGN/BallCauchy.lean) contradict [stationarity](AWGN/BallStationary.lean) for a regular interior point. [BallCount.lean](AWGN/BallCount.lean) moves the remaining points to distinct unused positions on the sphere.
5. [FinalStep.lean](AWGN/FinalStep.lean) uses the two message counts $M_-$ and $M_+$ in the proof of Theorem 1. For achievability it rounds $\exp(L_n-\gamma_{\mathrm E}-D(\log n)^{3/2}/n^{1/4})$ up to the nearest integer. For the converse it takes the smallest integer strictly above $\exp(L_n-\gamma_{\mathrm E}+D(\log n)^{3/2}/n^{1/4})$. [Main.lean](AWGN/Main.lean) supplies every estimate required by this reduction.

## Geometry of decoding regions

Choose a codeword uniformly at random and follow a great semicircle from its direction in a uniformly chosen tangent direction. Let $\alpha$ be the [last angle](AWGN/RayGeometry.lean) along this semicircle that still lies in the codeword’s spherical Voronoi region. Write $B_n=M p_n(\cos\alpha)$ for the [scaled cap area](AWGN/RayLaw.lean).

For $0\le t\le M$, let $H(t)$ be the fraction covered by caps of normalized area $t/M$ centered at the codeword directions. [Ray.lean](AWGN/Ray.lean) and [RaySuccess.lean](AWGN/RaySuccess.lean) prove the three identities in (42), including $H(t)=\mathbb{E}[\min(t,B_n)]$ and $\mathbb{E}[B_n]=1$.

### Shape of near-optimal codes

Consider equal-power codes with distinct codewords, average error at most $\varepsilon$ and $\log M=L_n-\gamma_{\mathrm E}+o(1)$. The decoder meeting the error target can be any Borel decoder. The conclusion concerns the spherical Voronoi regions determined by the codewords.

[Shape.lean](AWGN/Shape.lean) proves locally uniform convergence of coverage to $1-e^{-t}$ and convergence in distribution of $B_n$ to a standard exponential random variable. On each fixed interval $[u,v]$ with $0<u<v$, [two secant slopes](AWGN/ShapeSlope.lean) give a positive lower bound on $\lambda_n^{-1}\int_u^v(-g''(t))\,dt$ for large $n$. The [weighted discrepancy estimate](AWGN/ShapeError.lean) then forces the coverage profiles to agree in the limit.

### Decoding above capacity

For $0<s<1$, $q=P(1-s)^2/(1-Ps/(1+P))$ and $\log M/n\to C(P)$, [Strong.lean](AWGN/Strong.lean) proves that the supremum of $\mathbb{E}[B_n^s]$ and the supremum of the probability of correct decoding divided by $g_q(1)$ both tend to $\Gamma(1+s)$. Here $g_q(1)$ is the probability that the output at power $q$ falls in a circular cone of normalized solid angle $1/M$ about the transmitted codeword. Both suprema are over $M$ distinct directions with maximum likelihood decoding.

[StrongProfiles.lean](AWGN/StrongProfiles.lean) integrates the optimal and random coverage profiles by dominated convergence. [TiltedRadius.lean](AWGN/TiltedRadius.lean) estimates the radial tilt by integration by parts. [StrongRatio.lean](AWGN/StrongRatio.lean) applies Cauchy’s mean value theorem to the logarithms of the slope and the area, then integrates the resulting derivative ratio. [RayComparison.lean](AWGN/RayComparison.lean) makes the final comparison uniform over codes.

## Reproduce the checks

The project pins Lean 4.32.0 in [lean-toolchain](lean-toolchain) and Mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` in [lakefile.toml](lakefile.toml). Keep the committed [Lake manifest](lake-manifest.json) when reproducing the build. From the root of a fresh checkout, with Elan, Git, Bash and network access for the initial downloads, run

```bash
lake exe cache get
bash check.sh
```

[check.sh](check.sh) checks the module inventory, builds with warnings treated as errors, runs the axiom audit and replays the project modules through Lean's kernel. [Audit.lean](Audit.lean) examines declarations by defining module, including private declarations. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also traces references in proof bodies to check selected steps of the covering theorem, the random-code lemma, the channel theorem and both corollaries. The expanded statements make the definitions and quantifiers easier to compare. The correspondence with the prose is reviewed separately.

To inspect the four statements, save the following as `Inspect.lean` in the project root and run `lake env lean Inspect.lean`.

```lean
import AWGN

#check AWGN.Channel.fourthOrderTheorem
#check AWGN.partialCoveringTheorem
#check AWGN.Shape.shape_of_code
#check AWGN.Strong.strong
```

## Manuscript version

The manuscript is maintained separately. The proof guide refers to `awgn.tex` with SHA-256 `1385ab5dd8b5c8b616350630ac2f4e1ee4763ace5a7ff4cc7dd66c78e4c61ef2`. The Lean project builds independently of the manuscript.
