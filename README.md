# Fourth-order asymptotics for the AWGN channel

Lean 4 formalization of *Fourth-Order Asymptotics for the Additive White Gaussian Noise Channel*.

**The partial covering theorem is proved. The fourth-order channel expansion remains open.**
The [channel reduction](AWGN/Reduction.lean) identifies three remaining estimates and proves that together they imply the expansion for all four combinations of constraints.

## What Lean proves

| Result | Status and entry point |
| --- | --- |
| Gaussian comparison, including singular joint laws | Proved in [`Gaussian.comparison`](AWGN/Interpolation.lean) |
| Quantitative spherical covering bound and limiting optimal coverage | Proved in [`partialCoveringTheorem`](AWGN/CoveringTheorem.lean) |
| Existence of the largest feasible message count at every positive blocklength | Proved in [`Channel.isGreatest_optimum`](AWGN/Optimum.lean) |
| Measurable nearest-neighbor decoding and optimality for a fixed encoder | Proved in [`Channel.Code.nearest_averageError_le`](AWGN/Decoder.lean) |
| Random spherical competition and the exponential maximum | Exact identity in [`Competition.meanError_eq_exponentialMax`](AWGN/Competition.lean) and expectation equal to the harmonic number in [`ExponentialMax.mean`](AWGN/ExponentialMax.lean) |
| Exponential decay of the single-message variance on every fixed window | Proved in [`Channel.varianceEstimateOn`](AWGN/VarianceDecay.lean) |
| Mean error expansion and maximal-error achievability within $O(1/n)$ of the competitor mean | Conditional on the scalar CDF estimate in [`Competition.meanError_estimate`](AWGN/MeanEstimate.lean) and [`Channel.maximal_error_of_scalar`](AWGN/RandomCode.lean) |
| Fourth-order channel expansion | Stated in [`Channel.FourthOrderTheorem`](AWGN/Channel.lean). The [conditional proof](AWGN/Reduction.lean) has three explicit hypotheses |

All names in the table are under `AWGN`. The manuscript's two concluding corollaries have not been formalized.

## Spherical covering

For fixed $0<l<h<1$, arbitrary centers and heights $c_i\in[l,h]$, let $t=\sum_i p_n(c_i)$ be the total normalized area with multiplicity. The proved upper bound is

$$
\mu_n\Big(\bigcup_i \mathrm{Cap}(v_i,c_i)\Big)
\le 1-e^{-t}+A_{l,h}(t+t^2)\frac{\sqrt{\log n}}{n^{1/4}}.
$$

The constant and the dimension cutoff precede the choice of the number, positions and heights of the caps. For triangular arrays with $t\to t_0$, the attained maximum tends to $1-e^{-t_0}$. [PartialCovering.lean](AWGN/PartialCovering.lean) gives the precise quantifiers. [Audit.lean](Audit.lean) checks both conclusions again with the named propositions expanded.

The proof uses normalized polar surface measure on the Euclidean sphere. [CapRatio.lean](AWGN/CapRatio.lean) bounds changes in cap area by compressing and translating solid cones. [Invariant.lean](AWGN/Invariant.lean) proves rotation invariance, uniformity of the perturbed direction and independence from its length. [Normalization.lean](AWGN/Normalization.lean) bounds the resulting error relative to each cap's area. [Averaging.lean](AWGN/Averaging.lean) uses only the first moment of the conditional tail sum. For the matching lower bound, [Covering.lean](AWGN/Covering.lean) uses independent centers and proves attainment by upper semicontinuity.

## The remaining channel proof

For fixed $P>0$ and $0<\varepsilon<1$, the target is

$$
\log M^\star=nC(P)+\sqrt{nV(P)}\,\Phi^{-1}(\varepsilon)+\tfrac12\log n
+K(P,\varepsilon)-\gamma
+O\left(\frac{(\log n)^{3/2}}{n^{1/4}}\right).
$$

[Channel.lean](AWGN/Channel.lean) defines codes, Borel decoders, the Gaussian noise law, equal and peak per-codeword power, and average and maximal errors. It defines the centering constant and proves the inverse-CDF identities. [FinalStep.lean](AWGN/FinalStep.lean) handles integer message counts and passes from the two extremal criteria to all four.

The three inputs to [`Channel.fourthOrder_of_estimates`](AWGN/Reduction.lean) are the next proof obligations.

1. [`Scalar.StudentEstimate`](AWGN/Scalar.lean) gives the noncentral Student CDF expansion with uniform error $O((1+b^2)/n)$ on logarithmic windows.
2. [`Scalar.CapEstimate`](AWGN/Scalar.lean) gives the log-cap expansion at the corresponding thresholds with uniform error $O((1+b^2)/\sqrt n)$. The geometric cap ratios used for covering suffice for normalization, while this step needs the sharp scalar constants.
3. [`Channel.PeakEstimate`](AWGN/LocalBounds.lean) compares every peak-power code's average error with the random spherical competitor mean on a fixed window. This includes the work of the manuscript's equal-power comparison and ball lemmas. The passage from the proved covering theorem to this operational converse remains open.

In the ensemble modules, $m$ denotes the number of competitors, so the code has $m+1$ messages. A tie counts against the transmitted message in the competitor event. The actual decoder breaks ties by the least index. [SphericalCode.lean](AWGN/SphericalCode.lean) proves pointwise domination, and [Ensemble.lean](AWGN/Ensemble.lean) transports each message to a fixed transmitted pole.

### A shorter variance argument

[VarianceBound.lean](AWGN/VarianceBound.lean) retains the factor $(1-p)^{m-1}$ when bounding the difference of two success probabilities raised to the power $m$. Here $p$ is the probability that one competitor wins at the first noise sample. Averaging the two-sample intersection over the second noise gives at most $dp+\mu(B)$ if each competitor outside $B$ wins with noise probability at most $d$. Since $mp(1-p)^{m-1}\le1$, the variance is at most $d+m\mu(B)$.

Take $B$ to be a cap about the transmitted pole. [Rare.lean](AWGN/Rare.lean) gives $d=\exp(-nP(1-c)/4)$ for cap height $c$. [SmallCap.lean](AWGN/SmallCap.lean) allows the exponential decay rate of $\mu(B)$ to exceed any fixed codebook growth rate by choosing $c$ sufficiently close to one. This proves exponential variance decay without a separate concentration theorem for the angle between the two outputs.

## Reproduce the checks

The project pins Lean 4.32.0 in [lean-toolchain](lean-toolchain) and Mathlib revision `81a5d257c8e410db227a6665ed08f64fea08e997` in [lakefile.toml](lakefile.toml). Keep the committed [Lake manifest](lake-manifest.json) when reproducing the build. From a fresh checkout with Elan, Git and Bash available, run

```bash
lake exe cache get
bash check.sh
```

[check.sh](check.sh) checks the module inventory, builds with warnings treated as errors, runs the axiom audit and replays the project modules through Lean's kernel. [Audit.lean](Audit.lean) examines declarations by defining module, including private declarations. It rejects new axioms and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The audit checks the logical dependencies of each proved statement. Explicit mathematical hypotheses remain obligations even when that check passes.

The manuscript used for the statement comparison was `awgn.tex` with SHA-256 `928977f08a0ca343d20da31c9d6a2a55b71674a9e4b4e6b29c592d26f6569c8e`. The Lean project builds independently of the manuscript.
