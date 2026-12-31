import AWGN.Interpolation
import AWGN.Normalization
import AWGN.Scale
import AWGN.Transfer

/-!
# Partial covering of the sphere by caps

The normalized tangent step has exactly the uniform law. Replacing its norm
by a deterministic threshold costs a relative error per cap. We transfer the
bounds to the unnormalized step, apply Gaussian comparison and integrate.
All constants are chosen before the number, heights and locations of the caps.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real symmDiff

namespace AWGN

open Tangent

/-- The quantitative converse in the partial covering theorem. -/
theorem coveringUpper : CoveringUpper := by
  intro l h hl hlh hh
  obtain ⟨B, hB, hparam⟩ := exists_scale hl hlh hh
  let H := (1+h)/2
  have hH : H < 1 := by unfold H; linarith
  have hhH : h ≤ H := by unfold H; linarith
  let K := 32 * Real.exp 1 / (1-H)
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hH)
  refine ⟨2*K+B+2*B*(1+K), by positivity, ?_⟩
  filter_upwards [hparam] with n hn
  obtain ⟨a, δ, hs⟩ := hn
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hs.hn
  letI : NeZero n := ⟨hn'.ne'⟩
  intro m _ v c hc
  let b := fun i => c i * √(1 + (a/n)^2 * ((n:ℝ)-1))
  have hη : 0 ≤ coverRate n := by rw [← hs.hrate]; positivity
  have hη' : coverRate n ≤ 1 := by linarith [hs.hsmall]
  have herr (i : Fin m) : (trials n).real
      (((fun x => direction x.1 (a/n) x.2) ⁻¹' cap (v i) (c i)) ∆ hit (a/n) (v i) (b i)) ≤
      K * coverRate n * capArea n (c i) := by
    rw [← hs.hrate]
    exact normalization_bound (v i) hs.ha hH
      ⟨hl.le.trans (hc i).1, (hc i).2.trans hhH⟩ (hs.hb _ (hc i)).2
      (hs.hrate.trans_le hs.hsmall)
  obtain ⟨hmean, hmiss⟩ := transfer v c b (a/n) (K * coverRate n) herr
  have ht : 0 ≤ total n c := Finset.sum_nonneg fun _ _ => capArea_nonneg _ _
  exact combine_errors ht hK.le hB.le hη hη' hs.hα hs.hβ hs.hq
    (perturb_bound Gaussian.comparison v c b hs.hn hl hs.hnl hs.ha hs.hu hs.hd hs.hd'
      (mul_nonneg hK.le hη) (fun i => (hc i).1) (fun i => (hs.hb _ (hc i)).1) hmean hmiss)

/-- The attained optimal coverage tends to `1 - exp (-t)` for bounded total
area converging to `t`, including unequal cap heights in a compact interval. -/
theorem coveringLimit : CoveringLimit := coveringLimit_of_upper coveringUpper

/-- Both conclusions of the manuscript's theorem on spherical partial covering. -/
theorem partialCoveringTheorem : PartialCoveringTheorem := ⟨coveringUpper, coveringLimit⟩

end AWGN
