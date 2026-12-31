import AWGN.CapDecay
import AWGN.Covering
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Partial covering at bounded total area

`tendsto_expected_missed` is unconditional. `CoveringUpper` names the outstanding
quantitative converse, with uniformity in the number, heights and placement of
caps. Its consequence for optimal coverage is proved here by squeezing between
the random construction and the proposed upper bound.
-/

noncomputable section

open Filter MeasureTheory Set Topology

namespace AWGN

/-- The average fraction left uncovered by independent uniform centers. -/
def meanMissed (n : ℕ) {m : ℕ} (c : Fin m → ℝ) : ℝ :=
  ∫ v : Fin m → Direction n, 1 - coverage c v ∂Measure.pi (fun _ : Fin m => uniform n)

/-- Nonasymptotic error in the mean uncovered fraction, uniform in the number
of caps. This also allows heights arbitrarily close to one. -/
theorem meanMissed_error (n : ℕ) [NeZero n] {m : ℕ} (c : Fin m → ℝ)
    {l : ℝ} (hl : 0 < l) (hc : ∀ i, l ≤ c i) :
    Real.exp (-total n c) - meanMissed n c ∈
      Icc 0 (total n c / (2 * (n : ℝ) * l ^ 2)) := by
  rw [meanMissed, expected_missed]
  exact cap_prod_error n c hl hc

/-- The random construction has the sharp limiting profile even for unequal
heights. No upper hypothesis on the growth of the row lengths is needed. -/
theorem tendsto_expected_missed {m : ℕ → ℕ} {c : (n : ℕ) → Fin (m n) → ℝ}
    {t l : ℝ} (hl : 0 < l) (hc : ∀ᶠ n in atTop, ∀ i, l ≤ c n i)
    (ht : Tendsto (fun n => total n (c n)) atTop (𝓝 t)) :
    Tendsto (fun n => meanMissed n (c n)) atTop (𝓝 (Real.exp (-t))) := by
  have h := tendsto_prod_one_sub (p := fun n i => capArea n (c n i))
    (hc.mono fun n hn i => ⟨capArea_nonneg n _, capArea_antitone n (hn i)⟩)
    (tendsto_capArea hl) ht
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  letI : NeZero n := ⟨hn.ne'⟩
  exact (expected_missed n (c n)).symm

/-- The scale √(log n) / n^(1/4) in the geometric converse. -/
def coverRate (n : ℕ) : ℝ := (Real.log n) ^ (1/2 : ℝ) / (n : ℝ) ^ (1/4 : ℝ)

theorem tendsto_coverRate : Tendsto coverRate atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop (1/2) (show (0 : ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

/-- Open quantitative estimate of the partial covering theorem. Both the
constant and the dimension cutoff precede the universal quantifier on `m`. -/
def CoveringUpper : Prop :=
  ∀ l h : ℝ, 0 < l → l < h → h < 1 →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → ∀ (v : Fin m → Direction n) (c : Fin m → ℝ),
        (∀ i, c i ∈ Icc l h) →
        coverage c v ≤ 1 - Real.exp (-total n c) +
          A * (total n c + total n c ^ 2) * coverRate n

/-- Limit of the *attained maximum*, with a triangular array of heights. -/
def CoveringLimit : Prop :=
  ∀ l h : ℝ, 0 < l → l < h → h < 1 →
    ∀ (m : ℕ → ℕ) (c : (n : ℕ) → Fin (m n) → ℝ) (t : ℝ),
      (∀ᶠ n in atTop, 0 < m n ∧ ∀ i, c n i ∈ Icc l h) →
      Tendsto (fun n => total n (c n)) atTop (𝓝 t) →
      Tendsto (fun n => optimalCoverage n (c n)) atTop (𝓝 (1 - Real.exp (-t)))

/-- Both conclusions of the manuscript's covering theorem. -/
def PartialCoveringTheorem : Prop := CoveringUpper ∧ CoveringLimit

theorem coveringLimit_of_upper (hu : CoveringUpper) : CoveringLimit := by
  intro l h hl hlh hh m c t hc ht
  obtain ⟨A, _, hA⟩ := hu l h hl hlh hh
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub ht.neg.rexp
  have herr : Tendsto (fun n => A * (total n (c n) + total n (c n) ^ 2) * coverRate n)
      atTop (𝓝 0) := by
    simpa using ((ht.add (ht.pow 2)).const_mul A).mul tendsto_coverRate
  have hhigh := hlow.add herr
  rw [add_zero] at hhigh
  refine hlow.squeeze' hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    exact profile_le_optimal n (c n)
  · filter_upwards [eventually_gt_atTop 0, hc, hA] with n hn hcn hAn
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨v, hv⟩ := exists_optimal_coverage n (c n)
    exact hv ▸ hAn (m n) hcn.1 v (c n) hcn.2

theorem partialCovering_iff_upper : PartialCoveringTheorem ↔ CoveringUpper :=
  ⟨And.left, fun hu => ⟨hu, coveringLimit_of_upper hu⟩⟩

end AWGN
