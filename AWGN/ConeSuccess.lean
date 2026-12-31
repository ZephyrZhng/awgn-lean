import AWGN.Covered
import AWGN.ConeTransfer
import AWGN.ConeFubini

/-!
# Success probability and coverage by spherical caps

For a fixed code the best score determines the smallest cap area that
covers a random output direction. Integrating its distribution against
the curvature gives an exact success formula for nearest-neighbor decoding
and an upper bound for every equal-energy code, even with repeated inputs.
-/

noncomputable section
open MeasureTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Cone

variable {n M : ℕ} {P : ℝ} [NeZero M]

/-- Smallest cap area covering `u`, in units of the reciprocal code size. -/
def scaledArea (v : Fin M → Direction n) (u : Direction n) : ℝ :=
  (M : ℝ) * capArea n (maxScore v u)

theorem measurable_scaledArea (v : Fin M → Direction n) : Measurable (scaledArea v) :=
  measurable_const.mul ((capArea_antitone n).measurable.comp (continuous_maxScore v).measurable)

theorem scaledArea_mem (v : Fin M → Direction n) (u : Direction n) :
    scaledArea v u ∈ Icc (0 : ℝ) M :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (capArea_nonneg _ _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) (capArea_mem _ _).2⟩

theorem scaledArea_le_iff (v : Fin M → Direction n) (u : Direction n) (t : ℝ) :
    scaledArea v u ≤ t ↔ ∃ i, (M : ℝ) * capArea n ⟪(u : Space n), (v i : Space n)⟫ ≤ t := by
  let score := fun i ↦ ⟪(u : Space n), (v i : Space n)⟫
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty score
    have he : maxScore v u = score i := hi
    rw [scaledArea, he] at h
    exact ⟨i, h⟩
  · rintro ⟨i, hi⟩
    have he : score i ≤ maxScore v u := Finset.le_sup' score (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left (capArea_antitone n he) (Nat.cast_nonneg M)).trans hi

theorem gPrime_scaledArea (hn : 2 ≤ n) (P : ℝ) (v : Fin M → Direction n) (u : Direction n) :
    gPrime n M P (scaledArea v u) = weight n P (maxScore v u) / M := by
  rw [gPrime, scaledArea, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M : ℝ) ≠ 0),
    capQuantile_capArea hn (maxScore_mem_Icc v u)]

variable [NeZero n]

theorem weight_integral_eq_coverage (hn : 2 ≤ n) (P : ℝ) (v : Fin M → Direction n) :
    (∫ u, weight n P (maxScore v u) ∂uniform n) / M =
      gPrime n M P M + ∫ t in Icc (0 : ℝ) M, covered v t ∂curvature n M P := by
  have h := integral_gPrime (μ := uniform n) (M := M) (f := fun _ ↦ (1 : ℝ)) hn P
    (measurable_scaledArea v) (ae_of_all _ (scaledArea_mem v)) (integrable_const _)
  have hs (t : ℝ) : (∫ _u in {u | scaledArea v u ≤ t}, (1 : ℝ) ∂uniform n) = covered v t := by
    simp only [scaledArea_le_iff, covered, setIntegral_const, smul_eq_mul, mul_one]
  simp only [one_mul, gPrime_scaledArea hn, integral_div, hs, integral_const, probReal_univ,
    one_smul] at h
  exact h

/-- Exact average success for the nearest-neighbor decoder. -/
theorem success_coverage (hn : 2 ≤ n) (hP : 0 < P) (v : Fin M → Direction n) :
    1 - (Channel.nearestCode (fun i ↦ √(n * P) • (v i : Space n))).averageError =
      gPrime n M P M + ∫ t in Icc (0 : ℝ) M, covered v t ∂curvature n M P :=
  (nearest_success hP v).trans (weight_integral_eq_coverage hn P v)

/-- Upper bound for any deterministic decoder with equal-energy signaling. -/
theorem equal_success_coverage_le (hn : 2 ≤ n) (hP : 0 < P) (C : Channel.Code n M)
    (hC : C.meetsPower .equal P) :
    ∃ v : Fin M → Direction n,
      (∀ i, C.encode i = √(n * P) • (v i : Space n)) ∧
      1 - C.averageError ≤
        gPrime n M P M + ∫ t in Icc (0 : ℝ) M, covered v t ∂curvature n M P := by
  obtain ⟨v, hv, hle⟩ := equal_success_le hP C hC
  exact ⟨v, hv, hle.trans_eq (weight_integral_eq_coverage hn P v)⟩

end AWGN.Cone
