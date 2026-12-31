import AWGN.ConeComparison

/-!
# Weighted deviation of near-optimal coverage

For a code with error at most the prescribed level, the signed integral
of its excess coverage is bounded below by the random-coding expansion.
Together with the upper bound on the positive part, this controls the
absolute deviation on the whole area interval.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Real Topology

namespace AWGN.Shape
open Channel Cone Scalar
variable {P ε : ℝ}

/-- Achieving the error target with this encoder. By optimality of the
nearest decoder this includes every successful Borel decoder. -/
def achieves {n M : ℕ} [NeZero M] (P ε : ℝ) (v : Fin M → Direction n) : Prop :=
  (nearestCode (fun i ↦ √(n * P) • (v i : Space n))).averageError ≤ ε

theorem achieves_of_code {n M : ℕ} [NeZero M] {v : Fin M → Direction n}
    (C : Code n M) (hv : ∀ i, C.encode i = √(n * P) • (v i : Space n))
    (he : C.averageError ≤ ε) : achieves P ε v := by
  rw [achieves, ← funext hv]
  exact C.nearest_averageError_le.trans he

theorem window {n M : ℕ} (hw : |Real.log M - center n P ε| ≤ 1) :
    |Real.log M - coneCenter n P ε| ≤ 2 := by
  unfold Channel.center at hw
  rw [abs_le] at hw ⊢
  constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,
    Real.eulerMascheroniConstant_lt_two_thirds]

theorem integrable_gap {n M : ℕ} [NeZero n] [NeZero M] (hn : 2 ≤ n) (P : ℝ)
    (v : Fin M → Direction n) :
    IntegrableOn (fun t ↦ covered v t - baseline M t) (Icc (0 : ℝ) M) (curvature n M P) := by
  haveI := isFiniteMeasure_curvature (M := M) hn P
  exact (integrable_covered v _).sub (integrable_baseline M _)

private theorem abs_integral {n M : ℕ} [NeZero n] [NeZero M] (hn : 2 ≤ n) (P : ℝ)
    (v : Fin M → Direction n) :
    (∫ t in Icc (0 : ℝ) M, |covered v t - baseline M t| ∂curvature n M P) =
      2 * (∫ t in Icc (0 : ℝ) M, max (covered v t - baseline M t) 0 ∂curvature n M P)
        - (∫ t in Icc (0 : ℝ) M, covered v t - baseline M t ∂curvature n M P) := by
  have hi := integrable_gap hn P v
  rw [← integral_const_mul, ← integral_sub (hi.pos_part.const_mul _) hi]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rcases le_total (covered v t - baseline M t) 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

/-- Explicit version of the weighted L¹ estimate. The bound is uniform in
the directions, including repeated ones. -/
theorem weighted_error (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - center n P ε| ≤ 1 → ∀ v : Fin M → Direction n, achieves P ε v →
      (∫ t in Icc (0 : ℝ) M, |covered v t - baseline M t| ∂curvature n M P) ≤
        (A * remainder n + |Real.log M - center n P ε|) * slope n P ε := by
  obtain ⟨A,hA,hmean⟩ := Competition.meanError_estimate hP hε (scalarEstimate hP hε) 2
  obtain ⟨B,hB,hpos⟩ := comparison_positive hP hε 2
  have hp := div_pos (coefficient_pos hP ε) (alpha_pos hP)
  refine ⟨2*B + A / (coefficient P ε / alpha P), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_ge 2, hmean, hpos,
    window_size hP ε 2] with n hn hl hm hu hs
  intro _ M _ hw v hv
  have hwin := window hw
  have hM : 2 ≤ M := by exact_mod_cast hl.trans (hs M (NeZero.pos M) hwin)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have hq := abs_integral hn P v
  rw [← comparison_identity hn hP v] at hq
  rw [hq]
  have h₁ := hu _ hwin v
  have h₂ := (abs_le.mp (hm m (by omega) (by rwa [Nat.cast_succ] at hwin))).1
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h₃ := slope_remainder hP ε (zero_lt_one.trans_le hn₁)
    (sqrt_remainder hn₁ (by linarith)).1 A hA
  have h₄ := mul_le_mul_of_nonneg_left
    (neg_le_abs (Real.log ((m : ℝ) + 1) - center n P ε)) (slope_nonneg hP ε n)
  unfold achieves at hv
  rw [Nat.cast_succ] at h₁ ⊢
  linarith only [h₁, h₂, h₃, h₄, hv]

/-- On a positive interval carrying at least a fixed multiple of the
slope as curvature mass, small weighted discrepancy ensures a point
where the coverage and baseline are close. -/
theorem exists_close {n M : ℕ} [NeZero n] [NeZero M] {u w b η : ℝ}
    (hn : 2 ≤ n) (v : Fin M → Direction n) (hu : 0 ≤ u) (hw : w ≤ M)
    (hη : 0 < η) (hb : b ≤ (curvature n M P).real (Icc u w))
    (hl : (∫ t in Icc (0 : ℝ) M, |covered v t - baseline M t| ∂curvature n M P) < b * η) :
    ∃ t ∈ Icc u w, |covered v t - baseline M t| < η := by
  by_contra! h
  let μ := (curvature n M P).restrict (Icc (0 : ℝ) M)
  have he : μ.real (Icc u w) = (curvature n M P).real (Icc u w) := by
    rw [measureReal_def, show μ = _ from rfl, Measure.restrict_apply measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc hu hw)]
    rfl
  apply hl.not_ge
  calc
    _ ≤ μ.real (Icc u w) * η := mul_le_mul_of_nonneg_right (he.symm ▸ hb) hη.le
    _ = ∫ t, (Icc u w).indicator (fun _ ↦ η) t ∂μ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun t ↦
        indicator_nonneg (fun _ _ ↦ hη.le) t) (integrable_gap hn P v).abs
        (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ Icc u w
      · simpa only [indicator_of_mem ht] using h t ht
      · simp only [indicator_of_notMem ht, abs_nonneg]

end AWGN.Shape
