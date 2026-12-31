import AWGN.ConeMean
import AWGN.ConeSuccess
import AWGN.SlopeWindow
import AWGN.PositiveGain
import AWGN.LocalBounds

/-!
# Comparing equal-power codes to random spherical coding

The exact identity uses nearest-neighbor decoding. For any measurable
decoder the optimality of nearest-neighbor decoding gives the converse
inequality. The implicit constant is uniform in all sizes and encoders
in the prescribed window.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real
namespace AWGN.Cone
open Channel Scalar

variable {n M : ℕ} [NeZero n] {P ε : ℝ}

theorem integrable_covered (v : Fin M → Direction n) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (covered v) μ :=
  (integrable_const (1:ℝ)).mono' (measurable_covered v).aestronglyMeasurable
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ covered v _ from measureReal_nonneg)]
      exact measureReal_le_one)

theorem integrable_baseline (M : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IntegrableOn (baseline M) (Icc 0 M) μ :=
  (show Continuous (baseline M) by unfold baseline; fun_prop).integrableOn_Icc

theorem comparison_identity (hn : 2 ≤ n) (hP : 0 < P) {m : ℕ}
    (v : Fin (m+1) → Direction n) :
    Competition.meanError n m P -
      (nearestCode (fun i => √(n*P) • (v i : Space n))).averageError =
        ∫ t in Icc (0:ℝ) (m+1 : ℕ), covered v t - baseline (m+1) t ∂curvature n (m+1) P := by
  haveI := isFiniteMeasure_curvature (M := m+1) hn P
  rw [integral_sub (integrable_covered v _) (integrable_baseline _ _)]
  linarith only [success_coverage hn hP v, mean_coverage hn hP m]

theorem coverRate_mul_log {n : ℕ} (hl : 1 ≤ Real.log n) :
    coverRate n * Real.log n = remainder n := by
  rw [coverRate, remainder, div_mul_eq_mul_div, show (3/2:ℝ) = 1/2+1 by norm_num,
    Real.rpow_add (by linarith : 0 < Real.log n), Real.rpow_one]

/-- Bound on the positive part in the comparison lemma. -/
theorem comparison_positive (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D → ∀ v : Fin M → Direction n,
        (∫ t in Icc (0:ℝ) M, max (covered v t - baseline M t) 0 ∂curvature n M P) ≤
          A * slope n P ε * remainder n := by
  obtain ⟨A,hA,ha⟩ := gap_middle hP ε D
  have hc := coefficient_pos hP ε
  have hp := alpha_pos hP
  refine ⟨2/(coefficient P ε/alpha P) + 36*A, by positivity, ?_⟩
  filter_upwards [ha, slope_window hP hε D, window_size hP ε D, eventually_log_ge 1,
    eventually_ge_atTop 2] with n hg hs hw hl hn
  intro _ M _ hd v
  haveI := isFiniteMeasure_curvature (M := M) hn P
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 ≤ coverRate n := by unfold coverRate; have := Real.log_natCast_nonneg n; positivity
  have h := positive_gain (ν := curvature n M P) (f := fun t => covered v t - baseline M t)
    hl (mul_nonneg (by norm_num) (slope_nonneg hP ε n)) (mul_nonneg hA.le hr)
    (hw M (NeZero.pos M) hd) (hs M hd) (curvature_moment hn hP)
    ((measurable_covered v).sub (measurable_baseline M)) (fun _ => gap_small hn v)
    (fun _ => gap_large v) (hg M hd v)
  apply h.trans
  have h₂ := slope_remainder hP ε (zero_lt_one.trans_le hn₁)
    (sqrt_remainder hn₁ hl).1 2 (by norm_num)
  rw [← coverRate_mul_log hl] at h₂ ⊢
  linarith only [h₂]

/-- No equal-power code improves over the spherical-code mean by more
than the stated remainder, even with an arbitrary measurable decoder. -/
theorem equal_converse (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m : ℕ,
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      ∀ C : Code n (m+1), C.meetsPower .equal P →
        Competition.meanError n m P - A * slope n P ε * remainder n ≤ C.averageError := by
  obtain ⟨A,hA,ha⟩ := comparison_positive hP hε D
  refine ⟨A,hA,?_⟩
  filter_upwards [ha, eventually_ge_atTop 2] with n h hn
  intro _ m hw C hC
  haveI := isFiniteMeasure_curvature (M := m+1) hn P
  obtain ⟨v,_,hv⟩ := equal_success_coverage_le hn hP C hC
  have hp := h (m+1) (by rwa [Nat.cast_succ]) v
  let μ := (curvature n (m+1) P).restrict (Icc (0:ℝ) (m+1:ℕ))
  have hc : Integrable (covered v) μ := integrable_covered v _
  have hb : Integrable (baseline (m+1)) μ := integrable_baseline _ _
  have hi : Integrable (fun t => covered v t - baseline (m+1) t) μ := hc.sub hb
  have he := (integral_mono hi hi.pos_part (fun _ => le_max_left _ _)).trans hp
  rw [integral_sub hc hb] at he
  unfold μ at he
  linarith only [hv, mean_coverage hn hP m, he]

end AWGN.Cone
