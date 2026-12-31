import AWGN.Ray
import AWGN.ConeFunction
import AWGN.ConeSuccess

/-!
# Nearest-neighbor success as an average over Voronoi rays

Integrate the cone slope up to each ray endpoint. The curvature contributes
the truncated lengths `min t b`, and averaging them recovers the coverage
profile. The endpoint slope contributes once, since the mean ray length
in scaled area units is one.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real

namespace AWGN.Ray
open Cone

variable {n M : ℕ} [NeZero M] {P : ℝ}

/-- Decomposition of the cone success function into truncated linear functions. -/
theorem g_decomposition (hn : 2 ≤ n) (P : ℝ) {b : ℝ} (hb : b ∈ Icc (0:ℝ) M) :
    g n M P b = b * gPrime n M P M +
      ∫ t in Icc (0:ℝ) M, min t b ∂curvature n M P := by
  have h : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) b), x ∈ Icc (0:ℝ) M := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ⟨hx.1, hx.2.trans hb.2⟩
  have hh := integral_gPrime (M := M) hn P (J := fun x : ℝ => x) (f := fun _ => 1)
    measurable_id h (integrable_const _)
  simp only [one_mul] at hh
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc, sub_zero,
    max_eq_left hb.1] at hh
  rw [g, intervalIntegral.integral_of_le hb.1, ← integral_Icc_eq_integral_Ioc, hh]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have he : Iic t ∩ Icc (0:ℝ) b = Icc 0 (min t b) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  change (∫ _ in Iic t, (1 : ℝ) ∂volume.restrict (Icc (0:ℝ) b)) = _
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Iic,
    he, Real.volume_real_Icc, sub_zero, max_eq_left (le_min ht.1 hb.1)]

variable [NeZero n]

theorem integrable_id (v : Fin M → Direction n) : Integrable (fun b => b) (law v) := by
  refine Integrable.of_bound measurable_id'.aestronglyMeasurable (M:ℝ) ?_
  filter_upwards [ae_mem v] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private theorem integrable_truncated (hn : 2 ≤ n) (P : ℝ) (v : Fin M → Direction n) :
    Integrable (fun w : ℝ × ℝ => min w.2 w.1)
      ((law v).prod ((curvature n M P).restrict (Icc (0:ℝ) M))) := by
  haveI := isFiniteMeasure_curvature (M := M) hn P
  refine Integrable.of_bound (measurable_snd.min measurable_fst).aestronglyMeasurable
    (M:ℝ) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem v),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)] with w hw ht
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht.1 hw.1)]
  exact (min_le_right _ _).trans hw.2

theorem integrable_g (hn : 2 ≤ n) (P : ℝ) (v : Fin M → Direction n) :
    Integrable (g n M P) (law v) := by
  haveI := isFiniteMeasure_curvature (M := M) hn P
  have hi := (integrable_truncated hn P v).integral_prod_left
  refine (((integrable_id v).mul_const (gPrime n M P M)).add hi).congr ?_
  filter_upwards [ae_mem v] with b hb
  exact (g_decomposition hn P hb).symm

/-- Third identity in the ray representation. -/
theorem success_eq (hn : 2 ≤ n) (hP : 0 < P) (v : Fin M → Direction n)
    (hv : Function.Injective v) :
    1 - (Channel.nearestCode (fun i ↦ √(n * P) • (v i : Space n))).averageError =
      ∫ b, g n M P b ∂law v := by
  haveI := isFiniteMeasure_curvature (M := M) hn P
  have hi := integrable_truncated hn P v
  have he : g n M P =ᵐ[law v] (fun b => b * gPrime n M P M +
      ∫ t in Icc (0:ℝ) M, min t b ∂curvature n M P) :=
    (ae_mem v).mono (fun _ hb => g_decomposition hn P hb)
  rw [success_coverage hn hP v, integral_congr_ae he,
    integral_add ((integrable_id v).mul_const _) hi.integral_prod_left,
    integral_mul_const, mean_eq_one hn v hv, one_mul,
    integral_integral_swap (f := fun b t => min t b) hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact coverage_eq hn v hv ht.1

end AWGN.Ray
