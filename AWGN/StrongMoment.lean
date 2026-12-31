import AWGN.Ray
import AWGN.StrongKernel
import AWGN.Ties

/-!
# Fractional moments of the ray variable

Fubini expresses each moment through coverage. A second application of
Fubini allows averaging over independent directions, with injectivity
holding on a full-measure set.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace
namespace AWGN.Strong
open Cone
variable {n M : ℕ} {s t : ℝ}

def moment [NeZero M] (v : Fin M → Direction n) (s : ℝ) := ∫ b, b^s ∂Ray.law v

def transform (s : ℝ) (f : ℝ → ℝ) := ∫ t in Ioi (0:ℝ), f t * kernel s t

abbrev ensemble (n M : ℕ) := Measure.pi (fun _ : Fin M => uniform n)

theorem joint_covered (hn : 2 ≤ n) (M : ℕ) :
    Measurable (fun p : (Fin M → Direction n) × ℝ => covered p.1 p.2) := by
  haveI : NeZero n := ⟨by omega⟩
  let A := {p : ((Fin M → Direction n) × ℝ) × Direction n |
    ∃ i, M * capArea n ⟪(p.2 : Space n), (p.1.1 i : Space n)⟫ ≤ p.1.2}
  have h : MeasurableSet A := by
    unfold A
    rw [setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    have hc := continuous_capArea hn
    apply measurableSet_le <;> fun_prop
  exact (measurable_measure_prodMk_left h).ennreal_toReal

variable [NeZero n] [NeZero M]

theorem injective_ensemble (hn : 2 ≤ n) (M : ℕ) [NeZero M] :
    ∀ᵐ v ∂ensemble n M, Function.Injective v := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact Competition.injective_ae hn m

theorem moment_eq (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1)
    (v : Fin M → Direction n) (hv : Function.Injective v) :
    moment v s = transform s (covered v) := by
  let F (b t : ℝ) := min t b * kernel s t
  have hi : Integrable (Function.uncurry F)
      ((Ray.law v).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have hm : Measurable (Function.uncurry F) :=
      (measurable_snd.min measurable_fst).mul ((measurable_kernel s).comp measurable_snd)
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [Ray.ae_mem v] with b hb
      exact integrable_kernel_min hs hb.1
    apply (integrable_const ((M:ℝ)^s)).mono'
    · exact (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    filter_upwards [Ray.ae_mem v] with b hb
    dsimp only [Function.uncurry]
    have he : (∫ t in Ioi (0:ℝ), ‖F b t‖) = b^s := by
      rw [← kernel_min hs hb.1]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.norm_of_nonneg (mul_nonneg (le_min (mem_Ioi.mp ht).le hb.1)
        (kernel_nonneg hs (mem_Ioi.mp ht).le))
    rw [he, Real.norm_of_nonneg (Real.rpow_nonneg hb.1 _)]
    exact Real.rpow_le_rpow hb.1 hb.2 hs.1.le
  refine Eq.trans ?_ ((integral_integral_swap (f := F) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [Ray.ae_mem v] with b hb
    exact (kernel_min hs hb.1).symm
  unfold transform
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  dsimp only [F]
  rw [integral_mul_const, Ray.coverage_eq hn v hv (mem_Ioi.mp ht).le]

theorem covered_le_min (hn : 2 ≤ n) (v : Fin M → Direction n) (ht : 0 ≤ t) :
    covered v t ≤ min t 1 := by
  refine le_min ?_ measureReal_le_one
  by_cases h : t ≤ M
  · exact covered_le hn v ⟨ht,h⟩
  exact (show covered v t ≤ 1 from measureReal_le_one).trans
    (le_trans (by exact_mod_cast NeZero.pos M : (1:ℝ) ≤ M) (le_of_not_ge h))

theorem integrable_covered_kernel (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1)
    (v : Fin M → Direction n) :
    IntegrableOn (fun t => covered v t * kernel s t) (Ioi (0:ℝ)) := by
  apply (integrable_kernel_min hs zero_le_one).mono'
    (((measurable_covered v).mul (measurable_kernel s)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hk := kernel_nonneg hs (mem_Ioi.mp ht).le
  rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (show 0 ≤ covered v t from measureReal_nonneg) hk)]
  exact mul_le_mul_of_nonneg_right (covered_le_min hn v (mem_Ioi.mp ht).le) hk

theorem expected_covered (hn : 2 ≤ n) (M : ℕ) [NeZero M] (ht : 0 ≤ t) :
    (∫ v, covered v t ∂ensemble n M) = if t ≤ M then baseline M t else 1 := by
  have hi : Integrable (fun v => covered v t) (ensemble n M) :=
    (integrable_const (1:ℝ)).mono'
      (((joint_covered hn M).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall fun v => by
        rw [Real.norm_of_nonneg (show 0 ≤ covered v t from measureReal_nonneg)]
        exact measureReal_le_one)
  split
  next ht' =>
    have ht₀ : t ∈ Icc (0:ℝ) M := ⟨ht,ht'⟩
    have h := expected_missed (m := M) n (fun _ => capQuantile n (t/M))
    simp only [← covered_eq hn _ ht₀, capArea_capQuantile hn (area_fraction_mem ht₀),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h
    unfold baseline; linarith only [h]
  next ht' =>
    have he (v : Fin M → Direction n) : covered v t = 1 := by
      have h : {u : Direction n | ∃ i, M * capArea n ⟪(u : Space n), (v i : Space n)⟫ ≤ t} =
          univ := by
        ext u
        refine iff_of_true ⟨0,?_⟩ (mem_univ _)
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (capArea_mem _ _).2).trans
          (le_of_not_ge ht')
      rw [covered, h, probReal_univ]
    simp [he]

private theorem ensemble_integrable (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1) :
    Integrable (fun p : (Fin M → Direction n) × ℝ => covered p.1 p.2 * kernel s p.2)
      ((ensemble n M).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hi : Integrable (fun t => min t 1 * kernel s t) (volume.restrict (Ioi (0:ℝ))) :=
    integrable_kernel_min hs zero_le_one
  have hm := (joint_covered hn M).mul ((measurable_kernel s).comp measurable_snd)
  apply (hi.comp_snd (ensemble n M)).mono' hm.aestronglyMeasurable
  have ht : ∀ᵐ p ∂(ensemble n M).prod (volume.restrict (Ioi (0:ℝ))), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ht] with p hp
  have hk := kernel_nonneg hs hp.le
  change ‖covered p.1 p.2 * kernel s p.2‖ ≤ min p.2 1 * kernel s p.2
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ covered p.1 p.2 from measureReal_nonneg) hk)]
  exact mul_le_mul_of_nonneg_right (covered_le_min hn p.1 hp.le) hk

theorem ensemble_moment_integrable (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1) :
    Integrable (fun v => moment v s) (ensemble n M) := by
  apply (ensemble_integrable (M := M) hn hs).integral_prod_left.congr
  filter_upwards [injective_ensemble hn M] with v hv
  exact (moment_eq hn hs v hv).symm

theorem ensemble_moment (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1) (M : ℕ) [NeZero M] :
    (∫ v, moment v s ∂ensemble n M) =
      transform s (fun t => if t ≤ M then baseline M t else 1) := by
  have hi := ensemble_integrable (M := M) hn hs
  refine Eq.trans ?_ ((integral_integral_swap
    (f := fun v t => covered v t * kernel s t) hi).trans ?_)
  · apply integral_congr_ae
    filter_upwards [injective_ensemble hn M] with v hv
    exact moment_eq hn hs v hv
  unfold transform
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [integral_mul_const, expected_covered hn M (mem_Ioi.mp ht).le]

end AWGN.Strong
