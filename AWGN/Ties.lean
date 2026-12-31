import AWGN.SphericalCode
import AWGN.CapDensity

/-!
# Absence of score ties in the spherical ensemble

Distinct code directions give different scores except on a Gaussian-null
affine hyperplane. Independent uniform directions are pairwise distinct
almost surely in dimension at least two. Thus the competitor statistic
agrees with the conditional error for deterministic nearest decoding
on a single full-measure set of codebooks, for every message.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace

namespace AWGN.Competition
variable {n m : ℕ} {P : ℝ}

/-- A nonconstant Gaussian projection assigns zero probability to a
prescribed value. This includes all translated perpendicular bisectors. -/
theorem score_ne_ae (x : Space n) {u v : Direction n} (huv : u ≠ v) :
    ∀ᵐ z ∂stdGaussian (Space n), ⟪x + z, (u : Space n)⟫ ≠ ⟪x + z, (v : Space n)⟫ := by
  let w := (u : Space n) - (v : Space n)
  have hw : w ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (Subtype.ext h))
  have hvar : (‖w‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hz : ∀ᵐ t ∂(stdGaussian (Space n)).map (innerSL ℝ w), t ≠ -⟪w, x⟫ := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, innerSL_apply_norm]
    rw [ae_iff]
    simp only [not_not]
    exact gaussianReal_absolutelyContinuous _ hvar (measure_singleton _)
  filter_upwards [ae_of_ae_map (innerSL ℝ w).continuous.measurable.aemeasurable hz] with z h
  intro he
  apply h
  change ⟪w, z⟫ = -⟪w, x⟫
  rw [eq_neg_iff_add_eq_zero, ← inner_add_right, real_inner_comm, add_comm z]
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr he)

variable [NeZero n]

/-- On every fixed injective codebook, a nearest-neighbor tie involving
the sent message has probability zero. -/
theorem sphericalCode_error_eq (hP : 0 < P) (i : Fin (m + 1))
    (v : Fin (m + 1) → Direction n) (hv : Function.Injective v) :
    (sphericalCode P v).error i = scoreError P i v := by
  apply le_antisymm (sphericalCode_error_le hP i v)
  let x := fun j ↦ √(n * P) • (v j : Space n)
  have he : ∀ᵐ z ∂stdGaussian (Space n), ∀ j : Fin m,
      ⟪x i + z, (v i : Space n)⟫ ≠ ⟪x i + z, (v (i.succAbove j) : Space n)⟫ :=
    ae_all_iff.mpr fun j ↦ score_ne_ae _ (hv.ne (Fin.succAbove_ne i j).symm)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [he] with z hz
  rintro ⟨j, hj⟩ hcorrect
  change Channel.nearest x (x i + z) = i at hcorrect
  have h := Channel.nearest_le x (x i + z) (i.succAbove j)
  rw [hcorrect] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  let y := x i + z
  change ‖y - x i‖ ^ 2 ≤ ‖y - x (i.succAbove j)‖ ^ 2 at hsq
  simp only [x, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_direction] at hsq
  apply hz j
  refine le_antisymm hj ?_
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hP))
  change √(n * P) * ⟪y, _⟫ ≤ √(n * P) * ⟪y, _⟫
  linarith only [hsq]

/-- The product law for the spherical ensemble is supported on tuples
with pairwise distinct entries. -/
theorem injective_ae (hn : 2 ≤ n) (m : ℕ) :
    ∀ᵐ v ∂Measure.pi (fun _ : Fin (m+1) ↦ uniform n), Function.Injective v := by
  have hnull (u : Direction n) : uniform n {u} = 0 := by
    have hsub : ({u} : Set (Direction n)) ⊆ cap u 1 := by
      apply singleton_subset_iff.mpr
      change (1 : ℝ) ≤ ⟪(u : Space n), (u : Space n)⟫
      rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
    exact measure_mono_null hsub ((measureReal_eq_zero_iff).mp
      ((cap_real_eq u 1).trans (capArea_one hn)))
  have hpair (i : Fin (m+1)) (j : Fin m) :
      ∀ᵐ v ∂Measure.pi (fun _ : Fin (m+1) ↦ uniform n), v i ≠ v (i.succAbove j) := by
    let E : Set (Direction n × (Fin m → Direction n)) := {p | p.1 = p.2 j}
    have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst
      ((measurable_pi_apply j).comp measurable_snd)
    let ν := Measure.pi (fun _ : Fin m ↦ uniform n)
    have hzero : ((uniform n).prod ν) E = 0 := by
      rw [Measure.prod_apply_symm hE]
      change (∫⁻ v, uniform n {v j} ∂ν) = 0
      simp [hnull]
    have hs := measurePreserving_piFinSuccAbove (fun _ ↦ uniform n) i
    rw [← hs.map_eq, Measure.map_apply hs.measurable hE] at hzero
    rw [ae_iff]
    simp only [not_not]
    exact hzero
  have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hpair i)
  filter_upwards [hall] with v hv
  intro i j he
  by_contra hne
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
  exact hv i k he

theorem sphericalCode_error_eq_ae (hn : 2 ≤ n) (hP : 0 < P) (i : Fin (m + 1)) :
    (fun v ↦ (sphericalCode P v).error i) =ᵐ[Measure.pi (fun _ : Fin (m+1) ↦ uniform n)]
      scoreError P i :=
  (injective_ae hn m).mono fun v hv ↦ sphericalCode_error_eq hP i v hv

end AWGN.Competition
