import AWGN.ConeTransfer
import AWGN.CapQuantile

/-!
# Independence of a cap area rank and a tangent direction

Reflect the distinguished axis to the pole. A standard Gaussian then splits
into an axial scalar, a transverse radius and a transverse direction. The
area rank depends only on the first two and is uniform on the unit interval.
The last variable is uniform on the transverse sphere, including in ambient
dimension two where that sphere consists of two points.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Real RealInnerProductSpace

namespace AWGN.Ray

open Tangent

variable {n d : ℕ}

local notation "γ" => gaussianReal 0 1
local notation "γ[" d "]" => stdGaussian (Space d)
local notation "ρ[" d "]" => Measure.prod γ γ[d]
local notation "U" => volume.restrict (Icc (0 : ℝ) 1)

/-- The projection of isotropic noise, normalized in the tangent space. -/
def tangent (p : Direction n) (z : Space n) : Space n :=
  ‖proj p z‖⁻¹ • proj p z

theorem measurable_tangent (p : Direction n) : Measurable (tangent p) := by
  unfold tangent proj
  fun_prop

theorem measurable_normal (p : Direction n) : Measurable (normal p) :=
  (measurable_tangent p).comp measurable_subtype_coe

def rank (p : Direction n) (x : Direction n) :=
  capArea n ⟪(x : Space n), (p : Space n)⟫

theorem measurable_rank (p : Direction n) : Measurable (rank p) :=
  (capArea_antitone n).measurable.comp (continuous_subtype_val.inner continuous_const).measurable

private theorem normal_radialProjection [NeZero n] (p : Direction n)
    {z : Space n} (hz : z ≠ 0) : normal p (radialProjection z) = tangent p z := by
  have h : proj p (radialProjection z) = ‖z‖⁻¹ • proj p z := by
    rw [proj, radialProjection_eq hz, real_inner_smul_right, proj, smul_sub, mul_smul]
  rw [normal, h, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_inv_rev, inv_inv, mul_smul,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
  rfl

theorem map_tangent [NeZero n] (p : Direction n) :
    (γ[n]).map (tangent p) = (uniform n).map (normal p) := by
  rw [← map_radialProjection_stdGaussian, Measure.map_map (measurable_normal p)
    (measurable_radialProjection n)]
  apply Measure.map_congr
  filter_upwards [gaussian_ne_zero_ae n] with z hz
  exact (normal_radialProjection p hz).symm

private theorem join_zero (x : ℝ) (z : Space d) :
    proj (axis 0) (joinAxial (x, z)) = joinAxial (0, z) := by
  have h : ⟪(((axis 0 : Direction (d+1)) : Space (d+1))), joinAxial (x, z)⟫ = x := by
    rw [real_inner_comm]
    simp [axis, EuclideanSpace.inner_single_right, joinAxial_zero]
  rw [proj, h]
  ext i
  cases i using Fin.succAboveCases 0 with
  | x => simp [joinAxial_zero, axis]
  | p j => simp [joinAxial, axis]

private theorem join_scale (r : ℝ) (z : Space d) :
    joinAxial (0, r • z) = r • joinAxial (0, z) := by
  ext i
  cases i using Fin.succAboveCases 0 with
  | x => simp [joinAxial_zero]
  | p j => simp [joinAxial]

private theorem tangent_join [NeZero d]
    (e : Space (d+1) ≃ₗᵢ[ℝ] Space (d+1)) (x : ℝ) {z : Space d} (hz : z ≠ 0) :
    tangent (rotate e (axis 0)) (e (joinAxial (x, z))) =
      e (joinAxial (0, (radialProjection z : Space d))) := by
  have he : ‖joinAxial (0, z)‖ = ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (joinAxial (0, z))), joinAxial_norm_sq,
      zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq (norm_nonneg _)]
  rw [tangent, proj_rotate, join_zero, e.norm_map, he, radialProjection_eq hz,
    join_scale, map_smul]

private theorem split_preserving (d : ℕ) [NeZero d] :
    MeasurePreserving (fun x : ℝ × Space d => ((x.1, ‖x.2‖), radialProjection x.2))
      ρ[d] (((γ).prod ((γ[d]).map norm)).prod (uniform d)) := by
  have ht : MeasurePreserving (fun z : Space d => (‖z‖, radialProjection z)) γ[d]
      (((γ[d]).map norm).prod (uniform d)) := by
    refine ⟨measurable_norm.prodMk (measurable_radialProjection d), ?_⟩
    rw [← Measure.prod_swap, ← Cone.map_radialProjection_norm,
      Measure.map_map measurable_swap ((measurable_radialProjection d).prodMk measurable_norm)]
    rfl
  haveI : IsProbabilityMeasure ((γ[d]).map norm) :=
    Measure.isProbabilityMeasure_map measurable_norm.aemeasurable
  exact (measurePreserving_prodAssoc γ ((γ[d]).map norm) (uniform d)).symm.comp
    ((MeasurePreserving.id γ).prod ht)

private theorem map_coordinates [NeZero d] (p : Direction (d+1)) :
    ∃ (μ : Measure ℝ) (ν : Measure (Space (d+1))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (uniform (d+1)).map (fun x => (rank p x, normal p x)) = μ.prod ν := by
  let q : Direction (d+1) := axis 0
  let e := (ℝ ∙ ((q : Space (d+1)) - (p : Space (d+1))))ᗮ.reflection
  have he : e q = (p : Space (d+1)) :=
    Submodule.reflection_sub ((norm_direction q).trans (norm_direction p).symm)
  have he' : rotate e (axis 0) = p := Subtype.ext he
  let F := fun x : ℝ × ℝ => capArea (d+1) (x.1 / √(x.1 ^ 2 + x.2 ^ 2))
  let G := fun u : Direction d => e (joinAxial (0, (u : Space d)))
  have hf : Measurable F := by
    apply (capArea_antitone _).measurable.comp
    fun_prop
  have hg : Measurable G := e.continuous.measurable.comp
    ((joinAxial_preserving d).measurable.comp (measurable_const.prodMk measurable_subtype_coe))
  let T := fun x : ℝ × Space d => radialProjection (e (joinAxial x))
  have hp : MeasurePreserving T ρ[d] (uniform (d+1)) := by
    have h₁ : MeasurePreserving e γ[d+1] γ[d+1] := ⟨e.continuous.measurable, stdGaussian_map e⟩
    have h₂ : MeasurePreserving radialProjection γ[d+1] (uniform (d+1)) :=
      ⟨measurable_radialProjection _, map_radialProjection_stdGaussian _⟩
    exact h₂.comp (h₁.comp (joinAxial_preserving d))
  haveI : IsProbabilityMeasure ((γ[d]).map norm) :=
    Measure.isProbabilityMeasure_map measurable_norm.aemeasurable
  refine ⟨(((γ).prod ((γ[d]).map norm)).map F), (uniform d).map G,
    Measure.isProbabilityMeasure_map hf.aemeasurable,
    Measure.isProbabilityMeasure_map hg.aemeasurable, ?_⟩
  have hm := split_preserving d
  rw [Measure.map_prod_map _ _ hf hg, ← hm.map_eq,
    Measure.map_map (hf.prodMap hg) hm.measurable, ← hp.map_eq,
    Measure.map_map ((measurable_rank p).prodMk (measurable_normal p)) hp.measurable]
  apply Measure.map_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (gaussian_ne_zero_ae d)] with x hx
  obtain ⟨t,z⟩ := x
  change z ≠ 0 at hx
  have hs : 0 < ‖joinAxial (t,z)‖^2 := by
    rw [joinAxial_norm_sq]
    have hz := norm_pos_iff.mpr hx
    positivity
  have hz : e (joinAxial (t,z)) ≠ 0 := by
    rw [← norm_ne_zero_iff, e.norm_map]
    exact fun h => by simp [h] at hs
  change (rank p (radialProjection (e (joinAxial (t,z)))),
    normal p (radialProjection (e (joinAxial (t,z))))) = (F (t, ‖z‖), G (radialProjection z))
  apply Prod.ext
  · have hi : ⟪joinAxial (t,z), (q : Space (d+1))⟫ = t := by
      simp [q, axis, EuclideanSpace.inner_single_right, joinAxial_zero]
    dsimp only [rank, F]
    rw [radialProjection_eq hz, real_inner_smul_left, ← he, e.inner_map_map, e.norm_map, hi,
      ← joinAxial_norm_sq, Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]
  · dsimp only
    rw [normal_radialProjection p hz, ← he', tangent_join e t hx]

/-- The area rank is uniform and independent of the direction of the ray. -/
theorem map_rank_normal (hn : 2 ≤ n) (p : Direction n) :
    (uniform n).map (fun x => (rank p x, normal p x)) =
      (U).prod ((uniform n).map (normal p)) := by
  cases n with
  | zero => omega
  | succ d =>
    haveI : NeZero d := ⟨by omega⟩
    obtain ⟨μ, ν, hμ, hν, he⟩ := map_coordinates p
    have hm := (measurable_rank p).prodMk (measurable_normal p)
    have h₁ := congrArg (Measure.map Prod.fst) he
    have h₂ := congrArg (Measure.map Prod.snd) he
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod, measure_univ, one_smul] at h₁
    rw [Measure.map_map measurable_snd hm, Measure.map_snd_prod, measure_univ, one_smul] at h₂
    rw [he, ← h₁, ← h₂, ← map_capArea_inner hn p]
    rfl

end AWGN.Ray
