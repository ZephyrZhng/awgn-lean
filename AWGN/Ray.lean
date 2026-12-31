import AWGN.RayLaw
import AWGN.RayIndependence
import AWGN.Covered

/-!
# Coverage as the mean truncated length of a Voronoi ray

A point lies in the chosen cap and Voronoi cell exactly when its scaled
area rank lies below both the cap budget and the endpoint of its ray.
The rank is conditionally uniform. Ties for nearest center are confined
to proper hyperplanes and have surface measure zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace

namespace AWGN.Ray

variable {n M : ℕ} {t : ℝ}

local notation "U" => volume.restrict (Icc (0 : ℝ) 1)

private def region (v : Fin M → Direction n) (t : ℝ) (i : Fin M) : Set (Direction n) :=
  {x | nearest v i x ∧ M * rank (v i) x ≤ t}

private theorem measurable_region (v : Fin M → Direction n) (t : ℝ) (i : Fin M) :
    MeasurableSet (region v t i) := by
  unfold region nearest
  simp only [setOf_and, setOf_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_le (measurable_const.mul (measurable_rank _)) measurable_const)

private theorem region_aeDisjoint (v : Fin M → Direction n) (hv : Function.Injective v)
    (t : ℝ) {i j : Fin M} (hij : i ≠ j) :
    AEDisjoint (uniform n) (region v t i) (region v t j) := by
  let a := (v i : Space n) - (v j : Space n)
  let S := LinearMap.ker (innerSL ℝ a).toLinearMap
  have ha : a ≠ 0 := sub_ne_zero.mpr (fun he => hij (hv (Subtype.ext he)))
  have hs : S ≠ ⊤ := by
    intro he
    have hm : a ∈ S := he.symm ▸ Submodule.mem_top
    have hz : ⟪a,a⟫ = 0 := LinearMap.mem_ker.mp hm
    exact ha (inner_self_eq_zero.mp hz)
  refine measure_mono_null ?_ (Tangent.uniform_subspace_null S hs)
  rintro x ⟨hi, hj⟩
  apply LinearMap.mem_ker.mpr
  change ⟪a, (x : Space n)⟫ = 0
  unfold a
  rw [real_inner_comm, inner_sub_right, sub_eq_zero]
  exact le_antisymm (hj.1 i) (hi.1 j)

variable [NeZero M]

private theorem union_region (v : Fin M → Direction n) (t : ℝ) :
    (⋃ i ∈ Finset.univ, region v t i) =
      {x : Direction n | ∃ i, M * capArea n ⟪(x : Space n), (v i : Space n)⟫ ≤ t} := by
  ext x
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_setOf_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hi.2⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => ⟪(x : Space n), (v i : Space n)⟫) Finset.univ_nonempty
    refine ⟨i, fun k => hi k (Finset.mem_univ _), ?_⟩
    exact (mul_le_mul_of_nonneg_left (capArea_antitone n (hi j (Finset.mem_univ _)))
      (Nat.cast_nonneg M)).trans hj

private theorem uniform_interval {a : ℝ} (ha : a ∈ Icc (0:ℝ) M) :
    (U).real {q : ℝ | M * q ≤ a} = a / M := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h := Cone.area_fraction_mem ha
  have he : {q : ℝ | M * q ≤ a} ∩ Icc (0:ℝ) 1 = Icc 0 (a / M) := by
    ext q
    simp only [mem_inter_iff, mem_Icc, mem_setOf_eq, ← le_div_iff₀' hM]
    exact ⟨fun hx => ⟨hx.2.1, hx.1⟩, fun hx => ⟨hx.2, hx.1, hx.2.trans h.2⟩⟩
  rw [measureReal_restrict_apply (measurableSet_le (by fun_prop) measurable_const), he,
    Real.volume_real_Icc, sub_zero, max_eq_left h.1]

variable [NeZero n]

private theorem region_measure (hn : 2 ≤ n) (v : Fin M → Direction n)
    (hv : Function.Injective v) (ht : 0 ≤ t) (i : Fin M) :
    (uniform n).real (region v t i) =
      (∫ x, min t (boundary v i (Tangent.normal (v i) x)) ∂uniform n) / M := by
  let S := {w : ℝ × Space n | M * w.1 ≤ min t (boundary v i w.2)}
  have hs : MeasurableSet S := measurableSet_le (measurable_const.mul measurable_fst)
    (measurable_const.min ((measurable_boundary v i).comp measurable_snd))
  let F := fun x : Direction n => (rank (v i) x, Tangent.normal (v i) x)
  have hf : Measurable F := (measurable_rank _).prodMk (measurable_normal _)
  have he : region v t i = F ⁻¹' S := by
    ext x
    simp only [region, mem_setOf_eq, nearest_rank hn v hv, mem_preimage, S, F, rank,
      le_min_iff, and_comm]
  have hm := measurable_normal (v i)
  haveI : IsProbabilityMeasure ((uniform n).map (Tangent.normal (v i))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  rw [he, ← map_measureReal_apply hf hs, map_rank_normal hn (v i), Measure.real,
    Measure.prod_apply_symm hs, ← integral_toReal
      (measurable_measure_prodMk_right hs).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)]
  rw [integral_map hm.aemeasurable
    (measurable_measure_prodMk_right hs).ennreal_toReal.aestronglyMeasurable, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have h := boundary_mem v i (Tangent.normal (v i) x)
  exact uniform_interval (show min t (boundary v i (Tangent.normal (v i) x)) ∈ Icc (0:ℝ) M
    from ⟨le_min ht h.1, (min_le_right _ _).trans h.2⟩)

/-- The formula holds throughout the half-line, including the constant
extension of the covered fraction beyond the total mass `M`. -/
theorem coverage_eq (hn : 2 ≤ n) (v : Fin M → Direction n) (hv : Function.Injective v)
    {t : ℝ} (ht : 0 ≤ t) : Cone.covered v t = ∫ b, min t b ∂law v := by
  rw [Cone.covered, ← union_region, integral_min v ht]
  have hd : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).Pairwise
      (Function.onFun (AEDisjoint (uniform n)) (region v t)) :=
    fun _ _ _ _ hij => region_aeDisjoint v hv t hij
  rw [measureReal_biUnion_finset₀ hd
    (fun i _ => (measurable_region v t i).nullMeasurableSet), Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => region_measure hn v hv ht i)

/-- The terminal area rank has unit mean, independently of the code. -/
theorem mean_eq_one (hn : 2 ≤ n) (v : Fin M → Direction n) (hv : Function.Injective v) :
    (∫ b, b ∂law v) = 1 := by
  have hs : {x : Direction n | ∃ i, M * capArea n ⟪(x : Space n), (v i : Space n)⟫ ≤ (M:ℝ)}
      = univ := by
    refine eq_univ_of_forall fun x => ⟨0, ?_⟩
    exact mul_le_of_le_one_right (Nat.cast_nonneg M) (capArea_mem _ _).2
  have h := coverage_eq hn v hv (Nat.cast_nonneg M)
  rw [Cone.covered, hs, probReal_univ] at h
  refine Eq.trans (integral_congr_ae ?_) h.symm
  filter_upwards [ae_mem v] with b hb
  exact (min_eq_right hb.2).symm

end AWGN.Ray
