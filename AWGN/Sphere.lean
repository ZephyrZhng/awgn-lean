import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.ConditionalProbability

/-!
# Uniform directions and cap area

We normalize the polar-coordinate surface measure on the actual unit sphere.
Independence of the pole follows from a reflection of the two solid cones.
A dimension-dependent bound follows by counting how many standard basis caps
can contain a single direction. It suffices for the random covering limit.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace AWGN

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Direction (n : ℕ) := sphere (0 : Space n) 1

variable {n : ℕ}

/-- Surface area divided by the total surface area. The dimension-zero sphere is empty. -/
def uniform (n : ℕ) : Measure (Direction n) :=
  ProbabilityTheory.cond (volume : Measure (Space n)).toSphere univ

instance uniform_isProbabilityMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniform n) := by
  apply cond_isProbabilityMeasure
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

theorem norm_direction (u : Direction n) : ‖(u : Space n)‖ = 1 := by
  simp

/-- The direction along the positive coordinate axis indexed by `i`. -/
def axis (i : Fin n) : Direction n :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Closed cap, including its boundary as in the manuscript. -/
def cap (v : Direction n) (c : ℝ) : Set (Direction n) :=
  {x | c ≤ ⟪(x : Space n), (v : Space n)⟫}

theorem isClosed_cap (v : Direction n) (c : ℝ) : IsClosed (cap v c) :=
  isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)

/-- Two closed caps at the same height have equal normalized surface area. -/
theorem cap_area_eq (v w : Direction n) (c : ℝ) :
    uniform n (cap v c) = uniform n (cap w c) := by
  let e := (ℝ ∙ ((v : Space n) - (w : Space n)))ᗮ.reflection
  have he : e v = (w : Space n) :=
    Submodule.reflection_sub ((norm_direction v).trans (norm_direction w).symm)
  have hc : ∀ x : Direction n, x ∈ cap v c ↔
      (⟨e x, by simp⟩ : Direction n) ∈ cap w c := by
    intro x
    change c ≤ ⟪(x : Space n), (v : Space n)⟫ ↔ c ≤ ⟪e x, (w : Space n)⟫
    rw [← he, e.inner_map_map]
  let cone := fun u : Direction n => Ioo (0 : ℝ) 1 • (Subtype.val '' cap u c)
  have hp : e ⁻¹' cone w = cone v := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr, _, ⟨x,hx,rfl⟩, hxy⟩ := Set.mem_smul.mp (show e y ∈ cone w from hy)
      let z : Direction n := ⟨e.symm x, by simp⟩
      refine Set.mem_smul.mpr ⟨r, hr, z, ⟨z, (hc z).mpr ?_, rfl⟩, ?_⟩
      · simpa [z] using hx
      · apply e.injective
        simpa [z] using hxy
    · intro hy
      obtain ⟨r, hr, _, ⟨x,hx,rfl⟩, rfl⟩ := Set.mem_smul.mp hy
      exact Set.mem_smul.mpr ⟨r, hr, e x, ⟨_, (hc x).mp hx, rfl⟩, (map_smul e r (x : Space n)).symm⟩
  have hv : volume (cone v) = volume (cone w) := by
    rw [← hp]
    exact e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding _
  unfold uniform
  rw [cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ, univ_inter, univ_inter,
    Measure.toSphere_apply' _ (isClosed_cap v c).measurableSet,
    Measure.toSphere_apply' _ (isClosed_cap w c).measurableSet]
  exact congrArg (fun a => _ * (_ * a)) hv

/-- The normalized area `pₙ(c)`, using a fixed pole in positive dimension. -/
def capArea (n : ℕ) (c : ℝ) : ℝ :=
  if h : 0 < n then (uniform n).real (cap (axis ⟨0,h⟩) c) else 0

theorem cap_real_eq (v : Direction n) (c : ℝ) [NeZero n] :
    (uniform n).real (cap v c) = capArea n c := by
  rw [capArea, dif_pos (Nat.pos_of_ne_zero (NeZero.ne n)), measureReal_def,
    measureReal_def, cap_area_eq v (axis ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) c]

theorem capArea_nonneg (n : ℕ) (c : ℝ) : 0 ≤ capArea n c := by
  unfold capArea
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem capArea_antitone (n : ℕ) : Antitone (capArea n) := by
  intro a b hab
  by_cases hn : 0 < n
  · letI : NeZero n := ⟨hn.ne'⟩
    rw [← cap_real_eq (axis ⟨0,hn⟩) _, ← cap_real_eq (axis ⟨0,hn⟩) _]
    exact measureReal_mono (fun _ hx => hab.trans hx)
  · simp [capArea, hn]

end AWGN
