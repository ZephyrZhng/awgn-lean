import AWGN.Sphere
import AWGN.RandomCover
import AWGN.Maximum
import AWGN.Products

/-!
# The spherical covering problem in finite dimension

The optimizer exists for every finite list of heights. Independent uniform
centers give an exact product for the mean missed area, hence a deterministic
lower bound. None of the arguments here require equal heights.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace AWGN

variable {n m : ℕ}

/-- Area counted with multiplicity. -/
def total (n : ℕ) (c : Fin m → ℝ) : ℝ := ∑ i, capArea n (c i)

/-- The fraction of the sphere covered by at least one cap. -/
def coverage (c : Fin m → ℝ) (v : Fin m → Direction n) : ℝ :=
  (uniform n).real (⋃ i, cap (v i) (c i))

/-- Value of the covering problem. The supremum is attained in positive dimension. -/
def optimalCoverage (n : ℕ) (c : Fin m → ℝ) : ℝ :=
  sSup (range (coverage (n := n) c))

variable [NeZero n]

theorem coverage_le_one (c : Fin m → ℝ) (v : Fin m → Direction n) :
    coverage c v ≤ 1 := measureReal_le_one

theorem coverage_le_optimal (c : Fin m → ℝ) (v : Fin m → Direction n) :
    coverage c v ≤ optimalCoverage n c :=
  le_csSup ⟨1, by rintro _ ⟨w, rfl⟩; exact coverage_le_one c w⟩ (mem_range_self v)

/-- Compactness and upper semicontinuity suffice even at cap boundaries. -/
theorem exists_optimal_coverage (n : ℕ) [NeZero n] (c : Fin m → ℝ) :
    ∃ v : Fin m → Direction n, coverage c v = optimalCoverage n c := by
  letI : Nonempty (Direction n) := ⟨axis 0⟩
  let V := Fin m → Direction n
  let s : Set (V × Direction n) := {z | z.2 ∈ ⋃ i, cap (z.1 i) (c i)}
  have hs : IsClosed s := by
    have heq : s = ⋃ i, {z : V × Direction n |
        c i ≤ ⟪(z.2 : Space n), (z.1 i : Space n)⟫} := by
      ext z
      simp only [s, mem_setOf_eq, mem_iUnion, cap]
    rw [heq]
    apply isClosed_iUnion_of_finite
    intro i
    exact isClosed_le continuous_const
      (continuous_snd.subtype_val.inner ((continuous_apply i).comp continuous_fst).subtype_val)
  obtain ⟨v,hv⟩ := exists_max_measure_section (uniform n) hs
  refine ⟨v, le_antisymm (coverage_le_optimal c v) ?_⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨w, rfl⟩
  exact hv w

omit [NeZero n] in
private theorem cap_incidence_measurable (c : ℝ) :
    MeasurableSet {z : Direction n × Direction n | z.2 ∈ cap z.1 c} := by
  change MeasurableSet {z : Direction n × Direction n | c ≤ ⟪(z.2 : Space n), (z.1 : Space n)⟫}
  apply IsClosed.measurableSet
  exact isClosed_le continuous_const
    (continuous_snd.subtype_val.inner continuous_fst.subtype_val)

private theorem center_mass (c : ℝ) (x : Direction n) :
    (uniform n).real {v | x ∈ cap v c} = capArea n c := by
  rw [← cap_real_eq x]
  congr 1
  ext v
  change c ≤ ⟪(x : Space n), (v : Space n)⟫ ↔ c ≤ ⟪(v : Space n), (x : Space n)⟫
  rw [real_inner_comm]

theorem missed_eq_one_sub (c : Fin m → ℝ) (v : Fin m → Direction n) :
    (uniform n).real {x | ∀ i, x ∉ cap (v i) (c i)} = 1 - coverage c v := by
  rw [show {x | ∀ i, x ∉ cap (v i) (c i)} = (⋃ i, cap (v i) (c i))ᶜ by ext; simp]
  exact probReal_compl_eq_one_sub (MeasurableSet.iUnion fun i =>
    (isClosed_cap (v i) (c i)).measurableSet)

/-- Exact expectation in the independent uniform experiment. -/
theorem expected_missed (n : ℕ) [NeZero n] (c : Fin m → ℝ) :
    (∫ v : Fin m → Direction n, 1 - coverage c v
      ∂Measure.pi (fun _ : Fin m => uniform n)) = ∏ i, (1 - capArea n (c i)) := by
  simp_rw [← missed_eq_one_sub]
  exact expected_uncovered_eq_prod (uniform n) (fun i v x => x ∈ cap v (c i))
    (fun i => capArea n (c i)) (fun i => cap_incidence_measurable (c i))
    (fun i => center_mass (c i))

/-- Deterministic placement at least as good as the mean. -/
theorem random_bound (n : ℕ) [NeZero n] (c : Fin m → ℝ) :
    1 - ∏ i, (1 - capArea n (c i)) ≤ optimalCoverage n c := by
  obtain ⟨v,hv⟩ := exists_uncovered_le_prod (uniform n) (fun i v x => x ∈ cap v (c i))
    (fun i => capArea n (c i)) (fun i => cap_incidence_measurable (c i))
    (fun i => center_mass (c i))
  change (uniform n).real {x | ∀ i, x ∉ cap (v i) (c i)} ≤ _ at hv
  rw [missed_eq_one_sub] at hv
  exact (sub_le_comm.mp hv).trans (coverage_le_optimal c v)

/-- The lower half of the sharp profile holds with no remainder, for every dimension. -/
theorem profile_le_optimal (n : ℕ) [NeZero n] (c : Fin m → ℝ) :
    1 - Real.exp (-total n c) ≤ optimalCoverage n c := by
  have h : ∀ i ∈ Finset.univ, capArea n (c i) ∈ Icc (0 : ℝ) 1 := by
    intro i _
    rw [← cap_real_eq (axis (0 : Fin n))]
    exact ⟨measureReal_nonneg, measureReal_le_one⟩
  exact (sub_le_sub_left (sub_nonneg.mp
    (prod_one_sub_error Finset.univ (p := fun i => capArea n (c i)) h).1) 1).trans
    (random_bound n c)

end AWGN
