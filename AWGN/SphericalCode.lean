import AWGN.Competition
import AWGN.Decoder
import AWGN.Invariant

/-!
# From spherical competition to an actual code

The decoder chooses a nearest codeword with least-index tie breaking.
Bounding its conditional error by counting all score ties as losses works
even for repeated points. An orthogonal change of variables moves any
transmitted direction to the first coordinate axis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Competition

variable {n m : ℕ} {P : ℝ}

/-- A deterministic equal-energy code from a tuple of unit directions. -/
def sphericalCode (P : ℝ) (v : Fin (m + 1) → Direction n) : Channel.Code n (m + 1) :=
  Channel.nearestCode (fun j ↦ √(n * P) • (v j : Space n))

theorem sphericalCode_meetsPower (hP : 0 < P) (v : Fin (m + 1) → Direction n) :
    (sphericalCode P v).meetsPower .equal P := by
  intro i
  change ‖√(n * P) • (v i : Space n)‖ ^ 2 = _
  rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-- Competitor error, counting all ties against the message indexed by `i`. -/
def scoreError (P : ℝ) (i : Fin (m + 1)) (v : Fin (m + 1) → Direction n) : ℝ :=
  (stdGaussian (Space n)).real {z | ∃ j : Fin m,
    ⟪√(n * P) • (v i : Space n) + z, (v i : Space n)⟫ ≤
      ⟪√(n * P) • (v i : Space n) + z, (v (i.succAbove j) : Space n)⟫}

theorem measurable_scoreError (P : ℝ) (i : Fin (m + 1)) :
    Measurable (scoreError (n := n) P i) := by
  let E := {p : (Fin (m + 1) → Direction n) × Space n | ∃ j : Fin m,
    ⟪√(n * P) • (p.1 i : Space n) + p.2, (p.1 i : Space n)⟫ ≤
      ⟪√(n * P) • (p.1 i : Space n) + p.2, (p.1 (i.succAbove j) : Space n)⟫}
  have hE : MeasurableSet E := by
    unfold E
    rw [setOf_exists]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_le (by fun_prop) (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := stdGaussian (Space n)) hE).ennreal_toReal

private theorem score_le_of_distance {R : ℝ} (hR : 0 < R) (u v : Direction n) (y : Space n)
    (h : ‖y - R • (v : Space n)‖ ≤ ‖y - R • (u : Space n)‖) :
    ⟪y, (u : Space n)⟫ ≤ ⟪y, (v : Space n)⟫ := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_direction] at hsq
  apply le_of_mul_le_mul_left _ hR
  linarith only [hsq]

variable [NeZero n]

/-- Every decoding error has a distinct competitor with weakly better score. -/
theorem sphericalCode_error_le (hP : 0 < P) (i : Fin (m + 1))
    (v : Fin (m + 1) → Direction n) :
    (sphericalCode P v).error i ≤ scoreError P i v := by
  let x := fun j ↦ √(n * P) • (v j : Space n)
  refine measureReal_mono ?_
  intro z hz
  let y := x i + z
  change Channel.nearest x y ≠ i at hz
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hz
  have hnear := Channel.nearest_le x y i
  rw [← hj] at hnear
  have hR := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hP)
  exact ⟨j, score_le_of_distance hR (v i) (v (i.succAbove j)) y hnear⟩

/-- This holds for every orthogonal transformation taking the transmitted
direction to the reference pole, with no measurability requirement on its
dependence on the codebook. -/
theorem scoreError_eq (P : ℝ) (i : Fin (m + 1)) (v : Fin (m + 1) → Direction n)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (he : e (v i) = (pole n : Space n)) :
    scoreError P i v = error P (fun j ↦ rotate e (v (i.succAbove j))) := by
  let S := {z : Space n | ∃ j : Fin m, rotate e (v (i.succAbove j)) ∈ wins P z}
  have hS : MeasurableSet S := by
    unfold S
    rw [setOf_exists]
    apply MeasurableSet.iUnion
    intro j
    simp only [wins, mem_setOf_eq, received]
    exact measurableSet_le (by fun_prop) (by fun_prop)
  change scoreError P i v = (stdGaussian (Space n)).real S
  conv_rhs => rw [← stdGaussian_map e, map_measureReal_apply e.continuous.measurable hS]
  unfold scoreError
  congr 1
  ext z
  have hy : received P (e z) = e (√(n * P) • (v i : Space n) + z) := by
    rw [received, map_add, map_smul, he]
  simp only [S, mem_preimage, mem_setOf_eq, wins, hy, ← he, rotate, e.inner_map_map]

/-- One such map always exists, by reflecting across the orthogonal
complement of the difference of the two directions. -/
theorem exists_scoreError_eq (P : ℝ) (i : Fin (m + 1)) (v : Fin (m + 1) → Direction n) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, e (v i) = (pole n : Space n) ∧
      scoreError P i v = error P (fun j ↦ rotate e (v (i.succAbove j))) := by
  let e := (ℝ ∙ ((v i : Space n) - (pole n : Space n)))ᗮ.reflection
  have he : e (v i) = (pole n : Space n) :=
    Submodule.reflection_sub ((norm_direction _).trans (norm_direction _).symm)
  exact ⟨e, he, scoreError_eq P i v e he⟩

end AWGN.Competition
