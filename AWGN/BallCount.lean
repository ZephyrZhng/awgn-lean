import AWGN.BallChange

/-!
# Counting and relocating interior codewords

The reference masses of the decoding cells sum to one. If every codeword
with a small cell lies on the sphere, then only an exponentially small
fraction can lie strictly inside. We move those messages to distinct
unused points of the sphere, without modifying the decoder.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Ball
open Channel

variable {n M : ℕ} {P κ : ℝ}

theorem sum_cells (C : Code n M) (μ : Measure (Space n)) [IsProbabilityMeasure μ] :
    (∑ i, μ.real (cell C i)) = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (cell C)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun y hi hj ↦
      hij ((show C.decode y = i from hi).symm.trans hj)
  have hu : (⋃ i, cell C i) = univ :=
    eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨C.decode y, rfl⟩
  rw [← measureReal_iUnion_fintype hd (measurableSet_cell C), hu, probReal_univ]

/-- Every interior index consumes more than the reference mass threshold. -/
theorem count_interior (C : Code n M)
    (hreg : ∀ i, (reference n P).real (cell C i) ≤ Real.exp (κ * √n) / M →
      ‖C.encode i‖ ^ 2 = n * P) :
    ((Finset.univ.filter (fun i ↦ ‖C.encode i‖ ^ 2 < n * P)).card : ℝ) ≤
      M * Real.exp (-(κ * √n)) := by
  let a := (M : ℝ) * Real.exp (-(κ * √n))
  have ha : 0 ≤ a := by unfold a; positivity
  rw [← Finset.sum_boole (R := ℝ)]
  calc
    _ ≤ ∑ i, a * (reference n P).real (cell C i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split
      next hi =>
        have hM : 0 < (M : ℝ) := by exact_mod_cast i.pos
        have h : Real.exp (κ * √n) / M < (reference n P).real (cell C i) :=
          lt_of_not_ge fun h ↦ hi.ne (hreg i h)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.le ha)
        unfold a
        rw [Real.exp_neg]
        field_simp
      next => exact mul_nonneg ha measureReal_nonneg
    _ = _ := by rw [← Finset.mul_sum, sum_cells, mul_one]

/-- In dimension at least two, the area-zero cap at height one contains the
singleton at its pole. This gives infinitely many candidate directions. -/
theorem infinite_directions (hn : 2 ≤ n) : (univ : Set (Direction n)).Infinite := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NullSingletonClass (uniform n) := by
    refine ⟨fun u ↦ (measureReal_eq_zero_iff).mp ?_⟩
    have hsub : ({u} : Set (Direction n)) ⊆ cap u 1 := by
      apply singleton_subset_iff.mpr
      change (1 : ℝ) ≤ ⟪(u : Space n), (u : Space n)⟫
      rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
    exact le_antisymm ((measureReal_mono hsub).trans_eq
      ((cap_real_eq u 1).trans (capArea_one hn))) measureReal_nonneg
  intro h
  exact one_ne_zero ((measure_univ (μ := uniform n)).symm.trans (h.measure_zero (uniform n)))

/-- A supply of pairwise distinct boundary points avoiding every old codeword. -/
theorem unused_points (hn : 2 ≤ n) (hP : 0 < P) (C : Code n M) :
    ∃ e : Fin M ↪ Space n, ∀ i, ‖e i‖ ^ 2 = n * P ∧ e i ∉ range C.encode := by
  have hn' : 0 < n := by omega
  let R := √(n * P)
  have hR : 0 < R := by unfold R; positivity
  let b : Direction n → Space n := fun u ↦ R • (u : Space n)
  have hb : Function.Injective b :=
    (smul_right_injective (Space n) hR.ne').comp Subtype.val_injective
  let S := (univ : Set (Direction n)) \ (b ⁻¹' range C.encode)
  have hS : S.Infinite := (infinite_directions hn).sdiff
    ((finite_range C.encode).preimage hb.injOn)
  haveI := hS.to_subtype
  let d : Fin M ↪ S := Fin.valEmbedding.trans (Infinite.natEmbedding S)
  refine ⟨⟨fun i ↦ b (d i), hb.comp (Subtype.val_injective.comp d.injective)⟩, fun i ↦ ?_⟩
  refine ⟨?_, (d i).property.2⟩
  change ‖R • ((d i).val : Space n)‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_direction, mul_one]
  exact Real.sq_sqrt (by positivity)

/-- Relocating precisely the interior points preserves the decoder and every
old boundary point. New points have no collisions, even if the original
encoder admitted repeated signals. The average error increases by at most
the fraction of messages moved. -/
theorem relocate_interior (hn : 2 ≤ n) (hP : 0 < P) (C : Code n M)
    (hpeak : C.meetsPower .peak P) :
    ∃ D : Code n M, D.meetsPower .equal P ∧ D.decode = C.decode ∧
      (∀ i, ‖C.encode i‖ ^ 2 = n * P → D.encode i = C.encode i) ∧
      (∀ i, ‖C.encode i‖ ^ 2 < n * P →
        D.encode i ∉ range C.encode ∧ ∀ j, D.encode i = D.encode j → i = j) ∧
      D.averageError ≤ C.averageError +
        ((Finset.univ.filter (fun i ↦ ‖C.encode i‖ ^ 2 < n * P)).card : ℝ) / M := by
  obtain ⟨e, he⟩ := unused_points hn hP C
  let B := fun i ↦ ‖C.encode i‖ ^ 2 < n * P
  let D : Code n M := { C with encode := fun i ↦ if B i then e i else C.encode i }
  have hm (i) (hi : B i) : D.encode i = e i := if_pos hi
  have hk (i) (hi : ¬ B i) : D.encode i = C.encode i := if_neg hi
  refine ⟨D, ?_, rfl, fun i hi ↦ hk i (not_lt_of_ge hi.ge), ?_, ?_⟩
  · intro i
    by_cases hi : B i
    · rw [hm i hi]
      exact (he i).1
    · rw [hk i hi]
      exact le_antisymm (hpeak i) (le_of_not_gt hi)
  · intro i hi
    rw [hm i hi]
    refine ⟨(he i).2, fun j hij ↦ ?_⟩
    by_cases hj : B j
    · rw [hm j hj] at hij
      exact e.injective hij
    · rw [hk j hj] at hij
      exact ((he i).2 ⟨j, hij.symm⟩).elim
  · have herr (i) : D.error i ≤ C.error i + if B i then 1 else 0 := by
      split
      next => exact (D.error_mem_Icc i).2.trans (le_add_of_nonneg_left (C.error_mem_Icc i).1)
      next hi =>
        rw [add_zero]
        unfold Code.error Code.errorEvent
        rw [hk i hi]
    rw [Code.averageError, Code.averageError, ← add_div, ← Finset.sum_boole (R := ℝ),
      ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ herr i) (by positivity)

/-- The decoding cell threshold controls the cost of imposing equal power. -/
theorem move_to_sphere [NeZero M] (hn : 2 ≤ n) (hP : 0 < P) (C : Code n M)
    (hpeak : C.meetsPower .peak P)
    (hreg : ∀ i, (reference n P).real (cell C i) ≤ Real.exp (κ * √n) / M →
      ‖C.encode i‖ ^ 2 = n * P) :
    ∃ D : Code n M, D.meetsPower .equal P ∧
      D.averageError ≤ C.averageError + Real.exp (-(κ * √n)) := by
  obtain ⟨D, hD, _, _, _, hcost⟩ := relocate_interior hn hP C hpeak
  have hM : 0 < (M : ℝ) := by exact_mod_cast NeZero.pos M
  refine ⟨D, hD, hcost.trans (add_le_add_right ((div_le_iff₀ hM).mpr ?_) _)⟩
  rw [mul_comm (Real.exp _)]
  exact count_interior C hreg

end AWGN.Ball
