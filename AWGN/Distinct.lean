import AWGN.BallDistinct

/-!
# Strict achievability with distinct codewords

For a fixed Borel decoding cell, the probability of correct decoding
varies continuously as the transmitted direction moves on the sphere.
Every nonempty open subset of the sphere contains infinitely many points
in dimension at least two. Strict slack in each error constraint therefore
allows distinct representatives to be chosen without changing the decoder.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace

namespace AWGN.Channel
variable {n M : ℕ} {P ε : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

/-- Translation smooths the probability of a Borel cell, independently of
the regularity of its boundary. -/
theorem continuous_cell_probability (R : ℝ) {S : Set (Space n)} (hS : MeasurableSet S) :
    Continuous (fun u : Direction n ↦ (γ[n]).real {z | R • (u : Space n) + z ∈ S}) := by
  let F (u : Direction n) (z : Space n) := Real.exp (R * ⟪z, (u : Space n)⟫ - R ^ 2 / 2)
  have he (u : Direction n) :
      (γ[n]).real {z | R • (u : Space n) + z ∈ S} = ∫ z in S, F u z ∂γ[n] := by
    simp_rw [add_comm (R • (u : Space n)), Cone.translated_event _ hS, integral_indicator hS]
    simp only [F, real_inner_smul_right, norm_smul, norm_direction, mul_one, Real.norm_eq_abs,
      sq_abs]
  simp_rw [he]
  refine continuous_of_dominated (fun u ↦ by unfold F; fun_prop) ?_
    (Cone.integrable_exp_norm n |R|).restrict (ae_of_all _ fun z ↦ by unfold F; fun_prop)
  intro u
  refine ae_of_all _ fun z ↦ ?_
  unfold F
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using abs_real_inner_le_norm z (u : Space n))
    (abs_nonneg _)

private theorem open_directions_infinite (hn : 2 ≤ n) {U : Set (Direction n)}
    (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NullSingletonClass (uniform n) := by
    refine ⟨fun u ↦ ?_⟩
    have hsub : ({u} : Set (Direction n)) ⊆ cap u 1 := by
      apply singleton_subset_iff.mpr
      change 1 ≤ ⟪(u : Space n), (u : Space n)⟫
      rw [real_inner_self_eq_norm_sq, norm_direction, one_pow]
    exact measure_mono_null hsub ((measureReal_eq_zero_iff).mp
      ((cap_real_eq u 1).trans (capArea_one hn)))
  have hpos : 0 < uniform n U := by
    rw [uniform, cond_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
      (hU.measure_pos (volume : Measure (Space n)).toSphere hne).ne'
  exact fun hf ↦ hpos.ne' (hf.measure_zero (uniform n))

private theorem choose_distinct {α : Type*} [Nonempty α]
    (S : Fin M → Set α) (h : ∀ i, (S i).Infinite) :
    ∃ f : Fin M → α, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have aux (s : Finset (Fin M)) : ∃ f : Fin M → α, InjOn f (s : Set (Fin M)) ∧
      ∀ i ∈ s, f i ∈ S i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ Classical.arbitrary α, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,hs⟩ := ih
      obtain ⟨y,hy,hy'⟩ := (h i).exists_notMem_finite (finite_range f)
      let g := Function.update f i y
      have he : EqOn f g (s : Set (Fin M)) := by
        intro j hj
        exact (Function.update_of_ne (show j ≠ i from fun h ↦ hi (h ▸ hj)) y f).symm
      refine ⟨g, ?_, ?_⟩
      · rw [Finset.coe_insert, injOn_insert hi]
        refine ⟨hf.congr he, ?_⟩
        rintro ⟨j, hj, hj'⟩
        apply hy'
        exact ⟨j, (he hj).trans (hj'.trans (Function.update_self i y f))⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [g] using hy
        · exact (he hj) ▸ hs j hj
  simpa [injOn_univ] using aux Finset.univ

/-- Replace all transmitted words by distinct points on the same sphere,
retaining both the decoder and the strict conditional error bounds. -/
theorem distinct_keep_decoder (hn : 2 ≤ n) (hP : 0 < P) (C : Code n M)
    (hp : C.meetsPower .equal P) (he : ∀ i, C.error i < ε) :
    ∃ D : Code n M, Function.Injective D.encode ∧ D.decode = C.decode ∧
      D.meetsPower .equal P ∧ ∀ i, D.error i < ε := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nonempty (Direction n) := ⟨axis 0⟩
  let R := √(n * P)
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hP)
  let S (i : Fin M) := {u : Direction n |
    1 - ε < (γ[n]).real {z | R • (u : Space n) + z ∈ Ball.cell C i}}
  have hS (i : Fin M) : (S i).Infinite := by
    have hm := continuous_cell_probability R (Ball.measurableSet_cell C i)
    refine open_directions_infinite hn (isOpen_lt continuous_const hm)
      ⟨radialProjection (C.encode i), ?_⟩
    have hi : ‖C.encode i‖ = R := by
      unfold R
      rw [← hp i, Real.sqrt_sq (norm_nonneg _)]
    have hne := norm_pos_iff.mp (hi.symm ▸ hR : 0 < ‖C.encode i‖)
    have hx : R • (radialProjection (C.encode i) : Space n) = C.encode i := by
      rw [radialProjection_eq hne, ← hi, smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]
    simp only [S, mem_setOf_eq, hx]
    change 1 - ε < (γ[n]).real (Ball.success C i)
    rw [Ball.success_prob]
    exact sub_lt_sub_left (he i) _
  obtain ⟨v, hv, hgood⟩ := choose_distinct S hS
  let D : Code n M := { C with encode := fun i ↦ R • (v i : Space n) }
  refine ⟨D, (smul_right_injective (Space n) hR.ne').comp (Subtype.val_injective.comp hv),
    rfl, ?_, ?_⟩
  · intro i
    change ‖R • (v i : Space n)‖ ^ 2 = _
    rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP.le)
  · intro i
    have hi : 1 - ε < (γ[n]).real (Ball.success D i) := hgood i
    rw [Ball.success_prob] at hi
    linarith only [hi]

/-- Strict equal-power achievability gives an injective encoder and a
partition into nonempty Borel decoding cells. -/
theorem distinct_of_strict (hn : 2 ≤ n) (hP : 0 < P) (hε : ε < 1) (C : Code n M)
    (hp : C.meetsPower .equal P) (he : ∀ i, C.error i < ε) :
    ∃ D : Code n M, Function.Injective D.encode ∧ Function.Surjective D.decode ∧
      D.meetsPower .equal P ∧ ∀ i, D.error i ≤ ε := by
  obtain ⟨D, hd, hdec, hpower, herr⟩ := distinct_keep_decoder hn hP C hp he
  refine ⟨D, hd, ?_, hpower, fun i ↦ (herr i).le⟩
  rw [hdec]
  apply Ball.surjective_of_positive
  intro i
  rw [Ball.success_prob]
  exact sub_pos.mpr ((he i).trans hε)

end AWGN.Channel
