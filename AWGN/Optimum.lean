import AWGN.Channel

/-!
# Existence of an optimal message count

We obtain a finite bound without using any channel asymptotics. Restrict the
noise to a ball of probability greater than the permitted error. On this
event all outputs lie in one bounded ball. The standard Gaussian density
is bounded by one, so the sum over messages of the probabilities of decoding
correctly inside this ball cannot exceed the ball's volume.
-/

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace AWGN.Channel

variable {n M : ℕ} {P ε : ℝ}

/-! ## Domination of Gaussian noise by Lebesgue measure -/

private theorem gaussianReal_le_volume : gaussianReal 0 1 ≤ volume := by
  refine Measure.le_iff.mpr fun s _ ↦ ?_
  rw [gaussianReal_apply 0 one_ne_zero, ← setLIntegral_one s]
  apply lintegral_mono
  intro x
  refine ENNReal.ofReal_le_one.mpr ?_
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_one₀ (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ?_))
    (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
  · linarith [Real.two_le_pi]
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)

/-- A coarse density bound sufficient for finiteness at any fixed dimension. -/
theorem stdGaussian_le_volume (n : ℕ) : stdGaussian (Signal n) ≤ volume := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  refine Measure.map_mono ?_ (PiLp.volume_preserving_toLp (Fin n)).measurable
  let μ := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let ν := fun _ : Fin n ↦ (volume : Measure ℝ)
  have h : μ.toOuterMeasure ≤ OuterMeasure.pi (fun i ↦ (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    change μ (univ.pi s) ≤ ∏ i, volume (s i)
    dsimp only [μ]
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod' fun i _ ↦ gaussianReal_le_volume (s i)
  change μ ≤ Measure.pi ν
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.pi, toMeasure_apply _ _ hs]
  exact h s

/-- A bounded ball of noise realizations with probability strictly above ε. -/
theorem exists_noise_ball (n : ℕ) (hε : ε < 1) :
    ∃ r : ℝ, ε < (stdGaussian (Signal n)).real (closedBall 0 r) := by
  let μ := stdGaussian (Signal n)
  have hm : Monotone (fun k : ℕ ↦ closedBall (0 : Signal n) (k : ℝ)) :=
    fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.mpr h)
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [iUnion_closedBall_nat, measure_univ] at h
  have ht := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_const_lt hε).exists
  exact ⟨k, hk⟩

/-! ## A finite-blocklength volume bound -/

/-- The decoder cells inside one bounded ball are pairwise disjoint. Each
must have volume at least the noise mass of the smaller ball minus the
corresponding message's conditional error. Summing yields the bound. -/
theorem Code.ball_bound (C : Code n M) (hM : 0 < M)
    (hp : C.meetsPower .peak P) (he : C.averageError ≤ ε) (r : ℝ) :
    (M : ℝ) * ((stdGaussian (Signal n)).real (closedBall 0 r) - ε) ≤
      volume.real (closedBall (0 : Signal n) (Real.sqrt (n * P) + r)) := by
  let μ := stdGaussian (Signal n)
  let B := closedBall (0 : Signal n) (Real.sqrt (n * P) + r)
  let A := fun i : Fin M ↦ B ∩ C.decode ⁻¹' {i}
  have hfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hAfin : ∀ i, volume (A i) ≠ ⊤ := fun i ↦
    (measure_lt_top_mono inter_subset_left (lt_top_iff_ne_top.mpr hfin)).ne
  have hcell (i : Fin M) : μ.real (closedBall 0 r) - C.error i ≤ volume.real (A i) := by
    let S := (fun z ↦ C.encode i + z) ⁻¹' A i
    have hsub : closedBall 0 r ⊆ C.errorEvent i ∪ S := by
      intro z hz
      by_cases h : C.decode (C.encode i + z) = i
      · right
        exact ⟨mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
          (add_le_add (Real.le_sqrt_of_sq_le (hp i)) (mem_closedBall_zero_iff.mp hz))), h⟩
      · exact Or.inl h
    have hvol : μ S ≤ volume (A i) := by
      calc
        μ S ≤ volume S := stdGaussian_le_volume n S
        _ = _ := measure_preimage_add volume _ _
    apply sub_le_iff_le_add'.mpr
    exact (measureReal_mono (μ := μ) hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (ENNReal.toReal_mono (hAfin i) hvol)))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hy hz
    exact hij ((show C.decode y = i from hy.2).symm.trans hz.2)
  have hmeas : ∀ i, MeasurableSet (A i) := fun i ↦
    measurableSet_closedBall.inter ((measurableSet_singleton _).preimage C.measurable_decode)
  have htotal := (div_le_iff₀ (Nat.cast_pos.mpr hM : 0 < (M : ℝ))).mp he
  calc
    (M : ℝ) * (μ.real (closedBall 0 r) - ε) ≤ ∑ i, (μ.real (closedBall 0 r) - C.error i) := by
      rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact sub_le_sub_left (by rw [mul_comm]; exact htotal) _
    _ ≤ ∑ i, volume.real (A i) := Finset.sum_le_sum fun i _ ↦ hcell i
    _ = volume.real (⋃ i, A i) := (measureReal_iUnion_fintype hd hmeas hAfin).symm
    _ ≤ _ := measureReal_mono (Set.iUnion_subset fun _ ↦ inter_subset_left) hfin

/-- Every feasible message count is bounded for fixed dimension and power,
even when the permitted average error is arbitrarily close to one. -/
theorem sizes_bddAbove (p : PowerConstraint) (e : ErrorCriterion) (hε : ε < 1) :
    BddAbove (sizes p e n P ε) := by
  obtain ⟨r, hr⟩ := exists_noise_ball n hε
  refine ⟨⌊volume.real (closedBall (0 : Signal n) (Real.sqrt (n * P) + r)) /
    ((stdGaussian (Signal n)).real (closedBall 0 r) - ε)⌋₊, ?_⟩
  intro m hm
  obtain ⟨hm', C, hp, he⟩ := subset_weakest p e hm
  exact Nat.le_floor ((le_div_iff₀ (sub_pos.mpr hr)).mpr (C.ball_bound hm' hp he r))

/-- The optimal number of messages, used on the parameter range of
`isGreatest_optimum` where it is attained. -/
def optimum (p : PowerConstraint) (e : ErrorCriterion) (n : ℕ) (P ε : ℝ) : ℕ :=
  sSup (sizes p e n P ε)

theorem isGreatest_optimum (p : PowerConstraint) (e : ErrorCriterion)
    (hn : 0 < n) (hP : 0 ≤ P) (hε : ε ∈ Ico (0 : ℝ) 1) :
    IsGreatest (sizes p e n P ε) (optimum p e n P ε) :=
  ⟨Nat.sSup_mem (nonempty_of_mem (one_mem_sizes p e hn hP hε.1)) (sizes_bddAbove p e hε.2),
    fun _ hi ↦ le_csSup (sizes_bddAbove p e hε.2) hi⟩

/-- The feasible set is exactly the initial interval of positive integers
ending at the attained maximum. -/
theorem sizes_eq_Icc (p : PowerConstraint) (e : ErrorCriterion)
    (hn : 0 < n) (hP : 0 ≤ P) (hε : ε ∈ Ico (0 : ℝ) 1) :
    sizes p e n P ε = Icc 1 (optimum p e n P ε) := by
  have h := isGreatest_optimum p e hn hP hε
  exact Set.ext fun _ ↦ ⟨fun hm ↦ ⟨hm.1, h.2 hm⟩, fun hm ↦ mem_sizes_of_le hm.1 hm.2 h.1⟩

/-- If the channel expansion holds, the difference from the cone centering
converges to minus Euler's constant. -/
theorem FourthOrder.tendsto_log_optimum_sub_coneCenter
    {p : PowerConstraint} {e : ErrorCriterion} (h : FourthOrder p e P ε) :
    Tendsto (fun n ↦ Real.log (optimum p e n P ε) - coneCenter n P ε)
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hlim : Tendsto (fun n ↦ Real.log (optimum p e n P ε) - center n P ε)
      atTop (𝓝 0) := by
    obtain ⟨D, _, hD⟩ := h
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa using tendsto_remainder.const_mul D)
    filter_upwards [hD] with n hn
    obtain ⟨m, hm, he⟩ := hn
    simpa only [Function.comp_apply, optimum, hm.csSup_eq] using he
  simpa only [center, sub_sub, sub_add_cancel, zero_sub] using
    hlim.sub_const Real.eulerMascheroniConstant

end AWGN.Channel
