import AWGN.BallBasic
import AWGN.ConeLaw

/-!
# Replacing one message by a random spherical signal

Assign a prescribed cone to the new message and keep the original
decoder elsewhere. Optimality bounds the gain by the loss on the other
messages. Fubini gives the mean loss for each one without any independence
assumption on decoding events. The cone probability on the new signal is
exact, by the angular likelihood formula.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace
namespace AWGN.Ball
open Channel

variable {n M : ℕ} {P : ℝ} {C : Code n M}
local notation "γ[" n "]" => stdGaussian (Space n)

/-- Reassign all outputs in `S` to message `i`, and transmit `x` instead of
the original codeword. Only the other messages can lose success on `S`. -/
theorem Optimal.reassign (hC : Optimal P C) (i : Fin M) (x : Space n) (hx : ‖x‖ ^ 2 ≤ n * P)
    {S : Set (Space n)} (hS : MeasurableSet S) :
    (γ[n]).real {z | z + x ∈ S} - (γ[n]).real (success C i) ≤
      ∑ j ∈ Finset.univ.erase i, (γ[n]).real {z | z + C.encode j ∈ S} := by
  classical
  let D : Code n M := ⟨Function.update C.encode i x, S.piecewise (fun _ ↦ i) C.decode,
    Measurable.piecewise hS measurable_const C.measurable_decode⟩
  have henc (j : Fin M) (hj : j ≠ i) : D.encode j = C.encode j :=
    Function.update_of_ne hj _ _
  have hself : D.encode i = x := Function.update_self _ _ _
  have hD : D.meetsPower .peak P := by
    intro j
    by_cases hj : j = i
    · rw [hj, hself]
      exact hx
    · rw [henc _ hj]
      exact hC.1 j
  have hnew : (γ[n]).real {z | z + x ∈ S} ≤ 1 - D.error i := by
    rw [← success_prob]
    refine measureReal_mono fun z hz ↦ ?_
    change D.decode (D.encode i + z) = i
    rw [hself, add_comm x]
    exact S.piecewise_eq_of_mem (fun _ ↦ i) C.decode hz
  have hold (j : Fin M) (hj : j ≠ i) :
      D.error j ≤ C.error j + (γ[n]).real {z | z + C.encode j ∈ S} := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro z hz
    by_cases hz' : C.encode j + z ∈ S
    · exact Or.inr (by simpa [add_comm] using hz')
    · refine Or.inl fun he ↦ hz ?_
      rw [henc j hj]
      exact (S.piecewise_eq_of_notMem (fun _ ↦ i) C.decode hz').trans he
  have ht : 0 < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have h := (div_le_div_iff_of_pos_right ht).mp (hC.2 D hD)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ D.error (Finset.mem_univ i)] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j hj ↦ hold j (Finset.mem_erase.mp hj).1)
  rw [Finset.sum_add_distrib] at hsum
  rw [success_prob]
  linarith only [hnew, hsum, h]

variable [NeZero n]

/-- Probability that the received direction lies in a cap with pole `v`. -/
def coneHit (c : ℝ) (x : Space n) (v : Direction n) : ℝ :=
  (γ[n]).real {z | radialProjection (z + x) ∈ cap v c}

/-- A uniformly random replacement pole captures a fixed fraction of
each old output distribution, independently of the old input. -/
theorem coneHit_mean (c : ℝ) (x : Space n) :
    Integrable (coneHit c x) (uniform n) ∧
      (∫ v, coneHit c x v ∂uniform n) = capArea n c := by
  let E : Set (Direction n × Space n) := {p | radialProjection (p.2 + x) ∈ cap p.1 c}
  have hi : Continuous (fun p : Space n × Space n ↦ ⟪p.1, p.2⟫) :=
    continuous_fst.inner continuous_snd
  have hpair : Measurable (fun p : Direction n × Space n ↦
      ((radialProjection (p.2 + x) : Space n), (p.1 : Space n))) :=
    (((measurable_radialProjection n).comp (measurable_snd.add_const x)).subtype_val).prodMk
      measurable_fst.subtype_val
  have hm : MeasurableSet E := measurableSet_le measurable_const (hi.measurable.comp hpair)
  have hleft := measurable_measure_prodMk_left (ν := γ[n]) hm
  have hright := measurable_measure_prodMk_right (μ := uniform n) hm
  constructor
  · refine Integrable.of_bound hleft.ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun v ↦ ?_)
    change ‖(γ[n]).real _‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  change (∫ v, ((γ[n]) (Prod.mk v ⁻¹' E)).toReal ∂uniform n) = _
  rw [integral_toReal hleft.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    ← Measure.prod_apply hm, Measure.prod_apply_symm hm, ← integral_toReal hright.aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  have he (z : Space n) : (fun v ↦ (v, z)) ⁻¹' E = cap (radialProjection (z + x)) c := by
    ext v
    simp only [E, mem_preimage, mem_setOf_eq, cap]
    rw [real_inner_comm]
  simp_rw [he, ← measureReal_def, cap_real_eq]
  simp

/-- The new message's probability of landing in its own cone. -/
theorem coneHit_self (hn : 2 ≤ n) (hP : 0 < P) {L : ℝ} (hL : 1 ≤ L) (v : Direction n) :
    coneHit (capQuantile n (1 / L)) (√(n * P) • (v : Space n)) v =
      1 - Scalar.angularCDF n P (Real.log L) := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hq : 1 / L ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hL').mpr hL⟩
  let R := fun u : Direction n ↦ capArea n ⟪(u : Space n), (v : Space n)⟫
  let D := fun q ↦ Cone.weight n P (capQuantile n q)
  let T := Iic (1 / L)
  have hm : Measurable R :=
    ((continuous_capArea hn).comp (continuous_subtype_val.inner continuous_const)).measurable
  have hmap : (uniform n).map R = volume.restrict (Icc (0 : ℝ) 1) := map_capArea_inner hn v
  have hi : AEStronglyMeasurable (T.indicator D) ((uniform n).map R) := by
    rw [hmap]
    exact ((Cone.continuousOn_area_density hn P).aestronglyMeasurable
      measurableSet_Icc).indicator measurableSet_Iic
  have he : cap v (capQuantile n (1 / L)) = R ⁻¹' T := by
    ext u
    exact (capArea_le_iff_capQuantile_le hn (inner_direction_mem u v) hq).symm
  have hs : Icc (0 : ℝ) 1 ∩ T = Icc 0 (1 / L) := by
    ext t
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hq.2⟩, h.2⟩⟩
  have hc := Cone.angularCDF_log_div hn hP hL' (show (1 : ℝ) ∈ Ioc 0 L from ⟨one_pos, hL⟩)
  rw [div_one] at hc
  rw [coneHit, he, Cone.output_direction hP v (measurableSet_Iic.preimage hm), hc,
    sub_sub_cancel, ← hs, ← setIntegral_indicator measurableSet_Iic, ← hmap,
    integral_map hm.aemeasurable hi, ← integral_indicator (measurableSet_Iic.preimage hm)]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  have hR : capQuantile n (R u) = ⟪(u : Space n), (v : Space n)⟫ :=
    capQuantile_capArea hn (inner_direction_mem u v)
  simp only [Set.indicator, mem_preimage, D, hR]
  rfl

/-- Each individual message of any optimum performs at least as well as
a cone of area `1/(nM)`, minus the total expected loss on the others. -/
theorem replacement (hn : 2 ≤ n) (hP : 0 < P) (hC : Optimal P C) (i : Fin M) :
    1 - Scalar.angularCDF n P (Real.log ((n : ℝ) * M)) - 1 / (n : ℝ) ≤
      (γ[n]).real (success C i) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hM : 1 ≤ (M : ℝ) := by exact_mod_cast (by have := i.isLt; omega : 1 ≤ M)
  let L := (n : ℝ) * M
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hn' hM
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let c := capQuantile n (1 / L)
  let A := 1 - Scalar.angularCDF n P (Real.log L) - (γ[n]).real (success C i)
  let J := Finset.univ.erase i
  let loss (j : Fin M) := coneHit c (C.encode j)
  have hbound (v : Direction n) : A ≤ ∑ j ∈ J, loss j v := by
    have hx : ‖√(n * P) • (v : Space n)‖ ^ 2 ≤ n * P := by
      rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
    have hS := (isClosed_cap v c).measurableSet.preimage (measurable_radialProjection n)
    unfold A
    rw [← coneHit_self hn hP hL v]
    have h := hC.reassign i (√(n * P) • (v : Space n)) hx hS
    simpa only [loss, coneHit, mem_preimage, c, J] using h
  have hi (j : Fin M) (_ : j ∈ J) : Integrable (loss j) (uniform n) :=
    (coneHit_mean _ _).1
  have h := integral_mono (integrable_const A) (integrable_finsetSum _ hi) hbound
  rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ hi] at h
  have he (j : Fin M) : (∫ v, loss j v ∂uniform n) = 1 / L := by
    unfold loss
    rw [(coneHit_mean c (C.encode j)).2]
    exact capArea_capQuantile hn ⟨by positivity, (div_le_one hL').mpr hL⟩
  have hcard : (J.card : ℝ) ≤ M := by
    exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin M)
  have hA : A ≤ 1 / (n : ℝ) := by
    simp_rw [he, Finset.sum_const, nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1 / L)).trans_eq ?_)
    have hM' := zero_lt_one.trans_le hM
    unfold L
    field_simp
  unfold A L at hA
  linarith only [hA]

end AWGN.Ball
