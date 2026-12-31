import AWGN.CapDensity
import AWGN.ConeWeight

/-!
# Likelihood transfer to the sphere

The direction and radius of isotropic Gaussian noise are independent.
A Gaussian translation multiplies the likelihood by the exponential of an
affine function. Integrating that likelihood over the radius yields the
angular density `weight` for a shifted Gaussian.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace

namespace AWGN.Cone

open Channel

variable {n M : ℕ} {P : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

/-! ## Change of measure and polar decomposition -/

/-- Cameron–Martin translation for our finite-dimensional standard Gaussian. -/
theorem integral_translate (x : Space n) (f : Space n → ℝ) (hf : Measurable f) :
    (∫ z, f (z + x) ∂γ[n]) =
      ∫ z, Real.exp (⟪z, x⟫ - ‖x‖ ^ 2 / 2) * f z ∂γ[n] := by
  rw [integral_stdGaussian_eq (fun z ↦ f (z + x)) (by fun_prop),
    integral_stdGaussian_eq (fun z ↦ Real.exp (⟪z, x⟫ - ‖x‖ ^ 2 / 2) * f z) (by fun_prop)]
  conv_lhs => rw [← integral_sub_right_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [sub_add_cancel, norm_sub_sq_real]
  rw [show -(‖z‖ ^ 2 - 2 * ⟪z, x⟫ + ‖x‖ ^ 2) / 2 =
    -(‖z‖ ^ 2) / 2 + (⟪z, x⟫ - ‖x‖ ^ 2 / 2) by ring, Real.exp_add]
  ring

theorem translated_event (x : Space n) {S : Set (Space n)} (hS : MeasurableSet S) :
    (γ[n]).real {z | z + x ∈ S} =
      ∫ z, S.indicator (fun y ↦ Real.exp (⟪y, x⟫ - ‖x‖ ^ 2 / 2)) z ∂γ[n] := by
  change (γ[n]).real ((fun z ↦ z + x) ⁻¹' S) = _
  rw [← integral_indicator_one (hS.preimage (by fun_prop : Measurable (fun z ↦ z + x)))]
  have h := integral_translate x (S.indicator 1) (measurable_one.indicator hS)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z + x ∈ S <;> simp [Set.indicator, hz]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ S <;> simp [hz]

section

variable [NeZero n]

private theorem radial_restrict {T : Set ℝ} (hT : MeasurableSet T) :
    ((γ[n]).restrict (norm ⁻¹' T)).map radialProjection =
      (γ[n]) (norm ⁻¹' T) • uniform n := by
  have hE : MeasurableSet ((norm : Space n → ℝ) ⁻¹' T) := hT.preimage measurable_norm
  let μ := (γ[n]).restrict ((norm : Space n → ℝ) ⁻¹' T)
  have hm := measurable_radialProjection n
  have hmass : (μ.map radialProjection) univ = (γ[n]) (norm ⁻¹' T) := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply
      MeasurableSet.univ, univ_inter]
  rw [← hmass]
  apply eq_smul_uniform_of_map_rotate
  intro e
  have hp : MeasurePreserving e γ[n] γ[n] := ⟨e.continuous.measurable, stdGaussian_map e⟩
  have hp' := hp.restrict_preimage hE
  have he : e ⁻¹' ((norm : Space n → ℝ) ⁻¹' T) = (norm : Space n → ℝ) ⁻¹' T := by
    ext z
    simp
  rw [he] at hp'
  have hrot : rotate e ∘ radialProjection =ᵐ[μ] radialProjection ∘ e := by
    filter_upwards [ae_restrict_of_ae (gaussian_ne_zero_ae n)] with z hz
    apply Subtype.ext
    change e (radialProjection z) = (radialProjection (e z) : Space n)
    rw [radialProjection_eq hz, radialProjection_eq ((map_ne_zero_iff e e.injective).mpr hz),
      map_smul, e.norm_map]
  change (μ.map radialProjection).map (rotate e) = μ.map radialProjection
  rw [Measure.map_map (measurable_rotate e) hm, Measure.map_congr hrot,
    ← Measure.map_map hm hp.measurable]
  exact congrArg (Measure.map radialProjection) hp'.map_eq

/-- Uniform angular law, independent of the radius. -/
theorem map_radialProjection_norm (n : ℕ) [NeZero n] :
    (γ[n]).map (fun z ↦ (radialProjection z, ‖z‖)) = (uniform n).prod ((γ[n]).map norm) := by
  apply Measure.ext_prod
  intro S T hS hT
  have h := congrArg (fun μ : Measure (Direction n) ↦ μ S) (radial_restrict (n := n) hT)
  rw [Measure.map_apply (measurable_radialProjection n) hS, Measure.restrict_apply
    (hS.preimage (measurable_radialProjection n)), Measure.smul_apply, smul_eq_mul, mul_comm] at h
  rw [Measure.map_apply ((measurable_radialProjection n).prodMk measurable_norm) (hS.prod hT),
    Measure.prod_prod, Measure.map_apply measurable_norm hT]
  exact h

/-- Average a likelihood over the independent radius for a measurable
angular score bounded above by one. The score may itself be a maximum. -/
theorem integral_weight_on (hP : 0 < P) {S : Set (Direction n)} (hS : MeasurableSet S)
    {score : Direction n → ℝ} (hm : Measurable score) (hb : ∀ u, score u ≤ 1) :
    (∫ z, (radialProjection ⁻¹' S).indicator
      (fun y : Space n ↦ Real.exp (√(n * P) * ‖y‖ * score (radialProjection y) - n * P / 2)) z
        ∂γ[n]) =
      ∫ u in S, weight n P (score u) ∂uniform n := by
  let pair := fun z : Space n ↦ (radialProjection z, ‖z‖)
  let F := fun p : Direction n × ℝ ↦ Real.exp (√(n * P) * p.2 * score p.1 - n * P / 2)
  let E : Set (Direction n × ℝ) := Prod.fst ⁻¹' S
  have hpair : Measurable pair := (measurable_radialProjection n).prodMk measurable_norm
  have hE : MeasurableSet E := hS.preimage measurable_fst
  have hF : Measurable F := by unfold F; fun_prop
  have hGi : Integrable F ((γ[n]).map pair) := by
    apply (integrable_map_measure hF.aestronglyMeasurable hpair.aemeasurable).mpr
    refine (integrable_exp_norm n (√(n * P))).mono'
      (hF.comp hpair).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    simp only [Function.comp_apply, F, pair, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((sub_le_self _ (by positivity)).trans
      (mul_le_of_le_one_right (by positivity) (hb _)))
  have hi := hGi.indicator hE
  have he : (γ[n]).map pair = (uniform n).prod ((γ[n]).map norm) :=
    map_radialProjection_norm n
  have hmapped := integral_map (μ := γ[n]) hpair.aemeasurable
    (hF.indicator hE).aestronglyMeasurable
  rw [he] at hi hmapped
  refine Eq.trans ?_ (hmapped.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : radialProjection z ∈ S <;> simp [pair, E, Set.indicator, F, hz]
  rw [integral_prod _ hi, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  by_cases hu : u ∈ S
  · simp only [Set.indicator, E, mem_preimage, hu, if_true, F, weight]
    rw [integral_map measurable_norm.aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [Set.indicator, E, hu]

/-- The law of the received direction when the transmitter sends `√(nP) v`. -/
theorem output_direction (hP : 0 < P) (v : Direction n) {S : Set (Direction n)}
    (hS : MeasurableSet S) :
    (γ[n]).real {z | radialProjection (z + √(n * P) • (v : Space n)) ∈ S} =
      ∫ u in S, weight n P ⟪(u : Space n), (v : Space n)⟫ ∂uniform n := by
  let x : Space n := √(n * P) • (v : Space n)
  have hnorm : ‖x‖ ^ 2 = n * P := by
    rw [show x = _ from rfl, norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
  have hb (u : Direction n) : ⟪(u : Space n), (v : Space n)⟫ ≤ 1 := by
    simpa using real_inner_le_norm (u : Space n) (v : Space n)
  refine (translated_event x (hS.preimage (measurable_radialProjection n))).trans ?_
  refine Eq.trans ?_ (integral_weight_on hP hS (by fun_prop) hb)
  apply integral_congr_ae
  filter_upwards [gaussian_ne_zero_ae n] with z hz
  by_cases hu : radialProjection z ∈ S
  · simp only [Set.indicator, mem_preimage, hu, if_true, hnorm]
    rw [radialProjection_eq hz, real_inner_smul_left, mul_assoc, ← mul_assoc ‖z‖,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
    unfold x
    rw [real_inner_smul_right]
  · simp [Set.indicator, hu]

end

/-! ## Deterministic decoding -/

variable [NeZero M]

/-- The largest correlation with a code direction. -/
def maxScore (v : Fin M → Direction n) (u : Direction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪(u : Space n), (v i : Space n)⟫)

theorem continuous_maxScore (v : Fin M → Direction n) : Continuous (maxScore v) := by
  have h := Continuous.finset_sup'
    (f := fun i (u : Direction n) ↦ ⟪(u : Space n), (v i : Space n)⟫)
    Finset.univ_nonempty (fun i _ ↦ continuous_subtype_val.inner continuous_const)
  have he : maxScore v = Finset.univ.sup' Finset.univ_nonempty
      (fun i (u : Direction n) ↦ ⟪(u : Space n), (v i : Space n)⟫) := by
    ext u
    rw [Finset.sup'_apply]
    rfl
  rw [he]
  exact h

theorem maxScore_mem_Icc (v : Fin M → Direction n) (u : Direction n) :
    maxScore v u ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ ⟪(u : Space n), (v i : Space n)⟫)
  rw [maxScore, hi, mem_Icc, ← abs_le]
  simpa using abs_real_inner_le_norm (u : Space n) (v i : Space n)

/-- Monotonicity lets one move the angular likelihood inside the maximum. -/
theorem weight_maxScore (P : ℝ) (v : Fin M → Direction n) (u : Direction n) :
    weight n P (maxScore v u) = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ weight n P ⟪(u : Space n), (v i : Space n)⟫) := by
  apply le_antisymm
  · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ ⟪(u : Space n), (v i : Space n)⟫)
    rw [maxScore, h]
    exact Finset.le_sup' (fun i ↦ weight n P ⟪(u : Space n), (v i : Space n)⟫) hi
  · exact Finset.sup'_le _ _ fun i hi ↦ (monotone_weight _ _)
      (Finset.le_sup' (fun i ↦ ⟪(u : Space n), (v i : Space n)⟫) hi)

/-- Success probability of an arbitrary deterministic decoder as an
integral of its selected likelihood ratio under the unshifted Gaussian. -/
theorem success_integral (C : Code n M) :
    1 - C.averageError =
      (∫ z, Real.exp (⟪z, C.encode (C.decode z)⟫ - ‖C.encode (C.decode z)‖ ^ 2 / 2) ∂γ[n]) / M := by
  let S := fun i ↦ C.decode ⁻¹' {i}
  let L := fun i z ↦ Real.exp (⟪z, C.encode i⟫ - ‖C.encode i‖ ^ 2 / 2)
  let G := fun i ↦ (S i).indicator (L i)
  have hm (i : Fin M) : MeasurableSet (S i) :=
    (measurableSet_singleton i).preimage C.measurable_decode
  have hG (i : Fin M) : Integrable (G i) γ[n] := by
    refine Integrable.indicator ?_ (hm i)
    refine (integrable_exp_norm n ‖C.encode i‖).mono' (by unfold L; fun_prop)
      (ae_of_all _ fun z ↦ ?_)
    unfold L
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, mul_comm ‖C.encode i‖]
    exact (sub_le_self _ (by positivity)).trans (real_inner_le_norm _ _)
  have he (i : Fin M) : (∫ z, G i z ∂γ[n]) = 1 - C.error i := by
    have hset : {z | z + C.encode i ∈ S i} = (C.errorEvent i)ᶜ := by
      ext z
      simp [S, Code.errorEvent, add_comm z]
    exact (translated_event (C.encode i) (hm i)).symm.trans
      (hset ▸ probReal_compl_eq_one_sub (C.measurableSet_errorEvent i))
  have hs (z : Space n) : L (C.decode z) z = ∑ i, G i z := by
    rw [Finset.sum_eq_single (C.decode z)]
    · exact (Set.indicator_of_mem (show z ∈ S (C.decode z) from rfl) _).symm
    · intro i _ hi
      exact Set.indicator_of_notMem (show z ∉ S i from Ne.symm hi) _
    · simp
  change 1 - (∑ i, C.error i) / (M : ℝ) = (∫ z, L (C.decode z) z ∂γ[n]) / M
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ ↦ hG i), one_sub_div (by exact_mod_cast NeZero.ne M)]
  simp [he, Finset.sum_sub_distrib]

variable [NeZero n]

/-- For equal-energy signaling, the likelihood chosen by nearest-neighbor
decoding depends only on the maximum angular score and the radius.
No assumption on the absence of ties is needed. -/
theorem nearest_success (hP : 0 < P) (v : Fin M → Direction n) :
    1 - (nearestCode (fun i ↦ √(n * P) • (v i : Space n))).averageError =
      (∫ u, weight n P (maxScore v u) ∂uniform n) / M := by
  let x := fun i ↦ √(n * P) • (v i : Space n)
  have hnorm (i : Fin M) : ‖x i‖ ^ 2 = n * P := by
    unfold x
    rw [norm_smul, norm_direction, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have hmax (z : Space n) (i : Fin M) : ⟪z, x i⟫ ≤ ⟪z, x (nearest x z)⟫ := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (nearest_le x z i) 2
    rw [norm_sub_sq_real, norm_sub_sq_real, hnorm, hnorm] at hs
    linarith only [hs]
  have hpolar := integral_weight_on hP MeasurableSet.univ (continuous_maxScore v).measurable
    (fun u ↦ (maxScore_mem_Icc v u).2)
  rw [Set.preimage_univ, Set.indicator_univ, Measure.restrict_univ] at hpolar
  rw [success_integral, ← hpolar]
  congr 1
  apply integral_congr_ae
  filter_upwards [gaussian_ne_zero_ae n] with z hz
  let score := fun i ↦ ⟪(radialProjection z : Space n), (v i : Space n)⟫
  have he (i : Fin M) : ⟪z, x i⟫ = √(n * P) * ‖z‖ * score i := by
    unfold x score
    rw [radialProjection_eq hz, real_inner_smul_left, real_inner_smul_right, mul_assoc,
      ← mul_assoc ‖z‖, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
  have heq : ⟪z, x (nearest x z)⟫ = √(n * P) * ‖z‖ * maxScore v (radialProjection z) := by
    apply le_antisymm
    · rw [he]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' score (Finset.mem_univ _)) (by positivity)
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty score
      change _ * Finset.univ.sup' Finset.univ_nonempty score ≤ _
      rw [hi, ← he]
      exact hmax z i
  change Real.exp (⟪z, x (nearest x z)⟫ - ‖x (nearest x z)‖ ^ 2 / 2) = _
  rw [hnorm, heq]

/-- Reduction for a general equal-power code. Replacing its decoder by
the nearest-neighbor decoder gives an upper bound on success. -/
theorem equal_success_le (hP : 0 < P) (C : Code n M) (hC : C.meetsPower .equal P) :
    ∃ v : Fin M → Direction n,
      (∀ i, C.encode i = √(n * P) • (v i : Space n)) ∧
      1 - C.averageError ≤ (∫ u, weight n P (maxScore v u) ∂uniform n) / M := by
  let v := fun i ↦ radialProjection (C.encode i)
  have hx (i : Fin M) : C.encode i = √(n * P) • (v i : Space n) := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have he : ‖C.encode i‖ = √(n * P) := by
      rw [← hC i, Real.sqrt_sq (norm_nonneg _)]
    have hi : C.encode i ≠ 0 := norm_pos_iff.mp (he.symm ▸ (by positivity : 0 < √(n * P)))
    unfold v
    rw [radialProjection_eq hi, ← he, smul_inv_smul₀ (norm_ne_zero_iff.mpr hi)]
  refine ⟨v, hx, ?_⟩
  have he := nearest_success hP v
  rw [← funext hx] at he
  exact (sub_le_sub le_rfl C.nearest_averageError_le).trans_eq he


end AWGN.Cone
