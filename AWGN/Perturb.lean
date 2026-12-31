import AWGN.Tangent
import AWGN.Comparison
import AWGN.Averaging
import AWGN.CapLogRatio

/-!
# Applying Gaussian comparison to a random tangent step

Here we use the unnormalized step. We condition on the starting point, apply
the Gaussian comparison off the exceptional caps, and integrate the affine
bound. We keep track of the two errors to be controlled by normalization.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Real symmDiff

namespace AWGN.Tangent

variable {n m : ℕ}

abbrev trials (n : ℕ) := (uniform n).prod (stdGaussian (Space n))

def hit (s : ℝ) (v : Direction n) (b : ℝ) : Set (Direction n × Space n) :=
  {x | b ≤ ⟪step x.1 s x.2, (v : Space n)⟫}

theorem measurableSet_hit (s : ℝ) (v : Direction n) (b : ℝ) : MeasurableSet (hit s v b) := by
  apply measurableSet_le measurable_const
  unfold step proj
  fun_prop

def sectionProb (E : Set (Direction n × Space n)) (u : Direction n) : ℝ :=
  (stdGaussian (Space n)).real (Prod.mk u ⁻¹' E)

theorem sectionProb_integrable [NeZero n] {E : Set (Direction n × Space n)}
    (hE : MeasurableSet E) : Integrable (sectionProb E) (uniform n) := by
  refine Integrable.of_bound
    (measurable_measure_prodMk_left (ν := stdGaussian (Space n)) hE).ennreal_toReal.aestronglyMeasurable
    1 (Eventually.of_forall fun _ => ?_)
  unfold sectionProb
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

theorem integral_sectionProb [NeZero n] {E : Set (Direction n × Space n)}
    (hE : MeasurableSet E) : (∫ u, sectionProb E u ∂uniform n) = (trials n).real E := by
  unfold sectionProb trials Measure.real
  rw [Measure.prod_apply hE, integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)]

/-- The threshold is uniformly large outside slightly smaller caps. -/
theorem threshold_bound {l a c b : ℝ} {u v : Direction n} (hn : 0 < n)
    (hl : 0 < l) (ha : 0 < a) (hv : proj u v ≠ 0)
    (hb : c + 3*l*a^2/(8*n) ≤ b)
    (hx : u ∉ cap v (c+l*a^2/(4*n))) : l*a/8 ≤ threshold u v (a/n) b := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlt := lt_of_not_ge (show ¬ c+l*a^2/(4*n) ≤ ⟪(u : Space n), (v : Space n)⟫ from hx)
  rw [threshold, le_div_iff₀ (mul_pos (by positivity) (norm_pos_iff.mpr hv)), ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (norm_proj_le_one u v)).trans ?_
  have h : l*a/8 * (a/n) = 3*l*a^2/(8*n) - l*a^2/(4*n) := by field_simp; ring
  linarith

/-- Conditional probabilities of the closed hits equal upper tails. The
boundary of the rectangle has zero measure even with dependent scores. -/
theorem comparison_at (hc : Gaussian.Comparison) {u : Direction n} {s a δ : ℝ}
    (hs : 0 < s) (v : Fin m → Direction n) (b : Fin m → ℝ) (hv : ∀ i, proj u (v i) ≠ 0)
    (ha : 1 ≤ a) (hu : ∀ i, a ≤ threshold u (v i) s (b i)) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    let S := ∑ i, sectionProb (hit s (v i) (b i)) u
    Real.exp (-S) - (1/2) * Real.exp (-δ * a^2 / 4) * S - (4 / Real.exp 1) * δ * S^2 ≤
      sectionProb (⋃ i, hit s (v i) (b i))ᶜ u := by
  let t := fun i => threshold u (v i) s (b i)
  have hm : Gaussian.StandardMarginals (law u v) := fun i => marginal i (hv i)
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have htail (i : Fin m) : Gaussian.tail (t i) = sectionProb (hit s (v i) (b i)) u := by
    rw [Gaussian.tail, measureReal_congr Ioi_ae_eq_Ici, ← hm i,
      map_measureReal_apply (measurable_pi_apply i) measurableSet_Ici, law,
      map_measureReal_apply (scores u v).continuous.measurable
        ((measurable_pi_apply i) measurableSet_Ici)]
    unfold sectionProb
    congr 1
    ext z
    exact threshold_le_iff u v hs (b i) z i (hv i)
  have havoid : ∀ᵐ x ∂law u v, ∀ i, x i ≠ t i := by
    rw [ae_all_iff]
    intro i
    apply ae_of_ae_map (f := fun x : Fin m → ℝ => x i) (measurable_pi_apply i).aemeasurable
      (p := fun y => y ≠ t i)
    rw [hm i]
    exact Measure.ae_ne _ _
  have hrect : {x | ∀ i, x i ≤ t i} =ᵐ[law u v] {x | ∀ i, ¬ t i ≤ x i} := by
    filter_upwards [havoid] with x hx
    exact propext <| forall_congr' fun i => by rw [not_le]; exact (hx i).le_iff_lt
  have h := hc (law u v) inferInstance hm t a δ ha hu hδ hδ'
  dsimp only at h ⊢
  simp_rw [htail] at h
  rw [measureReal_congr hrect, law, map_measureReal_apply (scores u v).continuous.measurable
    (by rw [setOf_forall]; exact MeasurableSet.iInter fun i =>
      (measurableSet_le measurable_const (measurable_pi_apply i)).compl)] at h
  refine h.trans_eq ?_
  unfold sectionProb
  congr 1
  ext z
  simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists]
  exact forall_congr' fun i => not_congr (threshold_le_iff u v hs (b i) z i (hv i))

/-- The two estimates required from the change of normalization are a bound
on the sum of individual hit probabilities and a bound on the miss probability.
This estimate is independent of the number of caps. -/
theorem perturb_bound (hcomp : Gaussian.Comparison) (v : Fin m → Direction n)
    (c b : Fin m → ℝ) {l a δ e : ℝ} (hn : 2 ≤ n) (hl : 0 < l)
    (hnl : 8 ≤ (n:ℝ)*l^2) (ha : 0 < a) (hu : 1 ≤ l*a/8)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (he : 0 ≤ e)
    (hc : ∀ i, l ≤ c i) (hb : ∀ i, c i + 3*l*a^2/(8*n) ≤ b i)
    (hmean : (∑ i, (trials n).real (hit (a/n) (v i) (b i))) ≤ (1+e)*total n c)
    (hmiss : (trials n).real (⋃ i, hit (a/n) (v i) (b i))ᶜ ≤ 1 - coverage c v + e*total n c) :
    let t := total n c
    let α := (1/2) * Real.exp (-δ * (l*a/8)^2 / 4)
    let β := (4 / Real.exp 1) * δ
    coverage c v ≤ 1 - Real.exp (-t) + (2*e + Real.exp (-(l^3/32)*a^2))*t +
      (α + β*(1+t))*(1+e)*t := by
  have hn' : 0 < n := by omega
  letI : NeZero n := ⟨hn'.ne'⟩
  let bad := ⋃ i, cap (v i) (c i + l*a^2/(4*n))
  have hbad : MeasurableSet bad :=
    MeasurableSet.iUnion fun _ => (isClosed_cap _ _).measurableSet
  let E := fun i => hit (a/n) (v i) (b i)
  have hE (i : Fin m) : MeasurableSet (E i) := measurableSet_hit _ _ _
  have hU := (MeasurableSet.iUnion hE).compl
  have hi (i : Fin m) (_ : i ∈ Finset.univ) := sectionProb_integrable (hE i)
  let S := fun u => ∑ i, sectionProb (E i) u
  have hSi : Integrable S (uniform n) := integrable_finsetSum Finset.univ hi
  have hS (u : Direction n) : 0 ≤ S u := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have ht : 0 ≤ total n c := Finset.sum_nonneg fun _ _ => capArea_nonneg _ _
  have hα : 0 ≤ (1/2) * Real.exp (-δ * (l*a/8)^2 / 4) := by positivity
  have hβ : 0 ≤ (4 / Real.exp 1) * δ := by positivity
  have h := average_tangent hbad ht hα hβ hSi (sectionProb_integrable hU) hS
    (fun _ => measureReal_nonneg) (by
      filter_upwards [ae_proj_ne_zero hn v] with u hproj
      intro hgood
      apply comparison_at hcomp (by positivity) v b hproj hu _ hd hd'
      exact fun i => threshold_bound hn' hl ha (hproj i) (hb i)
        (fun hx => hgood (mem_iUnion.mpr ⟨i, hx⟩)))
  rw [integral_sectionProb hU] at h
  have hM : (∫ u, S u ∂uniform n) ≤ (1 + e)*total n c := by
    unfold S
    rw [integral_finsetSum _ hi]
    simp_rw [integral_sectionProb (hE _)]
    exact hmean
  exact coverage_error ht he hα hβ hM hmiss (h.trans <| add_le_add le_rfl
    ((CapLogRatio.coverage_exception_le hl hnl a v c hc).trans_eq (mul_comm _ _)))

end AWGN.Tangent
