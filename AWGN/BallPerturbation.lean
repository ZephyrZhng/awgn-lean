import AWGN.BallConditional
import AWGN.BallCauchy

/-!
# Stability of the two conditional moments

For a constant offset and two small coefficients multiplying the standardized
transverse radius and the centered axial square, the threshold displacement
is small in L¹. Away from its exceptional set only a narrow interval of
axial scores can change the event. Its mass tends to a difference of two
Gaussian tails, and Cauchy–Schwarz controls its first moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology symmDiff

namespace AWGN.Ball

open Channel Scalar Gaussian

variable {d : ℕ} {P δ : ℝ}

local notation "γ" => gaussianReal 0 1
local notation "γ[" d "]" => stdGaussian (Space d)
local notation "ρ[" d "]" => Measure.prod γ γ[d]

/-- Mean absolute displacement of the truncation threshold. -/
private theorem displacement (hd : 0 < d) (c r s : ℝ) (η : ℝ) :
    η * (ρ[d]).real {w | η ≤ |c + r * B w.2 + s * (w.1 ^ 2 - 1)|} ≤
      |c| + |r| + 2 * |s| := by
  have hi : Integrable (fun w : ℝ × Space d => B w.2) ρ[d] :=
    (Chi.integrable_B d).comp_snd _
  have hj : Integrable (fun w : ℝ × Space d => w.1 ^ 2) ρ[d] :=
    axial_memLp.integrable_sq.comp_fst _
  have hk : Integrable (fun w : ℝ × Space d => |c + r * B w.2 + s * (w.1 ^ 2 - 1)|) ρ[d] :=
    (((integrable_const _).add (hi.const_mul _)).add
      ((hj.sub (integrable_const _)).const_mul _)).abs
  have hl : Integrable (fun w => |c| + |r| * |B w.2|) ρ[d] :=
    (integrable_const |c|).add (hi.abs.const_mul |r|)
  have hm : Integrable (fun w => |s| * (w.1^2 + 1)) ρ[d] :=
    (hj.add (integrable_const 1)).const_mul |s|
  refine (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hk η).trans ?_
  refine (integral_mono hk (hl.add hm) ?_).trans ?_
  · intro w
    change |c + r * B w.2 + s * (w.1 ^ 2 - 1)| ≤
      |c| + |r| * |B w.2| + |s| * (w.1 ^ 2 + 1)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [abs_mul] using abs_add_le c (r * B w.2)
    · rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h := abs_sub (w.1 ^ 2) (1 : ℝ)
      rwa [abs_of_nonneg (sq_nonneg w.1), abs_one] at h
  · simp only [Pi.add_apply]
    rw [integral_add hl hm, integral_add (integrable_const _) (hi.abs.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hj (integrable_const _),
      integral_const, integral_const, integral_fun_fst (fun x : ℝ => x ^ 2), axial_second,
      integral_fun_snd (fun z : Space d => |B z|)]
    simp only [probReal_univ, one_smul]
    linarith only [mul_le_mul_of_nonneg_left (Chi.abs_B_le hd) (abs_nonneg r)]

private theorem narrow (hP : 0 < P) (b : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      (ρ[d]).real (linearEvent d P (b-η) \ linearEvent d P (b+η)) ≤ δ := by
  have hs := sigma_pos hP
  let η := δ * sigma P / 4
  have hη : 0 < η := by unfold η; positivity
  have h := (tendsto_linear_mass hP (b-η)).sub (tendsto_linear_mass hP (b+η))
  have hbound : (1 - normalCDF ((b-η)/sigma P)) - (1 - normalCDF ((b+η)/sigma P)) < δ := by
    have hd : (b+η)/sigma P - (b-η)/sigma P = δ / 2 := by
      unfold η
      field_simp
      ring
    have hh := cdf_lipschitz ((b+η)/sigma P) ((b-η)/sigma P)
    rw [hd, abs_of_pos (by positivity : 0 < δ / 2)] at hh
    linarith [(abs_le.mp hh).2]
  refine ⟨η, hη, ?_⟩
  filter_upwards [h.eventually_le_const hbound] with d hd
  have hsub : linearEvent d P (b+η) ⊆ linearEvent d P (b-η) := by
    intro w hw
    simp only [linearEvent, mem_setOf_eq] at hw ⊢
    linarith
  rw [measureReal_sdiff hsub (measurableSet_linearEvent _ _ _)]
  exact hd

/-- Stability of both moments is uniform for all events whose threshold
coefficients fit the same bound. -/
theorem perturbed_linear (hP : 0 < P) (b : ℝ) (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ d : ℕ in atTop, ∀ (E : Set (ℝ × Space d)), MeasurableSet E →
      ∀ c r s : ℝ, |c| + |r| + 2 * |s| ≤ ξ →
      (∀ w, w ∈ E ↔ b + a P * B w.2 + (c + r * B w.2 + s * (w.1 ^ 2 - 1)) ≤ w.1) →
      |(ρ[d]).real E - (1 - normalCDF (b / sigma P))| ≤ δ ∧
      |(∫ w in E, w.1 ∂ρ[d]) - density (b / sigma P) / sigma P| ≤ δ := by
  let ε := min (δ/2) ((δ/2)^2)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨η, hη, hn⟩ := narrow hP b (half_pos hε)
  refine ⟨η * (ε/2), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hn,
    (Metric.tendsto_nhds.mp (tendsto_linear_mass hP b)) _ (half_pos hδ),
    (Metric.tendsto_nhds.mp (tendsto_linear_first hP b)) _ (half_pos hδ)]
    with d hd hn hmass hfirst E hE c r s hc he
  rw [Real.dist_eq] at hmass hfirst
  let A := {w : ℝ × Space d | η ≤ |c + r * B w.2 + s * (w.1 ^ 2 - 1)|}
  have hA : (ρ[d]).real A ≤ ε/2 :=
    (mul_le_mul_iff_right₀ hη).mp ((displacement hd c r s η).trans hc)
  have hsub : E ∆ linearEvent d P b ⊆
      A ∪ (linearEvent d P (b-η) \ linearEvent d P (b+η)) := by
    intro w hw
    refine or_iff_not_imp_left.mpr fun hw' => ?_
    obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge (show ¬η ≤
      |c + r * B w.2 + s * (w.1 ^ 2 - 1)| from hw'))
    simp only [mem_symmDiff, he, linearEvent, mem_setOf_eq, Set.mem_sdiff] at hw ⊢
    rcases hw with ⟨hh, hk⟩ | ⟨hh, hk⟩ <;> constructor <;> linarith
  have hsd : (ρ[d]).real (E ∆ linearEvent d P b) ≤ ε :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add hA hn).trans_eq (add_halves ε)))
  have hs := measurableSet_linearEvent d P b
  constructor
  · have hh := abs_measureReal_sub_le_measureReal_symmDiff hE.nullMeasurableSet
      hs.nullMeasurableSet (μ := ρ[d])
    refine (abs_sub_le _ ((ρ[d]).real (linearEvent d P b)) _).trans ?_
    linarith only [hh.trans (hsd.trans (min_le_left _ _)), hmass]
  · have hi : Integrable (fun w : ℝ × Space d => w.1 ^ 2) ρ[d] :=
      axial_memLp.integrable_sq.comp_fst _
    have hsq : (∫ w : ℝ × Space d, w.1 ^ 2 ∂ρ[d]) = 1 := by
      rw [integral_fun_fst (fun x : ℝ => x ^ 2), axial_second, probReal_univ, one_smul]
    have hh := abs_setIntegral_sub_le measurable_fst hi hsq hE hs
    have hh' := Real.sqrt_le_iff.mpr ⟨(half_pos hδ).le, hsd.trans (min_le_right _ _)⟩
    refine (abs_sub_le _ (∫ w in linearEvent d P b, w.1 ∂ρ[d]) _).trans ?_
    linarith only [hh.trans hh', hfirst]

end AWGN.Ball
