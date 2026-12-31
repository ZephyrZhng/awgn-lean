import AWGN.Competition
import AWGN.Radial
import Mathlib.Probability.Moments.Basic

/-!
# Concentration for two independent noise vectors

The two signal-axis coordinates and the three squared lengths of interest
are controlled on a common event. Exponential Markov bounds for centered
chi-square variables give decay uniform in the dimension.
-/

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set WithLp
open scoped Real RealInnerProductSpace

namespace AWGN.Competition

open AWGN.Scalar

/-- The five simultaneous bounds used for the two competing caps. -/
def TypicalNoise (η : ℝ) {n : ℕ} (x : Space n × Space n) : Prop :=
  |axial x.1| / √(n : ℝ) ≤ η ∧ |axial x.2| / √(n : ℝ) ≤ η ∧
  |‖x.1‖ ^ 2 / (n : ℝ) - 1| ≤ η ∧ |‖x.2‖ ^ 2 / (n : ℝ) - 1| ≤ η ∧
  |‖x.1 + x.2‖ ^ 2 / (n : ℝ) - 2| ≤ η

theorem measurableSet_typicalNoise (η : ℝ) (n : ℕ) :
    MeasurableSet {x : Space n × Space n | TypicalNoise η x} := by
  have h := measurable_axial (n := n)
  simp only [TypicalNoise, setOf_and]
  repeat' first | apply MeasurableSet.inter | exact measurableSet_le (by fun_prop) measurable_const


variable {n : ℕ}

local notation "γ[" n "]" => stdGaussian (Space n)

/-- Two-sided exponential Markov inequality with an upper bound common
to the positive and negative exponential moments. -/
private theorem signed_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {s t v : ℝ} (hs : 0 ≤ s)
    (hp : mgf X μ s ∈ Ioc 0 (Real.exp v)) (hm : mgf X μ (-s) ∈ Ioc 0 (Real.exp v)) :
    μ.real {z | t < |X z|} ≤ 2 * Real.exp (-s * t + v) := by
  have hi {r : ℝ} (h : 0 < mgf X μ r) : Integrable (fun z => Real.exp (r * X z)) μ := by
    by_contra hf
    exact h.ne' (integral_undef hf)
  have hsub : {z | t < |X z|} ⊆ {z | t ≤ X z} ∪ {z | X z ≤ -t} := by
    intro z hz
    rcases lt_abs.mp (show t < |X z| from hz) with h | h
    · exact Or.inl h.le
    · exact Or.inr (by rw [mem_setOf_eq]; linarith)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul, Real.exp_add]
  refine add_le_add ((measure_ge_le_exp_mul_mgf t hs (hi hp.1)).trans ?_)
    ((measure_le_le_exp_mul_mgf (-t) (neg_nonpos.mpr hs) (hi hm.1)).trans ?_)
  · exact mul_le_mul_of_nonneg_left hp.2 (Real.exp_nonneg _)
  rw [neg_neg, mul_neg, neg_mul]
  exact mul_le_mul_of_nonneg_left hm.2 (Real.exp_nonneg _)

private theorem axial_mgf (n : ℕ) [NeZero n] (s : ℝ) :
    mgf axial γ[n] s = Real.exp (s ^ 2 / 2) := by
  have h : (γ[n]).map axial = gaussianReal 0 1 := by
    have heq : axial (n := n) = innerSL ℝ (pole n : Space n) := by
      ext z
      rw [← inner_pole, innerSL_apply_apply, real_inner_comm]
    rw [heq, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, norm_direction]
    simp
  simpa using mgf_gaussianReal h s

/-- Factor the moment of the centered sum of squares by coordinates. -/
private theorem centered_mgf (n : ℕ) {s : ℝ} (hs : s ≤ 1 / 4) :
    mgf (fun z => ‖z‖ ^ 2 - n) γ[n] s ∈ Ioc 0 (Real.exp (n * (4 * s ^ 2))) := by
  have heq (x : Fin n → ℝ) :
      ‖toLp 2 x‖ ^ 2 - (n : ℝ) = ∑ i, ((x i) ^ 2 - 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_sub_distrib]
    simp
  have h : mgf (fun z => ‖z‖ ^ 2 - n) γ[n] s =
      (∫ t, Real.exp (s * (t ^ 2 - 1)) ∂gaussianReal 0 1) ^ n := by
    rw [mgf, ← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [heq, Finset.mul_sum, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : ℝ) => Real.exp (s * (t ^ 2 - 1)))]
    simp
  have hb := Tangent.centered_square_mgf_bounds hs
  rw [h, Real.exp_nat_mul]
  exact ⟨pow_pos hb.1 _, pow_le_pow_left₀ hb.1.le hb.2 _⟩

/-- Gaussian deviation on the signal axis. -/
theorem axial_tail (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) :
    (γ[n]).real {z | δ < |axial z| / √(n : ℝ)} ≤ 2 * Real.exp (-(δ ^ 2 / 16 * n)) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let t := δ * √(n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hb : mgf axial γ[n] t ∈ Ioc 0 (Real.exp (t ^ 2 / 2)) := by
    rw [axial_mgf]
    exact ⟨Real.exp_pos _, le_rfl⟩
  have hb' : mgf axial γ[n] (-t) ∈ Ioc 0 (Real.exp (t ^ 2 / 2)) := by
    rw [axial_mgf, neg_sq]
    exact ⟨Real.exp_pos _, le_rfl⟩
  simp_rw [lt_div_iff₀ (show 0 < √(n : ℝ) by positivity)]
  apply (signed_markov (t := t) ht.le hb hb').trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have hsq : t ^ 2 = δ ^ 2 * n := by
    rw [show t = δ * √(n : ℝ) from rfl, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith [sq_nonneg t]

/-- Chi-square deviation by exponential Markov with `s = ±δ/8`. -/
theorem norm_sq_tail (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    (γ[n]).real {z | δ < |‖z‖ ^ 2 / (n : ℝ) - 1|} ≤ 2 * Real.exp (-(δ ^ 2 / 16 * n)) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := signed_markov (t := δ * n) (show 0 ≤ δ / 8 by positivity)
    (centered_mgf n (by linarith))
    (show mgf (fun z => ‖z‖ ^ 2 - n) γ[n] (-(δ / 8)) ∈
      Ioc 0 (Real.exp (n * (4 * (δ / 8) ^ 2))) from
      by simpa only [neg_sq] using centered_mgf n (show -(δ / 8) ≤ 1 / 4 by linarith))
  simp_rw [div_sub_one hn₀.ne', abs_div, abs_of_pos hn₀, lt_div_iff₀ hn₀]
  exact h.trans_eq (by ring_nf)

/-- Independent standard Gaussian vectors add to a standard Gaussian
vector scaled by the square root of two. -/
theorem sum_noise_law (n : ℕ) :
    ((γ[n]).prod γ[n]).map (fun x => x.1 + x.2) = (γ[n]).map (fun z => √2 • z) := by
  change γ[n] ∗ γ[n] = _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_map_smul, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < √2),
    ← Complex.ofReal_pow, ← Complex.ofReal_pow (√2 * ‖t‖), mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring_nf

private theorem sum_tail (hn : 0 < n) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ((γ[n]).prod γ[n]).real {x | 2 * δ < |‖x.1 + x.2‖ ^ 2 / (n : ℝ) - 2|} ≤
      2 * Real.exp (-(δ ^ 2 / 16 * n)) := by
  let S := {z : Space n | 2 * δ < |‖z‖ ^ 2 / (n : ℝ) - 2|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  change ((γ[n]).prod γ[n]).real ((fun x => x.1 + x.2) ⁻¹' S) ≤ _
  rw [← map_measureReal_apply (by fun_prop) hs, sum_noise_law,
    map_measureReal_apply (by fun_prop) hs]
  apply le_trans _ (norm_sq_tail hn hd hd')
  refine measureReal_mono ?_
  intro z hz
  change 2 * δ < |‖√2 • z‖ ^ 2 / (n : ℝ) - 2| at hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < √2), mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    show 2 * ‖z‖ ^ 2 / (n : ℝ) - 2 = 2 * (‖z‖ ^ 2 / n - 1) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp hz

/-- A finite-dimensional union bound before absorbing the constant in
the exponent. -/
theorem atypical_bound (hn : 0 < n) {δ η : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hη : 2 * δ ≤ η) :
    ((γ[n]).prod γ[n]).real {x | ¬ TypicalNoise η x} ≤
      10 * Real.exp (-(δ ^ 2 / 16 * n)) := by
  let A := {z : Space n | δ < |axial z| / √(n : ℝ)}
  let B := {z : Space n | δ < |‖z‖ ^ 2 / (n : ℝ) - 1|}
  let S := {x : Space n × Space n | 2 * δ < |‖x.1 + x.2‖ ^ 2 / (n : ℝ) - 2|}
  have hm : MeasurableSet (A ∪ B) := by
    have h := measurable_axial (n := n)
    exact (measurableSet_lt measurable_const (by fun_prop)).union
      (measurableSet_lt measurable_const (by fun_prop))
  have hsub : {x : Space n × Space n | ¬ TypicalNoise η x} ⊆
      Prod.fst ⁻¹' (A ∪ B) ∪ Prod.snd ⁻¹' (A ∪ B) ∪ S := by
    intro x
    contrapose!
    simp only [mem_union, mem_preimage, A, B, S, mem_setOf_eq, not_or, not_lt, not_not,
      TypicalNoise]
    rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
    have he : δ ≤ η := by linarith
    exact ⟨h₁.trans he, h₃.trans he, h₂.trans he, h₄.trans he, h₅.trans hη⟩
  have hsingle : (γ[n]).real (A ∪ B) ≤ 4 * Real.exp (-(δ ^ 2 / 16 * n)) := by
    apply (measureReal_union_le _ _).trans
    exact (add_le_add (axial_tail hn hd) (norm_sq_tail hn hd hd')).trans_eq (by ring)
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) (sum_tail hn hd hd')).trans
  rw [measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet,
    measurePreserving_snd.measureReal_preimage hm.nullMeasurableSet]
  linarith only [hsingle]

/-- Any fixed tolerance works. The rate and the cutoff may depend on the
tolerance, independently of the size of the code. -/
theorem typical_noise {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop,
      ((γ[n]).prod γ[n]).real {x | ¬ TypicalNoise η x} ≤ Real.exp (-(κ * n)) := by
  let δ := min (η / 2) 1
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2 * δ ≤ η := by unfold δ; linarith [min_le_left (η / 2) 1]
  let κ := δ ^ 2 / 32
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (10 / κ)] with n hn hlarge
  apply (atypical_bound hn hd (min_le_right _ _) he).trans
  have hh : 10 ≤ Real.exp (κ * n) := by
    linarith [(div_le_iff₀' hk).mp hlarge, Real.add_one_le_exp (κ * n)]
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold κ
  linarith

end AWGN.Competition
