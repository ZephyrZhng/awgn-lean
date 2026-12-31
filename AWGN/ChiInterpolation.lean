import AWGN.ChiMoments
import AWGN.Smooth2
import AWGN.StudentFunctions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gaussian interpolation for a standardized chi-square variable

For `Y_r = √r B + √(1-r) G`, integrate by parts first in the two independent
variables, then once more in `B`. Subtracting the explicit primitive of the
leading derivative leaves a uniformly small derivative on the open interval.
The mean value theorem only needs continuity at the endpoints.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real
open AWGN.Scalar (B)

namespace AWGN.Chi

variable {d : ℕ} {f f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} {K r : ℝ}
local notation "γ" => gaussianReal 0 1
local notation "γ[" d "]" => stdGaussian (Space d)
local notation "ρ[" d "]" => Measure.prod γ[d] γ

theorem integrable_B (d : ℕ) : Integrable (B (d := d)) γ[d] :=
  ((integrable_norm_pow d 2).sub (integrable_const _)).div_const _

theorem integral_B_sq (hd : 0 < d) :
    (∫ z : Space d, B z ^ 2 ∂γ[d]) = 1 := by
  simp_rw [B, div_pow, integral_div, variance_sq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*d)]
  exact div_self (by positivity)

theorem abs_B_le (hd : 0 < d) :
    (∫ z : Space d, |B z| ∂γ[d]) ≤ 1 := by
  have hi : Integrable (fun z : Space d => B z ^ 2) γ[d] := by
    simp_rw [B, div_pow]
    exact (integrable_centered_pow d 2).div_const _
  have h := integral_mono (integrable_B d).abs
    (((integrable_const (1 : ℝ)).add hi).div_const 2)
    (fun z => show |B z| ≤ (1 + B z ^ 2) / 2 by nlinarith [sq_abs (B z), sq_nonneg (|B z| - 1)])
  simp only [Pi.add_apply, integral_div, integral_add (integrable_const _) hi,
    integral_const, probReal_univ, one_smul, integral_B_sq hd] at h
  linarith

private theorem int_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {Z : X → ℝ} (hZ : Continuous f) (hM : Measurable Z)
    (hb : ∀ x, |f x| ≤ K) : Integrable (fun w => f (Z w)) μ :=
  Integrable.of_bound (hZ.measurable.comp hM).aestronglyMeasurable K
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _))

private theorem int_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Z Y : X → ℝ} (hY : Integrable Y μ) (hZ : Measurable Z) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ K) : Integrable (fun w => Y w * f (Z w)) μ :=
  hY.mul_bdd (hc.measurable.comp hZ).aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _))

private theorem chi_split (hd : 0 < d) (hc : Continuous f) (hb : ∀ x, |f x| ≤ K) :
    (∫ z : Space d, ‖z‖ ^ 2 * f (B z) ∂γ[d]) =
      √(2*d) * (∫ z : Space d, B z * f (B z) ∂γ[d]) + d * (∫ z : Space d, f (B z) ∂γ[d]) := by
  have hm : Measurable (B (d := d)) := by unfold B; fun_prop
  have hi := int_mul (integrable_B d) hm hc hb
  have hj := int_bounded (μ := γ[d]) hc hm hb
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul _) (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  unfold B
  field_simp
  ring

/-- Integration by parts for the standardized squared radius. -/
theorem standardized_ibp (hd : 0 < d) (hd₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (hc₁ : Continuous f₁) (hb : ∀ x, |f x| ≤ K) (hb₁ : ∀ x, |f₁ x| ≤ K) :
    (∫ z : Space d, B z * f (B z) ∂γ[d]) =
      (∫ z : Space d, f₁ (B z) ∂γ[d]) +
        √(2/(d : ℝ)) * ∫ z : Space d, B z * f₁ (B z) ∂γ[d] := by
  have hm : Measurable (B (d := d)) := by unfold B; fun_prop
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd₁ x).continuousAt
  let S := √(2 * (d : ℝ))
  let F := fun x : ℝ => f ((x-d)/S)
  let G := fun x : ℝ => f₁ ((x-d)/S) / S
  have hder (x : ℝ) : HasDerivAt F (G x) x := by
    simpa [F, G, Function.comp_def, div_eq_mul_inv] using!
      (hd₁ _).comp x (((hasDerivAt_id' x).sub_const (d : ℝ)).div_const S)
  have hy : Integrable (fun z : Space d => ‖z‖ ^ 2 * G (‖z‖ ^ 2)) γ[d] := by
    simp only [G, ← mul_div_assoc]
    exact (int_mul (integrable_norm_pow d 2) hm hc₁ hb₁).div_const S
  have hi := int_bounded (μ := γ[d]) hc hm hb
  have hx := int_mul (integrable_norm_pow d 2) hm hc hb
  have h := integration_by_parts d hder (by unfold G; fun_prop)
    hi hx hy
  change (∫ z : Space d, ‖z‖ ^ 2 * f (B z) ∂γ[d]) =
    d * (∫ z : Space d, f (B z) ∂γ[d]) +
      2 * (∫ z : Space d, ‖z‖ ^ 2 * (f₁ (B z) / S) ∂γ[d]) at h
  simp_rw [← mul_div_assoc, integral_div, chi_split hd hc hb, chi_split hd hc₁ hb₁] at h
  have hs : 0 < S := by unfold S; positivity
  have hs' : S ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hcoeff : √(2/(d : ℝ)) = 2 / S := by
    unfold S
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    field_simp
    norm_num
  rw [hcoeff]
  apply mul_left_cancel₀ hs.ne'
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs.ne']
  field_simp [S] at h
  apply mul_left_cancel₀ hs.ne'
  simp only [← show S = √(2 * (d : ℝ)) from rfl] at h
  linear_combination h - (∫ z : Space d, f₁ (B z) ∂γ[d]) * hs'

private def mix (r : ℝ) (w : Space d × ℝ) : ℝ :=
  √r * B w.1 + √(1-r) * w.2

private def path (d : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ w, f (mix r w) ∂ρ[d]

private def weighted (d : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ w, B w.1 * f (mix r w) ∂ρ[d]

private theorem int_B_fst (d : ℕ) : Integrable (fun w : Space d × ℝ => B w.1) ρ[d] :=
  measurePreserving_fst.integrable_comp_of_integrable (integrable_B d)

private theorem int_G_snd (d : ℕ) : Integrable (fun w : Space d × ℝ => w.2) ρ[d] :=
  measurePreserving_snd.integrable_comp_of_integrable IsGaussian.integrable_id

private theorem mix_meas (d : ℕ) (r : ℝ) : Measurable (mix (d := d) r) := by
  unfold mix B
  fun_prop

private theorem weighted_bound (hd : 0 < d) (hc : Continuous f)
    (hb : ∀ x, |f x| ≤ K) (r : ℝ) : |weighted d f r| ≤ K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb 0)
  rw [weighted, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := int_mul (int_B_fst d) (mix_meas d r) hc hb
  refine (integral_mono hi.norm ((int_B_fst d).abs.mul_const K) (fun w => ?_)).trans ?_
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  · rw [integral_mul_const, integral_fun_fst (fun z : Space d => |B z|), probReal_univ, one_smul]
    exact mul_le_of_le_one_left hK (abs_B_le hd)

private theorem weighted_eq_path (hd : 0 < d) (hr : r ≤ 1)
    (hd₁ : ∀ x, HasDerivAt f (f₁ x) x) (hc₁ : Continuous f₁)
    (hb : ∀ x, |f x| ≤ K) (hb₁ : ∀ x, |f₁ x| ≤ K) :
    weighted d f r = √r * (path d f₁ r + √(2/(d : ℝ)) * weighted d f₁ r) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd₁ x).continuousAt
  have hi := int_mul (int_B_fst d) (mix_meas d r) hc hb
  have hj := int_bounded (μ := ρ[d]) hc₁ (mix_meas d r) hb₁
  have hk := int_mul (int_B_fst d) (mix_meas d r) hc₁ hb₁
  rw [weighted, path, weighted, integral_prod_symm _ hi, integral_prod_symm _ hj,
    integral_prod_symm _ hk, ← integral_const_mul,
    ← integral_add hj.integral_prod_right (hk.integral_prod_right.const_mul _),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  let F := fun x => f (√r * x + √(1-r) * g)
  let G := fun x => √r * f₁ (√r * x + √(1-r) * g)
  have hder (x : ℝ) : HasDerivAt F (G x) x := by
    simpa [F, G, Function.comp_def, mul_comm] using!
      (hd₁ _).comp x (((hasDerivAt_id' x).const_mul (√r)).add_const (√(1-r) * g))
  have hG (x : ℝ) : |G x| ≤ K := by
    rw [show G x = _ from rfl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr hr)).trans (hb₁ _)
  have h := standardized_ibp hd hder (by unfold G; fun_prop) (fun _ => hb _) hG
  simp only [F, G, mul_left_comm (B _) (√r), integral_const_mul] at h
  simp only [mix]
  refine h.trans ?_
  ring

private theorem gaussian_side (d : ℕ) (r : ℝ) (hd₁ : ∀ x, HasDerivAt f (f₁ x) x)
    (hc₁ : Continuous f₁) (hb : ∀ x, |f x| ≤ K) (hb₁ : ∀ x, |f₁ x| ≤ K) :
    (∫ w, w.2 * f (mix r w) ∂ρ[d]) = √(1-r) * path d f₁ r := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd₁ x).continuousAt
  have hi := int_mul (int_G_snd d) (mix_meas d r) hc hb
  have hj := int_bounded (μ := ρ[d]) hc₁ (mix_meas d r) hb₁
  have hk := int_bounded (μ := ρ[d]) hc (mix_meas d r) hb
  rw [path, integral_prod _ hi, integral_prod _ hj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae, hj.prod_right_ae, hk.prod_right_ae] with z hz hz' hz''
  rw [← integral_const_mul]
  symm
  apply Gaussian.gaussian_integration_by_parts _ hz'' (hz'.const_mul _) hz
  intro t
  simpa [mix, Function.comp_def, mul_comm] using!
    (hd₁ _).comp t (((hasDerivAt_id' t).const_mul (√(1-r))).const_add (√r * B z))

private theorem path_zero (d : ℕ) (f : ℝ → ℝ) :
    path d f 0 = ∫ x, f x ∂γ := by
  simp [path, mix, integral_fun_snd]

private theorem path_one (d : ℕ) (f : ℝ → ℝ) :
    path d f 1 = ∫ z : Space d, f (B z) ∂γ[d] := by
  simpa [path, mix] using (integral_fun_fst (μ := γ[d]) (ν := γ) (fun z => f (B z)))

private theorem path_continuous (d : ℕ) (hc : Continuous f) (hb : ∀ x, |f x| ≤ K) :
    Continuous (path d f) := by
  refine continuous_of_dominated (F := fun t w => f (mix t w))
    (fun t => (hc.measurable.comp (mix_meas d t)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (hb _))
    (integrable_const K) (ae_of_all _ fun _ => ?_)
  unfold mix
  fun_prop

private def speed (r : ℝ) (w : Space d × ℝ) : ℝ :=
  B w.1 / (2 * √r) - w.2 / (2 * √(1-r))

private theorem mix_deriv {t : ℝ} (ht : 0 < t) (ht' : t < 1) (w : Space d × ℝ) :
    HasDerivAt (fun x => mix x w) (speed t w) t := by
  have h := (((hasDerivAt_id' t).sqrt ht.ne').mul_const (B w.1)).add
    ((((hasDerivAt_id' t).const_sub 1).sqrt (sub_pos.mpr ht').ne').mul_const w.2)
  convert! h using 1
  unfold speed
  ring

private theorem speed_bound {a b t : ℝ} (ha : 0 < a) (hb : b < 1)
    (ht : t ∈ Icc a b) (w : Space d × ℝ) :
    |speed t w| ≤ |B w.1| / (2 * √a) + |w.2| / (2 * √(1-b)) := by
  unfold speed
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * √t),
    abs_of_nonneg (by positivity : 0 ≤ 2 * √(1-t))]
  have hb' := sub_pos.mpr hb
  exact add_le_add
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1) (by norm_num)))
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left ht.2 _)) (by norm_num)))

private theorem Smooth2.cont (h : Smooth2 f f₁ f₂ K) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt

private theorem Smooth2.cont₁ (h : Smooth2 f f₁ f₂ K) : Continuous f₁ :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv₁ x).continuousAt

private theorem Smooth2.nonneg (h : Smooth2 f f₁ f₂ K) : 0 ≤ K :=
  (abs_nonneg _).trans (h.bound 0)

private theorem path_deriv_raw (d : ℕ) (h : Smooth2 f f₁ f₂ K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (path d f) (∫ w, speed r w * f₁ (mix r w) ∂ρ[d]) r := by
  obtain ⟨a, ha, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hb⟩ := exists_between hr.2
  let F := fun t (w : Space d × ℝ) => f (mix t w)
  let D := fun t (w : Space d × ℝ) => speed t w * f₁ (mix t w)
  let M := fun w : Space d × ℝ =>
    (|B w.1| / (2 * √a) + |w.2| / (2 * √(1-b))) * K
  have hm : Integrable M ρ[d] :=
    (((int_B_fst d).abs.div_const _).add ((int_G_snd d).abs.div_const _)).mul_const _
  have hD : AEStronglyMeasurable (D r) ρ[d] := by
    have hc := h.cont₁
    unfold D speed mix B
    fun_prop
  have hbnd : ∀ᵐ w ∂ρ[d], ∀ t ∈ Icc a b, ‖D t w‖ ≤ M w := by
    filter_upwards with w t ht
    unfold D
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (speed_bound ha hb ht w) (h.bound₁ _) (abs_nonneg _)
      ((abs_nonneg _).trans (speed_bound ha hb ht w))
  have hd : ∀ᵐ w ∂ρ[d], ∀ t ∈ Icc a b, HasDerivAt (fun s => F s w) (D t w) t := by
    filter_upwards with w t ht
    simpa [Function.comp_def, F, D, mul_comm] using!
      (h.deriv _).comp t (mix_deriv (ha.trans_le ht.1) (ht.2.trans_lt hb) w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Icc_mem_nhds har hrb)
    (Eventually.of_forall fun t => (h.cont.measurable.comp (mix_meas d t)).aestronglyMeasurable)
    (int_bounded h.cont (mix_meas d r) h.bound) hD hbnd hm hd).2

/-- On the interpolation path the Gaussian terms cancel, leaving one
factor of the standardized squared radius. -/
private theorem path_deriv (hd : 0 < d) (h : Smooth2 f f₁ f₂ K) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (path d f) (√(2/(d : ℝ)) / 2 * weighted d f₂ r) r := by
  have h₁ := int_mul (int_B_fst d) (mix_meas d r) h.cont₁ h.bound₁
  have h₂ := int_mul (int_G_snd d) (mix_meas d r) h.cont₁ h.bound₁
  have hder := path_deriv_raw d h hr
  simp only [speed, sub_mul, div_mul_eq_mul_div] at hder
  rw [integral_sub (h₁.div_const _) (h₂.div_const _), integral_div, integral_div,
    gaussian_side d r h.deriv₁ h.cont₂ h.bound₁ h.bound₂] at hder
  have hB := weighted_eq_path hd hr.2.le h.deriv₁ h.cont₂ h.bound₁ h.bound₂
  unfold weighted at hB
  rw [hB] at hder
  have hs := Real.sqrt_pos.mpr hr.1
  have ht := Real.sqrt_pos.mpr (sub_pos.mpr hr.2)
  convert! hder using 1
  unfold weighted
  field_simp
  ring

private theorem path_bound (hd : 0 < d) (h : Smooth2 f f₁ f₂ K) (hr : r ∈ Icc (0 : ℝ) 1) :
    |path d f r - path d f 0| ≤ √(2/(d : ℝ)) * K / 2 := by
  have hK := h.nonneg
  rcases hr.1.eq_or_lt with e | hr₀
  · rw [← e, sub_self, abs_zero]
    positivity
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (path d f)
    (fun t => √(2/(d : ℝ)) / 2 * weighted d f₂ t) hr₀
    (path_continuous d h.cont h.bound).continuousOn
    (fun t ht => path_deriv hd h ⟨ht.1, ht.2.trans_le hr.2⟩)
  rw [sub_zero, eq_div_iff hr₀.ne'] at he
  rw [← he, abs_mul, abs_of_pos hr₀, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √(2/(d : ℝ)) / 2)]
  refine (mul_le_of_le_one_right (by positivity) hr.2).trans ?_
  exact (mul_le_mul_of_nonneg_left (weighted_bound hd h.cont₂ h.bound₂ t)
    (by positivity : 0 ≤ √(2/(d : ℝ)) / 2)).trans_eq (by ring)

/-- Zeroth-order approximation for a test function with two bounded derivatives. -/
theorem coarse (hd : 0 < d) (h : Smooth2 f f₁ f₂ K) :
    |(∫ z : Space d, f (B z) ∂γ[d]) - (∫ x, f x ∂γ)| ≤ √(2/(d : ℝ)) * K / 2 := by
  rw [← path_one d f, ← path_zero d f]
  exact path_bound hd h ⟨zero_le_one, le_rfl⟩

/-- Subtract the antiderivative of the leading term in the interpolation derivative. -/
private theorem corrected_deriv (hd : 0 < d) (h : Smooth2 f f₁ f₂ K)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : Smooth2 f₃ f₄ f₅ K)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    let c := √(2/(d : ℝ))
    HasDerivAt (fun t => path d f t - c / 3 * (t * √t) * path d f₃ 0)
      (c / 2 * √r * (path d f₃ r - path d f₃ 0 + c * weighted d f₃ r)) r := by
  have hs : HasDerivAt (fun t : ℝ => t * √t) (3 / 2 * √r) r := by
    have hpos := Real.sqrt_pos.mpr hr.1
    convert! (hasDerivAt_id' r).mul ((hasDerivAt_id' r).sqrt hr.1.ne') using 1
    field_simp
    nlinarith [Real.sq_sqrt hr.1.le]
  have hder := path_deriv hd h hr
  rw [weighted_eq_path hd hr.2.le h₂ h₃.cont h.bound₂ h₃.bound] at hder
  convert! hder.sub (((hs.const_mul (√(2/(d : ℝ)) / 3))).mul_const (path d f₃ 0)) using 1
  ring

/-- First-order chi-square correction, with a uniform error estimate. -/
theorem fine (hd : 0 < d) (h : Smooth2 f f₁ f₂ K)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : Smooth2 f₃ f₄ f₅ K) :
    |(∫ z : Space d, f (B z) ∂γ[d]) - (∫ x, f x ∂γ) -
      √(2/(d : ℝ)) / 3 * (∫ x, f₃ x ∂γ)| ≤ 2 * K / d := by
  let c := √(2/(d : ℝ))
  let F := fun t => path d f t - c / 3 * (t * √t) * path d f₃ 0
  let D := fun t => c / 2 * √t * (path d f₃ t - path d f₃ 0 + c * weighted d f₃ t)
  have hK := h.nonneg
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hF : Continuous F := by
    have hp := path_continuous d h.cont h.bound
    unfold F
    fun_prop
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one hF.continuousOn
    (fun _ ht => corrected_deriv hd h h₂ h₃ ht)
  have he' : D t = path d f 1 - path d f 0 - c / 3 * path d f₃ 0 := by
    rw [he]
    simp [F]
    ring
  rw [← path_one d f, ← path_zero d f, ← path_zero d f₃, ← he']
  have hb : |path d f₃ t - path d f₃ 0 + c * weighted d f₃ t| ≤ c * K / 2 + c * K := by
    refine (abs_add_le _ _).trans (add_le_add (path_bound hd h₃ ⟨ht.1.le, ht.2.le⟩) ?_)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (weighted_bound hd h₃.cont h₃.bound t) hc
  unfold D
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c / 2 * √t)]
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr ht.2.le))
    hb (abs_nonneg _) (by positivity)).trans ?_
  calc
    c / 2 * (c * K / 2 + c * K) ≤ c ^ 2 * K := by
      linarith [mul_nonneg (sq_nonneg c) hK]
    _ = 2 * K / d := by
      unfold c
      rw [Real.sq_sqrt (by positivity)]
      ring

end AWGN.Chi
