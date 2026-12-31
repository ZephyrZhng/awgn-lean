import AWGN.CapDensity
import AWGN.ConeWeight

/-!
# Radius under an exponential tilt

Polar coordinates give the tilted radial density up to normalization.
Integration by parts around its mode bounds the squared deviation in
the original radius scale by one. The resulting estimate on the mean
is uniform in the tilt and controls the logarithmic derivative of the
angular likelihood.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace AWGN.Strong
open Cone

variable {n d : ℕ} {b m q x : ℝ}

local notation "γ[" n "]" => stdGaussian (Space n)

/-- Unnormalized tilted density for the original (unscaled) radius in
dimension `d + 1`. -/
private def radial (d : ℕ) (b y : ℝ) := y ^ d * Real.exp (-y ^ 2 / 2 + b * y)

private theorem radial_deriv (d : ℕ) (b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radial d b) ((d / y - y + b) * radial d b y) y := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ d) (d / y * y ^ d) y := by
    convert! (hasDerivAt_id' y).fun_pow d using 1
    cases d with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
  have he := (((((hasDerivAt_id' y).fun_pow 2).neg.div_const 2).add
    ((hasDerivAt_id' y).const_mul b))).exp
  convert! hd.mul he using 1
  simp only [radial, Pi.add_apply, Pi.neg_apply]
  ring

/-- The endpoint term at zero vanishes and the one at `T ≥ m` has favorable
sign. Retaining a finite upper endpoint avoids assuming decay of derivatives
at infinity. -/
private theorem tilted_variance (hd : 0 < d) (hm : 0 < m)
    (hmode : m ^ 2 = b * m + d) {T : ℝ} (hT : m ≤ T) :
    (∫ y in (0 : ℝ)..T, ((y - m) ^ 2 - 1) * radial d b y) ≤ 0 := by
  let f := radial d b
  let g := fun y ↦ ((y - m) ^ 2 - 1) * f y
  let F := fun y ↦ (y - m) * f y + ∫ t in (0 : ℝ)..y, g t
  have hf : Continuous f := by unfold f radial; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hF : Continuous F := ((continuous_id'.sub continuous_const).mul hf).add
    (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable _ _) _)
  have hD (y : ℝ) (hy : 0 < y) :
      HasDerivAt F (-((y - m) ^ 2 * (d : ℝ) / (y * m)) * f y) y := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 y)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hp := ((hasDerivAt_id' y).sub_const m).mul (radial_deriv d b hy)
    convert! hp.add hi using 1
    dsimp only [g, f]
    field_simp
    linear_combination (y - m) * y * radial d b y * hmode
  have hanti : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) hF.continuousOn
      (fun y hy ↦ (hD y (by simpa using hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 < y := by simpa using hy
    apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    unfold f radial
    positivity
  have he := hanti (self_mem_Ici) (show T ∈ Ici (0 : ℝ) from hm.le.trans hT)
    (hm.le.trans hT)
  have h0 : f 0 = 0 := by simp [f, radial, zero_pow hd.ne']
  have hpos : 0 ≤ (T - m) * f T := by
    have ht := hm.trans_le hT
    exact mul_nonneg (sub_nonneg.mpr hT) (by unfold f radial; positivity)
  simp only [F, h0, mul_zero, intervalIntegral.integral_same, zero_add] at he
  exact (le_add_of_nonneg_left hpos).trans he

private theorem tilted_mean (hd : 0 < d) (hm : 0 < m) (hmode : m ^ 2 = b * m + d)
    (hi : IntegrableOn (radial d b) (Ioi 0))
    (hi' : IntegrableOn (fun y ↦ y * radial d b y) (Ioi 0)) :
    |(∫ y in Ioi (0 : ℝ), y * radial d b y) - m * ∫ y in Ioi (0 : ℝ), radial d b y| ≤
      ∫ y in Ioi (0 : ℝ), radial d b y := by
  let f := radial d b
  have hf : Continuous f := by unfold f radial; fun_prop
  have hT := intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id
  have hT' := intervalIntegral_tendsto_integral_Ioi _ hi' tendsto_id
  apply le_of_tendsto_of_tendsto (hT'.sub (hT.const_mul m)).abs hT
  filter_upwards [eventually_ge_atTop m] with T hTm
  have h0 := hm.trans_le hTm
  have aux (a : ℝ) (ha : a ^ 2 = 1) :
      a * ((∫ y in (0 : ℝ)..T, y * f y) - m * ∫ y in (0 : ℝ)..T, f y) ≤
        ∫ y in (0 : ℝ)..T, f y := by
    have h1 : Continuous (fun y ↦ y * f y) := by fun_prop
    have hle : (∫ y in (0 : ℝ)..T, 2 * a * (y * f y) - (2 * a * m + 2) * f y) ≤ 0 := by
      refine (intervalIntegral.integral_mono_on h0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold radial; fun_prop) _ _) ?_).trans
        (tilted_variance hd hm hmode hTm)
      intro y hy
      have hfy : 0 ≤ f y := by have := hy.1; unfold f radial; positivity
      change 2 * a * (y * f y) - (2 * a * m + 2) * f y ≤ ((y - m) ^ 2 - 1) * f y
      have hsq : 2 * a * y - (2 * a * m + 2) ≤ (y - m) ^ 2 - 1 := by
        nlinarith only [sq_nonneg (y - m - a), ha]
      simpa only [sub_mul, mul_assoc] using mul_le_mul_of_nonneg_right hsq hfy
    rw [intervalIntegral.integral_sub ((h1.intervalIntegrable _ _).const_mul _)
        ((hf.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    linarith
  rw [abs_le']
  exact ⟨by simpa [f] using aux 1 (by norm_num), by simpa [f] using aux (-1) (by norm_num)⟩

private def polarFactor (n : ℕ) : ℝ :=
  n * ((volume : Measure (Space n)).real (Metric.ball 0 1) * (√(2 * Real.pi))⁻¹ ^ n)

private theorem polar_integral [NeZero n] (b : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f ‖z‖ * Real.exp (b * ‖z‖) ∂γ[n]) =
      polarFactor n * ∫ y in Ioi (0 : ℝ), f y * radial (n - 1) b y := by
  let h := fun y : ℝ ↦ (√(2 * Real.pi))⁻¹ ^ n * Real.exp (-y ^ 2 / 2) * (f y * Real.exp (b * y))
  rw [integral_stdGaussian_eq _ (by fun_prop), integral_fun_norm_addHaar volume h,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, polarFactor]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  dsimp only [h, radial, smul_eq_mul]
  rw [Real.exp_add]
  ring

private theorem radius_moment_pos (n : ℕ) [NeZero n] (b : ℝ) :
    0 < ∫ z, ‖z‖ * Real.exp (b * ‖z‖) ∂γ[n] := by
  have hi : Integrable (fun z : Space n ↦ ‖z‖ * Real.exp (b * ‖z‖)) γ[n] := by
    apply (integrable_exp_norm n (b + 1)).mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity), add_mul, one_mul, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖z‖])
      (Real.exp_nonneg _)
  have hpos : ∀ᵐ z ∂γ[n], 0 < ‖z‖ * Real.exp (b * ‖z‖) :=
    (gaussian_ne_zero_ae n).mono fun z hz ↦ mul_pos (norm_pos_iff.mpr hz) (Real.exp_pos _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae (hpos.mono fun _ h ↦ h.le)) ?_
  intro h
  have he := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hi).mp h.symm
  obtain ⟨z, hz, hz'⟩ := (hpos.and he).exists
  exact hz.ne' hz'

private def mass (n : ℕ) (b : ℝ) := ∫ z, Real.exp (b * ‖z‖) ∂γ[n]
private def first (n : ℕ) (b : ℝ) := ∫ z, ‖z‖ * Real.exp (b * ‖z‖) ∂γ[n]

private theorem mass_pos (n : ℕ) (b : ℝ) : 0 < mass n b :=
  mgf_pos (X := fun z : Space n ↦ ‖z‖) (t := b) (integrable_exp_norm n b)

private theorem tilted_radius (hn : 2 ≤ n) (hm : 0 < m) (hmode : m ^ 2 = b * m + (n - 1 : ℕ)) :
    |first n b / mass n b - m| ≤ 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have hw := polar_integral (n := n) b (fun _ ↦ 1) measurable_const
  simp only [one_mul] at hw
  have hy := polar_integral (n := n) b (fun y ↦ y) measurable_id'
  have hi : IntegrableOn (radial (n - 1) b) (Ioi 0) := by
    by_contra h
    rw [integral_undef h, mul_zero] at hw
    exact (mass_pos n b).ne' hw
  have hi' : IntegrableOn (fun y ↦ y * radial (n - 1) b y) (Ioi 0) := by
    by_contra h
    rw [integral_undef h, mul_zero] at hy
    exact (radius_moment_pos n b).ne' hy
  have hpf : 0 ≤ polarFactor n := by unfold polarFactor; positivity
  have h := mul_le_mul_of_nonneg_left (tilted_mean (by omega) hm hmode hi hi') hpf
  rw [div_sub' (mass_pos n b).ne', abs_div, abs_of_pos (mass_pos n b),
    div_le_iff₀ (mass_pos n b), one_mul]
  unfold first mass
  rw [hy, hw]
  rw [← abs_of_nonneg hpf] at h
  rw [← abs_mul, abs_of_nonneg hpf] at h
  convert! h using 2
  ring

/-- The asymptotic radial mode in units of `√n`. -/
def radius (q x : ℝ) : ℝ := (√q * x + √(q * x ^ 2 + 4)) / 2

private theorem radius_error (hn : 2 ≤ n) (hq : 0 < q) (hx : 0 ≤ x) :
    |first n (√(n * q) * x) / mass n (√(n * q) * x) - √n * radius q x| ≤ 2 := by
  let b := √(n * q) * x
  let D := b ^ 2 + 4 * ((n : ℝ) - 1)
  let m := (b + √D) / 2
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : 0 < D := by unfold D; nlinarith [sq_nonneg b]
  have hb : 0 ≤ b := by unfold b; positivity
  have hm : 0 < m := by unfold m; positivity
  have hmode : m ^ 2 = b * m + (n - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    unfold m
    have hd := Real.sq_sqrt hD.le
    unfold D at *
    linarith
  have he : √n * radius q x = (b + √(D + 4)) / 2 := by
    have hD' : D + 4 = n * (q * x ^ 2 + 4) := by
      unfold D b
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [radius, hD', Real.sqrt_mul (Nat.cast_nonneg n)]
    unfold b
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    ring
  have hdiff : |m - √n * radius q x| ≤ 1 := by
    have h1 := Real.sqrt_le_sqrt (show D ≤ D + 4 by linarith)
    have h2 : √(D + 4) ≤ √D + 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt hD.le, Real.sqrt_nonneg D]⟩
    rw [he, abs_le]
    unfold m
    constructor <;> linarith
  exact (abs_sub_le _ m _).trans ((add_le_add (tilted_radius hn hm hmode) hdiff).trans
    (by norm_num))

private theorem normalized_deriv (hn : 0 < n) (x : ℝ) :
    deriv (weight n q) x / (n * weight n q x) =
      √q / √n * (first n (√(n * q) * x) / mass n (√(n * q) * x)) := by
  have hs : integrableExpSet (fun z : Space n ↦ ‖z‖) γ[n] = univ :=
    eq_univ_of_forall (integrable_exp_norm n)
  have hd : HasDerivAt (mass n) (first n (√(n * q) * x)) (√(n * q) * x) :=
    hasDerivAt_mgf (X := fun z : Space n ↦ ‖z‖) (μ := γ[n])
      (by rw [hs, interior_univ]; exact mem_univ _)
  have hw : weight n q = fun y ↦ Real.exp (-(n * q) / 2) * mass n (√(n * q) * y) := by
    ext y
    simp only [weight, mass, mul_right_comm (√(n * q)) _ y]
  have d := (hd.comp x ((hasDerivAt_id' x).const_mul √(n * q))).const_mul
    (Real.exp (-(n * q) / 2))
  simp only [Function.comp_apply] at d
  rw [hw, d.deriv]
  have h := mass_pos n (√(n * q) * x)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp
  rw [Real.sqrt_mul hn'.le]
  ring_nf
  rw [Real.sq_sqrt hn'.le]
  ring

/-- Quantitative uniform derivative estimate for the tilted angular weight.
The bound holds on the entire nonnegative half-line. -/
theorem weight_deriv_error (hn : 2 ≤ n) (hq : 0 < q) (hx : 0 ≤ x) :
    |deriv (weight n q) x / (n * weight n q x) - √q * radius q x| ≤ 2 * √q / √n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [normalized_deriv (by omega)]
  have h := mul_le_mul_of_nonneg_left (radius_error hn hq hx)
    (show 0 ≤ √q / √n by positivity)
  rw [← abs_of_nonneg (show 0 ≤ √q / √n by positivity), ← abs_mul] at h
  rw [abs_of_nonneg (show 0 ≤ √q / √n by positivity)] at h
  rw [mul_sub, ← mul_assoc (√q / √n) √n, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn').ne'] at h
  exact h.trans_eq (by ring)

theorem weight_deriv_uniform (hq : 0 < q) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0 : ℝ) 1,
      |deriv (weight n q) x / (n * weight n q x) - √q * radius q x| < δ := by
  intro δ hδ
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (2 * √q)
  filter_upwards [eventually_ge_atTop 2, h.eventually (gt_mem_nhds hδ)] with n hn hn' x hx
  exact (weight_deriv_error hn hq hx.1).trans_lt hn'

end AWGN.Strong
