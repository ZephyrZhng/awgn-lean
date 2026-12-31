import AWGN.Channel
import AWGN.Sphere

/-!
# The scalar reduction for the angular statistic

The random variables here all live on the same Euclidean Gaussian space.
The reduction uses monotonicity to compare two neighboring thresholds, with
no assumption of an inverse or differentiability of the cap-area function.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real RealInnerProductSpace

namespace AWGN.Scalar

open AWGN.Channel

variable {n : ℕ} {P ε : ℝ}

/-! ## The two statistics of the Gaussian noise -/

/-- The projection on the signal axis. The dimension-zero value is unused. -/
def axial (Z : Space n) : ℝ :=
  if h : 0 < n then Z ⟨0, h⟩ else 0

/-- Sum of squares of the remaining `n - 1` coordinates. -/
def residual (Z : Space n) : ℝ :=
  ∑ i : Fin n, if i.val = 0 then 0 else Z i ^ 2

/-- The cosine of the angle between the first axis and the output. -/
def cosine (P : ℝ) (Z : Space n) : ℝ :=
  (√(n * P) + axial Z) / √((√(n * P) + axial Z) ^ 2 + residual Z)

/-- The information statistic `T` in the paper. -/
def angular (P : ℝ) (Z : Space n) : ℝ :=
  -Real.log (capArea n (cosine P Z))

/-- The noncentral Student statistic `U`. -/
def student (P : ℝ) (Z : Space n) : ℝ :=
  (√(n * P) + axial Z) / √(residual Z / (n - 1 : ℝ))

theorem measurable_axial : Measurable (axial (n := n)) := by
  unfold axial
  by_cases hn : 0 < n
  · simp only [dif_pos hn]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).measurable
  · simp [hn, measurable_const]

theorem measurable_residual : Measurable (residual (n := n)) := by
  unfold residual
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · simp [hi, measurable_const]
  · simp only [if_neg hi]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.pow_const 2

theorem measurable_angular (P : ℝ) : Measurable (angular (n := n) P) := by
  have h : Measurable (cosine (n := n) P) := by
    unfold cosine
    have hm := measurable_axial (n := n)
    have hr := measurable_residual (n := n)
    fun_prop
  exact ((capArea_antitone n).measurable.comp h).log.neg

theorem measurable_student (P : ℝ) : Measurable (student (n := n) P) := by
  unfold student
  have hm := measurable_axial (n := n)
  have hr := measurable_residual (n := n)
  fun_prop

/-- A single transverse coordinate is nonzero almost surely. In particular
the denominators above are positive almost surely in dimension at least two. -/
theorem residual_pos_ae (hn : 2 ≤ n) : ∀ᵐ Z ∂stdGaussian (Space n), 0 < residual Z := by
  let i : Fin n := ⟨1, hn⟩
  have hm : Measurable (fun Z : Space n ↦ Z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).measurable
  have hproj : (stdGaussian (Space n)).map (fun Z ↦ Z i) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian,
      Measure.map_map hm
        (PiLp.volume_preserving_toLp (Fin n)).measurable]
    exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
  have hi : ∀ᵐ Z ∂stdGaussian (Space n), Z i ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change (stdGaussian (Space n)) ((fun Z ↦ Z i) ⁻¹' {0}) = 0
    rw [← Measure.map_apply hm
      (measurableSet_singleton _), hproj]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)
  filter_upwards [hi] with Z hZ
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · split
    · exact le_rfl
    · exact sq_nonneg _
  · simp only [show i.val = 1 from rfl, one_ne_zero, if_false]
    exact sq_pos_of_ne_zero hZ

/-- Change of variables from the noncentral Student statistic to the cosine. -/
def toCosine (n : ℕ) (v : ℝ) : ℝ := v / √((n - 1 : ℝ) + v ^ 2)

/-- The map `hₙ` from the scalar lemma. -/
def logCap (n : ℕ) (v : ℝ) : ℝ := -Real.log (capArea n (toCosine n v))

private theorem toCosine_div {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) (x : ℝ) :
    x / √(D / ν) / √(ν + (x / √(D / ν)) ^ 2) = x / √(x ^ 2 + D) := by
  rw [div_div, ← Real.sqrt_mul (by positivity)]
  congr 2
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem angular_eq_ae (hn : 2 ≤ n) (P : ℝ) :
    angular (n := n) P =ᵐ[stdGaussian (Space n)] fun Z ↦ logCap n (student P Z) := by
  have hν : 0 < (n - 1 : ℝ) := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  filter_upwards [residual_pos_ae hn] with Z hZ
  unfold angular cosine logCap toCosine student
  rw [toCosine_div hν hZ]

/-- Every cap containing an open neighborhood of its pole has positive area. -/
theorem capArea_pos (hn : 0 < n) {c : ℝ} (hc : c < 1) : 0 < capArea n c := by
  letI : NeZero n := ⟨hn.ne'⟩
  let v : Direction n := axis ⟨0, hn⟩
  let U := {x : Direction n | c < ⟪(x : Space n), (v : Space n)⟫}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hv : v ∈ U := by
    simpa only [U, mem_setOf_eq, real_inner_self_eq_norm_sq, norm_direction, one_pow] using hc
  have hsub : U ⊆ cap v c := fun x hx ↦ (show c < ⟪(x : Space n), (v : Space n)⟫ from hx).le
  rw [← cap_real_eq v]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  unfold uniform
  rw [cond_apply MeasurableSet.univ, univ_inter]
  exact (ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne'
    ((hU.measure_pos (volume : Measure (Space n)).toSphere ⟨v, hv⟩).trans_le
      (measure_mono hsub)).ne').ne'

private theorem toCosine_lt_one (hn : 2 ≤ n) (v : ℝ) : toCosine n v < 1 := by
  have hν : 0 < (n - 1 : ℝ) := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  unfold toCosine
  rw [div_lt_one (by positivity)]
  exact (le_abs_self _).trans_lt (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg v) (lt_add_of_pos_left _ hν))

private theorem strictMono_toCosine (hn : 2 ≤ n) : StrictMono (toCosine n) := by
  have hν : 0 < (n - 1 : ℝ) := sub_pos.mpr (by exact_mod_cast (show 1 < n from hn))
  apply strictMono_of_deriv_pos
  intro x
  have hx : 0 < (n - 1 : ℝ) + x ^ 2 := by positivity
  have dh := (hasDerivAt_id' x).div
    ((((hasDerivAt_id' x).pow 2).const_add (n - 1 : ℝ)).sqrt hx.ne')
    (Real.sqrt_pos.mpr hx).ne'
  simp only [Pi.div_def, Pi.pow_apply] at dh
  unfold toCosine
  rw [dh.deriv]
  apply div_pos _ (by positivity)
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one]
  rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt hx.le]

theorem monotone_logCap (hn : 2 ≤ n) : Monotone (logCap n) := by
  intro v w hvw
  exact neg_le_neg (Real.log_le_log
    (capArea_pos (by omega) (toCosine_lt_one hn w))
    (capArea_antitone n ((strictMono_toCosine hn).monotone hvw)))

/-- Distribution function of the observed negative log cap area. -/
def angularCDF (n : ℕ) (P t : ℝ) : ℝ :=
  (stdGaussian (Space n)).real {Z | angular P Z ≤ t}

def studentCDF (n : ℕ) (P v : ℝ) : ℝ :=
  (stdGaussian (Space n)).real {Z | student P Z ≤ v}

/-- Deterministic bracketing avoids any assumption of an inverse at the
threshold. Strict inequality on the right permits atoms of the statistic. -/
theorem angularCDF_between (hn : 2 ≤ n) (P : ℝ) {v w t : ℝ}
    (hv : logCap n v ≤ t) (hw : t < logCap n w) :
    studentCDF n P v ≤ angularCDF n P t ∧ angularCDF n P t ≤ studentCDF n P w := by
  have he : angularCDF n P t =
      (stdGaussian (Space n)).real {Z | logCap n (student P Z) ≤ t} := by
    apply measureReal_congr
    filter_upwards [angular_eq_ae hn P] with Z hZ
    change (angular P Z ≤ t) = (logCap n (student P Z) ≤ t)
    rw [hZ]
  rw [he]
  constructor
  · exact measureReal_mono fun _ hZ ↦ (monotone_logCap hn hZ).trans hv
  · exact measureReal_mono fun _ hZ ↦ le_of_not_gt fun h ↦
      hw.not_ge ((monotone_logCap hn h.le).trans hZ)

/-! ## Algebra of the first-order corrections -/

def a (P : ℝ) : ℝ := √(P / 2)
def sigma (P : ℝ) : ℝ := √(1 + P / 2)
def alpha (P : ℝ) : ℝ := √P / (1 + P)

/-- The shift `B_z` in the noncentral Student quantile. -/
def shift (P z : ℝ) : ℝ :=
  √P * ((5 * P + 12) * z ^ 2 + 4 * P + 6) / (12 * (P + 2))

theorem alpha_pos (hP : 0 < P) : 0 < alpha P := by unfold alpha; positivity
theorem sigma_pos (hP : 0 < P) : 0 < sigma P := by unfold sigma; positivity

theorem alpha_mul_sigma (hP : 0 < P) :
    alpha P * sigma P = √(dispersion P) := by
  rw [← Real.sqrt_sq (mul_pos (alpha_pos hP) (sigma_pos hP)).le, mul_pow]
  unfold alpha sigma dispersion
  rw [div_pow, Real.sq_sqrt hP.le, Real.sq_sqrt (by positivity)]
  congr 1
  rw [add_comm P 1]
  field_simp
  ring

/-- Normalize the two correction terms by `I(u)`, then put `u = σ z`.
The first two summands come from the conditional Gaussian moments of `Jᵤ`
and the last one from the second derivative of `I`. -/
def correction (P u : ℝ) : ℝ :=
  -(a P * u ^ 2) / (√2 * sigma P ^ 2) -
    √P / 4 * (1 / sigma P ^ 2 + a P ^ 2 * u ^ 2 / sigma P ^ 4) +
    √2 / 3 * a P ^ 3 * (u ^ 2 / sigma P ^ 4 - 1 / sigma P ^ 2)

theorem correction_eq_neg_shift (hP : 0 < P) (z : ℝ) :
    correction P (sigma P * z) = -shift P z := by
  have ha : a P ^ 2 = P / 2 := Real.sq_sqrt (by positivity)
  have ha' : √2 * a P = √P := by
    unfold a
    rw [Real.sqrt_div hP.le]
    field_simp
  have hσ' : sigma P ^ 2 = 1 + P / 2 := Real.sq_sqrt (by positivity)
  unfold correction shift
  rw [pow_succ (a P) 2, ha, mul_pow, show sigma P ^ 4 = (sigma P ^ 2) ^ 2 by ring, hσ']
  field_simp
  rw [← ha']
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Identification of the cap-area constant `K`. This is the cancellation
that makes the same shift appear in the two threshold expansions. -/
theorem coneConstant_eq (hP : 0 < P) (z : ℝ) :
    coneConstant P z =
      Real.log (2 * Real.pi * P / (1 + P) ^ 2) / 2 +
      P / (2 * (1 + P)) + alpha P * shift P z +
      (1 - P) * sigma P ^ 2 * z ^ 2 / (2 * (1 + P) ^ 2) := by
  unfold coneConstant alpha shift sigma
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + P / 2)]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hP.le]
  ring

/-- The Student threshold `R + σz + b/√n`. -/
def threshold (n : ℕ) (P ε b : ℝ) : ℝ :=
  √(n * P) + sigma P * normalQuantile ε + b / √(n : ℝ)

/-- The Student CDF slope before the factor `1/√n`. -/
def coefficient (P ε : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (normalQuantile ε) / sigma P

/-- The angular CDF slope `λₙ`. -/
def slope (n : ℕ) (P ε : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (normalQuantile ε) / √(n * dispersion P)

theorem coefficient_pos (hP : 0 < P) (ε : ℝ) : 0 < coefficient P ε :=
  div_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sigma_pos hP)

theorem slope_eq (n : ℕ) (hP : 0 < P) (ε : ℝ) :
    slope n P ε = coefficient P ε / √(n : ℝ) / alpha P := by
  unfold slope coefficient
  rw [Real.sqrt_mul (Nat.cast_nonneg n), ← alpha_mul_sigma hP, div_div, div_div]
  congr 1
  ring

/-- The first four terms of the logarithmic cap-area expansion before
centering, including all terms of order one. -/
def capPolynomial (n : ℕ) (P ε b : ℝ) : ℝ :=
  let z := normalQuantile ε
  n * capacity P + √(n * dispersion P) * z + Real.log n / 2 +
    Real.log (2 * Real.pi * P / (1 + P) ^ 2) / 2 + P / (2 * (1 + P)) +
    alpha P * b + (1 - P) * sigma P ^ 2 * z ^ 2 / (2 * (1 + P) ^ 2)

theorem capPolynomial_eq (n : ℕ) (hP : 0 < P) (ε b : ℝ) :
    capPolynomial n P ε b =
      coneCenter n P ε + alpha P * (b - shift P (normalQuantile ε)) := by
  simp only [capPolynomial, coneCenter, coneConstant_eq hP]
  ring

/-! ## Uniform estimates on logarithmic windows

The two explicit analytic inputs are `StudentEstimate` (equation U) and
`CapEstimate` (the log-cap expansion after equation h). Their proofs
require the Gaussian interpolation and cap-area asymptotics respectively.
The remainder of this file derives the scalar CDF estimate from those inputs.
-/

def StudentEstimate (P ε : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ b : ℝ, |b| ≤ D * Real.log n →
      |studentCDF n P (threshold n P ε b) -
        (ε + coefficient P ε / √(n : ℝ) * (b - shift P (normalQuantile ε)))| ≤
        C * ((1 + b ^ 2) / n)

def CapEstimate (P ε : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ b : ℝ, |b| ≤ D * Real.log n →
      |logCap n (threshold n P ε b) - capPolynomial n P ε b| ≤
        C * ((1 + b ^ 2) / √(n : ℝ))

/-- Uniform expansion of the CDF of `T` on any fixed logarithmic window. -/
def ScalarEstimate (P ε : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s : ℝ, |s| ≤ D * Real.log n →
      |angularCDF n P (coneCenter n P ε + s) - (ε + slope n P ε * s)| ≤
        C * ((1 + s ^ 2) / n)

/-- A perturbation of the required size stays in a fixed bounded interval,
uniformly on the entire window. -/
private theorem eventually_perturbation_le_one {A : ℝ} (hA : 0 ≤ A) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, |s| ≤ D * Real.log n →
      A * ((1 + s ^ 2) / √(n : ℝ)) ≤ 1 := by
  have hl : Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 / √(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ A * ((1 + (D * Real.log n) ^ 2) / √(n : ℝ)))
      atTop (𝓝 0) := by
    have hone := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
    simpa only [Function.comp_def, mul_pow, add_div, mul_div_assoc, mul_zero, add_zero] using
      (hone.add (hl.const_mul (D ^ 2))).const_mul A
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn s hs
  have hs' := sq_le_sq.mpr (hs.trans (le_abs_self _))
  exact (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl hs') (Real.sqrt_nonneg _)) hA).trans hn.le

/-- Bounds valid for both displaced Student thresholds. The constants do
not depend on the size of the displacement as long as it is at most one. -/
private theorem displaced_bounds {a D L s d : ℝ} (ha : 0 < a) (B : ℝ)
    (hL : 1 ≤ L) (hs : |s| ≤ D * L) (hd : |d| ≤ 1) :
    let W := |B| + 1 + 1 / a
    let b := B + s / a + d
    |b| ≤ W * (1 + D) * L ∧ 1 + b ^ 2 ≤ (1 + 2 * W ^ 2) * (1 + s ^ 2) := by
  intro W b
  have hw : 0 < W := by unfold W; positivity
  have hbound : |b| ≤ W * (1 + |s|) := by
    calc
      _ ≤ |B| + |s / a| + 1 :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hd)
      _ ≤ W * (1 + |s|) := by
        rw [abs_div, abs_of_pos ha, show |s| / a = 1 / a * |s| by ring]
        unfold W
        linarith only [mul_nonneg (abs_nonneg B) (abs_nonneg s), abs_nonneg s,
          (show 0 < 1 / a by positivity)]
  constructor
  · rw [mul_assoc, add_mul 1 D L, one_mul]
    exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add hL hs) hw.le)
  · have hsq := sq_le_sq.mpr (hbound.trans (le_abs_self _))
    have haux : (1 + |s|) ^ 2 ≤ 2 * (1 + s ^ 2) := by
      nlinarith [sq_nonneg (1 - |s|), sq_abs s]
    rw [mul_pow] at hsq
    linarith only [hsq, mul_le_mul_of_nonneg_left haux (sq_nonneg W), sq_nonneg s]

/-- Transfer the two uniform estimates to the angular CDF by testing
`b = B_z + s/α ± A(1+s²)/√n`. This argument needs only monotonicity of
the cap transform, not a differentiable inverse. -/
theorem scalarEstimate_of_bounds (hP : 0 < P)
    (hu : StudentEstimate P ε) (hh : CapEstimate P ε) : ScalarEstimate P ε := by
  intro D hD
  let B := shift P (normalQuantile ε)
  let W := |B| + 1 + 1 / alpha P
  let K := 1 + 2 * W ^ 2
  have ha := alpha_pos hP
  have hc := coefficient_pos hP ε
  have hW : 0 < W := by unfold W; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨U, hU, h₁⟩ := hu (W * (1 + D)) (by positivity)
  obtain ⟨H, hH, h₂⟩ := hh (W * (1 + D)) (by positivity)
  let A := (H * K + 1) / alpha P
  have hA : 0 < A := by unfold A; positivity
  refine ⟨U * K + coefficient P ε * A, by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [h₁, h₂, eventually_perturbation_le_one hA.le D, hlog,
    eventually_ge_atTop 2] with n h₁n h₂n hδn hlogn hn s hs
  let δ := A * ((1 + s ^ 2) / √(n : ℝ))
  let b := fun d : ℝ ↦ B + s / alpha P + d
  let v := fun d : ℝ ↦ threshold n P ε (b d)
  let t := coneCenter n P ε + s
  let p := ε + slope n P ε * s
  let E := (U * K + coefficient P ε * A) * ((1 + s ^ 2) / n)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < δ := by unfold δ; positivity
  have both (d : ℝ) (hd : |d| ≤ δ) :
      |logCap n (v d) - (t + alpha P * d)| < alpha P * δ ∧
      |studentCDF n P (v d) - p| ≤ E := by
    have hb : |b d| ≤ W * (1 + D) * Real.log n ∧ 1 + b d ^ 2 ≤ K * (1 + s ^ 2) :=
      displaced_bounds ha B hlogn hs (hd.trans (hδn s hs))
    constructor
    · have hcap := h₂n (b d) hb.1
      have hid : capPolynomial n P ε (b d) = t + alpha P * d := by
        rw [capPolynomial_eq n hP]
        unfold t b B
        field_simp
        ring
      rw [hid] at hcap
      refine hcap.trans_lt ?_
      calc
        _ ≤ H * ((K * (1 + s ^ 2)) / √(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb.2 (Real.sqrt_nonneg _)) hH
        _ = H * K * ((1 + s ^ 2) / √(n : ℝ)) := by ring
        _ < (H * K + 1) * ((1 + s ^ 2) / √(n : ℝ)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = alpha P * δ := by
          unfold δ A
          rw [← mul_assoc, mul_div_cancel₀ _ ha.ne']
    · have hu' := h₁n (b d) hb.1
      have hid : ε + coefficient P ε / √(n : ℝ) * (b d - shift P (normalQuantile ε)) =
          p + coefficient P ε / √(n : ℝ) * d := by
        unfold p b B
        rw [slope_eq n hP]
        ring
      rw [hid] at hu'
      refine (abs_sub_le _ (p + coefficient P ε / √(n : ℝ) * d) p).trans ?_
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < coefficient P ε / √(n : ℝ))]
      calc
        _ ≤ U * ((K * (1 + s ^ 2)) / n) + coefficient P ε / √(n : ℝ) * δ :=
          add_le_add (hu'.trans (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hb.2 hn'.le) hU))
            (mul_le_mul_of_nonneg_left hd (by positivity))
        _ = E := by
          unfold E δ
          rw [← mul_assoc (coefficient P ε / _), div_mul_eq_mul_div, div_mul_div_comm,
            Real.mul_self_sqrt hn'.le]
          ring
  obtain ⟨hlo, plo⟩ := both (-δ) (by rw [abs_neg, abs_of_pos hδ])
  obtain ⟨hhi, phi⟩ := both δ (by rw [abs_of_pos hδ])
  have hl : logCap n (v (-δ)) ≤ t := by linarith only [(abs_lt.mp hlo).2]
  have hr : t < logCap n (v δ) := by linarith only [(abs_lt.mp hhi).1]
  obtain ⟨hleft, hright⟩ := angularCDF_between hn P hl hr
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub hright le_rfl).trans (abs_sub_le_iff.mp phi).1,
     (sub_le_sub le_rfl hleft).trans (abs_sub_le_iff.mp plo).2⟩


/-- Growth of the center sufficient to absorb integer rounding. -/
theorem eventually_log_le_coneCenter (hP : 0 < P) (ε D : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log n + D ≤ coneCenter n P ε := by
  have hC : 0 < capacity P := half_pos (Real.log_pos (by linarith))
  let z := normalQuantile ε
  let K := coneConstant P z
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop
    ((2 - √(dispersion P) * z) / capacity P)),
    ht.eventually (eventually_ge_atTop (D - K)),
    eventually_ge_atTop 1] with n h₁ h₂ hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change _ ≤ √(n : ℝ) at h₁ h₂
  have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hC).mp h₁) (Real.sqrt_nonneg n)
  rw [mul_right_comm _ (capacity P), Real.mul_self_sqrt hn'.le] at hm
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn')
  rw [Real.log_sqrt hn'.le] at hl
  simp only [coneCenter, Real.sqrt_mul hn'.le]
  unfold K z at *
  linarith only [hm, h₂, hl]

end AWGN.Scalar
