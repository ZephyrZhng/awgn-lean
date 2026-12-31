import AWGN.ConeFunction
import AWGN.StudentEstimate

/-!
# Shannon's cone threshold

The cone whose success is `1 - ε` is parametrized by its normalized
solid angle. Its reciprocal is the cone size, which need not be an
integer. We identify the logarithm of this size as the unique angular
CDF quantile and invert the scalar expansion at scale `1 / √n`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace AWGN.Thresholds
open Cone Channel Scalar

variable {n : ℕ} {P ε q x : ℝ}

def coneArea (n : ℕ) (P ε : ℝ) : ℝ :=
  Function.invFunOn (Cone.g n 1 P) (Icc 0 1) (1 - ε)

/-- Reciprocal normalized solid angle of the cone giving success `1 - ε`. -/
def coneSize (n : ℕ) (P ε : ℝ) : ℝ := (coneArea n P ε)⁻¹

/-- A circular cone of normalized angle `q` captures exactly `g n 1 P q`
of the received probability. -/
theorem cone_probability (hn : 2 ≤ n) (hP : 0 < P) (hq : q ∈ Icc (0 : ℝ) 1) :
    (stdGaussian (Space n)).real {z | capQuantile n q ≤ cosine P z} = Cone.g n 1 P q := by
  haveI : NeZero n := ⟨by omega⟩
  have he : {z : Space n | capQuantile n q ≤ cosine P z} =ᵐ[stdGaussian (Space n)]
      {z | capArea n (cosine P z) ∈ Icc (0 : ℝ) q} := by
    filter_upwards [residual_pos_ae hn] with z hz
    have hc : cosine P z ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, cosine, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity),
        ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hz.le)
    exact propext ((capArea_le_iff_capQuantile_le hn hc hq).symm.trans
      ⟨fun h ↦ ⟨capArea_nonneg n _, h⟩, fun h ↦ h.2⟩)
  rw [measureReal_congr he, area_probability hn hP measurableSet_Icc,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc le_rfl hq.2),
    g_eq_area _ _ hq.1, Nat.cast_one, div_one]

private theorem strictMono_area (hn : 2 ≤ n) (P : ℝ) :
    StrictMonoOn (Cone.g n 1 P) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h := (secants (M := 1) hn P ha.1 hab.le (by simpa using hb.2)).1
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hab) (gPrime_pos n 1 P b)).trans_le h)

private theorem area_one (hn : 2 ≤ n) (hP : 0 < P) : Cone.g n 1 P 1 = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have h := integral_area hn hP (f := fun _ ↦ 1) measurable_const (by simp)
  simp only [one_mul, integral_const, probReal_univ, one_smul] at h
  rw [g_eq_area _ _ zero_le_one, Nat.cast_one, div_one]
  exact h.symm

theorem coneArea_spec (hn : 2 ≤ n) (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    coneArea n P ε ∈ Ioo (0 : ℝ) 1 ∧ Cone.g n 1 P (coneArea n P ε) = 1 - ε := by
  have hc : ContinuousOn (Cone.g n 1 P) (Icc 0 1) := by
    have hi := interval_gPrime (M := 1) hn P (a := 0) (b := 1) le_rfl zero_le_one (by simp)
    simpa using! intervalIntegral.continuousOn_primitive_interval'
      (a := 0) hi left_mem_uIcc
  have hr : 1 - ε ∈ Icc (Cone.g n 1 P 0) (Cone.g n 1 P 1) := by
    rw [g_zero, area_one hn hP]
    exact ⟨sub_nonneg.mpr he.2.le, sub_le_self _ he.1.le⟩
  have h := Function.invFunOn_pos (intermediate_value_Icc zero_le_one hc hr)
  change coneArea n P ε ∈ Icc (0 : ℝ) 1 ∧ Cone.g n 1 P (coneArea n P ε) = 1 - ε at h
  refine ⟨⟨lt_of_le_of_ne h.1.1 ?_, lt_of_le_of_ne h.1.2 ?_⟩, h.2⟩
  · intro h0
    have hh := h.2
    rw [← h0, g_zero] at hh
    linarith [he.2]
  · intro h1
    have hh := h.2
    rw [h1, area_one hn hP] at hh
    linarith [he.1]

theorem cone_spec (hn : 2 ≤ n) (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (coneSize n P ε) ∧ angularCDF n P (Real.log (coneSize n P ε)) = ε := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hq, hc⟩ := coneArea_spec hn hP he
  rw [g_eq_cdf hn hP ⟨hq.1, by simpa using hq.2.le⟩, Nat.cast_one, one_div] at hc
  exact ⟨Real.log_pos ((one_lt_inv₀ hq.1).mpr hq.2), sub_right_inj.mp hc⟩

private theorem cdf_mono (hn : 2 ≤ n) (hP : 0 < P) :
    StrictMonoOn (angularCDF n P) (Ici (0 : ℝ)) := by
  haveI : NeZero n := ⟨by omega⟩
  have hq (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : Real.exp (-x) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  have hid (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      Cone.g n 1 P (Real.exp (-x)) = 1 - angularCDF n P x := by
    rw [g_eq_cdf hn hP (by simpa using hq x hx), Nat.cast_one, one_div, Real.log_inv,
      Real.log_exp, neg_neg]
  intro x hx y hy hxy
  have h := strictMono_area hn P (Ioc_subset_Icc_self (hq y hy))
    (Ioc_subset_Icc_self (hq x hx)) (Real.exp_lt_exp.mpr (neg_lt_neg hxy))
  rw [hid y hy, hid x hx] at h
  linarith

/-- The cone size solves the angular quantile problem uniquely. -/
theorem cone_unique (hn : 2 ≤ n) (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, 0 ≤ x ∧ angularCDF n P x = ε := by
  obtain ⟨hpos, hval⟩ := cone_spec hn hP he
  exact ⟨Real.log (coneSize n P ε), ⟨hpos.le, hval⟩,
    fun _ hx ↦ (cdf_mono hn hP).injOn hx.1 hpos.le (hx.2.trans hval.symm)⟩

/-- A fixed positive multiple of `1 / √n` shifts the linearized CDF by
more than a prescribed multiple of `1 / n`. -/
theorem exists_margin (hP : 0 < P) (ε : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → A / n < Scalar.slope n P ε * (B / √n) := by
  have hc := coefficient_pos hP ε
  have ha := alpha_pos hP
  refine ⟨(A + 1) * alpha P / coefficient P ε, by positivity, fun n hn ↦ ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [slope_eq n hP]
  apply lt_of_lt_of_eq (div_lt_div_of_pos_right (lt_add_one A) hn')
  field_simp
  rw [Real.sq_sqrt hn'.le]

/-- Inversion of the uniform scalar estimate at the cone threshold. -/
theorem cone_expansion (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (coneSize n P ε) - coneCenter n P ε| ≤ A / √n := by
  obtain ⟨C, hC, hs⟩ := scalarEstimate hP he 1 zero_lt_one
  obtain ⟨A, hA, hm⟩ := exists_margin hP ε (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hC)
  have hsmall := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)
  refine ⟨A, hA.le, ?_⟩
  filter_upwards [hs, hsmall.eventually_lt_const zero_lt_one, hlog,
    eventually_log_le_coneCenter hP ε 0, eventually_ge_atTop 2] with n h h₁ hl hg hn
  let d := A / √(n : ℝ)
  let L := coneCenter n P ε
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d < 1 := h₁
  have hbuf := hm n (by omega)
  have hs' (u : ℝ) (hu : |u| ≤ d) :
      |angularCDF n P (L + u) - (ε + Scalar.slope n P ε * u)| ≤ 2 * C / n := by
    apply (h u (by rw [one_mul]; exact hu.trans (hd'.le.trans hl))).trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hn'.le
    have hb := abs_le.mp (hu.trans hd'.le)
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hb.1, hb.2]) hC
  obtain ⟨hpos, hval⟩ := cone_spec hn hP he
  have hlo := (abs_le.mp (hs' (-d) (by simp [abs_of_nonneg hd]))).2
  have hhi := (abs_le.mp (hs' d (by simp [abs_of_nonneg hd]))).1
  change 2 * C / n < Scalar.slope n P ε * d at hbuf
  change 1 ≤ Real.log n at hl
  have hL : 1 ≤ L := by unfold L; linarith only [hl,hg]
  have hleft := (cdf_mono hn hP).lt_iff_lt
    (show L + -d ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith) (mem_Ici.mpr hpos.le)
  have hright := (cdf_mono hn hP).lt_iff_lt (mem_Ici.mpr hpos.le)
    (show L + d ∈ Ici (0 : ℝ) from by rw [mem_Ici]; linarith)
  change |Real.log (coneSize n P ε) - L| ≤ d
  rw [abs_le]
  exact ⟨by linarith only [hleft.mp (by linarith only [hlo, hbuf, hval])],
    by linarith only [hright.mp (by linarith only [hhi, hbuf, hval])]⟩

/-- The same aperture gives the claimed received probability and the
reciprocal solid angle under the uniform measure. -/
theorem cone_geometry (hn : 2 ≤ n) (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1)
    (v : Direction n) :
    ∃ c ∈ Ioo (-1 : ℝ) 1,
      (stdGaussian (Space n)).real {z | c ≤ cosine P z} = 1 - ε ∧
        ((uniform n).real (cap v c))⁻¹ = coneSize n P ε := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨h, hval⟩ := coneArea_spec hn hP he
  refine ⟨_, capQuantile_mem_Ioo hn h, (cone_probability hn hP
    (Ioo_subset_Icc_self h)).trans hval, ?_⟩
  rw [cap_real_eq, capArea_capQuantile hn (Ioo_subset_Icc_self h), coneSize]

end AWGN.Thresholds
