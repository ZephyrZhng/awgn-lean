import AWGN.CapAsymptotics

/-!
# The exponential rates of cap areas and message counts

The log-cap formula gives the pointwise decay rate. At the typical output
cosine it equals capacity. A higher cosine gives the exceptional cap used
in the variance bound. The alternative two-output proof uses the particular
cosine obtained by adding the two output directions.
-/

noncomputable section
open Filter Set
open scoped Real Topology
namespace AWGN
open Channel

def capRate (c : ℝ) := -Real.log (1-c^2) / 2
def typicalCosine (P : ℝ) := √(P/(1+P))
def jointCosine (P : ℝ) := √(2 * typicalCosine P ^ 2/(1 + typicalCosine P ^ 2))

theorem tendsto_log_nat_div : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_one] using
    (isLittleO_log_rpow_rpow_atTop 1 zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_coneCenter_div (P ε : ℝ) :
    Tendsto (fun n : ℕ => coneCenter n P ε / n) atTop (𝓝 (capacity P)) := by
  let z := normalQuantile ε
  let K := coneConstant P z
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (Real.tendsto_sqrt_atTop.comp h).const_div_atTop (√(dispersion P)*z)
  have h₂ := h.const_div_atTop K
  have h₃ := (((tendsto_const_nhds (x := capacity P)).add h₁).add
    (tendsto_log_nat_div.div_const 2)).add h₂
  simp only [zero_div, add_zero, Function.comp_def] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : √(dispersion P)*z / √(n:ℝ) = √(n*dispersion P)*z / n := by
    rw [Real.sqrt_mul hn'.le]
    field_simp
    rw [Real.sq_sqrt hn'.le]
  unfold coneCenter
  rw [hs]
  unfold K z
  field_simp

theorem tendsto_capRate {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Tendsto (fun n : ℕ => -Real.log (capArea n c) / n) atTop (𝓝 (capRate c)) := by
  let A := Real.log (1-c^2)/2 + Real.log (2*π)/2 + Real.log c
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have hmid := ((tendsto_const_nhds (x := capRate c)).add
    (tendsto_log_nat_div.div_const 2)).add (h.const_div_atTop A)
  have herr := h.const_div_atTop (2/c^2+2)
  have hlo := hmid.sub herr
  have hhi := hmid.add herr
  simp only [zero_div, add_zero, sub_zero] at hlo hhi
  have hb : ∀ᶠ n : ℕ in atTop,
      |-Real.log (capArea n c) / n - (capRate c + Real.log n / n / 2 + A/n)| ≤
        (2/c^2 + 2) / n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ := zero_lt_one.trans_le hn'
    have ha := Scalar.log_cap_approx_explicit hc hn (le_refl c) hc'
    rw [Real.log_mul (by positivity : 2*π ≠ 0) hn₀.ne'] at ha
    rw [show capRate c + Real.log n / n / 2 + A/n =
        (-((n:ℝ)-1)/2 * Real.log (1-c^2) + (Real.log (2*π)+Real.log n)/2 + Real.log c)/n by
          unfold capRate A; field_simp; ring, ← sub_div, abs_div, abs_of_pos hn₀]
    exact (div_le_self (abs_nonneg _) hn').trans ha
  exact hlo.squeeze' hhi (hb.mono fun _ hx => by linarith [(abs_le.mp hx).1])
    (hb.mono fun _ hx => by linarith [(abs_le.mp hx).2])

theorem typicalCosine_mem {P : ℝ} (hP : 0 < P) : typicalCosine P ∈ Ioo (0:ℝ) 1 := by
  unfold typicalCosine
  exact ⟨by positivity, (Real.sqrt_lt (by positivity) zero_le_one).mpr (by rw [one_pow]; exact (div_lt_one (by positivity)).mpr (by linarith))⟩

/-- A strictly higher positive cap threshold gives a strictly larger decay rate. -/
theorem Cone.capRate_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    capRate a < capRate b := by
  have h := Real.log_lt_log (show 0 < 1-b^2 by nlinarith)
    (show 1-b^2 < 1-a^2 by nlinarith)
  unfold capRate
  linarith

theorem jointCosine_mem {P : ℝ} (hP : 0 < P) : jointCosine P ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := typicalCosine_mem hP
  unfold jointCosine
  exact ⟨by positivity, (Real.sqrt_lt (by positivity) zero_le_one).mpr (by rw [one_pow]; exact (div_lt_one (by positivity)).mpr (by nlinarith))⟩

theorem typical_rate {P : ℝ} (hP : 0 < P) : capRate (typicalCosine P) = capacity P := by
  have he : 1 - typicalCosine P ^ 2 = (1+P)⁻¹ := by
    rw [typicalCosine, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [capRate, he, Real.log_inv, neg_neg, capacity]

theorem joint_rate {P : ℝ} (hP : 0 < P) :
    capRate (jointCosine P) = capacity P + Real.log (1+typicalCosine P^2)/2 := by
  obtain ⟨ha,hb⟩ := typicalCosine_mem hP
  have he : 1 - jointCosine P^2 = (1-typicalCosine P^2)/(1+typicalCosine P^2) := by
    rw [jointCosine, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [← typical_rate hP, capRate, capRate, he, Real.log_div (by nlinarith) (by positivity)]
  ring

theorem cap_cutoff {a R k : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hr : R < k * capRate a) :
    ∃ c : ℝ, 0 < c ∧ c < a ∧ R < k * capRate c := by
  have h : ContinuousAt (fun x => k * capRate x) a := by
    have : 1 - a^2 ≠ 0 := by nlinarith [ha.1, ha.2]
    unfold capRate
    fun_prop
  have h₁ : ∀ᶠ c in 𝓝[<] a, 0 < c := (eventually_gt_nhds ha.1).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ c in 𝓝[<] a, c < a := self_mem_nhdsWithin
  have h₃ : ∀ᶠ c in 𝓝[<] a, R < k * capRate c :=
    (h.eventually (lt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
  exact (h₁.and (h₂.and h₃)).exists

theorem cap_rate_bound {P c : ℝ} (ε D : ℝ) (k : ℕ)
    (hc : 0 < c) (hc' : c < 1) (hr : capacity P < k * capRate c) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D →
      m * capArea n c ^ k ≤ Real.exp (-(κ*n)) := by
  obtain ⟨κ, hk, hκ⟩ := exists_between (sub_pos.mpr hr)
  have h := ((tendsto_capRate hc hc').const_mul (k:ℝ)).sub
    ((tendsto_coneCenter_div P ε).add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop D))
  simp only [add_zero] at h
  refine ⟨κ, hk, ?_⟩
  filter_upwards [eventually_gt_atTop 0, h.eventually (lt_mem_nhds hκ)] with n hn hbound
  intro m hm hw
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp := Scalar.capArea_pos hn hc'
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hm'.ne'
    (by positivity), Real.log_pow]
  simp only [← mul_div_assoc, ← add_div, ← sub_div, lt_div_iff₀ hn'] at hbound
  linarith [Real.log_le_log hm' (show (m:ℝ) ≤ m + 1 by linarith), (abs_le.mp hw).2]

end AWGN
