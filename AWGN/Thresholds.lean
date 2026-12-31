import AWGN.RandomThreshold

/-!
# The quantitative gap between the random and cone thresholds

We test the expected error at integer sizes bracketing the predicted
random-code threshold. Rounding shifts the logarithm by at most `1 / √n`.
Combining with the independent inversion of the cone CDF gives Taricco's
gap with a remainder of order `1 / √n`.
-/

noncomputable section
open Filter Set
open scoped Real Topology

namespace AWGN.Thresholds
open Competition Channel Scalar

variable {n M : ℕ} {P ε x : ℝ}

private theorem rounding (hn : 2 ≤ n) (hx : Real.log n + 1 ≤ x)
    (hl : Real.exp x ≤ M + 1) (hu : (M : ℝ) ≤ Real.exp x + 1) :
    2 ≤ M ∧ |Real.log M - x| ≤ 1 / √n := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have he : (n : ℝ) * 2 ≤ Real.exp x := calc
    _ ≤ (n : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) hn₀.le
    _ = Real.exp (Real.log n + 1) := by rw [Real.exp_add, Real.exp_log hn₀]
    _ ≤ _ := Real.exp_le_exp.mpr hx
  have hM : (n : ℝ) ≤ M := by linarith
  have hm := hn₀.trans_le hM
  have hs : √(n : ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn₀.le, by nlinarith⟩
  have aux (a b : ℝ) (ha : 0 < a) (hb : (n : ℝ) ≤ b) (hab : a ≤ b + 1) :
      Real.log a - Real.log b ≤ 1 / √n := by
    have hb' := hn₀.trans_le hb
    rw [← Real.log_div ha.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb')).trans ?_
    rw [div_sub_one hb'.ne']
    exact div_le_div₀ zero_le_one (by linarith) (by positivity) (hs.trans hb)
  refine ⟨hn.trans (by exact_mod_cast hM), abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · simpa using aux M (Real.exp x) hm (by linarith) hu
  · simpa using aux (Real.exp x) M (Real.exp_pos _) hM hl

/-- Integer test sizes on either side of the predicted threshold, as in
the inversion of the random-coding estimate. -/
theorem random_tests (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      let lo := ⌊Real.exp (center n P ε - B / √n)⌋₊
      let hi := ⌈Real.exp (center n P ε + B / √n)⌉₊
      0 < lo ∧ ensembleError n lo P < ε ∧ ε < ensembleError n hi P ∧
      center n P ε - (B + 1) / √n ≤ Real.log lo ∧
      Real.log hi ≤ center n P ε + (B + 1) / √n := by
  obtain ⟨C, hC, hc⟩ := meanError_estimate hP he (scalarEstimate hP he) 2
  obtain ⟨B, hB, hm⟩ := exists_margin hP ε hC
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (B + 1)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hc, hs.eventually_lt_const zero_lt_one, eventually_log_le_coneCenter hP ε 3,
    eventually_ge_atTop 2] with n h hsmall hg hn
  haveI : NeZero n := ⟨by omega⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let d := B / √(n : ℝ)
  let L := center n P ε
  let lo := ⌊Real.exp (L - d)⌋₊
  let hi := ⌈Real.exp (L + d)⌉₊
  have hd : 0 < d := by unfold d; positivity
  have hd' : d + 1 / √(n : ℝ) < 1 := by
    unfold d
    rw [← add_div]
    exact hsmall
  have hL : Real.log n + 1 ≤ L - d := by
    unfold L Channel.center
    linarith only [hd', hg, Real.eulerMascheroniConstant_lt_two_thirds,
      show 0 ≤ 1 / √(n : ℝ) by positivity]
  have hlo : (lo : ℝ) ≤ Real.exp (L - d) := Nat.floor_le (Real.exp_pos _).le
  have hhi : Real.exp (L + d) ≤ (hi : ℝ) := Nat.le_ceil _
  obtain ⟨hlo₂, hlo'⟩ := rounding (M := lo) hn hL (Nat.lt_floor_add_one _).le
    (hlo.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨hhi₂, hhi'⟩ := rounding (M := hi) hn (show Real.log n + 1 ≤ L + d by linarith)
    (hhi.trans (le_add_of_nonneg_right zero_le_one)) (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hlo₀ : 0 < (lo : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhi₀ := (Real.exp_pos _).trans_le hhi
  have hcut₁ := (Real.log_le_iff_le_exp hlo₀).mpr hlo
  have hcut₂ := (Real.le_log_iff_exp_le hhi₀).mpr hhi
  have hb₁ := (abs_le.mp hlo').1
  have hb₂ := (abs_le.mp hhi').2
  have hest (M : ℕ) (hM : 2 ≤ M) (hl : L - 1 ≤ Real.log M) (hu : Real.log M ≤ L + 1) :
      |ensembleError n M P - (ε + Scalar.slope n P ε * (Real.log M - L))| ≤ C / n := by
    obtain _ | m := M
    · omega
    have hw : |Real.log ((m : ℝ) + 1) - coneCenter n P ε| ≤ 2 := by
      unfold L Channel.center at hl hu
      push_cast at hl hu
      rw [abs_le]
      constructor <;> linarith only [hl, hu, Real.one_half_lt_eulerMascheroniConstant,
        Real.eulerMascheroniConstant_lt_two_thirds]
    rw [ensembleError_eq hn hP m, Nat.cast_add, Nat.cast_one]
    exact h m (by omega) hw
  have hl := (abs_le.mp (hest lo hlo₂ (by linarith only [hb₁, hd'])
    (by linarith only [hcut₁, hd]))).2
  have hu := (abs_le.mp (hest hi hhi₂ (by linarith only [hcut₂, hd])
    (by linarith only [hb₂, hd']))).1
  have hbuf : C / n < Scalar.slope n P ε * d := hm n (by omega)
  have hsl : 0 < Scalar.slope n P ε := pos_of_mul_pos_left
    (lt_of_le_of_lt (by positivity) hbuf) hd.le
  refine ⟨Nat.cast_pos.mp hlo₀, ?_, ?_, ?_, ?_⟩
  · change ensembleError n lo P < ε
    linarith only [hl, hbuf, mul_le_mul_of_nonneg_left hcut₁ hsl.le]
  · change ε < ensembleError n hi P
    linarith only [hu, hbuf, mul_le_mul_of_nonneg_left hcut₂ hsl.le]
  · change L - (B + 1) / √(n : ℝ) ≤ Real.log lo
    rw [add_div]
    unfold d at hb₁
    linarith only [hb₁]
  · change Real.log hi ≤ L + (B + 1) / √(n : ℝ)
    rw [add_div]
    unfold d at hb₂
    linarith only [hb₂]

/-- Expansion of the largest admissible size for the actual spherical ensemble. -/
theorem random_expansion (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (randomSize n P ε) - center n P ε| ≤ A / √n := by
  obtain ⟨B, hB, htest⟩ := random_tests hP he
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [htest, eventually_ge_atTop 2] with n h hn
  obtain ⟨hlo, hel, heh, hl, hu⟩ := h
  have hg := random_greatest hn hP he
  have h₁ := hg.2 ⟨hlo, hel.le⟩
  have h₂ : randomSize n P ε < ⌈Real.exp (center n P ε + B / √n)⌉₊ :=
    lt_of_not_ge fun h ↦ heh.not_ge ((ensembleError_mono hn hP h).trans hg.1.2)
  have hr := Real.log_le_log (Nat.cast_pos.mpr hg.1.1) (Nat.cast_le.mpr h₂.le)
  have hl' := Real.log_le_log (Nat.cast_pos.mpr hlo) (Nat.cast_le.mpr h₁)
  rw [abs_le]
  constructor <;> linarith only [hl, hu, hr, hl']

/-- Taricco's gap with an explicit `O(1/√n)` remainder. -/
theorem taricco_gap (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      |Real.log (randomSize n P ε) -
        (Real.log (coneSize n P ε) - Real.eulerMascheroniConstant)| ≤ A / √n := by
  obtain ⟨A, hA, hc⟩ := cone_expansion hP he
  obtain ⟨B, hB, hr⟩ := random_expansion hP he
  refine ⟨A + B, add_nonneg hA hB, ?_⟩
  filter_upwards [hc, hr] with n h₁ h₂
  unfold Channel.center at h₂
  rw [abs_le, add_div]
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2,
    (abs_le.mp h₂).1, (abs_le.mp h₂).2]

/-- In particular, the gap between the logarithms tends to Euler's constant. -/
theorem tendsto_gap (hP : 0 < P) (he : ε ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ Real.log (coneSize n P ε) - Real.log (randomSize n P ε))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  obtain ⟨A, _, h⟩ := taricco_gap hP he
  have ht := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  filter_upwards [h, ht.eventually_lt_const hδ] with n hn hδ'
  rw [Real.dist_eq, sub_right_comm, abs_sub_comm]
  exact hn.trans_lt hδ'

end AWGN.Thresholds
