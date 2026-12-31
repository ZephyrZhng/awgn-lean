import AWGN.Scalar
import AWGN.Optimum

/-!
# Final reduction of the channel theorem to local error bounds

At large blocklengths both candidate message counts are in the same
fixed window of width four about the cone center. We use the two-size
criterion, rounding the lower test up and the upper test strictly up.
-/

noncomputable section
open Filter Set
open scoped Real Topology

namespace AWGN.Channel

open AWGN.Scalar

variable {P ε : ℝ}

/-- Uniform local estimates, stated directly for deterministic codes.
For achievability one code has small conditional error for every message.
For the converse every peak-power code has large average error. -/
def LocalErrorBounds (P ε : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
    |Real.log M - coneCenter n P ε| ≤ 2 →
    (∃ C : Code n M, C.meetsPower .equal P ∧
      ∀ i, C.error i ≤ ε + slope n P ε * (Real.log M - center n P ε + A * remainder n)) ∧
    (∀ C : Code n M, C.meetsPower .peak P →
      ε + slope n P ε * (Real.log M - center n P ε - A * remainder n) ≤ C.averageError)

private theorem eventually_log_le_center (hP : 0 < P) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, Real.log n + 1 ≤ center n P ε := by
  filter_upwards [eventually_log_le_coneCenter hP ε (1 + Real.eulerMascheroniConstant)] with n hn
  unfold center
  linarith

private theorem remainder_lower {n : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    1 / (n : ℝ) ≤ remainder n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 3 / 2)
  refine div_le_div₀ (zero_le_one.trans hu) hu (by positivity) ?_
  simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1 / 4 : ℝ) ≤ 1)

private theorem log_round {M n : ℕ} {t : ℝ} (hn : 1 ≤ n)
    (hr : 1 / (n : ℝ) ≤ remainder n) (ht : Real.log n ≤ t)
    (hl : Real.exp t ≤ M) (hu : (M : ℝ) ≤ Real.exp t + 1) :
    0 < M ∧ t ≤ Real.log M ∧ Real.log M ≤ t + remainder n := by
  have hM := (Real.exp_pos t).trans_le hl
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnt := (Real.log_le_iff_le_exp hn').mp ht
  refine ⟨Nat.cast_pos.mp hM, (Real.le_log_iff_exp_le hM).mpr hl,
    (Real.log_le_iff_le_exp hM).mpr (hu.trans ?_)⟩
  have h1 : 1 ≤ Real.exp t * remainder n :=
    ((div_le_iff₀' hn').mp hr).trans (mul_le_mul_of_nonneg_right hnt (remainder_nonneg n))
  rw [Real.exp_add]
  exact le_trans (by linarith only [h1])
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (remainder n)) (Real.exp_pos t).le)

/-- Uniform local estimates imply all four channel expansions. The margin
`A + 2` absorbs rounding and makes the converse violation strict. -/
theorem fourthOrder_of_localErrorBounds (hP : 0 < P) (h : LocalErrorBounds P ε) :
    ∀ p e, FourthOrder p e P ε := by
  obtain ⟨A, hA, hloc⟩ := h
  apply fourthOrder_iff_two_sizes.mpr
  refine ⟨A + 2, by positivity, ?_⟩
  have ht : Tendsto (fun n ↦ (A + 3) * remainder n) atTop (𝓝 0) := by
    simpa using tendsto_remainder.const_mul (A + 3)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [hloc, ht.eventually_lt_const zero_lt_one, eventually_log_le_center hP ε,
    hlog, eventually_ge_atTop 1] with n he hsmall hg hl hn
  have hr := remainder_lower hn hl
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb : 0 < remainder n := lt_of_lt_of_le (by positivity) hr
  have hs : 0 < slope n P ε := by
    rw [slope_eq n hP]
    exact div_pos (div_pos (coefficient_pos hP ε) (by positivity)) (alpha_pos hP)
  have hwindow (M : ℕ)
      (h₁ : center n P ε - (A + 2) * remainder n ≤ Real.log M)
      (h₂ : Real.log M ≤ center n P ε + (A + 2) * remainder n + remainder n) :
      |Real.log M - coneCenter n P ε| ≤ 2 := by
    unfold center at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, hsmall, hb,
      Real.one_half_lt_eulerMascheroniConstant, Real.eulerMascheroniConstant_lt_two_thirds]
  have hmargin : 0 < (A + 2) * remainder n := by positivity
  constructor
  · let t := center n P ε - (A + 2) * remainder n
    have ht' : Real.log n ≤ t := by unfold t; linarith only [hg, hsmall, hb]
    obtain ⟨hM, hL, hU⟩ := log_round hn hr ht' (Nat.le_ceil _) (Nat.ceil_lt_add_one
      (Real.exp_pos t).le).le
    unfold t at hL hU
    obtain ⟨C, hp, hc⟩ := (he _ hM (hwindow _ hL (by linarith only [hU, hmargin]))).1
    refine ⟨hM, C, hp, fun i ↦ (hc i).trans ?_⟩
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le
      (by linarith only [hU, hb]))
  · let t := center n P ε + (A + 2) * remainder n
    have ht' : Real.log n ≤ t := by unfold t; linarith only [hg, hmargin]
    have hfloor : Real.exp t ≤ (↑(⌊Real.exp t⌋₊ + 1) : ℝ) := by
      simpa using (Nat.lt_floor_add_one (Real.exp t)).le
    obtain ⟨hM, hL, hU⟩ := log_round hn hr ht' hfloor (by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le (Real.exp_pos t).le) le_rfl)
    unfold t at hL hU
    rintro ⟨_, C, hp, hc⟩
    have hmin := (he _ hM (hwindow _ (by linarith only [hL, hmargin]) hU)).2 C hp
    have hmax : C.averageError ≤ ε := hc
    exact (not_lt_of_ge (hmin.trans hmax))
      (lt_add_of_pos_right _ (mul_pos hs (by linarith only [hL, hb])))

/-- Global form of the reduction. The only outstanding input here is a
pair of uniform estimates in a fixed neighborhood of the transition. -/
theorem fourthOrderTheorem_of_localErrorBounds
    (h : ∀ P ε : ℝ, 0 < P → ε ∈ Ioo (0 : ℝ) 1 → LocalErrorBounds P ε) :
    FourthOrderTheorem :=
  fun P ε hP hε ↦ fourthOrder_of_localErrorBounds hP (h P ε hP hε)


end AWGN.Channel
