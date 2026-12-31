import AWGN.Thresholds
import AWGN.Main
import AWGN.SlopeWindow

/-!
# A strict maximal-error witness

The rounding margin in the achievability argument provides strict slack.
This permits arbitrarily small perturbations of the selected encoder
while keeping the decoder fixed.
-/
noncomputable section
open Filter Set
open scoped Real Topology
namespace AWGN.Channel
open Scalar
variable {P ε : ℝ}

theorem strict_error (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, 0 < M ∧
      center n P ε - D * remainder n ≤ Real.log M ∧
      ∃ C : Code n M, C.meetsPower .equal P ∧ ∀ i, C.error i < ε := by
  obtain ⟨A,hA,h⟩ := localErrorBounds_of_estimates hP hε (scalarEstimate hP hε)
    (manuscriptVarianceEstimate hP ε) (peakEstimate hP hε)
  have ht : Tendsto (fun n => (A + 3) * remainder n) atTop (𝓝 0) := by
    simpa using tendsto_remainder.const_mul (A+3)
  refine ⟨A+3,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,h,Cone.eventually_log_ge 1,
    eventually_log_le_coneCenter hP ε 3, ht.eventually_lt_const zero_lt_one]
    with n hn he hl hg hs
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hr := (sqrt_remainder hn₁ hl).1
  have hr₀ : 0 < remainder n := lt_of_lt_of_le (by positivity) hr
  let x := center n P ε - (A+2)*remainder n
  have hx : Real.log n + 1 ≤ x := by
    unfold x center
    linarith only [hg,hs,hr₀,Real.eulerMascheroniConstant_lt_two_thirds]
  let M := ⌈Real.exp x⌉₊
  have hround := Thresholds.rounding (M := M) hn hx
    ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
    (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hm : 0 < M := by linarith [hround.1]
  obtain ⟨hlow,hhigh⟩ := abs_le.mp (hround.2.trans hr)
  unfold x at hlow hhigh
  refine ⟨M,hm,by linarith only [hlow],?_⟩
  have hwin : |Real.log M - coneCenter n P ε| ≤ 2 := by
    unfold center at hlow hhigh
    rw [abs_le]
    constructor <;> linarith only [hlow,hhigh,hs,hr₀,mul_nonneg hA hr₀.le,
      Real.one_half_lt_eulerMascheroniConstant,Real.eulerMascheroniConstant_lt_two_thirds]
  obtain ⟨C,hC,herr⟩ := (he M hm hwin).1
  refine ⟨C,hC,fun i => (herr i).trans_lt ?_⟩
  have hp : 0 < slope n P ε := by
    rw [Cone.slope_form hP]
    exact div_pos (div_pos (coefficient_pos hP ε) (alpha_pos hP)) (by positivity)
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hp (by linarith only [hr₀,hhigh]))

end AWGN.Channel
