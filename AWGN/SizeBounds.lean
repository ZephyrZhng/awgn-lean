import AWGN.Channel

/-!
# Exponential scales near the cone center

Only a coarse upper bound on the codebook size is needed for the variance
argument. The bound is uniform over the fixed window used for expurgation.
-/

noncomputable section
open Filter
open scoped Real

namespace AWGN.Channel

theorem exists_rate_bound (P ε D : ℝ) (hD : 0 ≤ D) :
    ∃ R : ℝ, 0 < R ∧ ∀ (n : ℕ), 1 ≤ n → ∀ m : ℕ,
      |Real.log ((m:ℝ)+1) - coneCenter n P ε| ≤ D → m ≤ Real.exp (R*n) := by
  let z := normalQuantile ε
  let K := coneConstant P z
  refine ⟨|capacity P| + √(dispersion P)*|z| + |K| + D + 1, by positivity, ?_⟩
  intro n hn m hw
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hsq : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn₀.le, by nlinarith⟩
  have hV : √(n * dispersion P) * z ≤ n * (√(dispersion P)*|z|) := by
    rw [Real.sqrt_mul hn₀.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by positivity)) (abs_nonneg _))
  refine (le_add_of_nonneg_right zero_le_one).trans
    ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  change |Real.log ((m:ℝ)+1) -
    (n * capacity P + √(n * dispersion P) * z + Real.log n / 2 + K)| ≤ D at hw
  linarith only [(abs_le.mp hw).2, hV, Real.log_le_sub_one_of_pos hn₀, hn',
    mul_le_mul_of_nonneg_left (le_abs_self (capacity P)) hn₀.le, le_abs_self K,
    mul_le_mul_of_nonneg_right hn' (abs_nonneg K), mul_le_mul_of_nonneg_right hn' hD]

/-- Absorb the sum of the far-competitor and near-competitor errors into one
exponential after taking the smaller of their two rates. -/
theorem combine_rates {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ (m p : ℝ), 0 ≤ m → m ≤ Real.exp (R*n) →
      p ≤ Real.exp (-(R+1)*n) →
      Real.exp (-a*n) + m*p ≤ Real.exp (-(κ*n)) := by
  let κ := min a 1 / 2
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/κ))] with n hn
  intro m p hm hm' hp
  have hn' := (div_le_iff₀' hk).mp (show 1/κ ≤ n from hn)
  have h₁ : Real.exp (-a*n) ≤ Real.exp (-(2*κ)*n) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by unfold κ; linarith [min_le_left a 1]) (by positivity)
  have h₂ : m*p ≤ Real.exp (-(2*κ)*n) := by
    refine (mul_le_mul_of_nonneg_left hp hm).trans ?_
    refine (mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold κ; linarith [min_le_right a 1]) (by positivity))
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right
    (show 2 ≤ Real.exp (κ*n) by linarith [Real.add_one_le_exp (κ*n)]) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

end AWGN.Channel
