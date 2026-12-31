import AWGN.NormalTaylor
import AWGN.Smooth2

/-!
# Smooth test functions for the Student expansion

After differentiation the test functions are polynomials times a normal
density, except for the original CDF. We control the polynomial factors
uniformly on bounded intervals of thresholds. This gives one common
derivative bound for the three interpolation estimates.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Real

namespace AWGN.Scalar

open AWGN.Gaussian AWGN.Channel

variable {P H : ℝ} {w v : ℝ → ℝ → ℝ}

/-- Polynomial growth in the translated, rescaled argument of the density,
uniformly in all thresholds under consideration. -/
private def Growth (P H : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ H → ∀ x : ℝ,
    |w u x| ≤ C * (1 + (u + a P * x) ^ 2 / 2) ^ k

private theorem Growth.const (c : ℝ) : Growth P H (fun _ _ => c) :=
  ⟨0, |c|, abs_nonneg _, fun _ _ _ => by simp⟩

private theorem Growth.threshold (hH : 0 < H) : Growth P H (fun u _ => u) :=
  ⟨0, H, hH.le, fun _ hu _ => by simpa using hu⟩

private theorem Growth.argument : Growth P H (fun u x => u + a P * x) := by
  refine ⟨1, 1, zero_le_one, fun u _ x => ?_⟩
  rw [one_mul, pow_one, abs_le]
  constructor <;> nlinarith [sq_nonneg (u + a P * x - 1), sq_nonneg (u + a P * x + 1)]

private theorem Growth.sub (hw : Growth P H w) (hv : Growth P H v) :
    Growth P H (fun u x => w u x - v u x) := by
  obtain ⟨k, C, hC, hw⟩ := hw
  obtain ⟨j, D, hD, hv⟩ := hv
  refine ⟨k + j, C + D, add_nonneg hC hD, fun u hu x => ?_⟩
  have h : 1 ≤ 1 + (u + a P * x) ^ 2 / 2 := le_add_of_nonneg_right (by positivity)
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hw u hu x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) hC))
    ((hv u hu x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) hD)))

private theorem Growth.mul (hw : Growth P H w) (hv : Growth P H v) :
    Growth P H (fun u x => w u x * v u x) := by
  obtain ⟨k, C, hC, hw⟩ := hw
  obtain ⟨j, D, hD, hv⟩ := hv
  refine ⟨k + j, C * D, mul_nonneg hC hD, fun u hu x => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm C D]
  exact mul_le_mul (hw u hu x) (hv u hu x) (abs_nonneg _) (by positivity)

private theorem Growth.square (hw : Growth P H w) : Growth P H (fun u x => w u x ^ 2) := by
  simp only [sq]
  exact hw.mul hw

private theorem Growth.variable (hP : 0 < P) (hH : 0 < H) : Growth P H (fun _ x => x) := by
  have ha : 0 < a P := by unfold a; positivity
  have h := (Growth.argument (P := P) |>.sub (Growth.threshold hH)).mul (Growth.const (a P)⁻¹)
  have heq : (fun u x : ℝ => (u + a P * x - u) * (a P)⁻¹) = fun _ x => x := by
    ext u x
    field_simp
    ring
  rwa [heq] at h

private theorem density_absorbs_power (z : ℝ) (k : ℕ) :
    (1 + z ^ 2 / 2) ^ k * density z ≤ (k.factorial : ℝ) * Real.exp 1 := by
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hd : density z ≤ Real.exp (-(z ^ 2 / 2)) := by
    have heq : density z = density 0 * Real.exp (-(z ^ 2 / 2)) := by
      simp [density_eq, neg_div]
    rw [heq]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (density_le_one _)
  have hp := (div_le_iff₀' hf).mp
    (Real.pow_div_factorial_le_exp (1 + z ^ 2 / 2) (by positivity) k)
  apply (mul_le_mul hp hd (density_nonneg z) (by positivity)).trans
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel_right]

private theorem Growth.bound (hw : Growth P H w) : ∀ᶠ K : ℝ in atTop,
    ∀ u : ℝ, |u| ≤ H → ∀ x : ℝ, |w u x * density (u + a P * x)| ≤ K := by
  obtain ⟨k, C, hC, hw⟩ := hw
  filter_upwards [eventually_ge_atTop (C * ((k.factorial : ℝ) * Real.exp 1))]
    with K hK u hu x
  rw [abs_mul, abs_of_nonneg (density_nonneg _)]
  apply (mul_le_mul_of_nonneg_right (hw u hu x) (density_nonneg _)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (density_absorbs_power _ _) hC).trans hK

private theorem hasDerivAt_argument (P u x : ℝ) :
    HasDerivAt (fun t => u + a P * t) (a P) x := by
  simpa using ((hasDerivAt_id' x).const_mul (a P)).const_add u

/-- Applying the product rule to a weight times a Gaussian density replaces
the weight by its derivative minus the linear score times the weight. -/
private def weightDeriv (P : ℝ) (w w₁ : ℝ → ℝ → ℝ) (u x : ℝ) : ℝ :=
  w₁ u x - a P * (u + a P * x) * w u x

private theorem Growth.derivative (hw : Growth P H w) (hv : Growth P H v) :
    Growth P H (weightDeriv P w v) :=
  hv.sub (((Growth.const _).mul Growth.argument).mul hw)

private theorem hasDerivAt_weighted (P : ℝ) {u x : ℝ} (hw : HasDerivAt (w u) (v u x) x) :
    HasDerivAt (fun t => w u t * density (u + a P * t))
      (weightDeriv P w v u x * density (u + a P * x)) x := by
  convert! hw.mul ((hasDerivAt_density _).comp x (hasDerivAt_argument P u x)) using 1
  simp only [weightDeriv, Function.comp_apply]
  ring

/-- A common bound for a weighted Gaussian and its first two derivatives. -/
private theorem smooth_weighted {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw : Growth P H w) (hw₁ : Growth P H w₁) (hw₂ : Growth P H w₂)
    (h₁ : ∀ u x, HasDerivAt (w u) (w₁ u x) x)
    (h₂ : ∀ u x, HasDerivAt (w₁ u) (w₂ u x) x) (hc : ∀ u, Continuous (w₂ u)) :
    ∀ᶠ K : ℝ in atTop, ∀ u : ℝ, |u| ≤ H → ∃ F₁ F₂ : ℝ → ℝ,
      Chi.Smooth2 (fun x => w u x * density (u + a P * x)) F₁ F₂ K := by
  let D := weightDeriv P w w₁
  let D₁ := fun u x => w₂ u x - a P ^ 2 * w u x - a P * (u + a P * x) * w₁ u x
  have hD : Growth P H D := hw.derivative hw₁
  have hD₁ : Growth P H D₁ :=
    (hw₂.sub ((Growth.const _).mul hw)).sub (((Growth.const _).mul Growth.argument).mul hw₁)
  have hd (u x : ℝ) : HasDerivAt (D u) (D₁ u x) x := by
    have h := (h₂ u x).sub (((hasDerivAt_argument P u x).const_mul (a P)).mul (h₁ u x))
    convert! h using 1
    simp only [D₁]
    ring
  filter_upwards [hw.bound, hD.bound, (hD.derivative hD₁).bound] with K h₀ h₃ h₄ u hu
  refine ⟨fun x => D u x * density (u + a P * x),
    fun x => weightDeriv P D D₁ u x * density (u + a P * x),
    fun x => hasDerivAt_weighted (v := w₁) P (h₁ u x),
    fun x => hasDerivAt_weighted (v := D₁) P (hd u x), ?_, h₀ u hu, h₃ u hu, h₄ u hu⟩
  have hwc : Continuous (w u) :=
    continuous_iff_continuousAt.mpr fun x => (h₁ u x).continuousAt
  have hwc₁ : Continuous (w₁ u) :=
    continuous_iff_continuousAt.mpr fun x => (h₂ u x).continuousAt
  have hwc₂ := hc u
  have hφ : Continuous density :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_density x).continuousAt
  unfold D D₁ weightDeriv
  fun_prop

private theorem smooth_f3 (P H : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ u : ℝ, |u| ≤ H → ∃ f₄ f₅ : ℝ → ℝ,
      Chi.Smooth2 (f3 P u) f₄ f₅ K := by
  let w := fun u x => a P ^ 3 * ((u + a P * x) ^ 2 - 1)
  let w₁ := fun u x => 2 * a P ^ 4 * (u + a P * x)
  let w₂ := fun _ _ : ℝ => 2 * a P ^ 5
  have hw : Growth P H w := (Growth.const _).mul (Growth.argument.square.sub (Growth.const _))
  have hw₁ : Growth P H w₁ := (Growth.const _).mul Growth.argument
  have hw₂ : Growth P H w₂ := Growth.const _
  refine smooth_weighted hw hw₁ hw₂ ?_ ?_ (fun _ => continuous_const)
  · intro u x
    convert! ((((hasDerivAt_argument P u x).fun_pow 2).sub_const 1).const_mul (a P ^ 3)) using 1
    simp only [w₁, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · intro u x
    convert! (hasDerivAt_argument P u x).const_mul (2 * a P ^ 4) using 1
    unfold w₂
    ring

private theorem smooth_g (hP : 0 < P) (hH : 0 < H) :
    ∀ᶠ K : ℝ in atTop, ∀ u : ℝ, |u| ≤ H → ∃ g₁ g₂ : ℝ → ℝ,
      Chi.Smooth2 (g P u) g₁ g₂ K := by
  let w₁ := fun u x => u / √2 - √P / 2 * x
  let w₂ := fun _ _ : ℝ => -(√P / 2)
  have hu : Growth P H (fun u _ => u) := Growth.threshold hH
  have hx := Growth.variable hP hH
  have hw : Growth P H (J P) := by
    unfold J
    simp only [div_eq_mul_inv]
    exact ((hu.mul hx).mul (Growth.const _)).sub ((Growth.const _).mul hx.square)
  have hw₁ : Growth P H w₁ := by
    unfold w₁
    simp only [div_eq_mul_inv]
    exact (hu.mul (Growth.const _)).sub ((Growth.const _).mul hx)
  have hw₂ : Growth P H w₂ := Growth.const _
  refine smooth_weighted hw hw₁ hw₂ ?_ ?_ (fun _ => continuous_const)
  · intro u x
    convert! (((hasDerivAt_id' x).const_mul u).div_const (√2)).sub
      (((hasDerivAt_id' x).fun_pow 2).const_mul (√P / 4)) using 1
    simp only [w₁, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  · intro u x
    simpa [w₁, w₂] using ((hasDerivAt_id' x).const_mul (√P / 2)).const_sub (u / √2)

/-- The first derivatives of the conditional Gaussian CDF. The weight
after two differentiations is linear, and after three it is quadratic. -/
private theorem smooth_f (P H : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ u : ℝ, |u| ≤ H → ∃ f₁ f₂ : ℝ → ℝ,
      Chi.Smooth2 (f P u) f₁ f₂ K ∧ ∀ x, HasDerivAt f₂ (f3 P u x) x := by
  let w := fun u x => -(a P ^ 2) * (u + a P * x)
  have hw : Growth P H w := (Growth.const _).mul Growth.argument
  have ha : Growth P H (fun _ _ => a P) := Growth.const _
  filter_upwards [eventually_ge_atTop 1, ha.bound, hw.bound] with K hK h₁ h₂ u hu
  let f₁ := fun x => a P * density (u + a P * x)
  let f₂ := fun x => w u x * density (u + a P * x)
  have hd (x : ℝ) : HasDerivAt f₂ (f3 P u x) x := by
    have h := hasDerivAt_weighted (w := w) (v := fun _ _ => -(a P ^ 2) * a P)
      (u := u) P ((hasDerivAt_argument P u x).const_mul (-(a P ^ 2)))
    convert! h using 1
    unfold f3 weightDeriv w
    ring
  refine ⟨f₁, f₂, ⟨?_, ?_, continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt,
    ?_, h₁ u hu, h₂ u hu⟩, hd⟩
  · intro x
    convert! (hasDerivAt_cdf _).comp x (hasDerivAt_argument P u x) using 1
    unfold f₁
    ring
  · intro x
    convert! ((hasDerivAt_density _).comp x (hasDerivAt_argument P u x)).const_mul (a P) using 1
    unfold f₂ w
    ring
  · intro x
    rw [abs_of_nonneg (show 0 ≤ f P u x from cdf_nonneg _ _)]
    exact (cdf_le_one _ _).trans hK

/-- Uniform smoothness for all three test functions on a bounded window.
The same `K` controls the first five derivatives of the Gaussian CDF and
the first two derivatives of the quadratic correction. -/
theorem student_smooth {P : ℝ} (hP : 0 < P) (H : ℝ) (hH : 0 < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |u| ≤ H → ∃ f₁ f₂ f₄ f₅ g₁ g₂ : ℝ → ℝ,
      Chi.Smooth2 (f P u) f₁ f₂ K ∧ (∀ x, HasDerivAt f₂ (f3 P u x) x) ∧
      Chi.Smooth2 (f3 P u) f₄ f₅ K ∧ Chi.Smooth2 (g P u) g₁ g₂ K := by
  obtain ⟨K, hK, hf, hf₃, hg⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((smooth_f P H).and ((smooth_f3 P H).and (smooth_g hP hH)))).exists
  refine ⟨K, hK, fun u hu => ?_⟩
  obtain ⟨f₁, f₂, hf, hd⟩ := hf u hu
  obtain ⟨f₄, f₅, hf₃⟩ := hf₃ u hu
  obtain ⟨g₁, g₂, hg⟩ := hg u hu
  exact ⟨f₁, f₂, f₄, f₅, g₁, g₂, hf, hd, hf₃, hg⟩

end AWGN.Scalar
