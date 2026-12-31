import AWGN.BallOptimizer
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stationarity of an interior codeword

For a fixed decoding cell, translate the success set in noise coordinates.
The likelihood derivative at zero is a linear functional and an integrable
radial exponential dominates the derivative throughout a neighborhood.
An interior codeword can move in either direction with the decoder fixed,
so optimality forces each first moment on its success set to vanish.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real RealInnerProductSpace Topology
namespace AWGN.Ball
open Channel

variable {n M : ℕ} {P : ℝ} {C : Code n M}
local notation "γ[" n "]" => stdGaussian (Space n)

/-- Derivative of the mass of an arbitrary Borel event under a unit-speed
shift of the Gaussian mean. No regularity of its boundary is required. -/
theorem hasDerivAt_shift (u : Direction n) {S : Set (Space n)} (hS : MeasurableSet S) :
    HasDerivAt (fun t : ℝ ↦ (γ[n]).real {z | z + t • (u : Space n) ∈ S})
      (∫ z in S, ⟪z, (u : Space n)⟫ ∂γ[n]) 0 := by
  let F (t : ℝ) (z : Space n) := Real.exp (t * ⟪z, (u : Space n)⟫ - t ^ 2 / 2)
  let G (t : ℝ) (z : Space n) := F t z * (⟪z, (u : Space n)⟫ - t)
  have hi : Integrable (F 0) ((γ[n]).restrict S) := by
    simp [F]
  have hb (z : Space n) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      ‖G t z‖ ≤ Real.exp (2 * ‖z‖) := by
    have ht' : |t| ≤ 1 := (abs_lt.mpr ht).le
    have hu : |⟪z, (u : Space n)⟫| ≤ ‖z‖ := by simpa using abs_real_inner_le_norm z (u : Space n)
    have h₁ : F t z ≤ Real.exp ‖z‖ := by
      apply Real.exp_le_exp.mpr
      refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hu
    have h₂ := ((abs_sub _ _).trans (add_le_add hu ht')).trans (Real.add_one_le_exp ‖z‖)
    unfold G
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ F t z from (Real.exp_pos _).le),
      Real.norm_eq_abs, two_mul, Real.exp_add]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le
  have hd (z : Space n) (t : ℝ) : HasDerivAt (fun s ↦ F s z) (G t z) t := by
    have h := (((hasDerivAt_id' t).mul_const ⟪z, (u : Space n)⟫).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).exp
    convert h using 1
    · rfl
    simp only [G, F, Pi.sub_apply, Pi.pow_apply]
    ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t ↦ by unfold F; fun_prop) hi (by unfold G F; fun_prop)
    (ae_of_all _ hb) (Cone.integrable_exp_norm n 2).restrict
    (ae_of_all _ fun z t _ ↦ hd z t)).2
  have he : G 0 = fun z ↦ ⟪z, (u : Space n)⟫ := by ext; simp [G, F]
  rw [he] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Cone.translated_event _ hS, integral_indicator hS]
  simp [real_inner_smul_right, norm_smul, Real.norm_eq_abs, F]

/-- Replacing just one codeword while retaining the decoder cannot improve
that message's success probability at an optimum. -/
theorem Optimal.cell_max (hC : Optimal P C) (i : Fin M) (x : Space n) (hx : ‖x‖ ^ 2 ≤ n * P) :
    (γ[n]).real {z | x + z ∈ cell C i} ≤ (γ[n]).real (success C i) := by
  let D : Code n M := ⟨Function.update C.encode i x, C.decode, C.measurable_decode⟩
  have henc (j : Fin M) (hj : j ≠ i) : D.encode j = C.encode j :=
    Function.update_of_ne hj _ _
  have hself : D.encode i = x := Function.update_self _ _ _
  have hD : D.meetsPower .peak P := by
    intro j
    by_cases hj : j = i
    · rw [hj, hself]
      exact hx
    · rw [henc _ hj]
      exact hC.1 j
  have ht : 0 < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
  have h := (div_le_div_iff_of_pos_right ht).mp (hC.2 D hD)
  have he : ∑ j ∈ Finset.univ.erase i, C.error j = ∑ j ∈ Finset.univ.erase i, D.error j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    unfold Code.error Code.errorEvent
    rw [henc j (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ D.error (Finset.mem_univ i), he] at h
  have hs : {z | x + z ∈ cell C i} = success D i := by
    rw [success, hself]
    rfl
  rw [hs, success_prob, success_prob]
  exact sub_le_sub_left (le_of_add_le_add_left h) _

/-- Interior stationarity in every direction, including when the codeword
itself is zero. -/
theorem stationary (_hP : 0 < P) (hC : Optimal P C) (i : Fin M) (u : Direction n)
    (hi : ‖C.encode i‖ ^ 2 < n * P) :
    (∫ z in success C i, ⟪z, (u : Space n)⟫ ∂γ[n]) = 0 := by
  have hm : IsLocalMax (fun t : ℝ ↦ (γ[n]).real
      {z | z + t • (u : Space n) ∈ success C i}) 0 := by
    have he : ∀ᶠ t : ℝ in 𝓝 0, ‖C.encode i + t • (u : Space n)‖ ^ 2 < n * P :=
      (isOpen_lt (show Continuous (fun t : ℝ ↦ ‖C.encode i + t • (u : Space n)‖ ^ 2)
        by fun_prop) (continuous_const (y := (n : ℝ) * P))).eventually_mem (by simpa using hi)
    filter_upwards [he] with t ht
    have hs : {z | z + t • (u : Space n) ∈ success C i} =
        {z | C.encode i + t • (u : Space n) + z ∈ cell C i} := by
      ext z
      simp only [mem_setOf_eq, success, add_assoc, add_comm z]
    simpa only [hs, zero_smul, add_zero, setOf_mem_eq] using
      (hC.cell_max i _ ht.le : (γ[n]).real {z | C.encode i + t • (u : Space n) + z ∈ cell C i} ≤ _)
  exact hm.hasDerivAt_eq_zero (hasDerivAt_shift u (measurableSet_success C i))

end AWGN.Ball
