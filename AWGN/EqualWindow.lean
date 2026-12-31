import AWGN.MinimumError
import AWGN.ConeComparison
import AWGN.EnsembleMoments

/-!
# Minimum average error on the power sphere

The random spherical ensemble bounds the minimum from above at every
finite size. The coverage comparison supplies the reverse estimate on a
fixed log-size window. Combining these two inequalities with the scalar
expansion gives the formula preceding the power-ball lemma.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Real

namespace AWGN.Ball
open Channel Competition Scalar

variable {P ε : ℝ}

/-- At any size, the optimal equal-power decoder and encoder do at least
as well as the mean of the random spherical code. -/
theorem minimum_le_meanError {n : ℕ} [NeZero n] (hn : 2 ≤ n) (hP : 0 < P) (m : ℕ) :
    minimum .equal n (m+1) P ≤ meanError n m P := by
  let μ := Measure.pi (fun _ : Fin (m+1) ↦ uniform n)
  have hi : Integrable (fun v ↦ (sphericalCode P v).averageError) μ := by
    unfold Code.averageError
    exact (integrable_finsetSum _ fun i _ ↦ sphericalCode_error_integrable hn hP i).div_const _
  have hl : ∀ v : Fin (m+1) → Direction n,
      minimum .equal n (m+1) P ≤ (sphericalCode P v).averageError :=
    fun v ↦ (minimum_attained hP .equal).2 ⟨_, sphericalCode_meetsPower hP v, rfl⟩
  rw [← sphericalCode_meanError hn hP m]
  simpa using integral_mono (integrable_const _) hi hl

/-- The equal-power minimum has the same fourth-order center as the random
mean, uniformly over all sizes in a fixed window about the cone center. -/
theorem equal_minimum_estimate (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |Real.log M - coneCenter n P ε| ≤ D →
      |minimum .equal n M P - (ε + slope n P ε * (Real.log M - center n P ε))| ≤
        K * slope n P ε * remainder n := by
  obtain ⟨A,hA,hmean⟩ := meanError_estimate hP hε (scalarEstimate hP hε) D
  obtain ⟨B,hB,hconv⟩ := Cone.equal_converse hP hε D
  have hp := div_pos (coefficient_pos hP ε) (alpha_pos hP)
  refine ⟨B + A / (coefficient P ε / alpha P), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, Cone.eventually_log_ge 2, Cone.window_size hP ε D,
    hmean, hconv] with n hn hl hw hm hc M hM hwin
  haveI : NeZero n := ⟨by omega⟩
  have hM₂ : 2 ≤ M := by exact_mod_cast hl.trans (hw M hM hwin)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨C,hC,hopt⟩ := (minimum_attained (n := n) (M := m+1) hP .equal).1
  rw [Nat.cast_succ] at hwin ⊢
  have hlo := hc m hwin C hC
  rw [hopt] at hlo
  have hhi := minimum_le_meanError hn hP m
  have herr := abs_le.mp (hm m (by omega) hwin)
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hs := slope_remainder hP ε (zero_lt_one.trans_le hn₁)
    (sqrt_remainder hn₁ (by linarith)).1 A hA
  rw [abs_le]
  constructor <;> linarith only [herr.1,herr.2,hlo,hhi,hs]

end AWGN.Ball
