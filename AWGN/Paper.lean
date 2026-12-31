import AWGN.Main
import AWGN.Optimum
import AWGN.Thresholds
import AWGN.RandomThreshold
import AWGN.Reduction
import AWGN.ConeComparison
import AWGN.ConeFunction
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Statements on the manuscript's message-count scale

The random mean here is the integral of the actual average error of the
measurable nearest-neighbor decoder. The two comparison integrals below
are Lebesgue integrals against the ordinary second derivative of the
angular success function on the open interval.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real Topology
namespace AWGN.Paper
open Channel Scalar Cone Thresholds

variable {P ε : ℝ} {n M : ℕ}

/-- The random code lemma, including expurgation back to the original size. -/
theorem random_code (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) {D : ℝ} (hD : 0 < D) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |Real.log M - coneCenter n P ε| ≤ D →
      |ensembleError n M P - (ε + slope n P ε *
        (Real.log M - coneCenter n P ε + Real.eulerMascheroniConstant))| ≤ A / n ∧
      ∃ C : Code n M, C.meetsPower .equal P ∧ ∀ i, C.error i ≤ ensembleError n M P + A / n := by
  obtain ⟨A,hA,ha⟩ := random_mean hP hε D
  obtain ⟨B,hB,hb⟩ := random_maximal hP hε D hD.le
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,window_size hP ε D,eventually_log_ge 2,eventually_ge_atTop 2]
    with n hm hx hw hl hn M hM hd
  haveI : NeZero n := ⟨by omega⟩
  have hM₂ : 2 ≤ M := by
    exact_mod_cast hl.trans (hw _ hM hd)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  rw [Nat.cast_succ] at hd
  have hm₀ : 0 < m := by omega
  obtain ⟨_,C,hC,hmax⟩ := hx m hm₀ hd
  rw [ensembleError_eq hn hP, Nat.cast_succ,
    show Real.log ((m:ℝ)+1) - coneCenter n P ε + Real.eulerMascheroniConstant =
      Real.log ((m:ℝ)+1) - Channel.center n P ε by unfold Channel.center; ring]
  constructor
  · exact (hm m hm₀ hd).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (Nat.cast_nonneg n))
  exact ⟨C,hC,fun i => (hmax i).trans (add_le_add_right
    (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) (Nat.cast_nonneg n)) _)⟩

theorem second_derivative [NeZero M] (hn : 2 ≤ n) (P : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) M) :
    HasDerivAt (deriv (g n M P)) (deriv (gPrime n M P) t) t ∧
      0 ≤ -deriv (deriv (g n M P)) t := by
  have he : deriv (g n M P) =ᶠ[nhds t] gPrime n M P :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hx => (hasDerivAt_g hn P hx).deriv
  have hd := (differentiableAt_gPrime hn P ht).hasDerivAt.congr_of_eventuallyEq he
  exact ⟨hd,by rw [hd.deriv]; exact neg_nonneg.mpr (deriv_gPrime_nonpos hn P ht)⟩

theorem curvature_integral [NeZero M] (hn : 2 ≤ n) (P : ℝ) (f : ℝ → ℝ) :
    (∫ t in Icc (0:ℝ) M, f t ∂curvature n M P) =
      ∫ t in Ioo (0:ℝ) M, f t * (-deriv (deriv (g n M P)) t) := by
  rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_curvature n M P), curvature,
    integral_withDensity_eq_integral_toReal_smul₀
      (show Measurable (fun x => -deriv (gPrime n M P) x) from
        (measurable_deriv _).neg).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (deriv_gPrime_nonpos hn P ht)), smul_eq_mul,
    (second_derivative hn P ht).1.deriv, mul_comm]

/-- Signed comparison for the maximum-likelihood code with directions v. -/
theorem comparison [NeZero M] (hn : 2 ≤ n) (hP : 0 < P) (v : Fin M → Direction n) :
    ensembleError n M P - (nearestCode (fun i => √(n*P) • (v i : Space n))).averageError =
      ∫ t in Ioo (0:ℝ) M, (covered v t - baseline M t) * (-deriv (deriv (g n M P)) t) := by
  haveI : NeZero n := ⟨by omega⟩
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [ensembleError_eq hn hP, comparison_identity hn hP]
    exact curvature_integral hn P _

theorem positive_part (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D → ∀ v : Fin M → Direction n,
        (∫ t in Ioo (0:ℝ) M, max (covered v t - baseline M t) 0 * (-deriv (deriv (g n M P)) t))
          ≤ A * slope n P ε * remainder n := by
  obtain ⟨A,hA,ha⟩ := comparison_positive hP hε D
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,eventually_ge_atTop 2] with n h hn
  haveI : NeZero n := ⟨by omega⟩
  intro M _ hd v
  exact (curvature_integral hn P (fun t => max (covered v t - baseline M t) 0)).ge.trans (h M hd v)

/-- The gap between the logarithms of the true cone size and the optimal
message count tends to Euler's constant under all four criteria. -/
theorem cone_gap (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (p : PowerConstraint)
    (e : ErrorCriterion) :
    Tendsto (fun n => Real.log (coneSize n P ε) - Real.log (optimum p e n P ε))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  obtain ⟨A,_,ha⟩ := cone_expansion hP hε
  have hl : Tendsto (fun n => Real.log (coneSize n P ε) - coneCenter n P ε)
      atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (.of_forall fun _ => abs_nonneg _) ha ?_)
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop A
  have ho := (fourthOrder hP hε p e).tendsto_log_optimum_sub_coneCenter
  simpa only [sub_sub_sub_cancel_right, zero_sub, neg_neg] using hl.sub ho

/-- The optimal and random-code log sizes agree up to a vanishing term. -/
theorem random_gap (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (p : PowerConstraint)
    (e : ErrorCriterion) :
    Tendsto (fun n => Real.log (optimum p e n P ε) - Real.log (randomSize n P ε))
      atTop (𝓝 0) := by
  simpa only [sub_sub_sub_cancel_left, sub_self] using
    (tendsto_gap hP hε).sub (cone_gap hP hε p e)

end AWGN.Paper
