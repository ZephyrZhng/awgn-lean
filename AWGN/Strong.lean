import AWGN.StrongMoment
import AWGN.StrongProfiles
import AWGN.StrongRatio
import AWGN.RayComparison

/-!
# Above-capacity decoding and fractional moments

The two suprema are taken over injective direction tuples, with the
success probability optimized by a nearest decoder. The moment supremum
is squeezed between the independent ensemble mean and the integral of
the pointwise optimal coverage profile. The uniform comparison on rays
then controls the success supremum at the same message count.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Real Topology

namespace AWGN.Strong
open Channel Cone

def bestMoment (n m : ℕ) [NeZero m] (s : ℝ) :=
  sSup ((fun v : Fin m → Direction n => moment v s) '' {v | Function.Injective v})

def success (q : ℝ) {n m : ℕ} [NeZero m] (v : Fin m → Direction n) :=
  1 - (nearestCode (fun i => √(n*q) • (v i : Space n))).averageError

def bestSuccess (n m : ℕ) [NeZero m] (q : ℝ) :=
  sSup ((success q) '' {v : Fin m → Direction n | Function.Injective v})

variable {n m : ℕ} [NeZero m] {P s q : ℝ}

/-- The selected channel power puts the limiting code rate strictly above capacity. -/
theorem above_capacity (hP : 0 < P) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < power P s ∧ power P s < P ∧ capacity (power P s) < capacity P := by
  have hq := power_pos hP hs
  have hβ : P/(1+P) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h : P/(1+P)*s < s := by simpa using mul_lt_mul_of_pos_right hβ hs.1
  have hlt : power P s < P := by
    rw [power, div_lt_iff₀ (show 0 < 1 - P/(1+P)*s by linarith [hs.2])]
    exact mul_lt_mul_of_pos_left (by nlinarith [hs.1,hs.2]) hP
  exact ⟨hq,hlt,div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
    (by linarith : 1 + power P s < 1 + P)) (by norm_num)⟩

theorem moment_upper (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1)
    (v : Fin m → Direction n) (hv : Function.Injective v) :
    moment v s ≤ transform s (upper n m) := by
  haveI : NeZero n := ⟨by omega⟩
  rw [moment_eq hn hs v hv]
  refine integral_mono_ae (integrable_covered_kernel hn hs v) (integrable_upper m hn hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_le_mul_of_nonneg_right (covered_le_upper v t) (kernel_nonneg hs (mem_Ioi.mp ht).le)

theorem moment_le_best (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1)
    (v : Fin m → Direction n) (hv : Function.Injective v) :
    moment v s ≤ bestMoment n m s := by
  refine le_csSup ⟨transform s (upper n m), ?_⟩ ⟨v,hv,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  exact moment_upper hn hs w hw

theorem moment_bounds (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1) :
    transform s (lower m) ≤ bestMoment n m s ∧
    bestMoment n m s ≤ transform s (upper n m) := by
  haveI : NeZero n := ⟨by omega⟩
  constructor
  · change transform s (fun t => if t ≤ m then baseline m t else 1) ≤ _
    rw [← ensemble_moment hn hs m]
    calc
      _ ≤ ∫ _v, bestMoment n m s ∂ensemble n m := by
        refine integral_mono_ae (ensemble_moment_integrable hn hs) (integrable_const _) ?_
        filter_upwards [injective_ensemble hn m] with v hv
        exact moment_le_best hn hs v hv
      _ = _ := by simp
  · obtain ⟨v,hv⟩ := (injective_ensemble hn m).exists
    refine csSup_le ⟨_,v,hv,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact moment_upper hn hs w hw

private theorem move_sup (hn : 2 ≤ n) (hs : s ∈ Ioo (0:ℝ) 1) {δ : ℝ}
    (h : ∀ v : Fin m → Direction n, Function.Injective v →
      |success q v / g n m q 1 - moment v s| ≤ δ) :
    |bestSuccess n m q / g n m q 1 - bestMoment n m s| ≤ δ := by
  haveI : NeZero n := ⟨by omega⟩
  have hg := g_pos hn q (show (1:ℝ) ∈ Ioc 0 (m:ℝ) from
    ⟨zero_lt_one,by exact_mod_cast NeZero.pos m⟩)
  obtain ⟨v,hv⟩ := (injective_ensemble hn m).exists
  have hup (w : Fin m → Direction n) (hw : Function.Injective w) :
      success q w ≤ (δ + bestMoment n m s) * g n m q 1 :=
    (div_le_iff₀ hg).mp (by linarith [(abs_le.mp (h w hw)).2, moment_le_best hn hs w hw])
  refine abs_le.mpr ⟨?_,?_⟩
  · suffices bestMoment n m s ≤ bestSuccess n m q / g n m q 1 + δ by linarith
    refine csSup_le ⟨_,v,hv,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    have hle : success q w ≤ bestSuccess n m q := by
      refine le_csSup ⟨(δ + bestMoment n m s) * g n m q 1, ?_⟩ ⟨w,hw,rfl⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hup u hu
    linarith [(abs_le.mp (h w hw)).1, div_le_div_of_nonneg_right hle hg.le]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hg).mpr
    refine csSup_le ⟨_,v,hv,rfl⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact hup w hw

variable {M : ℕ → ℕ} [∀ n, NeZero (M n)]

theorem moment_limit (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => bestMoment n (M n) s) atTop (𝓝 (Real.Gamma (1+s))) := by
  refine (lower_limit hP hM hs).squeeze' (upper_limit hP hM hs) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (moment_bounds (m := M n) hn hs).1
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (moment_bounds (m := M n) hn hs).2

/-- Both limits in the strong converse corollary, for any sequence of
positive integer message counts at the prescribed rate. -/
theorem strong (hP : 0 < P)
    (hM : Tendsto (fun n => Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => bestMoment n (M n) s) atTop (𝓝 (Real.Gamma (1+s))) ∧
    Tendsto (fun n => bestSuccess n (M n) (power P s) / g n (M n) (power P s) 1)
      atTop (𝓝 (Real.Gamma (1+s))) := by
  have ht := moment_limit hP hM hs
  refine ⟨ht, ?_⟩
  have hdiff : Tendsto (fun n => bestSuccess n (M n) (power P s) / g n (M n) (power P s) 1 -
      bestMoment n (M n) s) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := Ray.comparison (size_tendsto hP hM) (power_pos hP hs) hs.1 hs.2
      (fun _ ht => ratio_power hP hM hs ht) (half_pos hε)
    filter_upwards [h, eventually_ge_atTop 2] with n hc hn
    haveI : NeZero n := ⟨by omega⟩
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (move_sup hn hs hc) (half_lt_self hε)
  simpa only [sub_add_cancel, zero_add] using hdiff.add ht

end AWGN.Strong
