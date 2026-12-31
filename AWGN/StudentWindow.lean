import AWGN.NormalTaylor
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The logarithmic window in the Student expansion

The noncentral expansion first holds on compact sets of offsets `u`.
Substitution of `σz + b/√n` uses a second-order bound on the normal CDF
and a first-order bound on the correction. The constants are uniform over
`|b| ≤ D log n` for each fixed `D`.
-/

noncomputable section
open Filter Set
open scoped Real
namespace AWGN.Scalar
open Channel Gaussian

/-- The intermediate expansion in equation `noncentral`. -/
def NoncentralEstimate (P : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, |u| ≤ H →
    |studentCDF n P (√(n*P)+u) -
      (normalCDF (u / sigma P) + 1/√(n:ℝ) * (I P u * correction P u))| ≤ K/n

theorem correction_lipschitz (P H : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u v : ℝ, |u| ≤ H → |v| ≤ H →
    |I P u * correction P u - I P v * correction P v| ≤ L * |u-v| := by
  have h : ContDiff ℝ 1 (fun u => I P u * correction P u) := by
    simp only [I, density_eq, correction]
    fun_prop
  obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-H) H) isCompact_Icc
  refine ⟨L, L.coe_nonneg, fun u v hu hv => ?_⟩
  simpa only [Real.dist_eq] using hL.dist_le_mul u (abs_le.mp hu) v (abs_le.mp hv)

theorem eventually_offset_small (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, |b| ≤ D * Real.log n → |b / √(n:ℝ)| ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => D * Real.log n / √(n:ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.sqrt_eq_rpow, ← mul_div_assoc, mul_zero]
      using ((isLittleO_log_rpow_rpow_atTop 1
        (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn b hb
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)).trans hn.le

theorem studentEstimate_of_noncentral {P ε : ℝ} (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hnc : NoncentralEstimate P) : StudentEstimate P ε := by
  intro D _
  let z := normalQuantile ε
  let t := sigma P * z
  let H := |t| + 1
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨K,hK,hc⟩ := hnc H hH
  obtain ⟨L,hL,hl⟩ := correction_lipschitz P H
  have hσ := sigma_pos hP
  refine ⟨K + 1/sigma P^2 + L, by positivity, ?_⟩
  filter_upwards [hc, eventually_offset_small D, eventually_gt_atTop 0] with n hn ho hn' b hb
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  let u := t + b/√(n:ℝ)
  have hu : |u| ≤ H := (abs_add_le _ _).trans (add_le_add le_rfl (ho b hb))
  have ht : |t| ≤ H := le_add_of_nonneg_right zero_le_one
  have hT : threshold n P ε b = √(n*P)+u := by simp only [u, t, z, threshold, add_assoc]
  have hF : |normalCDF (u / sigma P) -
      (ε + coefficient P ε / √(n:ℝ) * b)| ≤ (1/sigma P^2) * (b^2/n) := by
    have h := cdf_taylor z (b / √(n:ℝ) / sigma P)
    have hz : normalCDF z = ε := normalCDF_normalQuantile hε
    rw [hz, div_pow, div_pow, Real.sq_sqrt hn₀.le] at h
    have hu' : u / sigma P = z + b / √(n:ℝ) / sigma P := by
      rw [show u = sigma P * z + b/√(n:ℝ) from rfl, add_div, mul_div_cancel_left₀ _ hσ.ne']
    rw [hu', show coefficient P ε / √(n:ℝ) * b =
      b / √(n:ℝ) / sigma P * density z by unfold coefficient density z; ring]
    exact h.trans_eq (by ring)
  have hC : |1/√(n:ℝ) * (I P u * correction P u) -
      coefficient P ε / √(n:ℝ) * (-shift P z)| ≤ L * (|b| / n) := by
    have h0 : I P t * correction P t = coefficient P ε * (-shift P z) := by
      unfold t I
      rw [correction_eq_neg_shift hP, mul_div_cancel_left₀ _ hσ.ne']
      rfl
    have h := hl u t hu ht
    rw [show u - t = b/√(n:ℝ) by unfold u; ring, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    rw [show coefficient P ε / √(n:ℝ) * (-shift P z) =
        1/√(n:ℝ) * (I P t * correction P t) by rw [h0]; ring, ← mul_sub, abs_mul,
        abs_of_pos (by positivity : 0 < 1/√(n:ℝ))]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/√(n:ℝ))).trans_eq ?_
    rw [show 1/√(n:ℝ) * (L*(|b|/√(n:ℝ))) = L*(|b|/(√(n:ℝ))^2) by ring,
      Real.sq_sqrt hn₀.le]
  let q := (1+b^2)/(n:ℝ)
  have hk : K/n ≤ K*q := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith [sq_nonneg b]) hn₀.le) hK
  have hf := hF.trans (mul_le_mul_of_nonneg_left
    (show b^2/n ≤ q from div_le_div_of_nonneg_right (by linarith) hn₀.le) (by positivity))
  have hbq : |b| ≤ 1+b^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b-1), sq_nonneg (b+1)]
  have hg := hC.trans (mul_le_mul_of_nonneg_left
    (show |b|/n ≤ q from div_le_div_of_nonneg_right hbq hn₀.le) hL)
  have h := (hn u hu).trans hk
  rw [hT]
  change |_ - (ε + _ * (b - shift P z))| ≤ _ * q
  rw [abs_le] at hf hg h ⊢
  constructor <;> linarith only [hf, hg, h]

end AWGN.Scalar
