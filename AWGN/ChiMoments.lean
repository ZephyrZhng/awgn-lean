import AWGN.Sphere
import AWGN.Regression
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian radii and the spherical normalizing constant

We derive the moments of a chi-square variable from Gaussian integration
by parts, then bound the mean radius by comparing fluctuations of the
radius with those of its square.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set WithLp
open scoped Real NNReal ENNReal

namespace AWGN.Chi

/-- Mean radius of a standard Gaussian vector in dimension `d`. -/
def meanNorm (d : ℕ) : ℝ := ∫ z : Space d, ‖z‖ ∂stdGaussian (Space d)

/-- The spherical density constant in dimension `n`, in its mean-radius form. -/
def normalizer (n : ℕ) : ℝ := meanNorm (n - 1) / √(2 * Real.pi)

variable {d : ℕ}

local notation "γ" => gaussianReal 0 1
local notation "γ[" d "]" => stdGaussian (Space d)

theorem integrable_norm_pow (d k : ℕ) : Integrable (fun z : Space d => ‖z‖ ^ k) γ[d] := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  exact (IsGaussian.memLp_id _ _ (by finiteness)).integrable_norm_pow hk

theorem integrable_norm (d : ℕ) : Integrable (fun z : Space d => ‖z‖) γ[d] :=
  IsGaussian.integrable_id.norm

private theorem coord_integrable (i : Fin d) {f : ℝ → ℝ} (hf : Measurable f)
    (h : Integrable (fun z : Space d => ‖z‖ ^ 2 * f (‖z‖ ^ 2)) γ[d]) :
    Integrable (fun z : Space d => z i ^ 2 * f (‖z‖ ^ 2)) γ[d] := by
  apply h.mono (by fun_prop)
  filter_upwards with z
  rw [norm_mul, norm_pow, norm_mul, norm_pow, norm_norm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) _)
    (norm_nonneg _)

private theorem coord_integration (i : Fin d) {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Measurable g)
    (hf : Integrable (fun z : Space d => f (‖z‖ ^ 2)) γ[d])
    (hx : Integrable (fun z : Space d => ‖z‖ ^ 2 * f (‖z‖ ^ 2)) γ[d])
    (hy : Integrable (fun z : Space d => ‖z‖ ^ 2 * g (‖z‖ ^ 2)) γ[d]) :
    (∫ z : Space d, z i ^ 2 * f (‖z‖ ^ 2) ∂γ[d]) =
      (∫ z : Space d, f (‖z‖ ^ 2) ∂γ[d]) + 2 * ∫ z : Space d, z i ^ 2 * g (‖z‖ ^ 2) ∂γ[d] := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hfm : Measurable f :=
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
    have h₁ := coord_integrable i hfm hx
    have h₂ := coord_integrable i hg hy
    have h₃ : Integrable (fun z : Space (d + 1) => z i * f (‖z‖ ^ 2)) γ[d + 1] := by
      apply (hf.norm.add hx.norm).mono' (by fun_prop)
      filter_upwards with z
      simp only [Pi.add_apply, norm_mul, norm_pow, norm_norm]
      have hb : ‖z i‖ ≤ 1 + ‖z‖ ^ 2 := (PiLp.norm_apply_le z i).trans (by nlinarith)
      exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)
    let ν := Measure.pi (fun _ : Fin d => γ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
    let S := e.symm.trans (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
    have hs : MeasurePreserving S ((γ).prod ν) γ[d + 1] := by
      have hto : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ))
          (Measure.pi (fun _ : Fin (d + 1) => γ)) γ[d + 1] :=
        ⟨(MeasurableEquiv.toLp _ _).measurable, map_pi_eq_stdGaussian⟩
      exact hto.comp (measurePreserving_piFinSuccAbove (fun _ => γ) i).symm
    have hax (t : ℝ) (v : Fin d → ℝ) : S (t, v) i = t :=
      congrArg Prod.fst (e.apply_symm_apply (t, v))
    have hnorm (t : ℝ) (v : Fin d → ℝ) : ‖S (t, v)‖ ^ 2 = t ^ 2 + ∑ j, v j ^ 2 := by
      have hv (j : Fin d) : S (t, v) (i.succAbove j) = v j :=
        congrFun (congrArg Prod.snd (e.apply_symm_apply (t, v))) j
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i, hax]
      simp_rw [hv]
    have hint {F : Space (d + 1) → ℝ} (h : Integrable F γ[d + 1]) :
        (∫ z, F z ∂γ[d + 1]) = ∫ v, ∫ t, F (S (t, v)) ∂γ ∂ν :=
      (hs.integral_comp' _).symm.trans (integral_prod_symm (F ∘ S) (hs.integrable_comp_of_integrable h))
    have ha : Integrable (fun z : Space (d + 1) => f (‖z‖ ^ 2) + 2 * (z i ^ 2 * g (‖z‖ ^ 2))) γ[d + 1] :=
      hf.add (h₂.const_mul 2)
    rw [← integral_const_mul, ← integral_add hf (h₂.const_mul 2), hint ha, hint h₁]
    apply integral_congr_ae
    filter_upwards [(hs.integrable_comp_of_integrable h₃).prod_left_ae,
      (hs.integrable_comp_of_integrable ha).prod_left_ae,
      (hs.integrable_comp_of_integrable h₁).prod_left_ae] with v hv hder hvx
    simp only [Function.comp_apply, hax, hnorm] at hv hder hvx ⊢
    simp only [sq, mul_assoc] at hv hder hvx ⊢
    symm
    apply Gaussian.gaussian_integration_by_parts _ hv hder hvx
    intro t
    have h := (hasDerivAt_id' t).mul ((hd _).comp t (((hasDerivAt_id' t).mul
      (hasDerivAt_id' t)).add_const (∑ j, v j * v j)))
    convert! h using 1
    simp only [Function.comp_apply, Pi.mul_apply]
    ring

private theorem integral_coord_sum (d : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hx : Integrable (fun z : Space d => ‖z‖ ^ 2 * f (‖z‖ ^ 2)) γ[d]) :
    (∫ z : Space d, ‖z‖ ^ 2 * f (‖z‖ ^ 2) ∂γ[d]) =
      ∑ i : Fin d, ∫ z : Space d, z i ^ 2 * f (‖z‖ ^ 2) ∂γ[d] := by
  rw [← integral_finsetSum _ (fun i _ => coord_integrable i hf hx)]
  simp_rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]

/-- Gaussian integration by parts for a function of the squared radius.
The identity is `E[H f(H)] = d E[f(H)] + 2 E[H f'(H)]` for chi-square `H`. -/
theorem integration_by_parts (d : ℕ) {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : Measurable g)
    (hf : Integrable (fun z : Space d => f (‖z‖ ^ 2)) γ[d])
    (hx : Integrable (fun z : Space d => ‖z‖ ^ 2 * f (‖z‖ ^ 2)) γ[d])
    (hy : Integrable (fun z : Space d => ‖z‖ ^ 2 * g (‖z‖ ^ 2)) γ[d]) :
    (∫ z : Space d, ‖z‖ ^ 2 * f (‖z‖ ^ 2) ∂γ[d]) =
      d * (∫ z : Space d, f (‖z‖ ^ 2) ∂γ[d]) +
        2 * ∫ z : Space d, ‖z‖ ^ 2 * g (‖z‖ ^ 2) ∂γ[d] := by
  have hfm : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  rw [integral_coord_sum d hfm hx, integral_coord_sum d hg hy]
  simp_rw [fun i => coord_integration i hd hg hf hx hy, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

theorem mean_sq (d : ℕ) :
    (∫ z : Space d, ‖z‖ ^ 2 ∂γ[d]) = (d : ℝ) := by
  have h := integration_by_parts d (f := fun _ => 1) (g := fun _ => 0)
    (fun x => hasDerivAt_const x 1) measurable_const (integrable_const _)
    (by simpa using integrable_norm_pow d 2) (by simp)
  simpa using h

theorem integrable_centered_pow (d k : ℕ) :
    Integrable (fun z : Space d => (‖z‖ ^ 2 - (d : ℝ)) ^ k) γ[d] := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h : MemLp (fun z : Space d => ‖z‖ ^ 2) (k : ℝ≥0∞) γ[d] := by
    simpa [ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by finiteness)] using
      (IsGaussian.memLp_id γ[d] ((k : ℝ≥0∞) * 2) (by finiteness)).norm_rpow_div 2
  have hi := (h.sub (memLp_const (d : ℝ))).integrable_norm_pow hk
  rw [← integrable_norm_iff (by fun_prop)]
  simpa only [norm_pow, Pi.sub_apply] using hi

private theorem centered_decomp (x d : ℝ) (k : ℕ) :
    x * (x - d) ^ k = (x - d) ^ (k + 1) + d * (x - d) ^ k := by
  ring

private theorem weighted_integrable (d k : ℕ) :
    Integrable (fun z : Space d => ‖z‖ ^ 2 * (‖z‖ ^ 2 - (d : ℝ)) ^ k) γ[d] := by
  simp_rw [centered_decomp]
  exact (integrable_centered_pow d _).add ((integrable_centered_pow d _).const_mul _)

private theorem weighted_eq (d k : ℕ) :
    (∫ z : Space d, ‖z‖ ^ 2 * (‖z‖ ^ 2 - (d : ℝ)) ^ k ∂γ[d]) =
      (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ (k + 1) ∂γ[d]) +
        d * (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ k ∂γ[d]) := by
  simp_rw [centered_decomp]
  rw [integral_add (integrable_centered_pow d _) ((integrable_centered_pow d _).const_mul _),
    integral_const_mul]

/-- Recursion for all centered moments of a chi-square variable. -/
theorem centered_recursion (d k : ℕ) :
    (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ (k + 2) ∂γ[d]) =
      2 * ((k : ℝ) + 1) * ((∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ (k + 1) ∂γ[d]) +
        d * (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ k ∂γ[d])) := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (y - d) ^ (k + 1))
      (((k : ℝ) + 1) * (x - d) ^ k) x := by
    simpa using! ((hasDerivAt_id' x).sub_const (d : ℝ)).pow (k + 1)
  have hg (z : Space d) : ‖z‖ ^ 2 * (((k : ℝ) + 1) * (‖z‖ ^ 2 - d) ^ k) =
      ((k : ℝ) + 1) * (‖z‖ ^ 2 * (‖z‖ ^ 2 - d) ^ k) := mul_left_comm _ _ _
  have h := integration_by_parts d (f := fun x => (x - d) ^ (k + 1))
    (g := fun x => ((k : ℝ) + 1) * (x - d) ^ k) hd (by fun_prop) (integrable_centered_pow d _)
    (weighted_integrable d _) (by simp_rw [hg]; exact (weighted_integrable d k).const_mul _)
  simp_rw [hg, integral_const_mul, weighted_eq] at h
  linarith

theorem centered_first (d : ℕ) :
    (∫ z : Space d, ‖z‖ ^ 2 - (d : ℝ) ∂γ[d]) = 0 := by
  rw [integral_sub (integrable_norm_pow d _) (integrable_const _), mean_sq]
  simp

theorem variance_sq (d : ℕ) :
    (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ 2 ∂γ[d]) = 2 * d := by
  simpa [centered_first] using centered_recursion d 0

theorem third_sq (d : ℕ) :
    (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ 3 ∂γ[d]) = 8 * d := by
  have h := centered_recursion d 1
  norm_num [variance_sq, centered_first] at h
  linarith

theorem fourth_sq (d : ℕ) :
    (∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ 4 ∂γ[d]) = 12 * (d : ℝ) ^ 2 + 48 * d := by
  have h := centered_recursion d 2
  norm_num [third_sq, variance_sq] at h
  linarith

/-- Exact relation between the squared radial fluctuation and the deficit
of the mean radius from the square root of the dimension. -/
theorem radius_fluctuation (d : ℕ) :
    (∫ z : Space d, (‖z‖ - √(d : ℝ)) ^ 2 ∂γ[d]) =
      2 * √(d : ℝ) * (√(d : ℝ) - meanNorm d) := by
  have he (z : Space d) : (‖z‖ - √(d : ℝ)) ^ 2 =
      ‖z‖ ^ 2 - (2 * √(d : ℝ)) * ‖z‖ + d := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
  simp_rw [he]
  have h := (integrable_norm d).const_mul (2 * √(d : ℝ))
  have hi : Integrable (fun z : Space d => ‖z‖ ^ 2 - 2 * √(d : ℝ) * ‖z‖) γ[d] :=
    (integrable_norm_pow d 2).sub h
  rw [integral_add hi (integrable_const _),
    integral_sub (integrable_norm_pow d 2) h, integral_const_mul, mean_sq,
    integral_const, probReal_univ, one_smul, meanNorm]
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The squared radial fluctuation is at most the squared fluctuation of the
chi-square variable divided by the dimension. -/
theorem meanNorm_bounds (hd : 0 < d) :
    meanNorm d ∈ Icc (√(d : ℝ) - 1 / √(d : ℝ)) (√(d : ℝ)) := by
  have hd' : 0 < (d : ℝ) := by positivity
  have hs := Real.sqrt_pos.mpr hd'
  have hu : (∫ z : Space d, (‖z‖ - √(d : ℝ)) ^ 2 ∂γ[d]) ≤ 2 := by
    calc
      _ ≤ ∫ z : Space d, (‖z‖ ^ 2 - (d : ℝ)) ^ 2 / d ∂γ[d] := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          ((integrable_centered_pow d 2).div_const _) (ae_of_all _ fun z => ?_)
        rw [le_div_iff₀ hd']
        calc
          _ ≤ (‖z‖ - √(d : ℝ)) ^ 2 * (‖z‖ + √(d : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            nlinarith [Real.sq_sqrt hd'.le, mul_nonneg (norm_nonneg z) hs.le]
          _ = _ := by
            rw [← mul_pow]
            congr 1
            nlinarith [Real.sq_sqrt hd'.le]
      _ = 2 := by rw [integral_div, variance_sq]; field_simp
  have hl : 0 ≤ ∫ z : Space d, (‖z‖ - √(d : ℝ)) ^ 2 ∂γ[d] :=
    integral_nonneg fun _ => sq_nonneg _
  rw [radius_fluctuation] at hl hu
  constructor
  · rw [sub_le_comm, le_div_iff₀ hs]
    linarith
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hl (by positivity))

theorem normalizer_bounds {n : ℕ} (hn : 2 ≤ n) :
    normalizer n * √(2 * Real.pi) ∈
      Icc (√((n : ℝ) - 1) - 1 / √((n : ℝ) - 1)) (√((n : ℝ) - 1)) := by
  have h := meanNorm_bounds (d := n - 1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
  rwa [normalizer, div_mul_cancel₀ _ (by positivity)]

end AWGN.Chi
