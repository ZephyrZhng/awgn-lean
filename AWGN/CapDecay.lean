import AWGN.Sphere
import AWGN.Products
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A dimension bound for small caps

For the random construction in the partial covering theorem there is no need for
sharp asymptotics of cap area. We sum the indicators of the caps centered at the
coordinate axes. Each direction in one of these caps spends at least the square
of the cap height on the corresponding coordinate. Integrating the resulting
pointwise inequality gives a dimension bound uniform in the number of caps.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace AWGN

/-- The normalized area of a positive-height cap in positive dimension is
at most the reciprocal of the dimension times the reciprocal squared height. -/
theorem capArea_le_one_div (n : ℕ) [NeZero n] {l : ℝ} (hl : 0 < l) :
    capArea n l ≤ 1 / ((n : ℝ) * l ^ 2) := by
  let g (i : Fin n) := (cap (axis i) l).indicator (fun _ => l ^ 2)
  have hg : ∀ i, Integrable (g i) (uniform n) :=
    fun i => (integrable_const _).indicator (isClosed_cap (axis i) l).measurableSet
  have hle (x : Direction n) : ∑ i, g i x ≤ 1 := by
    have hsq : ∑ i : Fin n, ⟪(x : Space n), (axis i : Space n)⟫ ^ 2 = 1 := by
      simpa [EuclideanSpace.basisFun_apply, axis, norm_direction] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left (x : Space n)
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsq.le
    by_cases hi : x ∈ cap (axis i) l
    · rw [show g i x = l ^ 2 from Set.indicator_of_mem hi _]
      exact pow_le_pow_left₀ hl.le hi _
    · rw [show g i x = 0 from Set.indicator_of_notMem hi _]
      exact sq_nonneg _
  have hint (i : Fin n) : (∫ x, g i x ∂uniform n) = capArea n l * l ^ 2 := by
    unfold g
    rw [integral_indicator_const _ (isClosed_cap (axis i) l).measurableSet,
      cap_real_eq, smul_eq_mul]
  have h := integral_mono (integrable_finsetSum _ (fun i _ => hg i))
    (integrable_const (1 : ℝ)) hle
  rw [integral_finsetSum _ (fun i _ => hg i)] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [le_div_iff₀ (by positivity), mul_left_comm]
  simpa [hint] using h

/-- Every fixed positive height has vanishing cap area as the dimension grows. -/
theorem tendsto_capArea {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n => capArea n l) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * l ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine tendsto_const_nhds.squeeze' hlim
    (Eventually.of_forall fun n => capArea_nonneg n l) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  letI : NeZero n := ⟨hn.ne'⟩
  exact capArea_le_one_div n hl

/-- A finite-dimensional estimate for the miss product of arbitrary cap heights
bounded below by `l`. The error is linear in the sum of their normalized areas. -/
theorem cap_prod_error (n : ℕ) [NeZero n] {m : ℕ} (c : Fin m → ℝ)
    {l : ℝ} (hl : 0 < l) (hc : ∀ i, l ≤ c i) :
    Real.exp (-(∑ i, capArea n (c i))) - ∏ i, (1 - capArea n (c i)) ∈
      Set.Icc 0 ((∑ i, capArea n (c i)) / (2 * (n : ℝ) * l ^ 2)) := by
  have hp (i : Fin m) : capArea n (c i) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨capArea_nonneg _ _, ?_⟩
    rw [← cap_real_eq (axis ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) _]
    exact measureReal_le_one
  obtain ⟨hlo, hhi⟩ := prod_one_sub_error Finset.univ (p := fun i => capArea n (c i))
    (fun i _ => hp i)
  refine ⟨hlo, hhi.trans ?_⟩
  calc
    _ ≤ (1 / ((n : ℝ) * l ^ 2) * ∑ i, capArea n (c i)) / 2 := by
      rw [Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        ((capArea_antitone n (hc i)).trans (capArea_le_one_div n hl)) (hp i).1
    _ = _ := by ring

end AWGN
