import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A product estimate for independent misses

A family of events with independent hit probabilities `p i` misses a point with
probability `∏ i, (1 - p i)`. The estimate below works even if a factor vanishes.
It bounds the error in the exponential approximation uniformly in the family size.
-/

open Filter Topology

namespace AWGN

/-- Quadratic majorant for a single exponential factor. Multiplying by
`exp x` reduces the estimate to the quadratic minorant on the positive axis. -/
theorem exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  have hn : 0 ≤ x ^ 2 / 2 + (1 - x) := by nlinarith [sq_nonneg (x - 1)]
  rw [sub_le_iff_le_add, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ 1 + (x ^ 2 / 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = (x ^ 2 / 2 + (1 - x)) * (1 + x + x ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hn

/-- A one-sided bound with the sharp quadratic coefficient `1/2`.
The induction replaces one exponential factor at a time. -/
theorem prod_one_sub_error {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-(∑ i ∈ s, p i)) - ∏ i ∈ s, (1 - p i) ∈
      Set.Icc 0 ((∑ i ∈ s, p i ^ 2) / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hp
    obtain ⟨⟨hi0, hi1⟩, hs⟩ := hp
    obtain ⟨hlo, hhi⟩ := ih hs
    have hd := sub_nonneg.mpr (Real.one_sub_le_exp_neg (p i))
    have he : Real.exp (-(∑ j ∈ s, p j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j hj => (hs j hj).1))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      neg_add, Real.exp_add]
    rw [show ∀ a b c d : ℝ, a * b - c * d = (a - c) * b + c * (b - d) by
          intros; ring]
    constructor
    · exact add_nonneg (mul_nonneg hd (Real.exp_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hi1) hlo)
    · rw [add_div]
      exact add_le_add
        ((mul_le_of_le_one_right hd he).trans (exp_neg_sub_one_sub_le hi0))
        ((mul_le_of_le_one_left hlo (sub_le_self _ hi0)).trans hhi)

/-- Triangular arrays of small hit probabilities. Only a uniform bound tending
to zero and convergence of the total mass are needed. The row lengths may vary
arbitrarily, and no positivity assumption on the limiting mass is necessary. -/
theorem tendsto_prod_one_sub {m : ℕ → ℕ} {p : (n : ℕ) → Fin (m n) → ℝ}
    {b : ℕ → ℝ} {t : ℝ}
    (h : ∀ᶠ n in atTop, ∀ i, p n i ∈ Set.Icc 0 (b n))
    (hb : Tendsto b atTop (𝓝 0))
    (hs : Tendsto (fun n => ∑ i, p n i) atTop (𝓝 t)) :
    Tendsto (fun n => ∏ i, (1 - p n i)) atTop (𝓝 (Real.exp (-t))) := by
  have he := hs.neg.rexp
  have herror : Tendsto (fun n => b n * (∑ i, p n i) / 2) atTop (𝓝 0) := by
    simpa using (hb.mul hs).div_const 2
  have hbounds : ∀ᶠ n in atTop,
      Real.exp (-(∑ i, p n i)) - ∏ i, (1 - p n i) ∈
        Set.Icc 0 (b n * (∑ i, p n i) / 2) := by
    filter_upwards [h, hb.eventually (gt_mem_nhds zero_lt_one)] with n hn hbn
    have hp : ∀ i, p n i ∈ Set.Icc (0 : ℝ) 1 :=
      fun i => ⟨(hn i).1, (hn i).2.trans hbn.le⟩
    obtain ⟨hlo, hhi⟩ := prod_one_sub_error Finset.univ (p := p n) (fun i _ => hp i)
    refine ⟨hlo, hhi.trans ?_⟩
    rw [Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hn i).2 (hn i).1) (by norm_num)
  have hl := he.sub herror
  rw [sub_zero] at hl
  exact hl.squeeze' he
    (hbounds.mono fun _ hn => sub_le_comm.mp hn.2)
    (hbounds.mono fun _ hn => sub_nonneg.mp hn.1)

end AWGN
