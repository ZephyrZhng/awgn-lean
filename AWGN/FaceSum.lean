import AWGN.Comparison

/-!
# From ordered Gaussian faces to negative correlations

Each ordered off-diagonal contribution is bounded below by the negative
part times the full two-coordinate density. Counting the two orientations
cancels the factor of one half from differentiating the interpolation.
-/

noncomputable section
namespace AWGN.Gaussian
open MeasureTheory

theorem pairDensity_comm (x y c : ℝ) : pairDensity x y c = pairDensity y x c := by
  unfold pairDensity
  rw [mul_comm (density x), add_comm (x^2), mul_right_comm (2*c) x y]

theorem negPair_le_sum {m : ℕ} (μ : Measure (Fin m → ℝ)) (u : Fin m → ℝ)
    (r : ℝ) (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j, i ≠ j → w i j ∈ Set.Icc 0 (pairDensity (u i) (u j) (r * corr μ i j))) :
    -(∑ i, ∑ j, negPair μ u r i j) ≤
      (∑ i, ∑ j ∈ Finset.univ.erase i, corr μ i j * w i j) / 2 := by
  let p := negPair μ u r
  have one (i j : Fin m) (hij : i ≠ j) :
      -(p i j + p j i) ≤ corr μ i j * w i j := by
    simp only [p, negPair, corr_comm μ j i, pairDensity_comm (u j) (u i)]
    by_cases hc : corr μ i j < 0
    · have h := mul_le_mul_of_nonpos_left (hw i j hij).2 hc.le
      rcases hij.lt_or_gt with h₁ | h₁
      · simpa [h₁, h₁.not_gt, hc, abs_of_neg hc] using h
      · simpa [h₁, h₁.not_gt, hc, abs_of_neg hc] using h
    · simpa [hc] using mul_nonneg (le_of_not_gt hc) (hw i j hij).1
  have row (i : Fin m) : (∑ j, -(p i j + p j i)) ≤
      ∑ j ∈ Finset.univ.erase i, corr μ i j * w i j := by
    rw [← Finset.add_sum_erase _ (fun j => -(p i j + p j i)) (Finset.mem_univ i),
      show p i i = 0 by simp [p, negPair], add_zero, neg_zero, zero_add]
    exact Finset.sum_le_sum fun j hj => one i j (Finset.mem_erase.mp hj).1.symm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp_rw [Finset.sum_neg_distrib, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => p j i)] at h
  dsimp only [p] at h
  linarith only [h]

end AWGN.Gaussian
