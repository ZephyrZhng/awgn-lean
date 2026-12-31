import AWGN.BallRegular
import AWGN.BallReplacement
import AWGN.BallTruncated
import AWGN.BallCount

/-!
# The peak-power reduction

An optimal peak-power code has few interior points. Moving those points
onto the sphere while retaining the decoder incurs a uniformly negligible
cost. Both claims use the same constant κ and the same dimension cutoff.
-/

noncomputable section
open Filter Set
open scoped Real
namespace AWGN.Ball
open Channel
variable {P ε : ℝ}

theorem ball (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D → ∀ C : Code n M, Optimal P C →
        ((Finset.univ.filter (fun i => ‖C.encode i‖^2 < n*P)).card : ℝ) ≤
          M * Real.exp (-(κ*√n)) ∧
        ∃ S : Code n M, S.meetsPower .equal P ∧
          S.averageError ≤ C.averageError + Real.exp (-(κ*√n)) := by
  obtain ⟨κ,hκ,hm⟩ := exists_margin hP hε
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_change_small P hκ,
    replacement_window hP hε D hκ, truncated hP ε κ D hκ] with n hn hs hw ht
  intro _ M _ hd C hC
  have hreg (i : Fin M) (hi : (reference n P).real (cell C i) ≤ Real.exp (κ*√n)/M) :
      ‖C.encode i‖^2 = n*P :=
    regular_full hP hκ hm hs C hC i ((hw M (NeZero.pos M) hd).trans
      (replacement hn hP hC i)) (ht M (NeZero.pos M) hd) hi
  exact ⟨count_interior C hreg, move_to_sphere hn hP C hC.1 hreg⟩

/-- An operational form which also covers suboptimal peak-power codes. -/
theorem peak_to_equal (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ (M : ℕ) [NeZero M],
      |Real.log M - coneCenter n P ε| ≤ D → ∀ C : Code n M, C.meetsPower .peak P →
        ∃ S : Code n M, S.meetsPower .equal P ∧
          S.averageError ≤ C.averageError + Real.exp (-(κ*√n)) := by
  obtain ⟨κ,hκ,h⟩ := ball hP hε D
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h] with n hn
  intro _ M _ hd C hC
  obtain ⟨A,hA⟩ := exists_optimal (n := n) (M := M) hP.le
  obtain ⟨S,he,hs⟩ := (hn M hd A hA).2
  exact ⟨S,he,hs.trans (add_le_add_left (hA.2 C hC) _)⟩

end AWGN.Ball
