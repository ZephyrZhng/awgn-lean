import AWGN.BallReplacement
import AWGN.BallWindow

/-!
# Distinct codewords at a peak-power optimum

The code model initially allows repetitions and empty decoding cells.
If two messages used the same word, merging their decoder outputs would
leave the total success unchanged while reducing one message's success
to zero. The replacement estimate excludes this on every fixed window.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real

namespace AWGN.Ball
open Channel
variable {n M : ℕ} {P ε : ℝ} {C : Code n M}

local notation "γ[" n "]" => stdGaussian (Space n)

/-- Positive success probabilities for all messages at every optimum
force every optimal encoder to be injective. -/
theorem Optimal.injective_of_positive (hC : Optimal P C)
    (hp : ∀ D : Code n M, Optimal P D → ∀ i, 0 < (γ[n]).real (success D i)) :
    Function.Injective C.encode := by
  intro i j hij
  by_contra hne
  haveI : NeZero M := ⟨i.pos.ne'⟩
  let merge (k : Fin M) := if k = i then j else k
  let D : Code n M := ⟨C.encode, merge ∘ C.decode,
    (measurable_of_finite _).comp C.measurable_decode⟩
  have hx (z : Space n) : D.encode (D.decode z) = C.encode (C.decode z) := by
    change C.encode (merge (C.decode z)) = _
    unfold merge
    split
    next h => rw [h, hij]
    rfl
  have he : 1 - D.averageError = 1 - C.averageError := by
    rw [Cone.success_integral, Cone.success_integral]
    simp_rw [hx]
  have hD : Optimal P D := ⟨hC.1, fun B hB ↦ le_trans (by linarith only [he]) (hC.2 B hB)⟩
  have hempty : success D i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z
    change merge (C.decode (D.encode i + z)) ≠ i
    unfold merge
    split
    · exact Ne.symm hne
    · assumption
  simpa [hempty] using hp D hD i

theorem surjective_of_positive
    (hp : ∀ i, 0 < (γ[n]).real (success C i)) : Function.Surjective C.decode := by
  intro i
  obtain ⟨z, hz⟩ : (success C i).Nonempty := by
    by_contra! h
    simpa [h] using hp i
  exact ⟨C.encode i + z, hz⟩

/-- All sufficiently large optimal codes in the fourth-order window have
distinct codewords and all their messages are decoded on nonempty cells. -/
theorem eventually_injective (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M → |Real.log M - coneCenter n P ε| ≤ D →
      ∀ C : Code n M, Optimal P C →
        Function.Injective C.encode ∧ Function.Surjective C.decode := by
  have hκ : 0 < (1 - ε) / 2 := half_pos (sub_pos.mpr hε.2)
  filter_upwards [eventually_ge_atTop 2, replacement_window hP hε D hκ] with n hn hw M hM hwin
  haveI : NeZero n := ⟨by omega⟩
  have hp (C : Code n M) (hC : Optimal P C) (i : Fin M) :
      0 < (γ[n]).real (success C i) := by
    refine lt_of_lt_of_le ?_ ((hw M hM hwin).trans (replacement hn hP hC i))
    linarith only [hκ]
  exact fun C hC ↦ ⟨hC.injective_of_positive hp, surjective_of_positive (hp C hC)⟩

end AWGN.Ball
