import AWGN.Invariant
import AWGN.Perturb

/-!
# Transfer from normalized caps

A relative bound on the symmetric difference for each pole suffices twice.
It bounds the sum of the hit probabilities for the raw step and the change
in the probability of missing every cap.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Real symmDiff

namespace AWGN.Tangent
variable {n m : ℕ}

/-- No factor depending on the number of poles is lost in this transfer. -/
theorem transfer [NeZero n] (v : Fin m → Direction n) (c b : Fin m → ℝ) (s e : ℝ)
    (herr : ∀ i, (trials n).real
      (((fun x => direction x.1 s x.2) ⁻¹' cap (v i) (c i)) ∆ hit s (v i) (b i)) ≤
        e * capArea n (c i)) :
    (∑ i, (trials n).real (hit s (v i) (b i))) ≤ (1+e)*total n c ∧
    (trials n).real (⋃ i, hit s (v i) (b i))ᶜ ≤ 1 - coverage c v + e*total n c := by
  let V := fun x : Direction n × Space n => direction x.1 s x.2
  let E := fun i => V ⁻¹' cap (v i) (c i)
  let F := fun i => hit s (v i) (b i)
  let D := fun i => E i ∆ F i
  have hpre (S : Set (Direction n)) (hS : MeasurableSet S) :
      (trials n).real (V ⁻¹' S) = (uniform n).real S := by
    rw [← map_measureReal_apply (measurable_direction s) hS, trials, map_direction]
  have hE (i : Fin m) : (trials n).real (E i) = capArea n (c i) :=
    (hpre _ (isClosed_cap _ _).measurableSet).trans (cap_real_eq _ _)
  constructor
  · rw [total, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : F i ⊆ E i ∪ D i := by
      intro x hx
      by_cases he : x ∈ E i
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨hx, he⟩)
    rw [add_mul, one_mul, ← hE i]
    exact (measureReal_mono h).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (by rw [hE]; exact herr i)))
  · have h : (⋃ i, F i)ᶜ ⊆ (⋃ i, E i)ᶜ ∪ ⋃ i, D i := by
      intro x hx
      by_cases hu : x ∈ ⋃ i, E i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
        exact Or.inr (mem_iUnion.mpr ⟨i, Or.inl ⟨hi, fun h' => hx (mem_iUnion.mpr ⟨i,h'⟩)⟩⟩)
      · exact Or.inl hu
    refine (measureReal_mono h).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
    · have hU : MeasurableSet (⋃ i, cap (v i) (c i)) :=
        MeasurableSet.iUnion fun _ => (isClosed_cap _ _).measurableSet
      have he : (⋃ i, E i)ᶜ = V ⁻¹' (⋃ i, cap (v i) (c i))ᶜ := by
        rw [preimage_compl, preimage_iUnion]
      rw [he, hpre _ hU.compl, probReal_compl_eq_one_sub hU]
      exact le_rfl
    · rw [total, Finset.mul_sum]
      exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => herr i)

/-- Combine all three small errors into the desired multiple of `η(t+t²)`. -/
theorem combine_errors {C t α β q K B η : ℝ} (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hα : α ≤ B*η) (hβ : β ≤ B*η) (hq : q ≤ B*η)
    (hc : C ≤ 1 - Real.exp (-t) + (2*(K*η)+q)*t +
      (α + β*(1+t))*(1+K*η)*t) :
    C ≤ 1 - Real.exp (-t) + (2*K+B+2*B*(1+K))*(t+t^2)*η := by
  refine hc.trans ?_
  calc
    _ ≤ 1 - Real.exp (-t) + (2*(K*η)+B*η)*t +
          (B*η + B*η*(1+t))*(1+K)*t := by
      have h : 1 + K*η ≤ 1 + K := by gcongr; exact mul_le_of_le_one_right hK hη'
      have h' : α + β*(1+t) ≤ B*η + B*η*(1+t) := by gcongr
      exact add_le_add (by gcongr)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h' h (by positivity) (by positivity)) ht)
    _ ≤ _ := by
      linarith only [show 0 ≤ (2*K+B+B*(1+K))*t^2*η by positivity]

end AWGN.Tangent
