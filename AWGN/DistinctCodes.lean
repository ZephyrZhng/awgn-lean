import AWGN.Distinct
import AWGN.StrictError

/-!
# The fourth-order expansion with distinct codewords and nonempty cells

This variant makes both requirements explicit. The stronger achievability
witness still has equal power and satisfies the maximal-error criterion.
The unrestricted optimum supplies the upper bound.
-/
noncomputable section
open Filter Set
namespace AWGN.Channel

def distinctSizes (p : PowerConstraint) (e : ErrorCriterion) (n : ℕ) (P ε : ℝ) : Set ℕ :=
  {M | 0 < M ∧ ∃ C : Code n M, Function.Injective C.encode ∧ Function.Surjective C.decode ∧
    C.meetsPower p P ∧ C.meetsError e ε}

variable {P ε : ℝ}

theorem fourthOrder_distinct (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1)
    (p : PowerConstraint) (e : ErrorCriterion) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      OptimumWithin (distinctSizes p e n P ε) (center n P ε) (D * remainder n) := by
  obtain ⟨A,hA,h₁⟩ := strict_error hP hε
  obtain ⟨B,hB,h₂⟩ := fourthOrder hP hε p e
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop 2] with n hl hu hn
  obtain ⟨M,hM,hlo,C,hC,herr⟩ := hl
  obtain ⟨N,hN,hhi⟩ := hu
  obtain ⟨D,hinj,hsur,hD,hd⟩ := distinct_of_strict hn hP hε.2 C hC herr
  have hm : M ∈ distinctSizes p e n P ε := by
    refine ⟨hM,D,hinj,hsur,?_,?_⟩
    · cases p with
      | equal => exact hD
      | peak => exact fun i => (hD i).le
    cases e with
    | average => exact D.averageError_le_of_maximal hM hd
    | maximal => exact hd
  have hsub : distinctSizes p e n P ε ⊆ sizes p e n P ε := by
    rintro _ ⟨hm,F,_,_,hp,he⟩
    exact ⟨hm,F,hp,he⟩
  have hb : BddAbove (distinctSizes p e n P ε) := ⟨N, fun _ h => hN.2 (hsub h)⟩
  let K := sSup (distinctSizes p e n P ε)
  have hk : IsGreatest (distinctSizes p e n P ε) K :=
    ⟨Nat.sSup_mem (nonempty_of_mem hm) hb,fun _ h => le_csSup hb h⟩
  have hmk := Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr (hk.2 hm))
  have hkn := Real.log_le_log (Nat.cast_pos.mpr (hsub hk.1).1)
    (Nat.cast_le.mpr (hN.2 (hsub hk.1)))
  refine ⟨K,hk,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hmk,hlo,mul_nonneg hB.le (remainder_nonneg n)]
  linarith only [hkn,(abs_le.mp hhi).2,mul_nonneg hA.le (remainder_nonneg n)]

end AWGN.Channel
