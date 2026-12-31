import AWGN.ConeMeasure

/-!
# Integrating the coverage distribution

The same Fubini identity works for the best score of a deterministic code,
the smallest area of random centers, and the first moment of the curvature.
-/

noncomputable section
open MeasureTheory Set Filter
namespace AWGN.Cone

theorem integral_gPrime {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {n M : ℕ} [NeZero M] (hn : 2 ≤ n) (P : ℝ) {J f : X → ℝ}
    (hJ : Measurable J) (hb : ∀ᵐ x ∂μ, J x ∈ Icc (0:ℝ) M) (hf : Integrable f μ) :
    (∫ x, f x * gPrime n M P (J x) ∂μ) =
      (∫ x, f x ∂μ) * gPrime n M P M +
        ∫ t in Icc (0:ℝ) M, (∫ x in {x | J x ≤ t}, f x ∂μ) ∂curvature n M P := by
  haveI := isFiniteMeasure_curvature (M := M) hn P
  let ν := curvature n M P
  let T := Icc (0:ℝ) M
  let W (x : X) (t : ℝ) := if J x ≤ t then f x else 0
  have hW : Integrable (Function.uncurry W) (μ.prod (ν.restrict T)) := by
    have he : Function.uncurry W = {p : X × ℝ | J p.1 ≤ p.2}.indicator (f ∘ Prod.fst) := by
      ext p
      simp [W, Function.uncurry, indicator]
    rw [he]
    exact (hf.comp_fst _).indicator (measurableSet_le (hJ.comp measurable_fst) measurable_snd)
  have hleft : (fun x => f x * gPrime n M P (J x)) =ᵐ[μ]
      (fun x => f x * gPrime n M P M + ∫ t in T, W x t ∂ν) := by
    filter_upwards [hb] with x hx
    have he : W x = (Ici (J x)).indicator (fun _ => f x) := by
      ext t
      simp [W, indicator]
    have hi : T ∩ Ici (J x) = Icc (J x) M := by
      ext t
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [he, setIntegral_indicator measurableSet_Ici, hi, setIntegral_const, smul_eq_mul]
    unfold ν
    rw [curvature_tail hn P hx]
    ring
  have hi : Integrable (fun x => ∫ t in T, W x t ∂ν) μ := hW.integral_prod_left
  rw [integral_congr_ae hleft, integral_add (hf.mul_const _) hi,
    integral_mul_const, integral_integral_swap (f := W) hW]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    have he : (fun x => W x t) = {x | J x ≤ t}.indicator f := by
      ext x
      simp [W, indicator]
    dsimp only
    rw [he, integral_indicator (measurableSet_le hJ measurable_const)]

end AWGN.Cone
