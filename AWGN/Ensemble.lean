import AWGN.SphericalCode

/-!
# Distribution of a message error under the spherical code ensemble

Isolate the transmitted direction by a measure-preserving split. With this
direction fixed, a single reflection puts it at the pole and preserves the
joint law of all competitors. The reflection is chosen separately for each
section, so its dependence on the transmitted direction need not be measurable.
-/

noncomputable section
open MeasureTheory

namespace AWGN.Competition

variable {n m : ℕ} [NeZero n]

private theorem map_to_pole (i : Fin (m + 1)) (p : Direction n)
    {f : (Fin (m + 1) → Direction n) → ℝ} {g : (Fin m → Direction n) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ (v : Fin (m + 1) → Direction n) (e : Space n ≃ₗᵢ[ℝ] Space n),
      e (v i) = (p : Space n) → f v = g (fun j => rotate e (v (i.succAbove j)))) :
    (Measure.pi (fun _ : Fin (m + 1) => uniform n)).map f =
      (Measure.pi (fun _ : Fin m => uniform n)).map g := by
  let ν := Measure.pi (fun _ : Fin m => uniform n)
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Direction n) i
  have hsplit : MeasurePreserving split.symm ((uniform n).prod ν)
      (Measure.pi (fun _ : Fin (m + 1) => uniform n)) :=
    (measurePreserving_piFinSuccAbove (fun _ => uniform n) i).symm
  let F := f ∘ split.symm
  have hF : Measurable F := hf.comp split.symm.measurable
  have hsec (u : Direction n) : ν.map (fun v => F (u, v)) = ν.map g := by
    let e := (ℝ ∙ ((u : Space n) - (p : Space n)))ᗮ.reflection
    have he : e u = (p : Space n) :=
      Submodule.reflection_sub ((norm_direction u).trans (norm_direction p).symm)
    let R := fun v : Fin m → Direction n => fun j => rotate e (v j)
    have hR : MeasurePreserving R ν ν :=
      measurePreserving_pi (fun _ => uniform n) (fun _ => uniform n)
        (f := fun _ => rotate e) (fun _ => ⟨measurable_rotate e, map_rotate_uniform e⟩)
    have heq : (fun v => F (u, v)) = g ∘ R := by
      funext v
      have h0 := split.apply_symm_apply (u, v)
      have h1 : split.symm (u, v) i = u := congrArg Prod.fst h0
      have h2 (j : Fin m) : split.symm (u, v) (i.succAbove j) = v j :=
        congrFun (congrArg Prod.snd h0) j
      exact (h (split.symm (u, v)) e (by rw [h1, he])).trans
        (congrArg g (funext fun j => congrArg (rotate e) (h2 j)))
    rw [heq, ← Measure.map_map hg hR.measurable, hR.map_eq]
  rw [← hsplit.map_eq, Measure.map_map hf hsplit.measurable]
  change ((uniform n).prod ν).map F = ν.map g
  ext s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hs.preimage hF)]
  have hs' (u : Direction n) : ν (Prod.mk u ⁻¹' (F ⁻¹' s)) = (ν.map g) s := by
    rw [← hsec u, Measure.map_apply (show Measurable (fun v => F (u, v)) from
      hF.comp (measurable_const.prodMk measurable_id')) hs]
    rfl
  simp_rw [hs']
  rw [lintegral_const, measure_univ, mul_one]

/-- The conditional score error of any message has the fixed-pole law.
The identity counts score ties as losses on both sides. -/
theorem map_scoreError (P : ℝ) (i : Fin (m + 1)) :
    (Measure.pi (fun _ : Fin (m + 1) => uniform n)).map (scoreError P i) =
      (Measure.pi (fun _ : Fin m => uniform n)).map (error P) :=
  map_to_pole i (pole n) (measurable_scoreError P i) (measurable_error P) (scoreError_eq P i)

end AWGN.Competition
