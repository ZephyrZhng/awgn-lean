import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Attaining the largest covered mass

A closed incidence relation on a compact point space has upper semicontinuous
section mass for any outer regular measure. Hence a compact family of placements
admits an optimizer. This argument works even for measures charging cap boundaries.
-/

open MeasureTheory

namespace AWGN

variable {V X : Type*} [TopologicalSpace V] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X]

/-- If a section fits inside an open set, so do all nearby sections.
Approximating from outside by such sets gives upper semicontinuity of mass. -/
theorem upperSemicontinuous_measure_section (μ : Measure X) [μ.OuterRegular]
    {s : Set (V × X)} (hs : IsClosed s) :
    UpperSemicontinuous (fun v => μ {x | (v, x) ∈ s}) := by
  intro v r hr
  obtain ⟨U, hsub, hU, hμ⟩ := Set.exists_isOpen_lt_of_lt _ r hr
  have hdisj : ({v} : Set V) ×ˢ Uᶜ ⊆ sᶜ := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    change w = v at hw
    subst w
    exact fun h => hx (hsub h)
  obtain ⟨A, B, hA, _, hv, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hU.isClosed_compl.isCompact hs.isOpen_compl hdisj
  filter_upwards [hA.mem_nhds (hv (Set.mem_singleton v))] with w hw
  refine (measure_mono ?_).trans_lt hμ
  intro x hx
  by_contra hxU
  exact hAB (show (w, x) ∈ A ×ˢ B from ⟨hw, hB hxU⟩) hx

/-- A nonempty compact parameter space contains a maximizer of the section mass. -/
theorem exists_max_measure_section [CompactSpace V] [Nonempty V]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.OuterRegular]
    {s : Set (V × X)} (hs : IsClosed s) :
    ∃ v : V, ∀ w : V, μ.real {x | (w, x) ∈ s} ≤ μ.real {x | (v, x) ∈ s} := by
  have h := upperSemicontinuous_measure_section μ hs
  obtain ⟨v, _, hv⟩ := (h.upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  exact ⟨v, fun w => ENNReal.toReal_mono (measure_ne_top _ _) (hv (Set.mem_univ w))⟩

end AWGN
