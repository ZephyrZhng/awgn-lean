import AWGN.Channel
import AWGN.Sphere

/-!
# Peak-power optimality and decoding cells

The success set is expressed in noise coordinates, whereas the cell is
a subset of the received signal space. These definitions allow repeated
codewords and any Borel decoder.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace AWGN.Ball
open Channel

variable {n M : ℕ}

/-- A peak-power encoder and decoder jointly minimizing the average error. -/
def Optimal (P : ℝ) (C : Code n M) : Prop :=
  C.meetsPower .peak P ∧ ∀ D : Code n M, D.meetsPower .peak P → C.averageError ≤ D.averageError

/-- The outputs decoded as message `i`. -/
def cell (C : Code n M) (i : Fin M) : Set (Space n) := {y | C.decode y = i}

/-- The noise realizations giving correct decoding of message `i`. -/
def success (C : Code n M) (i : Fin M) : Set (Space n) := {z | C.encode i + z ∈ cell C i}

theorem measurableSet_cell (C : Code n M) (i : Fin M) : MeasurableSet (cell C i) :=
  (measurableSet_singleton i).preimage C.measurable_decode

theorem measurableSet_success (C : Code n M) (i : Fin M) : MeasurableSet (success C i) :=
  (measurableSet_cell C i).preimage (measurable_id.const_add _)

theorem success_prob (C : Code n M) (i : Fin M) :
    (stdGaussian (Space n)).real (success C i) = 1 - C.error i := by
  have he : success C i = (C.errorEvent i)ᶜ := by
    ext z
    simp [success, cell, Code.errorEvent]
  rw [he]
  exact probReal_compl_eq_one_sub (C.measurableSet_errorEvent i)

end AWGN.Ball
