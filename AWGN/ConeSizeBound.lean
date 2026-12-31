import AWGN.ConeBound
import AWGN.ConeThreshold
import AWGN.Optimum

/-!
# Finite-blocklength bound by the reciprocal cone area

The angular CDF is nondecreasing and its ε-quantile is unique. Hence
the CDF bound on equal-power decoding gives a bound on the actual message
count for either error criterion.
-/

noncomputable section
open MeasureTheory Set

namespace AWGN.Cone
open Channel Thresholds

variable {n M : ℕ} {P ε : ℝ}

/-- Shannon's bound as a comparison of message counts. -/
theorem le_coneSize [NeZero M] (hn : 2 ≤ n) (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (C : Code n M) (hC : C.meetsPower .equal P) (he : C.averageError ≤ ε) :
    (M : ℝ) ≤ coneSize n P ε := by
  haveI : NeZero n := ⟨by omega⟩
  have hpos : 0 < coneSize n P ε := inv_pos.mpr (coneArea_spec hn hP hε).1.1
  obtain ⟨hlog, hval⟩ := cone_spec hn hP hε
  by_contra! h
  have hl := Real.log_lt_log hpos h
  have h₁ := (angularCDF_le_averageError hn hP C hC).trans he
  have h₂ : Scalar.angularCDF n P (Real.log (coneSize n P ε)) ≤ Scalar.angularCDF n P (Real.log M) :=
    measureReal_mono fun _ hz ↦ le_trans hz hl.le
  have hCDF : Scalar.angularCDF n P (Real.log M) = ε :=
    le_antisymm h₁ (hval.symm.le.trans h₂)
  exact hl.ne ((cone_unique hn hP hε).unique ⟨hlog.le, hval⟩ ⟨(hlog.trans hl).le, hCDF⟩)

/-- A common upper bound on all equal-power feasible sizes, for either
average or maximal conditional error. -/
theorem size_le_coneSize (hn : 2 ≤ n) (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    {e : ErrorCriterion} (h : M ∈ sizes .equal e n P ε) :
    (M : ℝ) ≤ coneSize n P ε := by
  obtain ⟨hM, C, hC, he⟩ := h
  haveI : NeZero M := ⟨hM.ne'⟩
  apply le_coneSize hn hP hε C hC
  cases e with
  | average => exact he
  | maximal => exact C.averageError_le_of_maximal hM he

theorem optimum_le_coneSize (hn : 2 ≤ n) (hP : 0 < P) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (e : ErrorCriterion) :
    (optimum .equal e n P ε : ℝ) ≤ coneSize n P ε :=
  size_le_coneSize hn hP hε (isGreatest_optimum .equal e (by omega) hP.le ⟨hε.1.le, hε.2⟩).1

end AWGN.Cone
