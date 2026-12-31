import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The finite-blocklength Gaussian channel

`FourthOrderTheorem` states the manuscript's channel theorem as a proposition.
The reductions at the end separate achievability from the converse.
Module `AWGN.Main` proves the theorem. Each decoder represents a Borel partition by its fibers. The noise has
the same law conditional on every message, implementing independence directly.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace AWGN.Channel

/-- The transmitted and received vectors live in Euclidean space with the ℓ² norm. -/
abbrev Signal (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A deterministic encoder and a total, measurable decoder. Codewords may coincide. -/
structure Code (n M : ℕ) where
  encode : Fin M → Signal n
  decode : Signal n → Fin M
  measurable_decode : Measurable decode

variable {n M : ℕ} {P ε : ℝ}

/-- The set of noise realizations that cause an error on message `i`. -/
def Code.errorEvent (C : Code n M) (i : Fin M) : Set (Signal n) :=
  {z | C.decode (C.encode i + z) ≠ i}

theorem Code.measurableSet_errorEvent (C : Code n M) (i : Fin M) :
    MeasurableSet (C.errorEvent i) :=
  ((measurableSet_singleton i).preimage
    (C.measurable_decode.comp (measurable_id.const_add (C.encode i)))).compl

/-- Conditional probability of error under independent standard Gaussian noise. -/
def Code.error (C : Code n M) (i : Fin M) : ℝ :=
  (stdGaussian (Signal n)).real (C.errorEvent i)

theorem Code.error_mem_Icc (C : Code n M) (i : Fin M) : C.error i ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Equiprobable messages. All feasible sizes are required to be positive. -/
def Code.averageError (C : Code n M) : ℝ :=
  (∑ i, C.error i) / (M : ℝ)

/-- The two codeword energy constraints. -/
inductive PowerConstraint
  | equal
  | peak

/-- Mean error under a uniform prior or worst-case conditional error. -/
inductive ErrorCriterion
  | average
  | maximal

/-- Both constraints are per codeword. -/
def Code.meetsPower (C : Code n M) (p : PowerConstraint) (P : ℝ) : Prop :=
  match p with
  | .equal => ∀ i, ‖C.encode i‖ ^ 2 = n * P
  | .peak  => ∀ i, ‖C.encode i‖ ^ 2 ≤ n * P

/-- A pointwise bound on all conditional errors expresses the maximal-error criterion. -/
def Code.meetsError (C : Code n M) (e : ErrorCriterion) (ε : ℝ) : Prop :=
  match e with
  | .average => C.averageError ≤ ε
  | .maximal => ∀ i, C.error i ≤ ε

/-- The feasible integers for the finite-blocklength optimization. -/
def sizes (p : PowerConstraint) (e : ErrorCriterion) (n : ℕ) (P ε : ℝ) : Set ℕ :=
  {M | 0 < M ∧ ∃ C : Code n M, C.meetsPower p P ∧ C.meetsError e ε}

theorem Code.averageError_le_of_maximal (C : Code n M) (hM : 0 < M)
    (h : C.meetsError .maximal ε) : C.averageError ≤ ε := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hM : 0 < (M : ℝ))).2
  calc
    ∑ i, C.error i ≤ ∑ _i : Fin M, ε := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = ε * M := by simp [mul_comm]

/-- Equal-power maximal-error achievability suffices for every variant. -/
theorem strongest_subset (p : PowerConstraint) (e : ErrorCriterion) :
    sizes .equal .maximal n P ε ⊆ sizes p e n P ε := by
  rintro m ⟨hm, C, hp, he⟩
  refine ⟨hm, C, ?_, ?_⟩
  · cases p with
    | equal => exact hp
    | peak => exact fun i ↦ (hp i).le
  · cases e with
    | average => exact C.averageError_le_of_maximal hm he
    | maximal => exact he

/-- A peak-power average-error converse applies to every variant. -/
theorem subset_weakest (p : PowerConstraint) (e : ErrorCriterion) :
    sizes p e n P ε ⊆ sizes .peak .average n P ε := by
  rintro m ⟨hm, C, hp, he⟩
  refine ⟨hm, C, ?_, ?_⟩
  · cases p with
    | equal => exact fun i ↦ (hp i).le
    | peak => exact hp
  · cases e with
    | average => exact he
    | maximal => exact C.averageError_le_of_maximal hm he

/-- A singleton message can always be sent without error in positive dimension. -/
theorem one_mem_sizes (p : PowerConstraint) (e : ErrorCriterion)
    (hn : 0 < n) (hP : 0 ≤ P) (hε : 0 ≤ ε) : 1 ∈ sizes p e n P ε := by
  let C : Code n 1 := {
    encode := fun _ ↦ PiLp.single 2 ⟨0, hn⟩ (Real.sqrt (n * P))
    decode := fun _ ↦ 0
    measurable_decode := measurable_const }
  apply strongest_subset p e
  refine ⟨by decide, C, ?_, ?_⟩
  · intro i
    simpa only [C, PiLp.norm_single, Real.norm_eq_abs, sq_abs] using
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    simpa [Code.error, Code.errorEvent, C, hi] using hε

/-! ## Passing to a smaller message set -/

/-- Restrict to a list of distinct message indices. If the original decoder outputs a
deleted index, the new decoder assigns some retained index. -/
def Code.subcode (C : Code n M) {m : ℕ} [NeZero m] (f : Fin m ↪ Fin M) : Code n m where
  encode := C.encode ∘ f
  decode := Function.invFun f ∘ C.decode
  measurable_decode := (measurable_of_finite _).comp C.measurable_decode

theorem Code.error_subcode_le (C : Code n M) {m : ℕ} [NeZero m]
    (f : Fin m ↪ Fin M) (i : Fin m) :
    (C.subcode f).error i ≤ C.error (f i) := by
  refine measureReal_mono ?_
  intro z
  change Function.invFun f (C.decode (C.encode (f i) + z)) ≠ i →
    C.decode (C.encode (f i) + z) ≠ f i
  intro h hdec
  apply h
  rw [hdec]
  exact Function.leftInverse_invFun f.injective i

theorem Code.meetsPower_subcode (C : Code n M) {m : ℕ} [NeZero m]
    (f : Fin m ↪ Fin M) {p : PowerConstraint} (h : C.meetsPower p P) :
    (C.subcode f).meetsPower p P := by
  cases p <;> exact fun i ↦ h (f i)

/-- Removing a message of largest error preserves any average error threshold.
If this message already meets the threshold, all remaining messages meet it
individually. Otherwise removing it decreases the sum of errors by at least ε. -/
theorem Code.averageError_delete_le [NeZero M] (C : Code n (M + 1))
    (j : Fin (M + 1)) (hj : ∀ i, C.error i ≤ C.error j)
    (h : C.averageError ≤ ε) : (C.subcode j.succAboveEmb).averageError ≤ ε := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rcases le_total (C.error j) ε with hsmall | hlarge
  · apply Code.averageError_le_of_maximal _ hM
    exact fun i ↦ (C.error_subcode_le _ i).trans ((hj _).trans hsmall)
  · have hsum := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos M) : 0 < (↑(M + 1) : ℝ))).mp h
    rw [Fin.sum_univ_succAbove C.error j, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm (ε * ↑M)] at hsum
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM : 0 < (M : ℝ))).mpr
    calc
      ∑ i, (C.subcode j.succAboveEmb).error i ≤ ∑ i, C.error (j.succAbove i) :=
        Finset.sum_le_sum fun i _ ↦ C.error_subcode_le j.succAboveEmb i
      _ ≤ ε * M := le_of_add_le_add_left (hsum.trans (add_le_add_left hlarge _))

theorem mem_sizes_of_succ_mem {p : PowerConstraint} {e : ErrorCriterion}
    (hM : 0 < M) (h : M + 1 ∈ sizes p e n P ε) : M ∈ sizes p e n P ε := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨_, C, hp, he⟩ := h
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image C.error Finset.univ_nonempty
  refine ⟨hM, C.subcode j.succAboveEmb, C.meetsPower_subcode _ hp, ?_⟩
  cases e with
  | average => exact C.averageError_delete_le j (fun i ↦ hj i (Finset.mem_univ i)) he
  | maximal => exact fun i ↦ (C.error_subcode_le _ i).trans (he _)

/-- Feasible message counts are downward closed among positive integers.
In particular, excluding one size suffices to exclude every larger code. -/
theorem mem_sizes_of_le {p : PowerConstraint} {e : ErrorCriterion} {m : ℕ}
    (hm : 0 < m) (hle : m ≤ M) (h : M ∈ sizes p e n P ε) : m ∈ sizes p e n P ε := by
  induction M, hle using Nat.le_induction with
  | base => exact h
  | succ _ hk ih => exact ih (mem_sizes_of_succ_mem (hm.trans_le hk) h)

/-! ## Standard normal distribution and its inverse -/

/-- The standard normal cumulative distribution function. -/
def normalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)

theorem continuous_normalCDF : Continuous normalCDF := by
  let μ := gaussianReal 0 1
  change Continuous (cdf μ)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  apply le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
  have hatom : μ {x} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton x)
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, hatom] at h
  exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm)

theorem strictMono_normalCDF : StrictMono normalCDF := by
  intro x y hxy
  have h : 0 < (gaussianReal 0 1) (Ioc x y) :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))
  rw [← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc] at h
  exact sub_pos.mp (ENNReal.ofReal_pos.mp h)

/-- Only evaluated at interior probabilities in the channel theorem. -/
def normalQuantile : ℝ → ℝ := Function.invFun normalCDF

theorem normalCDF_normalQuantile (hε : ε ∈ Ioo (0 : ℝ) 1) :
    normalCDF (normalQuantile ε) = ε := by
  apply Function.invFun_eq
  exact intermediate_value_univ₂_eventually₂ continuous_normalCDF continuous_const
    (((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_lt_const hε.1).mono fun _ h ↦ h.le)
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_lt hε.2).mono fun _ h ↦ h.le)

theorem normalQuantile_normalCDF (x : ℝ) : normalQuantile (normalCDF x) = x :=
  Function.leftInverse_invFun strictMono_normalCDF.injective x

/-! ## Centering and error scale -/

def capacity (P : ℝ) : ℝ := Real.log (1 + P) / 2

def dispersion (P : ℝ) : ℝ := P * (P + 2) / (2 * (P + 1) ^ 2)

/-- The constant term for Shannon's cone bound, with `z = Φ⁻¹(ε)`. -/
def coneConstant (P z : ℝ) : ℝ :=
  (P ^ 3 + 4 * P ^ 2 + 6 * P + 6) / (6 * (1 + P) ^ 2 * (P + 2)) * z ^ 2
    + P * (5 * P + 9) / (6 * (1 + P) * (P + 2))
    + Real.log (2 * Real.pi * P / (1 + P) ^ 2) / 2

/-- The centering `Lₙ` in the manuscript, before subtracting Euler's constant. -/
def coneCenter (n : ℕ) (P ε : ℝ) : ℝ :=
  let z := normalQuantile ε
  n * capacity P + Real.sqrt (n * dispersion P) * z + Real.log n / 2 + coneConstant P z

def center (n : ℕ) (P ε : ℝ) : ℝ :=
  coneCenter n P ε - Real.eulerMascheroniConstant

def remainder (n : ℕ) : ℝ :=
  Real.log n ^ (3 / 2 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)

theorem remainder_nonneg (n : ℕ) : 0 ≤ remainder n :=
  div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem tendsto_remainder : Tendsto remainder atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop (3 / 2) (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

/-! ## The channel statement and the reduction to extremal constraints -/

/-- At a fixed blocklength the optimum is attained, and its log is within
`radius` of `target`. In particular this requires the feasible set to be bounded. -/
def OptimumWithin (s : Set ℕ) (target radius : ℝ) : Prop :=
  ∃ M : ℕ, IsGreatest s M ∧ |Real.log M - target| ≤ radius

/-- The expansion for a fixed pair of constraints. The implied constant may
depend on the power, error probability and choice of constraints. -/
def FourthOrder (p : PowerConstraint) (e : ErrorCriterion) (P ε : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    OptimumWithin (sizes p e n P ε) (center n P ε) (D * remainder n)

/-- The main channel theorem of the paper. A proposition specifying the proof goal. -/
def FourthOrderTheorem : Prop :=
  ∀ P ε : ℝ, 0 < P → ε ∈ Ioo (0 : ℝ) 1 →
    ∀ p e, FourthOrder p e P ε

/-- For any feasible sizes, a uniform upper bound on their logs prevents an
unbounded message count. -/
theorem sizes_bddAbove_of_log_le {p : PowerConstraint} {e : ErrorCriterion} {U : ℝ}
    (h : ∀ m ∈ sizes p e n P ε, Real.log m ≤ U) :
    BddAbove (sizes p e n P ε) := by
  refine ⟨⌈Real.exp U⌉₊, ?_⟩
  intro m hm
  have hm' := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm.1)).mp (h m hm)
  exact Nat.cast_le.mp (hm'.trans (Nat.le_ceil _))

/-- Finite-blocklength squeezing. A lower bound witnessed by one equal-power
maximal-error code and an upper bound for all peak-power average-error codes
trap the attained optimum in every case. -/
theorem optimumWithin_of_bounds {target radius : ℝ}
    (hl : ∃ m ∈ sizes .equal .maximal n P ε, target - radius ≤ Real.log m)
    (hu : ∀ m ∈ sizes .peak .average n P ε, Real.log m ≤ target + radius)
    (p : PowerConstraint) (e : ErrorCriterion) :
    OptimumWithin (sizes p e n P ε) target radius := by
  obtain ⟨m, hm, hml⟩ := hl
  have hm' := strongest_subset p e hm
  have hb := (sizes_bddAbove_of_log_le hu).mono (subset_weakest p e)
  have hopt : IsGreatest (sizes p e n P ε) (sSup (sizes p e n P ε)) :=
    ⟨Nat.sSup_mem (nonempty_of_mem hm') hb, fun _ hi ↦ le_csSup hb hi⟩
  refine ⟨_, hopt, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact sub_le_iff_le_add'.mpr (hu _ (subset_weakest p e hopt.1))
  · exact sub_le_comm.mp (hml.trans (Real.log_le_log
      (Nat.cast_pos.mpr hm.1) (Nat.cast_le.mpr (hopt.2 hm'))))

/-- The two extremal estimates used in the proof. The achievability
bound only calls for one code at each sufficiently large blocklength. -/
def ExtremalBounds (P ε : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
    (∃ m ∈ sizes .equal .maximal n P ε, center n P ε - D * remainder n ≤ Real.log m) ∧
    (∀ m ∈ sizes .peak .average n P ε, Real.log m ≤ center n P ε + D * remainder n)

/-- Combining the two extreme cases does not require a common implicit
constant as input. -/
theorem fourthOrder_iff_extremalBounds :
    (∀ p e, FourthOrder p e P ε) ↔ ExtremalBounds P ε := by
  constructor
  · intro h
    obtain ⟨A, hA, ha⟩ := h .equal .maximal
    obtain ⟨B, _, hb⟩ := h .peak .average
    refine ⟨max A B, hA.trans_le (le_max_left A B), ?_⟩
    filter_upwards [ha, hb] with n h₁ h₂
    obtain ⟨m, hm, hlo⟩ := h₁
    obtain ⟨k, hk, hhi⟩ := h₂
    constructor
    · refine ⟨m, hm.1, ?_⟩
      have hle := (abs_sub_le_iff.mp hlo).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left A B) (remainder_nonneg n))
      exact sub_le_comm.mp hle
    · intro j hj
      have hle := (abs_sub_le_iff.mp hhi).1.trans
        (mul_le_mul_of_nonneg_right (le_max_right A B) (remainder_nonneg n))
      exact (Real.log_le_log (Nat.cast_pos.mpr hj.1) (Nat.cast_le.mpr (hk.2 hj))).trans
        (sub_le_iff_le_add'.mp hle)
  · rintro ⟨D, hD, h⟩ p e
    exact ⟨D, hD, h.mono fun _ hn ↦ optimumWithin_of_bounds hn.1 hn.2 p e⟩

/-- Downward closure turns an existential achievability bound into a test at
the *least* size meeting the requested log lower bound. -/
theorem achievable_iff_ceil_mem {p : PowerConstraint} {e : ErrorCriterion} (L : ℝ) :
    (∃ m ∈ sizes p e n P ε, L ≤ Real.log m) ↔ ⌈Real.exp L⌉₊ ∈ sizes p e n P ε := by
  have hpos := Nat.ceil_pos.mpr (Real.exp_pos L)
  constructor
  · rintro ⟨m, hm, hl⟩
    have hle := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hm.1)).mp hl
    exact mem_sizes_of_le hpos (Nat.ceil_le.mpr hle) hm
  · intro h
    exact ⟨_, h, (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hpos)).mpr (Nat.le_ceil _)⟩

/-- The converse is equivalent to infeasibility of the first size that would
strictly violate the log upper bound. -/
theorem converse_iff_floor_succ_notMem {p : PowerConstraint} {e : ErrorCriterion} (U : ℝ) :
    (∀ m ∈ sizes p e n P ε, Real.log m ≤ U) ↔
      ⌊Real.exp U⌋₊ + 1 ∉ sizes p e n P ε := by
  constructor
  · intro h hm
    have hle := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm.1)).mp (h _ hm)
    exact Nat.not_succ_le_self _ (Nat.le_floor hle)
  · intro h m hm
    have hle : m ≤ ⌊Real.exp U⌋₊ :=
      le_of_not_gt fun hlt ↦ h (mem_sizes_of_le (Nat.succ_pos _) (Nat.succ_le_of_lt hlt) hm)
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm.1)).mpr
      ((Nat.cast_le.mpr hle).trans (Nat.floor_le (Real.exp_pos U).le))

/-- An exact two-size criterion for the four expansions. Rounding is inward
for the lower bound and strictly outward for the excluded upper size. These
choices avoid an additional asymptotic rounding estimate. -/
theorem fourthOrder_iff_two_sizes :
    (∀ p e, FourthOrder p e P ε) ↔
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
        ⌈Real.exp (center n P ε - D * remainder n)⌉₊ ∈ sizes .equal .maximal n P ε ∧
        ⌊Real.exp (center n P ε + D * remainder n)⌋₊ + 1 ∉ sizes .peak .average n P ε := by
  rw [fourthOrder_iff_extremalBounds]
  simp only [ExtremalBounds, achievable_iff_ceil_mem, converse_iff_floor_succ_notMem]

end AWGN.Channel

