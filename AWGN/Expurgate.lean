import AWGN.Channel
import Mathlib.MeasureTheory.Integral.Average

/-!
# From second moments to maximal error

For some realization of the random code the total squared deviation is at
most its expectation. Each message exceeding the prescribed threshold costs
at least `r²` of this sum. The remaining messages form a subcode.
-/

noncomputable section
open MeasureTheory Filter

namespace AWGN.Channel

variable {n M N : ℕ} {P e r v : ℝ}

/-- Choose distinct messages with a small upper bound on individual error. -/
theorem select_of_sq_sum (cost : Fin N → ℝ) (hr : 0 < r)
    (hs : ∑ i, (cost i - e) ^ 2 < ((N : ℝ) - M + 1) * r ^ 2) :
    ∃ f : Fin M ↪ Fin N, ∀ i, cost (f i) ≤ e + r := by
  let good := fun i => cost i ≤ e + r
  let G := Finset.univ.filter good
  let B := Finset.univ.filter (fun i => ¬ good i)
  have hsum : (B.card : ℝ) * r ^ 2 ≤ ∑ i, (cost i - e) ^ 2 := by
    calc
      _ = ∑ _i ∈ B, r ^ 2 := by simp
      _ ≤ ∑ i ∈ B, (cost i - e) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hr.le ?_ _
        have h := lt_of_not_ge (show ¬ cost i ≤ e + r from (Finset.mem_filter.mp hi).2)
        linarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have hcard : G.card + B.card = N := by
    simpa [G, B] using Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  have hM : M ≤ G.card := by
    have h := lt_of_mul_lt_mul_right (hsum.trans_lt hs) (sq_nonneg _)
    have h' : B.card + M < N + 1 := by
      exact_mod_cast (show (B.card : ℝ) + M < N + 1 by linarith)
    omega
  refine ⟨(Fin.castLEEmb hM).trans (G.orderEmbOfFin rfl).toEmbedding, fun i => ?_⟩
  exact (Finset.mem_filter.mp (G.orderEmbOfFin_mem rfl (Fin.castLE hM i))).2

/-- Expurgation using a measurable upper bound on each individual error.
For example, a competitor tied with the sent codeword may count as an error
even if the deterministic tie rule selects the sent codeword. -/
theorem expurgate_of_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Ω → Code n N) (hM : 0 < M) (hP : ∀ ω, (C ω).meetsPower .equal P)
    (cost : Fin N → Ω → ℝ) (hle : ∀ i ω, (C ω).error i ≤ cost i ω)
    (hi : ∀ i, Integrable (fun ω => (cost i ω - e) ^ 2) μ)
    (hv : ∀ i, (∫ ω, (cost i ω - e) ^ 2 ∂μ) ≤ v) (hr : 0 < r)
    (h : N * v < ((N : ℝ) - M + 1) * r ^ 2) :
    M ∈ sizes .equal .maximal n P (e + r) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨ω, hω⟩ := exists_le_integral (integrable_finsetSum Finset.univ fun i _ => hi i)
  rw [integral_finsetSum _ (fun i _ => hi i)] at hω
  have hb : (∑ i, (cost i ω - e) ^ 2) ≤ N * v := by
    refine hω.trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i)
  obtain ⟨f, hf⟩ := select_of_sq_sum (fun i => cost i ω) hr (hb.trans_lt h)
  exact ⟨hM, (C ω).subcode f, (C ω).meetsPower_subcode _ (hP ω),
    fun i => ((C ω).error_subcode_le f i).trans ((hle (f i) ω).trans (hf i))⟩

/-- A finite-blocklength expurgation criterion. The reference error `e`
need not be the exact expectation of any particular message. -/
theorem expurgate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Ω → Code n N) (hM : 0 < M) (hP : ∀ ω, (C ω).meetsPower .equal P)
    (hi : ∀ i, Integrable (fun ω => ((C ω).error i - e) ^ 2) μ)
    (hv : ∀ i, (∫ ω, ((C ω).error i - e) ^ 2 ∂μ) ≤ v) (hr : 0 < r)
    (h : N * v < ((N : ℝ) - M + 1) * r ^ 2) :
    M ∈ sizes .equal .maximal n P (e + r) :=
  expurgate_of_majorant C hM hP (fun i ω => (C ω).error i) (fun _ _ => le_rfl) hi hv hr h

/-- The enlarged random codebook size used before deleting messages. -/
def enlargedSize (n M : ℕ) : ℕ := ⌈(1 + 1 / (n : ℝ)) * M⌉₊

/-- Exponentially small variances suffice for the `1/n` error increment,
with a dimension cutoff independent of the desired number of messages. -/
theorem eventually_expurgation_condition {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
      (enlargedSize n M : ℝ) * Real.exp (-(κ * n)) <
        ((enlargedSize n M : ℝ) - M + 1) * (1 / (n : ℝ)) ^ 2 := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop 3 hκ).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn hsmall
  intro M
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  let N := enlargedSize n M
  have hceil : (1 + 1 / (n : ℝ)) * M ≤ N := Nat.le_ceil _
  have hN : ((n : ℝ) + 1) * M ≤ n * (N : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hceil hn₀.le)
    exact le_of_eq (by field_simp)
  have hNM : 0 ≤ (N : ℝ) - M := by
    apply sub_nonneg.mpr
    exact (le_mul_of_one_le_left (Nat.cast_nonneg M) (by simp)).trans hceil
  have hgap : (N : ℝ) < 2 * n * ((N : ℝ) - M + 1) := by
    linarith [mul_nonneg (sub_nonneg.mpr hn') hNM]
  change (n : ℝ) ^ 3 / Real.exp (κ * n) < 1/2 at hsmall
  rw [Real.exp_neg]
  calc
    _ < 2 * n * ((N : ℝ) - M + 1) * (Real.exp (κ * n))⁻¹ :=
      mul_lt_mul_of_pos_right hgap (by positivity)
    _ ≤ _ := by
      have hsmall' := (div_lt_iff₀ (Real.exp_pos _)).mp hsmall
      have hgap' : 0 < (N : ℝ) - M + 1 := by linarith
      change _ ≤ ((N : ℝ) - M + 1) * _
      field_simp
      rw [mul_comm (n : ℝ) κ]
      linarith

/-- The ceiling costs at most another `1/n` on the log scale once
there are at least as many messages as coordinates. -/
theorem log_enlargedSize (hn : 1 ≤ n) (hM : n ≤ M) :
    Real.log (enlargedSize n M) - Real.log M ∈ Set.Icc (0 : ℝ) (2 / n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hM' : (n : ℝ) ≤ M := by exact_mod_cast hM
  have hm := hn'.trans_le hM'
  have hlow : (M : ℝ) ≤ enlargedSize n M :=
    (le_mul_of_one_le_left hm.le (show 1 ≤ 1 + 1 / (n : ℝ) by simp)).trans (Nat.le_ceil _)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hm hlow), sub_le_iff_le_add.mpr ?_⟩
  rw [Real.log_le_iff_le_exp (hm.trans_le hlow), Real.exp_add, Real.exp_log hm]
  refine le_trans (Nat.ceil_lt_add_one (show 0 ≤ (1 + 1 / (n : ℝ)) * M by positivity)).le
    (le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hm.le))
  field_simp
  linarith

end AWGN.Channel
