import AWGN.ConeMean

/-!
# The cone success function and its secants

On the interval of total areas from zero to M, g is the angular probability
of a cone of area t/M. It has the decreasing derivative used for comparison.
-/
noncomputable section
open MeasureTheory Set
namespace AWGN.Cone

def g (n M : ℕ) (P t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, gPrime n M P s

variable {n M : ℕ} [NeZero M] {P a b t : ℝ}

theorem g_eq_area (n : ℕ) (P : ℝ) (ht : 0 ≤ t) :
    g n M P t = ∫ q in Icc (0:ℝ) (t/M), weight n P (capQuantile n q) := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [g, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (div_nonneg ht hm.le)]
  unfold gPrime
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (fun q => weight n P (capQuantile n q)) hm.ne',
    zero_div, smul_eq_mul, mul_div_cancel_left₀ _ hm.ne']

theorem g_eq_cdf [NeZero n] (hn : 2 ≤ n) (hP : 0 < P) (ht : t ∈ Ioc (0:ℝ) M) :
    g n M P t = 1 - Scalar.angularCDF n P (Real.log (M/t)) := by
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [angularCDF_log_div hn hP hm ht, sub_sub_cancel, g_eq_area n P ht.1.le]

theorem interval_gPrime (hn : 2 ≤ n) (P : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    IntervalIntegrable (gPrime n M P) volume a b :=
  ((continuousOn_gPrime hn P).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem secants (hn : 2 ≤ n) (P : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    (b-a)*gPrime n M P b ≤ g n M P b - g n M P a ∧
    g n M P b - g n M P a ≤ (b-a)*gPrime n M P a := by
  have hi := interval_gPrime hn P ha hab hb
  have hi₀ := interval_gPrime hn P le_rfl ha (hab.trans hb)
  have h := antitoneOn_gPrime (M := M) hn P
  have hl : (∫ _ in a..b, gPrime n M P b) ≤ ∫ x in a..b, gPrime n M P x :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const hi fun x hx =>
      h ⟨ha.trans hx.1,hx.2.trans hb⟩ ⟨ha.trans hab,hb⟩ hx.2
  have hr : (∫ x in a..b, gPrime n M P x) ≤ ∫ _ in a..b, gPrime n M P a :=
    intervalIntegral.integral_mono_on hab hi intervalIntegrable_const fun x hx =>
      h ⟨ha,hab.trans hb⟩ ⟨ha.trans hx.1,hx.2.trans hb⟩ hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hr
  unfold g
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi, add_sub_cancel_left]
  exact ⟨hl,hr⟩

@[simp] theorem g_zero (n M : ℕ) (P : ℝ) : g n M P 0 = 0 := by simp [g]

theorem g_pos (hn : 2 ≤ n) (P : ℝ) (ht : t ∈ Ioc (0:ℝ) M) : 0 < g n M P t := by
  have h := (secants hn P le_rfl ht.1.le ht.2).1
  rw [sub_zero, g_zero, sub_zero] at h
  exact (mul_pos ht.1 (gPrime_pos _ _ _ _)).trans_le h

theorem hasDerivAt_g (hn : 2 ≤ n) (P : ℝ) (ht : t ∈ Ioo (0:ℝ) M) :
    HasDerivAt (g n M P) (gPrime n M P t) t := by
  have h := (continuousOn_gPrime (M := M) hn P).continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact intervalIntegral.integral_hasDerivAt_right
    (interval_gPrime hn P le_rfl ht.1.le ht.2.le)
    (((continuousOn_gPrime hn P).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter
      isOpen_Ioo t ht) h

end AWGN.Cone
