import AWGN.CapQuantile
import AWGN.ConeWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The curvature measure in the equal-power comparison

The function `gPrime` is the likelihood weight at area quantile `t/M`,
divided by the message count. It is continuous at both endpoints but its
derivative need only exist in the interior. The fundamental theorem for
nonnegative derivatives gives both integrability and the exact tail mass.
-/

noncomputable section
open MeasureTheory Set Filter Topology

namespace AWGN.Cone

variable {n M : ℕ} {t a b : ℝ}

/-- The slope of the probability assigned to a cone of relative area `t/M`. -/
def gPrime (n M : ℕ) (P t : ℝ) : ℝ := weight n P (capQuantile n (t / M)) / M

/-- The measure with density `-g''` on the open interval `(0,M)`. -/
def curvature (n M : ℕ) (P : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 (M : ℝ))).withDensity
    (fun t => ENNReal.ofReal (-deriv (gPrime n M P) t))

theorem ae_mem_Ioo_curvature (n M : ℕ) (P : ℝ) :
    ∀ᵐ t ∂curvature n M P, t ∈ Ioo (0 : ℝ) M :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem ae_mem_Icc_curvature (n M : ℕ) (P : ℝ) :
    ∀ᵐ t ∂curvature n M P, t ∈ Icc (0 : ℝ) M :=
  (ae_mem_Ioo_curvature n M P).mono fun _ ht => Ioo_subset_Icc_self ht

theorem curvature_absolutelyContinuous (n M : ℕ) (P : ℝ) :
    curvature n M P ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le
    Measure.restrict_le_self)

instance curvature_nullSingletonClass (n M : ℕ) (P : ℝ) :
    NullSingletonClass (curvature n M P) :=
  ⟨fun x => curvature_absolutelyContinuous n M P (measure_singleton x)⟩

theorem gPrime_pos (n M : ℕ) [NeZero M] (P t : ℝ) : 0 < gPrime n M P t :=
  div_pos (weight_pos _ _ _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))

variable [NeZero M]

private theorem div_mem (ht : t ∈ Icc (0 : ℝ) M) : t / M ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht.1 (Nat.cast_nonneg M),
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))).mpr ht.2⟩

theorem continuousOn_gPrime (hn : 2 ≤ n) (P : ℝ) :
    ContinuousOn (gPrime n M P) (Icc 0 M) :=
  ((continuous_weight n P).comp_continuousOn
    ((continuousOn_capQuantile hn).comp (continuousOn_id.div_const _) fun _ ht => div_mem ht)).div_const _

theorem antitoneOn_gPrime (hn : 2 ≤ n) (P : ℝ) :
    AntitoneOn (gPrime n M P) (Icc 0 M) := by
  intro x hx y hy h
  exact div_le_div_of_nonneg_right (monotone_weight n P
    ((strictAntiOn_capQuantile hn).antitoneOn (div_mem hx) (div_mem hy)
      (div_le_div_of_nonneg_right h (Nat.cast_nonneg M)))) (Nat.cast_nonneg M)

theorem differentiableAt_gPrime (hn : 2 ≤ n) (P : ℝ) (ht : t ∈ Ioo (0 : ℝ) M) :
    DifferentiableAt ℝ (gPrime n M P) t := by
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hq : t / M ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hM, (div_lt_one hM).mpr ht.2⟩
  exact ((differentiable_weight n P _).comp t
    ((hasDerivAt_capQuantile hn hq).differentiableAt.comp t
      (differentiableAt_id.div_const _))).div_const _

theorem deriv_gPrime_nonpos (hn : 2 ≤ n) (P : ℝ) (ht : t ∈ Ioo (0 : ℝ) M) :
    deriv (gPrime n M P) t ≤ 0 := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact (antitoneOn_gPrime hn P).derivWithin_nonpos

/-- Integrating the nonnegative density over a subinterval amounts to a
difference of slopes. The endpoints `0` and `M` are allowed. -/
theorem curvature_Icc_eq_ofReal (hn : 2 ≤ n) (P : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    curvature n M P (Icc a b) = ENNReal.ofReal (gPrime n M P a - gPrime n M P b) := by
  let k := fun x => -deriv (gPrime n M P) x
  have hsub : Icc a b ⊆ Icc (0 : ℝ) M := Icc_subset_Icc ha hb
  have hsub' : Ioo a b ⊆ Ioo (0 : ℝ) M := Ioo_subset_Ioo ha hb
  have hc := ((continuousOn_gPrime (M := M) hn P).mono hsub).neg
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (-(gPrime n M P)) (k x) x :=
    (differentiableAt_gPrime hn P (hsub' hx)).hasDerivAt.neg
  have hk (x : ℝ) (hx : x ∈ Ioo a b) : 0 ≤ k x :=
    neg_nonneg.mpr (deriv_gPrime_nonpos hn P (hsub' hx))
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hk
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)
  rw [intervalIntegral.integral_of_le hab, Pi.neg_apply, Pi.neg_apply, neg_sub_neg] at hval
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc a b)] k := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono hk
  have he : (Icc a b ∩ Ioo (0 : ℝ) M : Set ℝ) =ᵐ[volume] Ioc a b := by
    refine (ae_eq_set_inter (EventuallyEq.refl _ _) Ioo_ae_eq_Icc).trans ?_
    rw [inter_eq_left.mpr hsub]
    exact Ioc_ae_eq_Icc.symm
  rw [curvature, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Measure.restrict_congr_set he, ← ofReal_integral_eq_lintegral_ofReal hi hpos, hval]

theorem curvature_Icc (hn : 2 ≤ n) (P : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    (curvature n M P).real (Icc a b) = gPrime n M P a - gPrime n M P b := by
  rw [measureReal_def, curvature_Icc_eq_ofReal hn P ha hab hb, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (antitoneOn_gPrime hn P ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab)

theorem curvature_tail (hn : 2 ≤ n) (P : ℝ) (ht : t ∈ Icc (0 : ℝ) M) :
    (curvature n M P).real (Icc t M) = gPrime n M P t - gPrime n M P M :=
  curvature_Icc hn P ht.1 ht.2 le_rfl

theorem isFiniteMeasure_curvature (hn : 2 ≤ n) (P : ℝ) :
    IsFiniteMeasure (curvature n M P) := by
  have hfull : Icc (0 : ℝ) M =ᵐ[curvature n M P] univ := by
    filter_upwards [ae_mem_Icc_curvature n M P] with x hx
    exact propext ⟨fun _ => mem_univ x, fun _ => hx⟩
  constructor
  rw [← measure_congr hfull, curvature_Icc_eq_ofReal hn P le_rfl (Nat.cast_nonneg M) le_rfl]
  exact ENNReal.ofReal_lt_top

end AWGN.Cone
