import AWGN.CapQuantile
import AWGN.CoveringTheorem

/-!
# Coverage on the total-area scale

The comparison argument uses the distribution function of the smallest
scaled cap area. On the physical interval this is exactly the covered
fraction of the sphere. Its monotone extension lets us work with a
measurable function on the entire real line.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Real RealInnerProductSpace
namespace AWGN.Cone
variable {n M : ℕ}

def covered (v : Fin M → Direction n) (t : ℝ) : ℝ :=
  (uniform n).real {u | ∃ i, M * capArea n ⟪(u : Space n), (v i : Space n)⟫ ≤ t}

def baseline (M : ℕ) (t : ℝ) : ℝ := 1 - (1-t/M)^M

theorem measurable_covered [NeZero n] (v : Fin M → Direction n) :
    Measurable (covered v) := by
  apply Monotone.measurable
  intro a b hab
  exact measureReal_mono (fun _ ⟨i,hi⟩ => ⟨i,hi.trans hab⟩)

theorem measurable_baseline (M : ℕ) : Measurable (baseline M) := by
  unfold baseline
  fun_prop

variable [NeZero M] {t : ℝ}

theorem area_fraction_mem (ht : t ∈ Icc (0:ℝ) M) : t / M ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg ht.1 (by positivity), (div_le_one (Nat.cast_pos.mpr (NeZero.pos M))).mpr ht.2⟩

theorem covered_eq (hn : 2 ≤ n) (v : Fin M → Direction n) (ht : t ∈ Icc (0:ℝ) M) :
    covered v t = coverage (fun _ => capQuantile n (t/M)) v := by
  unfold covered coverage
  congr 1
  ext u
  simp only [mem_setOf_eq, mem_iUnion, cap]
  apply exists_congr
  intro i
  rw [← le_div_iff₀' (show 0 < (M:ℝ) from Nat.cast_pos.mpr (NeZero.pos M)),
    capArea_le_iff_capQuantile_le hn (inner_direction_mem u (v i)) (area_fraction_mem ht)]

theorem total_quantile (hn : 2 ≤ n) (ht : t ∈ Icc (0:ℝ) M) :
    total (m := M) n (fun _ => capQuantile n (t/M)) = t := by
  simp only [total, capArea_capQuantile hn (area_fraction_mem ht), Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin]
  field_simp [NeZero.ne M]

theorem covered_le (hn : 2 ≤ n) (v : Fin M → Direction n) (ht : t ∈ Icc (0:ℝ) M) :
    covered v t ≤ t := by
  haveI : NeZero n := ⟨by omega⟩
  rw [covered_eq hn v ht]
  apply le_trans _ (total_quantile hn ht).le
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ =>
    (cap_real_eq (v i) _).le)

theorem baseline_ge (ht : t ∈ Icc (0:ℝ) M) :
    1 - Real.exp (-t) ≤ baseline M t := by
  apply sub_le_sub_left
  have h : 1-t/M ≤ Real.exp (-(t/M)) := by linarith [Real.add_one_le_exp (-(t/M))]
  apply (pow_le_pow_left₀ (sub_nonneg.mpr (area_fraction_mem ht).2) h M).trans
  rw [← Real.exp_nat_mul, show (M:ℝ)* -(t/M) = -t by field_simp [NeZero.ne M]]

private theorem exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2/2 := by
  let f (y : ℝ) := 1-y+y^2/2-Real.exp (-y)
  have hd (y : ℝ) : HasDerivAt f (0-1+2*y/2-Real.exp (-y)*(-1)) y := by
    unfold f
    convert (((hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 2).div_const 2)).sub ((hasDerivAt_id' y).neg.exp) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply]; ring)
  have h : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y _
    rw [(hd y).deriv]
    linarith [Real.add_one_le_exp (-y)]
  have := h (self_mem_Ici) hx hx
  simpa [f, sub_nonneg] using this

theorem gap_small (hn : 2 ≤ n) (v : Fin M → Direction n) (ht : t ∈ Icc (0:ℝ) M) :
    covered v t - baseline M t ≤ t^2/2 := by
  linarith [covered_le hn v ht, baseline_ge ht, exp_neg_le ht.1]

theorem gap_large [NeZero n] (v : Fin M → Direction n) (ht : t ∈ Icc (0:ℝ) M) :
    covered v t - baseline M t ≤ Real.exp (-t) := by
  have h : covered v t ≤ 1 := measureReal_le_one
  linarith [baseline_ge ht]

end AWGN.Cone
