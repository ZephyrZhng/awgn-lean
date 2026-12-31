import AWGN.Covering
import AWGN.CapQuantile

/-!
# Cap comparisons by logarithmic differentiation

For the exceptional set of the tangent perturbation, integrate the lower
bound on the logarithmic derivative of the area. For normalization, bound
the logarithmic derivative of the *density* on the entire compact interval
starting at zero. A primitive of the density times the coordinate controls
the density at the original height relative to the area there. This avoids
any positive lower bound on the displaced height.
-/

noncomputable section
open Set MeasureTheory
open scoped Real RealInnerProductSpace

namespace AWGN.CapLogRatio

variable {n m : ℕ} {c h l x : ℝ}

private theorem area_decrease (hn : 2 ≤ n) (hl : 0 < l) (hc : l ≤ c) {d : ℝ}
    (hd : 0 ≤ d) (hcd : c + d < 1) :
    capArea n (c+d) ≤ Real.exp (-(l^2/8)*n*d) * capArea n c := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos (t : ℝ) (ht : t ∈ Icc c (c+d)) : 0 < capArea n t :=
    Scalar.capArea_pos (by omega) (ht.2.trans_lt hcd)
  have hlog (t : ℝ) (ht : t ∈ Ioo c (c+d)) :
      HasDerivAt (fun x => Real.log (capArea n x)) (deriv (capArea n) t / capArea n t) t :=
    ((hasDerivAt_capArea hn (c := t)
      ⟨by linarith [ht.1], ht.2.trans hcd⟩).differentiableAt.hasDerivAt).log
        (hpos t (Ioo_subset_Icc_self ht)).ne'
  have hcont : ContinuousOn (fun t => Real.log (capArea n t)) (Icc c (c+d)) :=
    (continuous_capArea hn).continuousOn.log (fun t ht => (hpos t ht).ne')
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right c hd) hcont hlog
  rw [add_sub_cancel_left, eq_div_iff hd.ne'] at he
  have ht' := ht.2.trans hcd
  have ht₀ := (hl.trans_le hc).trans ht.1
  have hl' : l ≤ 1 := by linarith [ht.1]
  have hb : l^2/8*n ≤ -deriv (capArea n) t / capArea n t := by
    refine le_trans ?_ (Scalar.cap_log_derivative hn ht₀ ht').1
    refine le_trans ?_ ((le_div_iff₀ (by nlinarith : 0 < 1 - t^2)).mpr
      (mul_le_of_le_one_right (show 0 ≤ ((n:ℝ)-1)*t by nlinarith)
        (sub_le_self _ (sq_nonneg t))))
    have h₁ : l^2 ≤ t := by nlinarith [ht.1]
    calc
      _ = l^2 * ((n:ℝ)/8) := by ring
      _ ≤ t * ((n:ℝ)-1) := mul_le_mul h₁ (by linarith) (by positivity) ht₀.le
      _ = _ := mul_comm _ _
  have hp := Scalar.capArea_pos (n := n) (by omega) hcd
  have hc' := Scalar.capArea_pos (n := n) (by omega) (show c < 1 by linarith)
  rw [← Real.log_le_log_iff hp (mul_pos (Real.exp_pos _) hc'),
    Real.log_mul (Real.exp_pos _).ne' hc'.ne', Real.log_exp]
  rw [neg_div] at hb
  linarith only [he, mul_le_mul_of_nonneg_right hb hd.le]

private theorem above_one [NeZero n] (hc : 1 < c) : capArea n c = 0 := by
  let p : Direction n := axis 0
  have he : cap p c = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hc.not_ge (le_trans hx (inner_direction_mem x p).2)
  rw [← cap_real_eq p, he, measureReal_empty]

/-- The exceptional caps cost an exponentially small multiple of the total area. -/
theorem coverage_exception_le (hl : 0 < l) (hn : 8 ≤ (n : ℝ) * l ^ 2)
    (a : ℝ) (v : Fin m → Direction n) (c : Fin m → ℝ) (hc : ∀ i, l ≤ c i) :
    coverage (fun i => c i + l * a ^ 2 / (4 * n)) v ≤
      total n c * Real.exp (-(l ^ 3 / 32) * a ^ 2) := by
  haveI : NeZero n := ⟨by intro h; norm_num [h] at hn⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let d := l * a ^ 2 / (4 * n)
  have hd : 0 ≤ d := by unfold d; positivity
  unfold coverage total
  rw [mul_comm _ (Real.exp _), Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [cap_real_eq]
  change capArea n (c i + d) ≤ _
  rcases le_or_gt (c i + d) 1 with h | h
  · have hl' : l ≤ 1 := by linarith [hc i]
    have hn₂ : 2 ≤ n := by
      have h₁ := mul_le_of_le_one_right hn'.le (pow_le_one₀ hl.le hl' (n := 2))
      exact_mod_cast (show 2 ≤ (n:ℝ) by linarith)
    rcases h.eq_or_lt with h | h
    · rw [h, capArea_one hn₂]
      exact mul_nonneg (Real.exp_pos _).le (capArea_nonneg _ _)
    rw [show -(l^3/32)*a^2 = -(l^2/8)*n*d by unfold d; field_simp; ring]
    exact area_decrease hn₂ hl (hc i) hd h
  · rw [above_one h]
    exact mul_nonneg (Real.exp_pos _).le (capArea_nonneg _ _)

private def density (n : ℕ) (x : ℝ) := capDensity n * (1 - x^2)^(((n:ℝ)-3)/2)

private theorem base_pos (hx : 0 ≤ x) (hx' : x < 1) : 0 < 1 - x^2 := by nlinarith

private theorem density_pos (hn : 2 ≤ n) (hx : 0 ≤ x) (hx' : x < 1) :
    0 < density n x :=
  mul_pos (capDensity_pos hn) (Real.rpow_pos_of_pos (base_pos hx hx') _)

private theorem derivative (hn : 2 ≤ n) (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt (capArea n) (-density n x) x := by
  rw [density, ← neg_mul]
  exact hasDerivAt_capArea hn ⟨by linarith, hx'⟩

/-- The primitive of `x * density n x` vanishes at one. Comparing it
with the primitive of the density gives a bound valid even at zero,
where the usual cap estimate with a factor `1/c` is singular. -/
private theorem density_relative (hn : 2 ≤ n) (hc : 0 ≤ c) (hc' : c < 1) :
    (1 - c^2) * density n c ≤ ((n:ℝ) - 1) * capArea n c := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  let F (x : ℝ) := capDensity n * (1 - x^2)^(((n:ℝ)-1)/2)
  let G (x : ℝ) := F x - ((n:ℝ)-1) * capArea n x
  have hF : Continuous F := continuous_const.mul
    ((show Continuous (fun x : ℝ => 1 - x^2) by fun_prop).rpow_const
      (fun _ => Or.inr (by linarith : 0 ≤ ((n:ℝ)-1)/2)))
  have hG : Continuous G := hF.sub (continuous_const.mul (continuous_capArea hn))
  have hd (x : ℝ) (hx : x ∈ Ioo c 1) :
      HasDerivAt G (((n:ℝ)-1) * (1-x) * density n x) x := by
    have hbase := base_pos (hc.trans hx.1.le) hx.2
    have hf := ((((hasDerivAt_id' x).fun_pow 2).const_sub 1).rpow_const
      (p := ((n:ℝ)-1)/2) (Or.inl hbase.ne')).const_mul (capDensity n)
    convert! hf.sub ((derivative hn (hc.trans hx.1.le) hx.2).const_mul ((n:ℝ)-1)) using 1
    rw [show ((n:ℝ)-1)/2 - 1 = ((n:ℝ)-3)/2 by ring]
    unfold density
    ring
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope G _ hc' hG.continuousOn hd
  have hle : 0 ≤ G 1 - G c := by
    rw [eq_div_iff (sub_pos.mpr hc').ne'] at he
    rw [← he]
    have h₁ := density_pos hn (hc.trans hx.1.le) hx.2
    have h₂ := sub_pos.mpr hx.2
    have h₃ : 0 < (n:ℝ)-1 := by linarith
    have h₄ := sub_pos.mpr hc'
    positivity
  have hone : F 1 = 0 := by
    simp [F, Real.zero_rpow (by linarith : ((n:ℝ)-1)/2 ≠ 0)]
  have hfc : F c = (1-c^2)*density n c := by
    unfold F density
    rw [show ((n:ℝ)-1)/2 = ((n:ℝ)-3)/2+1 by ring, Real.rpow_add_one (base_pos hc hc').ne']
    ring
  unfold G at hle
  rw [hone, hfc, capArea_one hn] at hle
  linarith

private theorem density_le (hn : 2 ≤ n) (hh : h < 1) (hc : c ∈ Icc 0 h) :
    density n c ≤ n / (1-h) * capArea n c := by
  have hd := density_pos hn hc.1 (hc.2.trans_lt hh)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hh), mul_comm]
  calc
    _ ≤ (1-c^2) * density n c :=
      mul_le_mul_of_nonneg_right (by nlinarith [hc.1, hc.2]) hd.le
    _ ≤ _ := (density_relative hn hc.1 (hc.2.trans_lt hh)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (capArea_nonneg n c))

private def exponent (n : ℕ) (x : ℝ) := ((n:ℝ)-3)/2 * Real.log (1 - x^2)

private theorem density_eq (hx : 0 ≤ x) (hx' : x < 1) :
    density n x = capDensity n * Real.exp (exponent n x) := by
  rw [density, Real.rpow_def_of_pos (base_pos hx hx'), exponent, mul_comm (Real.log _)]

private theorem exponent_bound (hn : 2 ≤ n) (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hx : x ∈ Icc 0 h) :
    |exponent n x - exponent n c| ≤ n / (1-h) * |x-c| := by
  let D := fun t : ℝ => -((n:ℝ)-3)*t / (1-t^2)
  have hd (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt (exponent n) (D t) t := by
    have hb := base_pos ht.1 (ht.2.trans_lt hh)
    convert! ((((hasDerivAt_id' t).fun_pow 2).const_sub 1).log hb.ne').const_mul
      (((n:ℝ)-3)/2) using 1
    unfold D
    ring
  have hb (t : ℝ) (ht : t ∈ Icc 0 h) : ‖D t‖ ≤ n / (1-h) := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have ht' := ht.2.trans_lt hh
    unfold D
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_nonneg ht.1,
      abs_of_pos (base_pos ht.1 ht')]
    refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hh) (by nlinarith [ht.1, ht.2])
    exact (mul_le_of_le_one_right (abs_nonneg _) ht'.le).trans
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (𝕜 := ℝ) (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt) hb hc hx

/-- On the interval between the two heights, the density is bounded by
its original value times the exponential of the maximal log displacement. -/
private theorem density_interval (hn : 2 ≤ n) {y : ℝ} (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hy : y ∈ Icc 0 h) (hx : x ∈ uIcc c y) :
    density n x ≤ density n c * Real.exp (n * |y-c| / (1-h)) := by
  have hx' := uIcc_subset_Icc hc hy hx
  rw [density_eq hx'.1 (hx'.2.trans_lt hh), density_eq hc.1 (hc.2.trans_lt hh), mul_assoc,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (capDensity_pos hn).le
  rw [Real.exp_le_exp, add_comm, ← sub_le_iff_le_add]
  have he := Real.dist_le_of_mem_uIcc hx (show c ∈ uIcc c y from left_mem_uIcc)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm c] at he
  refine (le_abs_self _).trans ((exponent_bound hn hh hc hx').trans ?_)
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left he (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hh).le)

private theorem sensitivity (hn : 2 ≤ n) {y : ℝ} (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hy : y ∈ Icc 0 h) :
    |capArea n y - capArea n c| ≤
      (n * |y - c| / (1 - h)) * Real.exp (n * |y - c| / (1 - h)) * capArea n c := by
  let K := density n c * Real.exp (n * |y-c| / (1-h))
  have hd (x : ℝ) (hx : x ∈ uIcc c y) : HasDerivAt (capArea n) (-density n x) x := by
    have h := uIcc_subset_Icc hc hy hx
    exact derivative hn h.1 (h.2.trans_lt hh)
  have hb (x : ℝ) (hx : x ∈ uIcc c y) : ‖-density n x‖ ≤ K := by
    have h := uIcc_subset_Icc hc hy hx
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (density_pos hn h.1 (h.2.trans_lt hh))]
    exact density_interval hn hh hc hy hx
  have he := (convex_uIcc (𝕜 := ℝ) c y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (density_le hn hh hc) (Real.exp_pos _).le)
      (abs_nonneg _)).trans_eq ?_)
  ring

private theorem dimension_one {a b : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) :
    capArea 1 a = capArea 1 b := by
  let p : Direction 1 := axis 0
  rw [← cap_real_eq p, ← cap_real_eq p]
  congr 1
  ext z
  have he : (z.val 0)^2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z.val
    rw [norm_direction] at h
    simpa [Real.norm_eq_abs] using h.symm
  simp only [cap, mem_setOf_eq, p, axis, EuclideanSpace.inner_single_right]
  simp
  rcases sq_eq_one_iff.mp he with hh | hh <;> constructor <;> intro h <;>
    linarith [ha.1, ha.2, hb.1, hb.2]

/-- Relative error in cap area under a finite displacement of its height. -/
theorem abs_capArea_sub_le (n : ℕ) {c y h : ℝ} (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hy : y ∈ Icc 0 h) :
    |capArea n y - capArea n c| ≤
      (n * |y - c| / (1 - h)) * Real.exp (n * |y - c| / (1 - h)) * capArea n c := by
  rcases n with _ | _ | n
  · simp [capArea]
  · rw [dimension_one ⟨hy.1, hy.2.trans_lt hh⟩ ⟨hc.1, hc.2.trans_lt hh⟩, sub_self, abs_zero]
    have hp := capArea_nonneg 1 c
    have hgap := sub_pos.mpr hh
    positivity
  · exact sensitivity (by omega) hh hc hy

end AWGN.CapLogRatio
