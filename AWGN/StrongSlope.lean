import AWGN.StrongWindow
import AWGN.TiltedRadius
import AWGN.ConeMeasure
import AWGN.CapAsymptotics

/-!
# The logarithmic slope in the strong converse

At relative area `t`, the negative logarithmic derivative of the cone
slope is a ratio of the tilted radial mean and the logarithmic derivative
of the spherical cap area. Both terms admit explicit bounds uniform over
positive quantiles. The upper estimate improves as the cap height grows,
which also controls the interval down to area zero.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real
namespace AWGN.Strong
open Cone Channel

variable {n m : ℕ} {P s q t x : ℝ}

/-- The negative derivative of `log g'(t)` with respect to `log t`. -/
def logSlope (n m : ℕ) (q t : ℝ) :=
  -t * deriv (gPrime n m q) t / gPrime n m q t

theorem power_pos (hP : 0 < P) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < power P s := by
  have h : P / (1 + P) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd : 0 < 1 - P / (1 + P) * s := sub_pos.mpr
    ((mul_lt_mul_of_pos_right h hs.1).trans (by simpa using hs.2))
  have hs' : 0 < 1 - s := sub_pos.mpr hs.2
  unfold power
  positivity

private theorem slope_value (hP : 0 < P) (hs : s ∈ Ioo (0 : ℝ) 1) :
    √(power P s) * radius (power P s) (typicalCosine P) / typicalCosine P *
      (1 - typicalCosine P ^ 2) = 1 - s := by
  let x := typicalCosine P
  let q := power P s
  let y := √q * radius q x
  let z := (1 - s) * x * (1 + P)
  have hx : 0 < x := (typicalCosine_mem hP).1
  have hx' : x ^ 2 = P / (1 + P) := Real.sq_sqrt (by positivity)
  have hq : 0 < q := power_pos hP hs
  have hy : 0 < y := by unfold y radius; positivity
  have hz : 0 < z := by have := sub_pos.mpr hs.2; unfold z; positivity
  have hy' : y ^ 2 = q * (x * y + 1) := by
    unfold y radius
    have hr := Real.sq_sqrt (by positivity : 0 ≤ q * x ^ 2 + 4)
    rw [mul_pow, Real.sq_sqrt hq.le]
    linear_combination (q / 4) * hr - (q * x ^ 2 / 4) * Real.sq_sqrt hq.le
  have hz' : z ^ 2 = q * (x * z + 1) := by
    have hd : 0 < 1 - P / (1 + P) * s := by
      have h : P / (1 + P) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      exact sub_pos.mpr ((mul_lt_mul_of_pos_right h hs.1).trans (by simpa using hs.2))
    have h1 : z ^ 2 = (1 - s) ^ 2 * P * (1 + P) := by
      unfold z
      rw [mul_pow, mul_pow, hx']
      field_simp
    have h2 : x * z = (1 - s) * P := by
      unfold z
      rw [← mul_assoc, mul_left_comm, ← sq, hx']
      field_simp
    rw [h1, h2]
    unfold q power
    rw [div_mul_eq_mul_div, eq_div_iff hd.ne']
    field_simp
    ring
  have he : y = z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (y - z) * (y * z + q) = 0 by
      linear_combination z * hy' - y * hz')).resolve_right
    positivity
  change y / x * (1 - x ^ 2) = _
  rw [he, hx']
  unfold z
  field_simp
  ring

/-- Exact chain rule for the quantile of the cap. -/
theorem logSlope_mul_cap (hn : 2 ≤ n) (q : ℝ) (ht : t ∈ Ioo (0 : ℝ) m) :
    let x := capQuantile n (t / m)
    logSlope n m q t * ((-deriv (capArea n) x) / capArea n x / n) =
      deriv (weight n q) x / (n * weight n q x) := by
  have hm := ht.1.trans ht.2
  have hq : t / m ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hm, (div_lt_one hm).mpr ht.2⟩
  have hx := capQuantile_mem_Ioo hn hq
  have hd := deriv_capArea_neg hn hx
  have hq' := (hasDerivAt_capQuantile hn hq).comp t ((hasDerivAt_id' t).div_const m)
  have hw := ((differentiable_weight n q _).hasDerivAt.comp t hq').div_const (m : ℝ)
  simp only [Function.comp_apply, Function.comp_def] at hw
  dsimp only [logSlope]
  unfold gPrime
  rw [hw.deriv, capArea_capQuantile hn (Ioo_subset_Icc_self hq)]
  have ht' := ht.1
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos := weight_pos n q (capQuantile n (t / m))
  field_simp [hd.ne]

private def estimate (q x e r : ℝ) := (√q * radius q x + e) / x * (1 - x ^ 2) / (1 - r)

/-- Finite-dimensional sandwich, with the cap correction included in the
lower estimate. -/
private theorem logSlope_between (hn : 2 ≤ n) (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) m)
    (hx : 0 < capQuantile n (t / m)) :
    let x := capQuantile n (t / m)
    let e := 2 * √q / √n
    logSlope n m q t ∈ Icc
      (estimate q x (-e) (1 / n - (1 / n) / x ^ 2)) (estimate q x e (1 / n)) := by
  let x := capQuantile n (t / m)
  let c := -deriv (capArea n) x / capArea n x
  let a := logSlope n m q t
  let e := 2 * √q / √n
  have hm := ht.1.trans ht.2
  haveI : NeZero m := ⟨(Nat.cast_pos.mp hm).ne'⟩
  have hq' : t / m ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hm, (div_lt_one hm).mpr ht.2⟩
  have hx' : x < 1 := (capQuantile_mem_Ioo hn hq').2
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hx₀ : 0 < x := hx
  have hx₂ : 0 < 1 - x ^ 2 := by nlinarith
  have ha : 0 ≤ a := div_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.1.le) (deriv_gPrime_nonpos hn q ht))
    (gPrime_pos n m q t).le
  have he : |a * (c / n) - √q * radius q x| ≤ e := by
    rw [show a * (c / n) = _ from logSlope_mul_cap hn q ht]
    exact weight_deriv_error hn hq hx.le
  have hc := Scalar.cap_log_derivative hn hx₀ hx'
  have hr : 0 < 1 - 1 / (n : ℝ) := sub_pos.mpr ((div_lt_one hn₀).mpr (by linarith))
  have hr' : 0 < 1 - (1 / (n : ℝ) - (1 / n) / x ^ 2) := by
    rw [← sub_add]
    positivity
  have hlo := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc.1 hn₀.le) ha
  have hhi := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc.2 hn₀.le) ha
  change a * _ ≤ a * (c / n) at hlo
  change a * (c / n) ≤ a * _ at hhi
  change a ∈ Icc (estimate q x (-e) _) (estimate q x e _)
  constructor
  · have h := (show √q * radius q x + -e ≤ a * (c / n) by linarith [(abs_le.mp he).1]).trans hhi
    unfold estimate
    rw [div_le_iff₀ hr', div_mul_eq_mul_div, div_le_iff₀ hx₀,
      mul_comm _ (1 - x ^ 2), ← le_div_iff₀' hx₂]
    exact h.trans_eq (by field_simp; ring)
  · have h := hlo.trans (show a * (c / n) ≤ √q * radius q x + e by linarith [(abs_le.mp he).2])
    unfold estimate
    rw [le_div_iff₀ hr, div_mul_eq_mul_div, le_div_iff₀ hx₀, ← div_le_iff₀ hx₂]
    exact le_trans (le_of_eq (by field_simp)) h

private theorem estimate_anti {y e r : ℝ} (hq : 0 < q) (he : 0 ≤ e) (hr : r < 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    estimate q y e r ≤ estimate q x e r := by
  have hy' := hx.trans_le hxy
  have hsq := pow_le_pow_left₀ hx.le hxy 2
  have hrad : √(q * y ^ 2 + 4) * x ≤ √(q * x ^ 2 + 4) * y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith only [hsq]
  unfold estimate
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  apply mul_le_mul _ (sub_le_sub_left hsq 1) (by nlinarith) (by unfold radius; positivity)
  rw [div_le_div_iff₀ hy' hx]
  unfold radius
  linarith only [mul_le_mul_of_nonneg_left hrad (Real.sqrt_nonneg q),
    mul_le_mul_of_nonneg_left hxy he]

private theorem estimate_tendsto {ι : Type*} {l : Filter ι} {X E R : ι → ℝ}
    (hP : 0 < P) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : Tendsto X l (𝓝 (typicalCosine P))) (he : Tendsto E l (𝓝 0))
    (hr : Tendsto R l (𝓝 0)) :
    Tendsto (fun i ↦ estimate (power P s) (X i) (E i) (R i)) l (𝓝 (1 - s)) := by
  have hc : Continuous (radius (power P s)) := by unfold radius; fun_prop
  have h := ((((hc.continuousAt.tendsto.comp hx).const_mul √(power P s)).add he).div
    hx (typicalCosine_mem hP).1.ne').mul ((hx.pow 2).const_sub 1)
  simpa only [estimate, Pi.div_def, Function.comp_def, add_zero, sub_zero, div_one,
    slope_value hP hs] using h.div ((hr.const_sub 1)) (by simp)

variable {M : ℕ → ℕ} {u v : ℝ}

/-- Convergence on the product filter is uniform over each fixed interval. -/
private theorem tendsto_quantile (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hu : 0 < u) (huv : u < v) :
    Tendsto (fun p : ℕ × ℝ ↦ capQuantile p.1 (p.2 / M p.1)) (atTop ×ˢ 𝓟 (Icc u v))
      (𝓝 (typicalCosine P)) := by
  simpa only [Metric.tendsto_nhds, eventually_prod_principal_iff, Real.dist_eq,
    typicalCosine] using quantile_uniform hP hM hu huv

/-- Locally uniform convergence of the negative logarithmic derivative. -/
theorem logSlope_uniform (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hu : 0 < u) (huv : u < v) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t ∈ Icc u v,
      |logSlope n (M n) (power P s) t - (1 - s)| < δ := by
  let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓟 (Icc u v)
  let X := fun p : ℕ × ℝ ↦ capQuantile p.1 (p.2 / M p.1)
  let E := fun p : ℕ × ℝ ↦ 2 * √(power P s) / √(p.1 : ℝ)
  let R := fun p : ℕ × ℝ ↦ 1 / (p.1 : ℝ)
  let F := fun p : ℕ × ℝ ↦ logSlope p.1 (M p.1) (power P s) p.2
  have hx : Tendsto X l (𝓝 (typicalCosine P)) := tendsto_quantile hP hM hu huv
  have hn : Tendsto (fun p : ℕ × ℝ ↦ (p.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have he : Tendsto E l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (2 * √(power P s))
  have hr : Tendsto R l (𝓝 0) := hn.const_div_atTop 1
  have he' : Tendsto (fun p ↦ -E p) l (𝓝 0) := by simpa using he.neg
  have hr' : Tendsto (fun p ↦ R p - R p / X p ^ 2) l (𝓝 0) := by
    simpa using hr.sub (hr.div (hx.pow 2) (pow_ne_zero _ (typicalCosine_mem hP).1.ne'))
  have hbounds : ∀ᶠ p in l, F p ∈ Icc
      (estimate (power P s) (X p) (-E p) (R p - R p / X p ^ 2))
      (estimate (power P s) (X p) (E p) (R p)) := by
    filter_upwards [hx.eventually (lt_mem_nhds (typicalCosine_mem hP).1),
      (show ∀ᶠ p in l, 2 ≤ p.1 from tendsto_fst.eventually (eventually_ge_atTop 2)),
      (show ∀ᶠ p in l, v < (M p.1 : ℝ) from tendsto_fst.eventually (eventually_size hP hM v)),
      (show ∀ᶠ p in l, p.2 ∈ Icc u v from tendsto_snd.eventually (eventually_principal.mpr
        fun _ h ↦ h))] with p hxp hnp hmp htp
    exact logSlope_between hnp (power_pos hP hs) ⟨hu.trans_le htp.1, htp.2.trans_lt hmp⟩ hxp
  have h : Tendsto F l (𝓝 (1 - s)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (estimate_tendsto hP hs hx he' hr') (estimate_tendsto hP hs hx he hr)
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  simpa only [Metric.tendsto_nhds, l, eventually_prod_principal_iff, F, Real.dist_eq] using h

/-- The same upper estimate holds uniformly all the way down to zero,
since the cap height increases as its area decreases. -/
theorem logSlope_upper (hP : 0 < P)
    (hM : Tendsto (fun n ↦ Real.log (M n) / n) atTop (𝓝 (capacity P)))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ t ∈ Ioc (0 : ℝ) 1,
      logSlope n (M n) (power P s) t ≤ 1 - s / 2 := by
  let X := fun n ↦ capQuantile n (1 / M n)
  have hx : Tendsto X atTop (𝓝 (typicalCosine P)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    filter_upwards [quantile_uniform hP hM zero_lt_one one_lt_two δ hδ] with n hn
    rw [Real.dist_eq]
    exact hn 1 ⟨le_rfl, one_le_two⟩
  have hn₀ := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := (Real.tendsto_sqrt_atTop.comp hn₀).const_div_atTop (2 * √(power P s))
  have hb := estimate_tendsto hP hs hx he (hn₀.const_div_atTop 1)
  filter_upwards [hx.eventually (lt_mem_nhds (typicalCosine_mem hP).1),
    hb.eventually (gt_mem_nhds (show 1 - s < 1 - s / 2 by linarith [hs.1])),
    eventually_size hP hM 1, eventually_ge_atTop 2] with n hn hbound hm hn' t ht
  have hm' : 0 < (M n : ℝ) := zero_lt_one.trans hm
  have h₁ : 1 / (M n : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨one_div_pos.mpr hm', (div_lt_one hm').mpr hm⟩
  have h₂ : t / M n ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hm', (div_lt_one hm').mpr (ht.2.trans_lt hm)⟩
  have hxy : X n ≤ capQuantile n (t / M n) :=
    (strictAntiOn_capQuantile hn').antitoneOn (Ioo_subset_Icc_self h₂) (Ioo_subset_Icc_self h₁)
      (div_le_div_of_nonneg_right ht.2 hm'.le)
  have hr : 1 / (n : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr (by omega : 0 < n))).mpr (by exact_mod_cast (show 1 < n by omega))
  exact ((logSlope_between hn' (power_pos hP hs) ⟨ht.1, ht.2.trans_lt hm⟩
    (hn.trans_le hxy)).2.trans (estimate_anti (power_pos hP hs) (by positivity) hr hn hxy
      (capQuantile_mem_Ioo hn' h₂).2.le)).trans hbound.le

end AWGN.Strong
