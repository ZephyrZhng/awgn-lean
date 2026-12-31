import AWGN.Covering
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential decay under a height increment

A linear contraction along the pole takes the solid cone over a higher cap
into a smaller ball inside the cone over the lower cap. The determinant
accounts for the loss along one coordinate. The radius bound contributes
a factor raised to the ambient dimension. In the reverse direction we
translate the cone along the pole to bound relative changes in cap area.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace AWGN

variable {n m : ℕ}

/-- Multiply coordinate `i` by `u` and leave all other coordinates unchanged. -/
private def squeezeAxis (i : Fin n) (u : ℝ) : Space n →ₗ[ℝ] Space n :=
  LinearMap.id - (1 - u) • ((EuclideanSpace.projₗ i).smulRight (axis i : Space n))

private theorem squeezeAxis_apply (i : Fin n) (u : ℝ) (x : Space n) :
    squeezeAxis i u x = x - ((1 - u) * ⟪x, (axis i : Space n)⟫) • (axis i : Space n) := by
  rw [squeezeAxis, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_smul]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem det_squeezeAxis (i : Fin n) (u : ℝ) : LinearMap.det (squeezeAxis i u) = u := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : LinearMap.toMatrix b b (squeezeAxis i u) =
      Matrix.diagonal (fun j => if i = j then u else 1) := by
    ext j k
    rw [LinearMap.toMatrix_apply, squeezeAxis_apply]
    have hi : (axis i : Space n) = b i := by simp [b, axis]
    rw [hi]
    have hki : ⟪b k, b i⟫ = if k = i then 1 else 0 :=
      (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite k i
    rw [hki]
    simp only [map_sub, map_smul, Module.Basis.repr_self, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hk : k = i
    · subst k
      by_cases hj : i = j <;> simp [hj]
      exact Ne.symm hj
    · by_cases hj : k = j
      · subst j
        simp [hk, Ne.symm hk]
      · simp [hk, hj, Ne.symm hj]
  rw [← LinearMap.det_toMatrix b, h, Matrix.det_diagonal]
  simp

private theorem squeezeAxis_inner (i : Fin n) (u : ℝ) (x : Space n) :
    ⟪squeezeAxis i u x, (axis i : Space n)⟫ = u * ⟪x, (axis i : Space n)⟫ := by
  rw [squeezeAxis_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_direction]
  ring

private theorem squeezeAxis_sq (i : Fin n) (u : ℝ) (x : Direction n) :
    ‖squeezeAxis i u x‖ ^ 2 = 1 - (1 - u ^ 2) * ⟪(x : Space n), (axis i : Space n)⟫ ^ 2 := by
  rw [squeezeAxis_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    norm_direction, norm_direction, mul_one, sq_abs]
  ring

private theorem squeezeAxis_cap_bounds {l c d : ℝ} (hl : 0 < l) (hc : l ≤ c)
    (hd : 0 ≤ d) (hcd : c + d ≤ 1) (i : Fin n) {x : Direction n}
    (hx : x ∈ cap (axis i) (c + d)) :
    c ≤ ⟪squeezeAxis i (1 - d/2) x, (axis i : Space n)⟫ ∧
    ‖squeezeAxis i (1 - d/2) x‖ ≤ Real.exp (-(d * l ^ 2 / 4)) := by
  change c + d ≤ ⟪(x : Space n), (axis i : Space n)⟫ at hx
  have hd' : d ≤ 1 := by linarith
  constructor
  · rw [squeezeAxis_inner]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 - d/2))
    nlinarith [mul_le_mul_of_nonneg_left hcd hd]
  · have h1 : d/2 ≤ 1 - (1 - d/2) ^ 2 := by nlinarith
    have h2 : l ^ 2 ≤ ⟪(x : Space n), (axis i : Space n)⟫ ^ 2 :=
      pow_le_pow_left₀ hl.le (by linarith) _
    apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [squeezeAxis_sq, sq (Real.exp _), ← Real.exp_add]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [mul_le_mul h1 h2 (sq_nonneg l) (by linarith)]

private def capCone (v : Direction n) (c : ℝ) : Set (Space n) :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' cap v c)

private theorem mem_scaled_capCone {c R : ℝ} {v : Direction n} {z : Space n}
    (hpos : 0 < ⟪z, (v : Space n)⟫) (hinner : c * ‖z‖ ≤ ⟪z, (v : Space n)⟫)
    (hzn : ‖z‖ < R) : z ∈ R • capCone v c := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro h
    rw [h, inner_zero_left] at hpos
    exact lt_irrefl _ hpos)
  have hR' := hz.trans hzn
  let w : Direction n := ⟨‖z‖⁻¹ • z, by
    simp [norm_smul, hz.ne']⟩
  have hw : w ∈ cap v c := by
    change c ≤ ⟪‖z‖⁻¹ • z, (v : Space n)⟫
    rw [real_inner_smul_left, ← div_eq_inv_mul, le_div_iff₀ hz]
    exact hinner
  have hr' : ‖z‖ / R ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz hR', (div_lt_one hR').mpr hzn⟩
  refine ⟨(‖z‖ / R) • (w : Space n),
    Set.mem_smul.mpr ⟨_, hr', _, ⟨_, hw, rfl⟩, rfl⟩, ?_⟩
  change R • ((‖z‖ / R) • (‖z‖⁻¹ • z)) = z
  rw [smul_smul, mul_div_cancel₀ _ hR'.ne', smul_inv_smul₀ hz.ne']

/-- Pass an inclusion of truncated cones through the two volume rescalings. -/
private theorem capArea_le_of_cone_image [NeZero n] {v : Direction n} {a c R k : ℝ}
    (hR : 0 ≤ R) (hk : 0 ≤ k) (T : Space n → Space n)
    (hT : volume (T '' capCone v a) = ENNReal.ofReal k * volume (capCone v a))
    (h : T '' capCone v a ⊆ R • capCone v c) :
    k * capArea n a ≤ R ^ n * capArea n c := by
  have hvol := measure_mono (μ := (volume : Measure (Space n))) h
  rw [hT, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg hR _)] at hvol
  have harea : ENNReal.ofReal k * uniform n (cap v a) ≤
      ENNReal.ofReal (R ^ n) * uniform n (cap v c) := by
    unfold uniform
    rw [cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ, univ_inter, univ_inter,
      Measure.toSphere_apply' _ (isClosed_cap v a).measurableSet,
      Measure.toSphere_apply' _ (isClosed_cap v c).measurableSet]
    rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (R ^ n)),
      mul_left_comm (ENNReal.ofReal k), mul_left_comm (ENNReal.ofReal (R ^ n))]
    exact mul_le_mul_right (mul_le_mul_right hvol _) _
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) harea
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk,
    ENNReal.toReal_ofReal (pow_nonneg hR _)] at hreal
  rw [← cap_real_eq v, ← cap_real_eq v]
  exact hreal

private theorem capArea_compression [NeZero n] {l c d : ℝ} (hl : 0 < l)
    (hc : l ≤ c) (hd : 0 ≤ d) (hcd : c + d ≤ 1) :
    (1 - d/2) * capArea n (c + d) ≤ Real.exp (-(d * l ^ 2 / 4)) ^ n * capArea n c := by
  let i : Fin n := 0
  have hs : squeezeAxis i (1 - d/2) '' capCone (axis i) (c + d) ⊆
      Real.exp (-(d * l ^ 2 / 4)) • capCone (axis i) c := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_smul.mp hy
    obtain ⟨hinner, hnorm⟩ := squeezeAxis_cap_bounds hl hc hd hcd i hx
    rw [map_smul]
    have h1 := hnorm.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    apply mem_scaled_capCone
    · rw [real_inner_smul_left]
      exact mul_pos hr.1 ((hl.trans_le hc).trans_le hinner)
    · rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (hl.le.trans hc) h1).trans
        hinner) hr.1.le
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hnorm hr.1.le).trans_lt
        (mul_lt_of_lt_one_left (Real.exp_pos _) hr.2)
  have h := capArea_le_of_cone_image (Real.exp_pos _).le (abs_nonneg _)
    _ (Measure.addHaar_image_linearMap _ _ _) hs
  rwa [det_squeezeAxis, abs_of_nonneg (by linarith : 0 ≤ 1 - d/2)] at h

theorem capArea_eq_zero_of_one_lt (n : ℕ) {c : ℝ} (hc : 1 < c) : capArea n c = 0 := by
  unfold capArea
  split
  · rename_i hn
    let v := axis (⟨0, hn⟩ : Fin n)
    have h : cap v c = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hle := real_inner_le_norm (x : Space n) (v : Space n)
      rw [norm_direction, norm_direction, mul_one] at hle
      exact hc.not_ge (le_trans hx hle)
    rw [h, measureReal_empty]
  · rfl

/-- Raising a positive cap height by `d` reduces the area exponentially in `n d`.
The rate and dimension threshold only depend on the lower endpoint `l`. -/
theorem capArea_add_le_exp {l c d : ℝ} (hl : 0 < l) (hc : l ≤ c) (hd : 0 ≤ d)
    (hn : 8 ≤ (n : ℝ) * l ^ 2) :
    capArea n (c + d) ≤ Real.exp (-(l ^ 2 / 8) * n * d) * capArea n c := by
  rcases le_or_gt (c + d) 1 with hcd | hcd
  · haveI : NeZero n := ⟨by intro h; norm_num [h] at hn⟩
    have hdet : Real.exp (-d) ≤ 1 - d/2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos d)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp d)
        (by linarith : 0 ≤ 1 - d/2))
      nlinarith [mul_nonneg hd (by linarith : 0 ≤ 1 - d)]
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-d))
    refine (mul_le_mul_of_nonneg_right hdet (capArea_nonneg n _)).trans
      ((capArea_compression hl hc hd hcd).trans ?_)
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_right _ (capArea_nonneg n _)
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hn hd]
  · rw [capArea_eq_zero_of_one_lt _ hcd]
    exact mul_nonneg (Real.exp_pos _).le (capArea_nonneg n _)

/-- The exponential reduction persists after a union bound over arbitrarily
many directions, with the original total area as prefactor. -/
theorem coverage_add_le_exp {l d : ℝ} (hl : 0 < l) (hd : 0 ≤ d)
    (hn : 8 ≤ (n : ℝ) * l ^ 2) (v : Fin m → Direction n) (c : Fin m → ℝ)
    (hc : ∀ i, l ≤ c i) :
    coverage (fun i => c i + d) v ≤ Real.exp (-(l ^ 2 / 8) * n * d) * total n c := by
  haveI : NeZero n := ⟨by intro h; norm_num [h] at hn⟩
  unfold coverage total
  rw [Finset.mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [cap_real_eq]
  exact capArea_add_le_exp hl (hc i) hd hn

/-- The height increment used for the exceptional set in the tangent perturbation. -/
theorem coverage_exception_le {l : ℝ} (hl : 0 < l) (hn : 8 ≤ (n : ℝ) * l ^ 2)
    (a : ℝ) (v : Fin m → Direction n) (c : Fin m → ℝ) (hc : ∀ i, l ≤ c i) :
    coverage (fun i => c i + l * a ^ 2 / (4 * n)) v ≤
      total n c * Real.exp (-(l ^ 3 / 32) * a ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by intro h; norm_num [h] at hn
  rw [mul_comm (total n c), show -(l ^ 3 / 32) * a ^ 2 =
    -(l ^ 2 / 8) * n * (l * a ^ 2 / (4 * n)) by field_simp; ring]
  exact coverage_add_le_exp hl (by positivity) hn v c hc

/-- Translating by `t` times the pole sends the lower cone into the higher
one if `c - a ≤ (1 - c)t`. The containing ball now has radius `1 + t`. -/
private theorem capCone_translate {v : Direction n} {a c t : ℝ} (ha : 0 ≤ a)
    (hac : a < c) (ht : 0 < t) (hgap : c - a ≤ (1 - c) * t) :
    (fun x => x + t • (v : Space n)) '' capCone v a ⊆ (1 + t) • capCone v c := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_smul.mp hy
  change a ≤ ⟪(x : Space n), (v : Space n)⟫ at hx
  have hnorm : ‖r • (x : Space n) + t • (v : Space n)‖ ≤ r + t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr.1,
      abs_of_pos ht, norm_direction, norm_direction, mul_one, mul_one]
  have hinner : r * a + t ≤ ⟪r • (x : Space n) + t • (v : Space n), (v : Space n)⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_direction, one_pow, mul_one]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hx hr.1.le) _
  refine mem_scaled_capCone ((add_pos_of_nonneg_of_pos (mul_nonneg hr.1.le ha) ht).trans_le
    hinner) ?_ (hnorm.trans_lt (add_lt_add_left hr.2 t))
  refine (mul_le_mul_of_nonneg_left hnorm (ha.trans hac.le)).trans (le_trans ?_ hinner)
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr hac.le) hr.2.le]

/-- A bound in the opposite direction to `capArea_add_le_exp`, uniform up to
the equator. Translation preserves volume, leaving only the radial factor. -/
theorem capArea_le_exp_mul (n : ℕ) {a c h : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hc : c ≤ h) (hh : h < 1) :
    capArea n a ≤ Real.exp ((n : ℝ) * (c - a) / (1 - h)) * capArea n c := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [capArea]
  haveI : NeZero n := ⟨hn⟩
  rcases hac.eq_or_lt with rfl | hac'
  · simp
  let t := (c - a) / (1 - h)
  have ht : 0 < t := div_pos (sub_pos.mpr hac') (sub_pos.mpr hh)
  have hgap : c - a ≤ (1 - c) * t := by
    calc
      c - a = (1 - h) * t := (mul_div_cancel₀ _ (sub_pos.mpr hh).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hc _) ht.le
  have hvol := capArea_le_of_cone_image (by positivity : 0 ≤ 1 + t) zero_le_one _
    (by rw [Set.image_add_right, measure_preimage_add_right, ENNReal.ofReal_one, one_mul])
    (capCone_translate (v := axis (0 : Fin n)) ha hac' ht hgap)
  rw [one_mul] at hvol
  refine hvol.trans (mul_le_mul_of_nonneg_right ?_ (capArea_nonneg n _))
  rw [mul_div_assoc, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) ((add_comm (1 : ℝ) t).le.trans (Real.add_one_le_exp t)) n

private theorem sub_le_mul_exp {p q b x : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqb : q ≤ b)
    (hp : p ≤ Real.exp x * q) : p - q ≤ x * Real.exp x * b := by
  have hexp : Real.exp x - 1 ≤ x * Real.exp x := by
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
    linarith
  calc
    p - q ≤ (Real.exp x - 1) * q := by rw [sub_mul, one_mul]; exact sub_le_sub_right hp _
    _ ≤ x * Real.exp x * q := mul_le_mul_of_nonneg_right hexp hq
    _ ≤ _ := mul_le_mul_of_nonneg_left hqb (by positivity)

/-- The cap-area sensitivity needed when replacing a random normalization.
The error is relative to the original cap area even when that area is tiny. -/
theorem abs_capArea_sub_le (n : ℕ) {c y h : ℝ} (hh : h < 1)
    (hc : c ∈ Icc 0 h) (hy : y ∈ Icc 0 h) :
    |capArea n y - capArea n c| ≤
      (n * |y - c| / (1 - h)) * Real.exp (n * |y - c| / (1 - h)) * capArea n c := by
  have hx : 0 ≤ n * |y - c| / (1 - h) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (sub_pos.mpr hh).le
  rcases le_total y c with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (capArea_antitone n hle))]
    refine sub_le_mul_exp hx (capArea_nonneg n _) le_rfl ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact capArea_le_exp_mul n hy.1 hle hc.2 hh
  · rw [abs_sub_comm (capArea n y), abs_of_nonneg (sub_nonneg.mpr (capArea_antitone n hle))]
    refine sub_le_mul_exp hx (capArea_nonneg n _) (capArea_antitone n hle) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact capArea_le_exp_mul n hc.1 hle hy.2 hh

end AWGN
