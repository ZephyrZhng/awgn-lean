import AWGN.CapQuantile

/-!
# The last angle on a spherical Voronoi ray

On a semicircle starting at the center, each distinct competitor is
beaten up to a single angle. We compute its cosine from a ratio of
inner products and take the maximum of these cosines. The convention
for the center itself is the full semicircle, including the case of a
single codeword.
-/

noncomputable section
open MeasureTheory Set
open scoped Real RealInnerProductSpace

namespace AWGN.Ray

variable {n M : ℕ}

private def pivot (s : ℝ) := s / √(1 + s^2)

private theorem pivot_mono : StrictMono pivot := by
  intro x y h
  simp only [pivot, ← Real.sin_arctan]
  exact Real.strictMonoOn_sin (Ioo_subset_Icc_self (Real.arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (Real.arctan_mem_Ioo _)) (Real.arctan_strictMono h)

private theorem pivot_mem (s : ℝ) : pivot s ∈ Icc (-1 : ℝ) 1 := by
  rw [pivot, ← Real.sin_arctan]
  exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

private theorem pivot_iff (s : ℝ) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    pivot s ≤ c ↔ s * √(1 - c^2) ≤ c := by
  rcases hc.1.eq_or_lt with h | h
  · subst c
    have hs : -1 < pivot s := by
      refine lt_of_le_of_lt (pivot_mem (s-1)).1 (pivot_mono ?_)
      linarith
    norm_num [hs.not_ge]
  rcases hc.2.eq_or_lt with h' | h'
  · subst c
    norm_num [(pivot_mem s).2]
  have hq : 0 < 1 - c^2 := by nlinarith
  have he : pivot (c / √(1 - c^2)) = c := by
    rw [pivot, div_pow, Real.sq_sqrt hq.le, show 1 + c^2 / (1 - c^2) = 1 / (1 - c^2) by
      field_simp
      ring, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
  simpa only [he] using ((pivot_mono.le_iff_le (a := s) (b := c / √(1-c^2))).trans
    (le_div_iff₀ (Real.sqrt_pos.mpr hq)))

/-- A point of the semicircle in the cosine coordinate. -/
def point (p : Direction n) (w : Space n) (c : ℝ) : Space n :=
  c • (p : Space n) + √(1-c^2) • w

def nearest (v : Fin M → Direction n) (i : Fin M) (z : Space n) : Prop :=
  ∀ j, ⟪z, (v j : Space n)⟫ ≤ ⟪z, (v i : Space n)⟫

private def cut (v : Fin M → Direction n) (i j : Fin M) (w : Space n) :=
  if j = i then -1 else pivot (⟪w, (v j : Space n)⟫ /
    (1 - ⟪(v i : Space n), (v j : Space n)⟫))

variable [NeZero M]

def lastCos (v : Fin M → Direction n) (i : Fin M) (w : Space n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => cut v i j w)

def alpha (v : Fin M → Direction n) (i : Fin M) (w : Space n) : ℝ :=
  Real.arccos (lastCos v i w)

theorem measurable_lastCos (v : Fin M → Direction n) (i : Fin M) :
    Measurable (lastCos v i) := by
  have h (j : Fin M) (_ : j ∈ Finset.univ) : Measurable (cut v i j) := by
    unfold cut pivot
    by_cases he : j = i <;> simp only [he, if_true, if_false] <;> fun_prop
  convert! Finset.measurable_sup' Finset.univ_nonempty h using 1
  ext w
  rw [Finset.sup'_apply]
  rfl

theorem lastCos_mem (v : Fin M → Direction n) (i : Fin M) (w : Space n) :
    lastCos v i w ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => cut v i j w)
  rw [lastCos, hj, cut]
  split
  · exact ⟨le_rfl, by norm_num⟩
  · exact pivot_mem _

theorem nearest_point_iff (v : Fin M → Direction n) (hv : Function.Injective v)
    (i : Fin M) {w : Space n} (hw : ⟪w, (v i : Space n)⟫ = 0)
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    nearest v i (point (v i) w c) ↔ lastCos v i w ≤ c := by
  simp only [nearest, lastCos, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  apply forall_congr'
  intro j
  by_cases hji : j = i
  · subst j
    simp [cut, hc.1]
  have hne : (v i : Space n) - (v j : Space n) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hji (hv (Subtype.ext h.symm)))
  have ha : 0 < 1 - ⟪(v i : Space n), (v j : Space n)⟫ := by
    have hh := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real, norm_direction, norm_direction] at hh
    linarith
  rw [cut, if_neg hji, pivot_iff _ hc, div_mul_eq_mul_div, div_le_iff₀ ha]
  simp only [point, inner_add_left, real_inner_smul_left, hw, real_inner_self_eq_norm_sq,
    norm_direction]
  constructor <;> intro h <;> linarith

theorem cos_alpha (v : Fin M → Direction n) (i : Fin M) (w : Space n) :
    Real.cos (alpha v i w) = lastCos v i w :=
  Real.cos_arccos (lastCos_mem v i w).1 (lastCos_mem v i w).2

theorem alpha_mem (v : Fin M → Direction n) (i : Fin M) (w : Space n) :
    alpha v i w ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Exactly the angles from zero through `alpha` belong to this Voronoi cell. -/
theorem nearest_iff (v : Fin M → Direction n) (hv : Function.Injective v)
    (i : Fin M) {w : Space n} (hw : ⟪w, (v i : Space n)⟫ = 0)
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    nearest v i (Real.cos θ • (v i : Space n) + Real.sin θ • w) ↔ θ ≤ alpha v i w := by
  have h := nearest_point_iff v hv i hw
    (show Real.cos θ ∈ Icc (-1 : ℝ) 1 from ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  rw [point, ← Real.sin_sq, Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2),
    ← cos_alpha v i w] at h
  exact h.trans (Real.strictAntiOn_cos.le_iff_ge (alpha_mem _ _ _) hθ)

omit [NeZero M] in
theorem normal_ortho (p x : Direction n) :
    ⟪Tangent.normal p x, (p : Space n)⟫ = 0 := by
  rw [Tangent.normal, real_inner_smul_left, real_inner_comm, Tangent.inner_proj, mul_zero]

omit [NeZero M] in
theorem point_normal (p x : Direction n) :
    point p (Tangent.normal p x) ⟪(x : Space n), (p : Space n)⟫ = (x : Space n) := by
  rw [point, real_inner_comm, ← Tangent.norm_proj_sq, Real.sqrt_sq (norm_nonneg _),
    Tangent.normal]
  have he : ‖Tangent.proj p x‖ • (‖Tangent.proj p x‖⁻¹ • Tangent.proj p x) = Tangent.proj p x := by
    by_cases h : Tangent.proj p x = 0
    · simp [h]
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
  rw [he, Tangent.proj, add_sub_cancel]

/-- Area rank at the end of the ray, scaled by the code size. -/
def boundary (v : Fin M → Direction n) (i : Fin M) (w : Space n) : ℝ :=
  M * capArea n (Real.cos (alpha v i w))

theorem measurable_boundary (v : Fin M → Direction n) (i : Fin M) :
    Measurable (boundary v i) := by
  unfold boundary
  simp only [cos_alpha]
  exact measurable_const.mul ((capArea_antitone n).measurable.comp (measurable_lastCos v i))

theorem boundary_mem (v : Fin M → Direction n) (i : Fin M) (w : Space n) :
    boundary v i w ∈ Icc (0:ℝ) M :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (capArea_nonneg _ _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) (capArea_mem _ _).2⟩

theorem nearest_rank (hn : 2 ≤ n) (v : Fin M → Direction n) (hv : Function.Injective v)
    (i : Fin M) (x : Direction n) :
    nearest v i x ↔ M * capArea n ⟪(x : Space n), (v i : Space n)⟫ ≤
      boundary v i (Tangent.normal (v i) x) := by
  have h := nearest_point_iff v hv i (normal_ortho (v i) x) (inner_direction_mem x (v i))
  rw [point_normal] at h
  rw [boundary, cos_alpha, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  exact h.trans ((strictAntiOn_capArea hn).le_iff_ge (inner_direction_mem x (v i))
    (lastCos_mem _ _ _)).symm

end AWGN.Ray
