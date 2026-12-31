import AWGN.Tangent

/-!
# Orthogonally invariant distributions on the sphere

We characterize normalized surface measure by invariance under orthogonal
transformations. For two invariant distributions the two orders of integration
of the kernel `exp(i r ⟪u,v⟫)` give their ambient characteristic functions at
any frequency of norm `r`. Fubini implies equality, without constructing a
measure on the orthogonal group. This gives the law of the normalized step.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Pointwise

namespace AWGN

variable {n : ℕ}

/-- The action of an orthogonal map on the unit sphere. -/
def rotate (e : Space n ≃ₗᵢ[ℝ] Space n) (u : Direction n) : Direction n :=
  ⟨e u, by simp⟩

theorem measurable_rotate (e : Space n ≃ₗᵢ[ℝ] Space n) : Measurable (rotate e) :=
  (e.continuous.measurable.comp measurable_subtype_coe).subtype_mk

/-- The normalized surface law inherits orthogonal invariance from volume. -/
theorem map_rotate_uniform (e : Space n ≃ₗᵢ[ℝ] Space n) :
    (uniform n).map (rotate e) = uniform n := by
  ext s hs
  let cone := fun A : Set (Direction n) ↦ Ioo (0 : ℝ) 1 • (Subtype.val '' A)
  have he : e ⁻¹' cone s = cone (rotate e ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, _, ⟨u, hu, rfl⟩, hxu⟩ := Set.mem_smul.mp (show e x ∈ cone s from hx)
      refine Set.mem_smul.mpr ⟨r, hr, _, ⟨rotate e.symm u, ?_, rfl⟩, ?_⟩
      · simpa [rotate] using hu
      · apply e.injective
        simpa [rotate] using hxu
    · intro hx
      obtain ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
      exact Set.mem_smul.mpr ⟨r, hr, e u, ⟨rotate e u, hu, rfl⟩, (map_smul e r (u : Space n)).symm⟩
  have hv : volume (cone (rotate e ⁻¹' s)) = volume (cone s) := by
    rw [← he]
    exact e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding _
  rw [Measure.map_apply (measurable_rotate e) hs]
  unfold uniform
  rw [cond_apply MeasurableSet.univ, cond_apply MeasurableSet.univ, univ_inter, univ_inter,
    Measure.toSphere_apply' _ (hs.preimage (measurable_rotate e)), Measure.toSphere_apply' _ hs]
  exact congrArg (fun a ↦ _ * (_ * a)) hv

private def wave (t : Space n) (u v : Direction n) : ℂ :=
  Complex.exp (↑⟪(u : Space n), ‖t‖ • (v : Space n)⟫ * Complex.I)

private theorem wave_comm (t : Space n) (u v : Direction n) :
    wave t u v = wave t v u := by
  rw [wave, wave, real_inner_smul_right, real_inner_smul_right, real_inner_comm (u : Space n)]

private theorem integral_wave {μ : Measure (Direction n)}
    (hμ : ∀ e : Space n ≃ₗᵢ[ℝ] Space n, μ.map (rotate e) = μ)
    (t : Space n) (v : Direction n) :
    (∫ u, wave t u v ∂μ) = charFun (μ.map (Subtype.val : Direction n → Space n)) t := by
  let w := ‖t‖ • (v : Space n)
  let e := (ℝ ∙ (t - w))ᗮ.reflection
  have he : e t = w := Submodule.reflection_sub (by simp [w, norm_smul])
  have hint : (∫ u, wave t u v ∂μ) = ∫ u, wave t (rotate e u) v ∂μ := by
    have hc : Continuous (fun u ↦ wave t u v) := by unfold wave; fun_prop
    have h := integral_map (μ := μ) (measurable_rotate e).aemeasurable hc.aestronglyMeasurable
    rw [hμ e] at h
    exact h
  rw [hint, charFun_apply, integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  change Complex.exp (↑⟪e u, w⟫ * Complex.I) = _
  rw [← he, e.inner_map_map]

/-- An orthogonally invariant finite measure on the sphere is determined by
its mass. Allowing arbitrary mass also covers restrictions to radial events. -/
theorem eq_smul_uniform_of_map_rotate [NeZero n] {μ : Measure (Direction n)} [IsFiniteMeasure μ]
    (hμ : ∀ e : Space n ≃ₗᵢ[ℝ] Space n, μ.map (rotate e) = μ) :
    μ = μ univ • uniform n := by
  apply (MeasurableEmbedding.subtype_coe
    (Metric.isClosed_sphere (x := (0 : Space n)) (ε := 1)).measurableSet).map_injective
  rw [Measure.map_smul]
  haveI := Measure.smul_finite ((uniform n).map (Subtype.val : Direction n → Space n))
    (measure_ne_top μ univ)
  apply Measure.ext_of_charFun
  funext t
  have hc : Continuous (Function.uncurry (wave t)) := by
    unfold Function.uncurry wave
    fun_prop
  have hi : Integrable (Function.uncurry (wave t)) ((uniform n).prod μ) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key := integral_integral_swap hi
  have hleft (u : Direction n) : (∫ v, wave t u v ∂μ) = charFun
      (μ.map (Subtype.val : Direction n → Space n)) t := by
    simp_rw [wave_comm t u]
    exact integral_wave hμ t u
  simp_rw [hleft, integral_wave map_rotate_uniform t] at key
  rw [integral_const, integral_const, probReal_univ, one_smul] at key
  rw [key, charFun_apply, charFun_apply, integral_smul_measure]
  rfl

namespace Tangent

/-! ## Equivariance of the tangent step -/

theorem measurable_proj : Measurable (fun x : Direction n × Space n ↦ proj x.1 x.2) := by
  unfold proj
  fun_prop

theorem measurable_step (s : ℝ) : Measurable (fun x : Direction n × Space n ↦ step x.1 s x.2) :=
  (measurable_subtype_coe.comp measurable_fst).add ((measurable_const (a := s)).smul measurable_proj)

theorem measurable_direction (s : ℝ) :
    Measurable (fun x : Direction n × Space n ↦ direction x.1 s x.2) :=
  ((measurable_step s).norm.inv.smul (measurable_step s)).subtype_mk

theorem proj_rotate (e : Space n ≃ₗᵢ[ℝ] Space n) (u : Direction n) (z : Space n) :
    proj (rotate e u) (e z) = e (proj u z) := by
  simp only [proj, rotate, e.inner_map_map, map_sub, map_smul]

theorem step_rotate (e : Space n ≃ₗᵢ[ℝ] Space n) (u : Direction n) (s : ℝ) (z : Space n) :
    step (rotate e u) s (e z) = e (step u s z) := by
  rw [step, proj_rotate, step, map_add, map_smul]
  rfl

theorem direction_rotate (e : Space n ≃ₗᵢ[ℝ] Space n) (u : Direction n) (s : ℝ) (z : Space n) :
    direction (rotate e u) s (e z) = rotate e (direction u s z) := by
  apply Subtype.ext
  change ‖step (rotate e u) s (e z)‖⁻¹ • step (rotate e u) s (e z) =
    e (‖step u s z‖⁻¹ • step u s z)
  rw [step_rotate, e.norm_map, map_smul]

variable [NeZero n]

local notation "ρ" => Measure.prod (uniform n) (stdGaussian (Space n))

private theorem rotate_preserving (e : Space n ≃ₗᵢ[ℝ] Space n) :
    MeasurePreserving (Prod.map (rotate e) e) ρ ρ := by
  have h₁ : MeasurePreserving (rotate e) (uniform n) (uniform n) :=
    ⟨measurable_rotate e, map_rotate_uniform e⟩
  have h₂ : MeasurePreserving e (stdGaussian (Space n)) (stdGaussian (Space n)) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  exact h₁.prod h₂

/-- Restricting the input to any invariant event preserves uniformity of
the resulting finite direction measure up to the mass of that event. -/
private theorem map_direction_restrict (s : ℝ) {E : Set (Direction n × Space n)}
    (hE : MeasurableSet E)
    (hinv : ∀ e : Space n ≃ₗᵢ[ℝ] Space n, Prod.map (rotate e) e ⁻¹' E = E) :
    ((ρ).restrict E).map (fun x ↦ direction x.1 s x.2) = ρ E • uniform n := by
  let f := fun x : Direction n × Space n ↦ direction x.1 s x.2
  have hm : Measurable f := measurable_direction s
  have hmass : (((ρ).restrict E).map f) univ = ρ E := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [← hmass]
  apply eq_smul_uniform_of_map_rotate
  intro e
  have hp := (rotate_preserving e).restrict_preimage hE
  rw [hinv e] at hp
  have he : rotate e ∘ f = f ∘ Prod.map (rotate e) e :=
    funext fun x ↦ (direction_rotate e x.1 s x.2).symm
  change (((ρ).restrict E).map f).map (rotate e) = _
  rw [Measure.map_map (measurable_rotate e) hm, he, ← Measure.map_map hm hp.measurable, hp.map_eq]

/-- The normalized step has exactly normalized surface law, for any
deterministic real step length. -/
theorem map_direction (s : ℝ) :
    (ρ).map (fun x ↦ direction x.1 s x.2) = uniform n := by
  simpa using map_direction_restrict (n := n) s MeasurableSet.univ (fun _ ↦ preimage_univ)

/-- Any measurable statistic unchanged by simultaneous rotations of both
inputs is independent of the normalized step. -/
theorem map_direction_invariant {X : Type*} [MeasurableSpace X]
    (s : ℝ) {r : Direction n × Space n → X} (hr : Measurable r)
    (hinv : ∀ (e : Space n ≃ₗᵢ[ℝ] Space n) (u : Direction n) (z : Space n),
      r (rotate e u, e z) = r (u, z)) :
    (ρ).map (fun x ↦ (direction x.1 s x.2, r x)) = (uniform n).prod ((ρ).map r) := by
  apply Measure.ext_prod
  intro S T hS hT
  have hE : MeasurableSet (r ⁻¹' T) := hT.preimage hr
  have hrot (e : Space n ≃ₗᵢ[ℝ] Space n) :
      Prod.map (rotate e) e ⁻¹' (r ⁻¹' T) = r ⁻¹' T := by
    ext ⟨u, z⟩
    change r (rotate e u, e z) ∈ T ↔ r (u, z) ∈ T
    rw [hinv e]
  have h := congrArg (fun μ : Measure (Direction n) ↦ μ S) (map_direction_restrict s hE hrot)
  rw [Measure.map_apply (measurable_direction s) hS, Measure.restrict_apply
    (hS.preimage (measurable_direction s)), Measure.smul_apply, smul_eq_mul, mul_comm] at h
  rw [Measure.map_apply ((measurable_direction s).prodMk hr) (hS.prod hT),
    Measure.prod_prod, Measure.map_apply hr hT]
  exact h

/-- The output direction and the (unnormalized) step norm are independent. -/
theorem map_direction_norm (s : ℝ) :
    (ρ).map (fun x ↦ (direction x.1 s x.2, ‖step x.1 s x.2‖)) =
      (uniform n).prod ((ρ).map (fun x ↦ ‖step x.1 s x.2‖)) := by
  apply map_direction_invariant s (measurable_step s).norm
  intro e u z
  exact (congrArg norm (step_rotate e u s z)).trans (e.norm_map _)

/-- The squared tangent Gaussian length `H` is independent of the direction. -/
theorem map_direction_proj_sq (s : ℝ) :
    (ρ).map (fun x ↦ (direction x.1 s x.2, ‖proj x.1 x.2‖ ^ 2)) =
      (uniform n).prod ((ρ).map (fun x ↦ ‖proj x.1 x.2‖ ^ 2)) := by
  apply map_direction_invariant s (measurable_proj.norm.pow_const (2 : ℕ))
  intro e u z
  simp only [proj_rotate, e.norm_map]

end Tangent


end AWGN
