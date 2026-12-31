import AWGN.Ball
import AWGN.BallDistinct

/-!
# The two minimum average errors at fixed size

The power sphere is a closed subset of the compact power ball. A nearest
decoder attains the optimum for every encoder. Thus both error infima are
actual minima, and the transfer estimate compares them at the same size.
-/

noncomputable section
open Set Filter
open scoped Real
namespace AWGN.Ball
open Channel

def errorSet (p : PowerConstraint) (n M : ℕ) (P : ℝ) : Set ℝ :=
  {e | ∃ C : Code n M, C.meetsPower p P ∧ C.averageError = e}

def minimum (p : PowerConstraint) (n M : ℕ) (P : ℝ) := sInf (errorSet p n M P)

variable {n M : ℕ} [NeZero n] [NeZero M] {P ε : ℝ}

theorem minimum_attained (hP : 0 < P) (p : PowerConstraint) :
    IsLeast (errorSet p n M P) (minimum p n M P) := by
  suffices ∃ e, IsLeast (errorSet p n M P) e by
    obtain ⟨e,he⟩ := this
    rw [minimum, he.csInf_eq]
    exact he
  cases p with
  | peak =>
    obtain ⟨C,hC⟩ := exists_optimal (n := n) (M := M) hP.le
    refine ⟨_,⟨C,hC.1,rfl⟩,?_⟩
    rintro _ ⟨D,hD,rfl⟩
    exact hC.2 D hD
  | equal =>
    let R := √(n*P)
    let S := {x : Fin M → Space n | ∀ i, ‖x i‖ ^ 2 = n*P}
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have hsub : S ⊆ Metric.closedBall 0 R := by
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
      exact fun i => Real.le_sqrt_of_sq_le (hx i).le
    have hS : IsClosed S := by
      unfold S
      rw [setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    have hne : S.Nonempty := by
      refine ⟨fun _ => R • (axis (0 : Fin n) : Space n),fun i => ?_⟩
      rw [norm_smul, norm_direction, mul_one, Real.norm_of_nonneg hR]
      exact Real.sq_sqrt (by positivity)
    have hcomp := (isCompact_closedBall (0 : Fin M → Space n) R).of_isClosed_subset hS hsub
    obtain ⟨x,hx,hopt⟩ := hcomp.exists_isMaxOn hne ((continuousOn_success R).mono hsub)
    refine ⟨_,⟨nearestCode x,hx,rfl⟩,?_⟩
    rintro _ ⟨D,hD,rfl⟩
    have he : 1 - (nearestCode D.encode).averageError ≤ 1 - (nearestCode x).averageError :=
      hopt (show D.encode ∈ S from hD)
    exact le_trans (by linarith only [he]) D.nearest_averageError_le

theorem minimum_gap (hP : 0 < P) (hε : ε ∈ Ioo (0:ℝ) 1) (D : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |Real.log M - coneCenter n P ε| ≤ D →
      minimum .equal n M P - minimum .peak n M P ∈
        Icc 0 (Real.exp (-(κ * √n))) := by
  obtain ⟨κ,hκ,hb⟩ := peak_to_equal hP hε D
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_ge_atTop 2,hb] with n hn h M hm hw
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero M := ⟨hm.ne'⟩
  have hpeak := minimum_attained (n := n) (M := M) hP .peak
  have heq := minimum_attained (n := n) (M := M) hP .equal
  obtain ⟨C,hC,hc⟩ := hpeak.1
  obtain ⟨S,hS,hs⟩ := heq.1
  obtain ⟨A,hA,ha⟩ := h M hw C hC
  have hl := hpeak.2 (show S.averageError ∈ errorSet .peak n M P from
    ⟨S,fun i => (hS i).le,rfl⟩)
  have hu := heq.2 (show A.averageError ∈ errorSet .equal n M P from ⟨A,hA,rfl⟩)
  exact ⟨by linarith,by linarith⟩

end AWGN.Ball
