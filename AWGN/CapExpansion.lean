import AWGN.CapAsymptotics
import AWGN.LogTaylor
import AWGN.Scalar

/-!
# Expanding the scalar log cap

Put `x = 1/√n`, `r = √P` and `u = σz + b x`. After dividing the numerator
and denominator of the cosine by `√n`, the squared denominator is
`1 + P + 2 r u x + (u² - 1) x²`. We expand its logarithm to second order
before replacing `u` by `σz` in the bounded quadratic correction.
-/

noncomputable section
open Filter Set
open scoped Real Topology
namespace AWGN.Scalar
open Channel

/-- Leading expression for `-log pₙ(c)` in the cap estimate. -/
def leading (n : ℕ) (c : ℝ) : ℝ :=
  -((n:ℝ)-1)/2 * Real.log (1-c^2) + Real.log (2 * Real.pi * n)/2 + Real.log c

private def changeLog (x a b p : ℝ) : ℝ :=
  (1/(2*x^2)-1) * Real.log (1 + (a*x + b*x^2)) -
    (1/(2*x^2)-1/2) * Real.log (1-x^2) + Real.log (1+p*x)

private theorem changeLog_estimate {x a b p B : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hB : 1 ≤ B) (hab : |a| + |b| ≤ B) (hp : |p| ≤ B) (hs : B*x ≤ 1/2) :
    |changeLog x a b p - (a/(2*x) + (b - a^2/2)/2 + 1/2)| ≤
      (2*B^3+B^2+5*B)*x := by
  obtain ⟨_, hv, hA⟩ := log_quadratic hx.le hx' hab hs
  obtain ⟨_, hw, hD⟩ := log_quadratic (a := 0) (b := -1) hx.le hx' (by simpa using hB) hs
  have hf := (log_quadratic (a := p) (b := 0) hx.le hx' (by simpa using hp) hs).2.1
  rw [zero_mul, zero_add, neg_one_mul, ← sub_eq_add_neg] at hw hD
  rw [zero_mul, add_zero] at hf
  rw [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero, zero_add,
    neg_one_mul, sub_neg_eq_add] at hD
  let A := Real.log (1 + (a*x + b*x^2))
  let D := Real.log (1-x^2)
  have h₁ : |(A - (a*x+(b-a^2/2)*x^2))/(2*x^2)| ≤ (2*B^3+B^2)*x/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*x^2), div_le_iff₀ (by positivity)]
    exact hA.trans_eq (by ring)
  have h₂ : |(D + x^2)/(2*x^2)| ≤ (2*B^3+B^2)*x/2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*x^2), div_le_iff₀ (by positivity)]
    exact hD.trans_eq (by ring)
  have hid : changeLog x a b p - (a/(2*x) + (b - a^2/2)/2 + 1/2) =
      (A - (a*x+(b-a^2/2)*x^2))/(2*x^2) - (D + x^2)/(2*x^2) - A + D/2 + Real.log (1+p*x) := by
    unfold changeLog A D
    field_simp
    ring
  rw [hid]
  change |A| ≤ _ at hv
  change |D| ≤ _ at hw
  rw [abs_le] at h₁ h₂ hv hw hf ⊢
  constructor <;> linarith

private def secondOrder (P u : ℝ) := (1-P)*u^2 / (2*(1+P)^2)

private def mainTerms (n : ℕ) (P u : ℝ) :=
  n * capacity P + √(n:ℝ)*alpha P*u + Real.log n/2 +
    Real.log (2 * Real.pi * P/(1+P)^2)/2 + P/(2*(1+P)) + secondOrder P u

private theorem lead_eq {n : ℕ} {x P u : ℝ} (hP : 0 < P) (hn : 0 < (n:ℝ))
    (hx : 0 < x) (hx' : x < 1) (hxn : (n:ℝ) = 1/x^2)
    (hr : 0 < √P + u*x) :
    let a := 2*√P*u/(1+P)
    let b := (u^2-1)/(1+P)
    let c := (√P + u*x) / √(1-x^2+(√P+u*x)^2)
    leading n c = n * capacity P + Real.log n/2 +
      Real.log (2 * Real.pi * P/(1+P)^2)/2 + changeLog x a b (u/√P) := by
  intro a b c
  let D := 1-x^2+(√P+u*x)^2
  have h₀ : 0 < 1-x^2 := by nlinarith
  have hD : 0 < D := add_pos_of_pos_of_nonneg h₀ (sq_nonneg _)
  have hsq : 1-c^2 = (1-x^2)/D := by
    change 1 - ((√P + u*x)/√D)^2 = _
    rw [div_pow, Real.sq_sqrt hD.le]
    field_simp
    unfold D
    ring
  have he : D = (1+P)*(1 + (a*x+b*x^2)) := by
    unfold D a b
    field_simp
    nlinarith only [Real.sq_sqrt hP.le]
  have hp : 0 < 1 + (a*x+b*x^2) := pos_of_mul_pos_right (he ▸ hD) (by positivity)
  have hq : 0 < √P := by positivity
  have he' : √P + u*x = √P*(1+u/√P*x) := by field_simp
  have hp' : 0 < 1+u/√P*x := pos_of_mul_pos_right (he' ▸ hr) hq.le
  have hc : Real.log c = Real.log P/2 + Real.log (1+u/√P*x) - Real.log D/2 := by
    change Real.log ((√P + u*x)/√D) = _
    rw [Real.log_div hr.ne' (by positivity), Real.log_sqrt hD.le, he',
      Real.log_mul hq.ne' hp'.ne', Real.log_sqrt hP.le]
  rw [leading, hsq, Real.log_div h₀.ne' hD.ne', hc, he,
    Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity : 2*π ≠ 0) hn.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hP.ne',
    Real.log_pow, capacity, changeLog, hxn]
  push_cast
  ring

private theorem toCosine_scaled {n : ℕ} (hn : 0 < (n:ℝ)) (P u : ℝ) :
    let x := 1 / √(n:ℝ)
    toCosine n (√(n*P)+u) = (√P + u*x) / √(1-x^2+(√P+u*x)^2) := by
  intro x
  have hx : 0 < x := by unfold x; positivity
  have he : (√(n*P)+u)*x = √P+u*x := by
    rw [Real.sqrt_mul hn.le]
    unfold x
    field_simp
  have he' : x^2 * n = 1 := by
    unfold x
    rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
  rw [← he, toCosine, show 1-x^2+((√(n*P)+u)*x)^2 =
    x^2*((n-1:ℝ)+(√(n*P)+u)^2) by linarith only [he'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le, mul_comm _ x,
    mul_div_mul_left _ _ hx.ne']

private theorem lead_bound {n : ℕ} {P u B : ℝ} (hn : 1 < (n:ℝ)) (hP : 0 < P)
    (hB : 1 ≤ B) (hs : B*(1/√(n:ℝ)) ≤ 1/2)
    (hab : |2*√P*u/(1+P)| + |(u^2-1)/(1+P)| ≤ B) (hp : |u/√P| ≤ B)
    (hr : 0 < √P + u*(1/√(n:ℝ))) :
    |leading n (toCosine n (√(n*P)+u)) - mainTerms n P u| ≤
      (2*B^3+B^2+5*B)*(1/√(n:ℝ)) := by
  let x := 1/√(n:ℝ)
  have hn' := zero_lt_one.trans hn
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (by simpa using Real.sqrt_lt_sqrt zero_le_one hn)
  have hxn : (n:ℝ) = 1/x^2 := by
    unfold x
    rw [div_pow, Real.sq_sqrt hn'.le]
    field_simp
  let a := 2*√P*u/(1+P)
  let b := (u^2-1)/(1+P)
  have hq : (b - a^2/2)/2 + 1/2 = P/(2*(1+P)) + secondOrder P u := by
    unfold secondOrder a b
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hP.le]
    field_simp
    ring
  have hl : a/(2*x) = √(n:ℝ)*alpha P*u := by unfold a x alpha; field_simp
  rw [toCosine_scaled hn', lead_eq (u := u) hP hn' hx hx' hxn hr, mainTerms]
  have h := changeLog_estimate hx hx'.le hB hab hp hs
  change |changeLog x a b (u / √P) - (a/(2*x)+(b-a^2/2)/2+1/2)| ≤ _ at h
  rw [hl, add_assoc _ ((b-a^2/2)/2), hq] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith

private theorem coefficient_bounds {P H u : ℝ} (hP : 0 < P) (hu : |u| ≤ H) :
    let B := 1 + (2*√P*H + (H^2+1))/(1+P) + H/√P
    |2*√P*u/(1+P)| + |(u^2-1)/(1+P)| ≤ B ∧ |u/√P| ≤ B := by
  intro B
  have hH := (abs_nonneg _).trans hu
  have h₁ : 0 ≤ (2*√P*H + (H^2+1))/(1+P) := by positivity
  have h₂ : 0 ≤ H/√P := by positivity
  constructor
  · rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < 1+P), ← add_div, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*√P)]
    have h : |u^2-1| ≤ H^2+1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_of_nonneg (sq_nonneg u)]
      exact add_le_add (sq_le_sq.mpr (hu.trans (le_abs_self _))) le_rfl
    refine (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*√P)) h) (by positivity)).trans ?_
    unfold B
    linarith
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hu (Real.sqrt_nonneg _)).trans (by unfold B; linarith)

private theorem cosine_window {n : ℕ} {P H u : ℝ} (hn : 1 < (n:ℝ))
    (hP : 0 < P) (hu : |u| ≤ H) (hsmall : H*(1/√(n:ℝ)) ≤ √P/2) :
    0 < √P + u*(1/√(n:ℝ)) ∧
    toCosine n (√(n*P)+u) ∈ Ico (√P/2 / √(1+(√P+H)^2)) 1 := by
  have hn' := zero_lt_one.trans hn
  let x := 1/√(n:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr
    (by simpa using Real.sqrt_lt_sqrt zero_le_one hn)
  have h₁ : |u*x| ≤ H*x := by rw [abs_mul, abs_of_pos hx]; gcongr
  have h₂ : √P/2 ≤ √P + u*x := by linarith [(abs_le.mp h₁).1]
  have h₃ : √P + u*x ≤ √P+H := by
    linarith [(abs_le.mp h₁).2, mul_le_of_le_one_right ((abs_nonneg _).trans hu) hx'.le]
  have h₄ : 0 < √P+u*x := (by positivity : 0 < √P/2).trans_le h₂
  have h₅ : 0 < 1-x^2 := by nlinarith
  have h₆ : 0 < 1-x^2+(√P + u*x)^2 := by positivity
  refine ⟨h₄, ?_⟩
  rw [toCosine_scaled hn']
  refine ⟨div_le_div₀ h₄.le h₂ (Real.sqrt_pos.mpr h₆) (Real.sqrt_le_sqrt ?_), ?_⟩
  · exact add_le_add (sub_le_self _ (sq_nonneg _)) (pow_le_pow_left₀ h₄.le h₃ 2)
  · rw [div_lt_one (Real.sqrt_pos.mpr h₆)]
    exact (le_abs_self _).trans_lt (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_left _ h₅))

private theorem polynomial_error {n : ℕ} {P ε b H : ℝ} (hn : 0 < (n:ℝ))
    (hP : 0 < P) (hu : |sigma P * normalQuantile ε + b/√(n:ℝ)| ≤ H) :
    let t := sigma P * normalQuantile ε
    |mainTerms n P (t + b/√(n:ℝ)) - capPolynomial n P ε b| ≤
      (|(1-P)/(2*(1+P)^2)| * (H+|t|)) * ((1 + b^2)/√(n:ℝ)) := by
  intro t
  let u := t + b/√(n:ℝ)
  have hlin : √(n:ℝ)*alpha P*u = √(n * dispersion P) * normalQuantile ε + alpha P*b := by
    rw [Real.sqrt_mul hn.le, ← alpha_mul_sigma hP]
    unfold u t
    field_simp
  have he : mainTerms n P u - capPolynomial n P ε b =
      (1-P)/(2*(1+P)^2) * (u+t) * (b/√(n:ℝ)) := by
    unfold mainTerms
    rw [hlin]
    unfold secondOrder capPolynomial u t
    ring
  rw [he, abs_mul, abs_mul, abs_div b, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hH := (abs_nonneg _).trans hu
  have h : |u+t| ≤ H+|t| := (abs_add_le _ _).trans (add_le_add hu le_rfl)
  have h' : |b| ≤ 1+b^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b-1), sq_nonneg (b+1)]
  gcongr

/-- Transfer the uniform log-cap estimate to the Student thresholds. The
constant can depend on the fixed power, quantile, and logarithmic window. -/
theorem capEstimate_of_log_cap {P : ℝ} (hP : 0 < P) (ε : ℝ)
    (hcap : ∀ {l : ℝ}, 0 < l → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ c : ℝ,
      l ≤ c → c < 1 → |-Real.log (capArea n c) - leading n c| ≤ K / n) :
    CapEstimate P ε := by
  intro D hD
  let t := sigma P * normalQuantile ε
  let H := |t|+1
  have hH : 0 < H := by unfold H; positivity
  let l := √P/2 / √(1+(√P+H)^2)
  obtain ⟨K,hK,hcap'⟩ := hcap (show 0 < l by unfold l; positivity)
  let B := 1 + (2*√P*H + (H^2+1))/(1+P) + H/√P
  have hB : 1 ≤ B := by
    unfold B
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hB₀ := zero_lt_one.trans_le hB
  let A := 2*B^3+B^2+5*B
  let J := |(1-P)/(2*(1+P)^2)| * (H+|t|)
  have hA : 0 ≤ A := by unfold A; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨K + A + J, by positivity, ?_⟩
  have hs := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop 1
  have ht : Tendsto (fun n : ℕ => D * Real.log n / √(n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, Real.sqrt_eq_rpow, ← mul_div_assoc, mul_zero]
      using ((isLittleO_log_rpow_rpow_atTop 1
        (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  filter_upwards [hcap', eventually_gt_atTop 1, ht.eventually_lt_const zero_lt_one,
    (hs.const_mul B).eventually_lt_const (show B*0 < 1/2 by simp),
    (hs.const_mul H).eventually_lt_const (show H*0 < √P/2 by rw [mul_zero]; positivity)]
      with n hcapn hn hlog hsB hsH
  intro b hb
  have hn₁ : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn' := zero_lt_one.trans hn₁
  let u := t + b/√(n:ℝ)
  have hu : |u| ≤ H := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)).trans hlog.le
  obtain ⟨hr, hc⟩ := cosine_window hn₁ hP hu hsH.le
  obtain ⟨hab, hp⟩ := coefficient_bounds hP hu
  let c := toCosine n (√(n*P)+u)
  have he : threshold n P ε b = √(n*P)+u := by simp only [threshold, u, t, add_assoc]
  have h₀ : 1/√(n:ℝ) ≤ (1+b^2)/√(n:ℝ) := by gcongr; linarith [sq_nonneg b]
  have h₁ : 1/(n:ℝ) ≤ 1/√(n:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr ⟨hn'.le, by nlinarith⟩)
  have h₁' := hcapn c hc.1 hc.2
  have h₂' := lead_bound hn₁ hP hB hsB.le hab hp hr
  have h₃' := polynomial_error (ε := ε) (b := b) hn' hP hu
  rw [logCap, he, add_mul, add_mul]
  rw [add_assoc (K * _)]
  refine (abs_sub_le _ (leading n c) _).trans (add_le_add ?_ ?_)
  · exact h₁'.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (h₁.trans h₀) hK)
  · exact (abs_sub_le _ (mainTerms n P u) _).trans
      (add_le_add (h₂'.trans (mul_le_mul_of_nonneg_left h₀ hA)) h₃')

/-- The sharp log-cap formula on logarithmic windows, including the full
constant term used to identify the cone centering. -/
theorem capEstimate {P : ℝ} (hP : 0 < P) (ε : ℝ) : CapEstimate P ε :=
  capEstimate_of_log_cap hP ε (fun hl => log_cap_approx hl)

end AWGN.Scalar
