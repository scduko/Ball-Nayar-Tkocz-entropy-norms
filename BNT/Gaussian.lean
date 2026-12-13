/-
# One-dimensional Gaussian facts

The centered normal density `gauss1 s` with standard deviation `s`, its derivatives
`gaussD s i = (gauss1 s)⁽ⁱ⁾`, and the elementary integrals and bounds used for regularized pairs.
-/
import Mathlib

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- Density of the centered normal law with standard deviation `s` on `ℝ`. -/
noncomputable def gauss1 (s u : ℝ) : ℝ :=
  (Real.sqrt (2 * π) * s)⁻¹ * Real.exp (-(u ^ 2) / (2 * s ^ 2))

/-- The `i`-th derivative of `gauss1 s`. -/
noncomputable def gaussD (s : ℝ) (i : ℕ) (u : ℝ) : ℝ := iteratedDeriv i (gauss1 s) u

section

variable {s : ℝ}

lemma gauss1_pos (hs : 0 < s) (u : ℝ) : 0 < gauss1 s u := by
  unfold gauss1; positivity

lemma gauss1_neg (s u : ℝ) : gauss1 s (-u) = gauss1 s u := by
  simp [gauss1]

lemma gauss1_le (hs : 0 < s) (u : ℝ) : gauss1 s u ≤ (Real.sqrt (2 * π) * s)⁻¹ := by
  unfold gauss1
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg u)) (by positivity)

lemma contDiff_gauss1 (s : ℝ) (n : ℕ) : ContDiff ℝ n (gauss1 s) := by
  unfold gauss1; fun_prop

lemma gaussD_zero (s : ℝ) : gaussD s 0 = gauss1 s := by
  funext u; simp [gaussD]

lemma hasDerivAt_gaussD (s : ℝ) (i : ℕ) (u : ℝ) :
    HasDerivAt (gaussD s i) (gaussD s (i + 1) u) u := by
  have hd : Differentiable ℝ (iteratedDeriv i (gauss1 s)) :=
    (contDiff_gauss1 s (i + 1)).differentiable_iteratedDeriv' i
  show HasDerivAt (iteratedDeriv i (gauss1 s)) (iteratedDeriv (i + 1) (gauss1 s) u) u
  rw [iteratedDeriv_succ]
  exact (hd u).hasDerivAt

lemma continuous_gaussD (s : ℝ) (i : ℕ) : Continuous (gaussD s i) := by
  exact continuous_iff_continuousAt.2 fun u => (hasDerivAt_gaussD s i u).continuousAt

lemma hasDerivAt_gauss1 (s u : ℝ) :
    HasDerivAt (gauss1 s) (-(u * (s ^ 2)⁻¹) * gauss1 s u) u := by
  have h : HasDerivAt (fun u : ℝ => -(u ^ 2) / (2 * s ^ 2)) (-(2 * u) / (2 * s ^ 2)) u := by
    convert ((hasDerivAt_pow 2 u).neg).div_const (2 * s ^ 2) using 1
    simp
  have h2 := (h.exp).const_mul (Real.sqrt (2 * π) * s)⁻¹
  unfold gauss1
  convert h2 using 1
  ring

lemma hasDerivAt_mul_gauss1 {p : ℝ → ℝ} {p' : ℝ} (s u : ℝ) (hp : HasDerivAt p p' u) :
    HasDerivAt (fun u => p u * gauss1 s u) ((p' - p u * (u * (s ^ 2)⁻¹)) * gauss1 s u) u := by
  convert hp.mul (hasDerivAt_gauss1 s u) using 1
  ring

lemma gaussD_one (s : ℝ) : gaussD s 1 = fun u => -(u * (s ^ 2)⁻¹) * gauss1 s u := by
  funext u
  have h1 := hasDerivAt_gaussD s 0 u
  rw [gaussD_zero] at h1
  exact h1.unique (hasDerivAt_gauss1 s u)

lemma gaussD_two (s : ℝ) :
    gaussD s 2 = fun u => (u ^ 2 * ((s ^ 2)⁻¹) ^ 2 - (s ^ 2)⁻¹) * gauss1 s u := by
  funext u
  have h1 := hasDerivAt_gaussD s 1 u
  rw [gaussD_one] at h1
  have h2 := hasDerivAt_mul_gauss1 s u ((hasDerivAt_id' u).mul_const (s ^ 2)⁻¹).neg
  rw [h1.unique h2]
  simp only [Pi.neg_apply]
  ring

lemma gaussD_three (s : ℝ) :
    gaussD s 3 =
      fun u => (-(u ^ 3 * ((s ^ 2)⁻¹) ^ 3) + 3 * (u * ((s ^ 2)⁻¹) ^ 2)) * gauss1 s u := by
  funext u
  have h1 := hasDerivAt_gaussD s 2 u
  rw [gaussD_two] at h1
  have h2 := hasDerivAt_mul_gauss1 s u
    ((((hasDerivAt_pow 2 u).mul_const (((s ^ 2)⁻¹) ^ 2))).sub_const (s ^ 2)⁻¹)
  rw [h1.unique h2]
  simp only [Nat.cast_ofNat]
  ring

lemma abs_gaussD_le' (hs : 0 < s) {i : ℕ} (hi : i ≤ 3) :
    ∃ C, 0 ≤ C ∧ ∀ u, |gaussD s i u| ≤ C * (1 + |u|) ^ i * gauss1 s u := by
  set a := (s ^ 2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have key : ∀ (q : ℝ → ℝ) (C : ℝ), (∀ u, |q u| ≤ C * (1 + |u|) ^ i) →
      ∀ u, |q u * gauss1 s u| ≤ C * (1 + |u|) ^ i * gauss1 s u := by
    intro q C hq u
    rw [abs_mul, abs_of_pos (gauss1_pos hs u)]
    exact mul_le_mul_of_nonneg_right (hq u) (gauss1_pos hs u).le
  interval_cases i
  · refine ⟨1, zero_le_one, fun u => ?_⟩
    rw [gaussD_zero, abs_of_pos (gauss1_pos hs u)]; simp
  · refine ⟨a, ha0.le, fun u => ?_⟩
    rw [gaussD_one]
    refine key (fun u => -(u * a)) a (fun u => ?_) u
    rw [abs_neg, abs_mul, abs_of_pos ha0, pow_one]
    nlinarith [abs_nonneg u]
  · refine ⟨a ^ 2 + a, by positivity, fun u => ?_⟩
    rw [gaussD_two]
    refine key (fun u => u ^ 2 * a ^ 2 - a) _ (fun u => ?_) u
    have h1 : 1 ≤ (1 + |u|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg u])
    have h2 : u ^ 2 ≤ (1 + |u|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) (by linarith) 2
    calc |u ^ 2 * a ^ 2 - a| ≤ |u ^ 2 * a ^ 2| + |a| := abs_sub _ _
      _ = u ^ 2 * a ^ 2 + a := by
          rw [abs_of_nonneg (by positivity), abs_of_pos ha0]
      _ ≤ (1 + |u|) ^ 2 * a ^ 2 + (1 + |u|) ^ 2 * a := by gcongr; nlinarith
      _ = (a ^ 2 + a) * (1 + |u|) ^ 2 := by ring
  · refine ⟨a ^ 3 + 3 * a ^ 2, by positivity, fun u => ?_⟩
    rw [gaussD_three]
    refine key (fun u => -(u ^ 3 * a ^ 3) + 3 * (u * a ^ 2)) _ (fun u => ?_) u
    have h0 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have h1 : |u| ≤ (1 + |u|) ^ 3 :=
      (by linarith : |u| ≤ 1 + |u|).trans (le_self_pow₀ h0 (by norm_num))
    have h2 : |u| ^ 3 ≤ (1 + |u|) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) (by linarith) 3
    calc |-(u ^ 3 * a ^ 3) + 3 * (u * a ^ 2)| ≤ |-(u ^ 3 * a ^ 3)| + |3 * (u * a ^ 2)| :=
          abs_add_le _ _
      _ = |u| ^ 3 * a ^ 3 + 3 * (|u| * a ^ 2) := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow,
            abs_of_pos (by positivity : (0:ℝ) < a ^ 3),
            abs_of_pos (by positivity : (0:ℝ) < a ^ 2), abs_of_pos (by norm_num : (0:ℝ) < 3)]
      _ ≤ (1 + |u|) ^ 3 * a ^ 3 + 3 * ((1 + |u|) ^ 3 * a ^ 2) := by gcongr
      _ = (a ^ 3 + 3 * a ^ 2) * (1 + |u|) ^ 3 := by ring

/-- Derivatives of the Gaussian are bounded by a polynomial times the Gaussian. -/
lemma abs_gaussD_le (hs : 0 < s) {i : ℕ} (hi : i ≤ 3) :
    ∃ C, ∀ u, |gaussD s i u| ≤ C * (1 + |u|) ^ i * gauss1 s u := by
  obtain ⟨C, -, hC⟩ := abs_gaussD_le' hs hi
  exact ⟨C, hC⟩

lemma one_add_abs_pow_mul_gauss1_le (hs : 0 < s) {i : ℕ} (hi : i ≤ 4) (u : ℝ) :
    (1 + |u|) ^ i * gauss1 s u ≤ (Real.sqrt (2 * π) * s)⁻¹ * (8 * (1 + 8 * s ^ 4)) := by
  have h0 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hA : (1 + |u|) ^ i ≤ 8 * (1 + u ^ 4) := by
    calc (1 + |u|) ^ i ≤ (1 + |u|) ^ 4 := pow_le_pow_right₀ h0 hi
      _ ≤ 8 * (1 + u ^ 4) := by
        have hw := abs_nonneg u
        have : u ^ 4 = |u| ^ 4 := by
          rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, sq_abs]; ring
        rw [this]
        nlinarith [mul_nonneg (sq_nonneg (|u| - 1))
          (by positivity : (0:ℝ) ≤ 7 * |u| ^ 2 + 10 * |u| + 7)]
  set x := u ^ 2 / (2 * s ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hex : x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx0 2
    simpa using this
  have hu4 : u ^ 4 = 4 * s ^ 4 * x ^ 2 := by rw [hx]; field_simp; ring
  have hE : (1 + u ^ 4) * Real.exp (-x) ≤ 1 + 8 * s ^ 4 := by
    rw [add_mul, one_mul, hu4]
    have e1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 : x ^ 2 * Real.exp (-x) ≤ 2 := by
      have hpos := Real.exp_pos x
      have : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      rw [this, ← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
    nlinarith [pow_pos hs 4]
  have hg : gauss1 s u = (Real.sqrt (2 * π) * s)⁻¹ * Real.exp (-x) := by
    rw [gauss1, hx, neg_div]
  rw [hg]
  have hc : 0 < (Real.sqrt (2 * π) * s)⁻¹ := by positivity
  calc (1 + |u|) ^ i * ((Real.sqrt (2 * π) * s)⁻¹ * Real.exp (-x))
      ≤ 8 * (1 + u ^ 4) * ((Real.sqrt (2 * π) * s)⁻¹ * Real.exp (-x)) := by gcongr
    _ = (Real.sqrt (2 * π) * s)⁻¹ * (8 * ((1 + u ^ 4) * Real.exp (-x))) := by ring
    _ ≤ (Real.sqrt (2 * π) * s)⁻¹ * (8 * (1 + 8 * s ^ 4)) := by gcongr

/-- Derivatives of the Gaussian are bounded. -/
lemma abs_gaussD_le_const (hs : 0 < s) {i : ℕ} (hi : i ≤ 3) : ∃ C, ∀ u, |gaussD s i u| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := abs_gaussD_le' hs hi
  refine ⟨C * ((Real.sqrt (2 * π) * s)⁻¹ * (8 * (1 + 8 * s ^ 4))), fun u => ?_⟩
  calc |gaussD s i u| ≤ C * (1 + |u|) ^ i * gauss1 s u := hC u
    _ = C * ((1 + |u|) ^ i * gauss1 s u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_abs_pow_mul_gauss1_le hs (by omega) u) hC0

lemma integral_gauss1_sub (hs : 0 < s) (μ : ℝ) : ∫ u, gauss1 s (u - μ) = 1 := by
  rw [integral_sub_right_eq_self (fun u => gauss1 s u) μ]
  unfold gauss1
  rw [integral_const_mul]
  have h : (fun u : ℝ => Real.exp (-(u ^ 2) / (2 * s ^ 2))) =
      fun u => Real.exp (-(1 / (2 * s ^ 2)) * u ^ 2) := by
    funext u; congr 1; ring
  rw [h, integral_gaussian]
  have hp : 0 < Real.sqrt (2 * π) := by positivity
  have h2 : π / (1 / (2 * s ^ 2)) = (Real.sqrt (2 * π) * s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  rw [h2, Real.sqrt_sq (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

lemma integrable_one_add_abs_pow_mul_exp' (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ => (1 + |z|) ^ N * Real.exp (-a * z ^ 2)) := by
  have h1 : Integrable (fun z : ℝ => z ^ N * Real.exp (-a * z ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq ha (s := (N : ℝ))
      (by have := N.cast_nonneg (α := ℝ); linarith)
    simpa [Real.rpow_natCast] using this
  have h2 : Integrable (fun z : ℝ =>
      2 ^ N * (Real.exp (-a * z ^ 2) + |z ^ N * Real.exp (-a * z ^ 2)|)) :=
    ((integrable_exp_neg_mul_sq ha).add h1.abs).const_mul _
  refine h2.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℝ =>
      (1 + |z|) ^ N * Real.exp (-a * z ^ 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hle : (1 + |z|) ^ N ≤ 2 ^ N * (1 + |z| ^ N) := by
      rcases le_total |z| 1 with hz | hz
      · calc (1 + |z|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ ≤ 2 ^ N * (1 + |z| ^ N) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg z) N])
      · calc (1 + |z|) ^ N ≤ (2 * |z|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ = 2 ^ N * |z| ^ N := mul_pow _ _ _
          _ ≤ 2 ^ N * (1 + |z| ^ N) := by gcongr; linarith
    calc (1 + |z|) ^ N * Real.exp (-a * z ^ 2)
        ≤ 2 ^ N * (1 + |z| ^ N) * Real.exp (-a * z ^ 2) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ = _ := by ring

lemma continuous_gauss1 (s : ℝ) : Continuous (gauss1 s) :=
  (contDiff_gauss1 s 0).continuous

lemma integrable_pow_mul_gauss1 (hs : 0 < s) (n : ℕ) :
    Integrable (fun u => (1 + |u|) ^ n * gauss1 s u) := by
  have h := (integrable_one_add_abs_pow_mul_exp' n (a := 1 / (2 * s ^ 2)) (by positivity)).const_mul
    (Real.sqrt (2 * π) * s)⁻¹
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [gauss1]
  have : -(1 / (2 * s ^ 2)) * u ^ 2 = -(u ^ 2) / (2 * s ^ 2) := by ring
  rw [this]; ring

lemma one_add_abs_le_mul (u μ : ℝ) : 1 + |u| ≤ (1 + |μ|) * (1 + |u - μ|) := by
  have h : |u| ≤ |μ| + |u - μ| := by
    calc |u| = |μ + (u - μ)| := by ring_nf
      _ ≤ |μ| + |u - μ| := abs_add_le _ _
  nlinarith [mul_nonneg (abs_nonneg μ) (abs_nonneg (u - μ))]

lemma integrable_pow_mul_gauss1_sub (hs : 0 < s) (n : ℕ) (μ : ℝ) :
    Integrable (fun u => (1 + |u|) ^ n * gauss1 s (u - μ)) := by
  refine (((integrable_pow_mul_gauss1 hs n).comp_sub_right μ).const_mul ((1 + |μ|) ^ n)).mono'
    ((by fun_prop : Continuous fun u : ℝ => (1 + |u|) ^ n).mul
      ((continuous_gauss1 s).comp (continuous_sub_right μ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have hg := (gauss1_pos hs (u - μ)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (one_add_abs_le_mul u μ) n) hg

lemma gauss1_scale (hs : 0 < s) (x : ℝ) : s * gauss1 s (s * x) = gauss1 1 x := by
  unfold gauss1
  have h : -((s * x) ^ 2) / (2 * s ^ 2) = -(x ^ 2) / (2 * 1 ^ 2) := by
    field_simp
  rw [h]
  have hp : 0 < Real.sqrt (2 * π) := by positivity
  field_simp

lemma integral_pow_mul_gauss1_eq (hs : 0 < s) (n : ℕ) :
    ∫ v, (1 + |v|) ^ n * gauss1 s v = ∫ w, (1 + s * |w|) ^ n * gauss1 1 w := by
  have h := Measure.integral_comp_mul_left (fun v => (1 + |v|) ^ n * gauss1 s v) s

  rw [abs_of_pos (inv_pos.2 hs), smul_eq_mul] at h
  have h2 : ∫ v, (1 + |v|) ^ n * gauss1 s v = s * ∫ x, (1 + |s * x|) ^ n * gauss1 s (s * x) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [h2, ← integral_const_mul]
  congr 1
  funext w
  rw [abs_mul, abs_of_pos hs, ← gauss1_scale hs w]
  ring

/-- Version of `integral_pow_mul_gauss1_sub_le` with a nonnegative constant. -/
lemma integral_pow_mul_gauss1_sub_le' (n : ℕ) (s₁ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → s ≤ s₁ → ∀ μ,
      ∫ u, (1 + |u|) ^ n * gauss1 s (u - μ) ≤ C * (1 + |μ|) ^ n := by
  set I := ∫ w, (1 + |w|) ^ n * gauss1 1 w with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => mul_nonneg (by positivity) (gauss1_pos one_pos w).le
  refine ⟨(1 + |s₁|) ^ n * I, by positivity, fun s hs hss₁ μ => ?_⟩
  have step1 : ∫ u, (1 + |u|) ^ n * gauss1 s (u - μ) ≤
      ∫ u, (1 + |μ|) ^ n * ((1 + |u - μ|) ^ n * gauss1 s (u - μ)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => ?_)
      (((integrable_pow_mul_gauss1 hs n).comp_sub_right μ).const_mul _)
      (Filter.Eventually.of_forall fun u => ?_)
    · exact mul_nonneg (by positivity) (gauss1_pos hs _).le
    · simp only
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (one_add_abs_le_mul u μ) n) (gauss1_pos hs _).le
  have step2 : ∫ u, (1 + |μ|) ^ n * ((1 + |u - μ|) ^ n * gauss1 s (u - μ)) =
      (1 + |μ|) ^ n * ∫ w, (1 + s * |w|) ^ n * gauss1 1 w := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun v => (1 + |v|) ^ n * gauss1 s v) μ,
      integral_pow_mul_gauss1_eq hs n]
  have step3 : ∫ w, (1 + s * |w|) ^ n * gauss1 1 w ≤ (1 + |s₁|) ^ n * I := by
    rw [hI, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => ?_)
      ((integrable_pow_mul_gauss1 one_pos n).const_mul _)
      (Filter.Eventually.of_forall fun w => ?_)
    · exact mul_nonneg (by positivity) (gauss1_pos one_pos _).le
    · simp only
      rw [← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ?_ n) (gauss1_pos one_pos _).le
      have : s ≤ |s₁| := hss₁.trans (le_abs_self s₁)
      nlinarith [abs_nonneg w, abs_nonneg s₁, mul_nonneg (abs_nonneg w) (abs_nonneg s₁)]
  calc ∫ u, (1 + |u|) ^ n * gauss1 s (u - μ)
      ≤ (1 + |μ|) ^ n * ∫ w, (1 + s * |w|) ^ n * gauss1 1 w :=
        step1.trans step2.le
    _ ≤ (1 + |μ|) ^ n * ((1 + |s₁|) ^ n * I) := mul_le_mul_of_nonneg_left step3 (by positivity)
    _ = (1 + |s₁|) ^ n * I * (1 + |μ|) ^ n := by ring

/-- Polynomial moments of `N(μ, s²)` grow polynomially in the mean, uniformly for bounded `s`. -/
lemma integral_pow_mul_gauss1_sub_le (n : ℕ) (s₁ : ℝ) :
    ∃ C, ∀ s, 0 < s → s ≤ s₁ → ∀ μ,
      ∫ u, (1 + |u|) ^ n * gauss1 s (u - μ) ≤ C * (1 + |μ|) ^ n := by
  obtain ⟨C, -, hC⟩ := integral_pow_mul_gauss1_sub_le' n s₁
  exact ⟨C, hC⟩

end

/-- Completing the square: the product of the Gaussian factors appearing in a sheared Gaussian
convolution is a Gaussian in `a - t b` times a Gaussian in `y`. -/
lemma gauss1_mul_gauss1 {σ : ℝ} (hσ : 0 < σ) (t a b y : ℝ) :
    gauss1 σ (a - t * y) * gauss1 σ (y - b) =
      gauss1 (σ * Real.sqrt (1 + t ^ 2)) (a - t * b) *
        gauss1 (σ / Real.sqrt (1 + t ^ 2)) (y - (t * a + b) / (1 + t ^ 2)) := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hq : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 ht
  have hq2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt ht.le
  have hp : 0 < Real.sqrt (2 * π) := by positivity
  unfold gauss1
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 1
  · field_simp
  · congr 1
    rw [mul_pow, div_pow, hq2]
    field_simp
    ring

end BNT
