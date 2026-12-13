/-
# Entropy along a segment (Section 9.3)

Theorem 1.1 shows that the entropy exponential is convex along segments of projections; the
entropy itself need not be. Let `X₀, X₁` be jointly Gaussian with standard normal marginals and
correlation `-1/2`. Then `h_q((1-t) X₀ + t X₁) = h_q(X₀) + (1/2) log (1 - 3t(1-t))` for every
`0 < q ≤ ∞`, which is strictly concave near `t = 0`.

With `Z = X₀` and `Y = X₁ - X₀` we have `(1-t) X₀ + t X₁ = Z + t Y`, and `(Z, Y)` is a centered
Gaussian pair with `Var Z = 1`, `Cov (Z, Y) = -3/2`, `Var Y = 3`.
-/
import BNT.Deficit.Defs
import BNT.Gaussian
import BNT.Infinity
import BNT.HigherDim.OneDim

open MeasureTheory Real Set

namespace BNT

namespace GaussianExample

/-- The density of `(Z, Y) = (X₀, X₁ - X₀)`: the centered Gaussian with covariance matrix
`[[1, -3/2], [-3/2, 3]]`. -/
noncomputable def pair (x : ℝ × ℝ) : ℝ :=
  (π * √3)⁻¹ * Real.exp (-(2 / 3) * (3 * x.1 ^ 2 + 3 * x.1 * x.2 + x.2 ^ 2))

/-! ### Completing the square -/

/-- The variance `1 - 3t(1-t)` of `(1-t) X₀ + t X₁` is positive. -/
lemma var_pos (t : ℝ) : 0 < 1 - 3 * t * (1 - t) := by nlinarith [sq_nonneg (2 * t - 1)]

/-- Completing the square in `y`: along the line `{(z - t y, y)}` the density of the pair is the
product of the centered Gaussian of variance `D = 1 - 3t(1-t)` in `z` and a Gaussian of variance
`3/(4D)` in `y`. -/
lemma pair_eq_aux {D : ℝ} (hD : 0 < D) (t z y : ℝ) (hDt : D = 1 - 3 * t * (1 - t)) :
    pair (z - t * y, y) =
      gauss1 (√D) z * gauss1 (√3 / (2 * √D)) (y - -(3 - 6 * t) * z / (2 * D)) := by
  have hs : 0 < √D := Real.sqrt_pos.2 hD
  have hs2 : √D ^ 2 = D := Real.sq_sqrt hD.le
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2π : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hexp : -(2 / 3) * (3 * (z - t * y) ^ 2 + 3 * (z - t * y) * y + y ^ 2) =
      -(z ^ 2) / (2 * √D ^ 2) +
        -((y - -(3 - 6 * t) * z / (2 * D)) ^ 2) / (2 * (√3 / (2 * √D)) ^ 2) := by
    rw [div_pow, mul_pow, hs2, h3]
    have hD0 : D ≠ 0 := hD.ne'
    field_simp
    subst hDt
    ring
  have hpre : (π * √3)⁻¹ = (√(2 * π) * √D)⁻¹ * (√(2 * π) * (√3 / (2 * √D)))⁻¹ := by
    rw [← mul_inv]
    congr 1
    calc π * √3 = √(2 * π) ^ 2 * √3 / 2 * (√D / √D) := by
          rw [h2π, div_self hs.ne']
          ring
      _ = √(2 * π) * √D * (√(2 * π) * (√3 / (2 * √D))) := by ring
  simp only [pair, gauss1]
  rw [hexp, Real.exp_add, hpre]
  ring

lemma integrable_gauss1_sub {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    Integrable (fun u => gauss1 s (u - μ)) :=
  integrable_of_integral_eq_one (integral_gauss1_sub hs μ)

lemma integrable_gauss1 {s : ℝ} (hs : 0 < s) : Integrable (gauss1 s) := by
  simpa using integrable_gauss1_sub hs 0

lemma integral_gauss1 {s : ℝ} (hs : 0 < s) : ∫ u, gauss1 s u = 1 := by
  simpa using integral_gauss1_sub hs 0

/-- `(1-t) X₀ + t X₁` is a centered Gaussian of variance `1 - 3t(1-t)`. -/
theorem lineDensity_pair (t z : ℝ) :
    lineDensity pair t z = gauss1 (√(1 - 3 * t * (1 - t))) z := by
  have hD := var_pos t
  unfold lineDensity
  simp_rw [pair_eq_aux hD t z _ rfl]
  rw [integral_const_mul, integral_gauss1_sub
    (div_pos (by positivity) (mul_pos two_pos (Real.sqrt_pos.2 hD))), mul_one]

lemma lineDensity_pair_zero : lineDensity pair 0 = gauss1 1 := by
  funext z
  rw [lineDensity_pair]
  norm_num

/-- The pair has a centrally symmetric log-concave density. -/
theorem isEvenLogConcaveDensity_pair : IsEvenLogConcaveDensity pair := by
  have hcont : Continuous pair := by
    unfold pair
    fun_prop
  have hnn : ∀ x, 0 ≤ pair x := fun x => by
    unfold pair
    positivity
  have hsec : ∀ z, (fun y => pair (z, y)) = fun y =>
      gauss1 (√1) z * gauss1 (√3 / (2 * √1)) (y - -(3 - 6 * 0) * z / (2 * 1)) := by
    intro z
    funext y
    have h := pair_eq_aux one_pos 0 z y (by norm_num)
    rwa [zero_mul, sub_zero] at h
  have hint : Integrable pair := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · rw [hsec z]
      exact (integrable_gauss1_sub (by positivity) _).const_mul _
    · have h : (fun z => ∫ y, ‖pair (z, y)‖) = gauss1 1 := by
        funext z
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _)]
        rw [← lineDensity_zero, lineDensity_pair_zero]
      rw [h]
      exact integrable_gauss1 one_pos
  refine ⟨⟨hnn, fun x y θ h0 h1 => ?_⟩, hint, ?_, fun x => ?_⟩
  · have hA : 0 < (π * √3)⁻¹ := by positivity
    simp only [pair, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [Real.mul_rpow hA.le (Real.exp_pos _).le, Real.mul_rpow hA.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hA, ← Real.exp_add,
      sub_add_cancel, Real.rpow_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
    have hQ : 0 ≤ θ * (1 - θ) *
        ((x.2 - y.2 + 3 * (x.1 - y.1) / 2) ^ 2 + 3 / 4 * (x.1 - y.1) ^ 2) :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (by positivity)
    nlinarith [hQ]
  · rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp_rw [← lineDensity_zero, lineDensity_pair_zero]
    exact integral_gauss1 one_pos
  · simp only [pair, Prod.fst_neg, Prod.snd_neg]
    congr 2
    ring

/-- The marginals `Z + t Y` are even log-concave probability densities on the line. -/
lemma isEvenDensity_lineDensity_pair (t : ℝ) : HigherDim.IsEvenDensity (lineDensity pair t) :=
  have hF := isEvenLogConcaveDensity_pair
  ⟨(hF.lineDensity_isLogConcave t).measurable, hF.lineDensity_isLogConcave t,
    hF.integrable_lineDensity t, hF.integral_lineDensity t, hF.lineDensity_even t⟩

/-! ### Entropy exponentials along the segment -/

/-- `N_q((1-t) X₀ + t X₁) = N_q(X₀) √(1 - 3t(1-t))` for `0 < q < ∞`. -/
theorem entropyPow_lineDensity {q : ℝ} (hq : 0 < q) (t : ℝ) :
    entropyPow q (lineDensity pair t) =
      entropyPow q (lineDensity pair 0) * √(1 - 3 * t * (1 - t)) := by
  have hF := isEvenLogConcaveDensity_pair
  have hs : 0 < √(1 - 3 * t * (1 - t)) := Real.sqrt_pos.2 (var_pos t)
  have h0 : lineDensity pair 0 = fun x =>
      √(1 - 3 * t * (1 - t)) * lineDensity pair t (√(1 - 3 * t * (1 - t)) * x) := by
    funext x
    rw [lineDensity_pair t, gauss1_scale hs, lineDensity_pair_zero]
  have key : entropyPow q (lineDensity pair 0) =
      entropyPow q (lineDensity pair t) / √(1 - 3 * t * (1 - t)) := by
    rw [h0]
    by_cases hq1 : q = 1
    · subst hq1
      exact entropyPow_scale_one (hF.integrable_lineDensity t)
        ((hF.lineDensity_isLogConcave t).integrable_negMulLog (hF.lineDensity_even t)
          (hF.integrable_lineDensity t)) (hF.integral_lineDensity t) hs
    · exact entropyPow_scale_of_ne_one hq1 (hF.lineDensity_nonneg t) hs
  rw [key, div_mul_cancel₀ _ hs.ne']

/-- `N_∞((1-t) X₀ + t X₁) = √(2π) √(1 - 3t(1-t))`. -/
lemma entropyPowTop_lineDensity_eq (t : ℝ) :
    entropyPowTop (lineDensity pair t) = √(2 * π) * √(1 - 3 * t * (1 - t)) := by
  rw [isEvenLogConcaveDensity_pair.entropyPowTop_lineDensity t, lineDensity_pair, gauss1]
  simp

/-- `N_∞((1-t) X₀ + t X₁) = N_∞(X₀) √(1 - 3t(1-t))`. -/
theorem entropyPowTop_lineDensity (t : ℝ) :
    entropyPowTop (lineDensity pair t) =
      entropyPowTop (lineDensity pair 0) * √(1 - 3 * t * (1 - t)) := by
  rw [entropyPowTop_lineDensity_eq t, entropyPowTop_lineDensity_eq 0]
  norm_num

/-- `h_q((1-t) X₀ + t X₁) = h_q(X₀) + (1/2) log (1 - 3t(1-t))`. -/
theorem log_entropyPow_lineDensity {q : ℝ} (hq : 0 < q) (t : ℝ) :
    Real.log (entropyPow q (lineDensity pair t)) =
      Real.log (entropyPow q (lineDensity pair 0)) + 1 / 2 * Real.log (1 - 3 * t * (1 - t)) := by
  have hpos : 0 < entropyPow q (lineDensity pair 0) :=
    (isEvenDensity_lineDensity_pair 0).entropyPow_pos hq
  rw [entropyPow_lineDensity hq t, Real.log_mul hpos.ne' (Real.sqrt_pos.2 (var_pos t)).ne',
    Real.log_sqrt (var_pos t).le]
  ring

/-- `h_∞((1-t) X₀ + t X₁) = h_∞(X₀) + (1/2) log (1 - 3t(1-t))`. -/
theorem log_entropyPowTop_lineDensity (t : ℝ) :
    Real.log (entropyPowTop (lineDensity pair t)) =
      Real.log (entropyPowTop (lineDensity pair 0)) + 1 / 2 * Real.log (1 - 3 * t * (1 - t)) := by
  have hpos : 0 < entropyPowTop (lineDensity pair 0) :=
    (isEvenDensity_lineDensity_pair 0).entropyPowTop_pos
  rw [entropyPowTop_lineDensity t, Real.log_mul hpos.ne' (Real.sqrt_pos.2 (var_pos t)).ne',
    Real.log_sqrt (var_pos t).le]
  ring

/-- A function of the form `c₀ + (1/2) log (1 - 3t(1-t))` violates midpoint convexity at
`t = 0, 1/8, 1/4`, since `(43/64)² > 7/16`. -/
lemma not_convexOn_of_eq {g : ℝ → ℝ} {c₀ : ℝ}
    (hg : ∀ t, g t = c₀ + 1 / 2 * Real.log (1 - 3 * t * (1 - t))) :
    ¬ ConvexOn ℝ (Icc 0 1) g := by
  intro h
  have key := h.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have em : (1 / 2 : ℝ) * 0 + 1 / 2 * (1 / 4) = 1 / 8 := by norm_num
  have e0 : (1 : ℝ) - 3 * 0 * (1 - 0) = 1 := by norm_num
  have e1 : (1 : ℝ) - 3 * (1 / 4) * (1 - 1 / 4) = 7 / 16 := by norm_num
  have e2 : (1 : ℝ) - 3 * (1 / 8) * (1 - 1 / 8) = 43 / 64 := by norm_num
  simp only [smul_eq_mul] at key
  rw [em, hg, hg, hg, e0, e1, e2, Real.log_one] at key
  have h1 : Real.log (7 / 16) < Real.log ((43 / 64) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **The entropy is not convex along a segment**, although its exponential is: for the Gaussian
pair with correlation `-1/2`, `t ↦ h_q((1-t) X₀ + t X₁)` is not convex on `[0, 1]`. -/
theorem not_convexOn_entropy {q : ℝ} (hq : 0 < q) :
    ¬ ConvexOn ℝ (Icc 0 1) (fun t => Real.log (entropyPow q (lineDensity pair t))) :=
  not_convexOn_of_eq fun t => log_entropyPow_lineDensity hq t

/-- The same at `q = ∞`. -/
theorem not_convexOn_entropyTop :
    ¬ ConvexOn ℝ (Icc 0 1) (fun t => Real.log (entropyPowTop (lineDensity pair t))) :=
  not_convexOn_of_eq fun t => log_entropyPowTop_lineDensity t

end GaussianExample

end BNT
