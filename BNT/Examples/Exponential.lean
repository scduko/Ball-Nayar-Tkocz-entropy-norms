/-
# What fails without symmetry: the triangle inequality (Section 9.2)

Let `E₁, E₂` be independent exponential variables of mean `1` and `Z_t = (1+t) E₁ + (1-t) E₂`.
With `Z = E₁ + E₂` and `Y = E₁ - E₂` we have `Z_t = Z + t Y`, and `(Z, Y)` has the log-concave
density `e^{-z}/2` on `{|y| < z}`. For `|t| < 1` the density of `Z_t` is
`(e^{-z/(1+t)} - e^{-z/(1-t)}) / (2t)` on `z > 0` (and `z e^{-z}` at `t = 0`). For every
`2 < q < ∞`, `N_q(Z_t) = N_q(Z_{-t}) < N_q(Z_0)` for small `t ≠ 0`, and likewise at `q = ∞`, which
contradicts midpoint convexity: the triangle inequality for the entropy exponential fails for this
log-concave law.

For finite `q` the strict inequality is obtained from the tangent inequality
`p_t^q ≥ (1-q) p₀^q + q p₀^{q-1} p_t`, two Gamma integrals, and a one-variable inequality whose
third-order term has the sign of `(q-1)(q-2)` (`BNT/Examples/Exponential/Calculus.lean` and
`BNT/Examples/Exponential/Integrals.lean`). At `q = ∞` we compare `‖p₀‖_∞ = e^{-1}` with
`p_{1/2}(1) = e^{-2/3} - e^{-2}`.
-/
import BNT.Deficit.Defs
import BNT.Examples.Exponential.Integrals

open MeasureTheory Real Set

namespace BNT

namespace Exponential

/-- The density `e^{-z}/2` on `{|y| < z}` of `(E₁ + E₂, E₁ - E₂)`. -/
noncomputable def pair (x : ℝ × ℝ) : ℝ := if |x.2| < x.1 then Real.exp (-x.1) / 2 else 0

lemma pair_nonneg (x : ℝ × ℝ) : 0 ≤ pair x := by
  unfold pair
  split_ifs <;> positivity

lemma measurable_pair : Measurable pair := by
  unfold pair
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_lt (by fun_prop) (by fun_prop)

/-- The density of the pair is log-concave. -/
theorem isLogConcave_pair : IsLogConcave pair := by
  refine ⟨pair_nonneg, fun x y θ h0 h1 => ?_⟩
  by_cases hx : |x.2| < x.1
  · by_cases hy : |y.2| < y.1
    · have hxy : |((1 - θ) • x + θ • y).2| < ((1 - θ) • x + θ • y).1 := by
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [abs_lt] at hx hy ⊢
        have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
        rcases eq_or_lt_of_le h0 with rfl | h0'
        · constructor <;> simp <;> linarith
        · constructor <;>
          nlinarith [mul_pos h0' (sub_pos.2 hy.1), mul_pos h0' (sub_pos.2 hy.2),
            mul_nonneg h1' (sub_pos.2 hx.1).le, mul_nonneg h1' (sub_pos.2 hx.2).le]
      have e : pair ((1 - θ) • x + θ • y) = Real.exp (-((1 - θ) * x.1 + θ * y.1)) / 2 := by
        rw [pair, ite_eq_left hxy]
        simp
      rw [e, pair, pair, ite_eq_left hx, ite_eq_left hy,
        Real.div_rpow (Real.exp_pos _).le (by norm_num),
        Real.div_rpow (Real.exp_pos _).le (by norm_num), ← Real.exp_mul, ← Real.exp_mul,
        div_mul_div_comm, ← Real.exp_add, ← Real.rpow_add (by norm_num)]
      apply le_of_eq
      congr 1
      · congr 1
        ring
      · simp
    · have hy0 : pair y = 0 := ite_eq_right hy
      rw [hy0]
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simp
      · rw [Real.zero_rpow h0'.ne', mul_zero]
        exact pair_nonneg _
  · have hx0 : pair x = 0 := ite_eq_right hx
    rw [hx0]
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · simp
    · rw [Real.zero_rpow (sub_pos.2 h1').ne', zero_mul]
      exact pair_nonneg _

/-- The section `{y : |y| < z - t y}` of the cone along the line through `(z, 0)` of slope
`-t` is the interval `(-z/(1-t), z/(1+t))`. -/
lemma abs_lt_sub_iff {t : ℝ} (ht1 : |t| < 1) (z y : ℝ) :
    |y| < z - t * y ↔ y ∈ Ioo (-z / (1 - t)) (z / (1 + t)) := by
  have h1 : 0 < 1 + t := by linarith [(abs_lt.1 ht1).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.1 ht1).2]
  rw [abs_lt, mem_Ioo, div_lt_iff₀ h2, lt_div_iff₀ h1]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> nlinarith

/-- The density of `Z + t Y` as an integral over the section of the cone. -/
lemma lineDensity_pair_eq_setIntegral {t : ℝ} (ht1 : |t| < 1) (z : ℝ) :
    lineDensity pair t z =
      ∫ y in Ioo (-z / (1 - t)) (z / (1 + t)), Real.exp (-(z - t * y)) / 2 := by
  rw [lineDensity, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext y
  simp only [pair, indicator_apply, abs_lt_sub_iff ht1 z y]

/-- The density of `Z_t = (1+t) E₁ + (1-t) E₂` for `0 < |t| < 1`. -/
theorem lineDensity_pair {t : ℝ} (ht : t ≠ 0) (ht1 : |t| < 1) (z : ℝ) :
    lineDensity pair t z =
      if 0 < z then (Real.exp (-z / (1 + t)) - Real.exp (-z / (1 - t))) / (2 * t) else 0 := by
  have h1 : 0 < 1 + t := by linarith [(abs_lt.1 ht1).1]
  have h2 : 0 < 1 - t := by linarith [(abs_lt.1 ht1).2]
  rw [lineDensity_pair_eq_setIntegral ht1]
  split_ifs with hz
  · have hab : -z / (1 - t) ≤ z / (1 + t) :=
      (div_neg_of_neg_of_pos (neg_lt_zero.2 hz) h2).le.trans (div_pos hz h1).le
    have hF : ∀ y ∈ uIcc (-z / (1 - t)) (z / (1 + t)),
        HasDerivAt (fun y => Real.exp (-(z - t * y)) / (2 * t))
          (Real.exp (-(z - t * y)) / 2) y := by
      intro y _
      have h : HasDerivAt (fun y : ℝ => -(z - t * y)) t y := by
        have h0 : HasDerivAt (fun y : ℝ => t * y - z) t y := by
          simpa using ((hasDerivAt_id y).const_mul t).sub_const z
        convert h0 using 1
        funext y
        ring
      convert h.exp.div_const (2 * t) using 1
      field_simp
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (by apply Continuous.intervalIntegrable; fun_prop), ← sub_div]
    congr 3
    · field_simp
      ring
    · field_simp
      ring
  · rw [Ioo_eq_empty, Measure.restrict_empty, integral_zero_measure]
    rw [not_lt] at hz ⊢
    exact (div_nonpos_of_nonpos_of_nonneg hz h1.le).trans
      (div_nonneg (neg_nonneg.2 hz) h2.le)

/-- The density `z e^{-z}` of `Z_0 = E₁ + E₂`. -/
theorem lineDensity_pair_zero (z : ℝ) :
    lineDensity pair 0 z = if 0 < z then z * Real.exp (-z) else 0 := by
  rw [lineDensity_pair_eq_setIntegral (by simp)]
  simp only [sub_zero, div_one, add_zero, zero_mul, setIntegral_const, Measure.real,
    Real.volume_Ioo, smul_eq_mul]
  split_ifs with hz
  · rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  · rw [ENNReal.ofReal_of_nonpos (by linarith)]
    simp

/-- `z e^{-z}` is integrable on `(0, ∞)`. -/
lemma integrableOn_mul_exp_neg : IntegrableOn (fun z : ℝ => z * Real.exp (-z)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := 2) (by norm_num)).congr_fun (fun z _ => ?_)
    measurableSet_Ioi
  simp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- `∫₀^∞ z e^{-z} dz = Γ(2) = 1`. -/
lemma integral_mul_exp_neg : ∫ z in Ioi (0 : ℝ), z * Real.exp (-z) = 1 := by
  rw [← Real.Gamma_two, Real.Gamma_eq_integral (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun z _ => ?_)
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- The density of the pair is integrable. -/
theorem integrable_pair : Integrable pair := by
  rw [Measure.volume_eq_prod, integrable_prod_iff measurable_pair.aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun z => ?_
    have : (fun y => pair (z, y)) = (Ioo (-z) z).indicator (fun _ => Real.exp (-z) / 2) := by
      funext y
      simp only [pair, indicator_apply, mem_Ioo, abs_lt]
    rw [this]
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  · have : (fun z => ∫ y, ‖pair (z, y)‖) = (Ioi 0).indicator (fun z => z * Real.exp (-z)) := by
      funext z
      have h : (fun y => ‖pair (z, y)‖) = fun y => pair (z, y) := by
        funext y
        exact Real.norm_of_nonneg (pair_nonneg _)
      rw [h, ← lineDensity_zero, lineDensity_pair_zero, indicator_apply]
      rfl
    rw [this]
    exact integrableOn_mul_exp_neg.integrable_indicator measurableSet_Ioi

/-- The density of the pair has total mass `∫₀^∞ z e^{-z} dz = 1`. -/
theorem integral_pair : ∫ x, pair x = 1 := by
  rw [Measure.volume_eq_prod,
    integral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrable_pair)]
  have : (fun z => ∫ y, pair (z, y)) = (Ioi 0).indicator (fun z => z * Real.exp (-z)) := by
    funext z
    rw [← lineDensity_zero, lineDensity_pair_zero, indicator_apply]
    rfl
  rw [this, integral_indicator measurableSet_Ioi, integral_mul_exp_neg]

/-- The density of `Z_0` is `dens0`. -/
lemma lineDensity_pair_zero_eq : lineDensity pair 0 = dens0 := funext lineDensity_pair_zero

/-- The density of `Z_t` is `densT t` for `0 < t < 1`. -/
lemma lineDensity_pair_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : lineDensity pair t = densT t :=
  funext (lineDensity_pair ht0.ne' (by rwa [abs_of_pos ht0]))

/-- `Z_{-t}` and `Z_t` have the same law: exchange `E₁` and `E₂`. -/
lemma lineDensity_pair_neg_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    lineDensity pair (-t) = densT t := by
  funext z
  rw [lineDensity_pair (neg_ne_zero.2 ht0.ne') (by rwa [abs_neg, abs_of_pos ht0]), densT,
    ← sub_eq_add_neg, sub_neg_eq_add]
  split_ifs
  · rw [div_eq_div_iff (by simpa using ht0.ne') (by simpa using ht0.ne')]
    ring
  · rfl

/-- For `2 < q < ∞` there is `0 < t < 1` with `N_q(Z_t) < N_q(Z_0)` and
`N_q(Z_{-t}) < N_q(Z_0)`. -/
theorem exists_entropyPow_lt {q : ℝ} (hq : 2 < q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      entropyPow q (lineDensity pair t) < entropyPow q (lineDensity pair 0) ∧
      entropyPow q (lineDensity pair (-t)) < entropyPow q (lineDensity pair 0) := by
  obtain ⟨t, ht0, ht1, hgap⟩ := exists_rat_rpow_gap hq
  have key := entropyPow_densT_lt (by linarith) ht0 ht1 hgap
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · rwa [lineDensity_pair_eq ht0 ht1, lineDensity_pair_zero_eq]
  · rwa [lineDensity_pair_neg_eq ht0 ht1, lineDensity_pair_zero_eq]

/-- **The triangle inequality fails without symmetry** for every `2 < q < ∞`:
`t ↦ N_q(Z_t)` is not convex. -/
theorem not_convexOn_entropyPow {q : ℝ} (hq : 2 < q) :
    ¬ ConvexOn ℝ univ (fun t => entropyPow q (lineDensity pair t)) := by
  intro h
  obtain ⟨t, -, -, h1, h2⟩ := exists_entropyPow_lt hq
  have := h.2 (mem_univ t) (mem_univ (-t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring] at this
  linarith

/-- **The triangle inequality fails without symmetry** at `q = ∞`. -/
theorem not_convexOn_entropyPowTop :
    ¬ ConvexOn ℝ univ (fun t => entropyPowTop (lineDensity pair t)) := by
  intro h
  have key := entropyPowTop_densT_lt
  have := h.2 (mem_univ (1 / 2)) (mem_univ (-(1 / 2))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * -(1 / 2) = 0 by ring,
    lineDensity_pair_eq (t := 1 / 2) (by norm_num) (by norm_num),
    lineDensity_pair_neg_eq (t := 1 / 2) (by norm_num) (by norm_num),
    lineDensity_pair_zero_eq] at this
  linarith

end Exponential

end BNT
