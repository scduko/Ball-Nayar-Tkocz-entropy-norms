/-
# The examples of Section 9 in the paper's form

`BNT/Examples/Triangle.lean` and `BNT/Examples/Exponential.lean` state the examples of Section 9.2
as failures of convexity along the line `t ↦ Z + tY`. Here they are restated as the
paper prints them, as statements about the triangle deficit. If `(Z, Y)` has density `F` and
`p_t` is the density of `Z + tY`, then `(Z + sY) + (Z + tY) = 2 (Z + mY)`, `m = (s + t)/2`, has
density `z ↦ p_m(z/2)/2` (`map_add_lines_withDensity`).

* `Triangle.entropyPow_add_eq`, `Triangle.stdDev_add_gt`: for the uniform law on the triangle and
  distinct `s, t ∈ (0, 1)`, the triangle deficit at `(1, s)`, `(1, t)` vanishes for `N_q` and is
  positive for the standard deviation.
* `Exponential.exists_entropyPow_add_lt`, `Exponential.exists_entropyPowTop_add_lt`: for the
  exponential pair the triangle inequality fails for every `2 < q ≤ ∞`.
-/
import BNT.Examples.Triangle
import BNT.Examples.Exponential
import BNT.BestConst.Bridge

open MeasureTheory Real Set

namespace BNT

/-- If `(Z, Y)` has an integrable density `F ≥ 0`, then `Z + tY` has density `lineDensity F t`.
No symmetry or log-concavity is needed: by Fubini's theorem the sections
`y ↦ F (z - t y, y)` are integrable for almost every `z`. -/
theorem map_line_withDensity_of_integrable {F : ℝ × ℝ → ℝ} (hFm : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hFi : Integrable F) (t : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map (fun x : ℝ × ℝ => x.1 + t * x.2) =
      volume.withDensity fun z => ENNReal.ofReal (lineDensity F t z) := by
  have hm : Measurable fun x : ℝ × ℝ => x.1 + t * x.2 :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have hmap : (volume.withDensity fun x => ENNReal.ofReal (F x)).map
        (fun x : ℝ × ℝ => x.1 + t * x.2) =
      volume.withDensity fun z => ∫⁻ y, ENNReal.ofReal (F (z - t * y, y)) :=
    map_line_withDensity hFm.ennreal_ofReal t
  have hsec : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (F (p.1 - t * p.2, p.2)) :=
    (hFm.comp ((measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk
      measurable_snd)).ennreal_ofReal
  have hmeas : Measurable fun z => ∫⁻ y, ENNReal.ofReal (F (z - t * y, y)) :=
    hsec.lintegral_prod_right'
  have hfin : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (F (z - t * y, y)) ≠ ⊤ := by
    have h1 : ∫⁻ z, ∫⁻ y, ENNReal.ofReal (F (z - t * y, y)) =
        (volume.withDensity fun z => ∫⁻ y, ENNReal.ofReal (F (z - t * y, y))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, ← hmap, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hFi.lintegral_lt_top.ne
  rw [hmap]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_lt_top hmeas hfin] with z hz
  have hsm : Measurable fun y => F (z - t * y, y) :=
    hFm.comp ((measurable_const.sub (measurable_const.mul measurable_id)).prodMk measurable_id)
  have hint : Integrable fun y => F (z - t * y, y) :=
    (lintegral_ofReal_ne_top_iff_integrable hsm.aestronglyMeasurable
      (ae_of_all _ fun y => hF0 _)).1 hz.ne
  rw [lineDensity, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => hF0 _)]

/-- If `(Z, Y)` has density `F`, then `(Z + sY) + (Z + tY)` has density `z ↦ p_m(z/2)/2`, where
`m = (s + t)/2` and `p_m` is the density of `Z + mY`. -/
theorem map_add_lines_withDensity {F : ℝ × ℝ → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hFi : Integrable F) (s t : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map
        (fun x : ℝ × ℝ => (x.1 + s * x.2) + (x.1 + t * x.2)) =
      volume.withDensity fun z =>
        ENNReal.ofReal ((1 / 2 : ℝ) * lineDensity F ((s + t) / 2) ((1 / 2) * z)) := by
  have hm : Measurable fun x : ℝ × ℝ => x.1 + (s + t) / 2 * x.2 :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  have e : (fun x : ℝ × ℝ => (x.1 + s * x.2) + (x.1 + t * x.2)) =
      (fun z : ℝ => 2 * z) ∘ fun x : ℝ × ℝ => x.1 + (s + t) / 2 * x.2 := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [e, ← Measure.map_map (measurable_const_mul 2) hm,
    map_line_withDensity_of_integrable hFm hF0 hFi,
    HigherDim.map_mul_left_withDensity (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp only [abs_of_pos (two_pos : (0 : ℝ) < 2), one_div]

namespace Triangle

/-! ### The triangle -/

/-- A function given piecewise on `[0, t]` and `(t, 1]`, vanishing elsewhere, is integrable. -/
lemma integrable_piecewise {t : ℝ} {a b : ℝ → ℝ} (ha : ContinuousOn a (Icc 0 t))
    (hb : ContinuousOn b (Icc t 1)) :
    Integrable fun z => if z ∈ Icc (0 : ℝ) t then a z else if z ∈ Ioc t 1 then b z else 0 := by
  have hfun : (fun z => if z ∈ Icc (0 : ℝ) t then a z else if z ∈ Ioc t 1 then b z else 0) =
      fun z => (Icc (0 : ℝ) t).indicator a z + (Ioc t 1).indicator b z := by
    funext z
    by_cases h1 : z ∈ Icc (0 : ℝ) t
    · have h2 : z ∉ Ioc t 1 := fun h => absurd h1.2 (not_le.2 h.1)
      rw [ite_eq_left h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · by_cases h2 : z ∈ Ioc t 1
      · rw [ite_eq_right h1, ite_eq_left h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, zero_add]
  have ia : IntegrableOn a (Icc 0 t) := ha.integrableOn_Icc
  have ib : IntegrableOn b (Ioc t 1) := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hfun]
  exact (ia.integrable_indicator measurableSet_Icc).add (ib.integrable_indicator measurableSet_Ioc)

/-- For `0 < t < 1`, continuous `f` and `f 0 = 0`, the function `f (p_t)` is integrable. -/
lemma integrable_comp_lineDensity {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0) :
    Integrable fun z => f (lineDensity (uniformDensity body) t z) := by
  have hfun : (fun z => f (lineDensity (uniformDensity body) t z)) = fun z =>
      if z ∈ Icc (0 : ℝ) t then f (2 * (z / t))
      else if z ∈ Ioc t 1 then f (2 * (1 / (1 - t) - z / (1 - t))) else 0 := by
    funext z
    rw [lineDensity_eq ht]
    split_ifs
    · congr 1; ring
    · congr 1; ring
    · exact hf0
  rw [hfun]
  exact integrable_piecewise (by fun_prop) (by fun_prop)

/-- The density of `Z + tY` is nonnegative. -/
lemma lineDensity_nonneg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    0 ≤ lineDensity (uniformDensity body) t z := by
  rw [lineDensity_eq ht]
  split_ifs with h1 h2
  · exact div_nonneg (mul_nonneg zero_le_two h1.1) ht.1.le
  · exact div_nonneg (mul_nonneg zero_le_two (by linarith [h2.2])) (by linarith [ht.2])
  · exact le_rfl

/-- The density of `Z + tY` has total mass `1`. -/
lemma integral_lineDensity {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ z, lineDensity (uniformDensity body) t z = 1 := by
  have h := integral_comp_lineDensity ht (f := fun x => x) continuous_id rfl
  rw [h, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Homogeneity for the triangle: `N_q(2 Z_t) = 2 N_q(Z_t)`. -/
lemma entropyPow_scale_half {q : ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    entropyPow q (fun z => (1 / 2 : ℝ) * lineDensity (uniformDensity body) t ((1 / 2) * z)) =
      2 * entropyPow q (lineDensity (uniformDensity body) t) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hi : Integrable (lineDensity (uniformDensity body) t) :=
      integrable_comp_lineDensity ht (f := fun x => x) continuous_id rfl
    have he : Integrable fun z => Real.negMulLog (lineDensity (uniformDensity body) t z) :=
      integrable_comp_lineDensity ht Real.continuous_negMulLog Real.negMulLog_zero
    rw [entropyPow_scale_one hi he (integral_lineDensity ht) (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  · rw [entropyPow_scale_of_ne_one hq1 (lineDensity_nonneg ht) (by norm_num : (0 : ℝ) < 1 / 2)]
    ring

/-- **The triangle** (Section 9.2): for `s, t ∈ (0, 1)` the triangle deficit of `N_q` at
`(1, s)`, `(1, t)` vanishes, `N_q(Z_s) + N_q(Z_t) = N_q(Z_s + Z_t)`. -/
theorem entropyPow_add_eq {q : ℝ} (hq : 0 < q) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    entropyPow q (lineDensity (uniformDensity body) s) +
        entropyPow q (lineDensity (uniformDensity body) t) =
      entropyPow q (fun z =>
        (1 / 2 : ℝ) * lineDensity (uniformDensity body) ((s + t) / 2) ((1 / 2) * z)) := by
  have hm : (s + t) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  rw [entropyPow_scale_half hm, entropyPow_lineDensity hq hs, entropyPow_lineDensity hq ht,
    entropyPow_lineDensity hq hm]
  ring

/-- **The triangle** (Section 9.2): for distinct `s, t ∈ (0, 1)` the triangle deficit of the
standard deviation at `(1, s)`, `(1, t)` is positive, `σ(Z_s + Z_t) < σ(Z_s) + σ(Z_t)`. -/
theorem stdDev_add_gt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hst : s ≠ t) :
    stdDev (fun z =>
        (1 / 2 : ℝ) * lineDensity (uniformDensity body) ((s + t) / 2) ((1 / 2) * z)) <
      stdDev (lineDensity (uniformDensity body) s) +
        stdDev (lineDensity (uniformDensity body) t) := by
  have hm : (s + t) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  rw [DefMain.stdDev_scale _ (by norm_num : (0 : ℝ) < 1 / 2), stdDev_lineDensity hs,
    stdDev_lineDensity ht, stdDev_lineDensity hm]
  have hvs : 0 < (1 - s + s ^ 2) / 18 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hvt : 0 < (1 - t + t ^ 2) / 18 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hvm : 0 < (1 - (s + t) / 2 + ((s + t) / 2) ^ 2) / 18 := by
    nlinarith [sq_nonneg ((s + t) / 2 - 1 / 2)]
  have hA2 := Real.sq_sqrt hvs.le
  have hB2 := Real.sq_sqrt hvt.le
  have hC2 := Real.sq_sqrt hvm.le
  have hA0 := Real.sqrt_pos.2 hvs
  have hB0 := Real.sqrt_pos.2 hvt
  have hC0 := Real.sqrt_pos.2 hvm
  set A := √((1 - s + s ^ 2) / 18)
  set B := √((1 - t + t ^ 2) / 18)
  set C := √((1 - (s + t) / 2 + ((s + t) / 2) ^ 2) / 18)
  have hst2 : 0 < (s - t) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hst)))
  have hD : 0 < 2 - s - t + 2 * s * t := by
    nlinarith [hs.1, hs.2, ht.1, ht.2, mul_pos hs.1 ht.1]
  -- the strict Cauchy–Schwarz inequality for `(s - 1/2, √3/2)` and `(t - 1/2, √3/2)`
  have hAB : (2 - s - t + 2 * s * t) / 36 < A * B := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_pos hA0 hB0).le ?_
    have key : (1 - s + s ^ 2) / 18 * ((1 - t + t ^ 2) / 18) -
        ((2 - s - t + 2 * s * t) / 36) ^ 2 = 3 * (s - t) ^ 2 / 1296 := by ring
    rw [mul_pow, hA2, hB2]
    linarith
  refine lt_of_pow_lt_pow_left₀ 2 (add_pos hA0 hB0).le ?_
  have key : (C / (1 / 2)) ^ 2 = A ^ 2 + B ^ 2 + 2 * ((2 - s - t + 2 * s * t) / 36) := by
    rw [div_pow, hC2, hA2, hB2]
    ring
  rw [key]
  nlinarith

end Triangle

namespace Exponential

/-- **The triangle inequality fails** (Section 9.2) for the exponential pair and `2 < q < ∞`:
there is `0 < t < 1` with `N_q(Z_t) + N_q(Z_{-t}) < N_q(Z_t + Z_{-t})`, where
`Z_t + Z_{-t} = 2 Z_0`. -/
theorem exists_entropyPow_add_lt {q : ℝ} (hq : 2 < q) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    entropyPow q (lineDensity pair t) + entropyPow q (lineDensity pair (-t)) <
      entropyPow q (fun z => (1 / 2 : ℝ) * lineDensity pair 0 ((1 / 2) * z)) := by
  obtain ⟨t, ht0, ht1, h1, h2⟩ := exists_entropyPow_lt hq
  refine ⟨t, ht0, ht1, ?_⟩
  have hnn : ∀ z, 0 ≤ lineDensity pair 0 z := fun z => by
    rw [lineDensity_pair_zero]
    split_ifs with h
    · exact mul_nonneg h.le (Real.exp_pos _).le
    · exact le_rfl
  have hsc := entropyPow_scale_of_ne_one (q := q) (by linarith) hnn
    (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [hsc]
  have e : entropyPow q (lineDensity pair 0) / (1 / 2) =
      2 * entropyPow q (lineDensity pair 0) := by ring
  rw [e]
  linarith

/-- Homogeneity at `q = ∞`: `N_∞(2 Z) = 2 N_∞(Z)`. -/
lemma entropyPowTop_scale_half {p : ℝ → ℝ} (hp : Measurable p) :
    entropyPowTop (fun z => (1 / 2 : ℝ) * p ((1 / 2) * z)) = 2 * entropyPowTop p := by
  have h := HigherDim.eLpNorm_top_scale hp (two_ne_zero : (2 : ℝ) ≠ 0)
  have e : (fun z => (1 / 2 : ℝ) * p ((1 / 2) * z)) = fun s => |(2 : ℝ)|⁻¹ * p (2⁻¹ * s) := by
    funext z
    rw [abs_of_pos two_pos, one_div]
  unfold entropyPowTop
  rw [e, h, ENNReal.toReal_mul, mul_inv, toReal_eNorm]
  simp

/-- **The triangle inequality fails** (Section 9.2) for the exponential pair at `q = ∞`. -/
theorem exists_entropyPowTop_add_lt : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    entropyPowTop (lineDensity pair t) + entropyPowTop (lineDensity pair (-t)) <
      entropyPowTop (fun z => (1 / 2 : ℝ) * lineDensity pair 0 ((1 / 2) * z)) := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  rw [lineDensity_pair_zero_eq, entropyPowTop_scale_half measurable_dens0,
    lineDensity_pair_eq (t := 1 / 2) (by norm_num) (by norm_num),
    lineDensity_pair_neg_eq (t := 1 / 2) (by norm_num) (by norm_num)]
  linarith [entropyPowTop_densT_lt]

end Exponential

end BNT
