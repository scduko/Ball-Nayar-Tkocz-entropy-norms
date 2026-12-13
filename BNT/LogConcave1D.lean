/-
# One-dimensional even log-concave densities

An even, integrable, log-concave function `p` on `ℝ` is maximal at `0` and has exponential
tails. Consequently all its Rényi and Shannon entropies are finite. (That `p` is nonincreasing on
`[0, ∞)` is `Approx.antitoneOn_of_isLogConcave_even` in `BNT/Approximation/LogConcaveAux.lean`.)
-/
import BNT.Prekopa

open MeasureTheory Real Set

namespace BNT

variable {p : ℝ → ℝ}

/-- `exp (-b |z|)` is integrable on `ℝ` for `b > 0`. -/
lemma integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℝ => Real.exp (-b * |z|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun z hz => ?_) measurableSet_Iic
    simp only [mem_Iic] at hz
    rw [abs_of_nonpos hz]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0).congr_fun (fun z hz => ?_)
      measurableSet_Ioi
    simp only [mem_Ioi] at hz
    rw [abs_of_pos hz]

/-- A global bound `|u log u| ≤ 2 √u + u²` for `u ≥ 0`. -/
lemma norm_negMulLog_le {u : ℝ} (hu : 0 ≤ u) :
    ‖Real.negMulLog u‖ ≤ 2 * u ^ (1 / 2 : ℝ) + u ^ (2 : ℝ) := by
  rw [Real.norm_eq_abs]
  rcases hu.eq_or_lt with rfl | hu0
  · simp
  have hs : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
  rcases le_or_gt u 1 with hu1 | hu1
  · have h := Real.abs_log_mul_self_rpow_lt u (1 / 2) hu0 hu1 (by norm_num)
    have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
      rw [← Real.rpow_add hu0]; norm_num
    have e : |Real.negMulLog u| = |Real.log u * u ^ (1 / 2 : ℝ)| * u ^ (1 / 2 : ℝ) := by
      rw [Real.negMulLog, abs_mul, abs_mul, abs_neg, abs_of_pos hu0, abs_of_pos hs, mul_assoc,
        hsq, mul_comm]
    rw [e]
    have : 0 ≤ u ^ (2 : ℝ) := Real.rpow_nonneg hu _
    have h' : |Real.log u * u ^ (1 / 2 : ℝ)| ≤ 2 := by
      have : (1 : ℝ) / (1 / 2) = 2 := by norm_num
      linarith
    calc |Real.log u * u ^ (1 / 2 : ℝ)| * u ^ (1 / 2 : ℝ) ≤ 2 * u ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h' hs.le
      _ ≤ 2 * u ^ (1 / 2 : ℝ) + u ^ (2 : ℝ) := le_add_of_nonneg_right this
  · have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1.le
    rw [Real.negMulLog, abs_of_nonpos (by nlinarith), Real.rpow_two]
    have := Real.log_le_self hu
    nlinarith

/-- An even log-concave function is maximal at the origin. -/
lemma IsLogConcave.le_zero_of_even (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z) (z : ℝ) :
    p z ≤ p 0 := by
  have h := hp.2 z (-z) (1 / 2) (by norm_num) (by norm_num)
  have e : (1 - 1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) = 0 := by
    simp only [smul_eq_mul]; ring
  rw [e, heven] at h
  have hz := hp.nonneg z
  calc p z = p z ^ (1 - 1 / 2 : ℝ) * p z ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' hz (by norm_num)]; norm_num
    _ ≤ p 0 := h

/-- Exponential tails of an even integrable log-concave function on `ℝ`. -/
lemma IsLogConcave.exists_exp_bound (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) : ∃ A c : ℝ, 0 < c ∧ ∀ z, p z ≤ A * Real.exp (-c * |z|) := by
  have hmax := hp.le_zero_of_even heven
  rcases (hp.nonneg 0).eq_or_lt with h0 | h0
  · refine ⟨0, 1, one_pos, fun z => ?_⟩
    rw [zero_mul, h0]
    exact hmax z
  -- some point where `p` has dropped by a factor `e`
  obtain ⟨z₁, hz₁, hpz₁⟩ : ∃ z₁ > 0, p z₁ ≤ p 0 / Real.exp 1 := by
    by_contra! h
    have hc : IntegrableOn (fun _ => p 0 / Real.exp 1) (Ioi (0 : ℝ)) := by
      refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (h z hz).le
    rw [integrableOn_const_iff, Real.volume_Ioi] at hc
    rcases hc with hc | hc
    · rw [eNorm_eq_zero] at hc
      exact (div_pos h0 (Real.exp_pos 1)).ne' hc
    · exact lt_irrefl _ hc
  -- the bound on `[0, ∞)`
  have key : ∀ z, 0 ≤ z → p z ≤ p 0 * Real.exp (1 - z / z₁) := by
    intro z hz
    rcases le_or_gt z z₁ with hzz | hzz
    · calc p z ≤ p 0 := hmax z
        _ = p 0 * 1 := (mul_one _).symm
        _ ≤ p 0 * Real.exp (1 - z / z₁) := by
          gcongr
          exact Real.one_le_exp (by rw [sub_nonneg, div_le_one hz₁]; exact hzz)
    rcases (hp.nonneg z).eq_or_lt with hpz | hpz
    · rw [← hpz]; positivity
    have hz0 : 0 < z := hz₁.trans hzz
    set θ := z₁ / z with hθ
    have hθ0 : 0 < θ := div_pos hz₁ hz0
    have hθ1 : θ ≤ 1 := (div_le_one hz0).2 hzz.le
    have h := hp.2 0 z θ hθ0.le hθ1
    have e1 : (1 - θ) • (0 : ℝ) + θ • z = z₁ := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, hθ, div_mul_cancel₀ _ hz0.ne']
    rw [e1] at h
    have hlhs : 0 < p 0 ^ (1 - θ) * p z ^ θ := by positivity
    have hlog := Real.log_le_log hlhs (h.trans hpz₁)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow h0, Real.log_rpow hpz,
      Real.log_div h0.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
    have h2 : Real.log (p z) - Real.log (p 0) ≤ -1 / θ := by
      rw [le_div_iff₀ hθ0]
      linarith
    have h3 : -1 / θ = -(z / z₁) := by
      rw [hθ]
      field_simp
    calc p z = Real.exp (Real.log (p z)) := (Real.exp_log hpz).symm
      _ ≤ Real.exp (Real.log (p 0) + (1 - z / z₁)) := by
          gcongr
          linarith
      _ = p 0 * Real.exp (1 - z / z₁) := by rw [Real.exp_add, Real.exp_log h0]
  refine ⟨Real.exp 1 * p 0, 1 / z₁, by positivity, fun z => ?_⟩
  have hpabs : p z = p |z| := by
    rcases abs_choice z with h | h <;> rw [h]
    exact (heven z).symm
  rw [hpabs]
  calc p |z| ≤ p 0 * Real.exp (1 - |z| / z₁) := key _ (abs_nonneg z)
    _ = Real.exp 1 * p 0 * Real.exp (-(1 / z₁) * |z|) := by
        rw [show 1 - |z| / z₁ = 1 + -(1 / z₁) * |z| by ring, Real.exp_add]
        ring

lemma IsLogConcave.integrable_rpow (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) {q : ℝ} (hq : 0 < q) : Integrable (fun z => p z ^ q) := by
  obtain ⟨A, c, hc, hA⟩ := hp.exists_exp_bound heven hint
  have hA0 : 0 ≤ A := by
    have := hA 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (hp.nonneg 0).trans this
  refine Integrable.mono' (g := fun z => A ^ q * Real.exp (-(c * q) * |z|)) ?_ ?_ ?_
  · exact (integrable_exp_neg_mul_abs (mul_pos hc hq)).const_mul _
  · exact (hp.measurable.pow_const q).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hp.nonneg z) q)]
    calc p z ^ q ≤ (A * Real.exp (-c * |z|)) ^ q :=
          Real.rpow_le_rpow (hp.nonneg z) (hA z) hq.le
      _ = A ^ q * Real.exp (-(c * q) * |z|) := by
          rw [Real.mul_rpow hA0 (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          ring

lemma IsLogConcave.integrable_negMulLog (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) : Integrable (fun z => Real.negMulLog (p z)) := by
  refine Integrable.mono' (g := fun z => 2 * p z ^ (1 / 2 : ℝ) + p z ^ (2 : ℝ)) ?_ ?_ ?_
  · exact ((hp.integrable_rpow heven hint (by norm_num)).const_mul 2).add
      (hp.integrable_rpow heven hint (by norm_num))
  · exact (Real.continuous_negMulLog.measurable.comp hp.measurable).aestronglyMeasurable
  · exact ae_of_all _ fun z => norm_negMulLog_le (hp.nonneg z)

end BNT
