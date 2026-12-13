/-
# The densities of the exponential example and their Rényi norms (Section 9.2)

Let `p₀(z) = z e^{-z}` and `p_t(z) = (e^{-z/(1+t)} - e^{-z/(1-t)}) / (2t)` on `z > 0` be the
densities of `Z_0 = E₁ + E₂` and `Z_t = (1+t) E₁ + (1-t) E₂`, `0 < t < 1`.

* For `q > 1` the tangent inequality `p_t^q ≥ (1-q) p₀^q + q p₀^{q-1} p_t` and the Gamma integrals
  `∫ p₀^q = Γ(q+1) q^{-(q+1)}`, `∫ p₀^{q-1} p_t = Γ(q) (ψ(1+t) - ψ(1-t)) / (2t)` with
  `ψ(s) = (s / ((q-1)s+1))^q` reduce `∫ p₀^q < ∫ p_t^q` to the one-variable inequality
  `2t q^{-q} < ψ(1+t) - ψ(1-t)` of `BNT.Exponential.rat_rpow_gap`.
* At `q = ∞`: `‖p₀‖_∞ = e^{-1} < e^{-2/3} - e^{-2} = p_{1/2}(1) ≤ ‖p_{1/2}‖_∞`.
-/
import BNT.Deficit.Defs
import BNT.Examples.Exponential.Calculus

open MeasureTheory Real Set

namespace BNT

namespace Exponential

/-- The density `z e^{-z}` on `(0, ∞)` of `Z_0 = E₁ + E₂`. -/
noncomputable def dens0 (z : ℝ) : ℝ := if 0 < z then z * Real.exp (-z) else 0

/-- The density `(e^{-z/(1+t)} - e^{-z/(1-t)}) / (2t)` on `(0, ∞)` of
`Z_t = (1+t) E₁ + (1-t) E₂`. -/
noncomputable def densT (t z : ℝ) : ℝ :=
  if 0 < z then (Real.exp (-z / (1 + t)) - Real.exp (-z / (1 - t))) / (2 * t) else 0

lemma dens0_nonneg (z : ℝ) : 0 ≤ dens0 z := by
  unfold dens0
  split_ifs with h
  · exact mul_nonneg h.le (Real.exp_pos _).le
  · exact le_rfl

lemma measurable_dens0 : Measurable dens0 := by
  unfold dens0
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma measurable_densT (t : ℝ) : Measurable (densT t) := by
  unfold densT
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `z e^{-z} ≤ e^{-1}`. -/
lemma dens0_le (z : ℝ) : dens0 z ≤ Real.exp (-1) := by
  unfold dens0
  split_ifs with h
  · have h1 := Real.add_one_le_exp (z - 1)
    have h2 : Real.exp (z - 1) * Real.exp (-z) = Real.exp (-1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

lemma continuousAt_dens0 {z : ℝ} (hz : 0 < z) : ContinuousAt dens0 z := by
  have h : ContinuousAt (fun z : ℝ => z * Real.exp (-z)) z := by fun_prop
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact (ite_eq_left hy).symm

lemma continuousAt_densT (t : ℝ) {z : ℝ} (hz : 0 < z) : ContinuousAt (densT t) z := by
  have h : ContinuousAt
      (fun z : ℝ => (Real.exp (-z / (1 + t)) - Real.exp (-z / (1 - t))) / (2 * t)) z := by
    fun_prop
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hz] with y hy
  exact (ite_eq_left hy).symm

section

variable {t : ℝ}

lemma densT_nonneg (ht0 : 0 < t) (ht1 : t < 1) (z : ℝ) : 0 ≤ densT t z := by
  unfold densT
  split_ifs with h
  · refine div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (by linarith)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left h.le (by linarith) (by linarith)
  · exact le_rfl

lemma densT_le (ht0 : 0 < t) (z : ℝ) :
    densT t z ≤ Real.exp (-z / (1 + t)) / (2 * t) := by
  unfold densT
  split_ifs with h
  · exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-z / (1 - t))]) (by linarith)
  · positivity

lemma densT_le_const (ht0 : 0 < t) (z : ℝ) : densT t z ≤ 1 / (2 * t) := by
  unfold densT
  split_ifs with h
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h1 : Real.exp (-z / (1 + t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    linarith [Real.exp_pos (-z / (1 - t))]
  · positivity

end

/-! ### Gamma integrals -/

lemma integrableOn_gammaKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun z : ℝ => z ^ (a - 1) * Real.exp (-(r * z))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)).ne'

lemma dens0_rpow {q : ℝ} (hq : 0 < q) :
    (fun z => dens0 z ^ q) =
      (Ioi 0).indicator (fun z => z ^ (q + 1 - 1) * Real.exp (-(q * z))) := by
  funext z
  rw [indicator_apply, dens0]
  by_cases hz : 0 < z
  · rw [ite_eq_left hz, ite_eq_left (mem_Ioi.2 hz), Real.mul_rpow hz.le (Real.exp_pos _).le,
      ← Real.exp_mul, add_sub_cancel_right]
    congr 2
    ring
  · rw [ite_eq_right hz, ite_eq_right (by simpa using hz), Real.zero_rpow hq.ne']

/-- `∫ p₀^q = Γ(q+1) q^{-(q+1)}`. -/
lemma integral_dens0_rpow {q : ℝ} (hq : 0 < q) :
    ∫ z, dens0 z ^ q = (1 / q) ^ (q + 1) * Real.Gamma (q + 1) := by
  rw [dens0_rpow hq, integral_indicator measurableSet_Ioi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hq]

lemma integrable_dens0_rpow {q : ℝ} (hq : 0 < q) : Integrable (fun z => dens0 z ^ q) := by
  rw [dens0_rpow hq]
  exact (integrableOn_gammaKernel (by linarith) hq).integrable_indicator measurableSet_Ioi

section

variable {q t : ℝ}

lemma dens0_rpow_mul_densT (q t : ℝ) :
    (fun z => dens0 z ^ (q - 1) * densT t z) = (Ioi 0).indicator (fun z =>
      (z ^ (q - 1) * Real.exp (-((q - 1 + 1 / (1 + t)) * z)) -
        z ^ (q - 1) * Real.exp (-((q - 1 + 1 / (1 - t)) * z))) / (2 * t)) := by
  funext z
  rw [indicator_apply, dens0, densT]
  by_cases hz : 0 < z
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left (mem_Ioi.2 hz),
      Real.mul_rpow hz.le (Real.exp_pos _).le, ← Real.exp_mul]
    have e1 : Real.exp (-((q - 1 + 1 / (1 + t)) * z)) =
        Real.exp (-z * (q - 1)) * Real.exp (-z / (1 + t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (-((q - 1 + 1 / (1 - t)) * z)) =
        Real.exp (-z * (q - 1)) * Real.exp (-z / (1 - t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e1, e2]
    ring
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right (by simpa using hz), mul_zero]

lemma rate_pos (hq : 1 < q) {s : ℝ} (hs : 0 < s) : 0 < q - 1 + 1 / s := by
  have : 0 < 1 / s := by positivity
  linarith

/-- `∫ p₀^{q-1} p_t = Γ(q) (ψ(1+t) - ψ(1-t)) / (2t)` with `ψ(s) = (s / ((q-1)s+1))^q`. -/
lemma integral_dens0_rpow_mul_densT (hq : 1 < q) (ht0 : 0 < t) (ht1 : t < 1) :
    ∫ z, dens0 z ^ (q - 1) * densT t z =
      (rat q (1 + t) ^ q - rat q (1 - t) ^ q) * Real.Gamma q / (2 * t) := by
  have hq0 : 0 < q := by linarith
  have ha : 0 < q - 1 + 1 / (1 + t) := rate_pos hq (by linarith)
  have hb : 0 < q - 1 + 1 / (1 - t) := rate_pos hq (by linarith)
  rw [dens0_rpow_mul_densT, integral_indicator measurableSet_Ioi, integral_div,
    integral_sub (integrableOn_gammaKernel hq0 ha) (integrableOn_gammaKernel hq0 hb),
    Real.integral_rpow_mul_exp_neg_mul_Ioi hq0 ha, Real.integral_rpow_mul_exp_neg_mul_Ioi hq0 hb]
  have e1 : 1 / (q - 1 + 1 / (1 + t)) = rat q (1 + t) := by
    have : (1 + t) ≠ 0 := by linarith
    rw [rat]
    field_simp
  have e2 : 1 / (q - 1 + 1 / (1 - t)) = rat q (1 - t) := by
    have : (1 - t) ≠ 0 := by linarith
    rw [rat]
    field_simp
  rw [e1, e2]
  ring

lemma integrable_dens0_rpow_mul_densT (hq : 1 < q) (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (fun z => dens0 z ^ (q - 1) * densT t z) := by
  have hq0 : 0 < q := by linarith
  have ha : 0 < q - 1 + 1 / (1 + t) := rate_pos hq (by linarith)
  have hb : 0 < q - 1 + 1 / (1 - t) := rate_pos hq (by linarith)
  rw [dens0_rpow_mul_densT]
  exact IntegrableOn.integrable_indicator ((Integrable.sub (integrableOn_gammaKernel hq0 ha)
    (integrableOn_gammaKernel hq0 hb)).div_const _) measurableSet_Ioi

lemma integrable_densT_rpow (hq : 0 < q) (ht0 : 0 < t) (ht1 : t < 1) :
    Integrable (fun z => densT t z ^ q) := by
  have hg : Integrable ((Ioi (0 : ℝ)).indicator
      (fun z => (1 / (2 * t)) ^ q * Real.exp (-(q / (1 + t)) * z))) :=
    IntegrableOn.integrable_indicator (Integrable.const_mul
      (exp_neg_integrableOn_Ioi 0 (div_pos hq (by linarith))) _) measurableSet_Ioi
  refine hg.mono' ((measurable_densT t).pow_const q).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (densT_nonneg ht0 ht1 z) q), indicator_apply]
  by_cases hz : 0 < z
  · rw [ite_eq_left (mem_Ioi.2 hz)]
    calc densT t z ^ q ≤ (Real.exp (-z / (1 + t)) / (2 * t)) ^ q :=
          Real.rpow_le_rpow (densT_nonneg ht0 ht1 z) (densT_le ht0 z) hq.le
      _ = (1 / (2 * t)) ^ q * Real.exp (-(q / (1 + t)) * z) := by
          rw [div_eq_mul_one_div, Real.mul_rpow (Real.exp_pos _).le (by positivity),
            ← Real.exp_mul, mul_comm]
          congr 2
          ring
  · rw [ite_eq_right (by simpa using hz), densT, ite_eq_right hz, Real.zero_rpow hq.ne']

/-- The tangent inequality for `x ↦ x^q` at `a`, in the form
`(1-q) a^q + q a^{q-1} b ≤ b^q`. -/
lemma tangent_rpow {a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - q) * a ^ q + q * (a ^ (q - 1) * b) ≤ b ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hconj : (q / (q - 1)).HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have h := Real.young_inequality_of_nonneg (Real.rpow_nonneg ha (q - 1)) hb hconj
  rw [← Real.rpow_mul ha, show (q - 1) * (q / (q - 1)) = q by field_simp] at h
  have h' : q * (a ^ (q - 1) * b) ≤ (q - 1) * a ^ q + b ^ q := by
    have := mul_le_mul_of_nonneg_left h hq0.le
    convert this using 1
    field_simp
  linarith

/-- If `2t q^{-q} < ψ(1+t) - ψ(1-t)` then `∫ p₀^q < ∫ p_t^q`. -/
theorem integral_dens0_rpow_lt (hq : 1 < q) (ht0 : 0 < t) (ht1 : t < 1)
    (hgap : 2 * t * (1 / q) ^ q < rat q (1 + t) ^ q - rat q (1 - t) ^ q) :
    ∫ z, dens0 z ^ q < ∫ z, densT t z ^ q := by
  have hq0 : 0 < q := by linarith
  have hΓ := Real.Gamma_pos_of_pos hq0
  have hIJ : ∫ z, dens0 z ^ q < ∫ z, dens0 z ^ (q - 1) * densT t z := by
    rw [integral_dens0_rpow hq0, integral_dens0_rpow_mul_densT hq ht0 ht1,
      Real.Gamma_add_one hq0.ne', Real.rpow_add_one (by positivity), lt_div_iff₀ (by positivity)]
    have e : (1 / q) ^ q * (1 / q) * (q * Real.Gamma q) * (2 * t) =
        2 * t * (1 / q) ^ q * Real.Gamma q := by
      field_simp
    rw [e]
    exact mul_lt_mul_of_pos_right hgap hΓ
  have hle : (1 - q) * (∫ z, dens0 z ^ q) + q * (∫ z, dens0 z ^ (q - 1) * densT t z) ≤
      ∫ z, densT t z ^ q := by
    have i1 := (integrable_dens0_rpow hq0).const_mul (1 - q)
    have i2 := (integrable_dens0_rpow_mul_densT hq ht0 ht1).const_mul q
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    exact integral_mono (i1.add i2) (integrable_densT_rpow hq0 ht0 ht1)
      (fun z => tangent_rpow hq (dens0_nonneg z) (densT_nonneg ht0 ht1 z))
  nlinarith [mul_pos hq0 (sub_pos.2 hIJ)]

/-- If `2t q^{-q} < ψ(1+t) - ψ(1-t)` then `N_q(p_t) < N_q(p₀)`. -/
theorem entropyPow_densT_lt (hq : 1 < q) (ht0 : 0 < t) (ht1 : t < 1)
    (hgap : 2 * t * (1 / q) ^ q < rat q (1 + t) ^ q - rat q (1 - t) ^ q) :
    entropyPow q (densT t) < entropyPow q dens0 := by
  have hq0 : 0 < q := by linarith
  have hpos : 0 < ∫ z, dens0 z ^ q := by
    rw [integral_dens0_rpow hq0]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  rw [entropyPow, entropyPow, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  exact Real.rpow_lt_rpow_of_neg hpos (integral_dens0_rpow_lt hq ht0 ht1 hgap)
    (inv_lt_zero.2 (by linarith))

end

/-! ### The endpoint `q = ∞` -/

/-- If `f` is continuous at `x` and `c < f x`, then `c` is at most the essential supremum of
`|f|`. -/
lemma le_toReal_eLpNorm_top {f : ℝ → ℝ} {x c : ℝ} (hm : AEStronglyMeasurable f volume)
    (hf : ContinuousAt f x) (hc : c < f x) (hfin : eLpNorm f ⊤ volume ≠ ⊤) :
    c ≤ (eLpNorm f ⊤ volume).toReal := by
  by_contra hlt
  rw [not_le] at hlt
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), f y ≤ (eLpNorm f ⊤ volume).toReal := by
    rw [eLpNorm_exponent_top hm] at hfin ⊢
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with y hy
    have := ENNReal.toReal_mono hfin hy
    rw [toReal_eNorm] at this
    exact (le_abs_self _).trans this
  have hnhds : {y | c < f y} ∈ nhds x := hf.eventually (lt_mem_nhds hc)
  have hpos : 0 < volume {y | c < f y} := Measure.measure_pos_of_mem_nhds volume hnhds
  have hzero : volume {y | c < f y} = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
    simp only [mem_ofPred_eq, not_le] at hy ⊢
    exact hlt.trans hy
  exact hpos.ne' hzero

lemma eLpNorm_dens0_le : eLpNorm dens0 ⊤ volume ≤ ENNReal.ofReal (Real.exp (-1)) := by
  rw [eLpNorm_exponent_top measurable_dens0.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (dens0_nonneg z)]
  exact dens0_le z

lemma eLpNorm_densT_ne_top {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    eLpNorm (densT t) ⊤ volume ≠ ⊤ := by
  rw [eLpNorm_exponent_top (measurable_densT t).aestronglyMeasurable]
  refine (eLpNormEssSup_lt_top_of_ae_bound (C := 1 / (2 * t))
    (Filter.Eventually.of_forall fun z => ?_)).ne
  rw [Real.norm_of_nonneg (densT_nonneg ht0 ht1 z)]
  exact densT_le_const ht0 z

/-- The numerical inequality `e^{-1} + e^{-2} < e^{-2/3}`, i.e. `p₀(1) < p_{1/2}(1)`. -/
lemma exp_neg_one_add_lt : Real.exp (-1) + Real.exp (-2) < Real.exp (-(2 / 3)) := by
  have hE1 := Real.exp_one_gt_d9
  have hE2 := Real.exp_one_lt_d9
  have hE0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← h2, ← Real.exp_nat_mul]
    norm_num
  have hx : Real.exp (2 / 3) < 1.98 := by
    by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    nlinarith
  have a1 : Real.exp (-1) < 0.36792 := by
    rw [Real.exp_neg, inv_lt_comm₀ hE0 (by norm_num)]
    exact lt_trans (by norm_num) hE1
  have a2 : Real.exp (-2) < 0.13537 := by
    rw [Real.exp_neg, h2, inv_lt_comm₀ (by positivity) (by norm_num)]
    have : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ hE1 (by norm_num) (by norm_num)
    exact lt_trans (by norm_num) this
  have a3 : 0.505 < Real.exp (-(2 / 3)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact lt_trans hx (by norm_num)
  linarith

/-- **Failure at `q = ∞`.** `N_∞(p_{1/2}) < N_∞(p₀)`: the maximum of `p_{1/2}` exceeds that of
`p₀`. -/
theorem entropyPowTop_densT_lt : entropyPowTop (densT (1 / 2)) < entropyPowTop dens0 := by
  have hfin0 : eLpNorm dens0 ⊤ volume ≠ ⊤ :=
    (eLpNorm_dens0_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hA0 : (eLpNorm dens0 ⊤ volume).toReal ≤ Real.exp (-1) :=
    ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le eLpNorm_dens0_le
  have hA0pos : 0 < (eLpNorm dens0 ⊤ volume).toReal := by
    have h1 : dens0 1 = Real.exp (-1) := by simp [dens0]
    have := le_toReal_eLpNorm_top measurable_dens0.aestronglyMeasurable
      (continuousAt_dens0 one_pos) (c := Real.exp (-1) / 2)
      (by rw [h1]; linarith [Real.exp_pos (-1)]) hfin0
    linarith [Real.exp_pos (-1)]
  have hval : densT (1 / 2) 1 = Real.exp (-(2 / 3)) - Real.exp (-2) := by
    rw [densT, ite_eq_left one_pos]
    norm_num
  have hAt : Real.exp (-1) < (eLpNorm (densT (1 / 2)) ⊤ volume).toReal := by
    have hnum := exp_neg_one_add_lt
    have := le_toReal_eLpNorm_top (measurable_densT _).aestronglyMeasurable
      (continuousAt_densT (1 / 2) one_pos) (c := (Real.exp (-1) + densT (1 / 2) 1) / 2)
      (by rw [hval]; linarith) (eLpNorm_densT_ne_top (by norm_num) (by norm_num))
    rw [hval] at this
    linarith
  rw [entropyPowTop, entropyPowTop]
  exact inv_strictAnti₀ hA0pos (hA0.trans_lt hAt)

end Exponential

end BNT
