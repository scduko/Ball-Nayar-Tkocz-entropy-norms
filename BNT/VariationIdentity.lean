/-
# Lemma 2.1: the second variation in terms of section quantities

Along the line `Z + tY`, the density `p_t` of `Z + tY` satisfies `∂_t p = -P₁'` and
`∂_t² p = P₂''` at `t = 0`, where `P_k(z) = ∫ y^k F(z,y) dy`. Integrating by parts, the
second-variation expression `secondVar1`, which equals `(I² / N_q) · N_q''` with `I = ∫ p^q`,
becomes `q · varGap = q I² (E_w[aB] - Var_w(m'))` (`BNT.secondVar1_eq`). Hence
`N_q'' = q N_q (E_w[aB] - Var_w(m'))`, which is (2.1); see `BNT/SecondVariation.lean`.
-/
import BNT.VarGap.Common

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace SectionData

variable {p P₁ P₂ : ℝ → ℝ}

/-- First-order term for `q ≠ 1`: `∫ q p^(q-1) (-P₁') = (1 - q) ∫ p^q m'`
(integration by parts against `p^q m`). -/
lemma integral_rpow_sub_one_mul_dP₁ (hS : SectionData p P₁ P₂) {q : ℝ} (hq : 0 < q) :
    ∫ z, q * p z ^ (q - 1) * -deriv P₁ z =
      (1 - q) * ∫ z, p z ^ q * deriv (condMean p P₁) z := by
  set g' : ℝ → ℝ := fun z =>
    p z ^ q * (q * (deriv p z / p z) * condMean p P₁ z + deriv (condMean p P₁) z) with hg'
  have hg : ∀ z, HasDerivAt (fun z => p z ^ q * condMean p P₁ z) (g' z) z := by
    intro z
    refine ((hS.hasDerivAt_rpow q z).mul (hS.hasDerivAt_condMean z)).congr_deriv ?_
    simp only [hg', hS.deriv_condMean z]
    ring
  have hm := hS.measurable_condMean
  have hdp : Measurable (deriv p) := measurable_deriv p
  have hp := hS.measurable_p
  have hdm : Measurable (deriv (condMean p P₁)) := measurable_deriv _
  have hint_g := hS.integrable_rpow_mul hq hS.polyBd_condMean hm
  have hint_g' : Integrable g' := hS.integrable_rpow_mul hq
    (((hS.polyBd_dp.const_mul q).mul hS.polyBd_condMean).add hS.polyBd_deriv_condMean)
    (by fun_prop)
  have hJ := hS.integrable_rpow_mul hq hS.polyBd_deriv_condMean hdm
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hg hint_g' hint_g
  have hpt : (fun z => q * p z ^ (q - 1) * -deriv P₁ z) =
      fun z => (1 - q) * (p z ^ q * deriv (condMean p P₁) z) - g' z := by
    funext z
    have hpz := (hS.pos z).ne'
    simp only [hg', hS.deriv_condMean z, Real.rpow_sub_one hpz, condMean]
    field_simp
    ring
  rw [hpt, integral_sub (hJ.const_mul _) hint_g', integral_const_mul, h0]
  ring

/-- Second-order term for `q ≠ 1`:
`∫ (q(q-1) p^(q-2) P₁'² + q p^(q-1) P₂'') = q (q-1) (∫ p^q m'² - ∫ p^q a B)`
(integration by parts against `p^(q-1) P₂'`). -/
lemma integral_rpow_second (hS : SectionData p P₁ P₂) {q : ℝ} (hq : 0 < q) :
    ∫ z, (q * (q - 1) * p z ^ (q - 2) * (-deriv P₁ z) ^ 2 +
        q * p z ^ (q - 1) * iteratedDeriv 2 P₂ z) =
      q * (q - 1) * ((∫ z, p z ^ q * deriv (condMean p P₁) z ^ 2) -
        ∫ z, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) := by
  set h' : ℝ → ℝ := fun z => p z ^ q *
    ((q - 1) * (deriv p z / p z) * (deriv P₂ z / p z) + deriv (deriv P₂) z / p z) with hh'
  have hh : ∀ z, HasDerivAt (fun z => p z ^ q * (deriv P₂ z / p z)) (h' z) z := by
    intro z
    refine ((hS.hasDerivAt_rpow q z).mul
      ((hasDerivAt_deriv_of_contDiff_two hS.contDiff_P₂ z).div (hS.hasDerivAt_p z)
        (hS.pos z).ne')).congr_deriv ?_
    have hpz := (hS.pos z).ne'
    simp only [hh', Pi.div_apply]
    field_simp
    ring
  have hp := hS.measurable_p
  have hdp : Measurable (deriv p) := measurable_deriv p
  have hdP₂ : Measurable (deriv P₂) := measurable_deriv P₂
  have hddP₂ : Measurable (deriv (deriv P₂)) := measurable_deriv _
  have hdm : Measurable (deriv (condMean p P₁)) := measurable_deriv _
  have ha := hS.measurable_logSlope
  have hB := hS.measurable_momSlope
  have hint_h := hS.integrable_rpow_mul hq hS.polyBd_dP₂ (by fun_prop)
  have hint_h' : Integrable h' := hS.integrable_rpow_mul hq
    (((hS.polyBd_dp.const_mul (q - 1)).mul hS.polyBd_dP₂).add hS.polyBd_ddP₂) (by fun_prop)
  have hK := hS.integrable_rpow_mul hq (hS.polyBd_deriv_condMean.pow 2) (by fun_prop)
  have hQ := hS.integrable_rpow_mul hq (hS.polyBd_logSlope.mul hS.polyBd_momSlope)
    (by fun_prop)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hh hint_h' hint_h
  have hpt : (fun z => q * (q - 1) * p z ^ (q - 2) * (-deriv P₁ z) ^ 2 +
        q * p z ^ (q - 1) * iteratedDeriv 2 P₂ z) =
      fun z => q * h' z + q * (q - 1) * (p z ^ q * deriv (condMean p P₁) z ^ 2 -
        p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) := by
    funext z
    have hpz := (hS.pos z).ne'
    simp only [hh', hS.deriv_condMean z, hS.momSlope_eq z, logSlope_eq z,
      Real.rpow_sub_one hpz, Real.rpow_sub (hS.pos z), Real.rpow_two, iteratedDeriv_two']
    field_simp
    ring
  have hKQ : Integrable (fun z => q * (q - 1) * (p z ^ q * deriv (condMean p P₁) z ^ 2 -
      p z ^ q * (logSlope p z * momSlope p P₁ P₂ z))) := (hK.sub hQ).const_mul _
  rw [hpt, integral_add (hint_h'.const_mul _) hKQ, integral_const_mul,
    h0, integral_const_mul, integral_sub hK hQ]
  ring

/-- First-order term for `q = 1`: `∫ (1 + log p) (-P₁') = -∫ p m'`. -/
lemma integral_one_add_log_mul_dP₁ (hS : SectionData p P₁ P₂) :
    ∫ z, (1 + Real.log (p z)) * -deriv P₁ z = -∫ z, p z * deriv (condMean p P₁) z := by
  set f' : ℝ → ℝ := fun z =>
    p z * (deriv p z / p z * (P₁ z / p z) + Real.log (p z) * (deriv P₁ z / p z)) with hf'
  have hf : ∀ z, HasDerivAt (fun z => Real.log (p z) * P₁ z) (f' z) z := by
    intro z
    refine (((hS.hasDerivAt_p z).log (hS.pos z).ne').mul (hS.hasDerivAt_P₁ z)).congr_deriv ?_
    have hpz := (hS.pos z).ne'
    simp only [hf']
    field_simp
  have hp := hS.measurable_p
  have hP₁ := hS.measurable_P₁
  have hdp : Measurable (deriv p) := measurable_deriv p
  have hdP₁ : Measurable (deriv P₁) := measurable_deriv P₁
  have hdm : Measurable (deriv (condMean p P₁)) := measurable_deriv _
  have hint_f : Integrable (fun z => Real.log (p z) * P₁ z) := by
    refine (hS.integrable_mul (hS.polyBd_log.mul hS.polyBd_P₁) (by fun_prop)).congr
      (ae_of_all _ fun z => ?_)
    have hpz := (hS.pos z).ne'
    field_simp
  have hint_f' : Integrable f' := hS.integrable_mul
    ((hS.polyBd_dp.mul hS.polyBd_P₁).add (hS.polyBd_log.mul hS.polyBd_dP₁)) (by fun_prop)
  have hJ := hS.integrable_mul hS.polyBd_deriv_condMean hdm
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hf hint_f' hint_f
  have hpt : (fun z => (1 + Real.log (p z)) * -deriv P₁ z) =
      fun z => -(p z * deriv (condMean p P₁) z) - f' z := by
    funext z
    have hpz := (hS.pos z).ne'
    simp only [hf', hS.deriv_condMean z]
    field_simp
    ring
  have hJ' : Integrable (fun z => -(p z * deriv (condMean p P₁) z)) := hJ.neg
  rw [hpt, integral_sub hJ' hint_f', integral_neg, h0]
  ring

/-- Second-order term for `q = 1`:
`∫ (P₁'²/p + (1 + log p) P₂'') = ∫ p m'² - ∫ p a B`. -/
lemma integral_one_second (hS : SectionData p P₁ P₂) :
    ∫ z, ((-deriv P₁ z) ^ 2 / p z + (1 + Real.log (p z)) * iteratedDeriv 2 P₂ z) =
      (∫ z, p z * deriv (condMean p P₁) z ^ 2) -
        ∫ z, p z * (logSlope p z * momSlope p P₁ P₂ z) := by
  set h' : ℝ → ℝ := fun z => p z * (deriv p z / p z * (deriv P₂ z / p z) +
    (1 + Real.log (p z)) * (deriv (deriv P₂) z / p z)) with hh'
  have hh : ∀ z, HasDerivAt (fun z => (1 + Real.log (p z)) * deriv P₂ z) (h' z) z := by
    intro z
    refine ((((hS.hasDerivAt_p z).log (hS.pos z).ne').const_add 1).mul
      (hasDerivAt_deriv_of_contDiff_two hS.contDiff_P₂ z)).congr_deriv ?_
    have hpz := (hS.pos z).ne'
    simp only [hh']
    field_simp
  have hp := hS.measurable_p
  have hdp : Measurable (deriv p) := measurable_deriv p
  have hdP₂ : Measurable (deriv P₂) := measurable_deriv P₂
  have hddP₂ : Measurable (deriv (deriv P₂)) := measurable_deriv _
  have hdm : Measurable (deriv (condMean p P₁)) := measurable_deriv _
  have ha := hS.measurable_logSlope
  have hB := hS.measurable_momSlope
  have hint_h : Integrable (fun z => (1 + Real.log (p z)) * deriv P₂ z) := by
    refine (hS.integrable_mul (((PolyBd.const 1).add hS.polyBd_log).mul hS.polyBd_dP₂)
      (by fun_prop)).congr (ae_of_all _ fun z => ?_)
    have hpz := (hS.pos z).ne'
    field_simp
  have hint_h' : Integrable h' := hS.integrable_mul
    ((hS.polyBd_dp.mul hS.polyBd_dP₂).add
      (((PolyBd.const 1).add hS.polyBd_log).mul hS.polyBd_ddP₂)) (by fun_prop)
  have hK := hS.integrable_mul (hS.polyBd_deriv_condMean.pow 2) (by fun_prop)
  have hQ := hS.integrable_mul (hS.polyBd_logSlope.mul hS.polyBd_momSlope) (by fun_prop)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hh hint_h' hint_h
  have hpt : (fun z => (-deriv P₁ z) ^ 2 / p z + (1 + Real.log (p z)) * iteratedDeriv 2 P₂ z) =
      fun z => h' z + (p z * deriv (condMean p P₁) z ^ 2 -
        p z * (logSlope p z * momSlope p P₁ P₂ z)) := by
    funext z
    have hpz := (hS.pos z).ne'
    simp only [hh', hS.deriv_condMean z, hS.momSlope_eq z, logSlope_eq z, iteratedDeriv_two']
    field_simp
    ring
  have hKQ : Integrable (fun z => p z * deriv (condMean p P₁) z ^ 2 -
      p z * (logSlope p z * momSlope p P₁ P₂ z)) := hK.sub hQ
  rw [hpt, integral_add hint_h' hKQ, h0, integral_sub hK hQ]
  ring

end SectionData

/-- **Lemma 2.1** (integration-by-parts form). For section data `(p, P₁, P₂)` with the decay
of `SectionData` and `∫ p = 1`, the second variation with `ṗ = -P₁'` and `p̈ = P₂''` equals
`q · varGap`. -/
theorem secondVar1_eq {q : ℝ} (hq : 0 < q) {p P₁ P₂ : ℝ → ℝ} (hS : SectionData p P₁ P₂)
    (hp1 : ∫ z, p z = 1) :
    secondVar1 q p (fun z => -deriv P₁ z) (fun z => iteratedDeriv 2 P₂ z) =
      q * varGap q p P₁ P₂ := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [secondVar1, ↓reduceIte, varGap, Real.rpow_one, hp1, one_mul]
    rw [hS.integral_one_add_log_mul_dP₁, hS.integral_one_second]
    ring
  · simp only [secondVar1, hq1, ↓reduceIte, varGap]
    rw [hS.integral_rpow_sub_one_mul_dP₁ hq, hS.integral_rpow_second hq]
    have h1q : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
    field_simp
    ring

end BNT
