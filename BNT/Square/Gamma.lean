/-
# The function `Γ_q` and its minimum (Sections 7.1 and 8)

Elementary properties of `Γ_q(t) = 2√3 q/(1+q)² · (1+t²)^{3/2} · (N_q^□(t)/2)^{2q-1}` on `[0, 1]`:
it is minimal at `t_q`, where `t_q = 0` for `q ≥ 1/2` and `t_q` is the positive root of
`(2 - q) t² + 3 (1 + q) t = 1 - 2 q` for `0 < q < 1/2`; and `min Γ_q ≍ q / (1 + q)²`.

The minimization is carried out on `log Γ_q`, up to an additive constant the function
`logGamma q t = (3/2) log (1 + t²) + (2q - 1) log (N_q^□(t)/2)`, whose derivative is
`((2 - q) t² + 3 (1 + q) t - (1 - 2 q)) / ((1 + t²) (1 + q) (1 + λ_q t))`.
-/
import BNT.Square.Defs

open MeasureTheory Real Set

namespace BNT

namespace Square

/-! ### The base `1 + λ_q t` -/

private theorem lam_mul_one_add {q : ℝ} (hq : 0 < q) : lam q * (1 + q) = 1 - q := by
  rw [lam, div_mul_cancel₀ _ (by positivity)]

private theorem one_add_mul_base {q : ℝ} (hq : 0 < q) (t : ℝ) :
    (1 + q) * (1 + lam q * t) = (1 + q) + (1 - q) * t := by
  rw [← lam_mul_one_add hq]
  ring

private theorem lam_nonneg {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : 0 ≤ lam q :=
  div_nonneg (by linarith) (by linarith)

private theorem lam_nonpos {q : ℝ} (hq1 : 1 ≤ q) : lam q ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The base `1 + λ_q t` is positive on `[0, 1]`. -/
theorem one_add_lam_mul_pos {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + lam q * t := by
  have h : 0 < (1 + q) * (1 + lam q * t) := by
    rw [one_add_mul_base hq]
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 ht.2), ht.1]
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

/-! ### Bounds on `N_q^□(t)/2` -/

/-- `N_q^□(t)/2 ≥ 1` on `[0, 1]` (the density is at most `1/2`). -/
theorem one_le_pow {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 ≤ pow q t := by
  rw [pow]
  split_ifs with h1
  · exact Real.one_le_exp (div_nonneg ht.1 zero_le_two)
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact Real.one_le_rpow (by nlinarith [mul_nonneg (lam_nonneg hq h.le) ht.1])
        (inv_nonneg.2 (by linarith))
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (one_add_lam_mul_pos hq ht)
        (by nlinarith [mul_nonneg (neg_nonneg.2 (lam_nonpos h.le)) ht.1])
        (inv_nonpos.2 (by linarith))

/-- `N_q^□(t)/2 ≤ 2` on `[0, 1]` (the support has length at most `4`). -/
theorem pow_le_two {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pow q t ≤ 2 := by
  rw [pow]
  have hb := one_add_lam_mul_pos hq ht
  have hmul := one_add_mul_base hq t
  split_ifs with h1
  · have h2 : Real.exp (t / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith [ht.2])
    have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_three]
  · have hpow : ((2 : ℝ) ^ (1 - q)) ^ (1 - q)⁻¹ = 2 := by
      rw [← Real.rpow_mul zero_le_two, mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm h1)), Real.rpow_one]
    have h2q : (2 : ℝ) ^ (1 - q) = 2 / 2 ^ q := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    have h2pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos two_pos q
    rcases lt_or_gt_of_ne h1 with h | h
    · -- `2 ^ q ≤ 1 + q` for `0 ≤ q ≤ 1`
      have h2 : (2 : ℝ) ^ q ≤ 1 + q := by
        have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hq.le h.le
        norm_num at this
        linarith
      have h3 : 1 + lam q * t ≤ (2 : ℝ) ^ (1 - q) := by
        rw [h2q, le_div_iff₀ h2pos]
        calc (1 + lam q * t) * 2 ^ q ≤ (1 + lam q * t) * (1 + q) :=
              mul_le_mul_of_nonneg_left h2 hb.le
          _ = (1 + q) + (1 - q) * t := by rw [mul_comm (1 + lam q * t), hmul]
          _ ≤ 2 := by nlinarith [ht.2]
      calc (1 + lam q * t) ^ (1 - q)⁻¹ ≤ ((2 : ℝ) ^ (1 - q)) ^ (1 - q)⁻¹ :=
            Real.rpow_le_rpow hb.le h3 (inv_nonneg.2 (by linarith))
        _ = 2 := hpow
    · -- `1 + q ≤ 2 ^ q` for `q ≥ 1`
      have h2 : 1 + q ≤ (2 : ℝ) ^ q := by
        have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) h.le
        norm_num at this
        linarith
      have h3 : (2 : ℝ) ^ (1 - q) ≤ 1 + lam q * t := by
        rw [h2q, div_le_iff₀ h2pos]
        calc (2 : ℝ) ≤ (1 + q) + (1 - q) * t := by nlinarith [ht.2]
          _ = (1 + lam q * t) * (1 + q) := by rw [mul_comm (1 + lam q * t), hmul]
          _ ≤ (1 + lam q * t) * 2 ^ q := mul_le_mul_of_nonneg_left h2 hb.le
      calc (1 + lam q * t) ^ (1 - q)⁻¹ ≤ ((2 : ℝ) ^ (1 - q)) ^ (1 - q)⁻¹ :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h3 (inv_nonpos.2 (by linarith))
        _ = 2 := hpow

theorem pow_zero (q : ℝ) : pow q 0 = 1 := by
  simp [pow]

theorem gamma_zero (q : ℝ) : gamma q 0 = 2 * √3 * q / (1 + q) ^ 2 := by
  simp [gamma, pow_zero]

/-! ### The logarithm of `Γ_q` -/

/-- `log (N_q^□(t)/2)` for `0 ≤ t ≤ 1`. -/
noncomputable def logPow (q t : ℝ) : ℝ :=
  if q = 1 then t / 2 else (1 - q)⁻¹ * Real.log (1 + lam q * t)

/-- `log Γ_q(t)`, up to the additive constant `log (2√3 q/(1+q)²)`. -/
noncomputable def logGamma (q t : ℝ) : ℝ :=
  3 / 2 * Real.log (1 + t ^ 2) + (2 * q - 1) * logPow q t

/-- The numerator `(2 - q) t² + 3 (1 + q) t - (1 - 2 q)` of the derivative of `log Γ_q`. -/
noncomputable def quad (q t : ℝ) : ℝ := (2 - q) * t ^ 2 + 3 * (1 + q) * t - (1 - 2 * q)

theorem pow_eq_exp_logPow {q t : ℝ} (ht : 0 < 1 + lam q * t) :
    pow q t = Real.exp (logPow q t) := by
  rw [pow, logPow]
  split_ifs with h1
  · rfl
  · rw [Real.rpow_def_of_pos ht, mul_comm]

theorem gamma_eq_exp_logGamma {q t : ℝ} (ht : 0 < 1 + lam q * t) :
    gamma q t = 2 * √3 * q / (1 + q) ^ 2 * Real.exp (logGamma q t) := by
  have h1 : (1 + t ^ 2) ^ (3 / 2 : ℝ) = Real.exp (3 / 2 * Real.log (1 + t ^ 2)) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  have h2 : pow q t ^ (2 * q - 1) = Real.exp ((2 * q - 1) * logPow q t) := by
    rw [pow_eq_exp_logPow ht, ← Real.exp_mul, mul_comm]
  rw [gamma, logGamma, Real.exp_add, h1, h2, mul_assoc]

theorem hasDerivAt_logPow {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 < 1 + lam q * t) :
    HasDerivAt (logPow q) ((1 + q) * (1 + lam q * t))⁻¹ t := by
  by_cases h1 : q = 1
  · subst h1
    have hf : logPow 1 = fun t => t / 2 := by
      funext t
      simp [logPow]
    have hl : lam 1 = 0 := by simp [lam]
    have h : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    rw [hf, hl]
    convert h using 1
    norm_num
  · have hf : logPow q = fun t => (1 - q)⁻¹ * Real.log (1 + lam q * t) := by
      funext t
      simp [logPow, h1]
    have h0 : HasDerivAt (fun t : ℝ => 1 + lam q * t) (lam q) t := by
      simpa using ((hasDerivAt_id t).const_mul (lam q)).const_add 1
    have h : HasDerivAt (fun t : ℝ => (1 - q)⁻¹ * Real.log (1 + lam q * t))
        ((1 - q)⁻¹ * (lam q / (1 + lam q * t))) t := (h0.log ht.ne').const_mul (1 - q)⁻¹
    rw [hf]
    convert h using 1
    have h2 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have h3 : 1 + q ≠ 0 := by positivity
    have h4 := ht.ne'
    have h5 := lam_mul_one_add hq
    field_simp
    linarith

theorem hasDerivAt_logGamma {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : 0 < 1 + lam q * t) :
    HasDerivAt (logGamma q) (quad q t / ((1 + t ^ 2) * ((1 + q) * (1 + lam q * t)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have h2 := (h1.log (by positivity)).const_mul (3 / 2 : ℝ)
  have h3 := (hasDerivAt_logPow hq ht).const_mul (2 * q - 1)
  have h : HasDerivAt (logGamma q)
      (3 / 2 * (2 * t / (1 + t ^ 2)) + (2 * q - 1) * ((1 + q) * (1 + lam q * t))⁻¹) t :=
    h2.add h3
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + q) * (1 + lam q * t) := ⟨_, rfl⟩
  have hDe : D = (1 + q) + (1 - q) * t := by rw [hD, one_add_mul_base hq]
  have hD0 : D ≠ 0 := by
    rw [hD]
    positivity
  have h5 : 1 + t ^ 2 ≠ 0 := by positivity
  rw [← hD] at h ⊢
  convert h using 1
  rw [quad]
  field_simp
  rw [hDe]
  ring

theorem continuousOn_logGamma {q : ℝ} (hq : 0 < q) : ContinuousOn (logGamma q) (Icc 0 1) :=
  fun _ ht => (hasDerivAt_logGamma hq (one_add_lam_mul_pos hq ht)).continuousAt.continuousWithinAt

theorem continuousOn_gamma {q : ℝ} (hq : 0 < q) : ContinuousOn (gamma q) (Icc 0 1) := by
  have h : ContinuousOn (fun t => 2 * √3 * q / (1 + q) ^ 2 * Real.exp (logGamma q t)) (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_logGamma hq))
  exact h.congr fun t ht => gamma_eq_exp_logGamma (one_add_lam_mul_pos hq ht)

/-! ### The minimizer `t_q` -/

theorem tq_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) : tq q = 0 := by
  rw [tq, ite_eq_left hq]

/-- For `0 < q < 1/2`, `t_q` is the positive root of `(2 - q) t² + 3 (1 + q) t = 1 - 2 q`. -/
theorem tq_spec {q : ℝ} (hq : 0 < q) (hq2 : q < 1 / 2) :
    0 < tq q ∧ (2 - q) * tq q ^ 2 + 3 * (1 + q) * tq q = 1 - 2 * q := by
  have ha : 0 < 2 - q := by linarith
  have hc : 0 < 1 - 2 * q := by linarith
  have hD : 0 ≤ 9 * (1 + q) ^ 2 + 4 * (2 - q) * (1 - 2 * q) := by positivity
  have htq : tq q = (-(3 * (1 + q)) + √(9 * (1 + q) ^ 2 + 4 * (2 - q) * (1 - 2 * q)))
      / (2 * (2 - q)) := by
    rw [tq, ite_eq_right (not_le.2 hq2)]
  obtain ⟨s, hs⟩ : ∃ s, s = √(9 * (1 + q) ^ 2 + 4 * (2 - q) * (1 - 2 * q)) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 9 * (1 + q) ^ 2 + 4 * (2 - q) * (1 - 2 * q) := by rw [hs, Real.sq_sqrt hD]
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hlt : 3 * (1 + q) < s := by nlinarith [mul_pos ha hc]
  rw [← hs] at htq
  have hx : tq q * (2 * (2 - q)) = -(3 * (1 + q)) + s := by
    rw [htq, div_mul_cancel₀ _ (mul_pos two_pos ha).ne']
  refine ⟨?_, ?_⟩
  · rw [htq]
    exact div_pos (by linarith) (by linarith)
  · have h : 4 * (2 - q) * ((2 - q) * tq q ^ 2 + 3 * (1 + q) * tq q - (1 - 2 * q)) = 0 := by
      linear_combination (2 * (2 - q) * tq q + 3 * (1 + q) + s) * hx + hs2
    have h' := (mul_eq_zero.1 h).resolve_left (mul_pos four_pos ha).ne'
    linarith

theorem tq_mem_Icc {q : ℝ} (hq : 0 < q) : tq q ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt (1 / 2) q with h | h
  · rw [tq_of_half_le h]
    exact left_mem_Icc.2 zero_le_one
  · obtain ⟨h0, h1⟩ := tq_spec hq h
    refine ⟨h0.le, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 - q) (mul_pos h0 (sub_pos.2 hlt))]

/-- The numerator of `(log Γ_q)'` is nonpositive on `[0, t_q)`. -/
theorem quad_nonpos {q : ℝ} (hq : 0 < q) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < tq q) :
    quad q t ≤ 0 := by
  rcases le_or_gt (1 / 2) q with h | h
  · rw [tq_of_half_le h] at ht
    linarith
  · obtain ⟨h0, h1⟩ := tq_spec hq h
    have h2 : 0 ≤ (2 - q) * (t + tq q) + 3 * (1 + q) := by
      have : 0 ≤ (2 - q) * (t + tq q) := mul_nonneg (by linarith) (by linarith)
      linarith
    rw [quad]
    nlinarith [mul_nonneg (sub_nonneg.2 ht.le) h2]

/-- The numerator of `(log Γ_q)'` is nonnegative on `[t_q, 1]`. -/
theorem quad_nonneg {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htq : tq q ≤ t) :
    0 ≤ quad q t := by
  rw [quad]
  rcases le_or_gt (1 / 2) q with h | h
  · rcases le_or_gt q 2 with h2 | h2
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg t), mul_nonneg hq.le ht.1, ht.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (mul_nonneg ht.1 (sub_nonneg.2 ht.2)),
        mul_nonneg hq.le ht.1, ht.1]
  · obtain ⟨h0, h1⟩ := tq_spec hq h
    have h2 : 0 ≤ (2 - q) * (t + tq q) + 3 * (1 + q) := by
      have : 0 ≤ (2 - q) * (t + tq q) := mul_nonneg (by linarith) (by linarith)
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 htq) h2]

/-- `log Γ_q` is minimal over `[0, 1]` at `t_q`: it is nonincreasing on `[0, t_q]` and
nondecreasing on `[t_q, 1]`. -/
theorem isMinOn_logGamma {q : ℝ} (hq : 0 < q) : IsMinOn (logGamma q) (Icc 0 1) (tq q) := by
  have htq := tq_mem_Icc hq
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (logGamma q)
      (quad q t / ((1 + t ^ 2) * ((1 + q) * (1 + lam q * t)))) t :=
    fun t ht => hasDerivAt_logGamma hq (one_add_lam_mul_pos hq ht)
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 + t ^ 2) * ((1 + q) * (1 + lam q * t)) := by
    intro t ht
    have := one_add_lam_mul_pos hq ht
    positivity
  have hcont := continuousOn_logGamma hq
  have hanti : AntitoneOn (logGamma q) (Icc 0 (tq q)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_right htq.2)) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hd t ⟨ht.1.le, ht.2.le.trans htq.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans htq.2⟩
      rw [(hd t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (quad_nonpos hq ht.1.le ht.2) (hden t ht')
  have hmono : MonotoneOn (logGamma q) (Icc (tq q) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hcont.mono (Icc_subset_Icc_left htq.1)) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (hd t ⟨htq.1.trans ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨htq.1.trans ht.1.le, ht.2.le⟩
      rw [(hd t ht').deriv]
      exact div_nonneg (quad_nonneg hq ht' ht.1.le) (hden t ht')
  refine isMinOn_iff.2 fun t ht => ?_
  rcases le_total t (tq q) with h | h
  · exact hanti ⟨ht.1, h⟩ (right_mem_Icc.2 htq.1) h
  · exact hmono (left_mem_Icc.2 htq.2) ⟨h, ht.2⟩ h

/-- `Γ_q` is minimal over `[0, 1]` at `t_q`. -/
theorem isMinOn_gamma {q : ℝ} (hq : 0 < q) : IsMinOn (gamma q) (Icc 0 1) (tq q) := by
  refine isMinOn_iff.2 fun t ht => ?_
  rw [gamma_eq_exp_logGamma (one_add_lam_mul_pos hq (tq_mem_Icc hq)),
    gamma_eq_exp_logGamma (one_add_lam_mul_pos hq ht)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (isMinOn_iff.1 (isMinOn_logGamma hq) t ht)) (by positivity)

/-- `(N_q^□(t)/2)^{2q-1} ≥ 1/2` on `[0, 1]`. -/
theorem half_le_pow_rpow {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ pow q t ^ (2 * q - 1) := by
  have h1 := one_le_pow hq ht
  have h2 := pow_le_two hq ht
  rcases le_or_gt (1 / 2) q with h | h
  · exact le_trans (by norm_num) (Real.one_le_rpow h1 (by linarith))
  · calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ 2 ^ (2 * q - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ ≤ pow q t ^ (2 * q - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)

end Square

theorem planarConst_le_gamma {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    planarConst q ≤ Square.gamma q t :=
  Square.isMinOn_gamma hq ht

/-- `min Γ_q = Γ_q(0) = 2√3 q / (1 + q)²` for `q ≥ 1/2`. (By Theorem 8.1 this is `C_{q,2}^unif`,
`bestConstUnif_two_of_half_le`.) -/
theorem planarConst_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) :
    planarConst q = 2 * √3 * q / (1 + q) ^ 2 := by
  rw [planarConst, Square.tq_of_half_le hq, Square.gamma_zero]

/-- `min Γ_1 = √3 / 2`. (By Theorem 8.1 this is `C_{1,2}^unif`, `bestConstUnif_one_two`.) -/
theorem planarConst_one : planarConst 1 = √3 / 2 := by
  rw [planarConst_of_half_le (by norm_num)]
  ring

/-- `min Γ_q ≍ q / (1 + q)²`, uniformly in `q`. -/
theorem planarConst_bounds {q : ℝ} (hq : 0 < q) :
    √3 * (q / (1 + q) ^ 2) ≤ planarConst q ∧ planarConst q ≤ 2 * √3 * (q / (1 + q) ^ 2) := by
  have htq := Square.tq_mem_Icc hq
  constructor
  · have h1 : (1 : ℝ) ≤ (1 + Square.tq q ^ 2) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by nlinarith [sq_nonneg (Square.tq q)]) (by norm_num)
    have h2 := Square.half_le_pow_rpow hq htq
    rw [planarConst, Square.gamma]
    calc √3 * (q / (1 + q) ^ 2) = 2 * √3 * q / (1 + q) ^ 2 * 1 * (1 / 2) := by ring
      _ ≤ 2 * √3 * q / (1 + q) ^ 2 * (1 + Square.tq q ^ 2) ^ (3 / 2 : ℝ)
          * Square.pow q (Square.tq q) ^ (2 * q - 1) := by gcongr
  · have h := planarConst_le_gamma hq (left_mem_Icc.2 zero_le_one)
    rw [Square.gamma_zero] at h
    calc planarConst q ≤ 2 * √3 * q / (1 + q) ^ 2 := h
      _ = 2 * √3 * (q / (1 + q) ^ 2) := by ring

theorem planarConst_pos {q : ℝ} (hq : 0 < q) : 0 < planarConst q :=
  lt_of_lt_of_le (by positivity) (planarConst_bounds hq).1

end BNT
