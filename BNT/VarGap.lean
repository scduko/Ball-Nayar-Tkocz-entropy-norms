/-
# Nonnegativity of the second variation

Combining the weighted variance bound (Lemma 3.1, `BNT.weighted_variance_core`) with the local
bound of Proposition 4.1 (supplied here as the hypothesis `hB`) gives
`Var_w(m') ≤ E_w[aB]`, i.e. `varGap q p P₁ P₂ ≥ 0` (inequality (5.1) of the paper).
-/
import BNT.VarGap.Common

open MeasureTheory Real Set Filter Topology

namespace BNT

/-! ### Symmetry -/

lemma deriv_neg_of_even {f : ℝ → ℝ} (hf : ∀ z, f (-z) = f z) (z : ℝ) :
    deriv f (-z) = -deriv f z := by
  have h := deriv_comp_neg (f := f) (x := z)
  have e : (fun x => f (-x)) = f := funext hf
  rw [e] at h
  linarith

lemma deriv_neg_of_odd {f : ℝ → ℝ} (hf : ∀ z, f (-z) = -f z) (z : ℝ) :
    deriv f (-z) = deriv f z := by
  have h := deriv_comp_neg (f := f) (x := z)
  have e : (fun x => f (-x)) = -f := funext hf
  rw [e, deriv.neg] at h
  linarith

/-- The integral of an even function is twice its integral over `(0, ∞)`. -/
lemma integral_eq_two_mul_integral_Ioi_of_even {f : ℝ → ℝ} (hf : ∀ z, f (-z) = f z) :
    ∫ z, f z = 2 * ∫ z in Ioi 0, f z := by
  rw [← integral_comp_abs]
  congr 1
  funext z
  rcases abs_choice z with h | h <;> rw [h]
  exact (hf z).symm

namespace SectionData

variable {p P₁ P₂ : ℝ → ℝ}

lemma tendsto_atTop (hS : SectionData p P₁ P₂) : Tendsto p atTop (𝓝 0) := by
  obtain ⟨C, c, k, hC, hc, hb⟩ := hS.bounds'
  have h1 : Tendsto (fun z : ℝ => -c * z ^ 2) atTop atBot :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  have h2 : Tendsto (fun z : ℝ => C * Real.exp (-c * z ^ 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun z => (hS.pos z).le) (fun z => (hb z).1)

lemma concaveOn_log (hS : SectionData p P₁ P₂) (hlc : IsLogConcave p) :
    ConcaveOn ℝ univ (fun z => Real.log (p z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  have h := hlc.2 x y b hb hb1
  have ha' : 1 - b = a := by linarith
  rw [ha'] at h
  have hpos : 0 < p x ^ a * p y ^ b :=
    mul_pos (Real.rpow_pos_of_pos (hS.pos x) _) (Real.rpow_pos_of_pos (hS.pos y) _)
  have hl := Real.log_le_log hpos h
  rw [Real.log_mul (Real.rpow_pos_of_pos (hS.pos x) _).ne' (Real.rpow_pos_of_pos (hS.pos y) _).ne',
    Real.log_rpow (hS.pos x), Real.log_rpow (hS.pos y)] at hl
  simpa [smul_eq_mul] using hl

lemma logSlope_monotone (hS : SectionData p P₁ P₂) (hlc : IsLogConcave p) :
    Monotone (logSlope p) := by
  have hd : ∀ z, HasDerivAt (fun z => Real.log (p z)) (deriv p z / p z) z :=
    fun z => (hS.hasDerivAt_p z).log (hS.pos z).ne'
  have hanti := (hS.concaveOn_log hlc).antitoneOn_deriv
    (fun z _ => (hd z).differentiableAt)
  intro x y hxy
  have := hanti (mem_univ x) (mem_univ y) hxy
  rw [(hd x).deriv, (hd y).deriv] at this
  rw [logSlope_eq, logSlope_eq]
  linarith

lemma deriv_p_zero (hp_even : ∀ z, p (-z) = p z) : deriv p 0 = 0 := by
  have h := deriv_neg_of_even hp_even 0
  rw [neg_zero] at h
  linarith

lemma logSlope_nonneg (hS : SectionData p P₁ P₂) (hlc : IsLogConcave p)
    (hp_even : ∀ z, p (-z) = p z) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ logSlope p r := by
  have h0 : logSlope p 0 = 0 := by simp [logSlope, deriv_p_zero hp_even]
  rw [← h0]
  exact hS.logSlope_monotone hlc hr

lemma exists_logSlope_pos (hS : SectionData p P₁ P₂) (hlc : IsLogConcave p)
    (hp_even : ∀ z, p (-z) = p z) : ∃ r, 0 < r ∧ 0 < logSlope p r := by
  by_contra hcon
  push Not at hcon
  have hd0 : ∀ r, 0 < r → deriv p r = 0 := by
    intro r hr
    have h1 := hcon r hr
    have h2 := hS.logSlope_nonneg hlc hp_even hr.le
    have h3 : logSlope p r = 0 := le_antisymm h1 h2
    rw [logSlope_eq, neg_eq_zero, div_eq_zero_iff] at h3
    exact h3.resolve_right (hS.pos r).ne'
  have hconst : ∀ r, 0 < r → p r = p 0 := by
    intro r hr
    obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope p hr hS.continuous_p.continuousOn
      (fun x _ => (hS.hasDerivAt_p x).differentiableAt.differentiableWithinAt)
    rw [hd0 c hc.1, eq_comm, div_eq_zero_iff, sub_eq_zero] at hc'
    rcases hc' with h | h
    · exact h
    · exact absurd h (by linarith)
  have hev : ∀ᶠ r in atTop, p r < p 0 :=
    hS.tendsto_atTop.eventually (gt_mem_nhds (hS.pos 0))
  obtain ⟨r, hr⟩ := (hev.and (eventually_gt_atTop 0)).exists
  linarith [hconst r hr.2, hr.1]

end SectionData

/-- **Inequality (5.1)**: the second variation is nonnegative. -/
theorem varGap_nonneg {q : ℝ} (hq : 0 < q) {p P₁ P₂ : ℝ → ℝ} (hS : SectionData p P₁ P₂)
    (hlc : IsLogConcave p) (hp_even : ∀ z, p (-z) = p z)
    (hP₁_odd : ∀ z, P₁ (-z) = -P₁ z) (hP₂_even : ∀ z, P₂ (-z) = P₂ z)
    (hB : ∀ r, 0 < r → ∀ b, 0 ≤ localForm p P₁ P₂ r b) :
    0 ≤ varGap q p P₁ P₂ := by
  -- Hypotheses of the weighted variance bound with `w = p^q`, `a = -p'/p`, `m = P₁/p`.
  have hp_cont := hS.continuous_p
  have hdp_cont := continuous_deriv_of_contDiff_two hS.contDiff_p
  have ha_cont : ContinuousOn (logSlope p) (Ici 0) := by
    have : Continuous (logSlope p) :=
      hdp_cont.neg.div hp_cont fun z => (hS.pos z).ne'
    exact this.continuousOn
  have ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ logSlope p r :=
    fun r hr => hS.logSlope_nonneg hlc hp_even hr
  have ha_mono : MonotoneOn (logSlope p) (Ici 0) := (hS.logSlope_monotone hlc).monotoneOn _
  have ha_ne := hS.exists_logSlope_pos hlc hp_even
  have hw_cont : ContinuousOn (fun z => p z ^ q) (Ici 0) :=
    (hp_cont.rpow_const fun _ => Or.inr hq.le).continuousOn
  have hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ p r ^ q :=
    fun r _ => (Real.rpow_pos_of_pos (hS.pos r) q).le
  have hw_deriv : ∀ r, 0 < r →
      HasDerivAt (fun z => p z ^ q) (-(q * logSlope p r * p r ^ q)) r := by
    intro r _
    refine (hS.hasDerivAt_rpow q r).congr_deriv ?_
    rw [SectionData.logSlope_eq]
    ring
  have hw_lim : Tendsto (fun z => p z ^ q) atTop (𝓝 0) := by
    have := hS.tendsto_atTop.rpow_const (p := q) (Or.inr hq.le)
    rwa [Real.zero_rpow hq.ne'] at this
  have hm : ∀ r, HasDerivAt (condMean p P₁) (deriv (condMean p P₁) r) r :=
    fun r => (hS.hasDerivAt_condMean r).differentiableAt.hasDerivAt
  have hm0 : condMean p P₁ 0 = 0 := by
    have h := hP₁_odd 0
    rw [neg_zero] at h
    have : P₁ 0 = 0 := by linarith
    simp [condMean, this]
  obtain ⟨c, hc⟩ := weighted_variance_core hq ha_cont ha_nonneg ha_mono ha_ne hw_cont
    hw_nonneg hw_deriv hw_lim hm hm0 hS.continuous_deriv_condMean (B := momSlope p P₁ P₂)
    (fun r hr b => hB r hr b)
  -- Integrability.
  have hp := hS.measurable_p
  have hdm : Measurable (deriv (condMean p P₁)) := measurable_deriv _
  have ha := hS.measurable_logSlope
  have hBm := hS.measurable_momSlope
  have hI : Integrable (fun z => p z ^ q) := by
    simpa using hS.integrable_rpow_mul hq (PolyBd.const 1) measurable_const
  have hJ := hS.integrable_rpow_mul hq hS.polyBd_deriv_condMean hdm
  have hK := hS.integrable_rpow_mul hq (hS.polyBd_deriv_condMean.pow 2) (hdm.pow_const 2)
  have hQ := hS.integrable_rpow_mul hq (hS.polyBd_logSlope.mul hS.polyBd_momSlope) (ha.mul hBm)
  have hF := hS.integrable_rpow_mul hq ((hS.polyBd_deriv_condMean.sub (PolyBd.const c)).pow 2)
    (by fun_prop)
  -- From lower integrals on `(0, ∞)` to Bochner integrals.
  have hB0 : ∀ r, 0 < r → 0 ≤ momSlope p P₁ P₂ r := fun r hr => by
    simpa [localForm] using hB r hr 0
  have hFle : ∫ z in Ioi 0, p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 ≤
      ∫ z in Ioi 0, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z) := by
    have hGnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun z => p z ^ q * (logSlope p z * momSlope p P₁ P₂ z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (hw_nonneg z (le_of_lt hz))
        (mul_nonneg (ha_nonneg z (le_of_lt hz)) (hB0 z hz))
    have hFnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun z => p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 :=
      ae_of_all _ fun z => mul_nonneg (Real.rpow_pos_of_pos (hS.pos z) q).le (sq_nonneg _)
    have e1 := ofReal_integral_eq_lintegral_ofReal hF.integrableOn hFnn
    have e2 := ofReal_integral_eq_lintegral_ofReal hQ.integrableOn hGnn
    have hc' : ∫⁻ z in Ioi 0, ENNReal.ofReal (p z ^ q * (deriv (condMean p P₁) z - c) ^ 2) ≤
        ∫⁻ z in Ioi 0, ENNReal.ofReal (p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) := by
      simpa only [mul_assoc] using hc
    rw [← e1, ← e2] at hc'
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hGnn)).1 hc'
  -- Symmetry: both integrands are even.
  have heven_m' : ∀ z, deriv (condMean p P₁) (-z) = deriv (condMean p P₁) z :=
    deriv_neg_of_odd fun z => by simp [condMean, hP₁_odd, hp_even, neg_div]
  have hodd_dp : ∀ z, deriv p (-z) = -deriv p z := deriv_neg_of_even hp_even
  have heven_M : ∀ z, centMoment p P₁ P₂ (-z) = centMoment p P₁ P₂ z := by
    intro z
    simp [centMoment, hP₁_odd, hp_even, hP₂_even]
  have hodd_dM := deriv_neg_of_even heven_M
  have ha_odd : ∀ z, logSlope p (-z) = -logSlope p z := by
    intro z
    simp [logSlope, hodd_dp, hp_even, neg_div]
  have hB_odd : ∀ z, momSlope p P₁ P₂ (-z) = -momSlope p P₁ P₂ z := by
    intro z
    simp [momSlope, hodd_dM, hp_even, neg_div]
  have h1 := integral_eq_two_mul_integral_Ioi_of_even
    (f := fun z => p z ^ q * (deriv (condMean p P₁) z - c) ^ 2)
    (fun z => by simp only [hp_even, heven_m'])
  have h2 := integral_eq_two_mul_integral_Ioi_of_even
    (f := fun z => p z ^ q * (logSlope p z * momSlope p P₁ P₂ z))
    (fun z => by simp only [hp_even, ha_odd, hB_odd]; ring)
  have hFG : ∫ z, p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 ≤
      ∫ z, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z) := by
    rw [h1, h2]
    linarith
  -- Expand the square and conclude.
  have hexp : ∫ z, p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 =
      (∫ z, p z ^ q * deriv (condMean p P₁) z ^ 2) -
        2 * c * (∫ z, p z ^ q * deriv (condMean p P₁) z) + c ^ 2 * ∫ z, p z ^ q := by
    have e : (fun z => p z ^ q * (deriv (condMean p P₁) z - c) ^ 2) =
        fun z => (p z ^ q * deriv (condMean p P₁) z ^ 2 -
          2 * c * (p z ^ q * deriv (condMean p P₁) z)) + c ^ 2 * p z ^ q := by
      funext z
      ring
    have i1 : Integrable fun z => p z ^ q * deriv (condMean p P₁) z ^ 2 -
        2 * c * (p z ^ q * deriv (condMean p P₁) z) := hK.sub (hJ.const_mul _)
    rw [e, integral_add i1 (hI.const_mul _), integral_sub hK (hJ.const_mul _),
      integral_const_mul, integral_const_mul]
  have hI0 : 0 ≤ ∫ z, p z ^ q := integral_nonneg fun z => (Real.rpow_pos_of_pos (hS.pos z) q).le
  unfold varGap
  rw [hexp] at hFG
  set I := ∫ z, p z ^ q
  set J := ∫ z, p z ^ q * deriv (condMean p P₁) z
  set K := ∫ z, p z ^ q * deriv (condMean p P₁) z ^ 2
  set Q := ∫ z, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)
  nlinarith [mul_le_mul_of_nonneg_left hFG hI0, sq_nonneg (c * I - J)]

end BNT
