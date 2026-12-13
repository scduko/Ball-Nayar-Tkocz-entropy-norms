/-
# The second variation with a remainder

If the local form `B - 2 b d + L' b²` is bounded below by `ρ(r) ≥ 0` for all `b`, then
`varGap ≥ I · 2 ∫_0^∞ p^q a ρ`, where `I = ∫ p^q`. This is (5.1) with the remainder kept.
-/
import BNT.VarGap

open MeasureTheory Real Set Filter Topology

namespace BNT

theorem varGap_ge {q : ℝ} (hq : 0 < q) {p P₁ P₂ : ℝ → ℝ} (hS : SectionData p P₁ P₂)
    (hlc : IsLogConcave p) (hp_even : ∀ z, p (-z) = p z)
    (hP₁_odd : ∀ z, P₁ (-z) = -P₁ z) (hP₂_even : ∀ z, P₂ (-z) = P₂ z)
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ioi 0)) (hρ0 : ∀ r, 0 < r → 0 ≤ ρ r)
    (hB : ∀ r, 0 < r → ∀ b, ρ r ≤ localForm p P₁ P₂ r b) :
    (∫ z, p z ^ q) * (2 * ∫ r in Ioi 0, p r ^ q * logSlope p r * ρ r) ≤ varGap q p P₁ P₂ := by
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
  -- `ρ ≤ B` (the local form at `b = 0`).
  have hBρ : ∀ r, 0 < r → ρ r ≤ momSlope p P₁ P₂ r := fun r hr => by
    simpa [localForm] using hB r hr 0
  obtain ⟨c, hc⟩ := weighted_variance_core hq ha_cont ha_nonneg ha_mono ha_ne hw_cont
    hw_nonneg hw_deriv hw_lim hm hm0 hS.continuous_deriv_condMean
    (B := fun r => momSlope p P₁ P₂ r - ρ r)
    (fun r hr b => by
      have := hB r hr b
      unfold localForm at this
      linarith)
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
  have hR : IntegrableOn (fun z => p z ^ q * logSlope p z * ρ z) (Ioi 0) := by
    refine Integrable.mono' hQ.integrableOn ?_ ?_
    · have hρm : AEStronglyMeasurable ρ (volume.restrict (Ioi 0)) :=
        hρ.aestronglyMeasurable measurableSet_Ioi
      exact ((hp.pow_const q).mul ha).aestronglyMeasurable.mul hρm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz' : (0 : ℝ) < z := hz
      have h1 := hw_nonneg z hz'.le
      have h2 := ha_nonneg z hz'.le
      have h3 := hρ0 z hz'
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc p z ^ q * logSlope p z * ρ z ≤ p z ^ q * logSlope p z * momSlope p P₁ P₂ z :=
            mul_le_mul_of_nonneg_left (hBρ z hz') (by positivity)
        _ = p z ^ q * (logSlope p z * momSlope p P₁ P₂ z) := by ring
  -- From lower integrals on `(0, ∞)` to Bochner integrals.
  have hFle : ∫ z in Ioi 0, p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 ≤
      ∫ z in Ioi 0, p z ^ q * logSlope p z * (momSlope p P₁ P₂ z - ρ z) := by
    have hGnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun z => p z ^ q * logSlope p z * (momSlope p P₁ P₂ z - ρ z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (mul_nonneg (hw_nonneg z (le_of_lt hz)) (ha_nonneg z (le_of_lt hz)))
        (sub_nonneg.2 (hBρ z hz))
    have hGint : IntegrableOn
        (fun z => p z ^ q * logSlope p z * (momSlope p P₁ P₂ z - ρ z)) (Ioi 0) := by
      refine (hQ.integrableOn.sub hR).congr_fun (fun z _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      ring
    have hFnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
        fun z => p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 :=
      ae_of_all _ fun z => mul_nonneg (Real.rpow_pos_of_pos (hS.pos z) q).le (sq_nonneg _)
    have e1 := ofReal_integral_eq_lintegral_ofReal hF.integrableOn hFnn
    have e2 := ofReal_integral_eq_lintegral_ofReal hGint hGnn
    rw [← e1, ← e2] at hc
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hGnn)).1 hc
  have hsplit : ∫ z in Ioi 0, p z ^ q * logSlope p z * (momSlope p P₁ P₂ z - ρ z) =
      (∫ z in Ioi 0, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) -
        ∫ z in Ioi 0, p z ^ q * logSlope p z * ρ z := by
    rw [← integral_sub hQ.integrableOn hR]
    congr 1
    funext z
    ring
  rw [hsplit] at hFle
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
  set R := 2 * ∫ r in Ioi 0, p r ^ q * logSlope p r * ρ r with hR_def
  have hFG : ∫ z, p z ^ q * (deriv (condMean p P₁) z - c) ^ 2 ≤
      (∫ z, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) - R := by
    rw [h1, h2, hR_def]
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
