/-
# Positivity of the log-slope for regularized pairs

For a regularized pair the density `p` of `Z + tY` is real analytic, and the paper notes
(Section 2): "In fact `a(r) > 0` for `r > 0`. Otherwise `p` would be constant on `[0, r]`, hence
everywhere by real analyticity." Here `a = -p'/p` is the log-slope. Consequently `L' ≥ a/2 > 0`
in (3.1), Proposition 4.1 holds in the divided form (4.2) at every radius `r > 0`, and the section
data of a regularized pair satisfy the hypotheses of Lemma 3.1.

* `IsRegular.analyticOnNhd_secMoment_zero`: the density of `Z + tY` is real analytic;
* `IsRegular.analyticOnNhd_secMoment_one`, `IsRegular.analyticOnNhd_condMean`: so are the first
  section moment `P₁` and the conditional mean `m = P₁/p`;
* `IsRegular.logSlope_pos`: `a(r) > 0` for every `r > 0`;
* `IsRegular.avgDrop_deriv_pos`: `L'(r) > 0` for every `r > 0`;
* `IsRegular.local_bound_div`: **Proposition 4.1**, (4.2), for every regularized pair and every
  `r > 0`;
* `IsRegular.lemma31_hyp`: the hypotheses of Lemma 3.1 for `p` and `m = P₁/p`;
* `IsRegular.weighted_variance`: (3.2) for every regularized pair.
-/
import BNT.Deficit.LocalDivided
import BNT.Deficit.MixtureAnalytic
import BNT.RegularBasic
import BNT.RegularMoments
import BNT.WeightedVariance.Equality

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace IsRegular

variable {F : ℝ × ℝ → ℝ}

/-- The density `p_t` of `Z + tY` of a regularized pair is real analytic. -/
theorem analyticOnNhd_secMoment_zero (hF : IsRegular F) (t : ℝ) :
    AnalyticOnNhd ℝ (secMoment (shear t F) 0) univ := by
  obtain ⟨f₀, R, σ, hσ, hf₀, rfl⟩ := hF
  rw [secMoment_shear_gaussReg_eq hσ hf₀]
  exact hf₀.analyticOnNhd_seedMix_zero_zero hσ t

/-- The first section moment `P₁` of a sheared regularized density is real analytic. -/
theorem analyticOnNhd_secMoment_one (hF : IsRegular F) (t : ℝ) :
    AnalyticOnNhd ℝ (secMoment (shear t F) 1) univ := by
  obtain ⟨f₀, R, σ, hσ, hf₀, rfl⟩ := hF
  rw [secMoment_shear_gaussReg_eq hσ hf₀]
  exact hf₀.analyticOnNhd_seedMix_zero_one hσ t

/-- The conditional mean `m = P₁/p` of a regularized pair is real analytic. -/
theorem analyticOnNhd_condMean (hF : IsRegular F) (t : ℝ) :
    AnalyticOnNhd ℝ (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) univ :=
  (hF.analyticOnNhd_secMoment_one t).div (hF.analyticOnNhd_secMoment_zero t)
    fun z _ => ((hF.sectionData t).pos z).ne'

/-- For a regularized pair, `a(r) = -p'(r)/p(r) > 0` for every `r > 0` (Section 2). -/
theorem logSlope_pos (hF : IsRegular F) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < logSlope (secMoment (shear t F) 0) r := by
  have hS := hF.sectionData t
  have hN := hF.isNiceDensity_shear t
  have han : AnalyticOnNhd ℝ (deriv (secMoment (shear t F) 0)) univ :=
    (hF.analyticOnNhd_secMoment_zero t).deriv
  set p := secMoment (shear t F) 0
  have hlc : IsLogConcave p := hN.isLogConcave_secMoment_zero
  have heven : ∀ z, p (-z) = p z := hN.secMoment_zero_even
  by_contra hcon
  rw [not_lt] at hcon
  -- `a = 0` on `(0, r)`, so `p' = 0` there
  have hzero : ∀ x ∈ Ioo 0 r, deriv p x = 0 := by
    intro x hx
    have h1 : logSlope p x ≤ 0 := (hS.logSlope_monotone hlc hx.2.le).trans hcon
    have h2 := hS.logSlope_nonneg hlc heven hx.1.le
    have h3 : logSlope p x = 0 := le_antisymm h1 h2
    rw [SectionData.logSlope_eq, neg_eq_zero, div_eq_zero_iff] at h3
    exact h3.resolve_right (hS.pos x).ne'
  -- identity theorem: `p' = 0` everywhere
  have hev : deriv p =ᶠ[𝓝 (r / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (by linarith : 0 < r / 2) (by linarith : r / 2 < r)] with x hx
    exact hzero x hx
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ _) hev
  obtain ⟨r', -, hpos⟩ := hS.exists_logSlope_pos hlc heven
  have h0 : logSlope p r' = 0 := by
    rw [logSlope, hall (mem_univ r')]
    simp
  linarith

/-- (3.1): `L'(r) ≥ a(r)/2 > 0` for every `r > 0`. -/
theorem avgDrop_deriv_pos (hF : IsRegular F) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < logSlope (secMoment (shear t F) 0) r -
      avgDrop (logSlope (secMoment (shear t F) 0)) r / r := by
  have h1 := (hF.isNiceDensity_shear t).half_logSlope_le_avgDrop_deriv hr
  have h2 := hF.logSlope_pos t hr
  linarith

/-- **Proposition 4.1**, equation (4.2), for every regularized pair and every `r > 0`:
`B ≥ d² / L' + (x - 3/2)₊ v / r`, with `d = m' - m / r`, `L' = a - L / r > 0`,
`x = log (p(0)/p(r))` and `v = M(r)/p(r)`. -/
theorem local_bound_div (hF : IsRegular F) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (deriv (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) r -
          condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1) r / r) ^ 2 /
        (logSlope (secMoment (shear t F) 0) r -
          avgDrop (logSlope (secMoment (shear t F) 0)) r / r) +
      localRemainder (secMoment (shear t F) 0) (secMoment (shear t F) 1)
        (secMoment (shear t F) 2) r ≤
      momSlope (secMoment (shear t F) 0) (secMoment (shear t F) 1)
        (secMoment (shear t F) 2) r :=
  local_bound_div_of_logSlope_pos (hF.isNiceDensity_shear t) hr (hF.logSlope_pos t hr)

/-- The density `p` of `Z + tY` and the conditional mean `m = P₁/p` of a regularized pair satisfy
the hypotheses of Lemma 3.1. -/
theorem lemma31_hyp (hF : IsRegular F) (t : ℝ) :
    Lemma31.Hyp (secMoment (shear t F) 0)
      (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) := by
  have hS := hF.sectionData t
  have hN := hF.isNiceDensity_shear t
  have hE := hF.isEvenLogConcaveDensity
  have hp : secMoment (shear t F) 0 = lineDensity F t := funext (secMoment_shear F t)
  exact
    { p_smooth := (hF.analyticOnNhd_secMoment_zero t).contDiff
      p_pos := hS.pos
      p_even := hN.secMoment_zero_even
      p_logConcave := hN.isLogConcave_secMoment_zero
      p_integrable := hp ▸ hE.integrable_lineDensity t
      p_integral := by rw [hp]; exact hE.integral_lineDensity t
      a_pos := fun _ hr => hF.logSlope_pos t hr
      a_growth := hS.polyBd_logSlope
      m_smooth := (hF.analyticOnNhd_condMean t).contDiff
      m_odd := fun z => by
        simp only [condMean, hN.secMoment_one_odd, hN.secMoment_zero_even, neg_div]
      m_growth := hS.polyBd_condMean
      m'_growth := hS.polyBd_deriv_condMean }

/-- **Lemma 3.1**, inequality (3.2), for every regularized pair. -/
theorem weighted_variance (hF : IsRegular F) (t : ℝ) {q : ℝ} (hq : 0 < q) :
    Lemma31.varW q (secMoment (shear t F) 0)
        (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) ≤
      Lemma31.bound q (secMoment (shear t F) 0)
        (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) :=
  Lemma31.weighted_variance hq (hF.lemma31_hyp t)

end IsRegular

end BNT
