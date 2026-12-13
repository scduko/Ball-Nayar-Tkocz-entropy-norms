/-
# The endpoint `q = ∞`

For an even log-concave probability density `p` on `ℝ`, `‖p‖_∞ = p(0)` and `N_q(p) → 1/p(0)` as
`q → ∞`. Passing to the limit in the finite-`q` results gives convexity of `t ↦ N_∞(Z + tY)` and
the triangle inequality `N_∞(Z + Y) ≤ N_∞(Z) + N_∞(Y)` (Ball's extension of Busemann's theorem).
-/
import BNT.Main
import BNT.Deficit.Defs
import BNT.Deficit.DensityBounds

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Dens

/-- For an even log-concave probability density, `‖p‖_∞ = p 0`. -/
lemma eLpNorm_top_eq_ofReal {p : ℝ → ℝ} (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) (h1 : ∫ z, p z = 1) :
    eLpNorm p ⊤ volume = ENNReal.ofReal (p 0) := by
  have hc := hp.continuousAt_zero_of_even heven (by rw [h1]; exact one_pos)
  have hmax := hp.le_zero_of_even heven
  rw [eLpNorm_exponent_top hint.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le _ (ae_of_all _ fun z => ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal (hp.nonneg z)]
    exact ENNReal.ofReal_le_ofReal (hmax z)
  · by_contra! hlt
    have hae : ∀ᵐ z ∂volume, ‖p z‖ₑ ≤ essSup (fun z => ‖p z‖ₑ) volume := ae_le_essSup
    have hev : ∀ᶠ z in 𝓝 0, essSup (fun z => ‖p z‖ₑ) volume < ‖p z‖ₑ := by
      have ht : Tendsto (fun z => ‖p z‖ₑ) (𝓝 0) (𝓝 ‖p 0‖ₑ) :=
        (continuous_eNorm.tendsto _).comp hc
      rw [Real.eNorm_eq_ofReal (hp.nonneg 0)] at ht
      exact ht.eventually_const_lt hlt
    have hpos := Measure.measure_pos_of_mem_nhds volume hev
    rw [ae_iff] at hae
    refine hpos.ne' (measure_mono_null (fun z hz => ?_) hae)
    simp only [mem_ofPred_eq, not_le] at hz ⊢
    exact hz

/-- `N_q(p) → 1 / p(0)` as `q → ∞` for an even log-concave probability density `p`. -/
lemma tendsto_entropyPow_atTop_of {p : ℝ → ℝ} (hp : IsLogConcave p)
    (heven : ∀ z, p (-z) = p z) (hint : Integrable p) (h1 : ∫ z, p z = 1) :
    Tendsto (fun q : ℝ => entropyPow q p) atTop (𝓝 (p 0)⁻¹) := by
  have hc := hp.continuousAt_zero_of_even heven (by rw [h1]; exact one_pos)
  have hmax := hp.le_zero_of_even heven
  have hP : 0 < p 0 := by
    by_contra! h
    have h0 : ∀ z, p z = 0 := fun z => le_antisymm ((hmax z).trans h) (hp.nonneg z)
    simp [h0] at h1
  have he : Tendsto (fun q : ℝ => (1 - q)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atBot_zero.comp ?_
    exact (tendsto_atBot_add_const_left atTop (1 : ℝ) tendsto_neg_atTop_atBot).congr
      fun q => by ring
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with q hq
    exact ha.trans_le (inv_le_entropyPow hq hP hp.nonneg hmax hint h1
      (hp.integrable_rpow heven hint hq) (hp.integrable_negMulLog heven hint))
  · have ha0 : 0 < a := (inv_pos.2 hP).trans ha
    have hab : a⁻¹ < p 0 := by rwa [inv_lt_comm₀ ha0 hP]
    obtain ⟨b, hb1, hb2⟩ := exists_between hab
    have hb0 : 0 < b := (inv_pos.2 ha0).trans hb1
    have hba : b⁻¹ < a := by rwa [inv_lt_comm₀ hb0 ha0]
    -- an interval around `0` on which `p > b`
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hc.eventually (lt_mem_nhds hb2))
    have hlu' : l < u := hlu.1.trans hlu.2
    have hlow : ∀ q : ℝ, 0 < q → (u - l) * b ^ q ≤ ∫ z, p z ^ q := by
      intro q hq
      have hiq := hp.integrable_rpow heven hint hq
      have h := setIntegral_ge_of_const_le (c := b ^ q) measurableSet_Ioo measure_Ioo_lt_top.ne
        (fun z hz => Real.rpow_le_rpow hb0.le (hsub hz).le hq.le) hiq.integrableOn
      rw [Real.volume_real_Ioo_of_le hlu'.le, smul_eq_mul] at h
      exact h.trans (setIntegral_le_integral hiq
        (ae_of_all _ fun z => Real.rpow_nonneg (hp.nonneg z) q))
    -- the upper bound and its limit
    set U : ℝ → ℝ := fun q => (u - l) ^ (1 - q)⁻¹ * b ^ (q * (1 - q)⁻¹) with hU
    have hqe : Tendsto (fun q : ℝ => q * (1 - q)⁻¹) atTop (𝓝 (-1)) := by
      have h := he.const_add (-1)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with q hq
      have : (1 - q) ≠ 0 := by linarith
      field_simp
      ring
    have hUlim : Tendsto U atTop (𝓝 b⁻¹) := by
      have h1' : Tendsto (fun q : ℝ => (u - l) ^ (1 - q)⁻¹) atTop (𝓝 1) := by
        have := ((Real.continuousAt_const_rpow (a := u - l) (b := 0)
          (by linarith)).tendsto).comp he
        rwa [Real.rpow_zero] at this
      have h2' : Tendsto (fun q : ℝ => b ^ (q * (1 - q)⁻¹)) atTop (𝓝 b⁻¹) := by
        have := ((Real.continuousAt_const_rpow (a := b) (b := -1) hb0.ne').tendsto).comp hqe
        rwa [Real.rpow_neg_one] at this
      simpa using h1'.mul h2'
    filter_upwards [hUlim.eventually (gt_mem_nhds hba), eventually_gt_atTop 1] with q hq hq1
    have hq0 : 0 < q := by linarith
    calc entropyPow q p = (∫ z, p z ^ q) ^ (1 - q)⁻¹ := by
          simp [entropyPow, hq1.ne']
      _ ≤ ((u - l) * b ^ q) ^ (1 - q)⁻¹ :=
          Real.rpow_le_rpow_of_nonpos (by have := sub_pos.2 hlu'; positivity) (hlow q hq0)
            (inv_nonpos.2 (by linarith))
      _ = U q := by
          rw [hU, Real.mul_rpow (sub_pos.2 hlu').le (Real.rpow_nonneg hb0.le _),
            ← Real.rpow_mul hb0.le]
      _ < a := hq

end Dens

variable {F : ℝ × ℝ → ℝ}

namespace IsEvenLogConcaveDensity

variable (hF : IsEvenLogConcaveDensity F)
include hF

/-- The essential supremum of an even log-concave marginal is its value at `0`. -/
theorem eLpNorm_top_lineDensity (t : ℝ) :
    (eLpNorm (lineDensity F t) ⊤ volume).toReal = lineDensity F t 0 := by
  rw [Dens.eLpNorm_top_eq_ofReal (hF.lineDensity_isLogConcave t) (hF.lineDensity_even t)
    (hF.integrable_lineDensity t) (hF.integral_lineDensity t),
    ENNReal.toReal_ofReal (hF.lineDensity_nonneg t 0)]

theorem entropyPowTop_lineDensity (t : ℝ) :
    entropyPowTop (lineDensity F t) = (lineDensity F t 0)⁻¹ := by
  rw [entropyPowTop, hF.eLpNorm_top_lineDensity t]

/-- `N_q → N_∞` as `q → ∞`. -/
theorem tendsto_entropyPow_atTop (t : ℝ) :
    Tendsto (fun q : ℝ => entropyPow q (lineDensity F t)) atTop
      (𝓝 (entropyPowTop (lineDensity F t))) := by
  rw [hF.entropyPowTop_lineDensity t]
  exact Dens.tendsto_entropyPow_atTop_of (hF.lineDensity_isLogConcave t) (hF.lineDensity_even t)
    (hF.integrable_lineDensity t) (hF.integral_lineDensity t)

end IsEvenLogConcaveDensity

theorem convexOn_entropyPowTop_lineDensity (hF : IsEvenLogConcaveDensity F) :
    ConvexOn ℝ univ (fun t => entropyPowTop (lineDensity F t)) :=
  ConvexOn.of_tendsto (f := fun (n : ℕ) t => entropyPow (n : ℝ) (lineDensity F t))
    ((eventually_ge_atTop 1).mono fun _ hn =>
      convexOn_entropyPow_lineDensity hF (Nat.cast_pos.2 hn))
    (fun t => (hF.tendsto_entropyPow_atTop t).comp tendsto_natCast_atTop_atTop)

/-- **The triangle inequality at `q = ∞`.** -/
theorem infinity_triangle (hF : IsEvenLogConcaveDensity F) :
    entropyPowTop (fun s => ∫ y, F (s - y, y)) ≤
      entropyPowTop (fun z => ∫ y, F (z, y)) + entropyPowTop (fun y => ∫ z, F (z, y)) := by
  have e1 : (fun s => ∫ y, F (s - y, y)) = lineDensity F 1 := by
    funext s; simp [lineDensity]
  have e0 : (fun z => ∫ y, F (z, y)) = lineDensity (vshear F) 0 :=
    funext fun z => (lineDensity_vshear_zero F z).symm
  have e1' : (fun y => ∫ z, F (z, y)) = lineDensity (vshear F) 1 :=
    funext fun y => (lineDensity_vshear_one F y).symm
  have hV := hF.vshear'
  refine le_of_tendsto_of_tendsto (e1 ▸ hF.tendsto_entropyPow_atTop 1)
    ((e0 ▸ hV.tendsto_entropyPow_atTop 0).add (e1' ▸ hV.tendsto_entropyPow_atTop 1)) ?_
  filter_upwards [eventually_gt_atTop 1] with q hq
  have h := renyi_triangle hF (by linarith : 0 < q) hq.ne'
  simpa only [entropyPow, hq.ne', ite_false] using h

end BNT
