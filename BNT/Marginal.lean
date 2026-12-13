/-
# Marginal (line) densities of even log-concave planar densities
-/
import BNT.Prekopa
import BNT.Scaling

open MeasureTheory Real Set

namespace BNT

/-- The shear `(z, y) ↦ (z - t y, y)` preserves Lebesgue measure on `ℝ²`. -/
lemma measurePreserving_shearMap (t : ℝ) :
    MeasurePreserving (fun x : ℝ × ℝ => (x.1 - t * x.2, x.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  have h : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - t * p.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun a y => y - t * a)
      (measurable_snd.sub (measurable_const.mul measurable_fst))
      (ae_of_all _ fun a => (measurePreserving_sub_right volume (t * a)).map_eq)
  exact (Measure.measurePreserving_swap.comp h).comp Measure.measurePreserving_swap

/-- The shear `(z, y) ↦ (z, y + z)` preserves Lebesgue measure on `ℝ²`. -/
lemma measurePreserving_vshearMap :
    MeasurePreserving (fun x : ℝ × ℝ => (x.1, x.2 + x.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact measurePreserving_prod_add_right volume volume

/-- Integrals over `ℝ²` are invariant under a measure-preserving change of variables. -/
lemma integral_comp_of_measurePreserving {f : ℝ × ℝ → ℝ × ℝ}
    (hf : MeasurePreserving f volume volume) {G : ℝ × ℝ → ℝ} (hG : Integrable G) :
    ∫ x, G (f x) = ∫ x, G x := by
  rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hG.aestronglyMeasurable),
    hf.map_eq]

/-- If a log-concave planar function has positive finite integral, then each of its sections
`y ↦ G (z, y)` has finite integral. -/
lemma IsLogConcave.lintegral_section_lt_top {G : ℝ × ℝ → ℝ} (hG : IsLogConcave G)
    (hint : Integrable G) (hpos : 0 < ∫ x, G x) (z : ℝ) :
    ∫⁻ y, ENNReal.ofReal (G (z, y)) < ⊤ := by
  set g : ℝ → ENNReal := fun z => ∫⁻ y, ENNReal.ofReal (G (z, y)) with hg_def
  have hnn : ∀ z y : ℝ, 0 ≤ G (z, y) := fun z y => hG.nonneg _
  -- Prékopa–Leindler for the sections
  have hPL : ∀ z0 z1 θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      g z0 ^ (1 - θ) * g z1 ^ θ ≤ g ((1 - θ) * z0 + θ * z1) := by
    intro z0 z1 θ hθ0 hθ1
    exact prekopa_leindler (f := fun y => G (z0, y)) (g := fun y => G (z1, y))
      (h := fun y => G ((1 - θ) * z0 + θ * z1, y)) (hnn z0) (hnn z1) (hnn _)
      (hG.section_snd z0).measurable (hG.section_snd z1).measurable
      (hG.section_snd _).measurable hθ0 hθ1 (fun y y' => by
        have := hG.2 (z0, y) (z1, y') θ hθ0 hθ1
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this)
  -- total mass
  have htot : ∫⁻ w, g w = ENNReal.ofReal (∫ x, G x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => hG.nonneg x)]
    have hm : AEMeasurable (fun x => ENNReal.ofReal (G x)) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [Measure.volume_eq_prod, lintegral_prod _ hm]
  have htot_ne_top : ∫⁻ w, g w ≠ ⊤ := by rw [htot]; exact ENNReal.ofReal_ne_top
  have htot_ne_zero : ∫⁻ w, g w ≠ 0 := by rw [htot]; exact (ENNReal.ofReal_pos.2 hpos).ne'
  by_contra hz
  rw [not_lt, top_le_iff] at hz
  change g z = ⊤ at hz
  -- some other section has positive mass
  obtain ⟨z1, hz1, hgz1⟩ : ∃ z1, z1 ≠ z ∧ g z1 ≠ 0 := by
    by_contra! h
    apply htot_ne_zero
    rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with w hw
    exact h w hw
  -- `g = ⊤` on the open segment between `z` and `z1`
  have hseg : ∀ w ∈ openSegment ℝ z z1, g w = ⊤ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have h1 := hPL z z1 b hb.le (by linarith)
    have ha' : 1 - b = a := by linarith
    rw [ha', hz, ENNReal.top_rpow_of_pos ha, ENNReal.top_mul] at h1
    · rw [eq_top_iff]
      convert h1 using 2
    · rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h0, _⟩ | ⟨_, h0⟩)
      exacts [hgz1 h0, by linarith]
  apply htot_ne_top
  rw [openSegment_eq_Ioo' hz1.symm] at hseg
  rw [eq_top_iff]
  calc (⊤ : ENNReal) = ∫⁻ _ in Ioo (min z z1) (max z z1), ⊤ := by
        rw [setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul]
        rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
        exact min_lt_max.2 hz1.symm
    _ = ∫⁻ w in Ioo (min z z1) (max z z1), g w :=
        (setLIntegral_congr_fun measurableSet_Ioo fun w hw => (hseg w hw).symm)
    _ ≤ ∫⁻ w, g w := setLIntegral_le_lintegral _ _

/-- Each section of a log-concave planar function with positive finite integral is integrable. -/
lemma IsLogConcave.integrable_section_of_integral_pos {G : ℝ × ℝ → ℝ} (hG : IsLogConcave G)
    (hint : Integrable G) (hpos : 0 < ∫ x, G x) (z : ℝ) : Integrable (fun y => G (z, y)) :=
  ⟨(hG.section_snd z).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hG.nonneg _)).2
      (hG.lintegral_section_lt_top hint hpos z)⟩

namespace IsEvenLogConcaveDensity

variable {F : ℝ × ℝ → ℝ}

lemma shear' (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    IsEvenLogConcaveDensity (shear t F) := by
  have hmp := measurePreserving_shearMap t
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hF.logConcave.comp_linearMap
      ((LinearMap.fst ℝ ℝ ℝ - t • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ))
    convert this using 1
    funext x
    simp [shear]
  · exact hmp.integrable_comp_of_integrable hF.integrable
  · rw [← hF.integral_eq_one]
    exact integral_comp_of_measurePreserving hmp hF.integrable
  · intro x
    simp only [shear, Prod.fst_neg, Prod.snd_neg]
    rw [← hF.even (x.1 - t * x.2, x.2)]
    congr 1
    ext <;> simp; ring

lemma vshear' (hF : IsEvenLogConcaveDensity F) : IsEvenLogConcaveDensity (vshear F) := by
  have hmp := measurePreserving_vshearMap
  refine ⟨?_, ?_, ?_, vshear_even hF.even⟩
  · have := hF.logConcave.comp_linearMap
      ((LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ + LinearMap.fst ℝ ℝ ℝ))
    convert this using 1
    funext x
    simp [vshear]
  · exact hmp.integrable_comp_of_integrable hF.integrable
  · rw [← hF.integral_eq_one]
    exact integral_comp_of_measurePreserving hmp hF.integrable

/-- Every line section of an even log-concave planar probability density is integrable. -/
lemma integrable_section (hF : IsEvenLogConcaveDensity F) (t z : ℝ) :
    Integrable (fun y => F (z - t * y, y)) := by
  have h := hF.shear' t
  exact h.logConcave.integrable_section_of_integral_pos h.integrable
    (by rw [h.integral_eq_one]; exact one_pos) z

lemma lineDensity_nonneg (hF : IsEvenLogConcaveDensity F) (t z : ℝ) :
    0 ≤ lineDensity F t z :=
  integral_nonneg fun _ => hF.logConcave.nonneg _

lemma integrable_lineDensity (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    Integrable (lineDensity F t) := by
  have h := (hF.shear' t).integrable
  rw [Measure.volume_eq_prod] at h
  exact h.integral_prod_left

lemma integral_lineDensity (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    ∫ z, lineDensity F t z = 1 := by
  have h := (hF.shear' t).integrable
  rw [Measure.volume_eq_prod] at h
  rw [← (hF.shear' t).integral_eq_one, Measure.volume_eq_prod, integral_prod _ h]
  rfl

lemma lineDensity_even (hF : IsEvenLogConcaveDensity F) (t z : ℝ) :
    lineDensity F t (-z) = lineDensity F t z := by
  simp only [lineDensity]
  rw [← integral_neg_eq_self]
  congr 1
  funext y
  rw [← hF.even]
  congr 1
  ext <;> simp
  ring

lemma lineDensity_isLogConcave (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    IsLogConcave (lineDensity F t) := by
  have h := (hF.shear' t).logConcave.integral_snd (fun z => by
    simpa [shear] using hF.integrable_section t z)
  simp only [shear] at h
  exact h

end IsEvenLogConcaveDensity

end BNT
