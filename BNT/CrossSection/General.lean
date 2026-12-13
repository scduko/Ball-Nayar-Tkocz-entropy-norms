/-
# Cross-section bodies: integrability at `s = 0`, (1.4) without symmetry, and translates

Complements to `BNT/CrossSection.lean`.

* `integrableOn_log_sectionVolume_of_bounded` and `integrableOn_sectionVolume_rpow_of_bounded`:
  the logarithmic and power means are integrable on every positive-volume bounded Borel set.
* `crossSectionRadius_eq_of_ne_zero`: (1.4) for `s ≠ 0` holds for every bounded Borel set of
  positive volume; neither convexity nor symmetry is used.
* `sectionVolume_vadd`, `crossSectionRadius_vadd`, `crossSectionBody_vadd`: the cross-section body
  does not change when `K` is translated.
* `strictConvex_crossSectionBody_of_symm`: **Theorem 1.3** for a convex body symmetric about an
  arbitrary point.
-/
import BNT.CrossSection
import BNT.BestConst.Translate

open MeasureTheory Real Set
open scoped InnerProductSpace Pointwise

namespace BNT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At `s = 0` the radial function `crossSectionRadius 0 K u` is the exponential of the mean of
`log A_u(⟪u, X⟫)`. This integrand is integrable on `K`. -/
theorem integrableOn_log_sectionVolume_of_bounded {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {u : E} (hu : ‖u‖ = 1) :
    IntegrableOn (fun x => Real.log (sectionVolume K u ⟪u, x⟫_ℝ)) K := by
  have hAm : Measurable (sectionVolume K u) := CrossSection.measurable_sectionVolume hKm hu
  have hA0 : ∀ z, 0 ≤ sectionVolume K u z := CrossSection.sectionVolume_nonneg K u
  have hp0 : ∀ z, 0 ≤ sectionVolume K u z / (volume K).toReal := fun z =>
    div_nonneg (hA0 z) hV.le
  have hlaw := CrossSection.law_inner_uniformDensity hKm hKb hu
  have hpi := integrable_comp_sectionVolume (g := fun t => t / (volume K).toReal)
    hKm hKb hu (continuous_id.div_const _) (zero_div _)
  have hni := integrable_comp_sectionVolume (g := fun t => negMulLog (t / (volume K).toReal))
    hKm hKb hu (Real.continuous_negMulLog.comp (continuous_id.div_const _)) (by simp)
  have key : ∀ z, (sectionVolume K u z / (volume K).toReal) * Real.log (sectionVolume K u z) =
      Real.log (volume K).toReal * (sectionVolume K u z / (volume K).toReal) -
        negMulLog (sectionVolume K u z / (volume K).toReal) := by
    intro z
    rcases (hA0 z).eq_or_lt with h | h
    · simp [← h]
    · rw [negMulLog, Real.log_div h.ne' hV.ne']
      ring
  have hint : Integrable fun z =>
      (sectionVolume K u z / (volume K).toReal) * Real.log (sectionVolume K u z) := by
    simp_rw [key]
    exact (hpi.const_mul _).sub hni
  have h1 : Integrable (fun z => Real.log (sectionVolume K u z))
      (volume.withDensity fun z =>
        ENNReal.ofReal (sectionVolume K u z / (volume K).toReal)) := by
    rw [integrable_withDensity_iff_integrable_smul' (hAm.div_const _).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hp0 z), smul_eq_mul]
  rw [← hlaw] at h1
  have h2 : Integrable (fun x => Real.log (sectionVolume K u ⟪u, x⟫_ℝ))
      (lawOf (uniformDensity K)) :=
    (integrable_map_measure (Real.measurable_log.comp hAm).aestronglyMeasurable
      (HigherDim.measurable_inner_left u).aemeasurable).1 h1
  have hUm : Measurable (uniformDensity K) := measurable_const.indicator hKm
  rw [lawOf, integrable_withDensity_iff_integrable_smul' hUm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
  have h3 : Integrable (K.indicator fun x => Real.log (sectionVolume K u ⟪u, x⟫_ℝ)) := by
    refine (h2.const_mul (volume K).toReal).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ K
    · have e : uniformDensity K x = (volume K).toReal⁻¹ := by simp [uniformDensity, hx]
      simp only [Set.indicator_of_mem hx, e, ENNReal.toReal_ofReal (inv_nonneg.2 hV.le),
        smul_eq_mul, mul_inv_cancel_left₀ hV.ne']
    · have e : uniformDensity K x = 0 := by simp [uniformDensity, hx]
      simp only [Set.indicator_of_notMem hx, e, ENNReal.ofReal_zero, ENNReal.toReal_zero,
        zero_smul, mul_zero]
  exact (integrable_indicator_iff hKm).1 h3

/-- Integrability of the logarithmic section volume for a centrally symmetric body. -/
theorem integrableOn_log_sectionVolume {K : Set E} (hK : IsSymmConvexBody K) {u : E}
    (hu : ‖u‖ = 1) :
    IntegrableOn (fun x => Real.log (sectionVolume K u ⟪u, x⟫_ℝ)) K :=
  integrableOn_log_sectionVolume_of_bounded hK.2.1.measurableSet hK.2.1.isBounded
    (ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne) hu

/-- The power mean uses an integrable function on the body, including for negative orders. -/
theorem integrableOn_sectionVolume_rpow_of_bounded {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {s : ℝ} (hs : -1 < s)
    {u : E} (hu : ‖u‖ = 1) : IntegrableOn (fun x => sectionVolume K u ⟪u, x⟫_ℝ ^ s) K := by
  have hq : 0 < 1 + s := by linarith
  have hpos := (sectionVolume_rpow_integrable_pos hKm hKb hV hu hq).2
  have hm := CrossSection.mean_comp_inner hKm hKb hu
    ((CrossSection.measurable_sectionVolume hKm hu).pow_const s)
  have hprod (z : ℝ) : sectionVolume K u z ^ s * (sectionVolume K u z / (volume K).toReal) =
      sectionVolume K u z ^ (1 + s) / (volume K).toReal := by
    rw [Real.rpow_add' (CrossSection.sectionVolume_nonneg K u z) hq.ne', Real.rpow_one]
    ring
  simp_rw [hprod] at hm
  rw [integral_div] at hm
  by_contra h
  rw [integral_undef h, mul_zero] at hm
  exact (div_pos hpos hV).ne' hm.symm


-- Keep the original named hypothesis for callers of the nonzero-order form.
set_option linter.unusedVariables false in
/-- **(1.4)** for `s ≠ 0`, without symmetry or convexity: for every bounded Borel set `K` of
positive volume, `ρ_{𝒞_s K}(u) = |K| / N_{1+s,X}(u)` for unit `u` and `-1 < s`, `s ≠ 0`. -/
theorem crossSectionRadius_eq_of_ne_zero {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {s : ℝ} (hs : -1 < s)
    (hs0 : s ≠ 0) {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u :=
  crossSectionRadius_eq_of_bounded hKm hKb hV hs hu

/-! ### Translates -/

/-- The sections of a translate: `A_u^{a + K}(z) = A_u^K(z - ⟪u, a⟫)` for a unit vector `u`. -/
theorem sectionVolume_vadd (K : Set E) (a : E) {u : E} (hu : ‖u‖ = 1) (z : ℝ) :
    sectionVolume (a +ᵥ K) u z = sectionVolume K u (z - ⟪u, a⟫_ℝ) := by
  have ha : a - ⟪u, a⟫_ℝ • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  let a' : (ℝ ∙ u)ᗮ := ⟨_, ha⟩
  have hset : {w : (ℝ ∙ u)ᗮ | z • u + (w : E) ∈ a +ᵥ K} =
      (fun w => w + -a') ⁻¹' {w : (ℝ ∙ u)ᗮ | (z - ⟪u, a⟫_ℝ) • u + (w : E) ∈ K} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add]
    have e : -a + (z • u + (w : E)) = (z - ⟪u, a⟫_ℝ) • u + ((w + -a' : (ℝ ∙ u)ᗮ) : E) := by
      simp only [Submodule.coe_add, Submodule.coe_neg, a']
      module
    rw [e]
  unfold sectionVolume
  rw [hset, measure_preimage_add_right]

/-- Change of variables `x = a + y` in an integral over the translate `a + K` of a function of the
section volume `A_u^{a + K}(⟪u, x⟫)`. -/
theorem setIntegral_vadd_comp_sectionVolume (K : Set E) (a : E) {u : E} (hu : ‖u‖ = 1)
    (g : ℝ → ℝ) :
    ∫ x in a +ᵥ K, g (sectionVolume (a +ᵥ K) u ⟪u, x⟫_ℝ) =
      ∫ y in K, g (sectionVolume K u ⟪u, y⟫_ℝ) := by
  have himg : a +ᵥ K = (fun y => a + y) '' K := by
    rw [← Set.image_vadd]
    rfl
  rw [himg, (measurePreserving_add_left volume a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding, ← himg]
  have e : ∀ y, g (sectionVolume (a +ᵥ K) u ⟪u, a + y⟫_ℝ) = g (sectionVolume K u ⟪u, y⟫_ℝ) :=
    fun y => by rw [sectionVolume_vadd K a hu, inner_add_right, add_sub_cancel_left]
  simp only [e]

/-- The radial function of the cross-section body is invariant under translations of `K`. -/
theorem crossSectionRadius_vadd (s : ℝ) (K : Set E) (a : E) {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s (a +ᵥ K) u = crossSectionRadius s K u := by
  have hv : volume (a +ᵥ K) = volume K := measure_vadd volume a K
  unfold crossSectionRadius
  rw [hv, setIntegral_vadd_comp_sectionVolume K a hu Real.log,
    setIntegral_vadd_comp_sectionVolume K a hu (fun r => r ^ s)]

/-- The cross-section body is invariant under translations of `K`. -/
theorem crossSectionBody_vadd (s : ℝ) (K : Set E) (a : E) :
    crossSectionBody s (a +ᵥ K) = crossSectionBody s K := by
  ext x
  simp only [crossSectionBody, Set.mem_ofPred_eq]
  by_cases hx : x = 0
  · simp only [hx, true_or]
  · have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    rw [crossSectionRadius_vadd s K a hunit]

/-- **Theorem 1.3** for a translate of an origin-symmetric convex body. -/
theorem strictConvex_crossSectionBody_vadd {K : Set E} (hK : IsSymmConvexBody K) (a : E) {s : ℝ}
    (hs : -1 < s) : StrictConvex ℝ (crossSectionBody s (a +ᵥ K)) := by
  rw [crossSectionBody_vadd]
  exact strictConvex_crossSectionBody hK hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex body symmetric about the point `a`, translated by `-a`, is an origin-symmetric
convex body. -/
theorem isSymmConvexBody_neg_vadd {K : Set E} (hKc : Convex ℝ K) (hKk : IsCompact K)
    (hKi : (interior K).Nonempty) {a : E} (ha : ∀ x, a + x ∈ K → a - x ∈ K) :
    IsSymmConvexBody (-a +ᵥ K) := by
  have hmem : ∀ x, x ∈ -a +ᵥ K ↔ a + x ∈ K := fun x => by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
  refine ⟨hKc.vadd (-a), hKk.vadd (-a), ?_, fun x hx => ?_⟩
  · rw [interior_vadd]
    exact hKi.vadd_set
  · rw [hmem] at hx ⊢
    simpa only [sub_eq_add_neg] using ha x hx

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A set is the translate by `a` of its translate by `-a`. -/
theorem vadd_neg_vadd_eq (K : Set E) (a : E) : a +ᵥ (-a +ᵥ K) = K := by
  rw [vadd_vadd, add_neg_cancel, zero_vadd]

/-- **Theorem 1.3** for a convex body symmetric about an arbitrary point `a`: the cross-section
body `𝒞_s K` is strictly convex for every `-1 < s < ∞`. -/
theorem strictConvex_crossSectionBody_of_symm {K : Set E} (hKc : Convex ℝ K) (hKk : IsCompact K)
    (hKi : (interior K).Nonempty) {a : E} (ha : ∀ x, a + x ∈ K → a - x ∈ K) {s : ℝ}
    (hs : -1 < s) : StrictConvex ℝ (crossSectionBody s K) := by
  have h := strictConvex_crossSectionBody_vadd (isSymmConvexBody_neg_vadd hKc hKk hKi ha) a hs
  rwa [vadd_neg_vadd_eq] at h

/-- **(1.4)** for a convex body symmetric about an arbitrary point and every `-1 < s < ∞`,
including `s = 0`. -/
theorem crossSectionRadius_eq_of_symm {K : Set E} (hKc : Convex ℝ K) (hKk : IsCompact K)
    (hKi : (interior K).Nonempty) {a : E} (ha : ∀ x, a + x ∈ K → a - x ∈ K) {s : ℝ}
    (hs : -1 < s) {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u := by
  have hK₀ := isSymmConvexBody_neg_vadd hKc hKk hKi ha
  have h := crossSectionRadius_eq hK₀ hs hu
  have hv : volume (a +ᵥ (-a +ᵥ K)) = volume (-a +ᵥ K) := measure_vadd volume a _
  rw [← crossSectionRadius_vadd s _ a hu, ← hv,
    ← (hK₀.isEvenLogConcaveDensityOn.translate_eq a (1 + s) u).1, ← uniformDensity_vadd,
    vadd_neg_vadd_eq] at h
  exact h

end BNT
