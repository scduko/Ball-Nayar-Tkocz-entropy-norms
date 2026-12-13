/-
# Cross-section bodies (Theorem 1.3)

Let `K` be a convex body in a finite-dimensional inner product space `E`, and for a unit vector
`u` let `A_u(z)` be the volume of the hyperplane section `K ∩ {x : ⟪u, x⟫ = z}`. The
`s`-cross-section body `𝒞_s K`, `-1 < s < ∞`, has radial function the power mean of order `s` of
`T = A_u(⟪u, X⟫)` for `X` uniform on `K`. Since `⟪u, X⟫` has density `A_u / |K|`, (1.4) gives
`ρ_{𝒞_s K}(u) = |K| / N_{1+s,X}(u)`, so that `𝒞_s K = |K| · {v : N_{1+s,X}(v) ≤ 1}`. For a
centrally symmetric `K` this is strictly convex (Theorem 1.3).

Equation (1.4) holds for every bounded Borel set of positive volume. The proof bounds the
section volume and its support and treats the geometric mean directly at `s = 0`. The norm
and strict convexity results specialize to centrally symmetric convex bodies. Translations
and integrability of the power and logarithmic means on the body are in
`BNT/CrossSection/General.lean`.

* `BNT.CrossSection.law_inner_uniformDensity` : Cavalieri's formula in the orthogonal coordinates
  `x = w + z u`, `w ∈ uᗮ` (TauCeti's `TauCeti.volume_sep_inner_mem_eq_setLIntegral`): the law of
  `⟪u, X⟫` is `(A_u / |K|) dz`.
* `BNT.CrossSection.mean_comp_inner` : `E g(⟪u, X⟫) = ∫ g A_u / |K|` for measurable `g`.
* `BNT.crossSectionRadius_eq` : (1.4), for origin-symmetric `K`. For `s ≠ 0` this is the identity
  `A_u^s · A_u = A_u^{1+s}`; for `s = 0` one averages `log A_u = log |K| + log p_u` against
  `p_u = A_u / |K|`.
* `BNT.crossSectionBody_eq`, `BNT.strictConvex_crossSectionBody` : homogeneity and Theorem 1.3.
-/
import BNT.BestConst.Bridge

open MeasureTheory Real Set
open scoped InnerProductSpace Pointwise

namespace BNT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The volume `A_u(z)` of the section of `K` by the hyperplane `{x : ⟪u, x⟫ = z ‖u‖²}`
orthogonal to `u`, measured in the hyperplane `uᗮ`. For a unit vector `u` this is the section
`{x : ⟪u, x⟫ = z}`. -/
noncomputable def sectionVolume (K : Set E) (u : E) (z : ℝ) : ℝ :=
  (volume {w : (ℝ ∙ u)ᗮ | z • u + (w : E) ∈ K}).toReal

/-- The radial function of the `s`-cross-section body in the direction of the unit vector `u`:
the power mean of order `s` of the section volume `A_u(⟪u, X⟫)`, `X` uniform on `K`. -/
noncomputable def crossSectionRadius (s : ℝ) (K : Set E) (u : E) : ℝ :=
  if s = 0 then Real.exp ((volume K).toReal⁻¹ * ∫ x in K, Real.log (sectionVolume K u ⟪u, x⟫_ℝ))
  else ((volume K).toReal⁻¹ * ∫ x in K, sectionVolume K u ⟪u, x⟫_ℝ ^ s) ^ s⁻¹

/-- The `s`-cross-section body `𝒞_s K`: the star body with radial function
`crossSectionRadius s K`. -/
def crossSectionBody (s : ℝ) (K : Set E) : Set E :=
  {x | x = 0 ∨ ‖x‖ ≤ crossSectionRadius s K (‖x‖⁻¹ • x)}

/-! ### The law of a projection of a uniform point -/

namespace CrossSection

variable {K : Set E} {u : E}

lemma sectionVolume_nonneg (K : Set E) (u : E) (z : ℝ) : 0 ≤ sectionVolume K u z :=
  ENNReal.toReal_nonneg

lemma sectionVolume_eq (K : Set E) (u : E) (z : ℝ) :
    sectionVolume K u z = (volume {y : (ℝ ∙ u)ᗮ | (y : E) + z • u ∈ K}).toReal := by
  have h : ∀ w : (ℝ ∙ u)ᗮ, z • u + (w : E) = (w : E) + z • u := fun w => add_comm _ _
  simp only [sectionVolume, h]

/-- The section volumes of a Borel set along a unit vector are a measurable function of the
height. -/
lemma measurable_sectionVolume (hK : MeasurableSet K) (hu : ‖u‖ = 1) :
    Measurable (sectionVolume K u) := by
  have h := (TauCeti.measurable_volume_hyperplaneSection u hu hK).ennreal_toReal
  have e : sectionVolume K u = fun z => (volume {y : (ℝ ∙ u)ᗮ | (y : E) + z • u ∈ K}).toReal :=
    funext (sectionVolume_eq K u)
  rw [e]
  exact h

/-- The sections of a bounded set have finite volume. -/
lemma ofReal_sectionVolume (hK : Bornology.IsBounded K) (u : E) (z : ℝ) :
    ENNReal.ofReal (sectionVolume K u z) = volume {y : (ℝ ∙ u)ᗮ | (y : E) + z • u ∈ K} := by
  rw [sectionVolume_eq, ENNReal.ofReal_toReal (hK.volume_hyperplaneSection_lt_top u z).ne]

/-- For a unit vector `u`, the law of `⟪u, X⟫`, `X` uniform on `K`, has density `A_u / |K|`
(Cavalieri's formula). -/
lemma law_inner_uniformDensity (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (hu : ‖u‖ = 1) :
    (lawOf (uniformDensity K)).map (fun x => ⟪u, x⟫_ℝ) =
      volume.withDensity fun z => ENNReal.ofReal (sectionVolume K u z / (volume K).toReal) := by
  have hm := HigherDim.measurable_inner_left u
  ext B hB
  have h1 : (fun x => ENNReal.ofReal (uniformDensity K x)) =
      K.indicator fun _ => ENNReal.ofReal (volume K).toReal⁻¹ := by
    funext x
    by_cases hx : x ∈ K <;> simp [uniformDensity, hx]
  have h2 : (fun z => ENNReal.ofReal (sectionVolume K u z / (volume K).toReal)) =
      fun z => ENNReal.ofReal (volume K).toReal⁻¹ *
        volume {y : (ℝ ∙ u)ᗮ | (y : E) + z • u ∈ K} := by
    funext z
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 ENNReal.toReal_nonneg),
      ofReal_sectionVolume hKb]
  rw [Measure.map_apply hm hB, lawOf, withDensity_apply _ (hm hB), withDensity_apply _ hB, h1, h2,
    lintegral_const_mul _ (TauCeti.measurable_volume_hyperplaneSection u hu hKm),
    ← TauCeti.volume_sep_inner_mem_eq_setLIntegral u hu hKm.nullMeasurableSet hB,
    setLIntegral_indicator hKm, setLIntegral_const]
  rfl

/-- `E g(⟪w, X⟫) = ∫ g p` for measurable `g` when `⟪w, X⟫` has density `p`. -/
lemma integral_comp_inner_mul_of_measurable {f : E → ℝ} {w : E} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {p : ℝ → ℝ} (hpm : Measurable p) (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s))
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, g ⟪w, x⟫_ℝ * f x = ∫ s, g s * p s := by
  have h1 : ∫ x, g ⟪w, x⟫_ℝ * f x = ∫ x, g ⟪w, x⟫_ℝ ∂(lawOf f) := by
    rw [lawOf, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]
  rw [h1, ← integral_map (HigherDim.measurable_inner_left w).aemeasurable hg.aestronglyMeasurable,
    h, integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (hp0 s), smul_eq_mul, mul_comm]

/-- The mean of `g(⟪u, X⟫)`, `X` uniform on `K`, is the integral of `g` against the density
`A_u / |K|`. -/
lemma mean_comp_inner (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K) (hu : ‖u‖ = 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (volume K).toReal⁻¹ * ∫ x in K, g ⟪u, x⟫_ℝ =
      ∫ z, g z * (sectionVolume K u z / (volume K).toReal) := by
  rw [← integral_comp_inner_mul_of_measurable (f := uniformDensity K)
    (measurable_const.indicator hKm)
    (fun x => indicator_nonneg (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) x)
    ((measurable_sectionVolume hKm hu).div_const _)
    (fun z => div_nonneg (sectionVolume_nonneg K u z) ENNReal.toReal_nonneg)
    (law_inner_uniformDensity hKm hKb hu) hg, ← integral_indicator hKm, ← integral_const_mul]
  congr 1
  funext x
  by_cases hx : x ∈ K <;> simp [uniformDensity, hx, mul_comm]

end CrossSection

open CrossSection

/-- For a unit vector `u`, the projection `⟪u, X⟫` of a uniform point of `K` has density
`A_u / |K|`. -/
theorem projDensity_uniformDensity_ae {K : Set E} (hK : IsSymmConvexBody K) {u : E}
    (hu : ‖u‖ = 1) :
    projDensity (uniformDensity K) u =ᵐ[volume] fun z => sectionVolume K u z / (volume K).toReal :=
  HigherDim.projDensity_ae_eq ((measurable_sectionVolume hK.2.1.measurableSet hu).div_const _)
    (fun z => div_nonneg (sectionVolume_nonneg K u z) ENNReal.toReal_nonneg)
    (law_inner_uniformDensity hK.2.1.measurableSet hK.2.1.isBounded hu)

/-- A continuous function vanishing at zero is integrable when composed with the section
volumes of a bounded Borel set. Both the heights and the section volumes have uniform bounds. -/
theorem integrable_comp_sectionVolume {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) {u : E} (hu : ‖u‖ = 1) {g : ℝ → ℝ}
    (hg : Continuous g) (hg0 : g 0 = 0) : Integrable fun z => g (sectionVolume K u z) := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall (0 : E)
  let ball := Metric.closedBall (0 : (ℝ ∙ u)ᗮ) R
  have hfinite : volume ball ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  have bounds {z : ℝ} {w : (ℝ ∙ u)ᗮ} (hw : z • u + (w : E) ∈ K) :
      |z| ≤ R ∧ w ∈ ball := by
    have hx : ‖z • u + (w : E)‖ ≤ R := by simpa using hR hw
    have horth : ⟪u, (w : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    have hzu : ⟪z • u, (w : E)⟫_ℝ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z • u) (w : E)
      hzu
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hsq
    constructor
    · nlinarith [sq_nonneg ‖(w : E)‖, abs_nonneg z, norm_nonneg (z • u + (w : E))]
    · change dist w 0 ≤ R
      rw [dist_zero_right]
      change ‖(w : E)‖ ≤ R
      nlinarith [sq_nonneg |z|, norm_nonneg (w : E), norm_nonneg (z • u + (w : E))]
  have hA (z : ℝ) : sectionVolume K u z ≤ (volume ball).toReal :=
    ENNReal.toReal_mono hfinite (measure_mono fun w hw => (bounds hw).2)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (α := ℝ) (a := 0) (b := (volume ball).toReal)).exists_bound_of_continuousOn
      hg.continuousOn
  have hi : IntegrableOn (fun z => g (sectionVolume K u z)) (Icc (-R) R) :=
    Measure.integrableOn_of_bounded (by simp) (hg.measurable.comp
      (CrossSection.measurable_sectionVolume hKm hu)).aestronglyMeasurable
      (ae_of_all _ fun z => hC _ ⟨CrossSection.sectionVolume_nonneg K u z, hA z⟩)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro z hz
  have hempty : {w : (ℝ ∙ u)ᗮ | z • u + (w : E) ∈ K} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hz (abs_le.mp (bounds hw).1)
  simp [sectionVolume, hempty, hg0]

/-- The section formula for the constant function normalizes the projected density. -/
theorem integral_sectionVolume_div {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {u : E} (hu : ‖u‖ = 1) :
    (∫ z, sectionVolume K u z / (volume K).toReal) = 1 := by
  have h := CrossSection.mean_comp_inner (g := fun _ => (1 : ℝ)) hKm hKb hu measurable_const
  simpa [measureReal_def, hV.ne'] using h.symm

/-- For a positive-volume bounded Borel set, every positive power of its section volume has
a finite, strictly positive integral. -/
theorem sectionVolume_rpow_integrable_pos {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {u : E} (hu : ‖u‖ = 1)
    {q : ℝ} (hq : 0 < q) :
    (Integrable fun z => sectionVolume K u z ^ q) ∧ 0 < ∫ z, sectionVolume K u z ^ q := by
  have hqInt := integrable_comp_sectionVolume hKm hKb hu
    (Real.continuous_rpow_const hq.le) (Real.zero_rpow hq.ne')
  refine ⟨hqInt, (integral_pos_iff_support_of_nonneg
    (fun z => Real.rpow_nonneg (CrossSection.sectionVolume_nonneg K u z) _) hqInt).2 ?_⟩
  have hpInt := integrable_comp_sectionVolume hKm hKb hu
    (continuous_id.div_const (volume K).toReal) (zero_div _)
  have hp := (integral_pos_iff_support_of_nonneg
    (fun z => div_nonneg (CrossSection.sectionVolume_nonneg K u z) hV.le) hpInt).1
    (show 0 < ∫ z, sectionVolume K u z / (volume K).toReal by
      rw [integral_sectionVolume_div hKm hKb hV hu]; exact zero_lt_one)
  refine hp.trans_le (measure_mono fun z hz => ?_)
  have hzA : sectionVolume K u z ≠ 0 := fun h => hz (by simp [h])
  exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (CrossSection.sectionVolume_nonneg K u z) hzA.symm)
    q).ne'

/-- The section-volume radius of a positive-volume bounded Borel set is its volume divided
by the entropy exponential of the projection. This includes the geometric mean at `s = 0`. -/
theorem crossSectionRadius_eq_of_bounded {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {s : ℝ} (hs : -1 < s)
    {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u := by
  have hp1 := integral_sectionVolume_div hKm hKb hV hu
  have hpi := integrable_comp_sectionVolume (g := fun t => t / (volume K).toReal)
    hKm hKb hu (continuous_id.div_const _) (zero_div _)
  have hni := integrable_comp_sectionVolume (g := fun t => negMulLog (t / (volume K).toReal))
    hKm hKb hu (Real.continuous_negMulLog.comp (continuous_id.div_const _)) (by simp)
  have hA0 : ∀ z, 0 ≤ sectionVolume K u z := sectionVolume_nonneg K u
  have hAm : Measurable (sectionVolume K u) := measurable_sectionVolume hKm hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hp0 : ∀ z, 0 ≤ sectionVolume K u z / (volume K).toReal := fun z =>
    div_nonneg (hA0 z) hV.le
  have hlaw := law_inner_uniformDensity hKm hKb hu
  rw [HigherDim.entropyNorm_eq_of_law hu0 (hAm.div_const _) hp0 hlaw]
  generalize hVdef : (volume K).toReal = V at *
  generalize hAdef : sectionVolume K u = A at *
  by_cases hs0 : s = 0
  · subst hs0
    simp only [crossSectionRadius, ↓reduceIte, add_zero, entropyPow, hVdef, hAdef]
    have hmean := mean_comp_inner hKm hKb hu (Real.measurable_log.comp hAm)
    simp only [Function.comp_apply, hVdef, hAdef] at hmean
    rw [hmean]
    have key : ∀ z, Real.log (A z) * (A z / V) =
        Real.log V * (A z / V) - negMulLog (A z / V) := by
      intro z
      rcases (hA0 z).eq_or_lt with h | h
      · simp [← h]
      · rw [negMulLog, Real.log_div h.ne' hV.ne']
        ring
    have e1 : ∫ z, Real.log (A z) * (A z / V) = Real.log V - ∫ z, negMulLog (A z / V) := by
      simp_rw [key]
      rw [integral_sub (hpi.const_mul _) hni, integral_const_mul, hp1, mul_one]
    rw [e1, Real.exp_sub, Real.exp_log hV]
  · have hs1 : (1 : ℝ) + s ≠ 1 := by simpa using hs0
    have hs2 : (1 : ℝ) + s ≠ 0 := by linarith
    simp only [crossSectionRadius, hs0, ↓reduceIte, entropyPow, hs1, hVdef, hAdef]
    have hmean := mean_comp_inner hKm hKb hu (hAm.pow_const s)
    simp only [hVdef, hAdef] at hmean
    rw [hmean]
    set I := ∫ z, A z ^ (1 + s) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun z => Real.rpow_nonneg (hA0 z) _
    have e1 : ∫ z, A z ^ s * (A z / V) = V⁻¹ * I := by
      rw [hI, ← integral_const_mul]
      congr 1
      funext z
      rw [Real.rpow_add' (hA0 z) hs2, Real.rpow_one]
      ring
    have e2 : ∫ z, (A z / V) ^ (1 + s) = I / V ^ (1 + s) := by
      rw [hI, ← integral_div]
      congr 1
      funext z
      rw [Real.div_rpow (hA0 z) hV.le]
    have e3 : (1 - (1 + s))⁻¹ = -s⁻¹ := by
      rw [show 1 - (1 + s) = -s by ring, inv_neg]
    have hVs : 0 < V ^ (1 + s) := Real.rpow_pos_of_pos hV _
    have e4 : (V ^ (1 + s)) ^ s⁻¹ = V ^ s⁻¹ * V := by
      rw [← Real.rpow_mul hV.le, show (1 + s) * s⁻¹ = s⁻¹ + 1 by field_simp,
        Real.rpow_add hV, Real.rpow_one]
    have hVs' : 0 < V ^ s⁻¹ := Real.rpow_pos_of_pos hV _
    rw [e1, e2, e3, Real.rpow_neg (div_nonneg hI0 hVs.le), div_inv_eq_mul,
      Real.div_rpow hI0 hVs.le, e4, Real.mul_rpow (inv_nonneg.2 hV.le) hI0, Real.inv_rpow hV.le]
    field_simp

/-- **(1.4)** for an origin-symmetric convex body. -/
theorem crossSectionRadius_eq {K : Set E} (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s) {u : E}
    (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u :=
  crossSectionRadius_eq_of_bounded hK.2.1.measurableSet hK.2.1.isBounded
    (ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne) hs hu

/-- `𝒞_s K = |K| · {v : N_{1+s,X}(v) ≤ 1}`. -/
theorem crossSectionBody_eq {K : Set E} (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s) :
    crossSectionBody s K =
      (volume K).toReal • {v : E | entropyNorm (1 + s) (uniformDensity K) v ≤ 1} := by
  have hf := hK.isEvenLogConcaveDensityOn
  have hq : 0 < 1 + s := by linarith
  have hV : 0 < (volume K).toReal := ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hV.ne']
  simp only [crossSectionBody, mem_ofPred_eq]
  rw [hf.entropyNorm_smul hq, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, mul_one]
  by_cases hx : x = 0
  · subst hx
    simp [entropyNorm, hV.le]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hN := hf.entropyNorm_pos hq hx
    have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
    rw [crossSectionRadius_eq hK hs hunit, hf.entropyNorm_smul hq, abs_of_pos (inv_pos.2 hx')]
    simp only [hx, false_or]
    rw [le_div_iff₀ (mul_pos (inv_pos.2 hx') hN), ← mul_assoc, mul_inv_cancel₀ hx'.ne', one_mul]

/-- **Theorem 1.3.** If `K` is a convex body symmetric about the origin, then the cross-section
body `𝒞_s K` is strictly convex for every `-1 < s < ∞`. (For a body symmetric about an arbitrary
point see `strictConvex_crossSectionBody_of_symm`.) -/
theorem strictConvex_crossSectionBody {K : Set E} (hK : IsSymmConvexBody K) {s : ℝ}
    (hs : -1 < s) : StrictConvex ℝ (crossSectionBody s K) := by
  rw [crossSectionBody_eq hK hs]
  exact (hK.isEvenLogConcaveDensityOn.strictConvex_entropyNorm_ball (by linarith)).smul _

/-- For `s ≠ 0` the power mean defining `crossSectionRadius` is an integral of an integrable
function: for `-1 < s`, `x ↦ A_u(⟪u, x⟫)^s` is integrable on `K`. (Lean's integral of a
non-integrable function is `0`, which for `s ≠ 0` would give radius `0`, contradicting (1.4).)
At `s = 0` the statement is trivial; the integrand `log A_u(⟪u, x⟫)` that the definition uses at
`s = 0` is covered by `integrableOn_log_sectionVolume`. -/
theorem integrableOn_sectionVolume_rpow {K : Set E} (hK : IsSymmConvexBody K) {s : ℝ}
    (hs : -1 < s) {u : E} (hu : ‖u‖ = 1) :
    IntegrableOn (fun x => sectionVolume K u ⟪u, x⟫_ℝ ^ s) K := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  by_cases h : s = 0
  · simp only [h, Real.rpow_zero]
    exact integrableOn_const hK.volume_lt_top.ne
  have hv : 0 < (volume K).toReal := ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne
  have hn := hK.isEvenLogConcaveDensityOn.entropyNorm_pos (q := 1 + s) (by linarith) hu0
  have hr : 0 < crossSectionRadius s K u :=
    (crossSectionRadius_eq hK hs hu).symm ▸ div_pos hv hn
  by_contra ha
  rw [crossSectionRadius, ite_eq_right h, integral_undef ha, mul_zero,
    Real.zero_rpow (inv_ne_zero h)] at hr
  exact lt_irrefl _ hr

end BNT
