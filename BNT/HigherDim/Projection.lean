/-
# Linear images of log-concave densities

If `X` has an even log-concave probability density `f` on a finite-dimensional real inner product
space `E` and `A : E → V` is a surjective linear map onto a finite-dimensional normed space `V`
with an additive Haar measure `μ`, then `A X` has an even log-concave probability density on `V`
(Prékopa's theorem). We split `E = Kᗮ ⊕ K` with `K = ker A`, integrate out the `K` coordinate
(TauCeti's Prékopa–Leindler inequality on `K`), and transport `Kᗮ` to `V` by `A`.
-/
import BNT.Prekopa
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

open MeasureTheory Real Set
open scoped ENNReal NNReal

namespace BNT.HigherDim

section LogConcave

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A real log-concave function is log-concave as an `ℝ≥0∞`-valued function. -/
lemma logConcave_ofReal_of_isLogConcave {f : E → ℝ} (hf : IsLogConcave f) :
    TauCeti.LogConcave fun x => ENNReal.ofReal (f x) := by
  intro x y a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.nonneg x) ha,
    ENNReal.ofReal_rpow_of_nonneg (hf.nonneg y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.nonneg x) _)]
  exact ENNReal.ofReal_le_ofReal (hf.2 x y b hb (by linarith))

/-- A finite `ℝ≥0∞`-valued log-concave function is log-concave as a real function. -/
lemma isLogConcave_toReal_of_logConcave {F : E → ℝ≥0∞} (hF : TauCeti.LogConcave F)
    (hfin : ∀ x, F x ≠ ⊤) : IsLogConcave fun x => (F x).toReal := by
  refine ⟨fun x => ENNReal.toReal_nonneg, fun x y θ h0 h1 => ?_⟩
  have h := hF (x := x) (y := y) (a := 1 - θ) (b := θ) (by linarith) h0 (by ring)
  show (F x).toReal ^ (1 - θ) * (F y).toReal ^ θ ≤ (F ((1 - θ) • x + θ • y)).toReal
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (hfin _) h

end LogConcave

section Finite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A log-concave function with finite nonzero integral against a Haar measure is finite
everywhere: if it were infinite at `y₀`, it would be infinite on the image of its support under
the homothety of ratio `1/2` centred at `y₀`, a set of positive measure. -/
lemma ne_top_of_logConcave (μ : Measure V) [μ.IsAddHaarMeasure] {G : V → ℝ≥0∞}
    (hGm : Measurable G) (hG : TauCeti.LogConcave G) (h0 : ∫⁻ y, G y ∂μ ≠ 0)
    (htop : ∫⁻ y, G y ∂μ ≠ ⊤) (y₀ : V) : G y₀ ≠ ⊤ := by
  intro hy₀
  set S := {y | G y ≠ 0} with hS_def
  have hS : μ S ≠ 0 := by
    intro hS
    apply h0
    rw [lintegral_eq_zero_iff hGm]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with y hy
    simpa [hS_def] using hy
  set T := {y | G y = ⊤} with hT_def
  have hsub : AffineMap.homothety y₀ (1 / 2 : ℝ) '' S ⊆ T := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hG (x := y₀) (y := y) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have hy' : G y ^ (1 / 2 : ℝ) ≠ 0 := by
      rw [Ne, ENNReal.rpow_eq_zero_iff]
      rintro (⟨h0, _⟩ | ⟨_, h0⟩)
      · exact hy h0
      · norm_num at h0
    rw [hy₀, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.top_mul hy', top_le_iff] at h
    simp only [hT_def, mem_ofPred_eq, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    rw [← h]
    congr 1
    module
  have hT : μ T ≠ 0 := by
    intro h
    have h' := measure_mono (μ := μ) hsub
    rw [h, Measure.addHaar_image_homothety, nonpos_iff_eq_zero, mul_eq_zero] at h'
    rcases h' with h' | h'
    · rw [ENNReal.ofReal_eq_zero] at h'
      have : (0 : ℝ) < |(1 / 2 : ℝ) ^ Module.finrank ℝ V| := by positivity
      linarith
    · exact hS h'
  apply htop
  rw [eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ _ in T, ⊤ ∂μ := by rw [setLIntegral_const, ENNReal.top_mul hT]
    _ = ∫⁻ y in T, G y ∂μ :=
        setLIntegral_congr_fun (hGm (measurableSet_singleton ⊤)) fun y hy => hy.symm
    _ ≤ ∫⁻ y, G y ∂μ := setLIntegral_le_lintegral _ _

end Finite

section Construction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Linear images of log-concave densities.** If `f` is an even log-concave probability density
on `E` and `A : E → V` is a surjective linear map, then the image of `f(x) dx` under `A` has an
even log-concave probability density with respect to any additive Haar measure `μ` on `V`. -/
theorem exists_density_map (μ : Measure V) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hfm : Measurable f) (hlc : IsLogConcave f) (hfi : Integrable f) (hf1 : ∫ x, f x = 1)
    (heven : ∀ x, f (-x) = f x) (A : E →ₗ[ℝ] V) (hA : Function.Surjective A) :
    ∃ F : V → ℝ, Measurable F ∧ IsLogConcave F ∧ Integrable F μ ∧ ∫ y, F y ∂μ = 1 ∧
      (∀ y, F (-y) = F y) ∧
      (volume.withDensity fun x => ENNReal.ofReal (f x)).map A =
        μ.withDensity fun y => ENNReal.ofReal (F y) := by
  set K : Submodule ℝ E := LinearMap.ker A with hK_def
  have hKc : IsCompl K Kᗮ := K.isCompl_orthogonal
  have hbij : Function.Bijective (A.domRestrict Kᗮ) :=
    ⟨LinearMap.injective_domRestrict_iff.2 hKc.disjoint.symm,
      (LinearMap.surjective_domRestrict_iff hA).2 hKc.symm.codisjoint⟩
  set L : Kᗮ ≃L[ℝ] V := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv with hL_def
  have hL : ∀ w : Kᗮ, L w = A w := fun w => rfl
  have hAm : Measurable A := A.continuous_of_finiteDimensional.measurable
  -- the image of the volume of `Kᗮ` is a multiple of `μ`
  have : ((volume : Measure Kᗮ).map L).IsAddHaarMeasure := L.isAddHaarMeasure_map _
  set c : ℝ≥0 := ((volume : Measure Kᗮ).map L).addHaarScalarFactor μ
  have hc : (volume : Measure Kᗮ).map L = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  -- the marginal along `K`
  set g : V × K → ℝ≥0∞ := fun p => ENNReal.ofReal (f ((L.symm p.1 : E) + p.2)) with hg_def
  have hgm : Measurable g := by
    refine (hfm.comp ?_).ennreal_ofReal
    exact (measurable_subtype_coe.comp (L.symm.continuous.measurable.comp measurable_fst)).add
      (measurable_subtype_coe.comp measurable_snd)
  set Φ : V → ℝ≥0∞ := fun y => ∫⁻ k : K, g (y, k) with hΦ_def
  have hΦm : Measurable Φ := hgm.lintegral_prod_right'
  set G : V → ℝ≥0∞ := fun y => (c : ℝ≥0∞) * Φ y with hG_def
  have hGm : Measurable G := hΦm.const_mul _
  -- the law of `A X`
  have hlaw : (volume.withDensity fun x => ENNReal.ofReal (f x)).map A = μ.withDensity G := by
    ext S hS
    rw [Measure.map_apply hAm hS, withDensity_apply _ (hAm hS), withDensity_apply _ hS,
      ← lintegral_indicator (hAm hS),
      Submodule.lintegral_eq_lintegral_lintegral_add K
        (hfm.ennreal_ofReal.indicator (hAm hS)).aemeasurable]
    have inner : ∀ w : Kᗮ, ∫⁻ k : K, (A ⁻¹' S).indicator (fun x => ENNReal.ofReal (f x))
        ((w : E) + k) = S.indicator Φ (L w) := by
      intro w
      have hAw : ∀ k : K, A ((w : E) + k) = L w := by
        intro k
        rw [map_add, LinearMap.mem_ker.1 k.2, add_zero, hL]
      by_cases hw : L w ∈ S
      · rw [indicator_of_mem hw]
        refine lintegral_congr fun k => ?_
        rw [indicator_of_mem (show (w : E) + k ∈ A ⁻¹' S from by rw [mem_preimage, hAw]; exact hw)]
        simp only [hg_def, ContinuousLinearEquiv.symm_apply_apply]
      · rw [indicator_of_notMem hw]
        refine (lintegral_congr fun k => ?_).trans (lintegral_zero)
        rw [indicator_of_notMem (show (w : E) + k ∉ A ⁻¹' S from by
          rw [mem_preimage, hAw]; exact hw)]
    simp_rw [inner]
    rw [← lintegral_map (hΦm.indicator hS) L.continuous.measurable, hc, lintegral_smul_measure,
      lintegral_indicator hS, ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul _ hΦm]
  -- log-concavity (Prékopa)
  have hglc : TauCeti.LogConcave g := by
    have h := (logConcave_ofReal_of_isLogConcave hlc).comp_linearMap
      ((Kᗮ.subtype ∘ₗ (L.symm : V →L[ℝ] Kᗮ).toLinearMap).coprod K.subtype)
    convert h using 1
    funext p
    simp [hg_def]
  have hΦlc : TauCeti.LogConcave Φ :=
    hglc.lintegral_prod_right (fun _ h0 h1 => TauCeti.hasPrekopaLeindler_volume K h0 h1) hgm
  have hGlc : TauCeti.LogConcave G := (TauCeti.logConcave_const (c : ℝ≥0∞)).mul hΦlc
  -- total mass
  have hG1 : ∫⁻ y, G y ∂μ = 1 := by
    have h := congrArg (fun ν : Measure V => ν univ) hlaw
    simp only [Measure.map_apply hAm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    rw [← h, ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hlc.nonneg), hf1,
      ENNReal.ofReal_one]
  have hfin : ∀ y, G y ≠ ⊤ :=
    ne_top_of_logConcave μ hGm hGlc (by rw [hG1]; exact one_ne_zero)
      (by rw [hG1]; exact ENNReal.one_ne_top)
  -- evenness
  have hΦeven : ∀ y, Φ (-y) = Φ y := by
    intro y
    rw [hΦ_def]
    dsimp only
    rw [← lintegral_neg_eq_self (fun k : K => g (y, k))]
    refine lintegral_congr fun k => ?_
    simp only [hg_def, map_neg, Submodule.coe_neg]
    rw [← heven]
    congr 2
    abel
  have hGeven : ∀ y, G (-y) = G y := fun y => by simp only [hG_def, hΦeven]
  have hofReal : ∀ y, ENNReal.ofReal (G y).toReal = G y := fun y => ENNReal.ofReal_toReal (hfin y)
  refine ⟨fun y => (G y).toReal, hGm.ennreal_toReal, isLogConcave_toReal_of_logConcave hGlc hfin,
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable (by rw [hG1]; exact ENNReal.one_ne_top),
    ?_, fun y => by simp only [hGeven], ?_⟩
  · rw [integral_toReal hGm.aemeasurable (ae_of_all _ fun y => (hfin y).lt_top), hG1,
      ENNReal.toReal_one]
  · simp only [hofReal]
    exact hlaw

end Construction

end BNT.HigherDim
