/-
# Planar densities and laws on `ℝⁿ`

Bridges between the planar statements (densities on `ℝ × ℝ`, `BNT.lineDensity`) and the entropy
norms of laws on finite-dimensional inner product spaces.

* `BNT.IsEvenLogConcaveDensityOn.entropyNorm_line` : if `(⟪u, X⟫, ⟪v, X⟫)` has density `F`, then
  `N_{q,X}(u + t v) = N_q(lineDensity F t)` and `σ_X(u + t v) = σ(lineDensity F t)`.
* `BNT.ofPlane F` : the density on `EuclideanSpace ℝ (Fin 2)` corresponding to `F` on `ℝ × ℝ`.
* `BNT.IsDeficitConst.isCurvatureConst` : necessity in Proposition 5.1.
* uniform densities on centrally symmetric convex bodies are centrally symmetric log-concave
  densities, and their planar linear images are uniform.

The general facts on centrally symmetric convex bodies and uniform densities are in
`BNT/BestConst/Bridge/Uniform.lean`; the linear changes of variables of the plane (coordinates of
`EuclideanSpace ℝ (Fin 2)`, shears, the maps `x ↦ (⟪u, x⟫, ⟪v, x⟫)`) and the law of `Z + t Y` are
in `BNT/BestConst/Bridge/Plane.lean`.
-/
import BNT.BestConst.Generic
import BNT.BestConst.Bridge.Uniform
import BNT.BestConst.Bridge.Plane

open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace BNT

/-! ### Lines of projections -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- If `(⟪u, X⟫, ⟪v, X⟫)` has density `F`, then `⟪u + t v, X⟫` has density `lineDensity F t`. -/
theorem IsEvenLogConcaveDensityOn.entropyNorm_line (hf : IsEvenLogConcaveDensityOn f) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) {F : ℝ × ℝ → ℝ} (hFm : Measurable F)
    (hF : IsEvenLogConcaveDensity F)
    (hlaw : (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (F x)) (q t : ℝ) :
    entropyNorm q f (u + t • v) = entropyPow q (lineDensity F t) ∧
      stdDevNorm f (u + t • v) = stdDev (lineDensity F t) := by
  have hw : u + t • v ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.1 huv 1 t (by simpa using h0)).1
    exact one_ne_zero this
  have hA : Measurable fun x : E => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) :=
    (HigherDim.measurable_inner_left u).prodMk (HigherDim.measurable_inner_left v)
  have hlaw' : (lawOf f).map (fun x => ⟪u + t • v, x⟫_ℝ) =
      volume.withDensity fun s => ENNReal.ofReal (lineDensity F t s) := by
    rw [← map_line_withDensity_ofReal hF hFm t, ← hlaw,
      Measure.map_map (g := fun x : ℝ × ℝ => x.1 + t * x.2)
        (measurable_fst.add (measurable_const.mul measurable_snd)) hA]
    congr 1
    funext x
    simp [inner_add_left, real_inner_smul_left]
  exact ⟨HigherDim.entropyNorm_eq_of_law hw (measurable_lineDensity hFm t)
      (hF.lineDensity_nonneg t) hlaw',
    HigherDim.stdDevNorm_eq_of_law hf.measurable hf.nonneg (measurable_lineDensity hFm t)
      (hF.lineDensity_nonneg t) hlaw'⟩

/-- A deficit constant for `X` gives convexity along the lines of the planar pair
`(⟪u, X⟫, ⟪v, X⟫)`. -/
theorem IsDeficitConstFor.lineConvex {q c : ℝ} (hf : IsEvenLogConcaveDensityOn f) (hq : 0 < q)
    (h : IsDeficitConstFor q c f) {u v : E} (huv : LinearIndependent ℝ ![u, v])
    {F : ℝ × ℝ → ℝ} (hFm : Measurable F) (hF : IsEvenLogConcaveDensity F)
    (hlaw : (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (F x)) : LineConvex q c F := by
  have hconv := h.convexOn hf hq
  have e := fun t => hf.entropyNorm_line huv hFm hF hlaw q t
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have key := hconv.2 (mem_univ (u + s • v)) (mem_univ (u + t • v)) ha hb hab
  have hpt : a • (u + s • v) + b • (u + t • v) = u + (a • s + b • t) • v := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, smul_eq_mul, smul_eq_mul,
      add_add_add_comm, ← add_smul, hab, one_smul]
  rw [hpt] at key
  simp only [(e _).1, (e _).2] at key
  exact key

/-- `E g(⟪w, X⟫)` as an integral against the law of `⟪w, X⟫`. -/
lemma integral_comp_inner_mul_eq_law (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (w : E)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g ⟪w, x⟫_ℝ * f x = ∫ s, g s ∂((lawOf f).map fun x => ⟪w, x⟫_ℝ) := by
  rw [integral_map (HigherDim.measurable_inner_left w).aemeasurable hg.aestronglyMeasurable,
    lawOf, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]

/-- The standard deviation `σ_X(w)` only depends on the law of `⟪w, X⟫`. -/
lemma stdDevNorm_eq_of_law_eq {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {f' : E' → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfm' : Measurable f') (hf0' : ∀ x, 0 ≤ f' x) {w : E} {w' : E'}
    (h : (lawOf f').map (fun x => ⟪w', x⟫_ℝ) = (lawOf f).map fun x => ⟪w, x⟫_ℝ) :
    stdDevNorm f' w' = stdDevNorm f w := by
  unfold stdDevNorm
  rw [integral_comp_inner_mul_eq_law hfm' hf0' w' (g := fun s => s ^ 2) (by fun_prop),
    integral_comp_inner_mul_eq_law hfm' hf0' w' (g := fun s => s) continuous_id,
    integral_comp_inner_mul_eq_law hfm hf0 w (g := fun s => s ^ 2) (by fun_prop),
    integral_comp_inner_mul_eq_law hfm hf0 w (g := fun s => s) continuous_id, h]

/-- The law of a random vector with a probability density has total mass one. -/
lemma lawOf_univ (hfi : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∫ x, f x = 1) :
    lawOf f univ = 1 := by
  rw [lawOf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ hf0), hf1, ENNReal.ofReal_one]

/-- A deficit constant passes to linear images: if `L X` has the law with density `f'`, then
every deficit constant for `X` is a deficit constant for `L X`. -/
theorem IsDeficitConstFor.of_map {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {f' : E' → ℝ} {q c : ℝ}
    (hf : IsEvenLogConcaveDensityOn f) (hf' : IsEvenLogConcaveDensityOn f') (L : E →L[ℝ] E')
    (hL : (lawOf f).map L = lawOf f') (h : IsDeficitConstFor q c f) :
    IsDeficitConstFor q c f' := by
  set L' : E' →L[ℝ] E := ContinuousLinearMap.adjoint L with hL'
  have hinner : ∀ (w : E') (x : E), ⟪L' w, x⟫_ℝ = ⟪w, L x⟫_ℝ := fun w x =>
    ContinuousLinearMap.adjoint_inner_left L x w
  -- the law of `⟪w, L X⟫` is the law of `⟪L† w, X⟫`
  have hlaw : ∀ w : E', (lawOf f').map (fun y => ⟪w, y⟫_ℝ) =
      (lawOf f).map fun x => ⟪L' w, x⟫_ℝ := by
    intro w
    rw [← hL, Measure.map_map (HigherDim.measurable_inner_left w) L.continuous.measurable]
    congr 1
    funext x
    simp only [Function.comp_apply, hinner]
  have hproj : ∀ w : E', projDensity f' w = projDensity f (L' w) := by
    intro w
    funext s
    simp only [projDensity, hlaw]
  have hstd : ∀ w : E', stdDevNorm f' w = stdDevNorm f (L' w) := fun w =>
    stdDevNorm_eq_of_law_eq hf.measurable hf.nonneg hf'.measurable hf'.nonneg (hlaw w)
  -- `L†` is injective, since `⟪w, L X⟫` has a density for `w ≠ 0`
  have hne : ∀ w : E', w ≠ 0 → L' w ≠ 0 := by
    intro w hw h0
    obtain ⟨p, -, hp⟩ := hf'.exists_law_inner hw
    have h1 := congrArg (fun μ : Measure ℝ => μ {0}) (hlaw w)
    simp only [h0, inner_zero_left] at h1
    rw [hp, Measure.map_apply measurable_const (measurableSet_singleton 0),
      withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := 0))] at h1
    have h2 : (fun _ : E => (0 : ℝ)) ⁻¹' {0} = univ := by
      ext x
      simp
    rw [h2, lawOf_univ hf.integrable hf.nonneg hf.integral_eq_one] at h1
    exact zero_ne_one h1
  have hent : ∀ w : E', entropyNorm q f' w = entropyNorm q f (L' w) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp [entropyNorm]
    · simp only [entropyNorm, hw, hne w hw, ↓reduceIte, hproj]
  intro u v
  rw [hstd, hstd, hstd, hent, hent, hent, map_add]
  exact h _ _

end Line

/-! ### The plane -/

/-- The density on `EuclideanSpace ℝ (Fin 2)` corresponding to a density `F` on `ℝ × ℝ`. -/
def ofPlane (F : ℝ × ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => F (x 0, x 1)

theorem isEvenLogConcaveDensityOn_ofPlane {F : ℝ × ℝ → ℝ} (hFm : Measurable F)
    (hF : IsEvenLogConcaveDensity F) : IsEvenLogConcaveDensityOn (ofPlane F) := by
  have hmp := measurePreserving_planeEquiv
  refine ⟨hFm.comp planeEquiv.continuous.measurable, ?_,
    hmp.integrable_comp_of_integrable hF.integrable, ?_, ?_⟩
  · exact hF.logConcave.comp_linearMap planeEquiv.toLinearEquiv.toLinearMap
  · rw [← hF.integral_eq_one]
    exact MeasurePreserving.integral_comp' (f := planeEquiv.toHomeomorph.toMeasurableEquiv) hmp F
  · intro x
    show F ((-x) 0, (-x) 1) = F (x 0, x 1)
    rw [← hF.even (x 0, x 1)]
    rfl

set_option linter.unusedVariables false in
/-- The coordinates of a vector with density `ofPlane F` have joint density `F`. (The hypotheses
are not needed: the coordinate map is a volume preserving equivalence.) -/
theorem lawOf_ofPlane_map {F : ℝ × ℝ → ℝ} (hFm : Measurable F) (hF0 : ∀ x, 0 ≤ F x) :
    (lawOf (ofPlane F)).map (fun x => (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (F x) := by
  simp_rw [inner_single_zero_one]
  exact map_withDensity_comp_equiv planeEquiv.toHomeomorph.toMeasurableEquiv
    measurePreserving_planeEquiv fun x => ENNReal.ofReal (F x)

theorem linearIndependent_single_fin_two :
    LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- **Proposition 5.1** (necessity): a deficit constant in every dimension is a curvature
constant. -/
theorem IsDeficitConst.isCurvatureConst {q c : ℝ} (hq : 0 < q) (h : IsDeficitConst q c) :
    IsCurvatureConst q c := by
  intro F hF
  have hE := hF.isEvenLogConcaveDensity
  have hFm : Measurable F := by
    obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
    exact (hs.continuous_gaussReg hσ).measurable
  have hf := isEvenLogConcaveDensityOn_ofPlane hFm hE
  exact (h 2 (ofPlane F) hf).lineConvex hf hq linearIndependent_single_fin_two hFm hE
    (lawOf_ofPlane_map hFm hE.logConcave.nonneg)

/-- **Proposition 5.1**, line-convexity form. (The paper's form, with second derivatives at `0`
of normalized regularized pairs, is `isDeficitConst_iff_curvature`.) -/
theorem isDeficitConst_iff_isCurvatureConst {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔ IsCurvatureConst q c :=
  ⟨fun h => h.isCurvatureConst hq, fun h => h.isDeficitConst hq⟩

/-! ### Uniform laws on centrally symmetric convex bodies -/

section Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem IsSymmConvexBody.volume_pos {K : Set E} (hK : IsSymmConvexBody K) : 0 < volume K :=
  pos_iff_ne_zero.2 hK.volume_ne_zero

theorem IsSymmConvexBody.volume_lt_top {K : Set E} (hK : IsSymmConvexBody K) : volume K < ∞ :=
  hK.volume_ne_top.lt_top

/-- The uniform density on a centrally symmetric convex body is a centrally symmetric log-concave
probability density. -/
theorem IsSymmConvexBody.isEvenLogConcaveDensityOn {K : Set E} (hK : IsSymmConvexBody K) :
    IsEvenLogConcaveDensityOn (uniformDensity K) :=
  ⟨_root_.BNT.measurable_uniformDensity hK.measurableSet, isLogConcave_uniformDensity hK.1,
    integrable_uniformDensity hK.measurableSet hK.volume_ne_top,
    integral_uniformDensity hK.measurableSet hK.volume_ne_zero hK.volume_ne_top,
    hK.uniformDensity_even⟩

end Uniform

/-- The uniform density on a centrally symmetric convex body in the plane `ℝ × ℝ`. -/
theorem IsSymmConvexBody.isEvenLogConcaveDensity {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    IsEvenLogConcaveDensity (uniformDensity K) :=
  ⟨isLogConcave_uniformDensity hK.1, integrable_uniformDensity hK.measurableSet hK.volume_ne_top,
    integral_uniformDensity hK.measurableSet hK.volume_ne_zero hK.volume_ne_top,
    hK.uniformDensity_even⟩

theorem IsSymmConvexBody.measurable_uniformDensity {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    Measurable (uniformDensity K) :=
  _root_.BNT.measurable_uniformDensity hK.measurableSet

/-- A deficit constant for all laws is one for uniform laws: `C_q ≤ C_{q,n}^unif`. -/
theorem IsDeficitConst.isDeficitConstUnif {q c : ℝ} (h : IsDeficitConst q c) (n : ℕ) :
    IsDeficitConstUnif q n c :=
  fun _ hK => h n _ hK.isEvenLogConcaveDensityOn

/-- The planar image of the uniform law on a planar body under `x ↦ (⟪u, x⟫, ⟪v, x⟫)` is the
uniform law on the image body. -/
theorem lawOf_uniformDensity_map_inner {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsSymmConvexBody K) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : LinearIndependent ℝ ![u, v]) :
    IsSymmConvexBody ((fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) '' K) ∧
      (lawOf (uniformDensity K)).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
        volume.withDensity fun x =>
          ENNReal.ofReal (uniformDensity ((fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) '' K) x) :=
  ⟨hK.image (innerEquiv huv), map_withDensity_uniformDensity (innerEquiv huv) hK.measurableSet
    hK.volume_ne_zero hK.volume_ne_top⟩

set_option linter.unusedVariables false in
/-- A planar body in `EuclideanSpace ℝ (Fin 2)` given by a body in `ℝ × ℝ`. (Measurability is not
needed: the coordinate map is a volume preserving equivalence.) -/
theorem uniformDensity_preimage_plane {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) :
    uniformDensity {x : EuclideanSpace ℝ (Fin 2) | (x 0, x 1) ∈ K} =
      ofPlane (uniformDensity K) := by
  funext x
  exact uniformDensity_preimage_linear planeEquiv measurePreserving_planeEquiv K x

theorem isSymmConvexBody_preimage_plane {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    IsSymmConvexBody {x : EuclideanSpace ℝ (Fin 2) | (x 0, x 1) ∈ K} :=
  hK.preimage planeEquiv

/-- The preimage of a set under the shear `(z, y) ↦ (z - t y, y)` is its image under
`(z, y) ↦ (z + t y, y)`. -/
lemma shearEquiv_preimage (t : ℝ) (K : Set (ℝ × ℝ)) :
    shearEquiv t ⁻¹' K = (fun x : ℝ × ℝ => (x.1 + t * x.2, x.2)) '' K := by
  ext x
  constructor
  · intro hx
    exact ⟨shearEquiv t x, hx, (shearEquiv t).symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    show shearEquiv t ((shearEquiv t).symm y) ∈ K
    rw [(shearEquiv t).apply_symm_apply]
    exact hy

/-- Linear changes of variables of planar bodies: the uniform density of the image under the
shear `(z, y) ↦ (z + t y, y)`. -/
theorem shear_uniformDensity (t : ℝ) (K : Set (ℝ × ℝ)) :
    shear t (uniformDensity K) = uniformDensity ((fun x : ℝ × ℝ => (x.1 + t * x.2, x.2)) '' K) := by
  rw [shear_uniformDensity_preimage, shearEquiv_preimage]

theorem isSymmConvexBody_shear_image (t : ℝ) {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    IsSymmConvexBody ((fun x : ℝ × ℝ => (x.1 + t * x.2, x.2)) '' K) := by
  rw [← shearEquiv_preimage]
  exact hK.preimage (shearEquiv t)

section Planar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

open HigherDim in
/-- If `(⟪u, X⟫, ⟪v, X⟫)` has density `F`, then the entropy norms and standard deviations of
`u`, `v`, `u + v` are those of the marginals `Z`, `Y`, `Z + Y` of `F`. -/
lemma IsEvenLogConcaveDensityOn.planar_eqs_of_law (hf : IsEvenLogConcaveDensityOn f) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) {F : ℝ × ℝ → ℝ} (hFm : Measurable F)
    (hF : IsEvenLogConcaveDensity F)
    (hlaw : (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (F x)) (q : ℝ) :
    entropyNorm q f u = entropyPow q (fun z => ∫ y, F (z, y)) ∧
      entropyNorm q f v = entropyPow q (fun y => ∫ z, F (z, y)) ∧
      entropyNorm q f (u + v) = entropyPow q (fun s => ∫ y, F (s - y, y)) ∧
      stdDevNorm f u = stdDev (fun z => ∫ y, F (z, y)) ∧
      stdDevNorm f v = stdDev (fun y => ∫ z, F (z, y)) ∧
      stdDevNorm f (u + v) = stdDev (fun s => ∫ y, F (s - y, y)) := by
  have hA : Measurable fun x : E => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) :=
    (measurable_inner_left u).prodMk (measurable_inner_left v)
  have h1 : (lawOf f).map (fun x => ⟪u, x⟫_ℝ) =
      volume.withDensity (fun z => ENNReal.ofReal (∫ y, F (z, y))) := by
    rw [← map_fst_withDensity_ofReal hF hFm, ← hlaw, Measure.map_map measurable_fst hA]
    rfl
  have h2 : (lawOf f).map (fun x => ⟪v, x⟫_ℝ) =
      volume.withDensity (fun y => ENNReal.ofReal (∫ z, F (z, y))) := by
    rw [← map_snd_withDensity_ofReal hF hFm, ← hlaw, Measure.map_map measurable_snd hA]
    rfl
  have h3 : (lawOf f).map (fun x => ⟪u + v, x⟫_ℝ) =
      volume.withDensity (fun s => ENNReal.ofReal (∫ y, F (s - y, y))) := by
    rw [← map_add_withDensity_ofReal hF hFm, ← hlaw,
      Measure.map_map (g := fun x : ℝ × ℝ => x.1 + x.2) (measurable_fst.add measurable_snd) hA]
    congr 1
    funext x
    simp [inner_add_left]
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hv : v ≠ 0 := by simpa using huv.ne_zero 1
  have huv0 : u + v ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.1 huv 1 1 (by simpa using h0)).1
    exact one_ne_zero this
  have m1 := measurable_marginal_fst hFm
  have m2 := measurable_marginal_snd hFm
  have m3 := measurable_marginal_add hFm
  have n1 := marginal_fst_nonneg hF
  have n2 := marginal_snd_nonneg hF
  have n3 := marginal_add_nonneg hF
  exact ⟨entropyNorm_eq_of_law hu m1 n1 h1, entropyNorm_eq_of_law hv m2 n2 h2,
    entropyNorm_eq_of_law huv0 m3 n3 h3,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m1 n1 h1,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m2 n2 h2,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m3 n3 h3⟩

end Planar

/-- Convexity along lines for all planar centrally symmetric convex bodies gives a deficit
constant for uniform laws in the plane. -/
theorem isDeficitConstUnif_two_of_lineConvex {q c : ℝ} (hq : 0 < q)
    (h : ∀ K : Set (ℝ × ℝ), IsSymmConvexBody K → LineConvex q c (uniformDensity K)) :
    IsDeficitConstUnif q 2 c := by
  intro K hK u v
  have hf := hK.isEvenLogConcaveDensityOn
  by_cases hu : u = 0
  · subst hu
    rw [zero_add, HigherDim.stdDevNorm_zero]
    simp [entropyNorm]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · -- the pair `(⟪u, X⟫, ⟪v, X⟫)` is uniform on a centrally symmetric convex body
    obtain ⟨hK', hlaw⟩ := lawOf_uniformDensity_map_inner hK huv
    have hF := hK'.isEvenLogConcaveDensity
    obtain ⟨h1, h2, h3, s1, s2, s3⟩ :=
      hf.planar_eqs_of_law huv hK'.measurable_uniformDensity hF hlaw q
    rw [h1, h2, h3, s1, s2, s3]
    refine pair_deficit_of_lineConvex hF ?_
    rw [vshear_uniformDensity]
    exact h _ (hK'.preimage vshearEquiv)
  · obtain ⟨a, rfl⟩ := HigherDim.exists_eq_smul_of_not_linearIndependent hu huv
    -- `c σ_X(u) ≤ N_{q,X}(u)`, from a pair `(⟪u, X⟫, ⟪w, X⟫)` with `w` independent of `u`
    have key : c * stdDevNorm (uniformDensity K) u ≤ entropyNorm q (uniformDensity K) u := by
      obtain ⟨w, huw⟩ := exists_linearIndependent_pair hu
      obtain ⟨hK', hlaw⟩ := lawOf_uniformDensity_map_inner hK huw
      have hF := hK'.isEvenLogConcaveDensity
      have e := hf.entropyNorm_line huw hK'.measurable_uniformDensity hF hlaw q 0
      rw [zero_smul, add_zero] at e
      rw [e.1, e.2]
      refine mul_stdDev_le_of_lineConvex hq hF (h _ hK') ?_
      rw [swap_uniformDensity]
      exact h _ (hK'.preimage (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
    rw [HigherDim.add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq,
      HigherDim.stdDevNorm_smul, HigherDim.stdDevNorm_smul]
    have hδ : 0 ≤ 1 + |a| - |1 + a| := by
      have h' : |1 + a| ≤ 1 + |a| := (abs_add_le 1 a).trans (by simp)
      linarith
    have hkey := mul_le_mul_of_nonneg_left key hδ
    have e1 : c * (stdDevNorm (uniformDensity K) u + |a| * stdDevNorm (uniformDensity K) u -
        |1 + a| * stdDevNorm (uniformDensity K) u) =
        (1 + |a| - |1 + a|) * (c * stdDevNorm (uniformDensity K) u) := by ring
    have e2 : entropyNorm q (uniformDensity K) u + |a| * entropyNorm q (uniformDensity K) u -
        |1 + a| * entropyNorm q (uniformDensity K) u =
        (1 + |a| - |1 + a|) * entropyNorm q (uniformDensity K) u := by ring
    rw [e1, e2]
    exact hkey

end BNT
