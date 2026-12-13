/-
# Marginals along a coordinate and products with an interval

* `BNT.map_snd_comp_withDensity` : the marginal of a measure with a density, in product
  coordinates given by a measure preserving equivalence.
* `BNT.lawOf_map_fin_three` : the first two coordinates of a vector in `ℝ³` with an integrable
  density `f` have joint density `(z, y) ↦ ∫ f (z, y, s) ds`
  (`BNT.lawOf_map_fin_three_lintegral` is the version with a lower Lebesgue integral, which needs
  no integrability).
* `BNT.prodBody K` : the product `K × [-1, 1] ⊆ ℝⁿ⁺¹` of a body `K ⊆ ℝⁿ` with an interval in the
  last coordinate; it is a
  centrally symmetric convex body of volume `2 |K|`, and its uniform law projects to the uniform
  law on `K` (`BNT.lawOf_uniformDensity_prodBody_map`).
* `BNT.IsDeficitConstUnif.of_succ` : `C_{q,n+1}^unif ≤ C_{q,n}^unif`, since the product of a body
  in `ℝⁿ` with `[-1, 1]` is a body in `ℝⁿ⁺¹` whose uniform law projects to the uniform law on the
  original body.
-/
import BNT.BestConst.Bridge

open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace BNT

/-! ### Marginals in product coordinates -/

/-- The second marginal of a measure with a density, in product coordinates given by a measure
preserving equivalence `e`: the density is integrated over the first coordinate. -/
theorem map_snd_comp_withDensity {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {τ : Measure γ} [SFinite ν] [SFinite τ]
    (e : α ≃ᵐ β × γ) (he : MeasurePreserving e μ (ν.prod τ)) {g : α → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity g).map (fun a => (e a).2) =
      τ.withDensity fun c => ∫⁻ b, g (e.symm (b, c)) ∂ν := by
  have hm : Measurable fun a => (e a).2 := measurable_snd.comp e.measurable
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS]
  have hgm : Measurable ((Prod.snd ⁻¹' S).indicator fun p : β × γ => g (e.symm p)) :=
    (hg.comp e.symm.measurable).indicator (measurable_snd hS)
  have h1 : ∫⁻ a, ((fun a => (e a).2) ⁻¹' S).indicator g a ∂μ =
      ∫⁻ p, (Prod.snd ⁻¹' S).indicator (fun p => g (e.symm p)) p ∂(ν.prod τ) := by
    rw [← he.lintegral_comp hgm]
    refine lintegral_congr fun a => ?_
    by_cases ha : (e a).2 ∈ S
    · rw [indicator_of_mem (show a ∈ (fun a => (e a).2) ⁻¹' S from ha),
        indicator_of_mem (show e a ∈ Prod.snd ⁻¹' S from ha), e.symm_apply_apply]
    · rw [indicator_of_notMem (show a ∉ (fun a => (e a).2) ⁻¹' S from ha),
        indicator_of_notMem (show e a ∉ Prod.snd ⁻¹' S from ha)]
  rw [h1, lintegral_prod_symm _ hgm.aemeasurable]
  refine lintegral_congr fun c => ?_
  by_cases hc : c ∈ S
  · rw [indicator_of_mem hc]
    exact lintegral_congr fun b => indicator_of_mem (show (b, c) ∈ Prod.snd ⁻¹' S from hc) _
  · rw [indicator_of_notMem hc]
    exact (lintegral_congr fun b =>
      indicator_of_notMem (show (b, c) ∉ Prod.snd ⁻¹' S from hc) _).trans lintegral_zero

/-! ### The first two coordinates in `ℝ³` -/

/-- `ℝ³ ≃ ℝ × (ℝ × ℝ)`, `x ↦ (x₂, (x₀, x₁))`. -/
noncomputable def splitThree : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last 2))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem splitThree_apply (x : EuclideanSpace ℝ (Fin 3)) : splitThree x = (x 2, (x 0, x 1)) :=
  rfl

theorem splitThree_symm_apply (p : ℝ × (ℝ × ℝ)) :
    splitThree.symm p = !₂[p.2.1, p.2.2, p.1] := by
  rw [MeasurableEquiv.symm_apply_eq, splitThree_apply]
  rfl

/-- `x ↦ (x₂, (x₀, x₁))` preserves Lebesgue measure. -/
theorem measurePreserving_splitThree :
    MeasurePreserving splitThree (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last 2))).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

/-- The first two coordinates of a vector in `ℝ³` with density `f` have joint density
`(z, y) ↦ ∫ f (z, y, s) ds`, as a lower Lebesgue integral. -/
theorem lawOf_map_fin_three_lintegral {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hfm : Measurable f) :
    (lawOf f).map (fun x => (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun p : ℝ × ℝ => ∫⁻ s, ENNReal.ofReal (f !₂[p.1, p.2, s]) := by
  have h1 : (fun x : EuclideanSpace ℝ (Fin 3) => (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
      ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ)) = fun x => (splitThree x).2 := by
    funext x
    simp [splitThree_apply, EuclideanSpace.inner_single_left]
  rw [h1, lawOf, map_snd_comp_withDensity splitThree measurePreserving_splitThree
    hfm.ennreal_ofReal]
  congr 1
  funext p
  refine lintegral_congr fun s => ?_
  rw [splitThree_symm_apply]

/-- The first two coordinates of a vector in `ℝ³` with an integrable density `f` have joint
density `(z, y) ↦ ∫ f (z, y, s) ds`. (Integrability cannot be dropped: for `f = 1` the left-hand
side is infinite on every set of positive measure, while the right-hand side vanishes.) -/
theorem lawOf_map_fin_three {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) :
    (lawOf f).map (fun x => (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun p : ℝ × ℝ => ENNReal.ofReal (∫ s, f !₂[p.1, p.2, s]) := by
  rw [lawOf_map_fin_three_lintegral hfm]
  refine withDensity_congr_ae ?_
  have h1 : Integrable (fun p : ℝ × (ℝ × ℝ) => f (splitThree.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) :=
    (measurePreserving_splitThree.symm splitThree).integrable_comp_of_integrable hfi
  filter_upwards [h1.prod_left_ae] with p hp
  simp only [splitThree_symm_apply] at hp
  exact (ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun _ => hf0 _)).symm

/-- The planar marginal of a centrally symmetric log-concave law on `ℝ³`. -/
theorem IsEvenLogConcaveDensityOn.lawOf_map_fin_three {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsEvenLogConcaveDensityOn f) :
    (lawOf f).map (fun x => (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun p : ℝ × ℝ => ENNReal.ofReal (∫ s, f !₂[p.1, p.2, s]) :=
  BNT.lawOf_map_fin_three hf.measurable hf.logConcave.1 hf.integrable

theorem linearIndependent_single_fin_three :
    LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

/-! ### Products with an interval -/

/-- `ℝⁿ⁺¹ ≃ ℝ × ℝⁿ`, splitting off the last coordinate. -/
noncomputable def splitLast (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) where
  toFun x := (x (Fin.last n), WithLp.toLp 2 (Fin.removeNth (Fin.last n) (WithLp.ofLp x)))
  invFun p := WithLp.toLp 2 (Fin.insertNth (Fin.last n) p.1 (WithLp.ofLp p.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i
    simp
  right_inv p := by
    ext <;> simp

/-- `splitLast` as a homeomorphism. -/
noncomputable def splitLastH (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ ℝ × EuclideanSpace ℝ (Fin n) :=
  (splitLast n).toContinuousLinearEquiv.toHomeomorph

/-- Splitting off the last coordinate preserves Lebesgue measure. -/
theorem measurePreserving_splitLast (n : ℕ) :
    MeasurePreserving (splitLastH n).toMeasurableEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))).comp
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))))

/-- The projection `ℝⁿ⁺¹ → ℝⁿ` forgetting the last coordinate. -/
noncomputable def dropLast (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
    (splitLast n).toContinuousLinearEquiv.toContinuousLinearMap

/-- The product `K × [-1, 1]` of a body `K ⊆ ℝⁿ` with an interval in the last coordinate, as a
subset of `ℝⁿ⁺¹`. -/
noncomputable def prodBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  splitLast n ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ K)

section ProdBody

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- The product of a centrally symmetric convex body with `[-1, 1]` is a centrally symmetric
convex body. -/
theorem isSymmConvexBody_prodBody (hK : IsSymmConvexBody K) : IsSymmConvexBody (prodBody K) := by
  obtain ⟨hconv, hcomp, ⟨y, hy⟩, hsymm⟩ := hK
  refine ⟨((convex_Icc (-1 : ℝ) 1).prod hconv).linear_preimage (splitLast n).toLinearMap,
    (splitLastH n).isCompact_preimage.2 (isCompact_Icc.prod hcomp), ?_, ?_⟩
  · refine ⟨(splitLast n).symm (0, y), ?_⟩
    have h1 : interior (prodBody K) = splitLastH n ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ interior K) := by
      rw [← interior_Icc, ← interior_prod_eq, (splitLastH n).preimage_interior]
      rfl
    rw [h1]
    show splitLast n ((splitLast n).symm (0, y)) ∈ Ioo (-1 : ℝ) 1 ×ˢ interior K
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨⟨by norm_num, by norm_num⟩, hy⟩
  · intro x hx
    have hx' : splitLast n x ∈ Icc (-1 : ℝ) 1 ×ˢ K := hx
    show splitLast n (-x) ∈ Icc (-1 : ℝ) 1 ×ˢ K
    rw [map_neg]
    refine ⟨⟨?_, ?_⟩, hsymm _ hx'.2⟩
    · have := hx'.1.2
      simp only [Prod.fst_neg]
      linarith
    · have := hx'.1.1
      simp only [Prod.fst_neg]
      linarith

/-- `|[-1, 1] × K| = 2 |K|`. -/
theorem volume_prodBody (K : Set (EuclideanSpace ℝ (Fin n))) :
    volume (prodBody K) = 2 * volume K := by
  have h := (measurePreserving_splitLast n).measure_preimage_equiv (Icc (-1 : ℝ) 1 ×ˢ K)
  rw [Measure.prod_prod, Real.volume_Icc] at h
  rw [show prodBody K = (splitLastH n).toMeasurableEquiv ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ K) from rfl, h]
  norm_num

/-- The uniform law on `[-1, 1] × K` projects to the uniform law on `K`. -/
theorem lawOf_uniformDensity_prodBody_map (hK : MeasurableSet K) :
    (lawOf (uniformDensity (prodBody K))).map (dropLast n) = lawOf (uniformDensity K) := by
  have h1 : (dropLast n : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)) =
      fun x => ((splitLastH n).toMeasurableEquiv x).2 := rfl
  have hm : Measurable (uniformDensity (prodBody K)) :=
    measurable_const.indicator ((splitLastH n).toMeasurableEquiv.measurable
      (measurableSet_Icc.prod hK))
  rw [h1, lawOf, lawOf, map_snd_comp_withDensity _ (measurePreserving_splitLast n)
    hm.ennreal_ofReal]
  congr 1
  funext y
  have h2 : ∀ s : ℝ, ENNReal.ofReal (uniformDensity (prodBody K)
      ((splitLastH n).toMeasurableEquiv.symm (s, y))) =
      (Icc (-1 : ℝ) 1).indicator
        (fun _ => ENNReal.ofReal (uniformDensity K y / 2)) s := by
    intro s
    have h3 : (splitLastH n).toMeasurableEquiv.symm (s, y) ∈ prodBody K ↔
        s ∈ Icc (-1 : ℝ) 1 ∧ y ∈ K := by
      show splitLast n ((splitLast n).symm (s, y)) ∈ Icc (-1 : ℝ) 1 ×ˢ K ↔ _
      rw [LinearEquiv.apply_symm_apply]
      exact Iff.rfl
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs]
      by_cases hy : y ∈ K
      · rw [uniformDensity, uniformDensity, indicator_of_mem (h3.2 ⟨hs, hy⟩), indicator_of_mem hy,
          volume_prodBody, ENNReal.toReal_mul, mul_inv, mul_comm]
        rfl
      · rw [uniformDensity, uniformDensity, indicator_of_notMem (fun h => hy (h3.1 h).2),
          indicator_of_notMem hy, zero_div]
    · rw [indicator_of_notMem hs, uniformDensity, indicator_of_notMem (fun h => hs (h3.1 h).1),
        ENNReal.ofReal_zero]
  have h0 : 0 ≤ uniformDensity K y / 2 :=
    div_nonneg (indicator_nonneg (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) _) zero_le_two
  simp_rw [h2]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul h0]
  congr 1
  ring

end ProdBody

/-- `C_{q,n+1}^unif ≤ C_{q,n}^unif`: the product of a body in `ℝⁿ` with `[-1, 1]` is a body in
`ℝⁿ⁺¹` whose uniform law projects to the uniform law on the original body. -/
theorem IsDeficitConstUnif.of_succ {q c : ℝ} {n : ℕ} (h : IsDeficitConstUnif q (n + 1) c) :
    IsDeficitConstUnif q n c := by
  intro K hK
  have hK' := isSymmConvexBody_prodBody hK
  exact (h _ hK').of_map hK'.isEvenLogConcaveDensityOn hK.isEvenLogConcaveDensityOn (dropLast n)
    (lawOf_uniformDensity_prodBody_map hK.2.1.measurableSet)

theorem IsDeficitConstUnif.of_le {q c : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (h : IsDeficitConstUnif q n c) : IsDeficitConstUnif q m c := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.of_succ

end BNT
