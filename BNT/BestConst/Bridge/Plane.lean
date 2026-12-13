/-
# Linear changes of variables in the plane

* `BNT.planeEquiv` : the coordinates `x ↦ (x 0, x 1)` on `EuclideanSpace ℝ (Fin 2)`, a volume
  preserving linear homeomorphism onto `ℝ × ℝ`.
* `BNT.shearEquiv`, `BNT.vshearEquiv` : the shears `(z, y) ↦ (z - t y, y)` and
  `(z, y) ↦ (z, y + z)` as volume preserving linear homeomorphisms of `ℝ × ℝ`.
* `BNT.innerEquiv` : for linearly independent `u, v` in the Euclidean plane, the linear
  homeomorphism `x ↦ (⟪u, x⟫, ⟪v, x⟫)`.
* `BNT.map_withDensity_uniformDensity` : the image of a uniform law under a linear homeomorphism
  is the uniform law on the image.
* `BNT.map_line_withDensity_ofReal` : if `(Z, Y)` has density `F`, then `Z + t Y` has density
  `lineDensity F t`.
-/
import BNT.BestConst.Bridge.Uniform

open MeasureTheory Real Set
open scoped ENNReal NNReal InnerProductSpace

namespace BNT

/-! ### Volume preserving linear homeomorphisms -/

section Transport

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MeasureSpace V]
  [BorelSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [MeasureSpace W]
  [BorelSpace W]

/-- Uniform densities are transported by volume preserving linear homeomorphisms. -/
lemma uniformDensity_preimage_linear (e : V ≃L[ℝ] W) (he : MeasurePreserving e volume volume)
    (K : Set W) (x : V) : uniformDensity (e ⁻¹' K) x = uniformDensity K (e x) :=
  uniformDensity_preimage_equiv e.toHomeomorph.toMeasurableEquiv he K x

/-- The image of a measure with density under a measure preserving equivalence. -/
lemma map_withDensity_comp_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (g : β → ℝ≥0∞) :
    (μ.withDensity fun x => g (e x)).map e = ν.withDensity g := by
  have h := HigherDim.map_withDensity_equiv μ e (fun x => g (e x))
  rw [he.map_eq] at h
  rw [h]
  congr 1
  funext y
  simp

end Transport

/-! ### The shears and the swap -/

/-- The shear `(z, y) ↦ (z - t y, y)` as a linear homeomorphism of the plane. -/
noncomputable def shearEquiv (t : ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1 - t * x.2, x.2)
      invFun := fun x => (x.1 + t * x.2, x.2)
      map_add' := fun x y => by ext <;> simp; ring
      map_smul' := fun c x => by ext <;> simp; ring
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

lemma shearEquiv_apply (t : ℝ) (x : ℝ × ℝ) : shearEquiv t x = (x.1 - t * x.2, x.2) := rfl

lemma shearEquiv_symm_apply (t : ℝ) (x : ℝ × ℝ) :
    (shearEquiv t).symm x = (x.1 + t * x.2, x.2) := rfl

lemma measurePreserving_shearEquiv (t : ℝ) : MeasurePreserving (shearEquiv t) volume volume :=
  measurePreserving_shearMap t

/-- The shear `(z, y) ↦ (z, y + z)` as a linear homeomorphism of the plane. -/
noncomputable def vshearEquiv : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x.1, x.2 + x.1)
      invFun := fun x => (x.1, x.2 - x.1)
      map_add' := fun x y => by ext <;> simp; ring
      map_smul' := fun c x => by ext <;> simp; ring
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp }

lemma vshearEquiv_apply (x : ℝ × ℝ) : vshearEquiv x = (x.1, x.2 + x.1) := rfl

lemma measurePreserving_vshearEquiv : MeasurePreserving vshearEquiv volume volume :=
  measurePreserving_vshearMap

lemma measurePreserving_prodComm :
    MeasurePreserving (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

/-- The shear of a uniform density is the uniform density on the sheared set. -/
lemma shear_uniformDensity_preimage (t : ℝ) (K : Set (ℝ × ℝ)) :
    shear t (uniformDensity K) = uniformDensity (shearEquiv t ⁻¹' K) := by
  funext x
  exact (uniformDensity_preimage_linear (shearEquiv t) (measurePreserving_shearEquiv t) K x).symm

lemma vshear_uniformDensity (K : Set (ℝ × ℝ)) :
    vshear (uniformDensity K) = uniformDensity (vshearEquiv ⁻¹' K) := by
  funext x
  exact (uniformDensity_preimage_linear vshearEquiv measurePreserving_vshearEquiv K x).symm

lemma swap_uniformDensity (K : Set (ℝ × ℝ)) :
    (fun x : ℝ × ℝ => uniformDensity K x.swap) =
      uniformDensity (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ ⁻¹' K) := by
  funext x
  exact (uniformDensity_preimage_linear (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
    measurePreserving_prodComm K x).symm

/-! ### The Euclidean plane -/

/-- The coordinates `x ↦ (x 0, x 1)` of the Euclidean plane. -/
noncomputable def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

lemma planeEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) : planeEquiv x = (x 0, x 1) := rfl

lemma measurePreserving_planeEquiv : MeasurePreserving planeEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma inner_single_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ,
      ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) = planeEquiv x := by
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, planeEquiv_apply]
  simp

/-- For linearly independent `u, v` in the Euclidean plane, `x ↦ (⟪u, x⟫, ⟪v, x⟫)` is a linear
homeomorphism onto `ℝ × ℝ`. -/
noncomputable def innerEquiv {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : LinearIndependent ℝ ![u, v]) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.ofBijective ((innerₛₗ ℝ u).prod (innerₛₗ ℝ v))
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
      (HigherDim.surjective_inner_prod huv), HigherDim.surjective_inner_prod huv⟩
    ).toContinuousLinearEquiv

lemma innerEquiv_apply {u v : EuclideanSpace ℝ (Fin 2)} (huv : LinearIndependent ℝ ![u, v])
    (x : EuclideanSpace ℝ (Fin 2)) : innerEquiv huv x = (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) := rfl

/-- In the Euclidean plane every nonzero vector is part of a linearly independent pair. -/
lemma exists_linearIndependent_pair {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![u, w] := by
  by_contra hcon
  push Not at hcon
  have key : ∀ w : EuclideanSpace ℝ (Fin 2), ∃ a : ℝ, w = a • u := fun w =>
    HigherDim.exists_eq_smul_of_not_linearIndependent hu (hcon w)
  obtain ⟨a, ha⟩ := key (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  obtain ⟨b, hb⟩ := key (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have ha0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ha
  have ha1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ha
  have hb0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hb
  have hb1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hb
  simp at ha0 ha1 hb0 hb1
  rcases ha1 with h | h
  · rw [h] at ha0
    simp at ha0
  · rw [h] at hb1
    simp at hb1

/-! ### Linear images of uniform laws -/

section Image

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [(volume : Measure W).IsAddHaarMeasure]

/-- The image of the uniform law on `K` under a linear homeomorphism `e` is the uniform law on
`e '' K`: the image of the volume is a multiple of the volume. -/
lemma map_withDensity_uniformDensity (e : V ≃L[ℝ] W) {K : Set V} (hK : MeasurableSet K)
    (h0 : volume K ≠ 0) (hfin : volume K ≠ ∞) :
    (volume.withDensity fun x => ENNReal.ofReal (uniformDensity K x)).map e =
      volume.withDensity fun y => ENNReal.ofReal (uniformDensity (e '' K) y) := by
  have hem : Measurable e := e.continuous.measurable
  have : ((volume : Measure V).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  set c : ℝ≥0 := ((volume : Measure V).map e).addHaarScalarFactor volume with hc_def
  have hc : (volume : Measure V).map e = (c : ℝ≥0∞) • (volume : Measure W) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hK' : MeasurableSet (e '' K) :=
    (e.toHomeomorph.toMeasurableEquiv.measurableSet_image (s := K)).2 hK
  have hpre : e ⁻¹' (e '' K) = K := e.injective.preimage_image K
  have hvol : volume K = c * volume (e '' K) := by
    have h := congrArg (fun μ : Measure W => μ (e '' K)) hc
    simp only [Measure.map_apply hem hK', hpre, smul_apply, smul_eq_mul] at h
    exact h
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hvol
    exact h0 hvol
  have hv0 : volume (e '' K) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hvol
    exact h0 hvol
  have hvfin : volume (e '' K) ≠ ∞ := by
    intro h
    rw [h, ENNReal.mul_top hc0] at hvol
    exact hfin hvol
  have hres : (volume.restrict K).map e = (c : ℝ≥0∞) • volume.restrict (e '' K) := by
    rw [← Measure.restrict_smul, ← hc, Measure.restrict_map hem hK', hpre]
  rw [withDensity_uniformDensity hK h0 hfin, withDensity_uniformDensity hK' hv0 hvfin,
    Measure.map_smul _ hem.aemeasurable, hres, smul_smul]
  congr 1
  rw [hvol, ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm _ (c : ℝ≥0∞),
    ← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.coe_ne_top, one_mul]

end Image

/-! ### The law of `Z + t Y` -/

section Line

/-- If `(Z, Y)` has density `G`, then `Z + t Y` has density `s ↦ ∫ G(s - t y, y) dy`. -/
lemma map_line_withDensity {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) (t : ℝ) :
    (volume.withDensity G).map (fun x : ℝ × ℝ => x.1 + t * x.2) =
      volume.withDensity fun s => ∫⁻ y, G (s - t * y, y) := by
  have hm : Measurable fun x : ℝ × ℝ => x.1 + t * x.2 :=
    measurable_fst.add (measurable_const.mul measurable_snd)
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hG.indicator (hm hS)).aemeasurable]
  have h1 : ∀ y, ∫⁻ z, ((fun x : ℝ × ℝ => x.1 + t * x.2) ⁻¹' S).indicator G (z, y) =
      ∫⁻ s, S.indicator (fun s => G (s - t * y, y)) s := by
    intro y
    rw [← lintegral_add_right_eq_self (fun s => S.indicator (fun s => G (s - t * y, y)) s)
      (t * y)]
    refine lintegral_congr fun z => ?_
    show _ = S.indicator (fun s => G (s - t * y, y)) (z + t * y)
    by_cases h : z + t * y ∈ S
    · have h' : (z, y) ∈ (fun x : ℝ × ℝ => x.1 + t * x.2) ⁻¹' S := h
      rw [indicator_of_mem h, indicator_of_mem h', add_sub_cancel_right]
    · have h' : (z, y) ∉ (fun x : ℝ × ℝ => x.1 + t * x.2) ⁻¹' S := h
      rw [indicator_of_notMem h, indicator_of_notMem h']
  simp_rw [h1]
  have hmeas : Measurable
      (Function.uncurry fun y s => S.indicator (fun s => G (s - t * y, y)) s) := by
    have e : (Function.uncurry fun y s => S.indicator (fun s => G (s - t * y, y)) s) =
        (Prod.snd ⁻¹' S).indicator (fun p : ℝ × ℝ => G (p.2 - t * p.1, p.1)) := by
      funext p
      show S.indicator (fun s => G (s - t * p.1, p.1)) p.2 = _
      by_cases h : p.2 ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (show p ∈ Prod.snd ⁻¹' S from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ Prod.snd ⁻¹' S from h)]
    rw [e]
    exact (hG.comp ((measurable_snd.sub (measurable_const.mul measurable_fst)).prodMk
      measurable_fst)).indicator (measurable_snd hS)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ S
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, lintegral_zero]

variable {F : ℝ × ℝ → ℝ}

/-- `Z + t Y` has density `lineDensity F t`. -/
lemma map_line_withDensity_ofReal (hF : IsEvenLogConcaveDensity F) (hFm : Measurable F) (t : ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map (fun x : ℝ × ℝ => x.1 + t * x.2) =
      volume.withDensity fun s => ENNReal.ofReal (lineDensity F t s) := by
  rw [map_line_withDensity hFm.ennreal_ofReal]
  congr 1
  funext s
  rw [lineDensity, ofReal_integral_eq_lintegral_ofReal (hF.integrable_section t s)
    (ae_of_all _ fun y => hF.logConcave.nonneg _)]

lemma measurable_lineDensity (hFm : Measurable F) (t : ℝ) : Measurable (lineDensity F t) := by
  have h : Measurable fun p : ℝ × ℝ => F (p.1 - t * p.2, p.2) :=
    hFm.comp ((measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

end Line

end BNT
