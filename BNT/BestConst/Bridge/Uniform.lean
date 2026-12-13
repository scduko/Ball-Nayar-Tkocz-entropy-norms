/-
# Centrally symmetric convex bodies and their uniform densities

General facts used in `BNT/BestConst/Bridge.lean`: linear images and preimages of centrally
symmetric convex bodies, and the basic properties of the uniform density of a set of positive
finite volume (measurability, log-concavity, total mass, the law it defines, and invariance under
volume preserving equivalences).
-/
import BNT.BestConst.Defs

open MeasureTheory Real Set
open scoped ENNReal

namespace BNT

/-! ### Linear images of centrally symmetric convex bodies -/

section Body

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- The preimage of a centrally symmetric convex body under a linear homeomorphism. -/
lemma IsSymmConvexBody.preimage {K : Set W} (hK : IsSymmConvexBody K) (e : V ≃L[ℝ] W) :
    IsSymmConvexBody (e ⁻¹' K) := by
  obtain ⟨hc, hcomp, hint, hsymm⟩ := hK
  refine ⟨hc.linear_preimage e.toLinearEquiv.toLinearMap,
    e.toHomeomorph.isCompact_preimage.2 hcomp, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hint
    refine ⟨e.symm y, ?_⟩
    have h := e.toHomeomorph.preimage_interior K
    have hmem : e.symm y ∈ e.toHomeomorph ⁻¹' interior K := by
      show e (e.symm y) ∈ interior K
      rw [e.apply_symm_apply]
      exact hy
    rw [h] at hmem
    exact hmem
  · intro x hx
    show e (-x) ∈ K
    rw [map_neg]
    exact hsymm _ hx

/-- The image of a centrally symmetric convex body under a linear homeomorphism. -/
lemma IsSymmConvexBody.image {K : Set V} (hK : IsSymmConvexBody K) (e : V ≃L[ℝ] W) :
    IsSymmConvexBody (e '' K) := by
  have h : e '' K = e.symm ⁻¹' K := e.toEquiv.image_eq_preimage_symm K
  rw [h]
  exact hK.preimage e.symm

end Body

/-! ### Uniform densities -/

section Uniform

variable {V : Type*} [MeasureSpace V]

lemma uniformDensity_nonneg (K : Set V) (x : V) : 0 ≤ uniformDensity K x :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.2 ENNReal.toReal_nonneg) x

lemma measurable_uniformDensity {K : Set V} (hK : MeasurableSet K) :
    Measurable (uniformDensity K) :=
  measurable_const.indicator hK

lemma integrable_uniformDensity {K : Set V} (hK : MeasurableSet K) (hfin : volume K ≠ ∞) :
    Integrable (uniformDensity K) :=
  (integrable_indicator_iff hK).2 (integrableOn_const hfin)

lemma integral_uniformDensity {K : Set V} (hK : MeasurableSet K) (h0 : volume K ≠ 0)
    (hfin : volume K ≠ ∞) : ∫ x, uniformDensity K x = 1 := by
  rw [uniformDensity, integral_indicator hK, setIntegral_const, smul_eq_mul, Measure.real]
  exact mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, hfin⟩)

/-- The law with the uniform density on `K` is the normalized restriction of the volume. -/
lemma withDensity_uniformDensity {K : Set V} (hK : MeasurableSet K) (h0 : volume K ≠ 0)
    (hfin : volume K ≠ ∞) :
    (volume.withDensity fun x => ENNReal.ofReal (uniformDensity K x)) =
      (volume K)⁻¹ • volume.restrict K := by
  have h : (fun x => ENNReal.ofReal (uniformDensity K x)) =
      K.indicator fun _ => (volume K)⁻¹ := by
    funext x
    by_cases hx : x ∈ K
    · rw [uniformDensity, indicator_of_mem hx, indicator_of_mem hx,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hfin), ENNReal.ofReal_toReal hfin]
    · rw [uniformDensity, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  rw [h, withDensity_indicator hK, withDensity_const]

/-- Uniform densities are transported by volume preserving equivalences. -/
lemma uniformDensity_preimage_equiv {W : Type*} [MeasureSpace W] (e : V ≃ᵐ W)
    (he : MeasurePreserving e volume volume) (K : Set W) (x : V) :
    uniformDensity (e ⁻¹' K) x = uniformDensity K (e x) := by
  unfold uniformDensity
  rw [he.measure_preimage_equiv]
  by_cases hx : e x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ e ⁻¹' K from hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ e ⁻¹' K from hx)]

end Uniform

section LogConcave

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A nonnegative constant function is log-concave. -/
lemma isLogConcave_const {c : ℝ} (hc : 0 ≤ c) : IsLogConcave fun _ : V => c := by
  refine ⟨fun _ => hc, fun _ _ θ h0 h1 => ?_⟩
  rw [← Real.rpow_add_of_nonneg hc (by linarith) h0, sub_add_cancel, Real.rpow_one]

/-- The uniform density on a convex set is log-concave. -/
lemma isLogConcave_uniformDensity [MeasureSpace V] {K : Set V} (hK : Convex ℝ K) :
    IsLogConcave (uniformDensity K) :=
  Approx.isLogConcave_indicator (isLogConcave_const (inv_nonneg.2 ENNReal.toReal_nonneg)) hK

end LogConcave

/-! ### Bodies in spaces with a locally finite measure positive on open sets -/

section BodyMeasure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MeasureSpace V]

lemma IsSymmConvexBody.measurableSet [T2Space V] [OpensMeasurableSpace V] {K : Set V}
    (hK : IsSymmConvexBody K) : MeasurableSet K :=
  hK.2.1.isClosed.measurableSet

lemma IsSymmConvexBody.volume_ne_zero [(volume : Measure V).IsOpenPosMeasure] {K : Set V}
    (hK : IsSymmConvexBody K) : volume K ≠ 0 :=
  ((isOpen_interior.measure_pos volume hK.2.2.1).trans_le (measure_mono interior_subset)).ne'

lemma IsSymmConvexBody.volume_ne_top [IsFiniteMeasureOnCompacts (volume : Measure V)] {K : Set V}
    (hK : IsSymmConvexBody K) : volume K ≠ ∞ :=
  hK.2.1.measure_lt_top.ne

lemma IsSymmConvexBody.uniformDensity_even {K : Set V} (hK : IsSymmConvexBody K) (x : V) :
    uniformDensity K (-x) = uniformDensity K x := by
  unfold uniformDensity
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, indicator_of_mem (hK.2.2.2 x hx)]
  · have hx' : -x ∉ K := fun h => hx (by simpa using hK.2.2.2 _ h)
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

end BodyMeasure

end BNT
