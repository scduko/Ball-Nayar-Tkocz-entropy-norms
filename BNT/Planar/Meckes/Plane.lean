/-
# Planar preliminaries for the covariance determinant (Section 8.3)

Elementary facts on the plane `ℝ × ℝ` used in the vertex motion: the determinant `det2 u v` of
two vectors, lines are Lebesgue null, subdivision of segments, linear and affine maps given by
matrices together with the change of variables formula, and central symmetry of convex hulls.
-/
import Mathlib

open MeasureTheory Set
open scoped Pointwise

namespace BNT.Meckes

/-- The determinant of two vectors of the plane. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- `det2 d` as a linear functional. -/
def det2L (d : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ := d.1 • LinearMap.snd ℝ ℝ ℝ - d.2 • LinearMap.fst ℝ ℝ ℝ

@[simp] theorem det2L_apply (d x : ℝ × ℝ) : det2L d x = det2 d x := by
  simp [det2L, det2]

theorem isLinearMap_det2 (d : ℝ × ℝ) : IsLinearMap ℝ (det2 d) := by
  have h := (det2L d).isLinear
  have : (det2L d : ℝ × ℝ → ℝ) = det2 d := funext (det2L_apply d)
  rwa [this] at h

theorem continuous_det2 (d : ℝ × ℝ) : Continuous (det2 d) := by
  unfold det2; fun_prop

theorem det2_add_right (d x y : ℝ × ℝ) : det2 d (x + y) = det2 d x + det2 d y := by
  simp only [det2, Prod.fst_add, Prod.snd_add]; ring

theorem det2_sub_right (d x y : ℝ × ℝ) : det2 d (x - y) = det2 d x - det2 d y := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

theorem det2_smul_right (d x : ℝ × ℝ) (a : ℝ) : det2 d (a • x) = a * det2 d x := by
  simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det2_neg_right (d x : ℝ × ℝ) : det2 d (-x) = -det2 d x := by
  simp only [det2, Prod.fst_neg, Prod.snd_neg]; ring

theorem det2_self (d : ℝ × ℝ) : det2 d d = 0 := by
  simp only [det2]; ring

theorem det2_swap (u v : ℝ × ℝ) : det2 u v = -det2 v u := by
  simp only [det2]; ring

/-- A vector with vanishing determinants against two independent vectors vanishes. -/
theorem eq_zero_of_det2_eq_zero {d u v : ℝ × ℝ} (hu : det2 d u = 0) (hv : det2 d v = 0)
    (huv : det2 u v ≠ 0) : d = 0 := by
  simp only [det2] at hu hv huv
  have h1 : d.1 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.1 * hv - v.1 * hu
  have h2 : d.2 * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.2 * hv - v.2 * hu
  have h1' : d.1 = 0 := by rcases mul_eq_zero.mp h1 with h | h; exacts [h, absurd h huv]
  have h2' : d.2 = 0 := by rcases mul_eq_zero.mp h2 with h | h; exacts [h, absurd h huv]
  exact Prod.ext h1' h2'

/-- Lines are Lebesgue null. -/
theorem volume_det2_eq (d : ℝ × ℝ) (hd : d ≠ 0) (k : ℝ) :
    volume {x : ℝ × ℝ | det2 d x = k} = 0 := by
  rcases Set.eq_empty_or_nonempty {x : ℝ × ℝ | det2 d x = k} with h | ⟨x₀, hx₀⟩
  · rw [h]; exact measure_empty
  have hsub : {x : ℝ × ℝ | det2 d x = k} ⊆
      (AffineSubspace.mk' x₀ (LinearMap.ker (det2L d)) : Set (ℝ × ℝ)) := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub,
      det2L_apply, det2L_apply]
    change det2 d x = k at hx
    change det2 d x₀ = k at hx₀
    rw [hx, hx₀, sub_self]
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ ?_)
  intro htop
  have hmem : x₀ + (-d.2, d.1) ∈ AffineSubspace.mk' x₀ (LinearMap.ker (det2L d)) := by
    rw [htop]; exact AffineSubspace.mem_top _ _ _
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left,
    det2L_apply] at hmem
  simp only [det2] at hmem
  apply hd
  have h1 : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  have h2 : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  exact Prod.ext h1 h2

/-- A point of a segment subdivides it. -/
theorem segment_subset_union {E : Type*} [AddCommGroup E] [Module ℝ E] {x y z : E}
    (hz : z ∈ segment ℝ x y) : segment ℝ x y ⊆ segment ℝ x z ∪ segment ℝ z y := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  intro p hp
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  rcases le_total s θ with h | h
  · left
    have h1 : s ∈ segment ℝ 0 θ := by rw [segment_eq_Icc hθ.1]; exact ⟨hs.1, h⟩
    have h2 := mem_image_of_mem (AffineMap.lineMap x y) h1
    rwa [image_segment, AffineMap.lineMap_apply_zero] at h2
  · right
    have h1 : s ∈ segment ℝ θ 1 := by rw [segment_eq_Icc hθ.2]; exact ⟨h, hs.2⟩
    have h2 := mem_image_of_mem (AffineMap.lineMap x y) h1
    rwa [image_segment, AffineMap.lineMap_apply_one] at h2

/-- Convex combinations of three points of a convex set. -/
theorem combo3_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    {x y z : E} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (habc : a + b + c = 1) : a • x + b • y + c • z ∈ s := by
  have h := hs.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![x, y, z])
    (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, habc])
    (by intro i _; fin_cases i <;> simp [hx, hy, hz])
  simpa [Fin.sum_univ_three] using h

/-- The convex hull of a centrally symmetric set is centrally symmetric. -/
theorem neg_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : ∀ x ∈ s, -x ∈ s) {x : E} (hx : x ∈ convexHull ℝ s) : -x ∈ convexHull ℝ s := by
  have h : s ⊆ -convexHull ℝ s := fun y hy => by
    rw [Set.mem_neg]; exact subset_convexHull ℝ s (hs y hy)
  have := convexHull_min h (convex_convexHull ℝ s).neg hx
  rwa [Set.mem_neg] at this

/-- A convex centrally symmetric set contains the origin as soon as it is nonempty. -/
theorem zero_mem_of_symm {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hc : Convex ℝ s) (hs : ∀ x ∈ s, -x ∈ s) {x : E} (hx : x ∈ s) : (0 : E) ∈ s := by
  have := hc hx (hs x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa using this

/-! ### Linear and affine maps of the plane -/

/-- The linear map of the plane with matrix `!![a, b; c, d]`. -/
noncomputable def linMap (a b c d : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d]

@[simp] theorem linMap_apply (a b c d : ℝ) (x : ℝ × ℝ) :
    linMap a b c d x = (a * x.1 + b * x.2, c * x.1 + d * x.2) :=
  Matrix.toLin_finTwoProd_apply a b c d x

theorem det_linMap (a b c d : ℝ) : LinearMap.det (linMap a b c d) = a * d - b * c := by
  rw [linMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

/-- The affine map `x ↦ !![a, b; c, d] x + v` of the plane. -/
noncomputable def affMap (a b c d : ℝ) (v : ℝ × ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  (linMap a b c d).toAffineMap + AffineMap.const ℝ _ v

@[simp] theorem affMap_apply (a b c d : ℝ) (v x : ℝ × ℝ) :
    affMap a b c d v x = (a * x.1 + b * x.2 + v.1, c * x.1 + d * x.2 + v.2) := by
  ext <;> simp [affMap]

theorem affMap_injective {a b c d : ℝ} (v : ℝ × ℝ) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (affMap a b c d v) := by
  intro x y hxy
  simp only [affMap_apply, Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := hxy
  have e1 : (a * d - b * c) * (x.1 - y.1) = 0 := by linear_combination d * h1 - b * h2
  have e2 : (a * d - b * c) * (x.2 - y.2) = 0 := by linear_combination a * h2 - c * h1
  have e1' : x.1 - y.1 = 0 := by rcases mul_eq_zero.mp e1 with h | h; exacts [absurd h hdet, h]
  have e2' : x.2 - y.2 = 0 := by rcases mul_eq_zero.mp e2 with h | h; exacts [absurd h hdet, h]
  exact Prod.ext (sub_eq_zero.mp e1') (sub_eq_zero.mp e2')

/-- Change of variables for an affine map of the plane. -/
theorem setIntegral_affMap_image (a b c d : ℝ) (v : ℝ × ℝ) (hdet : a * d - b * c ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (g : ℝ × ℝ → ℝ) :
    ∫ x in affMap a b c d v '' S, g x = |a * d - b * c| * ∫ x in S, g (affMap a b c d v x) := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt (affMap a b c d v)
      (LinearMap.toContinuousLinearMap (linMap a b c d)) S x := by
    intro x _
    have h := ((LinearMap.toContinuousLinearMap (linMap a b c d)).hasFDerivAt (x := x)).add_const v
    exact h.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hf'
    ((affMap_injective v hdet).injOn) g]
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  congr 2
  exact det_linMap a b c d

/-- The area of an affine image. -/
theorem volume_real_affMap_image (a b c d : ℝ) (v : ℝ × ℝ) (hdet : a * d - b * c ≠ 0)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume.real (affMap a b c d v '' S) = |a * d - b * c| * volume.real S := by
  have h := setIntegral_affMap_image a b c d v hdet hS (fun _ => (1 : ℝ))
  simpa [setIntegral_const] using h

end BNT.Meckes
