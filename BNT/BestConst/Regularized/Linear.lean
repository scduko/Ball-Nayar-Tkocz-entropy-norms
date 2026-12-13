/-
# Invertible linear maps of the plane and lines of projections

Let `A` be an invertible linear map of the plane and `(Z', Y') = A (Z, Y)`. Then
`Z' + t Y' = u₁ Z + u₂ Y`, where `(u₁, u₂) = Aᵀ (1, t)` is affine in `t`
(`BNT.Prop51.lineCoeff₁`, `BNT.Prop51.lineCoeff₂`) and does not vanish.

* `BNT.Prop51.det_plane` : the determinant of a linear map of the plane in terms of the images
  of the coordinate vectors.
* `BNT.Prop51.integral_comp_symm_plane`, `BNT.Prop51.integrable_comp_symm_plane` : the linear
  change of variables `∫ G (A⁻¹ x) dx = |det A| ∫ G`.
* `BNT.Prop51.integral_symm_line` : the change of variables along a line: if `u₁ ≠ 0`, then
  `∫ G (A⁻¹ (z - t y, y)) dy = |det A| |u₁|⁻¹ ∫ G (z/u₁ - (u₂/u₁) y, y) dy`.
* `BNT.Prop51.normLin` : the maps `(z, y) ↦ (α (z + t y), β y)` used for the shears and for the
  normalization (5.3).
-/
import BNT.Defs

open MeasureTheory Real Set

namespace BNT

namespace Prop51

/-- The determinant of a linear map of the plane. -/
lemma det_plane (f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det f = (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

/-- A linear map of the plane in coordinates. -/
lemma apply_plane (f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (x : ℝ × ℝ) :
    f x = (x.1 * (f (1, 0)).1 + x.2 * (f (0, 1)).1, x.1 * (f (1, 0)).2 + x.2 * (f (0, 1)).2) := by
  have h : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul]
  ext <;> simp

/-- The coefficient of `Z` in `Z' + t Y'`, where `(Z', Y') = A (Z, Y)`. -/
def lineCoeff₁ (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) : ℝ := (A (1, 0)).1 + t * (A (1, 0)).2

/-- The coefficient of `Y` in `Z' + t Y'`, where `(Z', Y') = A (Z, Y)`. -/
def lineCoeff₂ (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) : ℝ := (A (0, 1)).1 + t * (A (0, 1)).2

lemma det_plane_ne_zero (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 :=
  A.isUnit_det'.ne_zero

/-- `det A = d u₁ - c u₂` for `A = (a b; c d)`. -/
lemma det_plane_eq_lineCoeff (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) :
    LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      lineCoeff₁ A t * (A (0, 1)).2 - lineCoeff₂ A t * (A (1, 0)).2 := by
  rw [det_plane]
  simp only [lineCoeff₁, lineCoeff₂, LinearEquiv.coe_coe]
  ring

/-- The direction `Aᵀ (1, t)` does not vanish. -/
lemma lineCoeff_ne_zero (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) :
    lineCoeff₁ A t ≠ 0 ∨ lineCoeff₂ A t ≠ 0 := by
  by_contra h
  push Not at h
  have := det_plane_eq_lineCoeff A t
  rw [h.1, h.2, zero_mul, zero_mul, sub_zero] at this
  exact det_plane_ne_zero A this

/-- The linear change of variables in the plane. -/
theorem map_symm_plane (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    Measure.map A.symm (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (f := (A.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (det_plane_ne_zero A.symm)
  rw [LinearEquiv.det_coe_symm, inv_inv] at h
  exact h

lemma measurableEmbedding_symm_plane (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    MeasurableEmbedding (A.symm : ℝ × ℝ → ℝ × ℝ) :=
  A.symm.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

theorem integral_comp_symm_plane (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) :
    ∫ x, G (A.symm x) = |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * ∫ x, G x := by
  rw [← (measurableEmbedding_symm_plane A).integral_map, map_symm_plane, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

theorem integrable_comp_symm_plane (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {G : ℝ × ℝ → ℝ}
    (hG : Integrable G) : Integrable fun x => G (A.symm x) := by
  have h : Integrable G (Measure.map A.symm (volume : Measure (ℝ × ℝ))) := by
    rw [map_symm_plane]
    exact hG.smul_measure ENNReal.ofReal_ne_top
  exact (measurableEmbedding_symm_plane A).integrable_map_iff.1 h

/-- The preimage under `A` of the point `(z - t y, y)` of the line `x₁ + t x₂ = z`. -/
lemma symm_line (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {t : ℝ} (h : lineCoeff₁ A t ≠ 0) (z y : ℝ) :
    A.symm (z - t * y, y) =
      ((lineCoeff₁ A t)⁻¹ * z - lineCoeff₂ A t / lineCoeff₁ A t *
          (lineCoeff₁ A t / LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * y +
            -((A (1, 0)).2 * z / LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))),
        lineCoeff₁ A t / LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * y +
          -((A (1, 0)).2 * z / LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))) := by
  have hΔ := det_plane_ne_zero A
  have hΔe := det_plane_eq_lineCoeff A t
  rw [LinearEquiv.symm_apply_eq, ← LinearEquiv.coe_coe, apply_plane]
  generalize LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = Δ at hΔ hΔe ⊢
  simp only [lineCoeff₁, lineCoeff₂, LinearEquiv.coe_coe] at h hΔe ⊢
  generalize (A (1, 0)).1 = a at *
  generalize (A (1, 0)).2 = c at *
  generalize (A (0, 1)).1 = b at *
  generalize (A (0, 1)).2 = d at *
  ext
  · simp only
    field_simp
    rw [hΔe]
    ring
  · simp only
    field_simp
    rw [hΔe]
    ring

/-- The change of variables along the line `x₁ + t x₂ = z`: if `(Z', Y') = A (Z, Y)` and
`Z' + t Y' = u₁ Z + u₂ Y` with `u₁ ≠ 0`, then
`∫ G (A⁻¹ (z - t y, y)) dy = |det A| |u₁|⁻¹ ∫ G (z/u₁ - (u₂/u₁) y, y) dy`. -/
theorem integral_symm_line (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) {t : ℝ}
    (h : lineCoeff₁ A t ≠ 0) (z : ℝ) :
    ∫ y, G (A.symm (z - t * y, y)) =
      |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * (|lineCoeff₁ A t|⁻¹ *
        ∫ y, G ((lineCoeff₁ A t)⁻¹ * z - lineCoeff₂ A t / lineCoeff₁ A t * y, y)) := by
  have hΔ := det_plane_ne_zero A
  simp_rw [symm_line A h z]
  set Δ := LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) with hΔdef
  set H : ℝ → ℝ := fun y => G ((lineCoeff₁ A t)⁻¹ * z - lineCoeff₂ A t / lineCoeff₁ A t * y, y)
    with hH
  have e : ∀ y, G ((lineCoeff₁ A t)⁻¹ * z - lineCoeff₂ A t / lineCoeff₁ A t *
      (lineCoeff₁ A t / Δ * y + -((A (1, 0)).2 * z / Δ)),
        lineCoeff₁ A t / Δ * y + -((A (1, 0)).2 * z / Δ)) =
      (fun y => H (y + -((A (1, 0)).2 * z / Δ))) (lineCoeff₁ A t / Δ * y) := fun y => rfl
  simp_rw [e]
  rw [Measure.integral_comp_mul_left (fun y => H (y + -((A (1, 0)).2 * z / Δ)))
    (lineCoeff₁ A t / Δ), integral_add_right_eq_self H, smul_eq_mul, inv_div, abs_div,
    div_eq_mul_inv, mul_assoc]

/-! ### The maps `(z, y) ↦ (α (z + t y), β y)` and the exchange of coordinates -/

lemma contDiff_lineCoeff₁ (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (lineCoeff₁ A) :=
  contDiff_const.add (contDiff_id.mul contDiff_const)

lemma contDiff_lineCoeff₂ (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (lineCoeff₂ A) :=
  contDiff_const.add (contDiff_id.mul contDiff_const)

/-- The linear map `(z, y) ↦ (α (z + t y), β y)`: a shear followed by a rescaling of the
coordinates. -/
noncomputable def normLin (α β t : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (α * (x.1 + t * x.2), β * x.2)
  invFun x := (x.1 / α - t * (x.2 / β), x.2 / β)
  map_add' x y := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Prod.snd_add]
      ring
  map_smul' c x := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
  left_inv x := by
    ext
    · simp only
      field_simp
      ring
    · simp only
      field_simp
  right_inv x := by
    ext
    · simp only
      field_simp
      ring
    · simp only
      field_simp

variable {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (t : ℝ)

lemma normLin_apply (x : ℝ × ℝ) : normLin α β t hα hβ x = (α * (x.1 + t * x.2), β * x.2) := rfl

lemma normLin_symm_apply (x : ℝ × ℝ) :
    (normLin α β t hα hβ).symm x = (x.1 / α - t * (x.2 / β), x.2 / β) := rfl

lemma det_normLin :
    LinearMap.det (normLin α β t hα hβ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = α * β := by
  rw [det_plane]
  simp [normLin_apply]

lemma lineCoeff₁_normLin (s : ℝ) : lineCoeff₁ (normLin α β t hα hβ) s = α := by
  simp [lineCoeff₁, normLin_apply]

lemma lineCoeff₂_normLin (s : ℝ) : lineCoeff₂ (normLin α β t hα hβ) s = α * t + s * β := by
  simp [lineCoeff₂, normLin_apply]

lemma det_prodComm_trans (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det (((LinearEquiv.prodComm ℝ ℝ ℝ).trans A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
  rw [det_plane, det_plane]
  simp

lemma lineCoeff₁_prodComm_trans (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) :
    lineCoeff₁ ((LinearEquiv.prodComm ℝ ℝ ℝ).trans A) t = lineCoeff₂ A t := by
  simp [lineCoeff₁, lineCoeff₂]

lemma lineCoeff₂_prodComm_trans (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (t : ℝ) :
    lineCoeff₂ ((LinearEquiv.prodComm ℝ ℝ ℝ).trans A) t = lineCoeff₁ A t := by
  simp [lineCoeff₁, lineCoeff₂]

end Prop51

end BNT
