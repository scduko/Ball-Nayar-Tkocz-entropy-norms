/-
# Regularized pairs up to linear maps, and Proposition 5.1 in the paper's form

The paper calls a pair *regularized* if it is the sum of a compactly supported even log-concave
pair and an independent nondegenerate centered Gaussian, and notes that invertible linear maps
preserve this class. `IsRegular` (in `BNT/RegularDefs.lean`) is the subclass in which the
compactly supported summand has a bounded density on a box and the Gaussian is isotropic.
`IsRegularized` is its closure under invertible linear maps: the pairs `A (Z, Y)` with `(Z, Y)`
regular in the sense of `IsRegular` and `A` an invertible linear map of the plane. These are the
sums of a compactly supported even log-concave pair *with a density* and an independent
nondegenerate centered Gaussian. (The paper also allows the first summand to be supported on a
line or at a point; those pairs are not included.)

Main statements, for `0 < q < ∞`, with `N_q(t) = N_q(Z + tY)` and `σ(t) = σ(Z + tY)`:

* `IsRegularized.exists_hasDerivAt_entropyPow`: `N_q` is twice differentiable;
* `isDeficitConst_iff_curvature`: **Proposition 5.1**. The deficit bound (1.3) holds with constant
  `c` in every dimension if and only if `N_q''(0) ≥ c σ''(0)` for every regularized pair normalized
  by (5.3), `p(0) = F(0,0) = 1`;
* `isGLB_curvatureRatios`: (5.5), `C_q = inf N_q''(0)/σ''(0)` over these pairs.

If `(Z', Y') = A (Z, Y)` then `Z' + t Y' = u₁ Z + u₂ Y` with `(u₁, u₂) = Aᵀ (1, t)` affine in `t`
and nonzero, so that `N_q(Z' + t Y')` is `|u₁| N_q(Z + (u₂/u₁) Y)` where `u₁ ≠ 0` and
`|u₂| N_q(Y + (u₁/u₂) Z)` where `u₂ ≠ 0` (`entropyPow_lineDensity_mapDensity`,
`entropyPow_lineDensity_mapDensity_swap`). Since `(Y, Z)` is regular when `(Z, Y)` is, this
gives the twice differentiability for `IsRegularized` from that for `IsRegular`.

Necessity in Proposition 5.1 follows from the convexity of `N_q - c σ` along the lines of every
even log-concave pair (`IsCurvatureConst.lineConvex`). For the sufficiency, the criterion applied
to the normalized pair `(α (Z + t₀ Y), β Y)`, `α = p_{t₀}(0)`, `β = F(0,0)/α`, gives
`N_q''(t₀) ≥ c σ''(t₀)` for a regular pair `(Z, Y)` (`IsRegular.exists_isRegularized_normalized`),
hence `IsCurvatureConst q c`, and `isDeficitConst_iff_isCurvatureConst` applies.

The linear algebra and the calculus lemmas are in `BNT/BestConst/Regularized/Linear.lean`,
`BNT/BestConst/Regularized/Calculus.lean` and `BNT/BestConst/Regularized/Swap.lean`.
-/
import BNT.BestConst.Bridge
import BNT.Deficit.NormalizedBounds
import BNT.SecondVariation
import BNT.OptimalOrder
import BNT.BestConst.Regularized.Linear
import BNT.BestConst.Regularized.Calculus
import BNT.BestConst.Regularized.Swap

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The density of `A (Z, Y)` when `(Z, Y)` has density `F` and `A` is an invertible linear map
of the plane. -/
noncomputable def mapDensity (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))|⁻¹ * F (A.symm x)

/-- Regularized pairs, closed under invertible linear maps: linear images of the pairs of
`IsRegular`. -/
def IsRegularized (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ (F₀ : ℝ × ℝ → ℝ) (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)), IsRegular F₀ ∧ F = mapDensity A F₀

/-! ### Linear images of planar densities -/

section MapDensity

open Prop51

variable {F : ℝ × ℝ → ℝ}

lemma mapDensity_refl (F : ℝ × ℝ → ℝ) : mapDensity (LinearEquiv.refl ℝ (ℝ × ℝ)) F = F := by
  funext x
  simp [mapDensity]

/-- `B (A (Z, Y))` has density `mapDensity B (mapDensity A F)`. -/
lemma mapDensity_mapDensity (A B : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :
    mapDensity B (mapDensity A F) = mapDensity (A.trans B) F := by
  funext x
  have h : LinearMap.det ((A.trans B : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      LinearMap.det (B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    rw [← LinearMap.det_comp]
    rfl
  simp only [mapDensity, h, abs_mul, mul_inv, LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  ring

/-- The density of `(Z + tY, Y)` as a linear image. -/
lemma shear_eq_mapDensity (t : ℝ) (F : ℝ × ℝ → ℝ) :
    shear t F = mapDensity (normLin 1 1 t one_ne_zero one_ne_zero) F := by
  funext x
  simp only [mapDensity, shear, det_normLin, normLin_symm_apply]
  simp

/-- The density of `A (Z, Y)` in terms of the density of `(Y, Z)`. -/
lemma mapDensity_swap (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :
    mapDensity A F = mapDensity ((LinearEquiv.prodComm ℝ ℝ ℝ).trans A) (fun x => F x.swap) := by
  funext x
  simp only [mapDensity, det_prodComm_trans, abs_neg, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply]
  simp

/-- `mapDensity A F` is a density of the image law: if `(Z, Y)` has density `F`, then `A (Z, Y)`
has density `mapDensity A F`. -/
theorem map_withDensity_mapDensity (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map A =
      volume.withDensity fun x => ENNReal.ofReal (mapDensity A F x) := by
  set e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv with he
  have he' : (A : ℝ × ℝ → ℝ × ℝ) = e := rfl
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (f := (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (det_plane_ne_zero A)
  have h' : (volume : Measure (ℝ × ℝ)).map e =
      ENNReal.ofReal |(LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))⁻¹| • volume := h
  rw [he', HigherDim.map_withDensity_equiv, h', withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, mapDensity]
  rw [abs_inv, ENNReal.ofReal_mul (by positivity)]
  rfl

/-- A linear image of an even log-concave pair is an even log-concave pair. -/
theorem isEvenLogConcaveDensity_mapDensity (hF : IsEvenLogConcaveDensity F)
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) : IsEvenLogConcaveDensity (mapDensity A F) := by
  have hΔ : 0 < |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| := abs_pos.2 (det_plane_ne_zero A)
  have e : mapDensity A F =
      fun x => (F ∘ (A.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) x /
        |LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| := by
    funext x
    simp only [mapDensity, Function.comp_apply, LinearEquiv.coe_coe]
    rw [div_eq_inv_mul]
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · rw [e]
    exact Approx.isLogConcave_div_const
      (hF.logConcave.comp_linearMap (A.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) hΔ
  · exact (integrable_comp_symm_plane A hF.integrable).const_mul _
  · simp only [mapDensity]
    rw [integral_const_mul, integral_comp_symm_plane, hF.integral_eq_one, mul_one,
      inv_mul_cancel₀ hΔ.ne']
  · simp only [mapDensity, map_neg, hF.even]

/-- The density of `Z' + t Y'` for `(Z', Y') = A (Z, Y)`: if `Z' + t Y' = u₁ Z + u₂ Y` with
`u₁ ≠ 0`, this is the density of `u₁ (Z + (u₂/u₁) Y)`. -/
theorem lineDensity_mapDensity (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) {t : ℝ}
    (h : lineCoeff₁ A t ≠ 0) (z : ℝ) :
    lineDensity (mapDensity A F) t z =
      |lineCoeff₁ A t|⁻¹ *
        lineDensity F (lineCoeff₂ A t / lineCoeff₁ A t) ((lineCoeff₁ A t)⁻¹ * z) := by
  simp only [lineDensity, mapDensity]
  rw [integral_const_mul, integral_symm_line A F h z, ← mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.2 (det_plane_ne_zero A)), one_mul]

/-- `N_q(Z' + t Y') = |u₁| N_q(Z + (u₂/u₁) Y)` and the same for `σ`, when
`Z' + t Y' = u₁ Z + u₂ Y` with `u₁ ≠ 0`. -/
theorem entropyPow_lineDensity_mapDensity (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q)
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {t : ℝ} (h : lineCoeff₁ A t ≠ 0) :
    entropyPow q (lineDensity (mapDensity A F) t) =
        |lineCoeff₁ A t| * entropyPow q (lineDensity F (lineCoeff₂ A t / lineCoeff₁ A t)) ∧
      stdDev (lineDensity (mapDensity A F) t) =
        |lineCoeff₁ A t| * stdDev (lineDensity F (lineCoeff₂ A t / lineCoeff₁ A t)) := by
  have hp := Generic.isEvenDensity_lineDensity hF (lineCoeff₂ A t / lineCoeff₁ A t)
  have e : lineDensity (mapDensity A F) t = fun z => |lineCoeff₁ A t|⁻¹ *
      lineDensity F (lineCoeff₂ A t / lineCoeff₁ A t) ((lineCoeff₁ A t)⁻¹ * z) :=
    funext fun z => lineDensity_mapDensity A F h z
  rw [e]
  exact ⟨hp.entropyPow_scale hq h, Generic.stdDev_scale_abs hp h⟩

/-- `N_q(Z' + t Y') = |u₂| N_q(Y + (u₁/u₂) Z)` when `Z' + t Y' = u₁ Z + u₂ Y` with `u₂ ≠ 0`. -/
theorem entropyPow_lineDensity_mapDensity_swap (hF : IsEvenLogConcaveDensity F) {q : ℝ}
    (hq : 0 < q) (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {t : ℝ} (h : lineCoeff₂ A t ≠ 0) :
    entropyPow q (lineDensity (mapDensity A F) t) =
      |lineCoeff₂ A t| *
        entropyPow q (lineDensity (fun x => F x.swap) (lineCoeff₁ A t / lineCoeff₂ A t)) := by
  have h' : lineCoeff₁ ((LinearEquiv.prodComm ℝ ℝ ℝ).trans A) t ≠ 0 := by
    rwa [lineCoeff₁_prodComm_trans]
  have := (entropyPow_lineDensity_mapDensity (DefMain.isEvenLogConcaveDensity_swap hF) hq
    ((LinearEquiv.prodComm ℝ ℝ ℝ).trans A) h').1
  rwa [← mapDensity_swap, lineCoeff₁_prodComm_trans, lineCoeff₂_prodComm_trans] at this

/-- For an even log-concave pair `t ↦ σ(Z + tY)` is twice differentiable. -/
theorem differentiable_stdDev_lineDensity (hF : IsEvenLogConcaveDensity F) :
    Differentiable ℝ (fun t => stdDev (lineDensity F t)) ∧
      Differentiable ℝ (deriv fun t => stdDev (lineDensity F t)) := by
  rw [← exists_hasDerivAt_iff_differentiable]
  have hfun : (fun t => stdDev (lineDensity F t)) = fun t => 1 * Real.sqrt
      (planarMoment F 2 0 + 2 * t * planarMoment F 1 1 + t ^ 2 * planarMoment F 0 2) := by
    funext t
    rw [hF.stdDev_lineDensity, one_mul]
  rw [hfun]
  exact ⟨_, _, fun t => ⟨DefMain.hasDerivAt_mul_sqrt_quad 1 _ _ _ (Det.quad_pos hF t),
    DefMain.hasDerivAt_mul_div_sqrt_quad 1 _ _ _ (Det.quad_pos hF t)⟩⟩

/-- For a linear image of a regularized pair `t ↦ N_q(Z + tY)` is twice differentiable: near
each `t` it is `|u₁| N_q(Z₀ + (u₂/u₁) Y₀)` or `|u₂| N_q(Y₀ + (u₁/u₂) Z₀)`, where `(Z₀, Y₀)` is
the regularized pair and `(u₁, u₂)` is affine in `t`. -/
theorem differentiable_entropyPow_mapDensity {F₀ : ℝ × ℝ → ℝ} (hF₀ : IsRegular F₀)
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) {q : ℝ} (hq : 0 < q) :
    Differentiable ℝ (fun t => entropyPow q (lineDensity (mapDensity A F₀) t)) ∧
      Differentiable ℝ (deriv fun t => entropyPow q (lineDensity (mapDensity A F₀) t)) := by
  have hE := hF₀.isEvenLogConcaveDensity
  obtain ⟨hn, hn'⟩ := exists_hasDerivAt_iff_differentiable.1 (hF₀.exists_hasDerivAt_entropyPow hq)
  obtain ⟨hm, hm'⟩ := exists_hasDerivAt_iff_differentiable.1
    ((isRegular_swap hF₀).exists_hasDerivAt_entropyPow hq)
  refine differentiable_of_twiceDiffAt fun t => ?_
  have c1 : ContDiffAt ℝ 2 (lineCoeff₁ A) t := (contDiff_lineCoeff₁ A).contDiffAt
  have c2 : ContDiffAt ℝ 2 (lineCoeff₂ A) t := (contDiff_lineCoeff₂ A).contDiffAt
  rcases lineCoeff_ne_zero A t with h | h
  · have hev : ∀ᶠ s in 𝓝 t, lineCoeff₁ A s ≠ 0 := c1.continuousAt.eventually_ne h
    refine (twiceDiffAt_mul_comp (ψ := fun s => |lineCoeff₁ A s|)
      (φ := fun s => lineCoeff₂ A s / lineCoeff₁ A s) hn hn' (c1.abs h) (c2.div c1 h)).congr ?_
    filter_upwards [hev] with s hs
    exact (entropyPow_lineDensity_mapDensity hE hq A hs).1
  · have hev : ∀ᶠ s in 𝓝 t, lineCoeff₂ A s ≠ 0 := c2.continuousAt.eventually_ne h
    refine (twiceDiffAt_mul_comp (ψ := fun s => |lineCoeff₂ A s|)
      (φ := fun s => lineCoeff₁ A s / lineCoeff₂ A s) hm hm' (c2.abs h) (c1.div c2 h)).congr ?_
    filter_upwards [hev] with s hs
    exact entropyPow_lineDensity_mapDensity_swap hE hq A hs

end MapDensity

theorem IsRegular.isRegularized {F : ℝ × ℝ → ℝ} (hF : IsRegular F) : IsRegularized F :=
  ⟨F, LinearEquiv.refl ℝ (ℝ × ℝ), hF, (mapDensity_refl F).symm⟩

/-- Invertible linear maps preserve the class of regularized pairs. -/
theorem IsRegularized.mapDensity {F : ℝ × ℝ → ℝ} (hF : IsRegularized F)
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) : IsRegularized (mapDensity A F) := by
  obtain ⟨F₀, A₀, hF₀, rfl⟩ := hF
  exact ⟨F₀, A₀.trans A, hF₀, mapDensity_mapDensity A₀ A F₀⟩

/-- If `(Z, Y)` is regularized, so is `(Z + tY, Y)`. -/
theorem IsRegularized.shear {F : ℝ × ℝ → ℝ} (hF : IsRegularized F) (t : ℝ) :
    IsRegularized (shear t F) := by
  rw [shear_eq_mapDensity]
  exact IsRegularized.mapDensity hF _

theorem IsRegularized.isEvenLogConcaveDensity {F : ℝ × ℝ → ℝ} (hF : IsRegularized F) :
    IsEvenLogConcaveDensity F := by
  obtain ⟨F₀, A, hF₀, rfl⟩ := hF
  exact isEvenLogConcaveDensity_mapDensity hF₀.isEvenLogConcaveDensity A

theorem IsRegularized.continuous {F : ℝ × ℝ → ℝ} (hF : IsRegularized F) : Continuous F := by
  obtain ⟨F₀, A, hF₀, rfl⟩ := hF
  exact continuous_const.mul ((Prop51.isRegular_continuous hF₀).comp
    A.symm.toContinuousLinearEquiv.continuous)

/-- For a regularized pair `t ↦ N_q(Z + tY)` is twice differentiable. -/
theorem IsRegularized.exists_hasDerivAt_entropyPow {F : ℝ × ℝ → ℝ} (hF : IsRegularized F)
    {q : ℝ} (hq : 0 < q) :
    ∃ N' N'' : ℝ → ℝ, ∀ t,
      HasDerivAt (fun t => entropyPow q (lineDensity F t)) (N' t) t ∧ HasDerivAt N' (N'' t) t := by
  obtain ⟨F₀, A, hF₀, rfl⟩ := hF
  exact Prop51.exists_hasDerivAt_iff_differentiable.2
    (differentiable_entropyPow_mapDensity hF₀ A hq)

/-- **Lemma 5.2** for regularized pairs normalized by (5.3). -/
theorem IsRegularized.normalized_bounds {F : ℝ × ℝ → ℝ} (hF : IsRegularized F)
    (hp : secMoment F 0 0 = 1) (hF0 : F (0, 0) = 1) (r : ℝ) :
    secMoment F 0 r ^ 3 / 12 ≤ centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ≤
      centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ≤ 1 / 2 ∧
    iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
      (12 : ℝ) ^ (3 / 2 : ℝ) * π ^ 2 / 16 :=
  BNT.normalized_bounds hF.isEvenLogConcaveDensity hF.continuous hp hF0 r

/-! ### The curvature criterion -/

section Curvature

open Prop51

/-- The normalization (5.3). For a regularized pair `(Z, Y)` and `t₀ ∈ ℝ`, the pair
`(α (Z + t₀ Y), β Y)` with `α = p_{t₀}(0)` and `β = F(0,0)/α` is regularized and satisfies
`p(0) = F(0,0) = 1`. Along its line of projections `N_q` and `σ` are
`s ↦ α N_q(Z + (t₀ + s β/α) Y)` and `s ↦ α σ(Z + (t₀ + s β/α) Y)`. -/
theorem IsRegular.exists_isRegularized_normalized {F₀ : ℝ × ℝ → ℝ} (hF₀ : IsRegular F₀)
    (t₀ : ℝ) :
    ∃ (F : ℝ × ℝ → ℝ) (α κ : ℝ), 0 < α ∧ 0 < κ ∧ IsRegularized F ∧ secMoment F 0 0 = 1 ∧
      F (0, 0) = 1 ∧
      (∀ q : ℝ, 0 < q → ∀ s, entropyPow q (lineDensity F s) =
        α * entropyPow q (lineDensity F₀ (t₀ + s * κ))) ∧
      ∀ s, stdDev (lineDensity F s) = α * stdDev (lineDensity F₀ (t₀ + s * κ)) := by
  have hE := hF₀.isEvenLogConcaveDensity
  have hα : 0 < lineDensity F₀ t₀ 0 := hE.lineDensity_zero_pos t₀
  have hΦ : 0 < F₀ (0, 0) := isRegular_pos hF₀ _
  obtain ⟨α, hαdef⟩ : ∃ α, α = lineDensity F₀ t₀ 0 := ⟨_, rfl⟩
  rw [← hαdef] at hα
  obtain ⟨β, hβdef⟩ : ∃ β, β = F₀ (0, 0) / α := ⟨_, rfl⟩
  have hβ : 0 < β := hβdef ▸ div_pos hΦ hα
  obtain ⟨A, hA⟩ : ∃ A, A = normLin α β t₀ hα.ne' hβ.ne' := ⟨_, rfl⟩
  have h1 : ∀ s, lineCoeff₁ A s = α := fun s => hA ▸ lineCoeff₁_normLin hα.ne' hβ.ne' t₀ s
  have h2 : ∀ s, lineCoeff₂ A s = α * t₀ + s * β := fun s =>
    hA ▸ lineCoeff₂_normLin hα.ne' hβ.ne' t₀ s
  have hne : ∀ s, lineCoeff₁ A s ≠ 0 := fun s => by
    rw [h1]
    exact hα.ne'
  have hdir : ∀ s, lineCoeff₂ A s / lineCoeff₁ A s = t₀ + s * (β / α) := fun s => by
    rw [h1, h2]
    field_simp
  refine ⟨mapDensity A F₀, α, β / α, hα, div_pos hβ hα, ⟨F₀, A, hF₀, rfl⟩, ?_, ?_, ?_, ?_⟩
  · have e : secMoment (mapDensity A F₀) 0 0 = lineDensity (mapDensity A F₀) 0 0 := by
      simp [secMoment, lineDensity_zero]
    rw [e, lineDensity_mapDensity A F₀ (hne 0), hdir, h1, abs_of_pos hα, zero_mul, add_zero,
      mul_zero, ← hαdef]
    exact inv_mul_cancel₀ hα.ne'
  · have hdet : LinearMap.det (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = α * β := by
      rw [hA]
      exact det_normLin hα.ne' hβ.ne' t₀
    have h0 : A.symm (0, 0) = (0, 0) := map_zero A.symm
    simp only [mapDensity]
    rw [hdet, h0, abs_of_pos (mul_pos hα hβ), hβdef]
    field_simp
  · intro q hq s
    rw [(entropyPow_lineDensity_mapDensity hE hq A (hne s)).1, hdir, h1, abs_of_pos hα]
  · intro s
    rw [(entropyPow_lineDensity_mapDensity hE one_pos A (hne s)).2, hdir, h1, abs_of_pos hα]

/-- Necessity in Proposition 5.1: a deficit constant satisfies `N_q''(0) ≥ c σ''(0)` for every
regularized pair. (The normalization is not needed.) -/
theorem IsDeficitConst.curvature {q c : ℝ} (hq : 0 < q) (h : IsDeficitConst q c)
    {F : ℝ × ℝ → ℝ} (hF : IsRegularized F) :
    c * iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
      iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0 := by
  have hE := hF.isEvenLogConcaveDensity
  have hconv : ConvexOn ℝ univ
      (fun t => entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t)) :=
    (h.isCurvatureConst hq).lineConvex hq hE
  obtain ⟨hN, hN'⟩ := exists_hasDerivAt_iff_differentiable.1 (hF.exists_hasDerivAt_entropyPow hq)
  obtain ⟨hσ, hσ'⟩ := differentiable_stdDev_lineDensity hE
  have h0 := deriv2_nonneg_of_convexOn hconv (hN.sub (hσ.const_mul c)) 0
  rw [deriv2_sub_const_mul hN hN' hσ hσ'] at h0
  rw [iteratedDeriv_two', iteratedDeriv_two']
  linarith

/-- Sufficiency in Proposition 5.1: if `N_q''(0) ≥ c σ''(0)` for every regularized pair
normalized by (5.3), then `N_q - c σ` is convex along the line of projections of every
regularized pair. For the pair `(Z, Y)` and `t₀ ∈ ℝ`, the hypothesis for the normalized pair
`(α (Z + t₀ Y), β Y)` gives `N_q''(t₀) ≥ c σ''(t₀)`. -/
theorem isCurvatureConst_of_curvature {q c : ℝ} (hq : 0 < q)
    (h : ∀ F : ℝ × ℝ → ℝ, IsRegularized F → secMoment F 0 0 = 1 → F (0, 0) = 1 →
      c * iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
        iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0) :
    IsCurvatureConst q c := by
  intro F₀ hF₀
  have hE := hF₀.isEvenLogConcaveDensity
  obtain ⟨hN, hN'⟩ := exists_hasDerivAt_iff_differentiable.1 (hF₀.exists_hasDerivAt_entropyPow hq)
  obtain ⟨hσ, hσ'⟩ := differentiable_stdDev_lineDensity hE
  have hd1 : deriv (fun s => entropyPow q (lineDensity F₀ s) - c * stdDev (lineDensity F₀ s)) =
      fun s => deriv (fun s => entropyPow q (lineDensity F₀ s)) s -
        c * deriv (fun s => stdDev (lineDensity F₀ s)) s :=
    funext fun s => ((hN s).hasDerivAt.sub ((hσ s).hasDerivAt.const_mul c)).deriv
  refine convexOn_univ_of_deriv2_nonneg (hN.sub (hσ.const_mul c)) ?_ fun t₀ => ?_
  · rw [hd1]
    exact hN'.sub (hσ'.const_mul c)
  · show 0 ≤ deriv (deriv fun s =>
      entropyPow q (lineDensity F₀ s) - c * stdDev (lineDensity F₀ s)) t₀
    rw [deriv2_sub_const_mul hN hN' hσ hσ']
    obtain ⟨F, α, κ, hα, hκ, hF, hp, hF0, hNF, hσF⟩ := hF₀.exists_isRegularized_normalized t₀
    have key := h F hF hp hF0
    have e1 : (fun t => stdDev (lineDensity F t)) =
        fun s => α * (fun u => stdDev (lineDensity F₀ u)) (t₀ + s * κ) := funext hσF
    have e2 : (fun t => entropyPow q (lineDensity F t)) =
        fun s => α * (fun u => entropyPow q (lineDensity F₀ u)) (t₀ + s * κ) := funext (hNF q hq)
    rw [e1, e2, iteratedDeriv_two', iteratedDeriv_two', deriv2_mul_comp_affine hσ hσ',
      deriv2_mul_comp_affine hN hN', zero_mul, add_zero] at key
    have hpos : 0 < α * κ ^ 2 := by positivity
    have key' : α * κ ^ 2 * (c * deriv (deriv fun u => stdDev (lineDensity F₀ u)) t₀) ≤
        α * κ ^ 2 * deriv (deriv fun u => entropyPow q (lineDensity F₀ u)) t₀ := by
      linarith
    linarith [le_of_mul_le_mul_left key' hpos]

end Curvature

/-- **Proposition 5.1.** For `0 < q < ∞` and `c ∈ ℝ`, the deficit bound (1.3) holds with constant
`c` in every dimension if and only if `N_q''(0) ≥ c σ''(0)` for every regularized pair satisfying
the normalization (5.3), `p(0) = F(0,0) = 1`. -/
theorem isDeficitConst_iff_curvature {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔
      ∀ F : ℝ × ℝ → ℝ, IsRegularized F → secMoment F 0 0 = 1 → F (0, 0) = 1 →
        c * iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
          iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0 :=
  ⟨fun h _ hF _ _ => h.curvature hq hF,
    fun h => (isCurvatureConst_of_curvature hq h).isDeficitConst hq⟩

/-- The curvature ratios `N_q''(0)/σ''(0)` of the regularized pairs normalized by (5.3). -/
def curvatureRatios (q : ℝ) : Set ℝ :=
  {x | ∃ F : ℝ × ℝ → ℝ, IsRegularized F ∧ secMoment F 0 0 = 1 ∧ F (0, 0) = 1 ∧
    x = iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0 /
      iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0}

/-- **(5.5)**: `C_q = inf N_q''(0)/σ''(0)` over regularized pairs satisfying (5.3). -/
theorem isGLB_curvatureRatios {q : ℝ} (hq : 0 < q) : IsGLB (curvatureRatios q) (bestConst q) := by
  constructor
  · rintro x ⟨F, hF, hp, hF0, rfl⟩
    have h := (isDeficitConst_iff_curvature hq).1 (isGreatest_bestConst hq).1 F hF hp hF0
    exact (le_div_iff₀ (sigma_curvature hF.isEvenLogConcaveDensity).2).2 h
  · intro c hc
    refine (isGreatest_bestConst hq).2 ((isDeficitConst_iff_curvature hq).2 fun F hF hp hF0 => ?_)
    exact (le_div_iff₀ (sigma_curvature hF.isEvenLogConcaveDensity).2).1
      (hc ⟨F, hF, hp, hF0, rfl⟩)

/-- There is a regularized pair normalized by (5.3). -/
theorem curvatureRatios_nonempty (q : ℝ) : (curvatureRatios q).Nonempty := by
  obtain ⟨j, hj⟩ :=
    (eventually_isRegular_regSeq isSymmConvexBody_squareBody.isEvenLogConcaveDensity).exists
  obtain ⟨F, -, -, -, -, hF, hp, hF0, -, -⟩ := hj.exists_isRegularized_normalized 0
  exact ⟨_, F, hF, hp, hF0, rfl⟩

/-- The set of curvature ratios is nonempty, so that (5.5) reads
`C_q = sInf (curvatureRatios q)`. -/
theorem bestConst_eq_sInf_curvatureRatios {q : ℝ} (hq : 0 < q) :
    bestConst q = sInf (curvatureRatios q) :=
  ((isGLB_curvatureRatios hq).csInf_eq (curvatureRatios_nonempty q)).symm

end BNT
