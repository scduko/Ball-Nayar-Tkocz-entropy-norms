/-
# Comparison with the square: Lemma 8.2 in superlevel form

The identities (8.5) for the superlevel length `ζ` of a normalized half-chord function `ℓ`,
`∫₀¹ ζ = 1`, `A_q = ∫₀¹ q u^{q-1} ζ(u) du`, `3 Var Z = ∫₀¹ ζ³`,
and their combination with the crossing inequalities of
`BNT.Planar.SquareComparison.Crossing`: `A_q ≤ 2/(1+q)` and `1 + ((A_q - 1)/λ_q)² ≤ 3 Var Z`.
-/
import BNT.Planar.SquareComparison.Crossing

open MeasureTheory Real Set

namespace BNT

namespace SquareComparison

variable {R : ℝ} {ℓ : ℝ → ℝ}

/-- The identities (8.5): integrating over the subgraph of `ℓ` first in `r`. -/
theorem superLen_identities (hR : 0 < R) (hℓ : Measurable ℓ) (hanti : AntitoneOn ℓ (Icc 0 R))
    (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0) {q : ℝ} (hq : 0 < q) :
    (∫ u in (0 : ℝ)..1, superLen R ℓ u = ∫ r in (0 : ℝ)..R, ℓ r) ∧
    (∫ u in (0 : ℝ)..1, superLen R ℓ u * (q * u ^ (q - 1)) = ∫ r in (0 : ℝ)..R, ℓ r ^ q) ∧
    (∫ u in (0 : ℝ)..1, superLen R ℓ u ^ 3 = 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r) := by
  have hℓ0 : ∀ r ∈ Icc 0 R, 0 ≤ ℓ r := fun r hr => chord_nonneg hR hanti hR0 hr
  have hℓ1 : ∀ r ∈ Icc 0 R, ℓ r ≤ 1 := fun r hr => chord_le_one hR hanti h0 hr
  refine ⟨?_, ?_, ?_⟩
  · have h := layer_cake hR hℓ hanti hℓ0 hℓ1 (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
      intervalIntegrable_const intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, one_mul] at h
    exact h.symm
  · have h := layer_cake hR hℓ hanti hℓ0 hℓ1 (f := fun _ => (1 : ℝ))
      (g := fun u => q * u ^ (q - 1)) intervalIntegrable_const
      ((rpow_sub_one_intervalIntegrable hq).const_mul q)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, one_mul] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    dsimp only
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
    field_simp
  · have h := layer_cake hR hℓ hanti hℓ0 hℓ1 (f := fun r => r ^ 2) (g := fun _ => (1 : ℝ))
      ((continuous_pow 2).intervalIntegrable 0 R) intervalIntegrable_const
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_pow]
      at h
    rw [h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    norm_num
    ring

/-- Lemma 8.2 for a measurable half-chord function: `A_q ≤ 2/(1+q)` and
`1 + ((A_q - 1)/λ_q)² ≤ 3 Var Z`. -/
theorem square_comparison_of_measurable {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (hℓ : Measurable ℓ) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (hanti : AntitoneOn ℓ (Icc 0 R))
    (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0) (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    ∫ r in (0 : ℝ)..R, ℓ r ^ q ≤ 2 / (1 + q) ∧
      1 + (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / ((1 - q) / (1 + q))) ^ 2 ≤
        3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r := by
  obtain ⟨i1, i2, i3⟩ := superLen_identities hR hℓ hanti h0 hR0 hq
  have hζc := superLen_concaveOn hR hconc hanti h0
  have hζ0 : ∀ u, 0 ≤ superLen R ℓ u := superLen_nonneg hR
  have hζM : ∀ u, superLen R ℓ u ≤ R := superLen_le hR hanti
  have hζm : Measurable (superLen R ℓ) := (superLen_antitone hR hanti).measurable
  have hint' : ∫ u in (0 : ℝ)..1, superLen R ℓ u = 1 := i1.trans hint
  have hA1 := one_le_integral_rpow hq.le hq1.le hR hanti h0 hR0 hint
  have hA2 : ∫ r in (0 : ℝ)..R, ℓ r ^ q ≤ 2 / (1 + q) := by
    rw [← i2]
    exact integral_weight_le hq hq1 hζc hζ0 hζM hζm hint'
  refine ⟨hA2, ?_⟩
  have hlam : 0 < (1 - q) / (1 + q) := div_pos (by linarith) (by linarith)
  have ht0 : 0 ≤ ((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / ((1 - q) / (1 + q)) :=
    div_nonneg (by linarith) hlam.le
  have ht1 : ((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / ((1 - q) / (1 + q)) ≤ 1 := by
    rw [div_le_one hlam]
    have : (2 : ℝ) / (1 + q) = 1 + (1 - q) / (1 + q) := by
      field_simp
      ring
    linarith
  have hAt : ∫ u in (0 : ℝ)..1, superLen R ℓ u * (q * u ^ (q - 1)) =
      1 + (1 - q) / (1 + q) * (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / ((1 - q) / (1 + q))) := by
    rw [i2, mul_div_cancel₀ _ hlam.ne']
    ring
  rw [← i3]
  exact one_add_sq_le_integral_cube hq hq1 hζc hζ0 hζM hζm hint' ht0 ht1 hAt

end SquareComparison

end BNT
