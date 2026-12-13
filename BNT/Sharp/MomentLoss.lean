/-
# Lemma 6.1: loss of mass and loss of second moment

For a nice planar density `G` with section masses `p` and unnormalized centered second moments
`M`, the second moment decreases by at least a constant times the square of the mass lost:
`M(0) - M(r) ≳ (1 - p(r))²` when `p(r) ≥ 1/2`, under the normalization `p(0) = G(0,0) = 1`.
We state the scale-invariant form.

The proof is split into the files of `BNT/Sharp/MomentLoss/`:

* `Profile.lean`: the abstract properties of a one-sided first moment `A(s) = ∫ (y - s)₊ f(y) dy`
  (`A' = -P`, `P' = -f`), its second order expansion at `0` and the third order expansion of its
  inverse function;
* `Level.lean`: the layer-cake formula in level coordinates, the comparison of the level sets of
  three profiles coupled by the Prékopa inequality, the kernel argument recovering a slope from
  an integral, and the resulting core estimate;
* `Tail.lean`: the one-sided moments of a log-concave function on the line and the Lipschitz
  bound for log-concave functions, giving the profiles of a section;
* `Planar.lean`: the sections of a nice density, the Prékopa coupling, and the lemma under the
  normalization `p(0) = G(0,0) = 1`.

Here we remove the normalization by rescaling (`BNT/Sharp/Scaling.lean`).
-/
import BNT.Deficit.Integrated
import BNT.Sharp.Scaling
import BNT.Sharp.MomentLoss.Planar

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- **Lemma 6.1** (scale-invariant form). There is an absolute constant `c₀ > 0` such that for
every nice density `G` and every `r` with `p(r) ≥ p(0)/2`,
`M(0) - M(r) ≥ c₀ (p(0)³ / G(0,0)²) (1 - p(r)/p(0))²`. -/
theorem moment_loss : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ G : ℝ × ℝ → ℝ, IsNiceDensity G → ∀ r : ℝ,
    secMoment G 0 0 / 2 ≤ secMoment G 0 r →
    c₀ * (secMoment G 0 0 ^ 3 / G 0 ^ 2) * (1 - secMoment G 0 r / secMoment G 0 0) ^ 2 ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 -
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  refine ⟨MomentLoss.lossConst, MomentLoss.lossConst_pos, fun G hG r hr => ?_⟩
  obtain ⟨α, β, G', hα, hβ, hG', hp', hΦ', rfl, -, -⟩ := hG.exists_normalized
  have e0 : secMoment (scale2 α β G') 0 0 = α⁻¹ := by
    rw [secMoment_scale2 hα hβ, zero_div, hp', pow_zero, mul_one, one_div]
  have er : secMoment (scale2 α β G') 0 r = α⁻¹ * secMoment G' 0 (r / α) := by
    rw [secMoment_scale2 hα hβ, pow_zero, one_div]
  have eΦ : scale2 α β G' 0 = (α * β)⁻¹ := by rw [scale2_zero, hΦ', mul_one]
  have hr' : 1 / 2 ≤ secMoment G' 0 (r / α) := by
    rw [e0, er] at hr
    have h := mul_le_mul_of_nonneg_left hr hα.le
    have e1 : α * (α⁻¹ / 2) = 1 / 2 := by field_simp
    have e2 : α * (α⁻¹ * secMoment G' 0 (r / α)) = secMoment G' 0 (r / α) := by field_simp
    rwa [e1, e2] at h
  have key := MomentLoss.moment_loss_normalized hG' hp' hΦ' hr'
  have hfac : α⁻¹ ^ 3 / (α * β)⁻¹ ^ 2 = β ^ 2 / α := by field_simp
  have hrat : α⁻¹ * secMoment G' 0 (r / α) / α⁻¹ = secMoment G' 0 (r / α) := by field_simp
  rw [e0, er, eΦ, centMoment_scale2 hG' hα hβ, centMoment_scale2 hG' hα hβ, zero_div, hfac, hrat,
    ← mul_sub]
  calc MomentLoss.lossConst * (β ^ 2 / α) * (1 - secMoment G' 0 (r / α)) ^ 2
      = β ^ 2 / α * (MomentLoss.lossConst * (1 - secMoment G' 0 (r / α)) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)

end BNT
