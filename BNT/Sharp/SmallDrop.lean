/-
# Lemma 6.2: the remainder for a small logarithmic drop

For a nice density and `r > 0` with logarithmic drop `x = log (p(0)/p(r)) ≤ 1/2`, the quadratic
form of Proposition 4.1 satisfies `r (B - 2 b d + L' b²) ≳ x²` for every `b`, under the
normalization `p(0) = G(0,0) = 1`. This is `R_F(x) ≳ x²` in the notation of (5.6). We state the
scale-invariant form.

The normalized statement is `SmallDrop.small_drop_normalized`
(`BNT/Sharp/SmallDrop/Normalized.lean`); here we combine it with Lemma 6.1 (`moment_loss`) and
remove the normalization by rescaling (`BNT/Sharp/Scaling.lean`).
-/
import BNT.Sharp.MomentLoss
import BNT.Sharp.Scaling
import BNT.Sharp.SmallDrop.Normalized

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- **Lemma 6.2** (scale-invariant form). There is an absolute constant `c > 0` such that for
every nice density `G`, every `r > 0` with `x = log (p(0)/p(r)) ≤ 1/2`, and every `b`,
`B - 2 b d + L' b² ≥ c (p(0)² / G(0,0)²) x² / r`. -/
theorem small_drop : ∃ c : ℝ, 0 < c ∧ ∀ G : ℝ × ℝ → ℝ, IsNiceDensity G → ∀ r : ℝ, 0 < r →
    Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2 → ∀ b : ℝ,
    c * (secMoment G 0 0 ^ 2 / G 0 ^ 2) * Real.log (secMoment G 0 0 / secMoment G 0 r) ^ 2 / r ≤
      localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b := by
  obtain ⟨c₀, hc₀, hml⟩ := moment_loss
  refine ⟨min (c₀ / 1083648) (1 / 46080000), lt_min (by positivity) (by norm_num),
    fun G hG r hr hx b => ?_⟩
  -- reduce to the normalization (5.3) by rescaling
  obtain ⟨α, β, G', hα, hβ, hG', hp0, hG0, hGeq, -, hβeq⟩ := hG.exists_normalized
  have hp : ∀ z, secMoment G 0 z = secMoment G' 0 (z / α) / α := by
    intro z
    rw [hGeq, secMoment_scale2 hα hβ, pow_zero]
    ring
  have hxeq : Real.log (secMoment G 0 0 / secMoment G 0 r) =
      Real.log (secMoment G' 0 0 / secMoment G' 0 (r / α)) := by
    rw [hp 0, hp r, zero_div]
    congr 1
    have := (hG'.secMoment_zero_pos (r / α)).ne'
    field_simp
  have hβ2 : secMoment G 0 0 ^ 2 / G 0 ^ 2 = β ^ 2 := by rw [hβeq, div_pow]
  have hform : localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b =
      β ^ 2 / α * localForm (secMoment G' 0) (secMoment G' 1) (secMoment G' 2) (r / α) (b / β) := by
    rw [hGeq]; exact localForm_scale2 hG' hα hβ hr b
  rw [hxeq] at hx ⊢
  rw [hβ2, hform]
  -- Lemma 6.1 for the normalized density
  have hpr := SmallDrop.half_le_secMoment_of_drop hG' hp0 hx
  have hloss := hml G' hG' (r / α) (by rw [hp0]; exact hpr)
  rw [hp0, hG0] at hloss
  have hloss' : c₀ * (1 - secMoment G' 0 (r / α)) ^ 2 ≤
      centMoment (secMoment G' 0) (secMoment G' 1) (secMoment G' 2) 0 -
        centMoment (secMoment G' 0) (secMoment G' 1) (secMoment G' 2) (r / α) := by
    simpa using hloss
  have h := SmallDrop.small_drop_normalized hG' hp0 hG0 (div_pos hr hα) hx hloss' (b / β)
  rw [div_le_iff₀ hr]
  calc min (c₀ / 1083648) (1 / 46080000) * β ^ 2 *
        Real.log (secMoment G' 0 0 / secMoment G' 0 (r / α)) ^ 2
      = β ^ 2 * (min (c₀ / 1083648) (1 / 46080000) *
          Real.log (secMoment G' 0 0 / secMoment G' 0 (r / α)) ^ 2) := by ring
    _ ≤ β ^ 2 * (r / α * localForm (secMoment G' 0) (secMoment G' 1) (secMoment G' 2) (r / α)
          (b / β)) := mul_le_mul_of_nonneg_left h (sq_nonneg β)
    _ = β ^ 2 / α * localForm (secMoment G' 0) (secMoment G' 1) (secMoment G' 2) (r / α)
          (b / β) * r := by ring

end BNT
