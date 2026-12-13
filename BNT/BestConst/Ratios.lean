/-
# The best constants as infima of deficit ratios

The paper defines `C_q` and `C_{q,n}^unif` as the infimum of the ratio `Δ_N / Δ_σ` of the two
triangle deficits, over all pairs of vectors (and laws) for which `Δ_σ > 0`. In
`BNT/BestConst/Defs.lean` they are defined as the largest admissible constants in (1.3). The two
definitions agree: a constant `c` is admissible if and only if `c ≤ Δ_N / Δ_σ` whenever
`Δ_σ > 0`, because `Δ_σ ≥ 0` always and `Δ_N ≥ 0` (Theorem 1.1) when `Δ_σ = 0`.
-/
import BNT.OptimalOrder

open MeasureTheory Real Set

namespace BNT

/-- The ratios `Δ_N / Δ_σ` with `Δ_σ > 0`, over all centrally symmetric log-concave laws in all
dimensions and all pairs of vectors. -/
def deficitRatios (q : ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsEvenLogConcaveDensityOn f ∧ ∃ u v : EuclideanSpace ℝ (Fin n),
    0 < stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v) ∧
    x = (entropyNorm q f u + entropyNorm q f v - entropyNorm q f (u + v)) /
      (stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v))}

/-- `C_q` is the infimum of the deficit ratios. -/
theorem isGLB_deficitRatios {q : ℝ} (hq : 0 < q) : IsGLB (deficitRatios q) (bestConst q) := by
  constructor
  · rintro _ ⟨n, f, hf, u, v, hd, rfl⟩
    exact (le_div_iff₀ hd).2 ((isGreatest_bestConst hq).1 n f hf u v)
  · intro c hc
    apply (isDeficitConst_iff_le_bestConst hq).mp
    intro n f hf u v
    rcases (sub_nonneg.mpr (hf.stdDevNorm_add_le u v)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact sub_nonneg.mpr (hf.entropyNorm_add_le hq u v)
    · apply (le_div_iff₀ h).mp
      exact hc (show _ ∈ deficitRatios q from ⟨n, f, hf, u, v, h, rfl⟩)

/-- The ratios `Δ_N / Δ_σ` with `Δ_σ > 0`, over the uniform laws on centrally symmetric convex
bodies in `ℝⁿ` and all pairs of vectors. -/
def uniformDeficitRatios (q : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsSymmConvexBody K ∧
    ∃ u v : EuclideanSpace ℝ (Fin n),
    0 < stdDevNorm (uniformDensity K) u + stdDevNorm (uniformDensity K) v -
      stdDevNorm (uniformDensity K) (u + v) ∧
    x = (entropyNorm q (uniformDensity K) u + entropyNorm q (uniformDensity K) v -
      entropyNorm q (uniformDensity K) (u + v)) / (stdDevNorm (uniformDensity K) u +
      stdDevNorm (uniformDensity K) v - stdDevNorm (uniformDensity K) (u + v))}

/-- `C_{q,n}^unif` is the infimum of the deficit ratios of uniform laws on centrally symmetric
convex bodies in `ℝⁿ`, `n ≥ 2`. -/
theorem isGLB_uniformDeficitRatios {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsGLB (uniformDeficitRatios q n) (bestConstUnif q n) := by
  constructor
  · rintro _ ⟨K, hK, u, v, hd, rfl⟩
    exact (le_div_iff₀ hd).2 ((isGreatest_bestConstUnif hq hn).1 K hK u v)
  · intro c hc
    apply (isDeficitConstUnif_iff_le_bestConstUnif hq hn).mp
    intro K hK u v
    have hf := hK.isEvenLogConcaveDensityOn
    rcases (sub_nonneg.mpr (hf.stdDevNorm_add_le u v)).eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact sub_nonneg.mpr (hf.entropyNorm_add_le hq u v)
    · apply (le_div_iff₀ h).mp
      exact hc (show _ ∈ uniformDeficitRatios q n from ⟨K, hK, u, v, h, rfl⟩)

end BNT
