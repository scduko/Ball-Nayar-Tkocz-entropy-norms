/-
# Section quantities of a planar density

For a planar function `G` and `z ∈ ℝ` we consider the vertical section `y ↦ G (z, y)` and its
moments `secMoment G k z = ∫ y^k G(z,y) dy`. In the notation of the paper, with
`p = secMoment G 0`, `P₁ = secMoment G 1`, `P₂ = secMoment G 2`:

* `m = P₁ / p` is the conditional mean of `Y` given `Z = z` (`condMean`),
* `M = P₂ - P₁² / p` is the unnormalized centered second moment (`centMoment`),
* `a = -p'/p` (`logSlope`) and `B = -M'/p` (`momSlope`).

We also define the second-variation expressions used for the entropy exponential along a line.
-/
import BNT.WeightedVariance

open MeasureTheory Real Set

namespace BNT

/-- `k`-th moment of the vertical section of `G` at `z`. -/
noncomputable def secMoment (G : ℝ × ℝ → ℝ) (k : ℕ) (z : ℝ) : ℝ := ∫ y, y ^ k * G (z, y)

/-- Conditional mean `m = P₁ / p`. -/
noncomputable def condMean (p P₁ : ℝ → ℝ) (z : ℝ) : ℝ := P₁ z / p z

/-- Unnormalized centered second moment `M = P₂ - P₁² / p`. -/
noncomputable def centMoment (p P₁ P₂ : ℝ → ℝ) (z : ℝ) : ℝ := P₂ z - P₁ z ^ 2 / p z

/-- `a = -p' / p`. -/
noncomputable def logSlope (p : ℝ → ℝ) (z : ℝ) : ℝ := -deriv p z / p z

/-- `B = -M' / p`. -/
noncomputable def momSlope (p P₁ P₂ : ℝ → ℝ) (z : ℝ) : ℝ := -deriv (centMoment p P₁ P₂) z / p z

/-- The quadratic form of Proposition 4.1 at radius `r` and shift `b`:
`B(r) - 2 b d(r) + L'(r) b²` with `d = m' - m/r`, `L' = a - L/r`. -/
noncomputable def localForm (p P₁ P₂ : ℝ → ℝ) (r b : ℝ) : ℝ :=
  momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
    (logSlope p r - avgDrop (logSlope p) r / r) * b ^ 2

lemma secMoment_shear (F : ℝ × ℝ → ℝ) (t z : ℝ) :
    secMoment (shear t F) 0 z = lineDensity F t z := by
  simp [secMoment, shear, lineDensity]

/-- The second variation of `log`-type entropy functionals for a one-parameter family of
densities, frozen at one parameter value: `p` is the density, `dp` and `ddp` its first and second
derivatives in the parameter. For `q = 1` this is `H'' + H'^2` with `H = ∫ -p log p`; for
`q ≠ 1` it is `(1-q)⁻¹ (I I'' + q/(1-q) I'^2)` with `I = ∫ p^q`. In both cases the entropy
exponential `N_q` has second derivative of the same sign. -/
noncomputable def secondVar1 (q : ℝ) (p dp ddp : ℝ → ℝ) : ℝ :=
  if q = 1 then
    (-∫ z, (dp z ^ 2 / p z + (1 + Real.log (p z)) * ddp z)) +
      (-∫ z, (1 + Real.log (p z)) * dp z) ^ 2
  else
    (1 - q)⁻¹ * ((∫ z, p z ^ q) *
        (∫ z, (q * (q - 1) * p z ^ (q - 2) * dp z ^ 2 + q * p z ^ (q - 1) * ddp z)) +
      q / (1 - q) * (∫ z, q * p z ^ (q - 1) * dp z) ^ 2)

/-- The variance gap `I² (E_w[aB] - Var_w(m'))`, with `w = p^q / I` and `I = ∫ p^q`
(right side of Lemma 2.1, multiplied by `I²`). -/
noncomputable def varGap (q : ℝ) (p P₁ P₂ : ℝ → ℝ) : ℝ :=
  (∫ z, p z ^ q) * (∫ z, p z ^ q * (logSlope p z * momSlope p P₁ P₂ z)) -
    (∫ z, p z ^ q) * (∫ z, p z ^ q * deriv (condMean p P₁) z ^ 2) +
      (∫ z, p z ^ q * deriv (condMean p P₁) z) ^ 2

/-- Regularity of section data `(p, P₁, P₂)` used for differentiating under the integral and
integrating by parts: `C²`, positive, Gaussian upper and lower bounds on `p`, and derivatives of
`p, P₁, P₂` up to order two bounded by a polynomial times `p`. -/
structure SectionData (p P₁ P₂ : ℝ → ℝ) : Prop where
  pos : ∀ z, 0 < p z
  contDiff_p : ContDiff ℝ 2 p
  contDiff_P₁ : ContDiff ℝ 2 P₁
  contDiff_P₂ : ContDiff ℝ 2 P₂
  bounds : ∃ C c : ℝ, ∃ k : ℕ, 0 < c ∧ ∀ z,
    p z ≤ C * Real.exp (-c * z ^ 2) ∧ Real.exp (-C * (1 + z ^ 2)) ≤ p z ∧
    ∀ i ≤ 2, |iteratedDeriv i p z| ≤ C * (1 + |z|) ^ k * p z ∧
      |iteratedDeriv i P₁ z| ≤ C * (1 + |z|) ^ k * p z ∧
      |iteratedDeriv i P₂ z| ≤ C * (1 + |z|) ^ k * p z

end BNT
