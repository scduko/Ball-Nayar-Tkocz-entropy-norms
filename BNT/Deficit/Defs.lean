/-
# Definitions for the deficit bound and the endpoint `q = ∞`

* `BNT.stdDev p` : the standard deviation of a probability density `p` on `ℝ`.
* `BNT.deficitConst q` : the explicit deficit constant `c_q` of (5.10).
* `BNT.entropyPowTop p` : `N_∞(p) = 1 / ‖p‖_∞`, the reciprocal of the essential supremum.
* `BNT.planarMoment F i j` : the moment `∫ z^i y^j F(z, y)` of a planar density.
-/
import BNT.Defs

open MeasureTheory Real

namespace BNT

/-- The standard deviation `√(E Z² - (E Z)²)` of a probability density `p` on `ℝ`. -/
noncomputable def stdDev (p : ℝ → ℝ) : ℝ :=
  Real.sqrt ((∫ z, z ^ 2 * p z) - (∫ z, z * p z) ^ 2)

/-- The deficit constant of (5.10):
`c_q = 16 q e^{-3(q+3)/2} / (3 π² 12^{3/2} (q+3)²)`. -/
noncomputable def deficitConst (q : ℝ) : ℝ :=
  16 * q * Real.exp (-(3 * (q + 3) / 2)) / (3 * π ^ 2 * (12 : ℝ) ^ (3 / 2 : ℝ) * (q + 3) ^ 2)

/-- The entropy exponential of order `∞`: `N_∞(p) = exp h_∞(p) = 1 / ‖p‖_∞`, where `‖p‖_∞` is the
essential supremum of `|p|`. -/
noncomputable def entropyPowTop (p : ℝ → ℝ) : ℝ := (eLpNorm p ⊤ volume).toReal⁻¹

/-- The moment `∫ z^i y^j F(z,y)` of a planar density `F`. -/
noncomputable def planarMoment (F : ℝ × ℝ → ℝ) (i j : ℕ) : ℝ := ∫ x, x.1 ^ i * x.2 ^ j * F x

lemma deficitConst_pos {q : ℝ} (hq : 0 < q) : 0 < deficitConst q := by
  unfold deficitConst
  have : (0 : ℝ) < (12 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hπ := Real.pi_pos
  positivity

end BNT
