/-
# The Ball–Nayar–Tkocz entropy-norm conjecture

Main results:

* `BNT.bnt_conjecture`: if `(Z, Y)` has a centrally symmetric log-concave density `F` on `ℝ²`, then
  `e^{h(Z+Y)} ≤ e^{h(Z)} + e^{h(Y)}` (Shannon entropy).
* `BNT.renyi_triangle`: the same for the Rényi entropy exponentials `N_q`, `0 < q`, `q ≠ 1`.

Both follow from convexity of `t ↦ N_q(Z + t Y)` (`BNT.convexOn_entropyPow_lineDensity`), applied
to the pair `(Z, Y - Z)`, together with homogeneity of `N_q`.
-/
import BNT.Convexity

open MeasureTheory Real Set

namespace BNT

variable {F : ℝ × ℝ → ℝ}

/-- Midpoint form of convexity along the segment from `Z` to `Y`. -/
lemma entropyPow_midpoint (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    entropyPow q (lineDensity (vshear F) (1 / 2)) ≤
      (entropyPow q (lineDensity (vshear F) 0) + entropyPow q (lineDensity (vshear F) 1)) / 2 := by
  have hconv := convexOn_entropyPow_lineDensity hF.vshear' hq
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  linarith

/-- The density of `(Z+Y)/2` is `s ↦ 2 p_{Z+Y}(2 s)`. -/
lemma lineDensity_vshear_half' (s : ℝ) :
    lineDensity (vshear F) (1 / 2) s = 2 * lineDensity F 1 (2 * s) := by
  rw [lineDensity_vshear_half]
  simp [lineDensity]

/-- **The Ball–Nayar–Tkocz conjecture.** If `(Z, Y)` has a centrally symmetric log-concave
density `F` on `ℝ²`, then `e^{h(Z+Y)} ≤ e^{h(Z)} + e^{h(Y)}`, where `h` is Shannon differential
entropy and `Z + Y`, `Z`, `Y` have densities `s ↦ ∫ F (s - y, y) dy`, `z ↦ ∫ F (z, y) dy`,
`y ↦ ∫ F (z, y) dz`. -/
theorem bnt_conjecture (hF : IsEvenLogConcaveDensity F) :
    Real.exp (∫ s, Real.negMulLog (∫ y, F (s - y, y))) ≤
      Real.exp (∫ z, Real.negMulLog (∫ y, F (z, y))) +
        Real.exp (∫ y, Real.negMulLog (∫ z, F (z, y))) := by
  have h := entropyPow_midpoint hF one_pos
  have e0 : lineDensity (vshear F) 0 = fun z => ∫ y, F (z, y) := funext (lineDensity_vshear_zero F)
  have e1 : lineDensity (vshear F) 1 = fun y => ∫ z, F (z, y) := funext (lineDensity_vshear_one F)
  have eh : lineDensity (vshear F) (1 / 2) = fun s => 2 * lineDensity F 1 (2 * s) :=
    funext lineDensity_vshear_half'
  have hsc := entropyPow_scale_one (hF.integrable_lineDensity 1)
    ((hF.lineDensity_isLogConcave 1).integrable_negMulLog (hF.lineDensity_even 1)
      (hF.integrable_lineDensity 1)) (hF.integral_lineDensity 1) two_pos
  rw [e0, e1, eh, hsc] at h
  simp only [entropyPow, ite_true, lineDensity, one_mul] at h
  linarith

/-- **Triangle inequality for Rényi entropy exponentials** (`0 < q`, `q ≠ 1`). -/
theorem renyi_triangle (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    (∫ s, (∫ y, F (s - y, y)) ^ q) ^ (1 - q)⁻¹ ≤
      (∫ z, (∫ y, F (z, y)) ^ q) ^ (1 - q)⁻¹ + (∫ y, (∫ z, F (z, y)) ^ q) ^ (1 - q)⁻¹ := by
  have h := entropyPow_midpoint hF hq
  have e0 : lineDensity (vshear F) 0 = fun z => ∫ y, F (z, y) := funext (lineDensity_vshear_zero F)
  have e1 : lineDensity (vshear F) 1 = fun y => ∫ z, F (z, y) := funext (lineDensity_vshear_one F)
  have eh : lineDensity (vshear F) (1 / 2) = fun s => 2 * lineDensity F 1 (2 * s) :=
    funext lineDensity_vshear_half'
  have hsc := entropyPow_scale_of_ne_one hq1 (hF.lineDensity_nonneg 1) two_pos
  rw [e0, e1, eh, hsc] at h
  simp only [entropyPow, hq1, ite_false, lineDensity, one_mul] at h
  linarith

end BNT
