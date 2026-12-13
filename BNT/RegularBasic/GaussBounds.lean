/-
# Elementary bounds on the one-dimensional Gaussian used for regularized pairs
-/
import BNT.Gaussian

open MeasureTheory Real Set Filter Topology

namespace BNT

section

variable {σ : ℝ}

lemma gauss1_nonneg (hσ : 0 < σ) (u : ℝ) : 0 ≤ gauss1 σ u := (gauss1_pos hσ u).le

lemma integrable_gauss1_sub (hσ : 0 < σ) (μ : ℝ) : Integrable (fun u => gauss1 σ (u - μ)) :=
  Integrable.of_integral_ne_zero (by rw [integral_gauss1_sub hσ μ]; exact one_ne_zero)

/-- `gauss1 σ u ≤ A e^{-u²/(4σ²)}` with `A = (√(2π) σ)⁻¹`. -/
lemma gauss1_le_exp (hσ : 0 < σ) (u : ℝ) :
    gauss1 σ u ≤ (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  unfold gauss1
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := sq_nonneg u
  have := sq_nonneg σ
  nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg σ)]

/-- `(1 + |u|) e^{-u²/(2σ²)} ≤ (1 + σ²) e^{-u²/(4σ²)}`. -/
lemma one_add_abs_mul_exp_le (hσ : 0 < σ) (u : ℝ) :
    (1 + |u|) * Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ≤
      (1 + σ ^ 2) * Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hsplit : -(u ^ 2) / (2 * σ ^ 2) = -(u ^ 2) / (4 * σ ^ 2) + -(u ^ 2 / (4 * σ ^ 2)) := by
    field_simp
    ring
  rw [hsplit, Real.exp_add]
  suffices h : (1 + |u|) * Real.exp (-(u ^ 2 / (4 * σ ^ 2))) ≤ 1 + σ ^ 2 by
    calc (1 + |u|) * (Real.exp (-(u ^ 2) / (4 * σ ^ 2)) * Real.exp (-(u ^ 2 / (4 * σ ^ 2))))
        = Real.exp (-(u ^ 2) / (4 * σ ^ 2)) * ((1 + |u|) * Real.exp (-(u ^ 2 / (4 * σ ^ 2)))) := by
          ring
      _ ≤ Real.exp (-(u ^ 2) / (4 * σ ^ 2)) * (1 + σ ^ 2) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by ring
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h1 := Real.add_one_le_exp (u ^ 2 / (4 * σ ^ 2))
  have h2 : |u| ≤ u ^ 2 / (4 * σ ^ 2) + σ ^ 2 := by
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    have := sq_abs u
    nlinarith [sq_nonneg (|u| - 2 * σ ^ 2), abs_nonneg u]
  have h3 : 0 ≤ u ^ 2 / (4 * σ ^ 2) := by positivity
  calc 1 + |u| ≤ (1 + σ ^ 2) * (u ^ 2 / (4 * σ ^ 2) + 1) := by nlinarith
    _ ≤ (1 + σ ^ 2) * Real.exp (u ^ 2 / (4 * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `|gaussD σ 1 u| ≤ C e^{-u²/(4σ²)}`. -/
lemma abs_gaussD_one_le_exp (hσ : 0 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ u, |gaussD σ 1 u| ≤ C * Real.exp (-(u ^ 2) / (4 * σ ^ 2)) := by
  obtain ⟨C, hC⟩ := abs_gaussD_le hσ (i := 1) (by norm_num)
  have hC0 : 0 ≤ C := by
    have h := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (gauss1_pos hσ 0)
    simpa using h
  refine ⟨C * (Real.sqrt (2 * π) * σ)⁻¹ * (1 + σ ^ 2), by positivity, fun u => ?_⟩
  refine (hC u).trans ?_
  have := one_add_abs_mul_exp_le hσ u
  have hA : 0 ≤ (Real.sqrt (2 * π) * σ)⁻¹ := by positivity
  unfold gauss1
  calc C * (1 + |u|) ^ 1 * ((Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ ^ 2)))
      = C * (Real.sqrt (2 * π) * σ)⁻¹ * ((1 + |u|) * Real.exp (-u ^ 2 / (2 * σ ^ 2))) := by
        ring
    _ ≤ C * (Real.sqrt (2 * π) * σ)⁻¹ * ((1 + σ ^ 2) * Real.exp (-(u ^ 2) / (4 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- Shifting the center of a Gaussian by at most `R` costs a constant and halves the rate. -/
lemma exp_sub_sq_le (hσ : 0 < σ) {R a : ℝ} (ha : |a| ≤ R) (u : ℝ) :
    Real.exp (-((u - a) ^ 2) / (4 * σ ^ 2)) ≤
      Real.exp (R ^ 2 / (4 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * u ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hkey : u ^ 2 ≤ 2 * (u - a) ^ 2 + 2 * R ^ 2 := by
    have : a ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg a) ha 2
    nlinarith [sq_nonneg (u - 2 * a)]
  have e1 : -((u - a) ^ 2) / (4 * σ ^ 2) = -(2 * (u - a) ^ 2) / (8 * σ ^ 2) := by
    field_simp; ring
  have e2 : R ^ 2 / (4 * σ ^ 2) + -(1 / (8 * σ ^ 2)) * u ^ 2 =
      (2 * R ^ 2 - u ^ 2) / (8 * σ ^ 2) := by
    field_simp; ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- Planar Gaussian decay is preserved by a horizontal shear, at a smaller rate. -/
lemma decay_shear {H : ℝ × ℝ → ℝ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ x : ℝ × ℝ, |H x| ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2))) (t : ℝ) (x : ℝ × ℝ) :
    |H (x.1 - t * x.2, x.2)| ≤ C * Real.exp (-(c / (2 + 2 * t ^ 2)) * (x.1 ^ 2 + x.2 ^ 2)) := by
  refine (h _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  dsimp only
  have ht : 0 < 2 + 2 * t ^ 2 := by positivity
  have hkey : x.1 ^ 2 + x.2 ^ 2 ≤ (2 + 2 * t ^ 2) * ((x.1 - t * x.2) ^ 2 + x.2 ^ 2) := by
    nlinarith [sq_nonneg (x.1 - 2 * (x.1 - t * x.2)), sq_nonneg (t * x.2), sq_nonneg x.2,
      sq_nonneg (x.1 - t * x.2), mul_nonneg (sq_nonneg t) (sq_nonneg x.2)]
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ ht]
  nlinarith [mul_le_mul_of_nonneg_left hkey hc.le]

end

end BNT
