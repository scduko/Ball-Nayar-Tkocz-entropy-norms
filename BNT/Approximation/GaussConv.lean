/-
# Convolution with one-dimensional Gaussians

Elementary facts about `u ↦ ∫ g u * gauss1 s (z - u)`, proved directly from Mathlib's Gaussian
integral: normalization, integrability, the approximate-identity property at continuity points of
bounded measurable functions, and a uniform exponential majorant.
-/
import BNT.Gaussian

open MeasureTheory Real Set Filter Topology

namespace BNT.Approx

lemma gauss1_nonneg_of_nonneg {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : 0 ≤ gauss1 s u := by
  unfold gauss1; positivity

lemma gauss1_eq_exp (s u : ℝ) :
    gauss1 s u = (√(2 * π) * s)⁻¹ * Real.exp (-(1 / (2 * s ^ 2)) * u ^ 2) := by
  unfold gauss1; congr 2; ring

lemma continuous_gauss1' (s : ℝ) : Continuous (gauss1 s) := by
  unfold gauss1; fun_prop

lemma gauss1_le_const {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : gauss1 s u ≤ (√(2 * π) * s)⁻¹ := by
  unfold gauss1
  have h : Real.exp (-(u ^ 2) / (2 * s ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) (by positivity)
  calc (√(2 * π) * s)⁻¹ * Real.exp (-(u ^ 2) / (2 * s ^ 2)) ≤ (√(2 * π) * s)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (√(2 * π) * s)⁻¹ := mul_one _

lemma integrable_gauss1' {s : ℝ} (hs : 0 < s) : Integrable (gauss1 s) := by
  have : gauss1 s = fun u => (√(2 * π) * s)⁻¹ * Real.exp (-(1 / (2 * s ^ 2)) * u ^ 2) :=
    funext (gauss1_eq_exp s)
  rw [this]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

lemma integral_gauss1' {s : ℝ} (hs : 0 < s) : ∫ u, gauss1 s u = 1 := by
  simp_rw [gauss1_eq_exp]
  rw [integral_const_mul, integral_gaussian]
  have h : π / (1 / (2 * s ^ 2)) = (√(2 * π) * s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [h, Real.sqrt_sq (by positivity), inv_mul_cancel₀ (by positivity)]

lemma integrable_gauss1_sub_left {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Integrable (fun u => gauss1 s (z - u)) :=
  (integrable_gauss1' hs).comp_sub_left z

lemma integral_gauss1_sub_left {s : ℝ} (hs : 0 < s) (z : ℝ) : ∫ u, gauss1 s (z - u) = 1 := by
  rw [integral_sub_left_eq_self (fun u => gauss1 s u) volume z, integral_gauss1' hs]

/-- A bounded a.e.-strongly measurable function times a translated Gaussian is integrable. -/
lemma integrable_mul_gauss1 {g : ℝ → ℝ} (hg : AEStronglyMeasurable g) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    Integrable (fun u => g u * gauss1 s (z - u)) :=
  (integrable_gauss1_sub_left hs z).bdd_mul hg
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hM u)

lemma gauss1_mul_left {s : ℝ} (hs : 0 < s) (w : ℝ) : s * gauss1 s (s * w) = gauss1 1 w := by
  unfold gauss1
  have h : -((s * w) ^ 2) / (2 * s ^ 2) = -(w ^ 2) / (2 * 1 ^ 2) := by
    field_simp
  rw [h, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm s, mul_assoc _ s,
    mul_inv_cancel₀ hs.ne', inv_one]

/-- Rescaling the Gaussian convolution to the standard Gaussian. -/
lemma integral_mul_gauss1_eq (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    ∫ u, g u * gauss1 s (z - u) = ∫ w, g (z - s * w) * gauss1 1 w := by
  rw [← integral_sub_left_eq_self (fun u => g u * gauss1 s (z - u)) volume z]
  simp only [sub_sub_cancel]
  have h := Measure.integral_comp_mul_left (fun v => g (z - v) * gauss1 s v) s
  have key : ∀ w, g (z - s * w) * gauss1 1 w = s * (g (z - s * w) * gauss1 s (s * w)) := by
    intro w
    rw [← gauss1_mul_left hs w]
    ring
  simp_rw [key]
  rw [integral_const_mul, h, abs_inv, abs_of_pos hs, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hs.ne', one_mul]

/-- **Approximate identity**: Gaussian convolutions of a bounded measurable function converge to
the function at each of its continuity points as the width tends to zero. -/
theorem tendsto_integral_mul_gauss1 {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) {z : ℝ} (hgz : ContinuousAt g z) {S : ℕ → ℝ} (hS : ∀ j, 0 < S j)
    (hS0 : Tendsto S atTop (𝓝 0)) :
    Tendsto (fun j => ∫ u, g u * gauss1 (S j) (z - u)) atTop (𝓝 (g z)) := by
  have e : (fun j => ∫ u, g u * gauss1 (S j) (z - u)) =
      fun j => ∫ w, g (z - S j * w) * gauss1 1 w :=
    funext fun j => integral_mul_gauss1_eq g (hS j) z
  have hlim : ∫ w, g z * gauss1 1 w = g z := by
    rw [integral_const_mul, integral_gauss1' one_pos, mul_one]
  rw [e]
  conv => arg 3; rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun w => M * gauss1 1 w) (fun j => ?_)
    ((integrable_gauss1' one_pos).const_mul M) (fun j => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => ?_)
  · exact ((hg.comp (by fun_prop)).mul (continuous_gauss1' 1).measurable).aestronglyMeasurable
  · have h0 := gauss1_nonneg_of_nonneg zero_le_one w
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (hM _) h0
  · apply Tendsto.mul_const
    apply hgz.tendsto.comp
    have : Tendsto (fun j => z - S j * w) atTop (𝓝 (z - 0 * w)) :=
      tendsto_const_nhds.sub (hS0.mul_const w)
    simpa using this

/-- Pointwise exponential majorant for `e^{-c|u|}` times a Gaussian centred at `z`. -/
lemma exp_mul_gauss1_le {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (z u : ℝ) :
    Real.exp (-c * |u|) * gauss1 s (z - u) ≤
      √2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|) * gauss1 (√2 * s) (z - u) := by
  set v := z - u with hv
  have h2 : (√2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsq2 : √2 ≠ 0 := by positivity
  have hR : √2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|) * gauss1 (√2 * s) v =
      (√(2 * π) * s)⁻¹ * Real.exp (c ^ 2 * s ^ 2 + -c * |z| + -(v ^ 2) / (2 * (2 * s ^ 2))) := by
    unfold gauss1
    rw [h2, Real.exp_add, Real.exp_add]
    field_simp
  have hL : Real.exp (-c * |u|) * gauss1 s v =
      (√(2 * π) * s)⁻¹ * Real.exp (-c * |u| + -(v ^ 2) / (2 * s ^ 2)) := by
    unfold gauss1
    rw [Real.exp_add]
    ring
  rw [hR, hL]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have htri : |z| - |u| ≤ |v| := abs_sub_abs_le_abs_sub z u
  have hamgm : c * |v| ≤ c ^ 2 * s ^ 2 + |v| ^ 2 / (4 * s ^ 2) := by
    rw [← sub_nonneg]
    have : c ^ 2 * s ^ 2 + |v| ^ 2 / (4 * s ^ 2) - c * |v| =
        (|v| - 2 * c * s ^ 2) ^ 2 / (4 * s ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
  have e1 : -(v ^ 2) / (2 * (2 * s ^ 2)) = -(v ^ 2) / (2 * s ^ 2) + v ^ 2 / (4 * s ^ 2) := by
    field_simp
    ring
  rw [e1, ← hv2]
  have : c * (|z| - |u|) ≤ c * |v| := mul_le_mul_of_nonneg_left htri hc
  nlinarith

/-- Uniform exponential majorant for Gaussian convolutions of exponentially decaying functions. -/
lemma integral_mul_gauss1_le_of_exp {g : ℝ → ℝ} (hg0 : ∀ u, 0 ≤ g u) {A c s : ℝ} (hc : 0 ≤ c)
    (hs : 0 < s) (hgA : ∀ u, g u ≤ A * Real.exp (-c * |u|)) (z : ℝ) :
    ∫ u, g u * gauss1 s (z - u) ≤ A * (√2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|)) := by
  have hA : 0 ≤ A := by
    have := (hg0 0).trans (hgA 0)
    simpa using this
  have hs2 : 0 < √2 * s := by positivity
  have hint : Integrable (fun u => A * (√2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|) *
      gauss1 (√2 * s) (z - u))) :=
    ((integrable_gauss1_sub_left hs2 z).const_mul _).const_mul _
  calc ∫ u, g u * gauss1 s (z - u)
      ≤ ∫ u, A * (√2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|) *
          gauss1 (√2 * s) (z - u)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_) hint (ae_of_all _ fun u => ?_)
        · exact mul_nonneg (hg0 u) (gauss1_nonneg_of_nonneg hs.le _)
        · have h0 := gauss1_nonneg_of_nonneg hs.le (z - u)
          calc g u * gauss1 s (z - u) ≤ A * Real.exp (-c * |u|) * gauss1 s (z - u) :=
                mul_le_mul_of_nonneg_right (hgA u) h0
            _ = A * (Real.exp (-c * |u|) * gauss1 s (z - u)) := mul_assoc _ _ _
            _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_gauss1_le hc hs z u) hA
    _ = A * (√2 * Real.exp (c ^ 2 * s ^ 2) * Real.exp (-c * |z|)) := by
        rw [integral_const_mul, integral_const_mul, integral_gauss1_sub_left hs2, mul_one]

end BNT.Approx
