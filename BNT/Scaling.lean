/-
# Scaling of entropy exponentials and the change of variables used in the main theorem
-/
import BNT.Defs

open MeasureTheory Real

namespace BNT

/-- `N_q` is homogeneous: if `Z` has density `p` then `Z / c` has density `c p(c ·)`,
and `N_q(Z / c) = N_q(Z) / c`. Rényi case (no integrability hypotheses needed). -/
lemma entropyPow_scale_of_ne_one {q : ℝ} (hq1 : q ≠ 1) {p : ℝ → ℝ} (hp : ∀ z, 0 ≤ p z)
    {c : ℝ} (hc : 0 < c) :
    entropyPow q (fun s => c * p (c * s)) = entropyPow q p / c := by
  simp only [entropyPow, hq1, ite_false]
  have h1 : ∀ s, (c * p (c * s)) ^ q = c ^ q * p (c * s) ^ q := fun s =>
    Real.mul_rpow hc.le (hp _)
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun s => p s ^ q) c]
  have hI : 0 ≤ ∫ z, p z ^ q := integral_nonneg fun z => Real.rpow_nonneg (hp z) q
  have hq' : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, ← mul_assoc,
    Real.mul_rpow (by positivity) hI]
  have hc' : (c ^ q * c⁻¹) ^ (1 - q)⁻¹ = c⁻¹ := by
    rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, ← Real.rpow_mul hc.le]
    have : (q + -1) * (1 - q)⁻¹ = -1 := by
      field_simp
      ring
    rw [this]
  rw [hc', div_eq_inv_mul]

/-- Shannon case of homogeneity. -/
lemma entropyPow_scale_one {p : ℝ → ℝ} (hp_int : Integrable p)
    (hp_ent : Integrable (fun z => Real.negMulLog (p z))) (hp1 : ∫ z, p z = 1)
    {c : ℝ} (hc : 0 < c) :
    entropyPow 1 (fun s => c * p (c * s)) = entropyPow 1 p / c := by
  simp only [entropyPow, ite_true]
  have h1 : ∀ s, Real.negMulLog (c * p (c * s)) =
      p (c * s) * Real.negMulLog c + c * Real.negMulLog (p (c * s)) := fun s => by
    rw [Real.negMulLog_mul]
  simp_rw [h1]
  have hi1 : Integrable (fun s => p (c * s) * Real.negMulLog c) :=
    (hp_int.comp_mul_left' hc.ne').mul_const _
  have hi2 : Integrable (fun s => c * Real.negMulLog (p (c * s))) :=
    (hp_ent.comp_mul_left' hc.ne').const_mul _
  rw [integral_add hi1 hi2, integral_mul_const, integral_const_mul,
    Measure.integral_comp_mul_left (fun s => p s) c,
    Measure.integral_comp_mul_left (fun s => Real.negMulLog (p s)) c, hp1]
  simp only [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, mul_one]
  have h2 : c⁻¹ * Real.negMulLog c + c * (c⁻¹ * ∫ y, Real.negMulLog (p y)) =
      (∫ y, Real.negMulLog (p y)) + -Real.log c := by
    rw [Real.negMulLog]
    field_simp
    ring
  rw [h2, Real.exp_add, Real.exp_neg, Real.exp_log hc, div_eq_mul_inv]

/-- The vertical shear `(z, y) ↦ (z, y + z)`: if `(Z, Y)` has density `F`, then `(Z, Y - Z)`
has density `vshear F`. -/
def vshear (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => F (x.1, x.2 + x.1)

lemma lineDensity_vshear_zero (F : ℝ × ℝ → ℝ) (s : ℝ) :
    lineDensity (vshear F) 0 s = ∫ y, F (s, y) := by
  simp only [lineDensity, vshear, zero_mul, sub_zero]
  exact integral_add_right_eq_self (fun y => F (s, y)) s

lemma lineDensity_vshear_one (F : ℝ × ℝ → ℝ) (s : ℝ) :
    lineDensity (vshear F) 1 s = ∫ z, F (z, s) := by
  simp only [lineDensity, vshear, one_mul]
  have : ∀ y, F (s - y, y + (s - y)) = F (s - y, s) := fun y => by ring_nf
  simp_rw [this]
  exact integral_sub_left_eq_self (fun z => F (z, s)) volume s

lemma lineDensity_vshear_half (F : ℝ × ℝ → ℝ) (s : ℝ) :
    lineDensity (vshear F) (1 / 2) s = 2 * ∫ y, F (2 * s - y, y) := by
  simp only [lineDensity, vshear]
  -- substitute y = 2 u, then shift u ↦ u - s
  have h1 : (∫ y, F (s - 1 / 2 * y, y + (s - 1 / 2 * y))) =
      ∫ y, (fun u => F (2 * s - (s + u), s + u)) (y / 2) := by
    congr 1; funext y; congr 1; ext <;> simp <;> ring
  rw [h1, Measure.integral_comp_div (fun u => F (2 * s - (s + u), s + u)) 2,
    integral_add_left_eq_self (fun u => F (2 * s - u, u)) s]
  simp

lemma vshear_even {F : ℝ × ℝ → ℝ} (h : ∀ x, F (-x) = F x) (x : ℝ × ℝ) :
    vshear F (-x) = vshear F x := by
  simp only [vshear, Prod.fst_neg, Prod.snd_neg]
  rw [← h (x.1, x.2 + x.1)]
  congr 1
  ext <;> simp; ring

end BNT
