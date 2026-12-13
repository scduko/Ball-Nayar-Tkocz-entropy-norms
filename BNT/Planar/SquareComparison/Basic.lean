/-
# Comparison with the square: elementary bounds

Basic facts on a normalized half-chord function `ℓ` on `[0, R]` (concave, nonincreasing,
`ℓ(0) = 1`, `ℓ(R) = 0`, `∫₀^R ℓ = 1`): `0 ≤ ℓ ≤ 1`, `R ≥ 1`, the bathtub bound
`3 ∫₀^R r² ℓ(r) dr ≥ 1` and the comparison of `∫₀^R ℓ^q` with `1`.
-/
import Mathlib

open MeasureTheory Real Set

namespace BNT

namespace SquareComparison

variable {R : ℝ} {ℓ : ℝ → ℝ}

theorem chord_nonneg (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) (hR0 : ℓ R = 0) {r : ℝ}
    (hr : r ∈ Icc 0 R) : 0 ≤ ℓ r := by
  rw [← hR0]
  exact hanti hr (right_mem_Icc.2 hR.le) hr.2

theorem chord_le_one (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) {r : ℝ}
    (hr : r ∈ Icc 0 R) : ℓ r ≤ 1 := by
  rw [← h0]
  exact hanti (left_mem_Icc.2 hR.le) hr hr.1

/-- The chord from `(0, 1)` to `(R, 0)` lies below the graph. -/
theorem chord_ge_linear (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) {r : ℝ} (hr : r ∈ Icc 0 R) : 1 - r / R ≤ ℓ r := by
  have h := hconc.2 (left_mem_Icc.2 hR.le) (right_mem_Icc.2 hR.le)
    (sub_nonneg.2 ((div_le_one hR).2 hr.2)) (div_nonneg hr.1 hR.le) (by ring)
  simp only [smul_eq_mul, h0, hR0, mul_zero, mul_one, add_zero, zero_add] at h
  rwa [div_mul_cancel₀ _ hR.ne'] at h

theorem chord_pos (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) {r : ℝ} (hr : r ∈ Ico 0 R) : 0 < ℓ r :=
  lt_of_lt_of_le (sub_pos.2 ((div_lt_one hR).2 hr.2))
    (chord_ge_linear hR hconc h0 hR0 ⟨hr.1, hr.2.le⟩)

theorem chord_intervalIntegrable (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) :
    IntervalIntegrable ℓ volume 0 R :=
  AntitoneOn.intervalIntegrable (by rwa [uIcc_of_le hR.le])

theorem chord_rpow_intervalIntegrable {q : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (hR0 : ℓ R = 0) :
    IntervalIntegrable (fun r => ℓ r ^ q) volume 0 R := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hR.le]
  intro a ha b hb hab
  exact Real.rpow_le_rpow (chord_nonneg hR hanti hR0 hb) (hanti ha hb hab) hq

theorem one_le_radius (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) : 1 ≤ R := by
  have h := intervalIntegral.integral_mono_on hR.le (chord_intervalIntegrable hR hanti)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun r hr => chord_le_one hR hanti h0 hr)
  simpa [hint] using h

/-- The bathtub bound: `3 ∫₀^R r² ℓ(r) dr ≥ 1`. -/
theorem one_le_three_mul_variance (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    1 ≤ 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r := by
  have hR1 : 1 ≤ R := one_le_radius hR hanti h0 hint
  have hℓi : IntervalIntegrable ℓ volume 0 R := chord_intervalIntegrable hR hanti
  have hℓ1 : IntervalIntegrable ℓ volume 0 1 :=
    hℓi.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hR1)
  have hℓ2 : IntervalIntegrable ℓ volume 1 R :=
    hℓi.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le hR1]; exact Icc_subset_Icc_left zero_le_one)
  have hm1 : IntervalIntegrable (fun r => r ^ 2 * ℓ r) volume 0 1 :=
    hℓ1.continuousOn_mul (by fun_prop)
  have hm2 : IntervalIntegrable (fun r => r ^ 2 * ℓ r) volume 1 R :=
    hℓ2.continuousOn_mul (by fun_prop)
  have e1 : (∫ r in (0 : ℝ)..1, ℓ r) + ∫ r in (1 : ℝ)..R, ℓ r = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hℓ1 hℓ2, hint]
  have e2 : (∫ r in (0 : ℝ)..1, r ^ 2 * ℓ r) + ∫ r in (1 : ℝ)..R, r ^ 2 * ℓ r =
      ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r :=
    intervalIntegral.integral_add_adjacent_intervals hm1 hm2
  have b1 : (∫ r in (0 : ℝ)..1, (r ^ 2 - 1 + ℓ r)) ≤ ∫ r in (0 : ℝ)..1, r ^ 2 * ℓ r := by
    apply intervalIntegral.integral_mono_on zero_le_one _ hm1
    · intro r hr
      have hr' : r ∈ Icc 0 R := ⟨hr.1, hr.2.trans hR1⟩
      have h1 := chord_le_one hR hanti h0 hr'
      have h2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      nlinarith
    · exact (by fun_prop : Continuous fun r : ℝ => r ^ 2 - 1).intervalIntegrable 0 1 |>.add hℓ1
  have b2 : (∫ r in (1 : ℝ)..R, ℓ r) ≤ ∫ r in (1 : ℝ)..R, r ^ 2 * ℓ r := by
    apply intervalIntegral.integral_mono_on hR1 hℓ2 hm2
    intro r hr
    have hr' : r ∈ Icc 0 R := ⟨zero_le_one.trans hr.1, hr.2⟩
    have h1 := chord_nonneg hR hanti hR0 hr'
    have h2 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
    nlinarith
  have e3 : (∫ r in (0 : ℝ)..1, (r ^ 2 - 1 + ℓ r)) = -(2 / 3) + ∫ r in (0 : ℝ)..1, ℓ r := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun r : ℝ => r ^ 2 - 1).intervalIntegrable 0 1) hℓ1,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun r : ℝ => r ^ 2).intervalIntegrable 0 1)
        intervalIntegrable_const]
    norm_num [integral_pow]
  linarith

/-- For `q ≤ 1`, `∫₀^R ℓ^q ≥ 1`. -/
theorem one_le_integral_rpow {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hR : 0 < R)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) : 1 ≤ ∫ r in (0 : ℝ)..R, ℓ r ^ q := by
  rw [← hint]
  apply intervalIntegral.integral_mono_on hR.le (chord_intervalIntegrable hR hanti)
    (chord_rpow_intervalIntegrable hq hR hanti hR0)
  intro r hr
  have h1 := chord_nonneg hR hanti hR0 hr
  have h2 := chord_le_one hR hanti h0 hr
  simpa using Real.rpow_le_rpow_of_exponent_ge' h1 h2 hq hq1

/-- For `q ≥ 1`, `∫₀^R ℓ^q ≤ 1`. -/
theorem integral_rpow_le_one {q : ℝ} (hq1 : 1 ≤ q) (hR : 0 < R)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) : ∫ r in (0 : ℝ)..R, ℓ r ^ q ≤ 1 := by
  rw [← hint]
  apply intervalIntegral.integral_mono_on hR.le
    (chord_rpow_intervalIntegrable (zero_le_one.trans hq1) hR hanti hR0)
    (chord_intervalIntegrable hR hanti)
  intro r hr
  have h1 := chord_nonneg hR hanti hR0 hr
  have h2 := chord_le_one hR hanti h0 hr
  simpa using Real.rpow_le_rpow_of_exponent_ge' h1 h2 zero_le_one hq1

theorem integral_rpow_pos {q : ℝ} (hq : 0 ≤ q) (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0) :
    0 < ∫ r in (0 : ℝ)..R, ℓ r ^ q := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (chord_rpow_intervalIntegrable hq hR hanti hR0) _ hR
  intro r hr
  exact Real.rpow_pos_of_pos (chord_pos hR hconc h0 hR0 ⟨hr.1.le, hr.2⟩) _

end SquareComparison

end BNT
