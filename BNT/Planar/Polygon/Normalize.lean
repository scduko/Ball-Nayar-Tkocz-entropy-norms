/-
# Normalization of the half-chord function (Section 8.1)

A half-chord function `ℓ` on `[0, R]` (continuous, concave, nonincreasing, `ℓ(R) = 0`) with
`ℓ(0) = h` and `∫₀^R ℓ = λ h` is normalized by rescaling the two coordinates separately:
`ℓ̃(r) = ℓ(λ r)/h` on `[0, R/λ]` satisfies `ℓ̃(0) = 1`, `ℓ̃(R/λ) = 0` and `∫ ℓ̃ = 1`. We record how
the integrals entering the curvature bound transform, and the algebra that reduces the curvature
bound `min Γ_q · σ''(0) ≤ …` to the normalized inequality of Lemma 8.2.
-/
import BNT.Planar.SquareComparison

open MeasureTheory Real Set

namespace BNT

namespace Polygon

/-- A half-chord function on `[0, R]` with `ℓ(0) = h` and `∫₀^R ℓ = λ h`. -/
structure IsHalfChord (ℓ : ℝ → ℝ) (R h lam : ℝ) : Prop where
  R_pos : 0 < R
  h_pos : 0 < h
  lam_pos : 0 < lam
  cont : ContinuousOn ℓ (Icc 0 R)
  conc : ConcaveOn ℝ (Icc 0 R) ℓ
  anti : AntitoneOn ℓ (Icc 0 R)
  zero : ℓ 0 = h
  right : ℓ R = 0
  integral : ∫ r in (0 : ℝ)..R, ℓ r = lam * h

namespace IsHalfChord

variable {ℓ : ℝ → ℝ} {R h lam : ℝ} (H : IsHalfChord ℓ R h lam)
include H

lemma nonneg {r : ℝ} (hr : r ∈ Icc 0 R) : 0 ≤ ℓ r := by
  rw [← H.right]
  exact H.anti hr ⟨H.R_pos.le, le_rfl⟩ hr.2

lemma mul_mem {r : ℝ} (hr : r ∈ Icc 0 (R / lam)) : lam * r ∈ Icc 0 R := by
  refine ⟨mul_nonneg H.lam_pos.le hr.1, ?_⟩
  have := mul_le_mul_of_nonneg_left hr.2 H.lam_pos.le
  rwa [mul_div_cancel₀ _ H.lam_pos.ne'] at this

lemma intervalIntegrable : IntervalIntegrable ℓ volume 0 R :=
  H.cont.intervalIntegrable_of_Icc H.R_pos.le

lemma norm_R_pos : 0 < R / lam := div_pos H.R_pos H.lam_pos

lemma norm_concaveOn : ConcaveOn ℝ (Icc 0 (R / lam)) (fun r => ℓ (lam * r) / h) := by
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have h1 := H.conc.2 (H.mul_mem hx) (H.mul_mem hy) hs ht hst
  simp only [smul_eq_mul] at h1 ⊢
  have e : lam * (s * x + t * y) = s * (lam * x) + t * (lam * y) := by ring
  rw [e, le_div_iff₀ H.h_pos]
  have hh := H.h_pos.ne'
  calc (s * (ℓ (lam * x) / h) + t * (ℓ (lam * y) / h)) * h
      = s * ℓ (lam * x) + t * ℓ (lam * y) := by field_simp
    _ ≤ _ := h1

lemma norm_antitoneOn : AntitoneOn (fun r => ℓ (lam * r) / h) (Icc 0 (R / lam)) :=
  fun _ hx _ hy hxy => div_le_div_of_nonneg_right
    (H.anti (H.mul_mem hx) (H.mul_mem hy) (mul_le_mul_of_nonneg_left hxy H.lam_pos.le)) H.h_pos.le

lemma norm_zero : ℓ (lam * 0) / h = 1 := by
  rw [mul_zero, H.zero, div_self H.h_pos.ne']

lemma norm_right : ℓ (lam * (R / lam)) / h = 0 := by
  rw [mul_div_cancel₀ _ H.lam_pos.ne', H.right, zero_div]

lemma integral_comp (F : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R / lam, F (lam * r) = lam⁻¹ * ∫ x in (0 : ℝ)..R, F x := by
  rw [intervalIntegral.integral_comp_mul_left F H.lam_pos.ne', mul_zero,
    mul_div_cancel₀ _ H.lam_pos.ne', smul_eq_mul]

lemma norm_integral : ∫ r in (0 : ℝ)..R / lam, ℓ (lam * r) / h = 1 := by
  rw [H.integral_comp (fun x => ℓ x / h), intervalIntegral.integral_div, H.integral]
  have := H.h_pos.ne'
  have := H.lam_pos.ne'
  field_simp

lemma norm_integral_sq :
    ∫ r in (0 : ℝ)..R / lam, r ^ 2 * (ℓ (lam * r) / h) =
      (∫ x in (0 : ℝ)..R, x ^ 2 * ℓ x) / (lam ^ 3 * h) := by
  have hh := H.h_pos.ne'
  have hl := H.lam_pos.ne'
  have e : (fun r : ℝ => r ^ 2 * (ℓ (lam * r) / h)) =
      fun r => (fun x => x ^ 2 * ℓ x / (lam ^ 2 * h)) (lam * r) := by
    funext r
    field_simp
  rw [e, H.integral_comp (fun x => x ^ 2 * ℓ x / (lam ^ 2 * h)), intervalIntegral.integral_div]
  field_simp

lemma norm_integral_rpow (q : ℝ) :
    ∫ r in (0 : ℝ)..R / lam, (ℓ (lam * r) / h) ^ q =
      (∫ x in (0 : ℝ)..R, ℓ x ^ q) / (lam * h ^ q) := by
  have hl := H.lam_pos.ne'
  have hhq : 0 < h ^ q := Real.rpow_pos_of_pos H.h_pos q
  rw [H.integral_comp (fun x => (ℓ x / h) ^ q)]
  have e : ∫ x in (0 : ℝ)..R, (ℓ x / h) ^ q = ∫ x in (0 : ℝ)..R, ℓ x ^ q / h ^ q :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le H.R_pos.le] at hx
      exact Real.div_rpow (H.nonneg hx) H.h_pos.le q
  rw [e, intervalIntegral.integral_div]
  field_simp

lemma intervalIntegrable_mul_log :
    IntervalIntegrable (fun x => ℓ x * Real.log (ℓ x)) volume 0 R :=
  (Real.continuous_mul_log.comp_continuousOn H.cont).intervalIntegrable_of_Icc H.R_pos.le

lemma norm_integral_log :
    ∫ r in (0 : ℝ)..R / lam, ℓ (lam * r) / h * Real.log (ℓ (lam * r) / h) =
      (∫ x in (0 : ℝ)..R, ℓ x * Real.log (ℓ x)) / (lam * h) - Real.log h := by
  have hh := H.h_pos.ne'
  have hl := H.lam_pos.ne'
  rw [H.integral_comp (fun x => ℓ x / h * Real.log (ℓ x / h))]
  have e : (fun x => ℓ x / h * Real.log (ℓ x / h)) =
      fun x => ℓ x * Real.log (ℓ x) / h - Real.log h / h * ℓ x := by
    funext x
    by_cases hx : ℓ x = 0
    · simp [hx]
    · rw [Real.log_div hx hh]
      field_simp
  rw [e, intervalIntegral.integral_sub (H.intervalIntegrable_mul_log.div_const h)
    (H.intervalIntegrable.const_mul _), intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, H.integral]
  field_simp

end IsHalfChord

/-- In normalized coordinates `(N_q/2)^{2q-1} = (N_q/2) / A_q²`, where `A_q = ∫ ℓ^q`
(since `A_q = (N_q/2)^{1-q}`, also at `q = 1`). -/
lemma chordPow_rpow {q R : ℝ} {ℓ : ℝ → ℝ} (hn : 0 < chordPow q R ℓ)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) (hA : 0 ≤ ∫ r in (0 : ℝ)..R, ℓ r ^ q) :
    chordPow q R ℓ ^ (2 * q - 1) = chordPow q R ℓ / (∫ r in (0 : ℝ)..R, ℓ r ^ q) ^ 2 := by
  by_cases hq1 : q = 1
  · subst hq1
    have e : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    rw [e, Real.rpow_one]
    simp only [Real.rpow_one, hint]
    norm_num
  · set A := ∫ r in (0 : ℝ)..R, ℓ r ^ q with hAdef
    have hn_eq : chordPow q R ℓ = A ^ (1 - q)⁻¹ := by rw [chordPow, ite_eq_right hq1]
    have hA_eq : A = chordPow q R ℓ ^ (1 - q) := by
      rw [hn_eq, ← Real.rpow_mul hA, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hq1)), Real.rpow_one]
    have e : 2 * q - 1 = 1 + (1 - q) * (-2) := by ring
    rw [e, Real.rpow_add hn, Real.rpow_one, Real.rpow_mul hn.le, ← hA_eq, Real.rpow_neg hA,
      Real.rpow_two, div_eq_mul_inv]

/-- The entropy exponential in normalized coordinates, `q ≠ 1`. -/
lemma entropy_scaling_of_ne_one {q h lam A : ℝ} (hq1 : q ≠ 1) (hh : 0 < h) (hlam : 0 < lam)
    (hA : 0 ≤ A) :
    (2 * (2 / (4 * lam * h)) ^ q * (lam * h ^ q * A)) ^ (1 - q)⁻¹ = 2 * lam * A ^ (1 - q)⁻¹ := by
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  have hhq : 0 < h ^ q := Real.rpow_pos_of_pos hh q
  have hlq : 0 < (2 * lam) ^ q := Real.rpow_pos_of_pos h2l q
  have e : 2 * (2 / (4 * lam * h)) ^ q * (lam * h ^ q * A) = (2 * lam) ^ (1 - q) * A := by
    have e1 : (2 / (4 * lam * h) : ℝ) = (2 * lam)⁻¹ * h⁻¹ := by
      field_simp
      ring
    rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow h2l.le,
      Real.inv_rpow hh.le, Real.rpow_sub h2l, Real.rpow_one]
    field_simp
  rw [e, Real.mul_rpow (Real.rpow_nonneg h2l.le _) hA, ← Real.rpow_mul h2l.le,
    mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hq1)), Real.rpow_one]

/-- The entropy exponential in normalized coordinates, `q = 1`. -/
lemma entropy_scaling_one {h lam J : ℝ} (hh : 0 < h) (hlam : 0 < lam) :
    Real.exp (-(4 / (4 * lam * h)) * J - Real.log (2 / (4 * lam * h))) =
      2 * lam * Real.exp (-(J / (lam * h) - Real.log h)) := by
  have h2l : (0 : ℝ) < 2 * lam := by positivity
  have e1 : Real.log (2 / (4 * lam * h)) = -Real.log (2 * lam) - Real.log h := by
    have : (2 / (4 * lam * h) : ℝ) = ((2 * lam) * h)⁻¹ := by
      field_simp
      ring
    rw [this, Real.log_inv, Real.log_mul h2l.ne' hh.ne']
    ring
  have e2 : 2 * lam * Real.exp (-(J / (lam * h) - Real.log h)) =
      Real.exp (Real.log (2 * lam) + -(J / (lam * h) - Real.log h)) := by
    rw [Real.exp_add, Real.exp_log h2l]
  rw [e2, e1]
  congr 1
  field_simp
  ring

/-- The algebra reducing the curvature bound `min Γ_q · σ''(0) ≤ …` to the normalized
inequality: with
`M = Var Z = λ² V/3`, `det Σ ≤ λ² h²/9`, `N_q(Z) = 2 λ n` and `∫₀^R ℓ^q = λ h^q A`. -/
lemma curvature_algebra {q c h lam V n A B N0 M det : ℝ} (hq : 0 < q) (hc : 0 ≤ c) (hh : 0 < h)
    (hlam : 0 < lam) (hV : 0 < V) (hn : 0 < n) (hA : 0 < A)
    (hc_le : c ≤ 2 * √3 * q / (1 + q) ^ 2 * V ^ (3 / 2 : ℝ) * (n / A ^ 2))
    (hM : M = lam ^ 2 * V / 3) (hdet : det ≤ lam ^ 2 * h ^ 2 / 9)
    (hN0 : N0 = 2 * lam * n) (hB : B = lam * h ^ q * A) :
    c * (det / (M * √M)) ≤ q * N0 * (h ^ (q + 1) / ((q + 1) * B)) ^ 2 := by
  set w := √V with hw
  set r3 := √(3 : ℝ) with hr3
  have hwpos : 0 < w := Real.sqrt_pos.2 hV
  have hr3pos : 0 < r3 := Real.sqrt_pos.2 (by norm_num)
  have hw2 : w * w = V := Real.mul_self_sqrt hV.le
  have hr32 : r3 * r3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hhq : 0 < h ^ q := Real.rpow_pos_of_pos hh q
  have hV32 : V ^ (3 / 2 : ℝ) = V * w := by
    have e : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [e, Real.rpow_add hV, Real.rpow_one, hw, Real.sqrt_eq_rpow]
  have hsqrtM : √M = lam * w / r3 := by
    rw [hM]
    have e : lam ^ 2 * V / 3 = (lam * w / r3) ^ 2 := by
      rw [div_pow, mul_pow, sq w, sq r3, hw2, hr32]
    rw [e, Real.sqrt_sq (by positivity)]
  have hMS : M * √M = lam ^ 3 * V * w / (3 * r3) := by
    rw [hsqrtM, hM]
    field_simp
  have hpow : h ^ (q + 1) = h ^ q * h := Real.rpow_add_one hh.ne' q
  have hMSpos : 0 < M * √M := by rw [hMS]; positivity
  have h1 : c * (det / (M * √M)) ≤ c * ((lam ^ 2 * h ^ 2 / 9) / (M * √M)) := by
    gcongr
  have h2 : c * ((lam ^ 2 * h ^ 2 / 9) / (M * √M)) = c * (h ^ 2 * r3 / (3 * lam * V * w)) := by
    rw [hMS]
    field_simp
    ring
  have h3 : q * N0 * (h ^ (q + 1) / ((q + 1) * B)) ^ 2 =
      2 * q * n * h ^ 2 / ((1 + q) ^ 2 * lam * A ^ 2) := by
    rw [hN0, hB, hpow]
    field_simp
    ring
  have h4 : c * (h ^ 2 * r3 / (3 * lam * V * w)) ≤
      (2 * r3 * q / (1 + q) ^ 2 * (V * w) * (n / A ^ 2)) * (h ^ 2 * r3 / (3 * lam * V * w)) := by
    rw [hV32] at hc_le
    exact mul_le_mul_of_nonneg_right hc_le (by positivity)
  have h5 : (2 * r3 * q / (1 + q) ^ 2 * (V * w) * (n / A ^ 2)) *
      (h ^ 2 * r3 / (3 * lam * V * w)) = 2 * q * n * h ^ 2 / ((1 + q) ^ 2 * lam * A ^ 2) := by
    have e : (2 * r3 * q / (1 + q) ^ 2 * (V * w) * (n / A ^ 2)) *
        (h ^ 2 * r3 / (3 * lam * V * w)) =
        (r3 * r3) * (2 * q * n * h ^ 2 / (3 * (1 + q) ^ 2 * lam * A ^ 2)) := by
      field_simp
    rw [e, hr32]
    field_simp
  calc c * (det / (M * √M)) ≤ c * ((lam ^ 2 * h ^ 2 / 9) / (M * √M)) := h1
    _ = c * (h ^ 2 * r3 / (3 * lam * V * w)) := h2
    _ ≤ _ := h4
    _ = _ := h5
    _ = _ := h3.symm

end Polygon

end BNT
