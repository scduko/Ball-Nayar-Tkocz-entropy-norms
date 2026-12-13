/-
# Elementary inequalities for Lemma 6.2

* `half_drop_le_avgDrop_of`: the lower bound `x/2 ≤ L` of (4.1), for a positive `C¹` function
  whose log-slope is nondecreasing on `[0, ∞)` (Chebyshev's sum inequality on `[0, r]`).
* `three_quarters_le_one_sub_exp_neg`: `(3/4) x ≤ 1 - e^{-x}` for `0 ≤ x ≤ 1/2`.
* `matched_sum`, `matched_algebra`: the algebra behind the matched shifts (6.4) and the two
  applications of `log u ≥ 1 - 1/u` in the proof of Lemma 6.2.
-/
import BNT.LocalBound

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace SmallDrop

/-- The lower bound in (4.1): `x/2 ≤ L` when the log-slope is nondecreasing on `[0, ∞)`. -/
lemma half_drop_le_avgDrop_of {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (hmono : MonotoneOn (logSlope f) (Ici 0)) {r : ℝ} (hr : 0 < r) :
    Real.log (f 0 / f r) / 2 ≤ avgDrop (logSlope f) r := by
  have hac : Continuous (logSlope f) := hc.neg.div hd.continuous fun s => (hpos s).ne'
  have hI := integral_logSlope hpos hd hc r
  have key : 0 ≤ ∫ s in (0 : ℝ)..r, (s - r / 2) * (logSlope f s - logSlope f (r / 2)) := by
    apply intervalIntegral.integral_nonneg hr.le
    intro s hs
    have hr2 : (r / 2) ∈ Ici (0 : ℝ) := mem_Ici.2 (by positivity)
    rcases le_total s (r / 2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.2 (hmono (mem_Ici.2 hs.1) hr2 h))
    · exact mul_nonneg (by linarith) (sub_nonneg.2 (hmono hr2 (mem_Ici.2 hs.1) h))
  have hsa : Continuous fun s => s * logSlope f s := continuous_id.mul hac
  have e : ∫ s in (0 : ℝ)..r, (s - r / 2) * (logSlope f s - logSlope f (r / 2)) =
      (∫ s in (0 : ℝ)..r, s * logSlope f s) - r / 2 * ∫ s in (0 : ℝ)..r, logSlope f s := by
    have h1 : (fun s => (s - r / 2) * (logSlope f s - logSlope f (r / 2))) = fun s =>
        s * logSlope f s - r / 2 * logSlope f s - logSlope f (r / 2) * (s - r / 2) := by
      funext s; ring
    have h0 : ∫ s in (0 : ℝ)..r, (s - r / 2) = 0 := by
      rw [intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun _ => r / 2)
        (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h1, intervalIntegral.integral_sub
        (f := fun s => s * logSlope f s - r / 2 * logSlope f s)
        (g := fun s => logSlope f (r / 2) * (s - r / 2))
        ((hsa.sub (hac.const_mul _)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ => logSlope f (r / 2) * (s - r / 2)).intervalIntegrable
          _ _),
      intervalIntegral.integral_sub (f := fun s => s * logSlope f s)
        (g := fun s => r / 2 * logSlope f s) (hsa.intervalIntegrable _ _)
        ((hac.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0]
    ring
  unfold avgDrop
  rw [le_div_iff₀ hr, ← hI]
  linarith

/-- `(3/4) x ≤ 1 - e^{-x}` for `0 ≤ x ≤ 1/2`. -/
lemma three_quarters_le_one_sub_exp_neg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    3 / 4 * x ≤ 1 - Real.exp (-x) := by
  have hq := Real.quadratic_le_exp_of_nonneg h0
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have hle : Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hq
  have h2 : 3 / 4 * x ≤ 1 - 1 / (1 + x + x ^ 2 / 2) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0,
      mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  linarith

/-- If the two ratios `K_±/H_±` agree, the two tangent inequalities (4.6) add up to a single
logarithm of the mediant `(K₊ + K₋)/(H₊ + H₋)`. -/
lemma matched_sum {Hp Hm Kp Km Dp Dm Ep Em t : ℝ} (hHp : 0 < Hp) (hHm : 0 < Hm)
    (hmatch : Kp * Hm = Km * Hp)
    (Tp : Hp * Real.log (Kp / Hp) ≤ Dp + t * Ep)
    (Tm : Hm * Real.log (Km / Hm) ≤ Dm + -t * Em) :
    (Hp + Hm) * Real.log ((Kp + Km) / (Hp + Hm)) ≤ Dp + Dm + t * (Ep - Em) := by
  have hS : 0 < Hp + Hm := add_pos hHp hHm
  have e1 : Kp / Hp = (Kp + Km) / (Hp + Hm) := by
    rw [div_eq_div_iff hHp.ne' hS.ne']
    linear_combination hmatch
  have e2 : Km / Hm = (Kp + Km) / (Hp + Hm) := by
    rw [div_eq_div_iff hHm.ne' hS.ne']
    linear_combination -hmatch
  rw [e1] at Tp
  rw [e2] at Tm
  linarith

/-- The two applications of `log u ≥ 1 - 1/u` in the proof of Lemma 6.2: with
`S = M + p b²`,
`S log ((M₀ + t²)/S) - 2 p b (t - b) ≥ S (M₀ - M)/(M₀ + t²)` as soon as `b² + 2 b t ≤ M/p`. -/
lemma matched_algebra {p M M₀ b t : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hM : 0 < M) (hMM : M ≤ M₀)
    (hv : p * (b ^ 2 + 2 * b * t) ≤ M) :
    (M + p * b ^ 2) * (M₀ - M) / (M₀ + t ^ 2) ≤
      (M + p * b ^ 2) * Real.log ((M₀ + t ^ 2) / (M + p * b ^ 2)) - 2 * p * b * (t - b) := by
  have hS : 0 < M + p * b ^ 2 := by positivity
  have hM0 : 0 < M₀ := hM.trans_le hMM
  have hA : 0 < M₀ + t ^ 2 := by positivity
  have hB : 0 < M + p * t ^ 2 := by positivity
  have hsplit : Real.log ((M₀ + t ^ 2) / (M + p * b ^ 2)) =
      Real.log ((M₀ + t ^ 2) / (M + p * t ^ 2)) +
        Real.log ((M + p * t ^ 2) / (M + p * b ^ 2)) := by
    rw [← Real.log_mul (div_pos hA hB).ne' (div_pos hB hS).ne']
    congr 1
    field_simp
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hA hB)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hB hS)
  rw [inv_div] at h1 h2
  have h3 : (M + p * b ^ 2) * ((1 - (M + p * t ^ 2) / (M₀ + t ^ 2)) +
      (1 - (M + p * b ^ 2) / (M + p * t ^ 2))) ≤
      (M + p * b ^ 2) * Real.log ((M₀ + t ^ 2) / (M + p * b ^ 2)) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hS.le
  have h4 : (M + p * b ^ 2) * ((1 - (M + p * t ^ 2) / (M₀ + t ^ 2)) +
      (1 - (M + p * b ^ 2) / (M + p * t ^ 2))) - 2 * p * b * (t - b) -
      (M + p * b ^ 2) * (M₀ - M) / (M₀ + t ^ 2) =
      (M + p * b ^ 2) * ((1 - p) * t ^ 2) / (M₀ + t ^ 2) +
        p * (t - b) ^ 2 * (M - p * (b ^ 2 + 2 * b * t)) / (M + p * t ^ 2) := by
    field_simp
    ring
  have h5 : 0 ≤ (M + p * b ^ 2) * ((1 - p) * t ^ 2) / (M₀ + t ^ 2) :=
    div_nonneg (mul_nonneg hS.le (mul_nonneg (by linarith) (sq_nonneg t))) hA.le
  have h6 : 0 ≤ p * (t - b) ^ 2 * (M - p * (b ^ 2 + 2 * b * t)) / (M + p * t ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hp.le (sq_nonneg _)) (by linarith)) hB.le
  linarith

end SmallDrop

end BNT
