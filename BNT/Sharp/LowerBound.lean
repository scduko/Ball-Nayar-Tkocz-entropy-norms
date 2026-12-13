/-
# The sharp lower bound `C_q ≳ q / (1 + q)³` (Section 6)

Integrating the remainder of Lemma 6.2 over `0 < x ≤ 1/(4 + 4q)` in (5.7) gives
`N_q''(0) ≳ q / (1 + q)³ · σ''(0)` for every regularized pair, with an absolute constant:
with `c` the constant of Lemma 6.2, `P_t = p_t(0)` and `Φ = F(0)`,
`N_q'' ≥ q c e^{-1/4} P_t³ / (48 Φ² (1 + q)³) ≥ c₁ q / (1 + q)³ · σ''`, where
`c₁ = c e^{-1/4} / (36 √12 π²)`; the second inequality uses `σ'' = det Σ / σ³`,
`σ² ≥ 1/(12 P_t²)` and `Φ √(det Σ) ≤ π/4`.
-/
import BNT.Sharp.SmallDrop
import BNT.Sharp.LowerBound.Remainder
import BNT.BestConst.Generic
import BNT.Deficit.Regular

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Sharp

/-- The absolute constant `c₁ = c e^{-1/4} / (36 √12 π²)` of the lower bound in Theorem 1.2, in
terms of the constant `c` of Lemma 6.2. -/
noncomputable def lowerConst (c : ℝ) : ℝ := c * Real.exp (-(1 / 4)) / (36 * Real.sqrt 12 * π ^ 2)

lemma lowerConst_pos {c : ℝ} (hc : 0 < c) : 0 < lowerConst c := by
  unfold lowerConst
  have : 0 < Real.sqrt 12 := Real.sqrt_pos.2 (by norm_num)
  positivity

/-- The algebraic core of the lower bound: with `Q ≥ 1/(12 P²)` and `Φ² D ≤ π²/16`,
`c₁ q/(1+q)³ · D / Q^{3/2} ≤ q P^{-q} · c e^{-1/4} P^{q+3} / (48 Φ² (1+q)³)`. -/
lemma lower_algebra {c q P Φ D Q : ℝ} (hc : 0 < c) (hq : 0 < q) (hP : 0 < P) (hΦ : 0 < Φ)
    (hD : 0 ≤ D) (hQ : 1 / (12 * P ^ 2) ≤ Q) (hdet : Φ * Real.sqrt D ≤ π / 4) :
    lowerConst c * (q / (1 + q) ^ 3) * D / (Q * Real.sqrt Q) ≤
      q * P ^ (-q) *
        (c * Real.exp (-(1 / 4)) * P ^ (q + 3) / (48 * Φ ^ 2 * (1 + q) ^ 3)) := by
  have hm : 0 < 1 / (12 * P ^ 2) := by positivity
  have hQ0 : 0 < Q := hm.trans_le hQ
  have hs12 : 0 < Real.sqrt 12 := Real.sqrt_pos.2 (by norm_num)
  have hPP : P ^ (-q) * P ^ (q + 3) = P ^ 3 := by
    rw [← Real.rpow_add hP]
    norm_num
  have hsqrtQ : 1 / (Real.sqrt 12 * P) ≤ Real.sqrt Q := by
    rw [Real.le_sqrt (by positivity) hQ0.le]
    calc (1 / (Real.sqrt 12 * P)) ^ 2 = 1 / (12 * P ^ 2) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), one_pow]
      _ ≤ Q := hQ
  have hQQ : 1 / (12 * Real.sqrt 12 * P ^ 3) ≤ Q * Real.sqrt Q := by
    calc 1 / (12 * Real.sqrt 12 * P ^ 3) = 1 / (12 * P ^ 2) * (1 / (Real.sqrt 12 * P)) := by
          field_simp
      _ ≤ Q * Real.sqrt Q := mul_le_mul hQ hsqrtQ (by positivity) hQ0.le
  have hDle : D ≤ π ^ 2 / (16 * Φ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ Φ * Real.sqrt D := by positivity
    have h1 := pow_le_pow_left₀ h0 hdet 2
    rw [mul_pow, Real.sq_sqrt hD] at h1
    nlinarith
  have hc₁ := lowerConst_pos hc
  have hq1 : 0 < 1 + q := by linarith
  have hcq : 0 ≤ lowerConst c * (q / (1 + q) ^ 3) := by positivity
  calc lowerConst c * (q / (1 + q) ^ 3) * D / (Q * Real.sqrt Q)
      ≤ lowerConst c * (q / (1 + q) ^ 3) * (π ^ 2 / (16 * Φ ^ 2)) /
          (1 / (12 * Real.sqrt 12 * P ^ 3)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hDle hcq) (by positivity) hQQ
    _ = q * (P ^ (-q) * P ^ (q + 3)) * (c * Real.exp (-(1 / 4))) /
          (48 * Φ ^ 2 * (1 + q) ^ 3) := by
        rw [hPP, lowerConst]
        field_simp
        ring
    _ = _ := by ring

end Sharp

/-- For a regularized pair, `N_q - c₁ q/(1+q)³ σ` is convex along the line of projections, where
`c₁` is given in terms of a constant `c` for which the bound of Lemma 6.2 holds. -/
theorem IsRegular.lineConvex_lowerConst {c : ℝ} (hc : 0 < c)
    (hsd : ∀ G : ℝ × ℝ → ℝ, IsNiceDensity G → ∀ r : ℝ, 0 < r →
      Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2 → ∀ b : ℝ,
      c * (secMoment G 0 0 ^ 2 / G 0 ^ 2) *
        Real.log (secMoment G 0 0 / secMoment G 0 r) ^ 2 / r ≤
        localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b)
    {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ} (hq : 0 < q) :
    LineConvex q (Sharp.lowerConst c * (q / (1 + q) ^ 3)) F := by
  have hE := hF.isEvenLogConcaveDensity
  set a := planarMoment F 2 0
  set b := planarMoment F 1 1
  set d := planarMoment F 0 2
  set c₁ := Sharp.lowerConst c * (q / (1 + q) ^ 3) with hc₁
  have hP : ∀ t, 0 < lineDensity F t 0 := hE.lineDensity_zero_pos
  have hQge : ∀ t, 1 / (12 * lineDensity F t 0 ^ 2) ≤ a + 2 * t * b + t ^ 2 * d := fun t => by
    rw [← hE.integral_sq_lineDensity]; exact hE.integral_sq_lineDensity_ge t
  have hQpos : ∀ t, 0 < a + 2 * t * b + t ^ 2 * d := fun t =>
    lt_of_lt_of_le (by have := hP t; positivity) (hQge t)
  have hfun : (fun t => entropyPow q (lineDensity F t) - c₁ * stdDev (lineDensity F t)) =
      fun t => entropyPow q (lineDensity F t) - c₁ * Real.sqrt (a + 2 * t * b + t ^ 2 * d) := by
    funext t; rw [hE.stdDev_lineDensity]
  unfold LineConvex
  rw [hfun]
  refine hF.goodFamily.convexOn_entropyPow_sub hq
    (fun t => DefMain.hasDerivAt_mul_sqrt_quad c₁ a b d (hQpos t))
    (fun t => DefMain.hasDerivAt_mul_div_sqrt_quad c₁ a b d (hQpos t)) fun t => ?_
  -- the second derivative of `N_q` at `t`
  have hN := hF.isNiceDensity_shear t
  have hS := hF.sectionData t
  have e : lineDensity F t = secMoment (shear t F) 0 :=
    funext fun z => (secMoment_shear F t z).symm
  have h1 : ∫ z, secMoment (shear t F) 0 z = 1 := by
    rw [← e]; exact hE.integral_lineDensity t
  have hΦ : shear t F 0 = F 0 := by simp [shear]; rfl
  have hP0 : secMoment (shear t F) 0 0 = lineDensity F t 0 := secMoment_shear F t 0
  have hB : ∀ r : ℝ, 0 < r → ∀ b : ℝ, Sharp.dropRemainder c (shear t F) r ≤
      localForm (secMoment (shear t F) 0) (secMoment (shear t F) 1) (secMoment (shear t F) 2)
        r b :=
    fun r hr b => Sharp.dropRemainder_le_localForm hc.le hN (hsd _ hN) hr b
  have hvg := varGap_ge hq hS hN.isLogConcave_secMoment_zero hN.secMoment_zero_even
    hN.secMoment_one_odd hN.secMoment_two_even (Sharp.continuousOn_dropRemainder c hN)
    (fun r hr => Sharp.dropRemainder_nonneg hc.le _ hr) hB
  have hR := Sharp.integrated_dropRemainder hN hS h1 hq hc.le hB
  rw [hΦ] at hR
  have hNge : (lineDensity F t 0)⁻¹ ≤ entropyPow q (lineDensity F t) := by
    have hlc := hE.lineDensity_isLogConcave t
    have hev := hE.lineDensity_even t
    have hint := hE.integrable_lineDensity t
    exact inv_le_entropyPow hq (hP t) (hE.lineDensity_nonneg t) (hlc.le_zero_of_even hev) hint
      (hE.integral_lineDensity t) (hlc.integrable_rpow hev hint hq)
      (hlc.integrable_negMulLog hev hint)
  have hΦpos : 0 < F 0 := by rw [← hΦ]; exact hN.pos 0
  have hdet := hF.det_bound
  have halg := Sharp.lower_algebra hc hq (hP t) hΦpos hE.det_pos.le (hQge t) hdet
  refine halg.trans ?_
  rw [e, secondVar1_eq hq hS h1]
  rw [e] at hNge
  have hP' : 0 < secMoment (shear t F) 0 0 := hP0 ▸ hP t
  have hI : 0 < ∫ z, secMoment (shear t F) 0 z ^ q := by
    rw [← e]; exact DefMain.integral_rpow_lineDensity_pos hE hq t
  have hq1 : 0 < 1 + q := by linarith
  refine DefMain.second_lower_aux hq hP' hI hNge (by positivity) hR hvg (fun hq1 => ?_)
    (fun hq1 => ?_)
  · rw [entropyPow, ite_eq_right hq1]
  · subst hq1
    simp only [Real.rpow_one]
    exact h1

/-- **Theorem 1.2**, lower bound: there is an absolute constant `c₁ > 0` such that
`c₁ q / (1 + q)³` is a curvature constant for every `0 < q < ∞`. -/
theorem exists_isCurvatureConst :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ q : ℝ, 0 < q → IsCurvatureConst q (c₁ * (q / (1 + q) ^ 3)) := by
  obtain ⟨c, hc, hsd⟩ := small_drop
  exact ⟨Sharp.lowerConst c, Sharp.lowerConst_pos hc,
    fun q hq F hF => hF.lineConvex_lowerConst hc hsd hq⟩

/-- **Theorem 1.2**, lower bound: `C_q ≳ q / (1 + q)³`, as a deficit bound in every dimension. -/
theorem exists_isDeficitConst :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ q : ℝ, 0 < q → IsDeficitConst q (c₁ * (q / (1 + q) ^ 3)) := by
  obtain ⟨c₁, hc₁, h⟩ := exists_isCurvatureConst
  exact ⟨c₁, hc₁, fun q hq => (h q hq).isDeficitConst hq⟩

end BNT
