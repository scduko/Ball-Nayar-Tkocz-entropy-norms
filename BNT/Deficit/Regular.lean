/-
# The deficit for regularized pairs

For a regularized pair, `t ↦ N_q(Z + tY) - c_q σ(Z + tY)` is convex: at each `t`,
`N_q'' ≥ q P_t³ e^{-3(q+3)/2} / (3 Φ² (q+3)²) ≥ c_q σ''`, where `P_t = p_t(0)` and
`Φ = F(0)`; the second inequality uses `σ'' = det Σ / σ³`, `σ² ≥ 1/(12 P_t²)` and
`Φ √(det Σ) ≤ π/4`.
-/
import BNT.Deficit.Calculus
import BNT.Deficit.Determinant
import BNT.Deficit.Integrated
import BNT.Deficit.VarGapRemainder
import BNT.RegularConvexity

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace DefMain

/-- The derivative of the quadratic `Q(s) = a + 2 s b + s² d`. -/
lemma hasDerivAt_quad (a b d t : ℝ) :
    HasDerivAt (fun s => a + 2 * s * b + s ^ 2 * d) (2 * b + 2 * t * d) t := by
  have := ((((hasDerivAt_id t).const_mul 2).mul_const b).const_add a).add
    ((hasDerivAt_pow 2 t).mul_const d)
  convert this using 1
  · funext s; simp only [Pi.add_apply, id_eq]
  · simp

/-- `(c √Q)' = c (b + t d) / √Q`. -/
lemma hasDerivAt_mul_sqrt_quad (c a b d : ℝ) {t : ℝ} (hQ : 0 < a + 2 * t * b + t ^ 2 * d) :
    HasDerivAt (fun s => c * Real.sqrt (a + 2 * s * b + s ^ 2 * d))
      (c * (b + t * d) / Real.sqrt (a + 2 * t * b + t ^ 2 * d)) t := by
  have h2 := ((hasDerivAt_quad a b d t).sqrt hQ.ne').const_mul c
  convert h2 using 1
  have hs : 0 < Real.sqrt (a + 2 * t * b + t ^ 2 * d) := Real.sqrt_pos.2 hQ
  field_simp

/-- `(c √Q)'' = c (a d - b²) / Q^{3/2}`. -/
lemma hasDerivAt_mul_div_sqrt_quad (c a b d : ℝ) {t : ℝ} (hQ : 0 < a + 2 * t * b + t ^ 2 * d) :
    HasDerivAt (fun s => c * (b + s * d) / Real.sqrt (a + 2 * s * b + s ^ 2 * d))
      (c * (a * d - b ^ 2) /
        ((a + 2 * t * b + t ^ 2 * d) * Real.sqrt (a + 2 * t * b + t ^ 2 * d))) t := by
  have hs : 0 < Real.sqrt (a + 2 * t * b + t ^ 2 * d) := Real.sqrt_pos.2 hQ
  have hnum : HasDerivAt (fun s => c * (b + s * d)) (c * d) t := by
    convert (((hasDerivAt_id t).mul_const d).const_add b).const_mul c using 1
    · funext s; simp only [id_eq]
    · ring
  have h2 := hnum.div ((hasDerivAt_quad a b d t).sqrt hQ.ne') hs.ne'
  convert h2 using 1
  have hsq := Real.sq_sqrt hQ.le
  generalize Real.sqrt (a + 2 * t * b + t ^ 2 * d) = S at hs hsq ⊢
  rw [← hsq]
  field_simp
  linear_combination (-(c * d)) * hsq

/-- The algebraic core of the regular case: with `Q ≥ 1/(12 P²)` and `Φ² D ≤ π²/16`,
`c_q D / Q^{3/2} ≤ q P^{-q} · P^{q+3} e^{-3(q+3)/2} / (3 Φ² (q+3)²)`. -/
lemma deficit_algebra {q P Φ D Q : ℝ} (hq : 0 < q) (hP : 0 < P) (hΦ : 0 < Φ) (hD : 0 ≤ D)
    (hQ : 1 / (12 * P ^ 2) ≤ Q) (hdet : Φ * Real.sqrt D ≤ π / 4) :
    deficitConst q * D / (Q * Real.sqrt Q) ≤
      q * P ^ (-q) * (P ^ (q + 3) * Real.exp (-(3 * (q + 3) / 2)) / (3 * Φ ^ 2 * (q + 3) ^ 2)) := by
  have hm : 0 < 1 / (12 * P ^ 2) := by positivity
  have hQ0 : 0 < Q := hm.trans_le hQ
  have h12 : (12 : ℝ) ^ (3 / 2 : ℝ) = 12 * Real.sqrt 12 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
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
  have hc := deficitConst_pos hq
  calc deficitConst q * D / (Q * Real.sqrt Q)
      ≤ deficitConst q * (π ^ 2 / (16 * Φ ^ 2)) / (1 / (12 * Real.sqrt 12 * P ^ 3)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hDle hc.le) (by positivity) hQQ
    _ = q * (P ^ (-q) * P ^ (q + 3)) * Real.exp (-(3 * (q + 3) / 2)) /
          (3 * Φ ^ 2 * (q + 3) ^ 2) := by
        rw [hPP, deficitConst, h12]
        field_simp
    _ = _ := by ring

/-- The lower bound `N_q'' ≥ q P^{-q} R₀` from `varGap ≥ I R`, `R ≥ R₀` and `N_q ≥ 1/P`. -/
lemma second_lower_aux {q N I V R R₀ P : ℝ} (hq : 0 < q) (hP : 0 < P) (hI : 0 < I)
    (hNge : P⁻¹ ≤ N) (hR₀ : 0 ≤ R₀) (hR : R₀ ≤ R) (hvg : I * R ≤ V)
    (hN : q ≠ 1 → N = I ^ (1 - q)⁻¹) (hI1 : q = 1 → I = 1) :
    q * P ^ (-q) * R₀ ≤ N * (q * V) / (if q = 1 then 1 else I ^ 2) := by
  have hN0 : 0 ≤ N := (inv_pos.2 hP).le.trans hNge
  by_cases hq1 : q = 1
  · subst hq1
    have hI' := hI1 rfl
    subst hI'
    rw [ite_eq_left rfl, div_one, Real.rpow_neg_one, one_mul, one_mul]
    exact mul_le_mul hNge (hR.trans (by simpa using hvg)) hR₀ hN0
  · rw [ite_eq_right hq1]
    have hNI : N / I = N ^ q := by
      rw [hN hq1, ← Real.rpow_mul hI.le, ← Real.rpow_sub_one hI.ne']
      congr 1
      have : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
      field_simp
      ring
    have hPN : P ^ (-q) ≤ N / I := by
      rw [hNI, Real.rpow_neg hP.le, ← Real.inv_rpow hP.le]
      exact Real.rpow_le_rpow (inv_pos.2 hP).le hNge hq.le
    calc q * P ^ (-q) * R₀ ≤ q * (N / I) * R₀ := by gcongr
      _ = N * q * (I * R₀) / I ^ 2 := by field_simp
      _ ≤ N * (q * V) / I ^ 2 := by
          rw [mul_assoc N]
          gcongr
          exact (mul_le_mul_of_nonneg_left hR hI.le).trans hvg

/-- `∫ ℓ^q > 0` for the line density `ℓ` of an even log-concave probability density. -/
lemma integral_rpow_lineDensity_pos {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) {q : ℝ}
    (hq : 0 < q) (t : ℝ) : 0 < ∫ z, lineDensity F t z ^ q := by
  have hnn : ∀ z, 0 ≤ lineDensity F t z ^ q :=
    fun z => Real.rpow_nonneg (hF.lineDensity_nonneg t z) q
  have hint := (hF.lineDensity_isLogConcave t).integrable_rpow (hF.lineDensity_even t)
    (hF.integrable_lineDensity t) hq
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 => ?_)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0.symm
  have h : ∫ z, lineDensity F t z = 0 := by
    rw [integral_congr_ae (g := 0) (hae.mono fun z hz =>
      (Real.rpow_eq_zero (hF.lineDensity_nonneg t z) hq.ne').1 hz)]
    simp
  rw [hF.integral_lineDensity t] at h
  exact one_ne_zero h

end DefMain

theorem IsRegular.convexOn_entropyPow_sub_stdDev {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ}
    (hq : 0 < q) :
    ConvexOn ℝ univ
      (fun t => entropyPow q (lineDensity F t) - deficitConst q * stdDev (lineDensity F t)) := by
  have hE := hF.isEvenLogConcaveDensity
  set a := planarMoment F 2 0
  set b := planarMoment F 1 1
  set d := planarMoment F 0 2
  set c := deficitConst q
  have hP : ∀ t, 0 < lineDensity F t 0 := hE.lineDensity_zero_pos
  have hQge : ∀ t, 1 / (12 * lineDensity F t 0 ^ 2) ≤ a + 2 * t * b + t ^ 2 * d := fun t => by
    rw [← hE.integral_sq_lineDensity]; exact hE.integral_sq_lineDensity_ge t
  have hQpos : ∀ t, 0 < a + 2 * t * b + t ^ 2 * d := fun t =>
    lt_of_lt_of_le (by have := hP t; positivity) (hQge t)
  have hfun : (fun t => entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t)) =
      fun t => entropyPow q (lineDensity F t) - c * Real.sqrt (a + 2 * t * b + t ^ 2 * d) := by
    funext t; rw [hE.stdDev_lineDensity]
  rw [hfun]
  refine hF.goodFamily.convexOn_entropyPow_sub hq
    (fun t => DefMain.hasDerivAt_mul_sqrt_quad c a b d (hQpos t))
    (fun t => DefMain.hasDerivAt_mul_div_sqrt_quad c a b d (hQpos t)) fun t => ?_
  -- the second derivative of `N_q` at `t`
  have hN := hF.isNiceDensity_shear t
  have hS := hF.sectionData t
  have e : lineDensity F t = secMoment (shear t F) 0 :=
    funext fun z => (secMoment_shear F t z).symm
  have h1 : ∫ z, secMoment (shear t F) 0 z = 1 := by
    rw [← e]; exact hE.integral_lineDensity t
  have hΦ : shear t F 0 = F 0 := by simp [shear]; rfl
  have hP0 : secMoment (shear t F) 0 0 = lineDensity F t 0 := secMoment_shear F t 0
  have hvg := varGap_ge hq hS hN.isLogConcave_secMoment_zero hN.secMoment_zero_even
    hN.secMoment_one_odd hN.secMoment_two_even (continuousOn_localRemainder hN)
    (fun r hr => localRemainder_nonneg hN hr) (fun r hr b => local_bound_remainder hN hr b)
  have hR := integrated_remainder hN hS h1 hq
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
  have halg := DefMain.deficit_algebra hq (hP t) hΦpos hE.det_pos.le (hQge t) hdet
  refine halg.trans ?_
  rw [e, secondVar1_eq hq hS h1]
  rw [e] at hNge
  have hP' : 0 < secMoment (shear t F) 0 0 := hP0 ▸ hP t
  have hI : 0 < ∫ z, secMoment (shear t F) 0 z ^ q := by
    rw [← e]; exact DefMain.integral_rpow_lineDensity_pos hE hq t
  refine DefMain.second_lower_aux hq hP' hI hNge (by positivity) hR hvg (fun hq1 => ?_)
    (fun hq1 => ?_)
  · rw [entropyPow, ite_eq_right hq1]
  · subst hq1
    simp only [Real.rpow_one]
    exact h1

end BNT
