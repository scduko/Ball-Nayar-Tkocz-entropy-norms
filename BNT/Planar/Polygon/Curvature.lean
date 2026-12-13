/-
# The curvature bound for chord bodies: the dictionary (Section 8.4)

For the uniform law on a chord body `K` with half-chord `ℓ`, the density of the first coordinate
`Z` is `p = 2ℓ/|K|` on `[-R, R]`. We express `∫ p^q`, the Shannon entropy and the variance of
`Z` through integrals of `ℓ` over `[0, R]`, pass to the normalized half-chord
`ℓ̃(r) = ℓ(λ r)/ℓ(0)`, `λ = |K|/(4 ℓ(0))`, and deduce from the chord bound (8.4), the
determinant bound and Lemma 8.2 the inequality
`min Γ_q · det Σ / (Var Z)^{3/2} ≤ q N_q(Z) (ℓ(0)^{q+1}/((q+1) ∫₀^R ℓ^q))²`, which is (8.6) with
its right side bounded below by `min Γ_q` (Lemma 8.2) and `N_q''(0)` replaced by the lower bound
of (8.4).
-/
import BNT.Planar.ChordBody
import BNT.Planar.SquareComparison
import BNT.Planar.Polygon.Concave
import BNT.Planar.Polygon.Normalize
import BNT.Deficit.Determinant

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Polygon

lemma halfChord_neg (g : ℝ → ℝ) (z : ℝ) : halfChord g (-z) = halfChord g z := by
  simp only [halfChord, neg_neg, add_comm]

lemma halfChord_zero (g : ℝ → ℝ) : halfChord g 0 = g 0 := by
  simp [halfChord]

/-- The integral over the line of an even function supported in `[-R, R]`. -/
lemma integral_indicator_Icc_even {R : ℝ} (hR : 0 ≤ R) {H : ℝ → ℝ} (hev : ∀ z, H (-z) = H z)
    (hH : IntervalIntegrable H volume 0 R) :
    ∫ z, (Icc (-R) R).indicator H z = 2 * ∫ r in (0 : ℝ)..R, H r := by
  have hH' : IntervalIntegrable H volume (-R) 0 := by
    have h2 := (IntervalIntegrable.iff_comp_neg eNorm_ne_top).1 hH.symm
    simpa [hev] using h2
  have e : ∫ x in -R..0, H x = ∫ x in (0 : ℝ)..R, H x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) H
    simp only [hev, neg_zero] at h
    exact h.symm
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hH' hH, e]
  ring

/-- Moments of the uniform density on a measurable set. -/
lemma planarMoment_uniformDensity {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (i j : ℕ) :
    planarMoment (uniformDensity K) i j = (volume K).toReal⁻¹ * ∫ x in K, x.1 ^ i * x.2 ^ j := by
  have e : (fun x : ℝ × ℝ => x.1 ^ i * x.2 ^ j * uniformDensity K x) =
      K.indicator (fun x => x.1 ^ i * x.2 ^ j * (volume K).toReal⁻¹) := by
    funext x
    by_cases hx : x ∈ K
    · rw [uniformDensity, indicator_of_mem hx, indicator_of_mem hx]
    · rw [uniformDensity, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [planarMoment, e, integral_indicator hK, integral_mul_const, mul_comm]

section ChordBody

variable {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ} (hK : IsChordBody K R a g)
include hK

lemma zero_mem_Icc : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [hK.R_pos], hK.R_pos.le⟩

/-- The upper boundary of a chord body is concave. -/
lemma concaveOn_g : ConcaveOn ℝ (Icc (-R) R) g :=
  concaveOn_of_integral_antitoneOn (zero_mem_Icc hK) hK.anti hK.g_eq

/-- The upper boundary of a chord body is continuous. -/
lemma continuousOn_g : ContinuousOn g (Icc (-R) R) := by
  have hle : -R ≤ R := by linarith [hK.R_pos]
  have hint : IntervalIntegrable a volume (-R) R :=
    (hK.anti.mono (by rw [uIcc_of_le hle])).intervalIntegrable
  have h := intervalIntegral.continuousOn_primitive_interval' hint (a := 0)
    (by rw [uIcc_of_le hle]; exact zero_mem_Icc hK)
  rw [uIcc_of_le hle] at h
  exact (continuousOn_const.add h).congr fun z hz => hK.g_eq z hz

lemma concaveOn_halfChord : ConcaveOn ℝ (Icc (-R) R) (halfChord g) := by
  have hg := concaveOn_g hK
  refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
  have h1 := hg.2 hx hy hs ht hst
  have h2 := hg.2 (x := -x) (y := -y) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ hs ht hst
  simp only [smul_eq_mul, halfChord] at *
  have e : -(s * x + t * y) = s * -x + t * -y := by ring
  rw [e]
  linarith

lemma continuousOn_halfChord : ContinuousOn (halfChord g) (Icc (-R) R) := by
  have hg := continuousOn_g hK
  have h2 : ContinuousOn (fun z => g (-z)) (Icc (-R) R) :=
    hg.comp continuous_neg.continuousOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  exact (hg.add h2).div_const 2

/-- The half-chord is nonincreasing on `[0, R]`: it is even and concave. -/
lemma antitoneOn_halfChord : AntitoneOn (halfChord g) (Icc 0 R) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (hx.1.trans hxy) with hy0 | hy0
  · have hx0 : x = 0 := le_antisymm (hy0 ▸ hxy) hx.1
    rw [hx0, ← hy0]
  have hmy : -y ∈ Icc (-R) R := ⟨by linarith [hy.2], by linarith [hy.2]⟩
  have hy' : y ∈ Icc (-R) R := ⟨by linarith [hy.2], hy.2⟩
  have hs : 0 ≤ (y - x) / (2 * y) := div_nonneg (by linarith) (by positivity)
  have ht : 0 ≤ (y + x) / (2 * y) := div_nonneg (by linarith [hx.1]) (by positivity)
  have hst : (y - x) / (2 * y) + (y + x) / (2 * y) = 1 := by
    field_simp
    ring
  have hc := (concaveOn_halfChord hK).2 hmy hy' hs ht hst
  rw [halfChord_neg] at hc
  simp only [smul_eq_mul] at hc
  have e1 : (y - x) / (2 * y) * -y + (y + x) / (2 * y) * y = x := by
    field_simp
    ring
  have e2 : (y - x) / (2 * y) * halfChord g y + (y + x) / (2 * y) * halfChord g y =
      halfChord g y := by
    field_simp
    ring
  rw [e1, e2] at hc
  exact hc

lemma halfChord_R : halfChord g R = 0 := by
  rw [halfChord, hK.g_end, zero_div]

lemma volume_pos : 0 < (volume K).toReal := by
  obtain ⟨-, hcomp, hint, -⟩ := hK.isSymmConvexBody
  have h1 : 0 < volume K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hint) (measure_mono interior_subset)
  exact ENNReal.toReal_pos h1.ne' hcomp.measure_lt_top.ne

/-- The half-chord of a chord body, with `λ = |K|/(4 ℓ(0))`. -/
lemma isHalfChord :
    IsHalfChord (halfChord g) R (g 0) ((volume K).toReal / (4 * g 0)) where
  R_pos := hK.R_pos
  h_pos := hK.g_zero_pos
  lam_pos := div_pos (volume_pos hK) (by have := hK.g_zero_pos; positivity)
  cont := (continuousOn_halfChord hK).mono (Icc_subset_Icc (by linarith [hK.R_pos]) le_rfl)
  conc := (concaveOn_halfChord hK).subset (Icc_subset_Icc (by linarith [hK.R_pos]) le_rfl)
    (convex_Icc _ _)
  anti := antitoneOn_halfChord hK
  zero := halfChord_zero g
  right := halfChord_R hK
  integral := by
    have h1 := hK.volume_eq
    have h2 := hK.g_zero_pos.ne'
    field_simp
    linarith

/-- `∫ p^q = 2 (2/|K|)^q ∫₀^R ℓ^q` for the density `p` of the first coordinate. -/
lemma integral_lineDensity_rpow {q : ℝ} (hq : 0 < q) :
    ∫ z, lineDensity (uniformDensity K) 0 z ^ q =
      2 * ((2 / (volume K).toReal) ^ q * ∫ r in (0 : ℝ)..R, halfChord g r ^ q) := by
  have H := isHalfChord hK
  have hvol := volume_pos hK
  have e : (fun z => lineDensity (uniformDensity K) 0 z ^ q) =
      (Icc (-R) R).indicator (fun z => (2 * halfChord g z / (volume K).toReal) ^ q) := by
    funext z
    rw [hK.lineDensity_zero z]
    by_cases hz : z ∈ Icc (-R) R
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, Real.zero_rpow hq.ne']
  have hint : IntervalIntegrable (fun z => (2 * halfChord g z / (volume K).toReal) ^ q)
      volume 0 R :=
    (((continuousOn_const.mul H.cont).div_const _).rpow_const
      fun _ _ => Or.inr hq.le).intervalIntegrable_of_Icc hK.R_pos.le
  rw [e, integral_indicator_Icc_even hK.R_pos.le (fun z => by rw [halfChord_neg]) hint]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hK.R_pos.le] at hr
  rw [show 2 * halfChord g r / (volume K).toReal = 2 / (volume K).toReal * halfChord g r by ring,
    Real.mul_rpow (by positivity) (H.nonneg hr)]

/-- The Shannon entropy of the first coordinate:
`∫ -p log p = -(4/|K|) ∫₀^R ℓ log ℓ - log (2/|K|)`. -/
lemma integral_negMulLog_lineDensity :
    ∫ z, Real.negMulLog (lineDensity (uniformDensity K) 0 z) =
      -(4 / (volume K).toReal) * (∫ r in (0 : ℝ)..R, halfChord g r * Real.log (halfChord g r)) -
        Real.log (2 / (volume K).toReal) := by
  have H := isHalfChord hK
  have hvol := volume_pos hK
  have e : (fun z => Real.negMulLog (lineDensity (uniformDensity K) 0 z)) =
      (Icc (-R) R).indicator (fun z => Real.negMulLog (2 * halfChord g z / (volume K).toReal)) := by
    funext z
    rw [hK.lineDensity_zero z]
    by_cases hz : z ∈ Icc (-R) R
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, Real.negMulLog_zero]
  have hint : IntervalIntegrable
      (fun z => Real.negMulLog (2 * halfChord g z / (volume K).toReal)) volume 0 R :=
    (Real.continuous_negMulLog.comp_continuousOn
      ((continuousOn_const.mul H.cont).div_const _)).intervalIntegrable_of_Icc hK.R_pos.le
  rw [e, integral_indicator_Icc_even hK.R_pos.le (fun z => by rw [halfChord_neg]) hint]
  have e2 : (fun r => Real.negMulLog (2 * halfChord g r / (volume K).toReal)) =
      fun r => Real.negMulLog (2 / (volume K).toReal) * halfChord g r +
        -(2 / (volume K).toReal) * (halfChord g r * Real.log (halfChord g r)) := by
    funext r
    rw [show 2 * halfChord g r / (volume K).toReal = 2 / (volume K).toReal * halfChord g r by ring,
      Real.negMulLog_mul]
    simp only [Real.negMulLog]
    ring
  rw [e2, intervalIntegral.integral_add (H.intervalIntegrable.const_mul _)
    (H.intervalIntegrable_mul_log.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, H.integral]
  have hg0 := hK.g_zero_pos.ne'
  simp only [Real.negMulLog]
  field_simp
  ring

/-- The variance of the first coordinate: `Var Z = (4/|K|) ∫₀^R r² ℓ(r) dr`. -/
lemma planarMoment_two_zero_eq :
    planarMoment (uniformDensity K) 2 0 =
      4 / (volume K).toReal * ∫ r in (0 : ℝ)..R, r ^ 2 * halfChord g r := by
  have H := isHalfChord hK
  have hF := hK.isSymmConvexBody.isEvenLogConcaveDensity
  have h0 := hF.integral_sq_lineDensity 0
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h0
  rw [← h0]
  have e : (fun s => s ^ 2 * lineDensity (uniformDensity K) 0 s) =
      (Icc (-R) R).indicator (fun z => z ^ 2 * (2 * halfChord g z / (volume K).toReal)) := by
    funext z
    rw [hK.lineDensity_zero z]
    by_cases hz : z ∈ Icc (-R) R
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
  have hint : IntervalIntegrable
      (fun z => z ^ 2 * (2 * halfChord g z / (volume K).toReal)) volume 0 R :=
    (((continuous_id.pow 2).continuousOn).mul
      ((continuousOn_const.mul H.cont).div_const _)).intervalIntegrable_of_Icc hK.R_pos.le
  rw [e, integral_indicator_Icc_even hK.R_pos.le
    (fun z => by rw [halfChord_neg]; ring) hint, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  ring

/-- **The curvature bound** ((8.6) combined with Lemma 8.2) in terms of the chord bound (8.4):
for a chord body satisfying the
determinant bound, `min Γ_q · det Σ / (Var Z)^{3/2}` is at most `q N_q(Z)` times the square of
`ℓ(0)^{q+1}/((q+1) ∫₀^R ℓ^q)`. -/
theorem curvature_bound {q : ℝ} (hq : 0 < q)
    (hdet : (∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2 ≤
      (volume K).toReal ^ 4 / 144) :
    planarConst q * ((planarMoment (uniformDensity K) 2 0 * planarMoment (uniformDensity K) 0 2 -
          planarMoment (uniformDensity K) 1 1 ^ 2) /
        (planarMoment (uniformDensity K) 2 0 * √(planarMoment (uniformDensity K) 2 0))) ≤
      q * entropyPow q (lineDensity (uniformDensity K) 0) *
        (g 0 ^ (q + 1) / ((q + 1) * ∫ r in (0 : ℝ)..R, halfChord g r ^ q)) ^ 2 := by
  have H := isHalfChord hK
  have hvol := volume_pos hK
  have hg0 := hK.g_zero_pos
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (volume K).toReal / (4 * g 0) := ⟨_, rfl⟩
  rw [← hlam] at H
  have hvol_eq : (volume K).toReal = 4 * lam * g 0 := by
    rw [hlam]
    field_simp
  have c1 := H.norm_concaveOn
  have c2 := H.norm_antitoneOn
  have c3 := H.norm_zero
  have c4 := H.norm_right
  have c5 := H.norm_integral
  have hpc := planarConst_le_chord hq H.norm_R_pos c1 c2 c3 c4 c5
  have hn1 := one_le_chordPow hq H.norm_R_pos c1 c2 c3 c4 c5
  have hV1 := one_le_three_mul_chordVariance H.norm_R_pos c1 c2 c3 c4 c5
  have hA0 : 0 ≤ ∫ r in (0 : ℝ)..R / lam, (halfChord g (lam * r) / g 0) ^ q :=
    intervalIntegral.integral_nonneg H.norm_R_pos.le fun r hr =>
      Real.rpow_nonneg (div_nonneg (H.nonneg (H.mul_mem hr)) hg0.le) q
  have hnpos : 0 < chordPow q (R / lam) (fun r => halfChord g (lam * r) / g 0) :=
    lt_of_lt_of_le one_pos hn1
  have hrpow := chordPow_rpow hnpos c5 hA0
  have hApos : 0 < ∫ r in (0 : ℝ)..R / lam, (halfChord g (lam * r) / g 0) ^ q := by
    refine lt_of_le_of_ne hA0 fun h0 => ?_
    have hpos := Real.rpow_pos_of_pos hnpos (2 * q - 1)
    rw [hrpow] at hpos
    rw [← h0] at hpos
    simp at hpos
  have hB := H.norm_integral_rpow q
  have hVeq := H.norm_integral_sq
  have hl := H.lam_pos.ne'
  have hgq : g 0 ^ q ≠ 0 := (Real.rpow_pos_of_pos hg0 q).ne'
  have hB' : ∫ r in (0 : ℝ)..R, halfChord g r ^ q =
      lam * g 0 ^ q * ∫ r in (0 : ℝ)..R / lam, (halfChord g (lam * r) / g 0) ^ q := by
    rw [hB]
    field_simp
  rw [hrpow] at hpc
  have hmeas : MeasurableSet K := hK.isSymmConvexBody.2.1.measurableSet
  refine curvature_algebra hq (planarConst_pos hq).le hg0 H.lam_pos (lt_of_lt_of_le one_pos hV1)
    hnpos hApos hpc ?_ ?_ ?_ hB'
  · rw [planarMoment_two_zero_eq hK, hVeq, hvol_eq]
    field_simp
  · rw [planarMoment_uniformDensity hmeas, planarMoment_uniformDensity hmeas,
      planarMoment_uniformDensity hmeas]
    simp only [pow_zero, mul_one, one_mul, pow_one]
    have e : (volume K).toReal⁻¹ * (∫ x in K, x.1 ^ 2) * ((volume K).toReal⁻¹ * ∫ x in K, x.2 ^ 2) -
        ((volume K).toReal⁻¹ * ∫ x in K, x.1 * x.2) ^ 2 = ((volume K).toReal⁻¹) ^ 2 *
          ((∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2) := by
      ring
    rw [e]
    calc ((volume K).toReal⁻¹) ^ 2 *
          ((∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2)
        ≤ ((volume K).toReal⁻¹) ^ 2 * ((volume K).toReal ^ 4 / 144) :=
          mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = lam ^ 2 * g 0 ^ 2 / 9 := by
          rw [hvol_eq]
          field_simp
          ring
  · by_cases hq1 : q = 1
    · subst hq1
      simp only [entropyPow, chordPow, ↓reduceIte]
      rw [integral_negMulLog_lineDensity hK, H.norm_integral_log, hvol_eq]
      exact entropy_scaling_one hg0 H.lam_pos
    · simp only [entropyPow, chordPow, hq1, ↓reduceIte]
      rw [integral_lineDensity_rpow hK hq, hB', hvol_eq, ← mul_assoc]
      exact entropy_scaling_of_ne_one hq1 hg0 H.lam_pos hA0

end ChordBody

end Polygon

end BNT
