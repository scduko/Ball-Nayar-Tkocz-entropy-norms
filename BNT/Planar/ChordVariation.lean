/-
# The second variation for a chord body (Section 8.1)

For the uniform law on a chord body, `N_q(Z + t Y)` is differentiable near `t = 0`, its derivative
is differentiable at `0`, and
`N_q''(0) / (q N_q(0)) = -Cov_w(g', f') = (E_w g')² - E_w[g' f']`,
where `f(z) = -g(-z)` is the lower boundary and `w = p^q / ∫ p^q`. This is the covariance
identity (8.3), obtained by following the upper endpoint of each vertical chord under the shear
`(u, y) ↦ (u + t y, y)`.

The proof is in the files `BNT/Planar/ChordVariation/*.lean`, for a slope `a` which is
nonincreasing and bounded on the whole line. Here we reduce to that case by extending the slope
by constants outside `[-R, R]`.
-/
import BNT.Planar.ChordBody
import BNT.Planar.ChordVariation.Global

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

/-- The slope `a`, extended by constants outside `[-R, R]`. -/
noncomputable def extSlope (R : ℝ) (a : ℝ → ℝ) (x : ℝ) : ℝ := a (max (-R) (min x R))

/-- The upper boundary with the extended slope. -/
noncomputable def extBoundary (R : ℝ) (a g : ℝ → ℝ) (z : ℝ) : ℝ :=
  g 0 + ∫ s in (0 : ℝ)..z, extSlope R a s

variable {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}

lemma clamp_mem (hR : 0 < R) (x : ℝ) : max (-R) (min x R) ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma extSlope_eq {x : ℝ} (hx : x ∈ Icc (-R) R) : extSlope R a x = a x := by
  rw [extSlope, min_eq_left hx.2, max_eq_right hx.1]

lemma extBoundary_eq (hK : IsChordBody K R a g) {z : ℝ} (hz : z ∈ Icc (-R) R) :
    extBoundary R a g z = g z := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith [hK.R_pos], hK.R_pos.le⟩
  rw [extBoundary, hK.g_eq z hz]
  congr 1
  exact intervalIntegral.integral_congr fun s hs => extSlope_eq (uIcc_subset_Icc h0 hz hs)

lemma neg_mem_Icc {z : ℝ} (hz : z ∈ Icc (-R) R) : -z ∈ Icc (-R) R :=
  ⟨neg_le_neg hz.2, by linarith [hz.1]⟩

lemma halfChord_ext (hK : IsChordBody K R a g) {z : ℝ} (hz : z ∈ Icc (-R) R) :
    halfChord (extBoundary R a g) z = halfChord g z := by
  rw [halfChord, halfChord, extBoundary_eq hK hz, extBoundary_eq hK (neg_mem_Icc hz)]

lemma chordSet_ext (hK : IsChordBody K R a g) : chordSet R (extBoundary R a g) = chordSet R g := by
  ext p
  simp only [chordSet, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [extBoundary_eq hK h1, extBoundary_eq hK (neg_mem_Icc h1)] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [← extBoundary_eq hK h1, ← extBoundary_eq hK (neg_mem_Icc h1)] at h2
    exact ⟨h1, h2⟩

/-- A chord body gives global chord data, after extending the slope by constants. -/
lemma setup_ext (hK : IsChordBody K R a g) :
    Setup R (max |a (-R)| |a R| + 1) (extSlope R a) (extBoundary R a g) := by
  have hR := hK.R_pos
  have hRm : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hRm' : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have h0 : extBoundary R a g 0 = g 0 := by simp [extBoundary]
  refine ⟨hR, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact hK.anti (clamp_mem hR x) (clamp_mem hR y) (max_le_max le_rfl (min_le_min hxy le_rfl))
  · intro s
    have h1 : a R ≤ extSlope R a s := hK.anti (clamp_mem hR s) hRm (clamp_mem hR s).2
    have h2 : extSlope R a s ≤ a (-R) := hK.anti hRm' (clamp_mem hR s) (clamp_mem hR s).1
    have h3 := abs_le_max_abs_abs h1 h2
    rw [max_comm] at h3
    linarith
  · intro z
    rw [h0, extBoundary]
  · rw [extBoundary_eq hK hRm, extBoundary_eq hK hRm']
    exact hK.g_end
  · rw [h0]
    exact hK.g_zero_pos

/-- The area of a chord body is `4 ∫₀^R ℓ`: a proof from the description of the chords by global
chord data. -/
theorem volume_eq_of_isChordBody (hK : IsChordBody K R a g) :
    (volume K).toReal = 4 * ∫ r in (0 : ℝ)..R, halfChord g r := by
  have hs := setup_ext hK
  have hR := hK.R_pos
  set L : ℝ → ℝ := fun x => extBoundary R a g x + extBoundary R a g (-x) with hL
  have hcont : Continuous L := hs.continuous_g.add (hs.continuous_g.comp continuous_neg)
  have heven : ∀ x, L (-x) = L x := fun x => by simp only [hL, neg_neg, add_comm]
  have h1 : ∫ x in (-R)..0, L x = ∫ x in (0 : ℝ)..R, L x := by
    have h2 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) L
    simp only [heven, neg_zero] at h2
    exact h2.symm
  have h3 : ∫ x in (0 : ℝ)..R, L x = 2 * ∫ r in (0 : ℝ)..R, halfChord g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hR.le] at hx
    have hx' : x ∈ Icc (-R) R := ⟨by linarith [hx.1], hx.2⟩
    simp only [hL]
    rw [← halfChord_ext hK hx', halfChord]
    ring
  rw [hs.volume_eq (hK.K_eq.trans (chordSet_ext hK).symm),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R), h1, h3]
  ring

/-- The density of the first coordinate of a uniform point of a chord body: a proof from the
description of the chords by global chord data. -/
theorem lineDensity_zero_of_isChordBody (hK : IsChordBody K R a g) (z : ℝ) :
    lineDensity (uniformDensity K) 0 z =
      (Icc (-R) R).indicator (fun z => 2 * halfChord g z / (volume K).toReal) z := by
  have hs := setup_ext hK
  have h0 : |(0 : ℝ)| * (max |a (-R)| |a R| + 1) < 1 := by simp
  have hZ : ∀ x, Zinv (extBoundary R a g) 0 x = x := fun x => by
    have h1 := hs.Zinv_Zmap h0 x
    simpa only [Zmap, zero_mul, add_zero] using h1
  rw [hs.lineDensity_eq h0 (hK.K_eq.trans (chordSet_ext hK).symm), hZ, hZ]
  by_cases hz : z ∈ Icc (-R) R
  · rw [indicator_of_mem hz, max_eq_left (hs.chord_nonneg (abs_le.2 hz)), ← halfChord_ext hK hz,
      halfChord]
    ring
  · rw [indicator_of_notMem hz, max_eq_right, mul_zero]
    refine hs.chord_nonpos ?_
    by_contra hc
    rw [not_le] at hc
    exact hz (abs_le.1 hc.le)

end ChordVar

open ChordVar in
/-- **The covariance identity (8.3)** for a chord body. With `ℓ` the half-chord and
`W = ∫ ℓ^q`, the function `t ↦ N_q(Z + t Y)` has a derivative `N'` near `0`, and `N'` has
derivative `q N_q(Z) ((∫ ℓ^q a / W)² - ∫ ℓ^q(z) a(z) a(-z) dz / W)` at `0`. -/
theorem IsChordBody.second_variation {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) {q : ℝ} (hq : 0 < q) :
    ∃ N' : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => entropyPow q (lineDensity (uniformDensity K) t)) (N' t) t) ∧
      HasDerivAt N' (q * entropyPow q (lineDensity (uniformDensity K) 0) *
        (((∫ z in (-R)..R, halfChord g z ^ q * a z) / ∫ z in (-R)..R, halfChord g z ^ q) ^ 2 -
          (∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z))) /
            ∫ z in (-R)..R, halfChord g z ^ q)) 0 := by
  obtain ⟨N', h1, h2⟩ := (setup_ext hK).second_variation (hK.K_eq.trans (chordSet_ext hK).symm) hq
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith [hK.R_pos])
  have e1 : ∫ z in (-R)..R, halfChord g z ^ q * a z =
      ∫ z in (-R)..R, halfChord (extBoundary R a g) z ^ q * extSlope R a z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [hI] at hz
    simp only [halfChord_ext hK hz, extSlope_eq hz]
  have e2 : ∫ z in (-R)..R, halfChord g z ^ q =
      ∫ z in (-R)..R, halfChord (extBoundary R a g) z ^ q := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [hI] at hz
    simp only [halfChord_ext hK hz]
  have e3 : ∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z)) =
      ∫ z in (-R)..R,
        halfChord (extBoundary R a g) z ^ q * (extSlope R a z * extSlope R a (-z)) := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [hI] at hz
    simp only [halfChord_ext hK hz, extSlope_eq hz, extSlope_eq (neg_mem_Icc hz)]
  refine ⟨N', h1, ?_⟩
  rw [e1, e2, e3]
  exact h2

end BNT
