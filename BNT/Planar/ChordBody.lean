/-
# Chord bodies (Section 8.1)

A centrally symmetric convex body in the plane whose vertical chords are the intervals
`[-g(-z), g(z)]`, `|z| ≤ R`, where the upper boundary `g` is concave with bounded slope `a` and
the body has no vertical edge (`g(R) = -g(-R)`). Symmetric convex polygons with no vertical edge
are of this form. We record the slope `a` of `g` as part of the data, so that no almost-everywhere
derivatives appear in the statements: `g(z) = g(0) + ∫₀^z a` with `a` nonincreasing.

Only the values of `a` and `g` on `[-R, R]` matter. For the proofs we clamp the slope to
`[-R, R]`, so that it is nonincreasing on all of `ℝ` and `g` is its primitive everywhere
(`ChordAux.SlopeData`). Then `g` and the half-chord `ℓ(z) = (g(z) + g(-z))/2` are continuous and
concave on `ℝ`, `ℓ` is even with `ℓ(±R) = 0`, and `ℓ(z) ≥ (1 - |z|/R) ℓ(0)` on `[-R, R]`.

* `IsChordBody.isSymmConvexBody` : a chord body is a centrally symmetric convex body.
* `IsChordBody.volume_eq` : its area is `4 ∫₀^R ℓ`.
* `IsChordBody.lineDensity_zero` : the first coordinate of a uniform point has density
  `2ℓ/|K|` on `[-R, R]`.
-/
import BNT.Planar.Defs
import BNT.Planar.ChordBody.Primitive

open MeasureTheory Real Set

namespace BNT

/-- The planar set with vertical chords `[-g(-z), g(z)]` over `|z| ≤ R`. -/
def chordSet (R : ℝ) (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc (-R) R ∧ -g (-x.1) ≤ x.2 ∧ x.2 ≤ g x.1}

/-- `K` is the centrally symmetric convex body with upper boundary `g` over `[-R, R]`, where `g`
is concave with nonincreasing bounded slope `a`, and `K` has no vertical edge. -/
structure IsChordBody (K : Set (ℝ × ℝ)) (R : ℝ) (a g : ℝ → ℝ) : Prop where
  R_pos : 0 < R
  anti : AntitoneOn a (Icc (-R) R)
  g_eq : ∀ z ∈ Icc (-R) R, g z = g 0 + ∫ s in (0 : ℝ)..z, a s
  g_end : g R + g (-R) = 0
  g_zero_pos : 0 < g 0
  K_eq : K = chordSet R g

/-- The half-length of the vertical chord at `z`. -/
noncomputable def halfChord (g : ℝ → ℝ) (z : ℝ) : ℝ := (g z + g (-z)) / 2

namespace ChordAux

/-! ### The half-chord -/

lemma halfChord_neg (g : ℝ → ℝ) (z : ℝ) : halfChord g (-z) = halfChord g z := by
  simp [halfChord, add_comm]

lemma halfChord_zero (g : ℝ → ℝ) : halfChord g 0 = g 0 := by simp [halfChord]

/-- The half-chord over `[-R, R]` only depends on the upper boundary over `[-R, R]`. -/
lemma halfChord_congr {R : ℝ} {g g' : ℝ → ℝ} (h : ∀ z ∈ Icc (-R) R, g' z = g z) {z : ℝ}
    (hz : z ∈ Icc (-R) R) : halfChord g' z = halfChord g z := by
  have hz' : -z ∈ Icc (-R) R := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  simp [halfChord, h z hz, h (-z) hz']

/-- The chord set only depends on the upper boundary over `[-R, R]`. -/
lemma chordSet_congr {R : ℝ} {g g' : ℝ → ℝ} (h : ∀ z ∈ Icc (-R) R, g' z = g z) :
    chordSet R g' = chordSet R g := by
  ext x
  simp only [chordSet, mem_ofPred_eq]
  refine and_congr_right fun hx => ?_
  have hx' : -x.1 ∈ Icc (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [h _ hx, h _ hx']

namespace SlopeData

variable {R : ℝ} {a g : ℝ → ℝ}

lemma halfChord_R (hS : SlopeData R a g) : halfChord g R = 0 := by
  simp [halfChord, hS.g_end]

lemma continuous_halfChord (hS : SlopeData R a g) : Continuous (halfChord g) := by
  have := hS.continuous
  unfold halfChord
  fun_prop

/-- The half-chord is concave. -/
lemma concaveOn_halfChord (hS : SlopeData R a g) : ConcaveOn ℝ univ (halfChord g) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ => ?_⟩
  have h1 := hS.concaveOn.2 (mem_univ x) (mem_univ y) hα hβ hαβ
  have h2 := hS.concaveOn.2 (mem_univ (-x)) (mem_univ (-y)) hα hβ hαβ
  have e : -(α • x + β • y) = α • (-x) + β • (-y) := by simp only [smul_eq_mul]; ring
  simp only [halfChord, e]
  simp only [smul_eq_mul] at *
  linarith

/-- The half-chord lies above the chord of its graph from `(0, ℓ(0))` to `(R, 0)`. -/
lemma le_halfChord (hS : SlopeData R a g) {z : ℝ} (hz : z ∈ Icc 0 R) :
    (1 - z / R) * g 0 ≤ halfChord g z := by
  have hR := hS.R_pos
  have h := hS.concaveOn_halfChord.2 (mem_univ 0) (mem_univ R)
    (show (0 : ℝ) ≤ 1 - z / R by rw [sub_nonneg, div_le_one hR]; exact hz.2)
    (show (0 : ℝ) ≤ z / R from div_nonneg hz.1 hR.le) (by ring)
  simp only [smul_eq_mul, halfChord_zero, hS.halfChord_R, mul_zero, add_zero, zero_add] at h
  have e : z / R * R = z := by field_simp
  rwa [e] at h

lemma le_halfChord_abs (hS : SlopeData R a g) {z : ℝ} (hz : z ∈ Icc (-R) R) :
    (1 - |z| / R) * g 0 ≤ halfChord g z := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h]; exact hS.le_halfChord ⟨h, hz.2⟩
  · rw [abs_of_nonpos h, ← halfChord_neg]
    exact hS.le_halfChord ⟨by linarith, by linarith [hz.1]⟩

lemma halfChord_nonneg (hS : SlopeData R a g) {z : ℝ} (hz : z ∈ Icc (-R) R) :
    0 ≤ halfChord g z :=
  le_trans (mul_nonneg (by rw [sub_nonneg, div_le_one hS.R_pos, abs_le]; exact hz)
    hS.g_zero_pos.le) (hS.le_halfChord_abs hz)

lemma halfChord_pos (hS : SlopeData R a g) {z : ℝ} (hz : z ∈ Ioo (-R) R) :
    0 < halfChord g z :=
  lt_of_lt_of_le (mul_pos (by rw [sub_pos, div_lt_one hS.R_pos, abs_lt]; exact hz)
    hS.g_zero_pos) (hS.le_halfChord_abs ⟨hz.1.le, hz.2.le⟩)

/-- The lower boundary lies below the upper boundary. -/
lemma neg_le (hS : SlopeData R a g) {z : ℝ} (hz : z ∈ Icc (-R) R) : -g (-z) ≤ g z := by
  have := hS.halfChord_nonneg hz
  unfold halfChord at this
  linarith

/-- The half-chord is the primitive of the odd part of the slope. -/
lemma halfChord_eq (hS : SlopeData R a g) (z : ℝ) :
    halfChord g z = g 0 + ∫ s in (0 : ℝ)..z, (a s - a (-s)) / 2 := by
  have h1 : ∫ s in (0 : ℝ)..z, a (-s) = -∫ s in (0 : ℝ)..(-z), a s := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm]
  have hi1 := hS.intervalIntegrable 0 z
  have hmono : Monotone fun s => a (-s) := fun x y h => hS.anti (neg_le_neg h)
  have hi2 : IntervalIntegrable (fun s => a (-s)) volume 0 z := hmono.intervalIntegrable
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2, h1, halfChord,
    hS.g_eq z, hS.g_eq (-z)]
  ring

/-! ### The chord set -/

lemma isClosed_chordSet (hS : SlopeData R a g) : IsClosed (chordSet R g) := by
  have hg := hS.continuous
  have h : chordSet R g = {x : ℝ × ℝ | -R ≤ x.1} ∩ {x | x.1 ≤ R} ∩ {x | -g (-x.1) ≤ x.2} ∩
      {x | x.2 ≤ g x.1} := by
    ext x; simp only [chordSet, mem_ofPred_eq, mem_inter_iff, mem_Icc]; tauto
  rw [h]
  exact (((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter
    (isClosed_le (by fun_prop) continuous_snd)).inter (isClosed_le continuous_snd (by fun_prop))

lemma isSymmConvexBody_chordSet (hS : SlopeData R a g) : IsSymmConvexBody (chordSet R g) := by
  have hg := hS.continuous
  have hR := hS.R_pos
  have hcc := hS.concaveOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- convexity: the region between a convex and a concave graph
    rintro ⟨p1, p2⟩ ⟨hp1, hp2, hp3⟩ ⟨q1, q2⟩ ⟨hq1, hq2, hq3⟩ α β hα hβ hαβ
    simp only at hp1 hp2 hp3 hq1 hq2 hq3
    have h1 := hcc.2 (mem_univ p1) (mem_univ q1) hα hβ hαβ
    have h2 := hcc.2 (mem_univ (-p1)) (mem_univ (-q1)) hα hβ hαβ
    have e : -(α • p1 + β • q1) = α • (-p1) + β • (-q1) := by simp only [smul_eq_mul]; ring
    refine ⟨(convex_Icc (-R) R) hp1 hq1 hα hβ hαβ, ?_, ?_⟩
    · show -g (-(α • p1 + β • q1)) ≤ α • p2 + β • q2
      rw [e]
      simp only [smul_eq_mul] at *
      nlinarith [mul_le_mul_of_nonneg_left hp2 hα, mul_le_mul_of_nonneg_left hq2 hβ]
    · show α • p2 + β • q2 ≤ g (α • p1 + β • q1)
      simp only [smul_eq_mul] at *
      nlinarith [mul_le_mul_of_nonneg_left hp3 hα, mul_le_mul_of_nonneg_left hq3 hβ]
  · -- compactness: closed and bounded
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-R) R))
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -C) (b := C)))
      hS.isClosed_chordSet ?_
    rintro ⟨x, y⟩ ⟨hx, hy1, hy2⟩
    simp only at hx hy1 hy2
    have hx' : -x ∈ Icc (-R) R := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have b1 := abs_le.1 (hC x hx)
    have b2 := abs_le.1 (hC (-x) hx')
    exact ⟨hx, by linarith [b2.2], by linarith [b1.2]⟩
  · -- the origin is an interior point
    refine ⟨0, ?_⟩
    have hopen : IsOpen ({x : ℝ × ℝ | -R < x.1} ∩ {x | x.1 < R} ∩ {x | -g (-x.1) < x.2} ∩
        {x | x.2 < g x.1}) :=
      (((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt (by fun_prop) continuous_snd)).inter (isOpen_lt continuous_snd (by fun_prop))
    refine interior_maximal ?_ hopen ?_
    · rintro x ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, le_of_lt h3, le_of_lt h4⟩
    · have h0 := hS.g_zero_pos
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> linarith
  · -- central symmetry
    rintro ⟨x, y⟩ ⟨hx1, hx2, hx3⟩
    simp only at hx1 hx2 hx3
    refine ⟨show -x ∈ Icc (-R) R from ⟨by linarith [hx1.2], by linarith [hx1.1]⟩, ?_, ?_⟩
    · show -g (- -x) ≤ -y
      rw [neg_neg]; linarith
    · show -y ≤ g (-x)
      linarith

/-- The length of the vertical chord of the chord set at `x`. -/
lemma volume_fibre (R : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    volume (Prod.mk x ⁻¹' chordSet R g) =
      (Icc (-R) R).indicator (fun x => ENNReal.ofReal (2 * halfChord g x)) x := by
  by_cases hx : x ∈ Icc (-R) R
  · have h : Prod.mk x ⁻¹' chordSet R g = Icc (-g (-x)) (g x) := by
      ext y
      simp only [chordSet, mem_preimage, mem_ofPred_eq, mem_Icc]
      exact and_iff_right hx
    rw [h, Real.volume_Icc, indicator_of_mem hx]
    congr 1; unfold halfChord; ring
  · have h : Prod.mk x ⁻¹' chordSet R g = ∅ := by
      ext y; simp only [chordSet, mem_preimage, mem_ofPred_eq, hx, false_and, mem_empty_iff_false]
    rw [h, measure_empty, indicator_of_notMem hx]

lemma integral_halfChord_pos (hS : SlopeData R a g) : 0 < ∫ r in (0 : ℝ)..R, halfChord g r := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (hS.continuous_halfChord.intervalIntegrable _ _) (fun x hx => ?_) hS.R_pos
  exact hS.halfChord_pos ⟨by linarith [hx.1, hS.R_pos], hx.2⟩

/-- The area of the chord set. -/
lemma volume_chordSet (hS : SlopeData R a g) :
    volume (chordSet R g) = ENNReal.ofReal (4 * ∫ r in (0 : ℝ)..R, halfChord g r) := by
  have hR := hS.R_pos
  have hcont : Continuous fun x => 2 * halfChord g x := hS.continuous_halfChord.const_mul 2
  rw [Measure.volume_eq_prod, Measure.prod_apply hS.isClosed_chordSet.measurableSet]
  simp_rw [volume_fibre]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_neg_self_eq hR.le (hcont.intervalIntegrable _ _)]
    simp_rw [halfChord_neg]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  · exact hcont.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg zero_le_two (hS.halfChord_nonneg hx))

lemma volume_chordSet_toReal (hS : SlopeData R a g) :
    (volume (chordSet R g)).toReal = 4 * ∫ r in (0 : ℝ)..R, halfChord g r := by
  rw [hS.volume_chordSet, ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num) hS.integral_halfChord_pos.le

/-- The density of the first coordinate of a uniform point of the chord set. -/
lemma lineDensity_zero_chordSet (hS : SlopeData R a g) (z : ℝ) :
    lineDensity (uniformDensity (chordSet R g)) 0 z =
      (Icc (-R) R).indicator
        (fun z => 2 * halfChord g z / (volume (chordSet R g)).toReal) z := by
  rw [BNT.lineDensity_zero]
  by_cases hz : z ∈ Icc (-R) R
  · have h : (fun y => uniformDensity (chordSet R g) (z, y)) =
        (Icc (-g (-z)) (g z)).indicator fun _ => (volume (chordSet R g)).toReal⁻¹ := by
      funext y
      have e : (z, y) ∈ chordSet R g ↔ y ∈ Icc (-g (-z)) (g z) := by
        simp only [chordSet, mem_ofPred_eq, mem_Icc]
        exact and_iff_right hz
      by_cases hy : y ∈ Icc (-g (-z)) (g z)
      · rw [uniformDensity, indicator_of_mem (e.2 hy), indicator_of_mem hy]
      · rw [uniformDensity, indicator_of_notMem (mt e.1 hy), indicator_of_notMem hy]
    have hle := hS.neg_le hz
    rw [h, integral_indicator measurableSet_Icc, setIntegral_const, indicator_of_mem hz,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, halfChord]
    ring
  · have h : (fun y => uniformDensity (chordSet R g) (z, y)) = fun _ => 0 := by
      funext y
      have e : (z, y) ∉ chordSet R g := fun h => hz h.1
      rw [uniformDensity, indicator_of_notMem e]
    rw [h, integral_zero, indicator_of_notMem hz]

end SlopeData

end ChordAux

/-- Clamping the slope of a chord body to `[-R, R]` gives global slope data. -/
lemma IsChordBody.exists_slopeData {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) :
    ∃ a' g' : ℝ → ℝ, ChordAux.SlopeData R a' g' ∧ (∀ z ∈ Icc (-R) R, a' z = a z) ∧
      ∀ z ∈ Icc (-R) R, g' z = g z :=
  ChordAux.exists_slopeData hK.R_pos hK.anti hK.g_eq hK.g_end hK.g_zero_pos

/-- A chord body is a centrally symmetric convex body. -/
theorem IsChordBody.isSymmConvexBody {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) : IsSymmConvexBody K := by
  obtain ⟨a', g', hS, -, hg'⟩ := hK.exists_slopeData
  rw [hK.K_eq, ← ChordAux.chordSet_congr hg']
  exact hS.isSymmConvexBody_chordSet

/-- The area of a chord body is `4 ∫₀^R ℓ`. -/
theorem IsChordBody.volume_eq {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) :
    (volume K).toReal = 4 * ∫ r in (0 : ℝ)..R, halfChord g r := by
  obtain ⟨a', g', hS, -, hg'⟩ := hK.exists_slopeData
  rw [hK.K_eq, ← ChordAux.chordSet_congr hg', hS.volume_chordSet_toReal]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ChordAux.halfChord_congr hg' ?_
  rw [uIcc_of_le hK.R_pos.le] at hr
  exact ⟨by linarith [hr.1, hK.R_pos], hr.2⟩

/-- The area of a chord body is positive. -/
theorem IsChordBody.volume_pos {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) : 0 < (volume K).toReal := by
  obtain ⟨a', g', hS, -, hg'⟩ := hK.exists_slopeData
  rw [hK.K_eq, ← ChordAux.chordSet_congr hg', hS.volume_chordSet_toReal]
  exact mul_pos (by norm_num) hS.integral_halfChord_pos

/-- The density of the first coordinate of a uniform point of a chord body. -/
theorem IsChordBody.lineDensity_zero {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) (z : ℝ) :
    lineDensity (uniformDensity K) 0 z =
      (Icc (-R) R).indicator (fun z => 2 * halfChord g z / (volume K).toReal) z := by
  obtain ⟨a', g', hS, -, hg'⟩ := hK.exists_slopeData
  rw [hK.K_eq, ← ChordAux.chordSet_congr hg', hS.lineDensity_zero_chordSet]
  by_cases hz : z ∈ Icc (-R) R
  · rw [indicator_of_mem hz, indicator_of_mem hz, ChordAux.halfChord_congr hg' hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

end BNT
