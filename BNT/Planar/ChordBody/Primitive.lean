/-
# Primitives of nonincreasing functions and Chebyshev's integral inequality

One-dimensional auxiliary facts for chord bodies (Sections 8.1 and 8.2):

* a nonincreasing function on `[-R, R]` extends to a nonincreasing function on `ℝ` (by clamping);
* the primitive of a nonincreasing function is continuous and concave;
* Chebyshev's integral inequality for two nondecreasing functions and a nonnegative weight.
-/
import Mathlib

open MeasureTheory Real Set

namespace BNT

namespace ChordAux

/-! ### Clamping to `[-R, R]` -/

/-- The nearest point of `[-R, R]`. -/
noncomputable def clamp (R z : ℝ) : ℝ := max (-R) (min R z)

lemma clamp_mem {R : ℝ} (hR : 0 ≤ R) (z : ℝ) : clamp R z ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clamp_of_mem {R z : ℝ} (hz : z ∈ Icc (-R) R) : clamp R z = z := by
  simp [clamp, hz.1, hz.2]

lemma monotone_clamp (R : ℝ) : Monotone (clamp R) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

/-- A nonincreasing function on `[-R, R]` extends to a nonincreasing function on `ℝ`. -/
lemma antitone_comp_clamp {R : ℝ} (hR : 0 ≤ R) {a : ℝ → ℝ} (ha : AntitoneOn a (Icc (-R) R)) :
    Antitone fun z => a (clamp R z) :=
  fun _ _ h => ha (clamp_mem hR _) (clamp_mem hR _) (monotone_clamp R h)

/-- Interval integrals over subintervals of `[-R, R]` do not see the clamping. -/
lemma integral_comp_clamp {R : ℝ} (a : ℝ → ℝ) {x y : ℝ} (hx : x ∈ Icc (-R) R)
    (hy : y ∈ Icc (-R) R) : ∫ s in x..y, a (clamp R s) = ∫ s in x..y, a s := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ Icc (-R) R := (uIcc_subset_Icc hx hy) hs
  simp only [clamp_of_mem hs']

/-! ### Bounded measurable functions are interval integrable -/

/-- A measurable function bounded on `[c, d]` is interval integrable there. -/
lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {c d M : ℝ}
    (hM : ∀ z ∈ uIcc c d, |f z| ≤ M) : IntervalIntegrable f volume c d := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := M) ?_ hf.aestronglyMeasurable ?_
  · simp
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun z hz => ?_)
    simpa [Real.norm_eq_abs] using hM z (uIoc_subset_uIcc hz)

/-! ### Integrals over symmetric intervals -/

/-- Folding an integral over a symmetric interval onto its positive half. -/
lemma integral_neg_self_eq {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume (-R) R) :
    ∫ x in (-R)..R, f x = ∫ x in (0 : ℝ)..R, (f x + f (-x)) := by
  have h1 : IntervalIntegrable f volume (-R) 0 := hf.mono_set (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hR)
  have h2 : IntervalIntegrable f volume 0 R := hf.mono_set (by
    rw [uIcc_of_le hR, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  have h3 : IntervalIntegrable (fun x => f (-x)) volume 0 R := by
    have := (IntervalIntegrable.iff_comp_neg (f := f) (a := -R) (b := 0)).1 h1
    simpa using this.symm
  rw [intervalIntegral.integral_add h2 h3, intervalIntegral.integral_comp_neg, neg_zero,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  ring

/-! ### The primitive of a nonincreasing function -/

section Primitive

variable {a : ℝ → ℝ}

lemma integral_le_mul_of_antitone (ha : Antitone a) {x y : ℝ} (hxy : x ≤ y) :
    ∫ s in x..y, a s ≤ (y - x) * a x := by
  have h := intervalIntegral.integral_mono_on hxy
    (ha.intervalIntegrable (μ := volume) (a := x) (b := y))
    (intervalIntegrable_const (c := a x)) fun s hs => ha hs.1
  simpa using h

lemma mul_le_integral_of_antitone (ha : Antitone a) {x y : ℝ} (hxy : x ≤ y) :
    (y - x) * a y ≤ ∫ s in x..y, a s := by
  have h := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := a y))
    (ha.intervalIntegrable (μ := volume) (a := x) (b := y)) fun s hs => ha hs.2
  simpa using h

lemma continuous_primitive_of_antitone (ha : Antitone a) (c : ℝ) :
    Continuous fun z => ∫ s in c..z, a s :=
  intervalIntegral.continuous_primitive (fun _ _ => ha.intervalIntegrable) c

/-- The primitive of a nonincreasing function is concave. -/
lemma concaveOn_primitive_of_antitone (ha : Antitone a) (c : ℝ) :
    ConcaveOn ℝ univ fun z => ∫ s in c..z, a s := by
  have hint : ∀ x y : ℝ, IntervalIntegrable a volume x y := fun _ _ => ha.intervalIntegrable
  refine concaveOn_of_slope_anti_adjacent convex_univ fun {x y z} _ _ hxy hyz => ?_
  have h1 : (∫ s in c..z, a s) - ∫ s in c..y, a s = ∫ s in y..z, a s :=
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  have h2 : (∫ s in c..y, a s) - ∫ s in c..x, a s = ∫ s in x..y, a s :=
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  rw [h1, h2]
  calc (∫ s in y..z, a s) / (z - y) ≤ a y := by
        rw [div_le_iff₀ (sub_pos.2 hyz), mul_comm]
        exact integral_le_mul_of_antitone ha hyz.le
    _ ≤ (∫ s in x..y, a s) / (y - x) := by
        rw [le_div_iff₀ (sub_pos.2 hxy), mul_comm]
        exact mul_le_integral_of_antitone ha hxy.le

/-- A nonincreasing function is bounded on `[-R, R]`. -/
lemma abs_le_of_antitone (ha : Antitone a) {R z : ℝ} (hz : z ∈ Icc (-R) R) :
    |a z| ≤ max |a R| |a (-R)| := by
  have h1 : a R ≤ a z := ha hz.2
  have h2 : a z ≤ a (-R) := ha hz.1
  have h3 := neg_abs_le (a R)
  have h4 := le_abs_self (a (-R))
  have h5 := le_max_left |a R| |a (-R)|
  have h6 := le_max_right |a R| |a (-R)|
  rw [abs_le]
  constructor <;> linarith

/-- The product of the slopes of the upper and lower boundaries is interval integrable. -/
lemma intervalIntegrable_mul_comp_neg (ha : Antitone a) (x y : ℝ) :
    IntervalIntegrable (fun z => a z * a (-z)) volume x y := by
  set R := max |x| |y| with hR
  have hsub : ∀ z ∈ uIcc x y, z ∈ Icc (-R) R := by
    intro z hz
    rw [mem_Icc, ← abs_le]
    rcases mem_uIcc.1 hz with h | h
    · exact abs_le_max_abs_abs h.1 h.2
    · rw [hR, max_comm]; exact abs_le_max_abs_abs h.1 h.2
  have hmeas : Measurable fun z => a z * a (-z) :=
    ha.measurable.mul (ha.measurable.comp measurable_neg)
  refine intervalIntegrable_of_bdd (M := max |a R| |a (-R)| ^ 2) hmeas fun z hz => ?_
  have hz' : z ∈ Icc (-R) R := hsub z hz
  have hz'' : -z ∈ Icc (-R) R := ⟨by linarith [hz'.2], by linarith [hz'.1]⟩
  rw [abs_mul, sq]
  exact mul_le_mul (abs_le_of_antitone ha hz') (abs_le_of_antitone ha hz'') (abs_nonneg _)
    (le_trans (abs_nonneg _) (abs_le_of_antitone ha hz'))

end Primitive

/-! ### Chebyshev's integral inequality -/

/-- **Chebyshev's integral inequality**: two nondecreasing functions are nonnegatively
correlated under any nonnegative weight. -/
lemma chebyshev_integral {w u v : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hw : ∀ z ∈ Icc c d, 0 ≤ w z) (hu : MonotoneOn u (Icc c d)) (hv : MonotoneOn v (Icc c d))
    (hiw : IntervalIntegrable w volume c d)
    (hiu : IntervalIntegrable (fun z => w z * u z) volume c d)
    (hiv : IntervalIntegrable (fun z => w z * v z) volume c d)
    (hiuv : IntervalIntegrable (fun z => w z * (u z * v z)) volume c d) :
    (∫ z in c..d, w z * u z) * (∫ z in c..d, w z * v z) ≤
      (∫ z in c..d, w z) * ∫ z in c..d, w z * (u z * v z) := by
  set W := ∫ z in c..d, w z with hW
  set U := ∫ z in c..d, w z * u z with hU
  set V := ∫ z in c..d, w z * v z with hV
  set Q := ∫ z in c..d, w z * (u z * v z) with hQ
  -- the inner integral, for fixed `s`
  have inner : ∀ s ∈ Icc c d,
      0 ≤ w s * (u s * v s) * W - w s * u s * V - w s * v s * U + w s * Q := by
    intro s hs
    have hnn : 0 ≤ ∫ r in c..d, w s * w r * ((u s - u r) * (v s - v r)) := by
      refine intervalIntegral.integral_nonneg hcd fun r hr => ?_
      have h1 : 0 ≤ (u s - u r) * (v s - v r) := by
        rcases le_total r s with hrs | hsr
        · exact mul_nonneg (sub_nonneg.2 (hu hr hs hrs)) (sub_nonneg.2 (hv hr hs hrs))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hu hs hr hsr))
            (sub_nonpos.2 (hv hs hr hsr))
      exact mul_nonneg (mul_nonneg (hw s hs) (hw r hr)) h1
    have heq : (∫ r in c..d, w s * w r * ((u s - u r) * (v s - v r))) =
        w s * (u s * v s) * W - w s * u s * V - w s * v s * U + w s * Q := by
      have e : ∀ r, w s * w r * ((u s - u r) * (v s - v r)) =
          w s * (u s * v s) * w r - w s * u s * (w r * v r) - w s * v s * (w r * u r)
            + w s * (w r * (u r * v r)) := fun r => by ring
      simp_rw [e]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      · exact hiw.const_mul _
      · exact hiv.const_mul _
      · exact (hiw.const_mul _).sub (hiv.const_mul _)
      · exact hiu.const_mul _
      · exact ((hiw.const_mul _).sub (hiv.const_mul _)).sub (hiu.const_mul _)
      · exact hiuv.const_mul _
    rw [← heq]; exact hnn
  have outer : 0 ≤ ∫ s in c..d,
      (w s * (u s * v s) * W - w s * u s * V - w s * v s * U + w s * Q) :=
    intervalIntegral.integral_nonneg hcd inner
  have heq : (∫ s in c..d,
      (w s * (u s * v s) * W - w s * u s * V - w s * v s * U + w s * Q)) =
        Q * W - U * V - V * U + W * Q := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    · exact hiuv.mul_const _
    · exact hiu.mul_const _
    · exact (hiuv.mul_const _).sub (hiu.mul_const _)
    · exact hiv.mul_const _
    · exact ((hiuv.mul_const _).sub (hiu.mul_const _)).sub (hiv.mul_const _)
    · exact hiw.mul_const _
  rw [heq] at outer
  nlinarith [outer]

/-- Chebyshev's integral inequality for a nondecreasing and a nonincreasing function. -/
lemma chebyshev_integral_anti {w u v : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hw : ∀ z ∈ Icc c d, 0 ≤ w z) (hu : MonotoneOn u (Icc c d)) (hv : AntitoneOn v (Icc c d))
    (hiw : IntervalIntegrable w volume c d)
    (hiu : IntervalIntegrable (fun z => w z * u z) volume c d)
    (hiv : IntervalIntegrable (fun z => w z * v z) volume c d)
    (hiuv : IntervalIntegrable (fun z => w z * (u z * v z)) volume c d) :
    (∫ z in c..d, w z) * (∫ z in c..d, w z * (u z * v z)) ≤
      (∫ z in c..d, w z * u z) * ∫ z in c..d, w z * v z := by
  have hiv' : IntervalIntegrable (fun z => w z * -v z) volume c d := by
    simp only [mul_neg]; exact hiv.neg
  have hiuv' : IntervalIntegrable (fun z => w z * (u z * -v z)) volume c d := by
    simp only [mul_neg]; exact hiuv.neg
  have h := chebyshev_integral (w := w) (u := u) (v := fun z => -v z) hcd hw hu hv.neg hiw hiu
    hiv' hiuv'
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  linarith

/-! ### Upper boundaries with a globally defined nonincreasing slope -/

/-- The data of a chord body, with the slope `a` nonincreasing on all of `ℝ` and the upper
boundary `g` equal to the primitive of `a` everywhere. Clamping the slope to `[-R, R]` reduces
chord bodies to this situation (`exists_slopeData`). -/
structure SlopeData (R : ℝ) (a g : ℝ → ℝ) : Prop where
  R_pos : 0 < R
  anti : Antitone a
  g_eq : ∀ z, g z = g 0 + ∫ s in (0 : ℝ)..z, a s
  g_end : g R + g (-R) = 0
  g_zero_pos : 0 < g 0

namespace SlopeData

variable {R : ℝ} {a g : ℝ → ℝ}

lemma continuous (hS : SlopeData R a g) : Continuous g := by
  have h : g = fun z => g 0 + ∫ s in (0 : ℝ)..z, a s := funext hS.g_eq
  rw [h]
  exact continuous_const.add (continuous_primitive_of_antitone hS.anti 0)

lemma concaveOn (hS : SlopeData R a g) : ConcaveOn ℝ univ g := by
  have h : g = (fun _ => g 0) + fun z => ∫ s in (0 : ℝ)..z, a s := funext hS.g_eq
  rw [h]
  exact (concaveOn_const _ convex_univ).add (concaveOn_primitive_of_antitone hS.anti 0)

lemma intervalIntegrable (hS : SlopeData R a g) (x y : ℝ) : IntervalIntegrable a volume x y :=
  hS.anti.intervalIntegrable

end SlopeData

/-- Clamping the slope to `[-R, R]` produces global slope data with the same slope and upper
boundary on `[-R, R]`. -/
lemma exists_slopeData {R : ℝ} (hR : 0 < R) {a g : ℝ → ℝ}
    (ha : AntitoneOn a (Icc (-R) R))
    (hg : ∀ z ∈ Icc (-R) R, g z = g 0 + ∫ s in (0 : ℝ)..z, a s)
    (hend : g R + g (-R) = 0) (h0 : 0 < g 0) :
    ∃ a' g' : ℝ → ℝ, SlopeData R a' g' ∧ (∀ z ∈ Icc (-R) R, a' z = a z) ∧
      ∀ z ∈ Icc (-R) R, g' z = g z := by
  have hz0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hgg : ∀ z ∈ Icc (-R) R, (g 0 + ∫ s in (0 : ℝ)..z, a (clamp R s)) = g z := by
    intro z hz
    rw [integral_comp_clamp a hz0 hz, ← hg z hz]
  refine ⟨fun z => a (clamp R z), fun z => g 0 + ∫ s in (0 : ℝ)..z, a (clamp R s), ?_, ?_, hgg⟩
  · refine ⟨hR, antitone_comp_clamp hR.le ha, fun z => by simp, ?_, by simpa using h0⟩
    rw [hgg R ⟨by linarith, le_rfl⟩, hgg (-R) ⟨le_rfl, by linarith⟩]
    exact hend
  · intro z hz
    simp only [clamp_of_mem hz]

end ChordAux

end BNT
