/-
# Chord bodies with a globally defined slope: the sheared chords

Auxiliary file for the covariance identity (8.3). We work with a concave upper boundary
`g(z) = g(0) + ∫₀^z a` defined on the whole line, where the slope `a` is nonincreasing and bounded
by `Λ`. The body is `{(x, y) : -g(-x) ≤ y ≤ g(x)}`; the chord length `g(x) + g(-x)` is positive
exactly for `|x| < R`.

For `|t| Λ < 1` the map `Z_t(x) = x + t g(x)` is an increasing bijection of the line: it sends the
abscissa of a point of the upper boundary to its abscissa after the shear `(u, y) ↦ (u + t y, y)`.
The upper boundary of the sheared body is `g ∘ Z_t⁻¹`, and, by central symmetry, the lower one is
`z ↦ -g (Z_t⁻¹ (-z))`. We write `σ_t(x) = Z_t⁻¹(-Z_t(x))`, so that the chord of the sheared body
whose upper endpoint comes from `(x, g(x))` has lower endpoint coming from `-(σ_t(x), g(σ_t(x)))`
and length `D_t(x) = g(x) + g(σ_t(x))`.
-/
import BNT.Planar.ChordBody

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

/-- Global data for a chord body: the slope `a` is nonincreasing and bounded by `Λ` on the whole
line, and the upper boundary is `g(z) = g(0) + ∫₀^z a`. -/
structure Setup (R Λ : ℝ) (a g : ℝ → ℝ) : Prop where
  R_pos : 0 < R
  Λ_pos : 0 < Λ
  anti : Antitone a
  bdd : ∀ s, |a s| ≤ Λ
  g_eq : ∀ z, g z = g 0 + ∫ s in (0 : ℝ)..z, a s
  g_end : g R + g (-R) = 0
  g_zero_pos : 0 < g 0

variable {R Λ : ℝ} {a g : ℝ → ℝ}

namespace Setup

lemma intInt (h : Setup R Λ a g) (x y : ℝ) : IntervalIntegrable a volume x y :=
  h.anti.intervalIntegrable

lemma g_sub (h : Setup R Λ a g) (x y : ℝ) : g y - g x = ∫ s in x..y, a s := by
  rw [h.g_eq y, h.g_eq x, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h.intInt _ _) (h.intInt _ _)]

lemma lip (h : Setup R Λ a g) (x y : ℝ) : |g y - g x| ≤ Λ * |y - x| := by
  rw [h.g_sub x y]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
    (Real.norm_eq_abs _).le.trans (h.bdd s)

lemma continuous_g (h : Setup R Λ a g) : Continuous g := by
  have : LipschitzWith Λ.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ h.Λ_pos.le, Real.dist_eq, Real.dist_eq]
    exact h.lip y x
  exact this.continuous

lemma hasDerivAt_g (h : Setup R Λ a g) {x : ℝ} (hx : ContinuousAt a x) :
    HasDerivAt g (a x) x := by
  have h1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, a s) (a x) x :=
    intervalIntegral.integral_hasDerivAt_right (h.intInt _ _)
      h.anti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hx
  have h2 : g = fun u => g 0 + ∫ s in (0 : ℝ)..u, a s := funext h.g_eq
  rw [h2]
  exact h1.const_add _

/-- The supergradient inequality for the concave function `g`. -/
lemma g_le (h : Setup R Λ a g) (x y : ℝ) : g y ≤ g x + a x * (y - x) := by
  have h1 := h.g_sub x y
  rcases le_total x y with hxy | hxy
  · have h2 : ∫ s in x..y, a s ≤ ∫ _s in x..y, a x :=
      intervalIntegral.integral_mono_on hxy (h.intInt _ _) intervalIntegrable_const
        fun s hs => h.anti hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  · have h2 : ∫ _s in y..x, a x ≤ ∫ s in y..x, a s :=
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const (h.intInt _ _)
        fun s hs => h.anti hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm, ← h1] at h2
    linarith

/-- The chord length is positive inside `(-R, R)`. -/
lemma chord_pos (h : Setup R Λ a g) {x : ℝ} (hx : |x| < R) : 0 < g x + g (-x) := by
  have key : ∀ x, 0 ≤ x → x < R → 0 < g x + g (-x) := by
    intro x hx0 hxR
    have h1 := h.g_le x 0
    have h2 := h.g_le (-x) 0
    have h3 := h.g_le x R
    have h4 := h.g_le (-x) (-R)
    have h5 := h.g_end
    have h6 := h.g_zero_pos
    have hR := h.R_pos
    have h7 : (R - x) * (2 * g 0) ≤ R * (g x + g (-x)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hxR.le),
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hxR.le),
        mul_le_mul_of_nonneg_left h3 hx0, mul_le_mul_of_nonneg_left h4 hx0]
    have h8 : 0 < (R - x) * (2 * g 0) := by nlinarith
    nlinarith
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rw [neg_neg] at this
    linarith

/-- The chord length is negative outside `[-R, R]`. -/
lemma chord_neg (h : Setup R Λ a g) {x : ℝ} (hx : R < |x|) : g x + g (-x) < 0 := by
  have key : ∀ x, R < x → g x + g (-x) < 0 := by
    intro x hxR
    have h1 := h.g_le R 0
    have h2 := h.g_le (-R) 0
    have h3 := h.g_le R x
    have h4 := h.g_le (-R) (-x)
    have h5 := h.g_end
    have h6 := h.g_zero_pos
    have hR := h.R_pos
    have h7 : (a R - a (-R)) * R < 0 := by nlinarith
    have h8 : a R - a (-R) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    nlinarith
  rcases le_total 0 x with h0 | h0
  · exact key x (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by rwa [abs_of_nonpos h0] at hx)
    rw [neg_neg] at this
    linarith

/-- The chords over the endpoints `±R` are degenerate. -/
lemma chord_eq_zero (h : Setup R Λ a g) {x : ℝ} (hx : |x| = R) : g x + g (-x) = 0 := by
  have := h.g_end
  rcases abs_eq_abs.1 (hx.trans (abs_of_pos h.R_pos).symm) with h1 | h1
  · rw [h1]
    linarith
  · rw [h1, neg_neg]
    linarith

lemma chord_nonpos (h : Setup R Λ a g) {x : ℝ} (hx : R ≤ |x|) : g x + g (-x) ≤ 0 := by
  rcases hx.eq_or_lt with hx | hx
  · exact (h.chord_eq_zero hx.symm).le
  · exact (h.chord_neg hx).le

lemma chord_nonneg (h : Setup R Λ a g) {x : ℝ} (hx : |x| ≤ R) : 0 ≤ g x + g (-x) := by
  rcases hx.eq_or_lt with hx | hx
  · exact (h.chord_eq_zero hx).ge
  · exact (h.chord_pos hx).le

lemma chord_pos_iff (h : Setup R Λ a g) {x : ℝ} : 0 < g x + g (-x) ↔ |x| < R :=
  ⟨fun hp => not_le.1 fun hc => (h.chord_nonpos hc).not_gt hp, h.chord_pos⟩

end Setup

/-- The abscissa `Z_t(x) = x + t g(x)`, after the shear, of the point of the upper boundary
over `x`. -/
def Zmap (g : ℝ → ℝ) (t x : ℝ) : ℝ := x + t * g x

/-- The inverse of `Z_t`. -/
noncomputable def Zinv (g : ℝ → ℝ) (t : ℝ) : ℝ → ℝ := Function.invFun (Zmap g t)

/-- `σ_t(x) = Z_t⁻¹(-Z_t(x))`: the abscissa of the point of the upper boundary which the shear
sends to the abscissa `-Z_t(x)`. -/
noncomputable def sig (g : ℝ → ℝ) (t x : ℝ) : ℝ := Zinv g t (-(Zmap g t x))

/-- The length `D_t(x) = g(x) + g(σ_t(x))` of the chord of the sheared body whose upper endpoint
comes from `(x, g(x))`. -/
noncomputable def Dfun (g : ℝ → ℝ) (t x : ℝ) : ℝ := g x + g (sig g t x)

namespace Setup

variable {t t' : ℝ}

lemma Zmap_sub_ge (h : Setup R Λ a g) (t : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    (1 - |t| * Λ) * (y - x) ≤ Zmap g t y - Zmap g t x := by
  have h1 := h.lip x y
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h1
  have h2 : |t * (g y - g x)| ≤ |t| * (Λ * (y - x)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  have h3 := (abs_le.1 h2).1
  simp only [Zmap]
  linarith

lemma strictMono_Zmap (h : Setup R Λ a g) (ht : |t| * Λ < 1) : StrictMono (Zmap g t) := by
  intro x y hxy
  have h1 := h.Zmap_sub_ge t hxy.le
  have h2 : 0 < (1 - |t| * Λ) * (y - x) := mul_pos (by linarith) (sub_pos.2 hxy)
  linarith

lemma continuous_Zmap (h : Setup R Λ a g) (t : ℝ) : Continuous (Zmap g t) :=
  continuous_id.add (continuous_const.mul h.continuous_g)

lemma surjective_Zmap (h : Setup R Λ a g) (ht : |t| * Λ < 1) : Function.Surjective (Zmap g t) := by
  have hc : 0 < 1 - |t| * Λ := by linarith
  refine (h.continuous_Zmap t).surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left atTop (Zmap g t 0) (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop 0] with y hy
    have := h.Zmap_sub_ge t hy
    simp only [id, sub_zero] at this ⊢
    linarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left atBot (Zmap g t 0) (tendsto_id.const_mul_atBot hc))
    filter_upwards [eventually_le_atBot 0] with y hy
    have := h.Zmap_sub_ge t hy
    simp only [id, zero_sub] at this ⊢
    linarith

lemma Zmap_Zinv (h : Setup R Λ a g) (ht : |t| * Λ < 1) (z : ℝ) : Zmap g t (Zinv g t z) = z :=
  Function.invFun_eq (h.surjective_Zmap ht z)

lemma Zinv_Zmap (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) : Zinv g t (Zmap g t x) = x :=
  Function.leftInverse_invFun (h.strictMono_Zmap ht).injective x

lemma strictMono_Zinv (h : Setup R Λ a g) (ht : |t| * Λ < 1) : StrictMono (Zinv g t) := by
  intro z w hzw
  by_contra hc
  rw [not_lt] at hc
  have := (h.strictMono_Zmap ht).monotone hc
  rw [h.Zmap_Zinv ht, h.Zmap_Zinv ht] at this
  exact this.not_gt hzw

lemma Zmap_sig (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) :
    Zmap g t (sig g t x) = -Zmap g t x :=
  h.Zmap_Zinv ht _

/-- The equation defining `σ_t(x)`. -/
lemma sig_key (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) :
    x + sig g t x + t * Dfun g t x = 0 := by
  have := h.Zmap_sig ht x
  simp only [Zmap, Dfun] at this ⊢
  linarith

lemma sig_unique (h : Setup R Λ a g) (ht : |t| * Λ < 1) {x s : ℝ}
    (hs : x + s + t * (g x + g s) = 0) : s = sig g t x := by
  apply (h.strictMono_Zmap ht).injective
  rw [h.Zmap_sig ht]
  simp only [Zmap]
  linarith

lemma sig_sig (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) : sig g t (sig g t x) = x := by
  refine (h.sig_unique ht ?_).symm
  have := h.sig_key ht x
  simp only [Dfun] at this
  linarith

lemma Dfun_sig (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) :
    Dfun g t (sig g t x) = Dfun g t x := by
  simp only [Dfun, h.sig_sig ht]
  ring

lemma sig_zero (h : Setup R Λ a g) (x : ℝ) : sig g 0 x = -x := by
  refine (h.sig_unique (t := 0) (by simp) ?_).symm
  ring

lemma Dfun_zero (h : Setup R Λ a g) (x : ℝ) : Dfun g 0 x = g x + g (-x) := by
  simp only [Dfun, h.sig_zero]

lemma strictAnti_sig (h : Setup R Λ a g) (ht : |t| * Λ < 1) : StrictAnti (sig g t) := by
  intro x y hxy
  exact h.strictMono_Zinv ht (neg_lt_neg (h.strictMono_Zmap ht hxy))

/-- The chord length varies Lipschitz-continuously in `t`, relative to its size. -/
lemma Dfun_sub_le (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 2) (ht' : |t'| * Λ ≤ 1 / 2) (x : ℝ) :
    |Dfun g t' x - Dfun g t x| ≤ 2 * Λ * |t' - t| * |Dfun g t x| := by
  have k := h.sig_key (lt_of_le_of_lt ht (by norm_num)) x
  have k' := h.sig_key (lt_of_le_of_lt ht' (by norm_num)) x
  have h1 := h.lip (sig g t x) (sig g t' x)
  have h2 : Dfun g t' x - Dfun g t x = g (sig g t' x) - g (sig g t x) := by
    simp only [Dfun]
    ring
  have h3 : sig g t' x - sig g t x =
      -((t' - t) * Dfun g t x + t' * (Dfun g t' x - Dfun g t x)) := by
    linarith
  have h4 : |sig g t' x - sig g t x| ≤
      |t' - t| * |Dfun g t x| + |t'| * |Dfun g t' x - Dfun g t x| := by
    rw [h3, abs_neg]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  rw [← h2] at h1
  have h5 : Λ * (|t'| * |Dfun g t' x - Dfun g t x|) ≤ 1 / 2 * |Dfun g t' x - Dfun g t x| := by
    rw [← mul_assoc, mul_comm Λ]
    exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h4 h.Λ_pos.le
  nlinarith

lemma Dfun_sub_zero_le (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (x : ℝ) :
    |Dfun g t x - (g x + g (-x))| ≤ 1 / 2 * |g x + g (-x)| := by
  have h1 := h.Dfun_sub_le (t := 0) (t' := t) (by simp) (by linarith) x
  rw [h.Dfun_zero, sub_zero] at h1
  have h2 : 2 * Λ * |t| ≤ 1 / 2 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- The sheared chords are nondegenerate exactly over `(-R, R)`. -/
lemma Dfun_pos_iff (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {x : ℝ} :
    0 < Dfun g t x ↔ |x| < R := by
  have h1 := abs_le.1 (h.Dfun_sub_zero_le ht x)
  rw [← h.chord_pos_iff]
  constructor
  · intro hD
    by_contra hc
    rw [not_lt] at hc
    rw [abs_of_nonpos hc] at h1
    linarith [h1.1, h1.2]
  · intro hL
    rw [abs_of_pos hL] at h1
    linarith [h1.1, h1.2]

lemma Dfun_nonneg (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {x : ℝ} (hx : |x| ≤ R) :
    0 ≤ Dfun g t x := by
  have h1 := abs_le.1 (h.Dfun_sub_zero_le ht x)
  rw [abs_of_nonneg (h.chord_nonneg hx)] at h1
  linarith [h1.1, h.chord_nonneg hx]

lemma Dfun_le_two_mul (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (x : ℝ) :
    |Dfun g t x| ≤ 2 * |g x + g (-x)| := by
  have h1 := h.Dfun_sub_zero_le ht x
  have h2 := abs_sub_abs_le_abs_sub (Dfun g t x) (g x + g (-x))
  linarith [abs_nonneg (g x + g (-x))]

lemma chord_le (h : Setup R Λ a g) {x : ℝ} (hx : |x| ≤ R) :
    |g x + g (-x)| ≤ 2 * (g 0 + Λ * R) := by
  have h1 := h.lip 0 x
  have h2 := h.lip 0 (-x)
  rw [sub_zero] at h1 h2
  rw [abs_neg] at h2
  have h3 : Λ * |x| ≤ Λ * R := mul_le_mul_of_nonneg_left hx h.Λ_pos.le
  have h4 := abs_le.1 h1
  have h5 := abs_le.1 h2
  have h6 := h.g_zero_pos
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- A uniform bound for the lengths of the sheared chords. -/
lemma Dfun_le_bound (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {x : ℝ} (hx : |x| ≤ R) :
    |Dfun g t x| ≤ 4 * (g 0 + Λ * R) := by
  have h1 := h.Dfun_le_two_mul ht x
  have h2 := h.chord_le hx
  linarith

lemma sig_sub_le (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 2) (ht' : |t'| * Λ ≤ 1 / 2) (x : ℝ) :
    |sig g t' x - sig g t x| ≤ 2 * |t' - t| * |Dfun g t x| := by
  have k := h.sig_key (lt_of_le_of_lt ht (by norm_num)) x
  have k' := h.sig_key (lt_of_le_of_lt ht' (by norm_num)) x
  have h3 : sig g t' x - sig g t x =
      -((t' - t) * Dfun g t x + t' * (Dfun g t' x - Dfun g t x)) := by
    linarith
  have h4 : |sig g t' x - sig g t x| ≤
      |t' - t| * |Dfun g t x| + |t'| * |Dfun g t' x - Dfun g t x| := by
    rw [h3, abs_neg]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have h5 := mul_le_mul_of_nonneg_left (h.Dfun_sub_le ht ht' x) (abs_nonneg t')
  have h6 : |t'| * (2 * Λ * |t' - t| * |Dfun g t x|) ≤ |t' - t| * |Dfun g t x| := by
    have h7 : |t'| * (2 * Λ * |t' - t| * |Dfun g t x|) =
        2 * (|t'| * Λ) * (|t' - t| * |Dfun g t x|) := by ring
    rw [h7]
    have h8 : 0 ≤ |t' - t| * |Dfun g t x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  linarith

lemma abs_mul_slope_le (h : Setup R Λ a g) (t x : ℝ) : |t * a x| ≤ |t| * Λ := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bdd x) (abs_nonneg t)

lemma one_add_pos (h : Setup R Λ a g) (ht : |t| * Λ < 1) (x : ℝ) : 0 < 1 + t * a x := by
  have := (abs_le.1 (h.abs_mul_slope_le t x)).1
  linarith

lemma measurable_sig (h : Setup R Λ a g) (ht : |t| * Λ < 1) : Measurable (sig g t) :=
  (h.strictAnti_sig ht).antitone.measurable

lemma measurable_Dfun (h : Setup R Λ a g) (ht : |t| * Λ < 1) : Measurable (Dfun g t) :=
  h.continuous_g.measurable.add (h.continuous_g.measurable.comp (h.measurable_sig ht))

/-- A point `(z - t y, y)` lies below the upper boundary if and only if `y` is at most the value
at `z` of the upper boundary of the sheared body. -/
lemma le_g_iff (h : Setup R Λ a g) (ht : |t| * Λ < 1) (z y : ℝ) :
    y ≤ g (z - t * y) ↔ y ≤ g (Zinv g t z) := by
  have hx : Zinv g t z + t * g (Zinv g t z) = z := h.Zmap_Zinv ht z
  set x := Zinv g t z
  have h1 := h.lip (z - t * g x) (z - t * y)
  have h2 : z - t * g x = x := by linarith
  have h3 : z - t * y - x = t * (g x - y) := by linarith
  rw [h2, h3, abs_mul] at h1
  have h4 : 0 < 1 - |t| * Λ := by linarith
  constructor
  · intro hy
    by_contra hc
    rw [not_le] at hc
    rw [abs_of_neg (sub_neg.2 hc)] at h1
    have h5 := (abs_le.1 h1).2
    nlinarith [mul_pos h4 (sub_pos.2 hc)]
  · intro hy
    rw [abs_of_nonneg (sub_nonneg.2 hy)] at h1
    have h5 := (abs_le.1 h1).1
    nlinarith [mul_nonneg h4.le (sub_nonneg.2 hy)]

lemma neg_g_le_iff (h : Setup R Λ a g) (ht : |t| * Λ < 1) (z y : ℝ) :
    -g (-(z - t * y)) ≤ y ↔ -g (Zinv g t (-z)) ≤ y := by
  have h1 := h.le_g_iff ht (-z) (-y)
  have h2 : -z - t * -y = -(z - t * y) := by ring
  rw [h2] at h1
  rw [neg_le, h1, neg_le]

/-- The constraint `|x| ≤ R` in the definition of the chord set is automatic. -/
lemma chordSet_eq (h : Setup R Λ a g) :
    chordSet R g = {p : ℝ × ℝ | -g (-p.1) ≤ p.2 ∧ p.2 ≤ g p.1} := by
  ext p
  simp only [chordSet, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    have h3 : |p.1| ≤ R := by
      by_contra hc
      rw [not_le] at hc
      linarith [h.chord_neg hc]
    exact abs_le.1 h3

/-- The density of `Z + t Y` for the uniform law on the chord body: the chord of the sheared body
over `z` is `[-g(Z_t⁻¹(-z)), g(Z_t⁻¹(z))]`. -/
lemma lineDensity_eq (h : Setup R Λ a g) (ht : |t| * Λ < 1) {K : Set (ℝ × ℝ)}
    (hK : K = chordSet R g) (z : ℝ) :
    lineDensity (uniformDensity K) t z =
      (volume K).toReal⁻¹ * max (g (Zinv g t z) + g (Zinv g t (-z))) 0 := by
  have h1 : ∀ y, uniformDensity K (z - t * y, y) =
      (Icc (-g (Zinv g t (-z))) (g (Zinv g t z))).indicator
        (fun _ => (volume K).toReal⁻¹) y := by
    intro y
    have h2 : (z - t * y, y) ∈ K ↔ y ∈ Icc (-g (Zinv g t (-z))) (g (Zinv g t z)) := by
      rw [hK, h.chordSet_eq]
      simp only [mem_ofPred_eq, mem_Icc]
      rw [h.neg_g_le_iff ht, h.le_g_iff ht]
    classical
    simp only [uniformDensity, indicator_apply]
    exact if_congr h2 rfl rfl
  simp only [lineDensity, h1]
  rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal', smul_eq_mul, sub_neg_eq_add, mul_comm]

lemma measurableSet_chordSet (h : Setup R Λ a g) : MeasurableSet (chordSet R g) := by
  rw [h.chordSet_eq]
  have h1 : IsClosed {p : ℝ × ℝ | -g (-p.1) ≤ p.2} :=
    isClosed_le (h.continuous_g.comp continuous_fst.neg).neg continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ g p.1} :=
    isClosed_le continuous_snd (h.continuous_g.comp continuous_fst)
  exact (h1.inter h2).measurableSet

/-- The area of the chord body. -/
lemma volume_eq (h : Setup R Λ a g) {K : Set (ℝ × ℝ)} (hK : K = chordSet R g) :
    (volume K).toReal = ∫ x in (-R)..R, (g x + g (-x)) := by
  have hcont : Continuous fun x => g x + g (-x) :=
    h.continuous_g.add (h.continuous_g.comp continuous_neg)
  have h1 : volume K = ∫⁻ x, ENNReal.ofReal ((Icc (-R) R).indicator (fun x => g x + g (-x)) x) := by
    rw [hK, Measure.volume_eq_prod, Measure.prod_apply h.measurableSet_chordSet]
    refine lintegral_congr fun x => ?_
    have h2 : Prod.mk x ⁻¹' chordSet R g = Icc (-g (-x)) (g x) := by
      ext y
      simp only [h.chordSet_eq, mem_preimage, mem_ofPred_eq, mem_Icc]
    rw [h2, Real.volume_Icc, sub_neg_eq_add]
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
      refine h.chord_nonpos ?_
      by_contra hc
      rw [not_le] at hc
      exact hx (abs_le.1 hc.le)
  have h3 : Integrable ((Icc (-R) R).indicator fun x => g x + g (-x)) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have h4 : 0 ≤ (Icc (-R) R).indicator fun x => g x + g (-x) := by
    intro x
    exact indicator_nonneg (fun y hy => h.chord_nonneg (abs_le.2 hy)) x
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal h3 (Filter.Eventually.of_forall h4),
    ENNReal.toReal_ofReal (integral_nonneg h4), integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith [h.R_pos])]

end Setup

end ChordVar

end BNT
