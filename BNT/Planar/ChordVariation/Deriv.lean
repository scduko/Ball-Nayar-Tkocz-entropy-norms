/-
# Chord bodies: differentiating along the shear

For fixed `x ∈ (-R, R)` the length `D_t(x)` of the sheared chord is a Lipschitz function of `t`,
differentiable at every `t` for which the slope `a` is continuous at `σ_t(x)`, with
`∂_t D_t(x) = -D_t(x) a(σ_t(x)) / (1 + t a(σ_t(x)))`. Since `|∂_t log D_t|` is bounded, integrals
`∫ Ψ(D_t(x)) w(x) dx` can be differentiated under the integral sign for `Ψ(u) = u^q` and
`Ψ(u) = -c u log(c u)`.
-/
import BNT.Planar.ChordVariation.ChangeVar

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

variable {R Λ : ℝ} {a g : ℝ → ℝ} {t₀ : ℝ}

namespace Setup

lemma eventually_small (_h : Setup R Λ a g) {c : ℝ} (ht : |t₀| * Λ < c) :
    ∀ᶠ t in 𝓝 t₀, |t| * Λ < c :=
  (continuous_abs.mul continuous_const).continuousAt.eventually (gt_mem_nhds ht)

lemma continuousAt_sig (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 2) (x : ℝ) :
    ContinuousAt (fun t => sig g t x) t₀ := by
  have hr : 0 < (1 / 2 - |t₀| * Λ) / Λ := div_pos (by linarith) h.Λ_pos
  refine continuousAt_of_locally_lipschitz hr (2 * |Dfun g t₀ x|) fun t htd => ?_
  have ht' : |t| * Λ ≤ 1 / 2 := by
    rw [Real.dist_eq, lt_div_iff₀ h.Λ_pos] at htd
    have h1 := abs_sub_abs_le_abs_sub t t₀
    nlinarith [h.Λ_pos]
  have h2 := h.sig_sub_le ht.le ht' x
  rw [Real.dist_eq, Real.dist_eq]
  linarith

/-- The derivative in `t` of the opposite endpoint `σ_t(x)`. -/
lemma hasDerivAt_sig (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) {x : ℝ} (hx : |x| < R)
    (hc : ContinuousAt a (sig g t₀ x)) :
    HasDerivAt (fun t => sig g t x) (-(Dfun g t₀ x / (1 + t₀ * a (sig g t₀ x)))) t₀ := by
  have ht1 : |t₀| * Λ < 1 := by linarith
  have hD : 0 < Dfun g t₀ x := (h.Dfun_pos_iff ht.le).2 hx
  have hb : 0 < 1 + t₀ * a (sig g t₀ x) := h.one_add_pos ht1 _
  have key := h.sig_key ht1 x
  set T : ℝ → ℝ := fun s => -(x + s) / (g x + g s) with hT
  have hT' : HasDerivAt T (-(1 + t₀ * a (sig g t₀ x)) / Dfun g t₀ x) (sig g t₀ x) := by
    have h1 : HasDerivAt (fun s : ℝ => -(x + s)) (-1) (sig g t₀ x) :=
      ((hasDerivAt_id _).const_add x).neg
    have h2 : HasDerivAt (fun s => g x + g s) (a (sig g t₀ x)) (sig g t₀ x) :=
      (h.hasDerivAt_g hc).const_add _
    have h3 : HasDerivAt T ((-1 * Dfun g t₀ x - -(x + sig g t₀ x) * a (sig g t₀ x)) /
        Dfun g t₀ x ^ 2) (sig g t₀ x) := h1.div h2 hD.ne'
    convert h3 using 1
    have h4 : x + sig g t₀ x = -(t₀ * Dfun g t₀ x) := by linarith
    rw [h4]
    field_simp
    ring
  have hloc : ∀ᶠ t in 𝓝 t₀, T (sig g t x) = t := by
    filter_upwards [h.eventually_small ht] with t ht'
    have hD' : 0 < Dfun g t x := (h.Dfun_pos_iff ht'.le).2 hx
    have key' := h.sig_key (t := t) (by linarith) x
    change -(x + sig g t x) / Dfun g t x = t
    rw [div_eq_iff hD'.ne']
    linarith
  have h5 : -(1 + t₀ * a (sig g t₀ x)) / Dfun g t₀ x ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 hb.ne') hD.ne'
  have h6 := HasDerivAt.of_local_left_inverse (h.continuousAt_sig (by linarith) x) hT' h5 hloc
  convert h6 using 1
  field_simp

/-- The derivative in `t` of the length of the sheared chord. -/
lemma hasDerivAt_Dfun (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) {x : ℝ} (hx : |x| < R)
    (hc : ContinuousAt a (sig g t₀ x)) :
    HasDerivAt (fun t => Dfun g t x)
      (-(Dfun g t₀ x * a (sig g t₀ x) / (1 + t₀ * a (sig g t₀ x)))) t₀ := by
  have h1 := h.hasDerivAt_sig ht hx hc
  have h2 : HasDerivAt (fun t => Dfun g t x)
      (a (sig g t₀ x) * -(Dfun g t₀ x / (1 + t₀ * a (sig g t₀ x)))) t₀ :=
    ((h.hasDerivAt_g hc).comp t₀ h1).const_add (g x)
  convert h2 using 1
  ring

lemma ae_continuousAt_sig (h : Setup R Λ a g) (ht : |t₀| * Λ < 1) :
    ∀ᵐ x, ContinuousAt a (sig g t₀ x) := by
  have hsc : {y | ¬ContinuousAt a y}.Countable := h.anti.countable_not_continuousAt
  have h1 : (sig g t₀ ⁻¹' {y | ¬ContinuousAt a y}).Countable :=
    hsc.preimage (h.strictAnti_sig ht).injective
  filter_upwards [h1.ae_notMem volume] with x hx
  simpa using hx

lemma ae_mem_Ioo (h : Setup R Λ a g) : ∀ᵐ x, x ∈ uIoc (-R) R → x ∈ Ioo (-R) R := by
  filter_upwards [(countable_singleton R).ae_notMem volume] with x hx hxI
  rw [uIoc_of_le (by linarith [h.R_pos])] at hxI
  exact ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩

/-- The slope of the lower boundary of the sheared body at the lower endpoint of the chord
labelled by `x`. -/
noncomputable def lowSlope (a g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  a (sig g t x) / (1 + t * a (sig g t x))

lemma measurable_lowSlope (h : Setup R Λ a g) {t : ℝ} (ht : |t| * Λ < 1) :
    Measurable (lowSlope a g t) := by
  have h1 : Measurable fun x => a (sig g t x) := h.anti.measurable.comp (h.measurable_sig ht)
  exact h1.div (measurable_const.add (measurable_const.mul h1))

lemma abs_lowSlope_le (h : Setup R Λ a g) {t : ℝ} (ht : |t| * Λ ≤ 1 / 2) (x : ℝ) :
    |lowSlope a g t x| ≤ 2 * Λ := by
  have h1 := (abs_le.1 (h.abs_mul_slope_le t (sig g t x))).1
  have h2 : (1 : ℝ) / 2 ≤ 1 + t * a (sig g t x) := by linarith
  rw [lowSlope, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + t * a (sig g t x)),
    div_le_iff₀ (by linarith)]
  nlinarith [h.bdd (sig g t x), h.Λ_pos]

lemma lowSlope_zero (h : Setup R Λ a g) (x : ℝ) : lowSlope a g 0 x = a (-x) := by
  simp [lowSlope, h.sig_zero]

/-- **Differentiation under the integral sign** for integrals of functions of the lengths of the
sheared chords. The function `Ψ` is assumed to be bounded and Lipschitz with respect to relative
variations of its argument, on the range of the chord lengths. -/
lemma hasDerivAt_integral_Dfun (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4)
    {Ψ Ψ' w : ℝ → ℝ} {B C W : ℝ} (hΨm : Measurable Ψ) (hΨ'm : Measurable Ψ')
    (hΨd : ∀ u, 0 < u → HasDerivAt Ψ (Ψ' u) u)
    (hΨb : ∀ u, 0 < u → u ≤ 4 * (g 0 + Λ * R) → |Ψ u| ≤ B)
    (hΨl : ∀ u v ε, 0 < u → 0 < v → u ≤ 4 * (g 0 + Λ * R) → v ≤ 4 * (g 0 + Λ * R) →
      |u - v| ≤ ε * u → |u - v| ≤ ε * v → |Ψ u - Ψ v| ≤ C * ε)
    (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    IntervalIntegrable (fun x => Ψ' (Dfun g t₀ x) * -(Dfun g t₀ x * lowSlope a g t₀ x) * w x)
        volume (-R) R ∧
      HasDerivAt (fun t => ∫ x in (-R)..R, Ψ (Dfun g t x) * w x)
        (∫ x in (-R)..R, Ψ' (Dfun g t₀ x) * -(Dfun g t₀ x * lowSlope a g t₀ x) * w x) t₀ := by
  have hR := h.R_pos
  have ht1 : |t₀| * Λ < 1 := by linarith
  have hs : {t : ℝ | |t| * Λ < 1 / 4} ∈ 𝓝 t₀ := h.eventually_small ht
  have hmeas : ∀ t, |t| * Λ < 1 / 4 → Measurable fun x => Ψ (Dfun g t x) * w x := fun t ht' =>
    (hΨm.comp (h.measurable_Dfun (by linarith))).mul hwm
  have hW : 0 ≤ W := (abs_nonneg _).trans (hwb 0)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume)
    (bound := fun _ => C * (2 * Λ) * W) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hs] with t ht'
    exact (hmeas t ht').aestronglyMeasurable
  · rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := B * W) measure_Ioc_lt_top.ne
      (hmeas t₀ ht).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h.ae_mem_Ioo] with x hx hxI
    have hxa := abs_lt.2 (hx hxI)
    have hD : 0 < Dfun g t₀ x := (h.Dfun_pos_iff ht.le).2 hxa
    have hDM := (le_abs_self _).trans (h.Dfun_le_bound ht.le hxa.le)
    have h1 := hΨb _ hD hDM
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul h1 (hwb x) (abs_nonneg _) ((abs_nonneg _).trans h1)
  · refine Measurable.aestronglyMeasurable ?_
    have hD := h.measurable_Dfun ht1
    exact ((hΨ'm.comp hD).mul (hD.mul (h.measurable_lowSlope ht1)).neg).mul hwm
  · filter_upwards [h.ae_mem_Ioo] with x hx hxI
    have hxa := abs_lt.2 (hx hxI)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht' s hs'
    simp only [mem_ofPred_eq] at ht' hs'
    have hD : 0 < Dfun g t x := (h.Dfun_pos_iff ht'.le).2 hxa
    have hD' : 0 < Dfun g s x := (h.Dfun_pos_iff hs'.le).2 hxa
    have hDM := (le_abs_self _).trans (h.Dfun_le_bound ht'.le hxa.le)
    have hDM' := (le_abs_self _).trans (h.Dfun_le_bound hs'.le hxa.le)
    have h1 := h.Dfun_sub_le (t := s) (t' := t) (by linarith) (by linarith) x
    have h2 := h.Dfun_sub_le (t := t) (t' := s) (by linarith) (by linarith) x
    rw [abs_of_pos hD'] at h1
    rw [abs_of_pos hD, abs_sub_comm, abs_sub_comm s t] at h2
    have h3 := hΨl _ _ (2 * Λ * |t - s|) hD hD' hDM hDM' h2 h1
    rw [Real.dist_eq, Real.dist_eq, ← sub_mul, abs_mul, Real.coe_nnabs]
    calc |Ψ (Dfun g t x) - Ψ (Dfun g s x)| * |w x|
        ≤ C * (2 * Λ * |t - s|) * W :=
          mul_le_mul h3 (hwb x) (abs_nonneg _) ((abs_nonneg _).trans h3)
      _ = C * (2 * Λ) * W * |t - s| := by ring
      _ ≤ |C * (2 * Λ) * W| * |t - s| :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
  · filter_upwards [h.ae_mem_Ioo, h.ae_continuousAt_sig ht1] with x hx hc hxI
    have hxa := abs_lt.2 (hx hxI)
    have hD : 0 < Dfun g t₀ x := (h.Dfun_pos_iff ht.le).2 hxa
    have h1 : HasDerivAt (fun t => Ψ (Dfun g t x) * w x)
        (Ψ' (Dfun g t₀ x) * -(Dfun g t₀ x * a (sig g t₀ x) / (1 + t₀ * a (sig g t₀ x))) * w x)
        t₀ := ((hΨd _ hD).comp t₀ (h.hasDerivAt_Dfun ht hxa hc)).mul_const (w x)
    convert h1 using 1
    simp only [lowSlope]
    ring

end Setup

end ChordVar

end BNT
