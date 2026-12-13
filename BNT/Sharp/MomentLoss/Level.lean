/-
# Level sets of profiles and the core estimate of Lemma 6.1

For a profile `A` (see `IsProfile`) the superlevel set `{s > 0 | l < A s}` is the interval
`(0, τ(l))`, where `τ` is the inverse function of `A`, and by the layer-cake formula
`∫₀^∞ A = ∫₀^∞ τ(l) dl`.

Given three profiles `A₀, A₁, A₂` with `A₁(0) = A₂(0)` coupled by the Prékopa inequality
`A₁(x) A₂(y) ≤ A₀((x+y)/2)²`, the *level gap* `D(l) = τ₀(l) - (τ₁(l) + τ₂(l))/2` is nonnegative
and integrates to `∫ A₀ - (∫ A₁ + ∫ A₂)/2`, a quarter of the loss of second moment. Near the top
level `a = A₁(0)` the gap is a quadratic polynomial in `a - l` up to a cubic error, and the
coefficient of its linear term is at most `8 κ - 2 δ`, where `δ = 1 - P₁(0) - P₂(0)` is the loss
of mass and `κ = A₀(0) - a`. Integrating against a quadratic kernel which is orthogonal to
constants and squares recovers this coefficient from the integral of `D` (`kernel_bound`), which
gives `δ ≲ ε²` whenever the loss is at most `ε⁴` (`core`).
-/
import BNT.Sharp.MomentLoss.Profile

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace MomentLoss

/-- The length of the superlevel set `{s > 0 | l < A s}`. -/
noncomputable def levelLen (A : ℝ → ℝ) (l : ℝ) : ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).real {s | l < A s}

lemma levelLen_nonneg (A : ℝ → ℝ) (l : ℝ) : 0 ≤ levelLen A l := measureReal_nonneg

namespace IsProfile

variable {A P g : ℝ → ℝ} {c : ℝ} (h : IsProfile A P g c)
include h

/-- The superlevel set at the level `A τ` is `(0, τ)`. -/
lemma levelLen_eq {τ l : ℝ} (hτ : 0 ≤ τ) (hA : A τ = l) : levelLen A l = τ := by
  have hset : {s | l < A s} ∩ Ioi 0 = Ioo 0 τ := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [← hA, h.strictAnti.lt_iff_gt]
    exact and_comm
  have hmeas : MeasurableSet {s | l < A s} :=
    (isOpen_lt continuous_const h.continuous).measurableSet
  rw [levelLen, Measure.real, Measure.restrict_apply hmeas, hset, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal hτ]

lemma levelLen_eq_zero {l : ℝ} (hl : A 0 ≤ l) : levelLen A l = 0 := by
  have hset : {s | l < A s} ∩ Ioi 0 = ∅ := by
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact absurd (h.strictAnti h2) (not_lt.2 (hl.trans h1.le))
  have hmeas : MeasurableSet {s | l < A s} :=
    (isOpen_lt continuous_const h.continuous).measurableSet
  rw [levelLen, Measure.real, Measure.restrict_apply hmeas, hset, measure_empty,
    ENNReal.toReal_zero]

/-- Every level in `(0, A 0]` is attained on `[0, ∞)`. -/
lemma exists_level {l : ℝ} (h0 : 0 < l) (h1 : l ≤ A 0) : ∃ τ, 0 ≤ τ ∧ A τ = l := by
  obtain ⟨N, hN, hN0⟩ :=
    ((h.tendsto_A.eventually (gt_mem_nhds h0)).and (eventually_ge_atTop 0)).exists
  obtain ⟨τ, hτ, hAτ⟩ := intermediate_value_Icc' hN0 h.continuous.continuousOn ⟨hN.le, h1⟩
  exact ⟨τ, hτ.1, hAτ⟩

/-- Layer-cake formula for a profile. -/
lemma integral_eq_levelLen : ∫ s in Ioi 0, A s = ∫ l in Ioi 0, levelLen A l :=
  Integrable.integral_eq_integral_meas_lt h.integrableOn_A (ae_of_all _ fun s => (h.pos s).le)

lemma integral_pos : 0 < ∫ s in Ioi 0, A s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => (h.pos s).le)
    h.integrableOn_A]
  have : Function.support A = univ := by
    ext s; simp [(h.pos s).ne']
  rw [this, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma integrableOn_levelLen : IntegrableOn (levelLen A) (Ioi 0) := by
  by_contra hni
  have h1 := h.integral_eq_levelLen
  rw [integral_undef hni] at h1
  exact h.integral_pos.ne' h1

end IsProfile

/-! ### Recovering the slope from the integral -/

/-- Integral of a quartic polynomial over `[0, ε]`. -/
lemma integral_quartic (a₀ a₁ a₂ a₃ a₄ ε : ℝ) :
    ∫ u in (0 : ℝ)..ε, (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) =
      a₀ * ε + a₁ * ε ^ 2 / 2 + a₂ * ε ^ 3 / 3 + a₃ * ε ^ 4 / 4 + a₄ * ε ^ 5 / 5 := by
  have hd : ∀ u ∈ uIcc 0 ε, HasDerivAt
      (fun u : ℝ => a₀ * u + a₁ * u ^ 2 / 2 + a₂ * u ^ 3 / 3 + a₃ * u ^ 4 / 4 + a₄ * u ^ 5 / 5)
      (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) u := by
    intro u _
    have h := (((((hasDerivAt_id' u).const_mul a₀).add
      (((hasDerivAt_pow 2 u).const_mul a₁).div_const 2)).add
      (((hasDerivAt_pow 3 u).const_mul a₂).div_const 3)).add
      (((hasDerivAt_pow 4 u).const_mul a₃).div_const 4)).add
      (((hasDerivAt_pow 5 u).const_mul a₄).div_const 5)
    convert h using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- **Recovering the slope from the integral.** If `D ≥ 0` on `[0, ε]` is within `η` of the
quadratic polynomial `d₀ + d₁ u + d₂ u²`, then `ε² |d₁| ≤ 36 (∫₀^ε D + ε η)`. The proof integrates
against the kernel `-36 + 192 s - 180 s²` (with `s = u/ε`), which is orthogonal to `1` and `s²`
on `[0, 1]` and is bounded by `36`. -/
lemma kernel_bound {D : ℝ → ℝ} {ε d₀ d₁ d₂ η : ℝ} (hε : 0 < ε)
    (hD : IntervalIntegrable D volume 0 ε) (hD0 : ∀ u ∈ Icc 0 ε, 0 ≤ D u)
    (hη : ∀ u ∈ Icc 0 ε, |D u - (d₀ + d₁ * u + d₂ * u ^ 2)| ≤ η) :
    ε ^ 2 * |d₁| ≤ 36 * ((∫ u in (0 : ℝ)..ε, D u) + ε * η) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun u => -36 + 192 * (u / ε) - 180 * (u / ε) ^ 2 := ⟨_, rfl⟩
  have hqc : Continuous q := by rw [hq]; fun_prop
  have hqb : ∀ u ∈ Icc 0 ε, |q u| ≤ 36 := by
    intro u hu
    have h0 : 0 ≤ u / ε := div_nonneg hu.1 hε.le
    have h1 : u / ε ≤ 1 := (div_le_one hε).2 hu.2
    rw [hq, abs_le]
    constructor
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    · nlinarith [sq_nonneg (u / ε - 8 / 15)]
  have hpc : Continuous fun u : ℝ => d₀ + d₁ * u + d₂ * u ^ 2 := by fun_prop
  have hI1 : ∫ u in (0 : ℝ)..ε, q u * (d₀ + d₁ * u + d₂ * u ^ 2) = ε ^ 2 * d₁ := by
    have e : (fun u => q u * (d₀ + d₁ * u + d₂ * u ^ 2)) = fun u =>
        (-36 * d₀) + (-36 * d₁ + 192 * d₀ / ε) * u +
          (-36 * d₂ + 192 * d₁ / ε - 180 * d₀ / ε ^ 2) * u ^ 2 +
          (192 * d₂ / ε - 180 * d₁ / ε ^ 2) * u ^ 3 + (-180 * d₂ / ε ^ 2) * u ^ 4 := by
      funext u
      rw [hq]
      field_simp
      ring
    rw [e, integral_quartic]
    field_simp
    ring
  have hqD : IntervalIntegrable (fun u => q u * D u) volume 0 ε :=
    hD.continuousOn_mul hqc.continuousOn
  have hqp : IntervalIntegrable (fun u => q u * (d₀ + d₁ * u + d₂ * u ^ 2)) volume 0 ε :=
    (hqc.mul hpc).intervalIntegrable _ _
  have hI2 : |∫ u in (0 : ℝ)..ε, q u * D u| ≤ 36 * ∫ u in (0 : ℝ)..ε, D u := by
    refine (intervalIntegral.abs_integral_le_integral_abs hε.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hε.le hqD.abs (hD.const_mul 36) fun u hu => ?_
    rw [abs_mul, abs_of_nonneg (hD0 u hu)]
    exact mul_le_mul_of_nonneg_right (hqb u hu) (hD0 u hu)
  have hI3 : |∫ u in (0 : ℝ)..ε, q u * (D u - (d₀ + d₁ * u + d₂ * u ^ 2))| ≤ 36 * (ε * η) := by
    have hint : IntervalIntegrable (fun u => q u * (D u - (d₀ + d₁ * u + d₂ * u ^ 2)))
        volume 0 ε := (hD.sub (hpc.intervalIntegrable _ _)).continuousOn_mul hqc.continuousOn
    refine (intervalIntegral.abs_integral_le_integral_abs hε.le).trans ?_
    have hconst : ∫ _u in (0 : ℝ)..ε, 36 * η = 36 * (ε * η) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hε.le hint.abs intervalIntegrable_const
      fun u hu => ?_
    rw [abs_mul]
    exact mul_le_mul (hqb u hu) (hη u hu) (abs_nonneg _) (by norm_num)
  have hsplit : ∫ u in (0 : ℝ)..ε, q u * (d₀ + d₁ * u + d₂ * u ^ 2) =
      (∫ u in (0 : ℝ)..ε, q u * D u) -
        ∫ u in (0 : ℝ)..ε, q u * (D u - (d₀ + d₁ * u + d₂ * u ^ 2)) := by
    rw [← intervalIntegral.integral_sub hqD
      ((hD.sub (hpc.intervalIntegrable _ _)).continuousOn_mul hqc.continuousOn)]
    congr 1
    funext u
    ring
  have hfin : |ε ^ 2 * d₁| ≤ 36 * (∫ u in (0 : ℝ)..ε, D u) + 36 * (ε * η) := by
    rw [← hI1, hsplit]
    exact (abs_sub _ _).trans (add_le_add hI2 hI3)
  rw [abs_mul, abs_of_pos (pow_pos hε 2)] at hfin
  linarith

/-! ### Three coupled profiles -/

/-- The level gap `D(l) = τ₀(l) - (τ₁(l) + τ₂(l))/2`. -/
noncomputable def levelGap (A₀ A₁ A₂ : ℝ → ℝ) (l : ℝ) : ℝ :=
  levelLen A₀ l - (levelLen A₁ l + levelLen A₂ l) / 2

/-- A quarter of the loss of second moment: `∫₀^∞ A₀ - (∫₀^∞ A₁ + ∫₀^∞ A₂)/2`. -/
noncomputable def quarterLoss (A₀ A₁ A₂ : ℝ → ℝ) : ℝ :=
  (∫ s in Ioi 0, A₀ s) - ((∫ s in Ioi 0, A₁ s) + ∫ s in Ioi 0, A₂ s) / 2

section Core

variable {A₀ P₀ g₀ A₁ P₁ g₁ A₂ P₂ g₂ : ℝ → ℝ} {c : ℝ}

lemma apply_zero_le (h₀ : IsProfile A₀ P₀ g₀ c) (heq : A₁ 0 = A₂ 0)
    (hcpl : ∀ x y, 0 ≤ x → 0 ≤ y → A₁ x * A₂ y ≤ A₀ ((x + y) / 2) ^ 2) : A₁ 0 ≤ A₀ 0 := by
  have h := hcpl 0 0 le_rfl le_rfl
  rw [← heq, add_zero, zero_div] at h
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [h₀.pos 0]

lemma levelGap_nonneg (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) (heq : A₁ 0 = A₂ 0)
    (hcpl : ∀ x y, 0 ≤ x → 0 ≤ y → A₁ x * A₂ y ≤ A₀ ((x + y) / 2) ^ 2) {l : ℝ} (hl : 0 < l) :
    0 ≤ levelGap A₀ A₁ A₂ l := by
  rcases le_or_gt (A₁ 0) l with hle | hlt
  · rw [levelGap, h₁.levelLen_eq_zero hle, h₂.levelLen_eq_zero (heq ▸ hle)]
    simpa using levelLen_nonneg A₀ l
  · obtain ⟨τ₁, hτ₁, hA₁⟩ := h₁.exists_level hl hlt.le
    obtain ⟨τ₂, hτ₂, hA₂⟩ := h₂.exists_level hl (heq ▸ hlt.le)
    have hc := hcpl τ₁ τ₂ hτ₁ hτ₂
    rw [hA₁, hA₂] at hc
    have hm : l ≤ A₀ ((τ₁ + τ₂) / 2) := by
      by_contra hlt'
      rw [not_le] at hlt'
      nlinarith [h₀.pos ((τ₁ + τ₂) / 2)]
    have h0 : l ≤ A₀ 0 := hm.trans (h₀.strictAnti.antitone (by positivity))
    obtain ⟨τ₀, hτ₀, hA₀⟩ := h₀.exists_level hl h0
    have hle : (τ₁ + τ₂) / 2 ≤ τ₀ := by
      rw [← hA₀] at hm
      exact h₀.strictAnti.le_iff_ge.1 hm
    rw [levelGap, h₀.levelLen_eq hτ₀ hA₀, h₁.levelLen_eq hτ₁ hA₁, h₂.levelLen_eq hτ₂ hA₂]
    linarith

lemma integrableOn_levelGap (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) : IntegrableOn (levelGap A₀ A₁ A₂) (Ioi 0) :=
  h₀.integrableOn_levelLen.sub
    ((h₁.integrableOn_levelLen.add h₂.integrableOn_levelLen).div_const 2)

lemma integral_levelGap (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) :
    ∫ l in Ioi 0, levelGap A₀ A₁ A₂ l = quarterLoss A₀ A₁ A₂ := by
  have hi : Integrable (fun l => (levelLen A₁ l + levelLen A₂ l) / 2)
      (volume.restrict (Ioi 0)) :=
    (h₁.integrableOn_levelLen.add h₂.integrableOn_levelLen).div_const 2
  have i₀ : Integrable (fun l => levelLen A₀ l) (volume.restrict (Ioi 0)) :=
    h₀.integrableOn_levelLen
  have i₁ : Integrable (fun l => levelLen A₁ l) (volume.restrict (Ioi 0)) :=
    h₁.integrableOn_levelLen
  have i₂ : Integrable (fun l => levelLen A₂ l) (volume.restrict (Ioi 0)) :=
    h₂.integrableOn_levelLen
  show ∫ l in Ioi 0, (levelLen A₀ l - (levelLen A₁ l + levelLen A₂ l) / 2) = _
  rw [integral_sub i₀ hi, integral_div, integral_add i₁ i₂, ← h₀.integral_eq_levelLen,
    ← h₁.integral_eq_levelLen, ← h₂.integral_eq_levelLen, quarterLoss]

lemma setIntegral_levelGap_le (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) (heq : A₁ 0 = A₂ 0)
    (hcpl : ∀ x y, 0 ≤ x → 0 ≤ y → A₁ x * A₂ y ≤ A₀ ((x + y) / 2) ^ 2) {S : Set ℝ}
    (hS : S ⊆ Ioi 0) : ∫ l in S, levelGap A₀ A₁ A₂ l ≤ quarterLoss A₀ A₁ A₂ := by
  rw [← integral_levelGap h₀ h₁ h₂]
  exact setIntegral_mono_set (integrableOn_levelGap h₀ h₁ h₂)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun l hl => levelGap_nonneg h₀ h₁ h₂ heq hcpl hl))
    (LE.le.eventuallySubset hS)

/-- The levels between `A₁(0)` and `A₀(0)` contribute at least `(A₀(0) - A₁(0))²`. -/
lemma sq_sub_le_quarterLoss (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) (heq : A₁ 0 = A₂ 0)
    (hcpl : ∀ x y, 0 ≤ x → 0 ≤ y → A₁ x * A₂ y ≤ A₀ ((x + y) / 2) ^ 2)
    (hP₀ : P₀ 0 ≤ 1 / 2) : (A₀ 0 - A₁ 0) ^ 2 ≤ quarterLoss A₀ A₁ A₂ := by
  have hab := apply_zero_le h₀ heq hcpl
  have ha := h₁.pos 0
  have hsub : Ioc (A₁ 0) (A₀ 0) ⊆ Ioi 0 := fun l hl => ha.trans hl.1
  have hint : IntervalIntegrable (levelGap A₀ A₁ A₂) volume (A₁ 0) (A₀ 0) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((integrableOn_levelGap h₀ h₁ h₂).mono_set hsub)
  have h1 : ∫ l in (A₁ 0)..(A₀ 0), 2 * (A₀ 0 - l) = (A₀ 0 - A₁ 0) ^ 2 := by
    have hd : ∀ l ∈ uIcc (A₁ 0) (A₀ 0),
        HasDerivAt (fun l : ℝ => -(A₀ 0 - l) ^ 2) (2 * (A₀ 0 - l)) l := by
      intro l _
      have := (((hasDerivAt_id' l).const_sub (A₀ 0)).pow 2).neg
      convert this using 1
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have h2 : ∫ l in (A₁ 0)..(A₀ 0), 2 * (A₀ 0 - l) ≤
      ∫ l in (A₁ 0)..(A₀ 0), levelGap A₀ A₁ A₂ l := by
    refine intervalIntegral.integral_mono_on hab
      (Continuous.intervalIntegrable (by fun_prop) _ _) hint fun l hl => ?_
    obtain ⟨τ₀, hτ₀, hA₀⟩ := h₀.exists_level (ha.trans_le hl.1) hl.2
    rw [levelGap, h₀.levelLen_eq hτ₀ hA₀, h₁.levelLen_eq_zero hl.1,
      h₂.levelLen_eq_zero (heq ▸ hl.1)]
    have h3 := h₀.drop_le hτ₀
    have h4 : P₀ 0 * τ₀ ≤ 1 / 2 * τ₀ := mul_le_mul_of_nonneg_right hP₀ hτ₀
    rw [hA₀] at h3
    linarith
  rw [← h1]
  refine h2.trans ?_
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_levelGap_le h₀ h₁ h₂ heq hcpl hsub

/-- Near the top level `A₁(0)` the level gap is a quadratic polynomial up to a cubic error. -/
lemma levelGap_expansion (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) (heq : A₁ 0 = A₂ 0) (hab : A₁ 0 ≤ A₀ 0) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : A₀ 0 - A₁ 0 + u ≤ c ^ 2 / 4) :
    |levelGap A₀ A₁ A₂ (A₁ 0 - u) -
      ((A₀ 0 - A₁ 0) / P₀ 0 + g₀ 0 * (A₀ 0 - A₁ 0) ^ 2 / (2 * P₀ 0 ^ 3) +
        (1 / P₀ 0 + g₀ 0 * (A₀ 0 - A₁ 0) / P₀ 0 ^ 3 - (1 / P₁ 0 + 1 / P₂ 0) / 2) * u +
        (g₀ 0 / (2 * P₀ 0 ^ 3) - (g₁ 0 / (2 * P₁ 0 ^ 3) + g₂ 0 / (2 * P₂ 0 ^ 3)) / 2) *
          u ^ 2)| ≤
      7 / c ^ 5 * ((A₀ 0 - A₁ 0 + u) ^ 3 + u ^ 3) := by
  have hc := h₁.c_pos
  have ha : c ^ 2 / 2 < A₁ 0 := by
    have := h₁.sq_lt_apply_zero
    have : c ^ 2 ≤ P₁ 0 ^ 2 := pow_le_pow_left₀ hc.le h₁.c_le 2
    linarith
  have hu' : u ≤ c ^ 2 / 4 := by linarith
  have hl : 0 < A₁ 0 - u := by nlinarith [pow_pos hc 2]
  obtain ⟨τ₁, hτ₁, hA₁⟩ := h₁.exists_level hl (by linarith)
  obtain ⟨τ₂, hτ₂, hA₂⟩ := h₂.exists_level hl (by linarith)
  obtain ⟨τ₀, hτ₀, hA₀⟩ := h₀.exists_level hl (by linarith)
  have e₁ := h₁.level_expansion hu' hτ₁ hA₁
  have e₂ := h₂.level_expansion hu' hτ₂ (by rw [hA₂, heq])
  have e₀ := h₀.level_expansion hu hτ₀ (by rw [hA₀]; ring)
  rw [levelGap, h₀.levelLen_eq hτ₀ hA₀, h₁.levelLen_eq hτ₁ hA₁, h₂.levelLen_eq hτ₂ hA₂]
  obtain ⟨C, hC⟩ : ∃ C, C = 7 / c ^ 5 := ⟨_, rfl⟩
  rw [← hC] at e₀ e₁ e₂ ⊢
  have key : τ₀ - (τ₁ + τ₂) / 2 -
      ((A₀ 0 - A₁ 0) / P₀ 0 + g₀ 0 * (A₀ 0 - A₁ 0) ^ 2 / (2 * P₀ 0 ^ 3) +
        (1 / P₀ 0 + g₀ 0 * (A₀ 0 - A₁ 0) / P₀ 0 ^ 3 - (1 / P₁ 0 + 1 / P₂ 0) / 2) * u +
        (g₀ 0 / (2 * P₀ 0 ^ 3) - (g₁ 0 / (2 * P₁ 0 ^ 3) + g₂ 0 / (2 * P₂ 0 ^ 3)) / 2) *
          u ^ 2) =
      (τ₀ - (A₀ 0 - A₁ 0 + u) / P₀ 0 - g₀ 0 * (A₀ 0 - A₁ 0 + u) ^ 2 / (2 * P₀ 0 ^ 3)) -
        ((τ₁ - u / P₁ 0 - g₁ 0 * u ^ 2 / (2 * P₁ 0 ^ 3)) +
          (τ₂ - u / P₂ 0 - g₂ 0 * u ^ 2 / (2 * P₂ 0 ^ 3))) / 2 := by
    ring
  rw [key]
  rw [abs_le] at e₀ e₁ e₂ ⊢
  constructor <;> linarith [e₀.1, e₀.2, e₁.1, e₁.2, e₂.1, e₂.2]

/-- **Core estimate.** For three coupled profiles with `P₀(0) = 1/2`, total mass
`P₁(0) + P₂(0) = 1 - δ` and loss at most `ε⁴`, the loss of mass `δ` is `O(ε²)`. -/
theorem core (h₀ : IsProfile A₀ P₀ g₀ c) (h₁ : IsProfile A₁ P₁ g₁ c)
    (h₂ : IsProfile A₂ P₂ g₂ c) (heq : A₁ 0 = A₂ 0)
    (hcpl : ∀ x y, 0 ≤ x → 0 ≤ y → A₁ x * A₂ y ≤ A₀ ((x + y) / 2) ^ 2)
    (hP₀ : P₀ 0 = 1 / 2) {δ ε : ℝ} (hsum : P₁ 0 + P₂ 0 = 1 - δ)
    (hε : 0 < ε) (hεc : ε ≤ c ^ 2 / 8) (hE : quarterLoss A₀ A₁ A₂ ≤ ε ^ 4 / 4) :
    δ ≤ (7 + 162 * (7 / c ^ 5)) * ε ^ 2 := by
  have hc := h₀.c_pos
  have hc2 : c ≤ 1 / 2 := hP₀ ▸ h₀.c_le
  have hcc : c ^ 2 ≤ 1 / 4 := by nlinarith
  have hε1 : ε ≤ 1 := by linarith
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hab := apply_zero_le h₀ heq hcpl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = A₀ 0 - A₁ 0 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; linarith
  have hκ2 : κ ^ 2 ≤ ε ^ 4 / 4 := by
    rw [hκ]; exact (sq_sub_le_quarterLoss h₀ h₁ h₂ heq hcpl hP₀.le).trans hE
  have hκε : κ ≤ ε ^ 2 / 2 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos hε2 hε2]
  have hκε' : κ ≤ ε := by nlinarith
  obtain ⟨C, hC⟩ : ∃ C, C = 7 / c ^ 5 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = κ / P₀ 0 + g₀ 0 * κ ^ 2 / (2 * P₀ 0 ^ 3) := ⟨_, rfl⟩
  obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = 1 / P₀ 0 + g₀ 0 * κ / P₀ 0 ^ 3 - (1 / P₁ 0 + 1 / P₂ 0) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = g₀ 0 / (2 * P₀ 0 ^ 3) -
      (g₁ 0 / (2 * P₁ 0 ^ 3) + g₂ 0 / (2 * P₂ 0 ^ 3)) / 2 := ⟨_, rfl⟩
  have hexp : ∀ u ∈ Icc 0 ε, |levelGap A₀ A₁ A₂ (A₁ 0 - u) - (d₀ + d₁ * u + d₂ * u ^ 2)| ≤
      9 * C * ε ^ 3 := by
    intro u hu
    have h1 := levelGap_expansion h₀ h₁ h₂ heq hab hu.1 (u := u) (by rw [← hκ]; linarith [hu.2])
    rw [← hκ, ← hd₀, ← hd₁, ← hd₂, ← hC] at h1
    refine h1.trans ?_
    have h2 : (κ + u) ^ 3 ≤ (2 * ε) ^ 3 :=
      pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) 3
    have h3 : u ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ hu.1 hu.2 3
    have h4 : C * ((κ + u) ^ 3 + u ^ 3) ≤ C * ((2 * ε) ^ 3 + ε ^ 3) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC0.le
    linarith [h4, show C * ((2 * ε) ^ 3 + ε ^ 3) = 9 * C * ε ^ 3 by ring]
  have ha : c ^ 2 / 2 < A₁ 0 := by
    have := h₁.sq_lt_apply_zero
    have : c ^ 2 ≤ P₁ 0 ^ 2 := pow_le_pow_left₀ hc.le h₁.c_le 2
    linarith
  have haε : 0 < A₁ 0 - ε := by linarith
  have hsub : Ioc (A₁ 0 - ε) (A₁ 0) ⊆ Ioi 0 := fun l hl => haε.trans hl.1
  have hD' : IntervalIntegrable (levelGap A₀ A₁ A₂) volume (A₁ 0) (A₁ 0 - ε) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((integrableOn_levelGap h₀ h₁ h₂).mono_set hsub)).symm
  have hD : IntervalIntegrable (fun u => levelGap A₀ A₁ A₂ (A₁ 0 - u)) volume 0 ε := by
    have := hD'.comp_sub_left (A₁ 0)
    simpa using this
  have hD0 : ∀ u ∈ Icc 0 ε, 0 ≤ levelGap A₀ A₁ A₂ (A₁ 0 - u) := fun u hu =>
    levelGap_nonneg h₀ h₁ h₂ heq hcpl (by linarith [hu.2])
  have hint : ∫ u in (0 : ℝ)..ε, levelGap A₀ A₁ A₂ (A₁ 0 - u) ≤ ε ^ 4 / 4 := by
    rw [intervalIntegral.integral_comp_sub_left (fun l => levelGap A₀ A₁ A₂ l) (A₁ 0), sub_zero,
      intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_levelGap_le h₀ h₁ h₂ heq hcpl hsub).trans hE
  have hk := kernel_bound hε hD hD0 hexp
  have hd₁' : |d₁| ≤ (9 + 324 * C) * ε ^ 2 := by
    have : ε ^ 2 * |d₁| ≤ ε ^ 2 * ((9 + 324 * C) * ε ^ 2) := by
      have e : ε ^ 2 * ((9 + 324 * C) * ε ^ 2) = 36 * (ε ^ 4 / 4 + ε * (9 * C * ε ^ 3)) := by ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left this hε2
  have hd₁'' : d₁ ≤ 8 * κ - 2 * δ := by
    have hp₁ := h₁.P_pos 0
    have hp₂ := h₂.P_pos 0
    have hδ1 : 0 < 1 - δ := by linarith
    have h1 : 4 / (P₁ 0 + P₂ 0) ≤ 1 / P₁ 0 + 1 / P₂ 0 := by
      rw [div_add_div _ _ hp₁.ne' hp₂.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (P₁ 0 - P₂ 0)]
    have h2 : 4 + 4 * δ ≤ 4 / (P₁ 0 + P₂ 0) := by
      rw [hsum, le_div_iff₀ hδ1]
      nlinarith [sq_nonneg δ]
    have h3 : g₀ 0 * κ ≤ κ := mul_le_of_le_one_left hκ0 (h₀.g_le_one 0)
    have e1 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
    have e2 : g₀ 0 * κ / (1 / 2 : ℝ) ^ 3 = 8 * (g₀ 0 * κ) := by ring
    rw [hd₁, hP₀, e1, e2]
    linarith
  have h5 := neg_abs_le d₁
  rw [← hC]
  nlinarith

end Core

end MomentLoss

end BNT
