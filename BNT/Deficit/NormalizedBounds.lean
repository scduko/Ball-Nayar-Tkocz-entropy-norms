/-
# The density cap (5.9) and the normalized bounds of Lemma 5.2

* `abs_moment_ge_of_le`, `density_cap`: the two bounds (5.9) for a random variable `W` whose
  density is bounded by `Λ`: `E|W - b| ≥ 1/(4Λ)` and `E(W - b)² ≥ 1/(12Λ²)`, in unnormalized form
  and for probability densities.
* `normalized_bounds`: **Lemma 5.2**, i.e. (5.8). For a continuous even log-concave density `F`
  on `ℝ²` normalized by (5.3), `p(0) = F(0,0) = 1`, and every `r`,
  `p(r)³/12 ≤ M(r) ≤ M(0) ≤ 1/2` and `σ''(0) ≤ 12^{3/2} π²/16`,
  where `p`, `M` are the mass and the unnormalized centered second moment of the section at `r`
  and `σ(t)` is the standard deviation of `Z + tY`.
* `sigma_curvature`: (5.2), `σ''(0) = det Σ / σ(0)³ > 0`.

Auxiliary statements (namespace `NB`): an integrable log-concave function on `ℝ` has a finite
second moment (`NB.integrable_one_add_sq_mul`; no evenness is assumed, so this applies to every
section `F(z, ·)`), and the determinant bound `F(0) √(det Σ) ≤ π/4` for continuous even
log-concave densities (`NB.det_bound`).
-/
import BNT.Deficit.Determinant
import BNT.CentralSection

open MeasureTheory Real Set

namespace BNT

namespace NB

/-- The derivative of the quadratic `Q(s) = a + 2 s b + s² d`. -/
lemma hasDerivAt_quad (a b d t : ℝ) :
    HasDerivAt (fun s => a + 2 * s * b + s ^ 2 * d) (2 * b + 2 * t * d) t := by
  have := ((((hasDerivAt_id t).const_mul 2).mul_const b).const_add a).add
    ((hasDerivAt_pow 2 t).mul_const d)
  convert this using 1
  · funext s; simp only [Pi.add_apply, id_eq]
  · simp

/-- `(√Q)' = (b + t d) / √Q`. -/
lemma hasDerivAt_sqrt_quad (a b d : ℝ) {t : ℝ} (hQ : 0 < a + 2 * t * b + t ^ 2 * d) :
    HasDerivAt (fun s => Real.sqrt (a + 2 * s * b + s ^ 2 * d))
      ((b + t * d) / Real.sqrt (a + 2 * t * b + t ^ 2 * d)) t := by
  have h2 := (hasDerivAt_quad a b d t).sqrt hQ.ne'
  convert h2 using 1
  have hs : 0 < Real.sqrt (a + 2 * t * b + t ^ 2 * d) := Real.sqrt_pos.2 hQ
  field_simp

/-- `(√Q)'' = (a d - b²) / Q^{3/2}`. -/
lemma hasDerivAt_div_sqrt_quad (a b d : ℝ) {t : ℝ} (hQ : 0 < a + 2 * t * b + t ^ 2 * d) :
    HasDerivAt (fun s => (b + s * d) / Real.sqrt (a + 2 * s * b + s ^ 2 * d))
      ((a * d - b ^ 2) /
        ((a + 2 * t * b + t ^ 2 * d) * Real.sqrt (a + 2 * t * b + t ^ 2 * d))) t := by
  have hs : 0 < Real.sqrt (a + 2 * t * b + t ^ 2 * d) := Real.sqrt_pos.2 hQ
  have hnum : HasDerivAt (fun s => b + s * d) d t := by
    convert ((hasDerivAt_id t).mul_const d).const_add b using 1
    · funext s; simp only [id_eq]
    · ring
  have h2 := hnum.div ((hasDerivAt_quad a b d t).sqrt hQ.ne') hs.ne'
  convert h2 using 1
  have hsq := Real.sq_sqrt hQ.le
  generalize Real.sqrt (a + 2 * t * b + t ^ 2 * d) = S at hs hsq ⊢
  rw [← hsq]
  field_simp
  linear_combination (-d) * hsq

/-- One-sided exponential tail of an integrable log-concave function on `ℝ` which is positive
at `0`. -/
lemma exists_tail_bound {g : ℝ → ℝ} (hg : IsLogConcave g) (hint : Integrable g)
    (h0 : 0 < g 0) :
    ∃ R c : ℝ, 0 < R ∧ 0 < c ∧ ∀ y, R < y → g y ≤ g 0 * Real.exp (-c * y) := by
  obtain ⟨z₁, hz₁, hpz₁⟩ : ∃ z₁ > 0, g z₁ < g 0 * Real.exp (-1) := by
    by_contra! h
    have hpos : 0 < g 0 * Real.exp (-1) := mul_pos h0 (Real.exp_pos _)
    have hc : IntegrableOn (fun _ => g 0 * Real.exp (-1)) (Ioi (0 : ℝ)) := by
      refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz => ?_
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      exact h z hz
    rw [integrableOn_const_iff, Real.volume_Ioi] at hc
    rcases hc with hc | hc
    · rw [eNorm_eq_zero] at hc
      exact hpos.ne' hc
    · exact lt_irrefl _ hc
  refine ⟨z₁, 1 / z₁, hz₁, by positivity, fun y hy => ?_⟩
  refine Dens.le_laplace_of_lt hg h0 (1 / z₁) hz₁.le hy ?_
  have e : -(1 / z₁) * z₁ = -1 := by field_simp
  rw [e]
  exact hpz₁

/-- An integrable log-concave function on `ℝ` which is positive at `0` has a finite second
moment. -/
lemma integrable_sq_mul_of_pos {g : ℝ → ℝ} (hg : IsLogConcave g) (hint : Integrable g)
    (h0 : 0 < g 0) : Integrable fun y => y ^ 2 * g y := by
  obtain ⟨R₁, c₁, hR₁, hc₁, h₁⟩ := exists_tail_bound hg hint h0
  have hg' : IsLogConcave (fun y => g (-y)) := by
    refine ⟨fun y => hg.nonneg _, fun x y θ hθ0 hθ1 => ?_⟩
    have := hg.2 (-x) (-y) θ hθ0 hθ1
    convert this using 2
    simp only [smul_eq_mul]
    ring
  have h00 : 0 < g (-0) := by rw [neg_zero]; exact h0
  obtain ⟨R₂, c₂, hR₂, hc₂, h₂⟩ := exists_tail_bound hg' hint.comp_neg h00
  obtain ⟨R, hR⟩ : ∃ R, R = max R₁ R₂ := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = min c₁ c₂ := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ lt_min hc₁ hc₂
  have hRR₁ : R₁ ≤ R := hR ▸ le_max_left R₁ R₂
  have hRR₂ : R₂ ≤ R := hR ▸ le_max_right R₁ R₂
  have hcc₁ : c ≤ c₁ := hcdef ▸ min_le_left _ _
  have hcc₂ : c ≤ c₂ := hcdef ▸ min_le_right _ _
  have hb : ∀ y, R < |y| → g y ≤ g 0 * Real.exp (-c * |y|) := by
    intro y hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy ⊢
      refine (h₁ y (hRR₁.trans_lt hy)).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0.le
      nlinarith
    · rw [abs_of_nonpos hy0] at hy ⊢
      have h := h₂ (-y) (hRR₂.trans_lt hy)
      simp only [neg_neg, neg_zero] at h
      refine h.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0.le
      nlinarith
  have hmeas : Measurable fun y : ℝ => y ^ 2 * g y :=
    (continuous_pow 2).measurable.mul hg.measurable
  have hdom : Integrable fun y => R ^ 2 * g y + g 0 * (y ^ 2 * Real.exp (-c * |y|)) :=
    (hint.const_mul _).add ((Dens.integrable_sq_mul_exp_neg_mul_abs hc).const_mul _)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg y) (hg.nonneg y))]
  have h3 : 0 ≤ g 0 * (y ^ 2 * Real.exp (-c * |y|)) :=
    mul_nonneg h0.le (mul_nonneg (sq_nonneg y) (Real.exp_pos _).le)
  have h2 : 0 ≤ R ^ 2 * g y := mul_nonneg (sq_nonneg R) (hg.nonneg y)
  rcases le_or_gt |y| R with hy | hy
  · have h1 : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    have h4 := mul_le_mul_of_nonneg_right h1 (hg.nonneg y)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hb y hy) (sq_nonneg y)
    calc y ^ 2 * g y ≤ y ^ 2 * (g 0 * Real.exp (-c * |y|)) := h1
      _ = g 0 * (y ^ 2 * Real.exp (-c * |y|)) := by ring
      _ ≤ _ := by linarith

/-- An integrable log-concave function on `ℝ` has a finite second moment. -/
lemma integrable_one_add_sq_mul {g : ℝ → ℝ} (hg : IsLogConcave g) (hint : Integrable g) :
    Integrable fun y => (1 + y ^ 2) * g y := by
  by_cases h : ∃ x₀, 0 < g x₀
  · obtain ⟨x₀, hx₀⟩ := h
    have hg' : IsLogConcave (fun y => g (x₀ + y)) := by
      refine ⟨fun y => hg.nonneg _, fun x y θ hθ0 hθ1 => ?_⟩
      have := hg.2 (x₀ + x) (x₀ + y) θ hθ0 hθ1
      convert this using 2
      simp only [smul_eq_mul]
      ring
    have h00 : 0 < g (x₀ + 0) := by rw [add_zero]; exact hx₀
    have h2 := integrable_sq_mul_of_pos hg' (hint.comp_add_left x₀) h00
    have h3 : Integrable fun u => (u - x₀) ^ 2 * g u := by
      have := h2.comp_sub_right x₀
      refine this.congr (ae_of_all _ fun u => ?_)
      simp only [add_sub_cancel]
    have hc1 : Continuous fun u : ℝ => 1 + u ^ 2 := by fun_prop
    have hmeas : Measurable fun u : ℝ => (1 + u ^ 2) * g u := hc1.measurable.mul hg.measurable
    have hdom : Integrable fun u => (1 + 2 * x₀ ^ 2) * g u + 2 * ((u - x₀) ^ 2 * g u) :=
      (hint.const_mul _).add (h3.const_mul _)
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hpos : 0 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos (hg.nonneg u))]
    have h4 : 1 + u ^ 2 ≤ (1 + 2 * x₀ ^ 2) + 2 * (u - x₀) ^ 2 := by
      nlinarith [sq_nonneg (u - 2 * x₀)]
    calc (1 + u ^ 2) * g u ≤ ((1 + 2 * x₀ ^ 2) + 2 * (u - x₀) ^ 2) * g u :=
          mul_le_mul_of_nonneg_right h4 (hg.nonneg u)
      _ = _ := by ring
  · push Not at h
    have h0 : ∀ y, g y = 0 := fun y => le_antisymm (h y) (hg.nonneg y)
    simp [h0]

/-- An even log-concave function on a real vector space is maximal at the origin. -/
lemma le_zero_of_even {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : IsLogConcave f) (heven : ∀ x, f (-x) = f x) (x : E) : f x ≤ f 0 := by
  have h := hf.2 x (-x) (1 / 2) (by norm_num) (by norm_num)
  have e : (1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    norm_num
  rw [e, heven] at h
  have hz := hf.nonneg x
  calc f x = f x ^ (1 - 1 / 2 : ℝ) * f x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' hz (by norm_num)]; norm_num
    _ ≤ f 0 := h

/-- The determinant bound of Lemma 5.2 in unnormalized form, `F(0) √(det Σ) ≤ π / 4`, for a
continuous even log-concave density. -/
theorem det_bound {F : ℝ × ℝ → ℝ} (hE : IsEvenLogConcaveDensity F) (hc : Continuous F) :
    F 0 * Real.sqrt (planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2) ≤
      π / 4 := by
  have hD := hE.det_pos
  obtain ⟨hVi, hVI⟩ := Det.integral_inv_quadratic hE.planarMoment_zero_two_pos hD
  set a := planarMoment F 2 0
  set b := planarMoment F 1 1
  set c := planarMoment F 0 2
  have hpt : ∀ t, F 0 * ∫ y, |y| * F (-(t * y), y) ≤
      (4 : ℝ)⁻¹ * (a + 2 * t * b + t ^ 2 * c)⁻¹ := by
    intro t
    have h1 := Det.ray_bound hE hc t
    have hV := Det.quad_pos hE t
    have h2 := sq_mul_moment_le (hE.lineDensity_isLogConcave t) (hE.lineDensity_even t)
      (hE.integrable_lineDensity t) (hE.integral_lineDensity t)
    rw [hE.integral_sq_lineDensity] at h2
    refine h1.trans ?_
    rw [← one_div, ← one_div, div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    nlinarith [h2]
  have hF0 : 0 ≤ F 0 := hE.logConcave.nonneg 0
  have hr : 0 < Real.sqrt (a * c - b ^ 2) := Real.sqrt_pos.2 hD
  have hmain : F 0 ≤ (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) := by
    calc F 0 = F 0 * ∫ t, ∫ y, |y| * F (-(t * y), y) := by
          rw [Det.integral_abs_mul_ray hE hc, mul_one]
      _ = ∫ t, F 0 * ∫ y, |y| * F (-(t * y), y) := (integral_const_mul _ _).symm
      _ ≤ ∫ t, (4 : ℝ)⁻¹ * (a + 2 * t * b + t ^ 2 * c)⁻¹ :=
          integral_mono_of_nonneg
            (ae_of_all _ fun t => mul_nonneg hF0
              (integral_nonneg fun y => mul_nonneg (abs_nonneg y) (hE.logConcave.nonneg _)))
            (hVi.const_mul _) (ae_of_all _ hpt)
      _ = (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) := by rw [integral_const_mul, hVI]
  calc F 0 * Real.sqrt (a * c - b ^ 2)
      ≤ (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) * Real.sqrt (a * c - b ^ 2) :=
        mul_le_mul_of_nonneg_right hmain hr.le
    _ = π / 4 := by field_simp

end NB

/-- (5.9), first absolute moment, unnormalized: a function `0 ≤ g ≤ Λ` has first absolute moment
about `b` at least `(∫ g)² / (4Λ)`. -/
theorem abs_moment_ge_of_le {g : ℝ → ℝ} {Λ : ℝ} (b : ℝ) (hΛ : 0 < Λ) (hg0 : ∀ y, 0 ≤ g y)
    (hgΛ : ∀ y, g y ≤ Λ) (hg : Integrable g) (hg1 : Integrable fun y => |y - b| * g y) :
    (∫ y, g y) ^ 2 / (4 * Λ) ≤ ∫ y, |y - b| * g y := by
  set μ := ∫ y, g y with hμ
  have hμ0 : 0 ≤ μ := integral_nonneg hg0
  set s := μ / (2 * Λ) with hs
  have hs0 : 0 ≤ s := div_nonneg hμ0 (by positivity)
  set ψ : ℝ → ℝ := fun y => Λ * (|y - b| - s) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψint : Integrable ((Icc (b - s) (b + s)).indicator ψ) :=
    (hψc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hle : ∀ y, s * g y + (Icc (b - s) (b + s)).indicator ψ y ≤ |y - b| * g y := by
    intro y
    by_cases hy : y ∈ Icc (b - s) (b + s)
    · rw [indicator_of_mem hy]
      rw [mem_Icc] at hy
      have h1 : |y - b| ≤ s := abs_le.2 ⟨by linarith, by linarith⟩
      simp only [hψ]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hgΛ y))]
    · rw [indicator_of_notMem hy, add_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have h1 : s ≤ |y - b| := by
        rcases hy with hy | hy
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right h1 (hg0 y)
  have hI : ∫ y, (Icc (b - s) (b + s)).indicator ψ y = -(Λ * s ^ 2) := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (b := b)
        (hψc.intervalIntegrable _ _) (hψc.intervalIntegrable _ _)]
    have h1 : ∫ y in (b - s)..b, ψ y = ∫ y in (b - s)..b, Λ * (-(y - b) - s) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      simp only [hψ]
      rw [abs_of_nonpos (by linarith [hy.2])]
    have h2 : ∫ y in b..(b + s), ψ y = ∫ y in b..(b + s), Λ * ((y - b) - s) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      simp only [hψ]
      rw [abs_of_nonneg (by linarith [hy.1])]
    rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => Λ * (-((y - b) ^ 2 / 2) - s * y)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => Λ * ((y - b) ^ 2 / 2 - s * y))]
    · ring
    · intro x _
      have h := (((((hasDerivAt_id' x).sub_const b).pow 2).div_const 2).sub
        ((hasDerivAt_id' x).const_mul s)).const_mul Λ
      convert h using 1
      push_cast
      ring
    · exact (by fun_prop : Continuous fun y : ℝ => Λ * ((y - b) - s)).intervalIntegrable _ _
    · intro x _
      have h := ((((((hasDerivAt_id' x).sub_const b).pow 2).div_const 2).neg).sub
        ((hasDerivAt_id' x).const_mul s)).const_mul Λ
      convert h using 1
      push_cast
      ring
    · exact (by fun_prop : Continuous fun y : ℝ => Λ * (-(y - b) - s)).intervalIntegrable _ _
  calc μ ^ 2 / (4 * Λ) = s * μ + -(Λ * s ^ 2) := by
        rw [hs]; field_simp; ring
    _ = ∫ y, (s * g y + (Icc (b - s) (b + s)).indicator ψ y) := by
        rw [integral_add (hg.const_mul _) hψint, integral_const_mul, hI]
    _ ≤ ∫ y, |y - b| * g y := integral_mono ((hg.const_mul _).add hψint) hg1 hle

/-- **The density cap (5.9).** If `W` has a density `g ≤ Λ`, then `E|W - b| ≥ 1/(4Λ)` and
`E(W - b)² ≥ 1/(12Λ²)`. -/
theorem density_cap {g : ℝ → ℝ} {Λ : ℝ} (b : ℝ) (hΛ : 0 < Λ) (hg0 : ∀ y, 0 ≤ g y)
    (hgΛ : ∀ y, g y ≤ Λ) (hg : Integrable g) (h1 : ∫ y, g y = 1)
    (hg2 : Integrable fun y => (y - b) ^ 2 * g y) :
    1 / (4 * Λ) ≤ ∫ y, |y - b| * g y ∧ 1 / (12 * Λ ^ 2) ≤ ∫ y, (y - b) ^ 2 * g y := by
  have hg1 : Integrable fun y => |y - b| * g y := by
    refine (hg.add hg2).mono'
      ((by fun_prop : Continuous fun y : ℝ => |y - b|).aestronglyMeasurable.mul
        hg.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hg0 y)]
    have h : |y - b| ≤ 1 + (y - b) ^ 2 := by
      nlinarith [sq_abs (y - b), sq_nonneg (|y - b| - 1)]
    calc |y - b| * g y ≤ (1 + (y - b) ^ 2) * g y := mul_le_mul_of_nonneg_right h (hg0 y)
      _ = g y + (y - b) ^ 2 * g y := by ring
  have h1' := abs_moment_ge_of_le b hΛ hg0 hgΛ hg hg1
  have h2' := moment_ge_of_le b hΛ hg0 hgΛ hg hg2
  rw [h1, one_pow] at h1' h2'
  exact ⟨h1', h2'⟩

/-- (5.2): for an even log-concave density on `ℝ²`, the standard deviation `σ(t)` of `Z + tY`
satisfies `σ''(0) = det Σ / σ(0)³`, and this is positive. -/
theorem sigma_curvature {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) :
    iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 =
      (planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2) /
        stdDev (lineDensity F 0) ^ 3 ∧
    0 < iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 := by
  set a := planarMoment F 2 0 with ha
  set b := planarMoment F 1 1 with hb
  set d := planarMoment F 0 2 with hd
  have hQ : ∀ t, 0 < a + 2 * t * b + t ^ 2 * d := Det.quad_pos hF
  have ha0 : 0 < a := by simpa using hQ 0
  have hfun : (fun t => stdDev (lineDensity F t)) =
      fun t => Real.sqrt (a + 2 * t * b + t ^ 2 * d) := funext hF.stdDev_lineDensity
  have hderiv : deriv (fun t => Real.sqrt (a + 2 * t * b + t ^ 2 * d)) =
      fun t => (b + t * d) / Real.sqrt (a + 2 * t * b + t ^ 2 * d) :=
    funext fun t => (NB.hasDerivAt_sqrt_quad a b d (hQ t)).deriv
  have hσ0 : stdDev (lineDensity F 0) = Real.sqrt a := by
    rw [hF.stdDev_lineDensity]; simp [ha]
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have key : iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 =
      (a * d - b ^ 2) / stdDev (lineDensity F 0) ^ 3 := by
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, hderiv,
      (NB.hasDerivAt_div_sqrt_quad a b d (hQ 0)).deriv, hσ0]
    have hsq := Real.sq_sqrt ha0.le
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    congr 1
    rw [pow_succ, hsq]
  refine ⟨key, ?_⟩
  rw [key]
  exact div_pos hF.det_pos (pow_pos (hσ0 ▸ hs) 3)

/-- **Lemma 5.2**, (5.8). For a continuous even log-concave density `F` on `ℝ²` with
`p(0) = F(0,0) = 1` and every `r`: `p(r)³/12 ≤ M(r) ≤ M(0) ≤ 1/2` and
`σ''(0) ≤ 12^{3/2} π² / 16`. -/
theorem normalized_bounds {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (hc : Continuous F)
    (hp : secMoment F 0 0 = 1) (hF0 : F (0, 0) = 1) (r : ℝ) :
    secMoment F 0 r ^ 3 / 12 ≤ centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ≤
      centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ≤ 1 / 2 ∧
    iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
      (12 : ℝ) ^ (3 / 2 : ℝ) * π ^ 2 / 16 := by
  have hlc := hF.logConcave
  have hsec : ∀ z, Integrable (fun y => F (z, y)) := fun z => by
    simpa using hF.integrable_section 0 z
  have hint : ∀ z, Integrable (fun y => (1 + y ^ 2) * F (z, y)) := fun z =>
    NB.integrable_one_add_sq_mul (hlc.section_snd z) (hsec z)
  have hle1 : ∀ x, F x ≤ 1 := fun x => by
    have h := NB.le_zero_of_even hlc hF.even x
    rwa [show (0 : ℝ × ℝ) = (0, 0) from rfl, hF0] at h
  have hm : ∀ w (k : ℕ), k ≤ 2 → Integrable (fun y => y ^ k * F (w, y)) :=
    fun w k hk => integrable_pow_sec hlc hint w k hk
  have hp' : ∫ y, F (0, y) = 1 := by simpa [secMoment] using hp
  refine ⟨?_, central_section hlc hF.even hint r, ?_, ?_⟩
  · -- `p(r)³/12 ≤ M(r)`: (5.9) for the section at `r`, which is bounded by `1`
    obtain ⟨b, hb⟩ : ∃ b, b = condMean (secMoment F 0) (secMoment F 1) r := ⟨_, rfl⟩
    have hsplit : (fun y => (y - b) ^ 2 * F (r, y)) = fun y =>
        (y ^ 2 * F (r, y) - 2 * b * (y ^ 1 * F (r, y))) + b ^ 2 * (y ^ 0 * F (r, y)) := by
      funext y; ring
    have i2 := hm r 2 le_rfl
    have i1 := (hm r 1 (by norm_num)).const_mul (2 * b)
    have i0 := (hm r 0 (by norm_num)).const_mul (b ^ 2)
    have i21 : Integrable fun y => y ^ 2 * F (r, y) - 2 * b * (y ^ 1 * F (r, y)) := i2.sub i1
    have hg2 : Integrable fun y => (y - b) ^ 2 * F (r, y) := by
      rw [hsplit]; exact i21.add i0
    have h := moment_ge_of_le (g := fun y => F (r, y)) (Λ := 1) b one_pos
      (fun y => hlc.nonneg _) (fun y => hle1 _) (hsec r) hg2
    have e0 : ∫ y, F (r, y) = secMoment F 0 r := by simp [secMoment]
    have e2 : ∫ y, (y - b) ^ 2 * F (r, y) =
        centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r := by
      rw [hsplit, integral_add i21 i0, integral_sub i2 i1, integral_const_mul,
        integral_const_mul]
      change secMoment F 2 r - 2 * b * secMoment F 1 r + b ^ 2 * secMoment F 0 r = _
      rw [hb, condMean, centMoment]
      by_cases hp0 : secMoment F 0 r = 0
      · simp [hp0]
      · field_simp
        ring
    rw [e0, e2] at h
    simpa using h
  · -- `M(0) ≤ 1/2`: the central section is an even log-concave probability density
    have hP10 : secMoment F 1 0 = 0 := secMoment_one_zero hF.even
    have hc0 : centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 =
        secMoment F 2 0 := by
      simp [centMoment, hP10]
    rw [hc0]
    have h := sq_mul_moment_le (p := fun y => F (0, y)) (hlc.section_snd 0)
      (fun y => by have := hF.even (0, y); simpa using this) (hsec 0) hp'
    simp only [hF0, one_pow, one_mul] at h
    exact h
  · -- `σ''(0) = det Σ / σ(0)³` with `det Σ ≤ π²/16` and `σ(0)² ≥ 1/12`
    obtain ⟨hk, -⟩ := sigma_curvature hF
    rw [hk]
    have hdet := NB.det_bound hF hc
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, hF0, one_mul] at hdet
    have hD := hF.det_pos
    have hσ : stdDev (lineDensity F 0) = Real.sqrt (planarMoment F 2 0) := by
      rw [hF.stdDev_lineDensity]; simp
    have hp0 : lineDensity F 0 0 = 1 := by rw [lineDensity_zero]; exact hp'
    have ha : (12 : ℝ)⁻¹ ≤ planarMoment F 2 0 := by
      have h := hF.integral_sq_lineDensity_ge 0
      rw [hF.integral_sq_lineDensity, hp0] at h
      simpa using h
    obtain ⟨D, hDdef⟩ : ∃ D, D =
        planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2 := ⟨_, rfl⟩
    rw [← hDdef] at hdet hD ⊢
    obtain ⟨A, hAdef⟩ : ∃ A, A = planarMoment F 2 0 := ⟨_, rfl⟩
    rw [← hAdef] at ha hσ
    have hDle : D ≤ π ^ 2 / 16 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg D) hdet 2
      rw [Real.sq_sqrt hD.le] at h1
      linarith [show (π / 4) ^ 2 = π ^ 2 / 16 by ring]
    have h12 : (12 : ℝ) ^ (3 / 2 : ℝ) = 12 * Real.sqrt 12 := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hs12 : 0 < Real.sqrt 12 := Real.sqrt_pos.2 (by norm_num)
    have hsA : (Real.sqrt 12)⁻¹ ≤ Real.sqrt A := by
      rw [← Real.sqrt_inv]; exact Real.sqrt_le_sqrt ha
    have hA3 : 1 / (12 * Real.sqrt 12) ≤ Real.sqrt A ^ 3 := by
      calc 1 / (12 * Real.sqrt 12) = ((Real.sqrt 12)⁻¹) ^ 3 := by
            have h := Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num)
            rw [inv_pow, pow_succ, h, one_div]
        _ ≤ Real.sqrt A ^ 3 := pow_le_pow_left₀ (by positivity) hsA 3
    rw [hσ, h12]
    calc D / Real.sqrt A ^ 3 ≤ (π ^ 2 / 16) / (1 / (12 * Real.sqrt 12)) :=
          div_le_div₀ (by positivity) hDle (by positivity) hA3
      _ = 12 * Real.sqrt 12 * π ^ 2 / 16 := by field_simp

end BNT
