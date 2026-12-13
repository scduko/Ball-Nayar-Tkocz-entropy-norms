/-
# Regularized pairs: section moments of shears

For `F = gaussReg σ f₀`, the section moments of the shear `F_t` are mixtures over the seed of the
kernels `kernD`:
`secMoment (shear t F) k z = ∫ x', f₀ x' * kernD σ 0 k t z x'`.
Differentiating under the integral sign (the seed has compact support and the kernels are
uniformly bounded) and using the kernel identities of `BNT.Kernel` gives:
* `IsRegular.goodFamily` — `t ↦ p_t` is twice differentiable with `∂_t p_t = -∂_z P₁` and
  `∂_t (-∂_z P₁) = ∂_z² P₂`, with the bounds of `GoodFamily`;
* `IsRegular.sectionData` — the bounds of `SectionData` for every shear.
-/
import BNT.RegularDefs
import BNT.Kernel
import BNT.EntropyCalculus
import BNT.RegularMoments.SeedMix

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- Section moments of a sheared regularized density as mixtures of Gaussian kernels. -/
lemma secMoment_shear_gaussReg {f₀ : ℝ × ℝ → ℝ} {R σ : ℝ} (hσ : 0 < σ) (hf₀ : IsSeed f₀ R)
    (k : ℕ) (t z : ℝ) :
    secMoment (shear t (gaussReg σ f₀)) k z = ∫ x', f₀ x' * kernD σ 0 k t z x' := by
  set g : (ℝ × ℝ) → ℝ → ℝ := fun x' y =>
    y ^ k * (f₀ x' * (gauss1 σ (z - t * y - x'.1) * gauss1 σ (y - x'.2))) with hg
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      p.2 ^ k * (gauss1 σ (z - t * p.2 - p.1.1) * gauss1 σ (p.2 - p.1.2))) := by
    have := continuous_gauss1' σ
    fun_prop
  have hmeas : AEStronglyMeasurable (Function.uncurry g)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    refine ((hf₀.integrable.aestronglyMeasurable.comp_fst (ν := volume)).mul
      hc.aestronglyMeasurable).congr (Eventually.of_forall fun p => ?_)
    simp only [hg, Function.uncurry, Pi.mul_apply]
    ring
  -- Gaussian moments
  obtain ⟨Cm, hCm⟩ := integral_pow_mul_gauss1_sub_le k σ
  have hCm0 : 0 ≤ Cm := by
    have h1 := hCm σ hσ le_rfl 0
    have h0 : 0 ≤ ∫ u, (1 + |u|) ^ k * gauss1 σ (u - 0) :=
      integral_nonneg fun u => mul_nonneg (by positivity) (gauss1_pos hσ _).le
    simpa using h0.trans h1
  set B := (Real.sqrt (2 * π) * σ)⁻¹ * (Cm * (1 + R) ^ k) with hB
  have hslice : ∀ x' : ℝ × ℝ, Integrable (fun y => g x' y) := by
    intro x'
    have := (integrable_kernD_integrand hσ (i := 0) (by norm_num) k t z x').const_mul (f₀ x')
    simp only [gaussD_zero] at this
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [hg]
    ring
  have hnorm : ∀ x' : ℝ × ℝ, ∫ y, ‖g x' y‖ ≤ B * f₀ x' := by
    intro x'
    have h0 := hf₀.nonneg x'
    have hle : ∀ y, ‖g x' y‖ ≤
        f₀ x' * ((Real.sqrt (2 * π) * σ)⁻¹ * ((1 + |y|) ^ k * gauss1 σ (y - x'.2))) := by
      intro y
      have g1 := gauss1_pos hσ (z - t * y - x'.1)
      have g2 := gauss1_pos hσ (y - x'.2)
      have g1le := gauss1_le hσ (z - t * y - x'.1)
      have hy : |y| ^ k ≤ (1 + |y|) ^ k := pow_le_pow_left₀ (abs_nonneg y) (by linarith) k
      rw [Real.norm_eq_abs, hg]
      simp only
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg h0, abs_of_pos g1, abs_of_pos g2]
      calc |y| ^ k * (f₀ x' * (gauss1 σ (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
          = f₀ x' * (gauss1 σ (z - t * y - x'.1) * (|y| ^ k * gauss1 σ (y - x'.2))) := by ring
        _ ≤ f₀ x' * ((Real.sqrt (2 * π) * σ)⁻¹ * ((1 + |y|) ^ k * gauss1 σ (y - x'.2))) := by
          gcongr
    have hint := ((integrable_pow_mul_gauss1_sub hσ k x'.2).const_mul
      (Real.sqrt (2 * π) * σ)⁻¹).const_mul (f₀ x')
    calc ∫ y, ‖g x' y‖
        ≤ ∫ y, f₀ x' * ((Real.sqrt (2 * π) * σ)⁻¹ * ((1 + |y|) ^ k * gauss1 σ (y - x'.2))) :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) hint
            (Eventually.of_forall hle)
      _ = f₀ x' * ((Real.sqrt (2 * π) * σ)⁻¹ * ∫ y, (1 + |y|) ^ k * gauss1 σ (y - x'.2)) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ f₀ x' * ((Real.sqrt (2 * π) * σ)⁻¹ * (Cm * (1 + |x'.2|) ^ k)) := by
          gcongr
          exact hCm σ hσ le_rfl x'.2
      _ ≤ f₀ x' * B :=
          hf₀.mul_le_mul_of_box
            (g := fun x' => (Real.sqrt (2 * π) * σ)⁻¹ * (Cm * (1 + |x'.2|) ^ k))
            (h := fun _ => B) (fun x' _ h2 => by simp only [hB]; gcongr) x'
      _ = B * f₀ x' := mul_comm _ _
  have hint : Integrable (Function.uncurry g)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure ℝ)) := by
    refine (integrable_prod_iff hmeas).2 ⟨Eventually.of_forall hslice, ?_⟩
    refine Integrable.mono' (hf₀.integrable.const_mul B) hmeas.norm.integral_prod_right'
      (Eventually.of_forall fun x' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact hnorm x'
  have h1 : secMoment (shear t (gaussReg σ f₀)) k z = ∫ y, ∫ x', g x' y := by
    simp only [secMoment, shear, gaussReg, hg]
    congr 1
    funext y
    rw [← integral_const_mul]
  rw [h1, ← integral_integral_swap hint]
  congr 1
  funext x'
  simp only [hg, kernD, gaussD_zero]
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

lemma secMoment_shear_gaussReg_eq {f₀ : ℝ × ℝ → ℝ} {R σ : ℝ} (hσ : 0 < σ) (hf₀ : IsSeed f₀ R)
    (k : ℕ) (t : ℝ) :
    secMoment (shear t (gaussReg σ f₀)) k = fun z => seedMix σ f₀ 0 k t z :=
  funext fun z => secMoment_shear_gaussReg hσ hf₀ k t z

namespace IsRegular

variable {F : ℝ × ℝ → ℝ} (hF : IsRegular F)
include hF

theorem goodFamily :
    GoodFamily (lineDensity F) (fun t z => -deriv (secMoment (shear t F) 1) z)
      (fun t z => iteratedDeriv 2 (secMoment (shear t F) 2) z) := by
  obtain ⟨f₀, R, σ, hσ, hf₀, rfl⟩ := hF
  have hP : lineDensity (gaussReg σ f₀) = fun t z => seedMix σ f₀ 0 0 t z := by
    funext t z
    rw [← secMoment_shear, secMoment_shear_gaussReg hσ hf₀]
    rfl
  have hP' : (fun t z => -deriv (secMoment (shear t (gaussReg σ f₀)) 1) z) =
      fun t z => -seedMix σ f₀ 1 1 t z := by
    funext t z
    rw [secMoment_shear_gaussReg_eq hσ hf₀, hf₀.deriv_seedMix_z hσ (by norm_num)]
  have hP'' : (fun t z => iteratedDeriv 2 (secMoment (shear t (gaussReg σ f₀)) 2) z) =
      fun t z => seedMix σ f₀ 2 2 t z := by
    funext t z
    rw [secMoment_shear_gaussReg_eq hσ hf₀, hf₀.iteratedDeriv_seedMix_z hσ 2 t le_rfl]
  rw [hP, hP', hP'']
  refine ⟨fun t z => hf₀.seedMix_zero_zero_pos hσ t z,
    fun t z => hf₀.hasDerivAt_seedMix_t hσ (by norm_num) 0 t z, fun t z => ?_,
    fun t => ⟨hf₀.continuous_seedMix_z hσ (by norm_num) 0 t,
      (hf₀.continuous_seedMix_z hσ (by norm_num) 1 t).neg,
      hf₀.continuous_seedMix_z hσ (by norm_num) 2 t⟩, fun T => ?_⟩
  · simpa using (hf₀.hasDerivAt_seedMix_t hσ (i := 1) (by norm_num) 1 t z).fun_neg
  · obtain ⟨C, c, N, hc, h⟩ := hf₀.seedMix_bounds hσ T
    refine ⟨C, c, N, hc, fun t ht z => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h t ht z
    exact ⟨h1, h2, by simpa [abs_neg] using h3 1 (by norm_num) 1 (by norm_num),
      h3 2 (by norm_num) 2 le_rfl⟩

theorem sectionData (t : ℝ) :
    SectionData (secMoment (shear t F) 0) (secMoment (shear t F) 1)
      (secMoment (shear t F) 2) := by
  obtain ⟨f₀, R, σ, hσ, hf₀, rfl⟩ := hF
  rw [secMoment_shear_gaussReg_eq hσ hf₀, secMoment_shear_gaussReg_eq hσ hf₀,
    secMoment_shear_gaussReg_eq hσ hf₀]
  obtain ⟨C, c, N, hc, h⟩ := hf₀.seedMix_bounds hσ |t|
  refine ⟨fun z => hf₀.seedMix_zero_zero_pos hσ t z, hf₀.contDiff_seedMix_z hσ 0 t,
    hf₀.contDiff_seedMix_z hσ 1 t, hf₀.contDiff_seedMix_z hσ 2 t, C, c, N, hc, fun z => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h t le_rfl z
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [hf₀.iteratedDeriv_seedMix_z hσ 0 t hi, hf₀.iteratedDeriv_seedMix_z hσ 1 t hi,
    hf₀.iteratedDeriv_seedMix_z hσ 2 t hi]
  exact ⟨h3 i (by omega) 0 (by norm_num), h3 i (by omega) 1 (by norm_num), h3 i (by omega) 2 le_rfl⟩

end IsRegular

end BNT
