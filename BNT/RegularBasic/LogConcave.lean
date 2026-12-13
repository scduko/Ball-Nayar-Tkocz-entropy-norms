/-
# Log-concavity of regularized densities

The Gaussian is log-concave, and hence (by Prékopa's theorem, applied twice, and the
log-concavity of products, `IsLogConcave.mul` in `BNT/CentralSection.lean`) so is the Gaussian
convolution `gaussReg σ f₀` of a log-concave seed `f₀`.
-/
import BNT.RegularDefs
import BNT.Prekopa
import BNT.Marginal
import BNT.CentralSection
import BNT.RegularBasic.GaussBounds

open MeasureTheory Real Set Filter Topology

namespace BNT

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Composition of a log-concave function with a map preserving convex combinations. -/
lemma IsLogConcave.comp_of_map {E' : Type*} [AddCommGroup E'] [Module ℝ E'] {f : E → ℝ}
    (hf : IsLogConcave f) (L : E' → E)
    (hL : ∀ x y : E', ∀ θ : ℝ, L ((1 - θ) • x + θ • y) = (1 - θ) • L x + θ • L y) :
    IsLogConcave (fun x => f (L x)) := by
  refine ⟨fun x => hf.nonneg _, fun x y θ h0 h1 => ?_⟩
  simp only [hL]
  exact hf.2 _ _ θ h0 h1

end General

/-- The Gaussian density is log-concave. -/
lemma isLogConcave_gauss1 {σ : ℝ} (hσ : 0 < σ) : IsLogConcave (gauss1 σ) := by
  refine ⟨fun u => (gauss1_pos hσ u).le, fun u v θ h0 h1 => ?_⟩
  have hA : 0 < (Real.sqrt (2 * π) * σ)⁻¹ := by positivity
  set A := (Real.sqrt (2 * π) * σ)⁻¹ with hA_def
  simp only [gauss1, smul_eq_mul]
  rw [← hA_def, Real.mul_rpow hA.le (Real.exp_pos _).le, Real.mul_rpow hA.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  calc A ^ (1 - θ) * Real.exp (-u ^ 2 / (2 * σ ^ 2) * (1 - θ)) *
        (A ^ θ * Real.exp (-v ^ 2 / (2 * σ ^ 2) * θ))
      = (A ^ (1 - θ) * A ^ θ) *
          Real.exp (-u ^ 2 / (2 * σ ^ 2) * (1 - θ) + -v ^ 2 / (2 * σ ^ 2) * θ) := by
        rw [Real.exp_add]; ring
    _ = A * Real.exp (-(u ^ 2 * (1 - θ) + v ^ 2 * θ) / (2 * σ ^ 2)) := by
        rw [← Real.rpow_add hA]
        congr 1
        · simp
        · congr 1
          field_simp
          ring
    _ ≤ A * Real.exp (-((1 - θ) * u + θ * v) ^ 2 / (2 * σ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
        apply div_le_div_of_nonneg_right _ hσ2.le
        have : 0 ≤ θ * (1 - θ) := mul_nonneg h0 (by linarith)
        nlinarith [mul_nonneg this (sq_nonneg (u - v))]

section Regular

variable {σ R : ℝ} {f₀ : ℝ × ℝ → ℝ}

/-- Every horizontal section `b ↦ f₀ (a, b)` of a seed is integrable. -/
lemma IsSeed.integrable_section (hs : IsSeed f₀ R) (a : ℝ) : Integrable (fun b => f₀ (a, b)) :=
  hs.logConcave.integrable_section_of_integral_pos hs.integrable
    (by rw [hs.integral_eq_one]; exact one_pos) a

/-- Multiplying an integrable function by the (bounded, continuous) Gaussian kernel preserves
integrability. -/
lemma integrable_mul_gauss_mul_gauss {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [TopologicalSpace α] [OpensMeasurableSpace α] (hσ : 0 < σ) {g : α → ℝ} (hg : Integrable g μ)
    {k₁ k₂ : α → ℝ} (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) :
    Integrable (fun a => g a * (gauss1 σ (k₁ a) * gauss1 σ (k₂ a))) μ := by
  refine hg.mul_bdd (c := (Real.sqrt (2 * π) * σ)⁻¹ * (Real.sqrt (2 * π) * σ)⁻¹)
    ((((continuous_gauss1 σ).comp hk₁).mul
      ((continuous_gauss1 σ).comp hk₂)).aestronglyMeasurable) (ae_of_all _ fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gauss1_nonneg hσ _) (gauss1_nonneg hσ _))]
  exact mul_le_mul (gauss1_le hσ _) (gauss1_le hσ _) (gauss1_nonneg hσ _)
    (by have := gauss1_le hσ 0; have := gauss1_nonneg hσ 0; linarith)

/-- The integrand of `gaussReg σ f₀ x` is integrable on `ℝ × ℝ`. -/
lemma IsSeed.integrable_integrand (hσ : 0 < σ) (hs : IsSeed f₀ R) (x : ℝ × ℝ) :
    Integrable (fun x' : ℝ × ℝ => f₀ x' * (gauss1 σ (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))) :=
  integrable_mul_gauss_mul_gauss hσ hs.integrable (by fun_prop) (by fun_prop)

/-- `gaussReg σ f₀` as an iterated integral. -/
lemma IsSeed.gaussReg_eq_iterated (hσ : 0 < σ) (hs : IsSeed f₀ R) (x : ℝ × ℝ) :
    gaussReg σ f₀ x = ∫ a, ∫ b, f₀ (a, b) * (gauss1 σ (x.1 - a) * gauss1 σ (x.2 - b)) := by
  unfold gaussReg
  have h := hs.integrable_integrand hσ x
  rw [Measure.volume_eq_prod] at h ⊢
  exact integral_prod _ h

/-- **Prékopa**: the Gaussian regularization of a log-concave seed is log-concave. -/
lemma IsSeed.isLogConcave_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    IsLogConcave (gaussReg σ f₀) := by
  -- the integrand as a function of `((x, a), b)`
  set h₁ : ((ℝ × ℝ) × ℝ) × ℝ → ℝ := fun q =>
    f₀ (q.1.2, q.2) * (gauss1 σ (q.1.1.1 - q.1.2) * gauss1 σ (q.1.1.2 - q.2)) with hh₁
  have hlc₁ : IsLogConcave h₁ := by
    refine (hs.logConcave.comp_of_map (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.2, q.2)) ?_).mul
      (((isLogConcave_gauss1 hσ).comp_of_map
        (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.1 - q.1.2) ?_).mul
      ((isLogConcave_gauss1 hσ).comp_of_map
        (fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1.2 - q.2) ?_))
    · intro q q' θ
      ext <;> simp
    · intro q q' θ
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · intro q q' θ
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  have hint₁ : ∀ p : (ℝ × ℝ) × ℝ, Integrable (fun b => h₁ (p, b)) := by
    intro p
    exact integrable_mul_gauss_mul_gauss (k₁ := fun _ => p.1.1 - p.2) (k₂ := fun b => p.1.2 - b)
      hσ (hs.integrable_section p.2) (by fun_prop) (by fun_prop)
  have hlc₂ := hlc₁.integral_snd hint₁
  have hint₂ : ∀ x : ℝ × ℝ, Integrable (fun a => ∫ b, h₁ ((x, a), b)) := by
    intro x
    have h := hs.integrable_integrand hσ x
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_left
  have hlc₃ := hlc₂.integral_snd hint₂
  convert hlc₃ using 1
  funext x
  exact hs.gaussReg_eq_iterated hσ x

end Regular

end BNT
