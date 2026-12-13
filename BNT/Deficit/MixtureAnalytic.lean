/-
# Real analyticity of Gaussian mixtures

A mixture `z ↦ ∫ w(x) φ_s(z - ℓ(x)) dμ(x)` of translates of the Gaussian density `φ_s = gauss1 s`,
with an integrable weight `w` on whose support the translation `ℓ` is bounded, is real analytic
on `ℝ`. Indeed

  `φ_s(z - ℓ) = φ_s(z) · exp(-ℓ²/(2s²)) · exp(z ℓ/s²)`,

so the mixture is `φ_s(z)` times a moment generating function which is finite everywhere.

For a regularized pair this gives the analyticity of the density `p_t` of `Z + tY` and of the
first section moment `P₁` (hence of the conditional mean `m = P₁/p`).

* `analyticOnNhd_integral_mul_exp`: exponential mixtures are real analytic;
* `analyticOnNhd_integral_mul_gauss1`: Gaussian mixtures are real analytic;
* `kernD_zero_one`: closed form of the first-moment kernel;
* `IsSeed.analyticOnNhd_seedMix_zero_zero`, `IsSeed.analyticOnNhd_seedMix_zero_one`: the mixtures
  of the mass kernel and of the first-moment kernel over a seed are real analytic in `z`.
-/
import BNT.RegularMoments

open MeasureTheory Real Set Filter Topology ProbabilityTheory

namespace BNT

section Mixture

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g L w ℓ : α → ℝ} {A : ℝ}

/-- If `g` is integrable and `L` is bounded on the support of `g`, then `g · exp (z L)` is
integrable for every `z`. -/
lemma integrable_mul_exp_mul (hg : Integrable g μ) (hL : AEMeasurable L μ)
    (hA : ∀ x, g x ≠ 0 → |L x| ≤ A) (z : ℝ) :
    Integrable (fun x => g x * Real.exp (z * L x)) μ := by
  refine (hg.norm.mul_const (Real.exp (|z| * A))).mono'
    (hg.aestronglyMeasurable.mul (hL.const_mul z).exp.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  by_cases hx : g x = 0
  · simp [hx]
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    calc z * L x ≤ |z * L x| := le_abs_self _
      _ = |z| * |L x| := abs_mul _ _
      _ ≤ |z| * A := mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg z)

/-- An exponential mixture with a nonnegative integrable weight `g`, on whose support the
exponent `L` is bounded, is real analytic: it is the moment generating function of `L` under the
finite measure with density `g`. -/
lemma analyticOnNhd_integral_mul_exp_of_nonneg (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (hL : AEMeasurable L μ) (hA : ∀ x, g x ≠ 0 → |L x| ≤ A) :
    AnalyticOnNhd ℝ (fun z => ∫ x, g x * Real.exp (z * L x) ∂μ) univ := by
  set ν := μ.withDensity (fun x => ENNReal.ofReal (g x)) with hν
  have hgm : AEMeasurable (fun x => ENNReal.ofReal (g x)) μ :=
    hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) < ⊤ :=
    Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  have hmgf : mgf L ν = fun z => ∫ x, g x * Real.exp (z * L x) ∂μ := by
    funext z
    rw [mgf, hν, integral_withDensity_eq_integral_toReal_smul₀ hgm hlt]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hg0 x)]
  have hset : integrableExpSet L ν = univ := by
    refine eq_univ_of_forall fun z => ?_
    show Integrable (fun x => Real.exp (z * L x)) ν
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hgm hlt]
    refine (integrable_mul_exp_mul hg hL hA z).congr (Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_ofReal (hg0 x)]
  have h := analyticOnNhd_mgf (X := L) (μ := ν)
  rwa [hset, interior_univ, hmgf] at h

/-- An exponential mixture `z ↦ ∫ g(x) exp(z L(x)) dμ(x)` with an integrable weight `g`, on whose
support the exponent `L` is bounded, is real analytic on `ℝ`. -/
theorem analyticOnNhd_integral_mul_exp (hg : Integrable g μ) (hL : AEMeasurable L μ)
    (hA : ∀ x, g x ≠ 0 → |L x| ≤ A) :
    AnalyticOnNhd ℝ (fun z => ∫ x, g x * Real.exp (z * L x) ∂μ) univ := by
  have hp : Integrable (fun x => max (g x) 0) μ := hg.pos_part
  have hn : Integrable (fun x => max (-g x) 0) μ := hg.neg_part
  have hAp : ∀ x, max (g x) 0 ≠ 0 → |L x| ≤ A := fun x hx =>
    hA x (by rintro h; simp [h] at hx)
  have hAn : ∀ x, max (-g x) 0 ≠ 0 → |L x| ≤ A := fun x hx =>
    hA x (by rintro h; simp [h] at hx)
  have h1 := analyticOnNhd_integral_mul_exp_of_nonneg hp (fun x => le_max_right _ _) hL hAp
  have h2 := analyticOnNhd_integral_mul_exp_of_nonneg hn (fun x => le_max_right _ _) hL hAn
  refine (h1.sub h2).congr isOpen_univ fun z _ => ?_
  simp only [Pi.sub_apply]
  rw [← integral_sub (integrable_mul_exp_mul hp hL hAp z) (integrable_mul_exp_mul hn hL hAn z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← sub_mul, max_zero_sub_eq_self]

/-- Completing the square in a translated Gaussian. -/
lemma gauss1_sub_eq (s z u : ℝ) :
    gauss1 s (z - u) =
      gauss1 s z * (Real.exp (-(u ^ 2) / (2 * s ^ 2)) * Real.exp (z * (u / s ^ 2))) := by
  unfold gauss1
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- The Gaussian density is real analytic. -/
lemma analyticOnNhd_gauss1 (s : ℝ) : AnalyticOnNhd ℝ (gauss1 s) univ := by
  have h : AnalyticOnNhd ℝ (fun u : ℝ => -(u ^ 2) / (2 * s ^ 2)) univ :=
    (analyticOnNhd_id.pow 2).neg.div_const
  exact analyticOnNhd_const.mul h.rexp

/-- A Gaussian mixture is well defined: an integrable weight times a translated Gaussian is
integrable. -/
lemma integrable_mul_gauss1_sub {s : ℝ} (hs : 0 < s) (hw : Integrable w μ)
    (hℓ : AEMeasurable ℓ μ) (z : ℝ) : Integrable (fun x => w x * gauss1 s (z - ℓ x)) μ := by
  refine (hw.norm.mul_const (Real.sqrt (2 * π) * s)⁻¹).mono'
    (hw.aestronglyMeasurable.mul
      ((continuous_gauss1 s).measurable.comp_aemeasurable (hℓ.const_sub z)).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (gauss1 _ _), abs_of_pos (gauss1_pos hs _)]
  exact mul_le_mul_of_nonneg_left (gauss1_le hs _) (norm_nonneg _)

/-- A Gaussian mixture `z ↦ ∫ w(x) φ_s(z - ℓ(x)) dμ(x)` with an integrable weight `w`, on whose
support the translation `ℓ` is bounded, is real analytic on `ℝ`. -/
theorem analyticOnNhd_integral_mul_gauss1 (s : ℝ) (hw : Integrable w μ) (hℓ : AEMeasurable ℓ μ)
    (hA : ∀ x, w x ≠ 0 → |ℓ x| ≤ A) :
    AnalyticOnNhd ℝ (fun z => ∫ x, w x * gauss1 s (z - ℓ x) ∂μ) univ := by
  have hg : Integrable (fun x => w x * Real.exp (-(ℓ x ^ 2) / (2 * s ^ 2))) μ := by
    refine hw.norm.mono' (hw.aestronglyMeasurable.mul
      (((hℓ.pow_const 2).neg.div_const _).exp.aestronglyMeasurable))
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
  have hA' : ∀ x, w x * Real.exp (-(ℓ x ^ 2) / (2 * s ^ 2)) ≠ 0 →
      |ℓ x / s ^ 2| ≤ A / s ^ 2 := by
    intro x hx
    rw [abs_div, abs_of_nonneg (sq_nonneg s)]
    exact div_le_div_of_nonneg_right (hA x (left_ne_zero_of_mul hx)) (sq_nonneg s)
  have h := (analyticOnNhd_gauss1 s).mul
    (analyticOnNhd_integral_mul_exp hg (hℓ.div_const (s ^ 2)) hA')
  refine h.congr isOpen_univ fun z _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [gauss1_sub_eq]
  ring

end Mixture

/-! ### The first-moment kernel -/

/-- The mean of the normal law `N(μ, s²)`. -/
lemma integral_id_mul_gauss1_sub {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    ∫ y, y * gauss1 s (y - μ) = μ := by
  have h1 : Integrable (fun u => u * gauss1 s u) := by
    refine (integrable_pow_mul_gauss1 hs 1).mono'
      ((continuous_id.mul (continuous_gauss1 s)).aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gauss1_pos hs u), pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg u]) (gauss1_pos hs u).le
  have h2 : Integrable (gauss1 s) := by simpa using integrable_pow_mul_gauss1 hs 0
  have h0 : ∫ u, u * gauss1 s u = 0 := by
    have h := integral_neg_eq_self (fun u => u * gauss1 s u) volume
    simp only [gauss1_neg, neg_mul] at h
    rw [integral_neg] at h
    linarith
  have h3 : ∫ u, gauss1 s u = 1 := by simpa using integral_gauss1_sub hs 0
  calc ∫ y, y * gauss1 s (y - μ) = ∫ y, ((y - μ) + μ) * gauss1 s (y - μ) := by simp
    _ = ∫ u, (u + μ) * gauss1 s u :=
        integral_sub_right_eq_self (fun u => (u + μ) * gauss1 s u) μ
    _ = (∫ u, u * gauss1 s u) + μ * ∫ u, gauss1 s u := by
        rw [← integral_const_mul, ← integral_add h1 (h2.const_mul μ)]
        congr 1
        funext u
        ring
    _ = μ := by rw [h0, h3]; ring

/-- Closed form of the first-moment kernel (completing the square): the mass kernel times the
mean `(t (z - x'₁) + x'₂)/(1 + t²)` of the Gaussian in `y`. -/
lemma kernD_zero_one {σ : ℝ} (hσ : 0 < σ) (t z : ℝ) (x' : ℝ × ℝ) :
    kernD σ 0 1 t z x' = gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - x'.1 - t * x'.2) *
      ((t * (z - x'.1) + x'.2) / (1 + t ^ 2)) := by
  have hs' : 0 < σ / Real.sqrt (1 + t ^ 2) := div_pos hσ (Real.sqrt_pos.2 (by positivity))
  unfold kernD
  have h : ∀ y, y ^ 1 * (gaussD σ 0 (z - t * y - x'.1) * gauss1 σ (y - x'.2)) =
      gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - x'.1 - t * x'.2) *
        (y * gauss1 (σ / Real.sqrt (1 + t ^ 2)) (y - (t * (z - x'.1) + x'.2) / (1 + t ^ 2))) := by
    intro y
    rw [pow_one, gaussD_zero, show z - t * y - x'.1 = (z - x'.1) - t * y by ring,
      gauss1_mul_gauss1 hσ t (z - x'.1) x'.2 y]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_id_mul_gauss1_sub hs']

/-! ### Mixtures over a seed -/

namespace IsSeed

variable {f₀ : ℝ × ℝ → ℝ} {R σ : ℝ}

/-- On the support of a seed the linear form `x' ↦ x'₁ + t x'₂` is bounded. -/
lemma abs_fst_add_mul_snd_le (hf₀ : IsSeed f₀ R) (t : ℝ) (x' : ℝ × ℝ) (hx : f₀ x' ≠ 0) :
    |x'.1 + t * x'.2| ≤ R + |t| * R := by
  obtain ⟨h1, h2⟩ := hf₀.support x' hx
  calc |x'.1 + t * x'.2| ≤ |x'.1| + |t * x'.2| := abs_add_le _ _
    _ = |x'.1| + |t| * |x'.2| := by rw [abs_mul]
    _ ≤ R + |t| * R := by gcongr

/-- The mass mixture as a Gaussian mixture. -/
lemma seedMix_zero_zero_eq (hσ : 0 < σ) (t z : ℝ) :
    seedMix σ f₀ 0 0 t z =
      ∫ x' : ℝ × ℝ, f₀ x' * gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - (x'.1 + t * x'.2)) := by
  unfold seedMix
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  simp only
  rw [kernD_zero_zero hσ, sub_sub]

/-- The density `p_t(z) = ∫ f₀(x') D_{0,0}(t, z; x') dx'` is real analytic in `z`. -/
theorem analyticOnNhd_seedMix_zero_zero (hσ : 0 < σ) (hf₀ : IsSeed f₀ R) (t : ℝ) :
    AnalyticOnNhd ℝ (fun z => seedMix σ f₀ 0 0 t z) univ := by
  have h := analyticOnNhd_integral_mul_gauss1 (σ * Real.sqrt (1 + t ^ 2)) hf₀.integrable
    (ℓ := fun x' : ℝ × ℝ => x'.1 + t * x'.2) (by fun_prop) (hf₀.abs_fst_add_mul_snd_le t)
  exact h.congr isOpen_univ fun z _ => (seedMix_zero_zero_eq hσ t z).symm

/-- The seed weighted by the linear form `x' ↦ x'₂ - t x'₁` is integrable. -/
lemma integrable_mul_snd_sub (hf₀ : IsSeed f₀ R) (t : ℝ) :
    Integrable (fun x' : ℝ × ℝ => f₀ x' * (x'.2 - t * x'.1)) := by
  refine (hf₀.integrable.mul_const (R + |t| * R)).mono'
    (hf₀.integrable.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x' : ℝ × ℝ => x'.2 - t * x'.1).aestronglyMeasurable)
    (Eventually.of_forall fun x' => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀.nonneg x')]
  refine hf₀.mul_le_mul_of_box (g := fun x' => |x'.2 - t * x'.1|) (h := fun _ => R + |t| * R)
    (fun x' h1 h2 => ?_) x'
  calc |x'.2 - t * x'.1| ≤ |x'.2| + |t * x'.1| := abs_sub _ _
    _ = |x'.2| + |t| * |x'.1| := by rw [abs_mul]
    _ ≤ R + |t| * R := by gcongr

/-- The first-moment mixture is an analytic combination of two Gaussian mixtures:
`P₁(z) = t z/(1 + t²) · p(z) + (1 + t²)⁻¹ ∫ f₀(x') (x'₂ - t x'₁) φ_s(z - x'₁ - t x'₂) dx'`. -/
lemma seedMix_zero_one_eq (hσ : 0 < σ) (hf₀ : IsSeed f₀ R) (t z : ℝ) :
    seedMix σ f₀ 0 1 t z = t * z / (1 + t ^ 2) * seedMix σ f₀ 0 0 t z +
      (1 + t ^ 2)⁻¹ * ∫ x' : ℝ × ℝ, f₀ x' * (x'.2 - t * x'.1) *
        gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - (x'.1 + t * x'.2)) := by
  have hs : 0 < σ * Real.sqrt (1 + t ^ 2) := mul_pos hσ (Real.sqrt_pos.2 (by positivity))
  have hm : AEMeasurable (fun x' : ℝ × ℝ => x'.1 + t * x'.2) :=
    (by fun_prop : Continuous fun x' : ℝ × ℝ => x'.1 + t * x'.2).aemeasurable
  have i1 := integrable_mul_gauss1_sub hs hf₀.integrable hm z
  have i2 := integrable_mul_gauss1_sub hs (hf₀.integrable_mul_snd_sub t) hm z
  rw [seedMix_zero_zero_eq hσ, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul _) (i2.const_mul _)]
  unfold seedMix
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  simp only
  rw [kernD_zero_one hσ, sub_sub]
  have ht : (1 + t ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- The first section moment `P₁(z) = ∫ f₀(x') D_{0,1}(t, z; x') dx'` is real analytic in `z`. -/
theorem analyticOnNhd_seedMix_zero_one (hσ : 0 < σ) (hf₀ : IsSeed f₀ R) (t : ℝ) :
    AnalyticOnNhd ℝ (fun z => seedMix σ f₀ 0 1 t z) univ := by
  have hA : ∀ x' : ℝ × ℝ, f₀ x' * (x'.2 - t * x'.1) ≠ 0 → |x'.1 + t * x'.2| ≤ R + |t| * R :=
    fun x' hx => hf₀.abs_fst_add_mul_snd_le t x' (left_ne_zero_of_mul hx)
  have h2 := analyticOnNhd_integral_mul_gauss1 (σ * Real.sqrt (1 + t ^ 2))
    (hf₀.integrable_mul_snd_sub t) (ℓ := fun x' : ℝ × ℝ => x'.1 + t * x'.2) (by fun_prop) hA
  have h0 : AnalyticOnNhd ℝ (fun z : ℝ => t * z / (1 + t ^ 2)) univ :=
    (analyticOnNhd_const.mul analyticOnNhd_id).div_const
  have h := (h0.mul (hf₀.analyticOnNhd_seedMix_zero_zero hσ t)).add
    ((analyticOnNhd_const (v := (1 + t ^ 2)⁻¹)).mul h2)
  exact h.congr isOpen_univ fun z _ => (hf₀.seedMix_zero_one_eq hσ t z).symm

end IsSeed

end BNT
