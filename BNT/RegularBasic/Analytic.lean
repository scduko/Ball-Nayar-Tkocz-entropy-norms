/-
# Analytic properties of regularized densities

For a seed `f₀` and `σ > 0`, the Gaussian convolution `gaussReg σ f₀` is a positive, even,
continuous probability density with Gaussian decay, and it is differentiable in the first
variable with a continuous derivative `gaussRegD σ f₀` which also has Gaussian decay.
-/
import BNT.RegularBasic.LogConcave

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The partial derivative in the first variable of `gaussReg σ f₀`. -/
noncomputable def gaussRegD (σ : ℝ) (f₀ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ x', f₀ x' * (gaussD σ 1 (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))

section Kernel

variable {σ : ℝ}

lemma hasDerivAt_gauss1_gaussD (σ v : ℝ) : HasDerivAt (gauss1 σ) (gaussD σ 1 v) v := by
  have h := hasDerivAt_gaussD σ 0 v
  rw [gaussD_zero] at h
  exact h

lemma integral_gauss_kernel (hσ : 0 < σ) (c : ℝ × ℝ) :
    ∫ x : ℝ × ℝ, gauss1 σ (x.1 - c.1) * gauss1 σ (x.2 - c.2) = 1 := by
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun u => gauss1 σ (u - c.1)) (fun u => gauss1 σ (u - c.2)),
    integral_gauss1_sub hσ, integral_gauss1_sub hσ, one_mul]

lemma integrable_gauss_kernel (hσ : 0 < σ) (c : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ => gauss1 σ (x.1 - c.1) * gauss1 σ (x.2 - c.2)) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_gauss1_sub hσ c.1).mul_prod (integrable_gauss1_sub hσ c.2)

lemma gauss_kernel_nonneg (hσ : 0 < σ) (u v : ℝ) : 0 ≤ gauss1 σ u * gauss1 σ v :=
  mul_nonneg (gauss1_nonneg hσ u) (gauss1_nonneg hσ v)

lemma gauss_kernel_le (hσ : 0 < σ) (u v : ℝ) :
    gauss1 σ u * gauss1 σ v ≤ (Real.sqrt (2 * π) * σ)⁻¹ * (Real.sqrt (2 * π) * σ)⁻¹ :=
  mul_le_mul (gauss1_le hσ u) (gauss1_le hσ v) (gauss1_nonneg hσ v)
    ((gauss1_nonneg hσ u).trans (gauss1_le hσ u))

/-- A shifted Gaussian with shift at most `R` has Gaussian decay at rate `1/(8σ²)`. -/
lemma gauss1_sub_le (hσ : 0 < σ) {R a : ℝ} (ha : |a| ≤ R) (u : ℝ) :
    gauss1 σ (u - a) ≤ (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (R ^ 2 / (4 * σ ^ 2)) *
      Real.exp (-(1 / (8 * σ ^ 2)) * u ^ 2) := by
  refine (gauss1_le_exp hσ (u - a)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_sub_sq_le hσ ha u) (by positivity)

lemma abs_gaussD_sub_le (hσ : 0 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ {R a : ℝ}, |a| ≤ R → ∀ u, |gaussD σ 1 (u - a)| ≤
      C * Real.exp (R ^ 2 / (4 * σ ^ 2)) * Real.exp (-(1 / (8 * σ ^ 2)) * u ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := abs_gaussD_one_le_exp hσ
  refine ⟨C, hC0, fun {R a} ha u => (hC (u - a)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_sub_sq_le hσ ha u) hC0

lemma exp_sum_eq (c a b : ℝ) :
    Real.exp (-c * (a + b)) = Real.exp (-c * a) * Real.exp (-c * b) := by
  rw [← Real.exp_add]; ring_nf

end Kernel

section Seed

variable {σ R : ℝ} {f₀ : ℝ × ℝ → ℝ}

/-- `|∫ f₀ k| ≤ B` whenever `|k| ≤ B` on the support of `f₀`. -/
lemma IsSeed.abs_integral_mul_le (hs : IsSeed f₀ R) {k : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : ∀ x', f₀ x' ≠ 0 → |k x'| ≤ B) : |∫ x', f₀ x' * k x'| ≤ B := by
  have h := norm_integral_le_of_norm_le (f := fun x' => f₀ x' * k x') (g := fun x' => f₀ x' * B)
    (hs.integrable.mul_const B) (ae_of_all _ fun x' => ?_)
  · rw [integral_mul_const, hs.integral_eq_one, one_mul] at h
    exact h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs.nonneg x')]
    by_cases h0 : f₀ x' = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hB x' h0) (hs.nonneg x')

lemma IsSeed.integrable_joint (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      f₀ p.2 * (gauss1 σ (p.1.1 - p.2.1) * gauss1 σ (p.1.2 - p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      f₀ p.2 * (gauss1 σ (p.1.1 - p.2.1) * gauss1 σ (p.1.2 - p.2.2)))
      ((volume : Measure (ℝ × ℝ)).prod volume) :=
    hs.integrable.aestronglyMeasurable.comp_snd.mul
      (Continuous.aestronglyMeasurable (by
        have := continuous_gauss1 σ
        fun_prop))
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun x' => (integrable_gauss_kernel hσ x').const_mul (f₀ x'), ?_⟩
  have : (fun x' : ℝ × ℝ => ∫ x : ℝ × ℝ,
      ‖f₀ (x, x').2 * (gauss1 σ ((x, x').1.1 - (x, x').2.1) *
        gauss1 σ ((x, x').1.2 - (x, x').2.2))‖) = f₀ := by
    funext x'
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hs.nonneg x'),
      abs_of_nonneg (gauss1_nonneg hσ _)]
    rw [integral_const_mul, integral_gauss_kernel hσ x', mul_one]
  rw [this]
  exact hs.integrable

lemma IsSeed.integrable_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    Integrable (gaussReg σ f₀) :=
  (hs.integrable_joint hσ).integral_prod_left

lemma IsSeed.integral_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    ∫ x, gaussReg σ f₀ x = 1 := by
  unfold gaussReg
  rw [integral_integral_swap (f := fun (x x' : ℝ × ℝ) =>
    f₀ x' * (gauss1 σ (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))) (hs.integrable_joint hσ)]
  simp_rw [integral_const_mul, integral_gauss_kernel hσ, mul_one]
  exact hs.integral_eq_one

lemma IsSeed.gaussReg_neg (hs : IsSeed f₀ R) (x : ℝ × ℝ) :
    gaussReg σ f₀ (-x) = gaussReg σ f₀ x := by
  unfold gaussReg
  rw [← integral_neg_eq_self (fun x' : ℝ × ℝ =>
    f₀ x' * (gauss1 σ ((-x).1 - x'.1) * gauss1 σ ((-x).2 - x'.2))) volume]
  congr 1
  funext x'
  simp only [Prod.fst_neg, Prod.snd_neg, hs.even]
  rw [show -x.1 - -x'.1 = -(x.1 - x'.1) by ring, show -x.2 - -x'.2 = -(x.2 - x'.2) by ring,
    gauss1_neg, gauss1_neg]

lemma IsSeed.gaussReg_pos (hσ : 0 < σ) (hs : IsSeed f₀ R) (x : ℝ × ℝ) :
    0 < gaussReg σ f₀ x := by
  unfold gaussReg
  rw [integral_pos_iff_support_of_nonneg
    (fun x' => mul_nonneg (hs.nonneg x') (gauss_kernel_nonneg hσ _ _))
    (hs.integrable_integrand hσ x)]
  have hsupp : Function.support (fun x' : ℝ × ℝ =>
      f₀ x' * (gauss1 σ (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))) = Function.support f₀ := by
    ext x'
    simp [Function.mem_support, (gauss1_pos hσ _).ne']
  rw [hsupp]
  have h1 : 0 < ∫ x, f₀ x := by rw [hs.integral_eq_one]; exact one_pos
  exact (integral_pos_iff_support_of_nonneg (fun x => hs.nonneg x) hs.integrable).1 h1

lemma IsSeed.continuous_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    Continuous (gaussReg σ f₀) := by
  have hc := continuous_gauss1 σ
  set A := (Real.sqrt (2 * π) * σ)⁻¹
  show Continuous (fun x : ℝ × ℝ =>
    ∫ x', f₀ x' * (gauss1 σ (x.1 - x'.1) * gauss1 σ (x.2 - x'.2)))
  refine continuous_of_dominated (bound := fun x' => f₀ x' * (A * A))
    (fun x => (hs.integrable_integrand hσ x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun x' => ?_) (hs.integrable.mul_const _)
    (ae_of_all _ fun x' => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs.nonneg x'),
    abs_of_nonneg (gauss_kernel_nonneg hσ _ _)]
  exact mul_le_mul_of_nonneg_left (gauss_kernel_le hσ _ _) (hs.nonneg x')

lemma IsSeed.decay_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ x : ℝ × ℝ, |gaussReg σ f₀ x| ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2)) := by
  set A := (Real.sqrt (2 * π) * σ)⁻¹
  set K := Real.exp (R ^ 2 / (4 * σ ^ 2))
  set c := 1 / (8 * σ ^ 2)
  refine ⟨A * K * (A * K), c, by positivity, by positivity, fun x => ?_⟩
  refine hs.abs_integral_mul_le fun x' hx' => ?_
  obtain ⟨h1, h2⟩ := hs.support x' hx'
  rw [abs_of_nonneg (gauss_kernel_nonneg hσ _ _), exp_sum_eq,
    show A * K * (A * K) * (Real.exp (-c * x.1 ^ 2) * Real.exp (-c * x.2 ^ 2)) =
      (A * K * Real.exp (-c * x.1 ^ 2)) * (A * K * Real.exp (-c * x.2 ^ 2)) by ring]
  exact mul_le_mul (gauss1_sub_le hσ h1 x.1) (gauss1_sub_le hσ h2 x.2) (gauss1_nonneg hσ _)
    (by positivity)

/-! ### The first partial derivative -/

lemma IsSeed.integrable_integrandD (hσ : 0 < σ) (hs : IsSeed f₀ R) (x : ℝ × ℝ) :
    Integrable (fun x' : ℝ × ℝ => f₀ x' * (gaussD σ 1 (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))) := by
  obtain ⟨Cψ, hCψ⟩ := abs_gaussD_le_const hσ (i := 1) (by norm_num)
  have hc := continuous_gauss1 σ
  have hcD := continuous_gaussD σ 1
  refine hs.integrable.mul_bdd (c := Cψ * (Real.sqrt (2 * π) * σ)⁻¹)
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x' => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss1_nonneg hσ _)]
  exact mul_le_mul (hCψ _) (gauss1_le hσ _) (gauss1_nonneg hσ _) ((abs_nonneg _).trans (hCψ 0))

lemma IsSeed.hasDerivAt_gaussReg (hσ : 0 < σ) (hs : IsSeed f₀ R) (u₀ y : ℝ) :
    HasDerivAt (fun u => gaussReg σ f₀ (u, y)) (gaussRegD σ f₀ (u₀, y)) u₀ := by
  obtain ⟨Cψ, hCψ⟩ := abs_gaussD_le_const hσ (i := 1) (by norm_num)
  set A := (Real.sqrt (2 * π) * σ)⁻¹
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (u : ℝ) (x' : ℝ × ℝ) => f₀ x' * (gauss1 σ (u - x'.1) * gauss1 σ (y - x'.2)))
    (F' := fun (u : ℝ) (x' : ℝ × ℝ) => f₀ x' * (gaussD σ 1 (u - x'.1) * gauss1 σ (y - x'.2)))
    (x₀ := u₀) (bound := fun x' => f₀ x' * (Cψ * A)) (s := univ) univ_mem
    (Eventually.of_forall fun u => (hs.integrable_integrand hσ (u, y)).aestronglyMeasurable)
    (hs.integrable_integrand hσ (u₀, y))
    (hs.integrable_integrandD hσ (u₀, y)).aestronglyMeasurable
    (ae_of_all _ fun x' u _ => ?_) (hs.integrable.mul_const _)
    (ae_of_all _ fun x' u _ => ?_)
  · exact key.2
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs.nonneg x'), abs_mul,
      abs_of_nonneg (gauss1_nonneg hσ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hCψ _) (gauss1_le hσ _) (gauss1_nonneg hσ _) ((abs_nonneg _).trans (hCψ 0)))
      (hs.nonneg x')
  · exact (((hasDerivAt_gauss1_gaussD σ (u - x'.1)).comp_sub_const u x'.1).mul_const
      (gauss1 σ (y - x'.2))).const_mul (f₀ x')

lemma IsSeed.continuous_gaussRegD (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    Continuous (gaussRegD σ f₀) := by
  obtain ⟨Cψ, hCψ⟩ := abs_gaussD_le_const hσ (i := 1) (by norm_num)
  have hc := continuous_gauss1 σ
  have hcD := continuous_gaussD σ 1
  set A := (Real.sqrt (2 * π) * σ)⁻¹
  show Continuous (fun x : ℝ × ℝ =>
    ∫ x', f₀ x' * (gaussD σ 1 (x.1 - x'.1) * gauss1 σ (x.2 - x'.2)))
  refine continuous_of_dominated (bound := fun x' => f₀ x' * (Cψ * A))
    (fun x => (hs.integrable_integrandD hσ x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun x' => ?_) (hs.integrable.mul_const _)
    (ae_of_all _ fun x' => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hs.nonneg x'), abs_mul,
    abs_of_nonneg (gauss1_nonneg hσ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hCψ _) (gauss1_le hσ _) (gauss1_nonneg hσ _) ((abs_nonneg _).trans (hCψ 0)))
    (hs.nonneg x')

lemma IsSeed.decay_gaussRegD (hσ : 0 < σ) (hs : IsSeed f₀ R) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ x : ℝ × ℝ, |gaussRegD σ f₀ x| ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2)) := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := abs_gaussD_sub_le hσ
  set A := (Real.sqrt (2 * π) * σ)⁻¹
  set K := Real.exp (R ^ 2 / (4 * σ ^ 2))
  set c := 1 / (8 * σ ^ 2)
  refine ⟨Cψ * K * (A * K), c, by positivity, by positivity, fun x => ?_⟩
  refine hs.abs_integral_mul_le fun x' hx' => ?_
  obtain ⟨h1, h2⟩ := hs.support x' hx'
  rw [abs_mul, abs_of_nonneg (gauss1_nonneg hσ _), exp_sum_eq,
    show Cψ * K * (A * K) * (Real.exp (-c * x.1 ^ 2) * Real.exp (-c * x.2 ^ 2)) =
      (Cψ * K * Real.exp (-c * x.1 ^ 2)) * (A * K * Real.exp (-c * x.2 ^ 2)) by ring]
  exact mul_le_mul (hCψ h1 x.1) (gauss1_sub_le hσ h2 x.2) (gauss1_nonneg hσ _)
    (by positivity)

end Seed

end BNT
