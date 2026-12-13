/-
# The Gaussian kernels of sheared regularized densities

For a regularized density `F = gaussReg σ f₀` and its shear `F_t(z, y) = F(z - t y, y)`, the
section moments are mixtures over the seed `f₀` of the kernels
`D_{i,k}(t, z; x') = ∫ y^k φ_σ⁽ⁱ⁾(z - t y - x'₁) φ_σ(y - x'₂) dy` (`kernD`), with `i = 0`.
Derivatives in `z` raise `i`; derivatives in `t` raise both `i` and `k` (transport equation
`∂_t D_{i,k} = -D_{i+1,k+1}`). Completing the square gives the closed form of `D_{0,0}` and the
ratio bounds `|D_{i,k}| ≤ C (1 + |z|)^n D_{0,0}` on bounded parameter sets.
-/
import BNT.Gaussian

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- `D_{i,k}(t, z; x') = ∫ y^k φ_σ⁽ⁱ⁾(z - t y - x'₁) φ_σ(y - x'₂) dy`. -/
noncomputable def kernD (σ : ℝ) (i k : ℕ) (t z : ℝ) (x' : ℝ × ℝ) : ℝ :=
  ∫ y, y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2))

variable {σ : ℝ} (hσ : 0 < σ)
include hσ

/-- Uniform domination of the kernel integrands. -/
lemma abs_kernD_integrand_le {i : ℕ} (hi : i ≤ 3) :
    ∃ M, 0 ≤ M ∧ ∀ (k : ℕ) (t z : ℝ) (x' : ℝ × ℝ) (y : ℝ),
      |y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2))| ≤
        M * ((1 + |y|) ^ k * gauss1 σ (y - x'.2)) := by
  obtain ⟨C, hC⟩ := abs_gaussD_le_const hσ hi
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun k t z x' y => ?_⟩
  have hg := (gauss1_pos hσ (y - x'.2)).le
  rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_pow]
  have h1 : |y| ^ k ≤ (1 + |y|) ^ k := pow_le_pow_left₀ (abs_nonneg y) (by linarith) k
  calc |y| ^ k * (|gaussD σ i (z - t * y - x'.1)| * gauss1 σ (y - x'.2))
      ≤ (1 + |y|) ^ k * (C * gauss1 σ (y - x'.2)) := by
        gcongr
        exact hC _
    _ = C * ((1 + |y|) ^ k * gauss1 σ (y - x'.2)) := by ring

omit hσ in
lemma continuous_kernD_integrand (i k : ℕ) (x' : ℝ × ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ =>
      q.2.2 ^ k * (gaussD σ i (q.2.1 - q.1 * q.2.2 - x'.1) * gauss1 σ (q.2.2 - x'.2))) := by
  have h1 := continuous_gaussD σ i
  have h2 := continuous_gauss1 σ
  fun_prop

lemma integrable_kernD_integrand {i : ℕ} (hi : i ≤ 3) (k : ℕ) (t z : ℝ) (x' : ℝ × ℝ) :
    Integrable (fun y => y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2))) := by
  obtain ⟨M, -, hM⟩ := abs_kernD_integrand_le hσ hi
  refine ((integrable_pow_mul_gauss1_sub hσ k x'.2).const_mul M).mono' ?_
    (Filter.Eventually.of_forall fun y => hM k t z x' y)
  have := (continuous_kernD_integrand (σ := σ) i k x').comp
    (by fun_prop : Continuous fun y : ℝ => ((t, z, y) : ℝ × ℝ × ℝ))
  exact this.aestronglyMeasurable

/-- Differentiation in `z` raises the order of the derivative of the Gaussian. -/
lemma hasDerivAt_kernD_z {i : ℕ} (hi : i ≤ 2) (k : ℕ) (t z : ℝ) (x' : ℝ × ℝ) :
    HasDerivAt (fun z => kernD σ i k t z x') (kernD σ (i + 1) k t z x') z := by
  obtain ⟨M, -, hM⟩ := abs_kernD_integrand_le hσ (i := i + 1) (by omega)
  have hd : ∀ y z', HasDerivAt
      (fun z => y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
      (y ^ k * (gaussD σ (i + 1) (z' - t * y - x'.1) * gauss1 σ (y - x'.2))) z' := by
    intro y z'
    have h1 : HasDerivAt (fun z => z - t * y - x'.1) 1 z' :=
      ((hasDerivAt_id' z').sub_const _).sub_const _
    have h2 := (hasDerivAt_gaussD σ i (z' - t * y - x'.1)).comp z' h1
    rw [mul_one] at h2
    exact (h2.mul_const _).const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := z) univ_mem
    (F := fun z y => y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
    (F' := fun z y => y ^ k * (gaussD σ (i + 1) (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
    (Filter.Eventually.of_forall fun z' =>
      (integrable_kernD_integrand hσ (by omega) k t z' x').aestronglyMeasurable)
    (integrable_kernD_integrand hσ (by omega) k t z x')
    (integrable_kernD_integrand hσ (by omega) k t z x').aestronglyMeasurable
    (Filter.Eventually.of_forall fun y z' _ => hM k t z' x' y)
    ((integrable_pow_mul_gauss1_sub hσ k x'.2).const_mul M)
    (Filter.Eventually.of_forall fun y z' _ => hd y z')).2

/-- Transport equation: `∂_t D_{i,k} = -D_{i+1,k+1}`. -/
lemma hasDerivAt_kernD_t {i : ℕ} (hi : i ≤ 2) (k : ℕ) (t z : ℝ) (x' : ℝ × ℝ) :
    HasDerivAt (fun t => kernD σ i k t z x') (-kernD σ (i + 1) (k + 1) t z x') t := by
  obtain ⟨M, -, hM⟩ := abs_kernD_integrand_le hσ (i := i + 1) (by omega)
  have hd : ∀ y t', HasDerivAt
      (fun t => y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
      (-(y ^ (k + 1) * (gaussD σ (i + 1) (z - t' * y - x'.1) * gauss1 σ (y - x'.2)))) t' := by
    intro y t'
    have h1 : HasDerivAt (fun t => z - t * y - x'.1) (-(1 * y)) t' :=
      (((hasDerivAt_id' t').mul_const y).const_sub z).sub_const _
    have h2 := (hasDerivAt_gaussD σ i (z - t' * y - x'.1)).comp t' h1
    exact ((h2.mul_const (gauss1 σ (y - x'.2))).const_mul (y ^ k)).congr_deriv (by ring)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := t) univ_mem
    (F := fun t y => y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2)))
    (F' := fun t y => -(y ^ (k + 1) * (gaussD σ (i + 1) (z - t * y - x'.1) * gauss1 σ (y - x'.2))))
    (Filter.Eventually.of_forall fun t' =>
      (integrable_kernD_integrand hσ (by omega) k t' z x').aestronglyMeasurable)
    (integrable_kernD_integrand hσ (by omega) k t z x')
    (integrable_kernD_integrand hσ (i := i + 1) (by omega) (k + 1) t z x').neg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y t' _ => by
      rw [norm_neg]; exact hM (k + 1) t' z x' y)
    ((integrable_pow_mul_gauss1_sub hσ (k + 1) x'.2).const_mul M)
    (Filter.Eventually.of_forall fun y t' _ => hd y t')).2
  rw [integral_neg] at this
  exact this

lemma continuous_kernD {i : ℕ} (hi : i ≤ 3) (k : ℕ) (x' : ℝ × ℝ) :
    Continuous (fun p : ℝ × ℝ => kernD σ i k p.1 p.2 x') := by
  obtain ⟨M, -, hM⟩ := abs_kernD_integrand_le hσ hi
  show Continuous fun p : ℝ × ℝ =>
    ∫ y, y ^ k * (gaussD σ i (p.2 - p.1 * y - x'.1) * gauss1 σ (y - x'.2))
  refine continuous_of_dominated (bound := fun y => M * ((1 + |y|) ^ k * gauss1 σ (y - x'.2)))
    (fun p => (integrable_kernD_integrand hσ hi k p.1 p.2 x').aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall fun y => hM k p.1 p.2 x' y)
    ((integrable_pow_mul_gauss1_sub hσ k x'.2).const_mul M)
    (Filter.Eventually.of_forall fun y => ?_)
  have hc := continuous_gaussD σ i
  fun_prop

/-- Uniform bound on the kernels for `x'₂` in a bounded set. -/
lemma abs_kernD_le_const {i : ℕ} (hi : i ≤ 3) (k : ℕ) (R : ℝ) :
    ∃ C, ∀ t z : ℝ, ∀ x' : ℝ × ℝ, |x'.2| ≤ R → |kernD σ i k t z x'| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := abs_kernD_integrand_le hσ hi
  obtain ⟨C₁, hC₁0, hC₁⟩ := integral_pow_mul_gauss1_sub_le' k σ
  refine ⟨M * (C₁ * (1 + R) ^ k), fun t z x' hx => ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖kernD σ i k t z x'‖ ≤ ∫ y, M * ((1 + |y|) ^ k * gauss1 σ (y - x'.2)) :=
        norm_integral_le_of_norm_le ((integrable_pow_mul_gauss1_sub hσ k x'.2).const_mul M)
          (Filter.Eventually.of_forall fun y => hM k t z x' y)
    _ = M * ∫ y, (1 + |y|) ^ k * gauss1 σ (y - x'.2) := integral_const_mul _ _
    _ ≤ M * (C₁ * (1 + |x'.2|) ^ k) := mul_le_mul_of_nonneg_left (hC₁ σ hσ le_rfl x'.2) hM0
    _ ≤ M * (C₁ * (1 + R) ^ k) := by gcongr

/-- Closed form of the mass kernel (completing the square). -/
lemma kernD_zero_zero (t z : ℝ) (x' : ℝ × ℝ) :
    kernD σ 0 0 t z x' = gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - x'.1 - t * x'.2) := by
  have hs' : 0 < σ / Real.sqrt (1 + t ^ 2) := div_pos hσ (Real.sqrt_pos.2 (by positivity))
  unfold kernD
  have h : ∀ y, y ^ 0 * (gaussD σ 0 (z - t * y - x'.1) * gauss1 σ (y - x'.2)) =
      gauss1 (σ * Real.sqrt (1 + t ^ 2)) (z - x'.1 - t * x'.2) *
        gauss1 (σ / Real.sqrt (1 + t ^ 2)) (y - (t * (z - x'.1) + x'.2) / (1 + t ^ 2)) := by
    intro y
    rw [pow_zero, one_mul, gaussD_zero, show z - t * y - x'.1 = (z - x'.1) - t * y by ring]
    exact gauss1_mul_gauss1 hσ t (z - x'.1) x'.2 y
  simp_rw [h]
  rw [integral_const_mul, integral_gauss1_sub hs', mul_one]

/-- Ratio bounds: on bounded sets of `t` and `x'`, every kernel is at most a polynomial in `z`
times the mass kernel. -/
lemma abs_kernD_le {i : ℕ} (hi : i ≤ 3) (k : ℕ) (R T : ℝ) :
    ∃ C : ℝ, ∃ n : ℕ, ∀ t z : ℝ, ∀ x' : ℝ × ℝ, |t| ≤ T → |x'.1| ≤ R → |x'.2| ≤ R →
      |kernD σ i k t z x'| ≤ C * (1 + |z|) ^ n * kernD σ 0 0 t z x' := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := abs_gaussD_le' hσ hi
  obtain ⟨C₁, hC₁0, hC₁⟩ := integral_pow_mul_gauss1_sub_le' (k + i) σ
  refine ⟨C₀ * (1 + R + T) ^ i * C₁ * ((1 + T) * (1 + R)) ^ (k + i), i + (k + i),
    fun t z x' ht hx1 hx2 => ?_⟩
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  have hR : 0 ≤ R := (abs_nonneg _).trans hx1
  have hq1 : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t])
  set s' := σ / Real.sqrt (1 + t ^ 2) with hs'
  set μ := (t * (z - x'.1) + x'.2) / (1 + t ^ 2) with hμ
  have hs'0 : 0 < s' := div_pos hσ (by linarith)
  have hs'σ : s' ≤ σ := div_le_self hσ.le hq1
  have hD := kernD_zero_zero hσ t z x'
  have hD0 : 0 ≤ kernD σ 0 0 t z x' := by
    rw [hD]; exact (gauss1_pos (mul_pos hσ (by linarith)) _).le
  set K := C₀ * (1 + R + T) ^ i * (1 + |z|) ^ i * kernD σ 0 0 t z x' with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ y, ‖y ^ k * (gaussD σ i (z - t * y - x'.1) * gauss1 σ (y - x'.2))‖ ≤
      K * ((1 + |y|) ^ (k + i) * gauss1 s' (y - μ)) := by
    intro y
    rw [Real.norm_eq_abs]
    have hv : z - t * y - x'.1 = (z - x'.1) - t * y := by ring
    rw [hv]
    have hprod := gauss1_mul_gauss1 hσ t (z - x'.1) x'.2 y
    have hg1 := (gauss1_pos hσ ((z - x'.1) - t * y)).le
    have hg2 := (gauss1_pos hσ (y - x'.2)).le
    have hvb : 1 + |(z - x'.1) - t * y| ≤ (1 + R + T) * ((1 + |z|) * (1 + |y|)) := by
      have e1 : |(z - x'.1) - t * y| ≤ |z| + R + T * |y| := by
        calc |(z - x'.1) - t * y| ≤ |z - x'.1| + |t * y| := abs_sub _ _
          _ ≤ (|z| + |x'.1|) + |t| * |y| := by rw [abs_mul]; gcongr; exact abs_sub _ _
          _ ≤ |z| + R + T * |y| := by gcongr
      nlinarith [abs_nonneg z, abs_nonneg y, mul_nonneg (abs_nonneg z) (abs_nonneg y),
        mul_nonneg hR (abs_nonneg y), mul_nonneg hT (abs_nonneg z), mul_nonneg hR (abs_nonneg z),
        mul_nonneg (mul_nonneg hR (abs_nonneg z)) (abs_nonneg y),
        mul_nonneg (mul_nonneg hT (abs_nonneg z)) (abs_nonneg y)]
    calc |y ^ k * (gaussD σ i ((z - x'.1) - t * y) * gauss1 σ (y - x'.2))|
        = |y| ^ k * |gaussD σ i ((z - x'.1) - t * y)| * gauss1 σ (y - x'.2) := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hg2, mul_assoc]
      _ ≤ (1 + |y|) ^ k * (C₀ * (1 + |(z - x'.1) - t * y|) ^ i * gauss1 σ ((z - x'.1) - t * y)) *
            gauss1 σ (y - x'.2) := by
          gcongr
          · linarith
          · exact hC₀ _
      _ ≤ (1 + |y|) ^ k * (C₀ * ((1 + R + T) * ((1 + |z|) * (1 + |y|))) ^ i *
            gauss1 σ ((z - x'.1) - t * y)) * gauss1 σ (y - x'.2) := by
          gcongr
      _ = (C₀ * (1 + R + T) ^ i * (1 + |z|) ^ i) * (1 + |y|) ^ (k + i) *
            (gauss1 σ ((z - x'.1) - t * y) * gauss1 σ (y - x'.2)) := by
          simp only [mul_pow, pow_add]; ring
      _ = K * ((1 + |y|) ^ (k + i) * gauss1 s' (y - μ)) := by
          rw [hprod, hK, hD]; ring
  have hμle : 1 + |μ| ≤ (1 + T) * (1 + R) * (1 + |z|) := by
    have h1 : |μ| ≤ |t * (z - x'.1) + x'.2| := by
      rw [hμ, abs_div, abs_of_pos (by positivity : (0:ℝ) < 1 + t ^ 2)]
      exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg t])
    have h2 : |t * (z - x'.1) + x'.2| ≤ T * (|z| + R) + R := by
      calc |t * (z - x'.1) + x'.2| ≤ |t| * |z - x'.1| + |x'.2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ T * (|z| + R) + R := by
          gcongr
          exact (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg z, mul_nonneg hT hR, mul_nonneg hT (abs_nonneg z),
      mul_nonneg hR (abs_nonneg z), mul_nonneg (mul_nonneg hT hR) (abs_nonneg z)]
  rw [← Real.norm_eq_abs]
  calc ‖kernD σ i k t z x'‖ ≤ ∫ y, K * ((1 + |y|) ^ (k + i) * gauss1 s' (y - μ)) :=
        norm_integral_le_of_norm_le ((integrable_pow_mul_gauss1_sub hs'0 (k + i) μ).const_mul K)
          (Filter.Eventually.of_forall hpt)
    _ = K * ∫ y, (1 + |y|) ^ (k + i) * gauss1 s' (y - μ) := integral_const_mul _ _
    _ ≤ K * (C₁ * (1 + |μ|) ^ (k + i)) := mul_le_mul_of_nonneg_left (hC₁ s' hs'0 hs'σ μ) hK0
    _ ≤ K * (C₁ * ((1 + T) * (1 + R) * (1 + |z|)) ^ (k + i)) := by gcongr
    _ = C₀ * (1 + R + T) ^ i * C₁ * ((1 + T) * (1 + R)) ^ (k + i) * (1 + |z|) ^ (i + (k + i)) *
          kernD σ 0 0 t z x' := by
          rw [hK]; simp only [mul_pow, pow_add]; ring

end BNT
