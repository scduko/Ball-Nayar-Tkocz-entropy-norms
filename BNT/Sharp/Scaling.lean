/-
# Rescaling a nice planar density

If `(Z, Y)` has density `G`, then `(α Z, β Y)` has density
`scale2 α β G (z, y) = (α β)⁻¹ G (z/α, y/β)`. Niceness is preserved, and the section quantities
transform homogeneously. This is used to reduce the estimates of Section 6 to the normalization
(5.3) `p(0) = G(0,0) = 1`, i.e. every nice density is `scale2 α β G'` with `G'` normalized,
`α = 1/p(0)`, `β = p(0)/G(0,0)`.
-/
import BNT.LocalBound

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The density of `(α Z, β Y)` when `(Z, Y)` has density `G`. -/
noncomputable def scale2 (α β : ℝ) (G : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun x => (α * β)⁻¹ * G (x.1 / α, x.2 / β)

variable {G : ℝ × ℝ → ℝ} {α β : ℝ}

lemma scale2_zero (α β : ℝ) (G : ℝ × ℝ → ℝ) : scale2 α β G 0 = (α * β)⁻¹ * G 0 := by
  show (α * β)⁻¹ * G ((0 : ℝ) / α, (0 : ℝ) / β) = (α * β)⁻¹ * G 0
  rw [zero_div, zero_div]
  rfl

/-- The Gaussian weight of a rescaled point is dominated by a Gaussian weight of the point. -/
lemma exp_scale_le (α β : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ × ℝ) :
    Real.exp (-c * ((x.1 / α) ^ 2 + (x.2 / β) ^ 2)) ≤
      Real.exp (-(c * min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2)) * (x.1 ^ 2 + x.2 ^ 2)) := by
  apply Real.exp_le_exp.2
  have h1 : min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2) ≤ (α⁻¹) ^ 2 := min_le_left _ _
  have h2 : min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2) ≤ (β⁻¹) ^ 2 := min_le_right _ _
  have e1 : (x.1 / α) ^ 2 = x.1 ^ 2 * (α⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]
  have e2 : (x.2 / β) ^ 2 = x.2 ^ 2 * (β⁻¹) ^ 2 := by rw [div_eq_mul_inv, mul_pow]
  rw [e1, e2]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg x.1)
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x.2)
  nlinarith

theorem isNiceDensity_scale2 (hG : IsNiceDensity G) (hα : 0 < α) (hβ : 0 < β) :
    IsNiceDensity (scale2 α β G) := by
  have hc : 0 < (α * β)⁻¹ := by positivity
  have hm : 0 < min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2) := lt_min (by positivity) (by positivity)
  refine ⟨fun x => mul_pos hc (hG.pos _), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show (α * β)⁻¹ * G ((-x).1 / α, (-x).2 / β) = (α * β)⁻¹ * G (x.1 / α, x.2 / β)
    rw [← hG.even (x.1 / α, x.2 / β)]
    simp [neg_div]
  · refine ⟨fun x => (mul_pos hc (hG.pos _)).le, fun x y θ h0 h1 => ?_⟩
    have h := hG.logConcave.2 (x.1 / α, x.2 / β) (y.1 / α, y.2 / β) θ h0 h1
    have e : (1 - θ) • (x.1 / α, x.2 / β) + θ • (y.1 / α, y.2 / β) =
        (((1 - θ) • x + θ • y).1 / α, ((1 - θ) • x + θ • y).2 / β) := by
      ext <;> simp <;> ring
    rw [e] at h
    have hcc : (α * β)⁻¹ ^ (1 - θ) * (α * β)⁻¹ ^ θ = (α * β)⁻¹ := by
      rw [← Real.rpow_add hc]; simp
    show ((α * β)⁻¹ * G (x.1 / α, x.2 / β)) ^ (1 - θ) *
        ((α * β)⁻¹ * G (y.1 / α, y.2 / β)) ^ θ ≤
      (α * β)⁻¹ * G (((1 - θ) • x + θ • y).1 / α, ((1 - θ) • x + θ • y).2 / β)
    calc ((α * β)⁻¹ * G (x.1 / α, x.2 / β)) ^ (1 - θ) *
          ((α * β)⁻¹ * G (y.1 / α, y.2 / β)) ^ θ
        = ((α * β)⁻¹ ^ (1 - θ) * (α * β)⁻¹ ^ θ) *
            (G (x.1 / α, x.2 / β) ^ (1 - θ) * G (y.1 / α, y.2 / β) ^ θ) := by
          rw [Real.mul_rpow hc.le (hG.pos _).le, Real.mul_rpow hc.le (hG.pos _).le]
          ring
      _ = (α * β)⁻¹ * (G (x.1 / α, x.2 / β) ^ (1 - θ) * G (y.1 / α, y.2 / β) ^ θ) := by
          rw [hcc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h hc.le
  · have := hG.continuous
    unfold scale2
    fun_prop
  · obtain ⟨C, c, hc0, h⟩ := hG.decay
    have hC : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((hG.pos 0).le.trans (h 0)) (Real.exp_pos _)
    refine ⟨(α * β)⁻¹ * C, c * min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2), mul_pos hc0 hm, fun x => ?_⟩
    calc scale2 α β G x = (α * β)⁻¹ * G (x.1 / α, x.2 / β) := rfl
      _ ≤ (α * β)⁻¹ * (C * Real.exp (-c * ((x.1 / α) ^ 2 + (x.2 / β) ^ 2))) :=
          mul_le_mul_of_nonneg_left (h (x.1 / α, x.2 / β)) hc.le
      _ ≤ (α * β)⁻¹ * (C * Real.exp (-(c * min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2)) *
            (x.1 ^ 2 + x.2 ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (exp_scale_le α β hc0 x) hC) hc.le
      _ = _ := by ring
  · obtain ⟨G₁, hG₁c, hG₁d, C, c, hc0, h⟩ := hG.deriv_fst
    have hC : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (Real.exp_pos _)
    have hc' : 0 < (α * β)⁻¹ * α⁻¹ := by positivity
    refine ⟨fun x => (α * β)⁻¹ * α⁻¹ * G₁ (x.1 / α, x.2 / β), by fun_prop, fun z y => ?_,
      (α * β)⁻¹ * α⁻¹ * C, c * min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2), mul_pos hc0 hm, fun x => ?_⟩
    · have h1 : HasDerivAt (fun z : ℝ => z / α) α⁻¹ z := by
        simpa using (hasDerivAt_id z).div_const α
      have h2 : HasDerivAt (fun z => (α * β)⁻¹ * G (z / α, y / β))
          ((α * β)⁻¹ * (G₁ (z / α, y / β) * α⁻¹)) z :=
        ((hG₁d (z / α) (y / β)).comp z h1).const_mul (α * β)⁻¹
      have e : (α * β)⁻¹ * α⁻¹ * G₁ (z / α, y / β) =
          (α * β)⁻¹ * (G₁ (z / α, y / β) * α⁻¹) := by ring
      show HasDerivAt (fun z => (α * β)⁻¹ * G (z / α, y / β))
        ((α * β)⁻¹ * α⁻¹ * G₁ (z / α, y / β)) z
      rw [e]
      exact h2
    · show |(α * β)⁻¹ * α⁻¹ * G₁ (x.1 / α, x.2 / β)| ≤ _
      rw [abs_mul, abs_of_pos hc']
      calc (α * β)⁻¹ * α⁻¹ * |G₁ (x.1 / α, x.2 / β)|
          ≤ (α * β)⁻¹ * α⁻¹ * (C * Real.exp (-c * ((x.1 / α) ^ 2 + (x.2 / β) ^ 2))) :=
            mul_le_mul_of_nonneg_left (h (x.1 / α, x.2 / β)) hc'.le
        _ ≤ (α * β)⁻¹ * α⁻¹ * (C * Real.exp (-(c * min ((α⁻¹) ^ 2) ((β⁻¹) ^ 2)) *
              (x.1 ^ 2 + x.2 ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (exp_scale_le α β hc0 x) hC) hc'.le
        _ = _ := by ring

theorem secMoment_scale2 (hα : 0 < α) (hβ : 0 < β) (G : ℝ × ℝ → ℝ) (k : ℕ) (z : ℝ) :
    secMoment (scale2 α β G) k z = β ^ k / α * secMoment G k (z / α) := by
  have h := Measure.integral_comp_div
    (fun u : ℝ => (β * u) ^ k * ((α * β)⁻¹ * G (z / α, u))) β
  have e : (fun y : ℝ => (β * (y / β)) ^ k * ((α * β)⁻¹ * G (z / α, y / β))) =
      fun y => y ^ k * scale2 α β G (z, y) := by
    funext y
    rw [mul_div_cancel₀ _ hβ.ne']
    rfl
  have e' : (fun u : ℝ => (β * u) ^ k * ((α * β)⁻¹ * G (z / α, u))) =
      fun u => (β ^ k * (α * β)⁻¹) * (u ^ k * G (z / α, u)) := by
    funext u; ring
  simp only [e] at h
  unfold secMoment
  rw [h, abs_of_pos hβ, smul_eq_mul, e', integral_const_mul]
  field_simp

theorem centMoment_scale2 (hG : IsNiceDensity G) (hα : 0 < α) (hβ : 0 < β) (z : ℝ) :
    centMoment (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)
        (secMoment (scale2 α β G) 2) z =
      β ^ 2 / α * centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) (z / α) := by
  have hp := (hG.secMoment_zero_pos (z / α)).ne'
  simp only [centMoment, secMoment_scale2 hα hβ]
  field_simp

/-- The average logarithmic drop is invariant under the rescaling `a ↦ α⁻¹ a(·/α)`. -/
lemma avgDrop_scale (hα : 0 < α) (a : ℝ → ℝ) (r : ℝ) :
    avgDrop (fun s => α⁻¹ * a (s / α)) r = avgDrop a (r / α) := by
  have h := intervalIntegral.integral_comp_div (a := 0) (b := r) (fun u : ℝ => u * a u) hα.ne'
  have e : (fun s : ℝ => s * (α⁻¹ * a (s / α))) = fun s => s / α * a (s / α) := by
    funext s; ring
  unfold avgDrop
  rw [e, h, zero_div, smul_eq_mul]
  field_simp

/-- Chain rule for a dilation of the variable (no differentiability needed). -/
lemma deriv_comp_div_const (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun z => f (z / c)) x = c⁻¹ * deriv f (x / c) := by
  have e : (fun z => f (z / c)) = fun z => f (c⁻¹ * z) := by
    funext z; rw [inv_mul_eq_div]
  rw [e, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul]

/-- The quadratic form of Proposition 4.1 is homogeneous: `(β²/α) · form(r/α, b/β)`. -/
theorem localForm_scale2 (hG : IsNiceDensity G) (hα : 0 < α) (hβ : 0 < β) {r : ℝ} (hr : 0 < r)
    (b : ℝ) :
    localForm (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)
        (secMoment (scale2 α β G) 2) r b =
      β ^ 2 / α * localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) (r / α) (b / β) := by
  have hpos : ∀ z, secMoment G 0 z ≠ 0 := fun z => (hG.secMoment_zero_pos z).ne'
  -- the rescaled section functions
  have hp : secMoment (scale2 α β G) 0 = fun z => α⁻¹ * secMoment G 0 (z / α) := by
    funext z
    rw [secMoment_scale2 hα hβ, pow_zero, one_div]
  have hM : centMoment (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)
      (secMoment (scale2 α β G) 2) =
      fun z => β ^ 2 / α *
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) (z / α) :=
    funext fun z => centMoment_scale2 hG hα hβ z
  have hm : condMean (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1) =
      fun z => β * condMean (secMoment G 0) (secMoment G 1) (z / α) := by
    funext z
    have := hpos (z / α)
    simp only [condMean, secMoment_scale2 hα hβ]
    field_simp
  -- derivatives
  have hdp : ∀ s, deriv (secMoment (scale2 α β G) 0) s =
      α⁻¹ * (α⁻¹ * deriv (secMoment G 0) (s / α)) := by
    intro s
    rw [hp, deriv_const_mul_field, deriv_comp_div_const]
  have hdM : deriv (centMoment (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)
      (secMoment (scale2 α β G) 2)) r =
      β ^ 2 / α * (α⁻¹ *
        deriv (centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2)) (r / α)) := by
    rw [hM, deriv_const_mul_field, deriv_comp_div_const]
  have hdm : deriv (condMean (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)) r =
      β * (α⁻¹ * deriv (condMean (secMoment G 0) (secMoment G 1)) (r / α)) := by
    rw [hm, deriv_const_mul_field, deriv_comp_div_const]
  -- slopes
  have ha : logSlope (secMoment (scale2 α β G) 0) =
      fun s => α⁻¹ * logSlope (secMoment G 0) (s / α) := by
    funext s
    have := hpos (s / α)
    simp only [logSlope, hdp, secMoment_scale2 hα hβ]
    field_simp
  have hB : momSlope (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1)
      (secMoment (scale2 α β G) 2) r =
      β ^ 2 / α * momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) (r / α) := by
    have := hpos (r / α)
    simp only [momSlope, hdM, secMoment_scale2 hα hβ]
    field_simp
  have hm' : condMean (secMoment (scale2 α β G) 0) (secMoment (scale2 α β G) 1) r =
      β * condMean (secMoment G 0) (secMoment G 1) (r / α) := by
    rw [hm]
  unfold localForm
  rw [hB, hdm, hm', ha, avgDrop_scale hα]
  field_simp

/-- Every nice density is a rescaling of one normalized by (5.3): `p(0) = G(0,0) = 1`. -/
theorem IsNiceDensity.exists_normalized (hG : IsNiceDensity G) :
    ∃ (α β : ℝ) (G' : ℝ × ℝ → ℝ), 0 < α ∧ 0 < β ∧ IsNiceDensity G' ∧
      secMoment G' 0 0 = 1 ∧ G' 0 = 1 ∧ G = scale2 α β G' ∧
      α = (secMoment G 0 0)⁻¹ ∧ β = secMoment G 0 0 / G 0 := by
  have hp : 0 < secMoment G 0 0 := hG.secMoment_zero_pos 0
  have hG0 : 0 < G 0 := hG.pos 0
  have hα : 0 < (secMoment G 0 0)⁻¹ := inv_pos.2 hp
  have hβ : 0 < secMoment G 0 0 / G 0 := div_pos hp hG0
  refine ⟨(secMoment G 0 0)⁻¹, secMoment G 0 0 / G 0,
    scale2 ((secMoment G 0 0)⁻¹)⁻¹ (secMoment G 0 0 / G 0)⁻¹ G, hα, hβ,
    isNiceDensity_scale2 hG (inv_pos.2 hα) (inv_pos.2 hβ), ?_, ?_, ?_, rfl, rfl⟩
  · rw [secMoment_scale2 (inv_pos.2 hα) (inv_pos.2 hβ), pow_zero, zero_div]
    field_simp
  · rw [scale2_zero]
    field_simp
  · funext x
    show G x = ((secMoment G 0 0)⁻¹ * (secMoment G 0 0 / G 0))⁻¹ *
      ((((secMoment G 0 0)⁻¹)⁻¹ * (secMoment G 0 0 / G 0)⁻¹)⁻¹ *
        G (x.1 / (secMoment G 0 0)⁻¹ / ((secMoment G 0 0)⁻¹)⁻¹,
          x.2 / (secMoment G 0 0 / G 0) / (secMoment G 0 0 / G 0)⁻¹))
    have e1 : x.1 / (secMoment G 0 0)⁻¹ / ((secMoment G 0 0)⁻¹)⁻¹ = x.1 := by
      field_simp
    have e2 : x.2 / (secMoment G 0 0 / G 0) / (secMoment G 0 0 / G 0)⁻¹ = x.2 := by
      field_simp
    rw [e1, e2]
    field_simp

end BNT
