/-
# One-sided moments along a segment (helpers for Section 4.4)

For a nice density `G` we consider the one-sided second moments
`H_σ(z,t) = ∫ (σ (y - γ z) + t)₊² G(z,y) dy` restricted to the segment `s ↦ (r - s r, s θ)`:
`segMom G γ r σ θ s`. It is positive and log-concave in `s` (Prékopa), and differentiable
under the integral sign.
-/
import BNT.NiceDensity

open MeasureTheory Real Set Filter Topology

namespace BNT

/-! ### Elementary facts -/

/-- `u ↦ (u₊)²` has derivative `2 u₊` everywhere. -/
lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun u : ℝ => (max u 0) ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · have : (fun u : ℝ => (max u 0) ^ 2) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with v hv
      simp [max_eq_right (le_of_lt (mem_Iio.1 hv))]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq this
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun x : ℝ => x ^ 2) ?_
      (Asymptotics.isLittleO_pow_id one_lt_two)
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]
    exact max_zero_sq_le x
  · have : (fun u : ℝ => (max u 0) ^ 2) =ᶠ[𝓝 u] fun v => v ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      simp [max_eq_left (le_of_lt (mem_Ioi.1 hv))]
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow 2 u).congr_of_eventuallyEq this
    convert this using 1
    norm_num

lemma sq_affine_le (a c y : ℝ) : (a * y + c) ^ 2 ≤ (2 * a ^ 2 + 2 * c ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (a * y - c), sq_nonneg a, sq_nonneg c,
    mul_nonneg (sq_nonneg c) (sq_nonneg y)]

lemma abs_max_zero_le (w : ℝ) : |max w 0| ≤ |w| := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self w) (abs_nonneg w)

/-- Pointwise bound for the derivative of the integrand of `segMom`. -/
lemma deriv_integrand_bound {m g g1 a r θ M Y E : ℝ} (hm : |m| ≤ M * Y) (hQ : m ^ 2 ≤ M * Y)
    (hg : |g| ≤ E) (hg1 : |g1| ≤ E) :
    |2 * m * a * g - r * (m ^ 2 * g1) + θ * (2 * m * g)| ≤
      (2 * |a| + |r| + 2 * |θ|) * (M * Y * E) := by
  have hMY : 0 ≤ M * Y := (abs_nonneg _).trans hm
  have h1 : |m| * |g| ≤ M * Y * E := mul_le_mul hm hg (abs_nonneg _) hMY
  have h2 : m ^ 2 * |g1| ≤ M * Y * E := mul_le_mul hQ hg1 (abs_nonneg _) hMY
  calc |2 * m * a * g - r * (m ^ 2 * g1) + θ * (2 * m * g)|
      ≤ |2 * m * a * g| + |r * (m ^ 2 * g1)| + |θ * (2 * m * g)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ = 2 * |a| * (|m| * |g|) + |r| * (m ^ 2 * |g1|) + 2 * |θ| * (|m| * |g|) := by
        simp only [abs_mul, abs_two, abs_pow, sq_abs]; ring
    _ ≤ 2 * |a| * (M * Y * E) + |r| * (M * Y * E) + 2 * |θ| * (M * Y * E) := by
        gcongr
    _ = _ := by ring

lemma integrable_quad_gauss {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Integrable (fun y : ℝ => K * ((1 + y ^ 2) * Real.exp (-c * y ^ 2))) := by
  have h := (integrable_gaussDom 0 1 hc).add (integrable_gaussDom 2 1 hc)
  refine (h.congr (ae_of_all _ fun y => ?_)).const_mul K
  simp only [Pi.add_apply, pow_zero, one_mul, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_pow,
    sq_abs]
  ring

/-- One-sided moment along the segment `s ↦ (r - s r, s θ)`:
`∫ (σ (y - γ (r - s r)) + s θ)₊² G(r - s r, y) dy`. -/
noncomputable def segMom (G : ℝ × ℝ → ℝ) (γ r σ θ s : ℝ) : ℝ :=
  ∫ y, (max (σ * (y - γ * (r - s * r)) + s * θ) 0) ^ 2 * G (r - s * r, y)

/-- The integrand of `segMom` is log-concave in `(s, y)`. -/
lemma isLogConcave_segIntegrand {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G) (γ r σ θ : ℝ) :
    IsLogConcave (fun w : ℝ × ℝ =>
      (max (σ * (w.2 - γ * (r - w.1 * r)) + w.1 * θ) 0) ^ 2 * G (r - w.1 * r, w.2)) := by
  refine IsLogConcave.mul
    (f := fun w : ℝ × ℝ => (max (σ * (w.2 - γ * (r - w.1 * r)) + w.1 * θ) 0) ^ 2)
    (g := fun w : ℝ × ℝ => G (r - w.1 * r, w.2)) ?_ ?_
  · refine ⟨fun w => sq_nonneg _, fun a b t h0 h1 => ?_⟩
    have := isLogConcave_max_zero_sq.2 (σ * (a.2 - γ * (r - a.1 * r)) + a.1 * θ)
      (σ * (b.2 - γ * (r - b.1 * r)) + b.1 * θ) t h0 h1
    have e : σ * (((1 - t) • a + t • b).2 - γ * (r - ((1 - t) • a + t • b).1 * r)) +
        ((1 - t) • a + t • b).1 * θ =
        (1 - t) • (σ * (a.2 - γ * (r - a.1 * r)) + a.1 * θ) +
          t • (σ * (b.2 - γ * (r - b.1 * r)) + b.1 * θ) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
    beta_reduce at this ⊢
    rw [e]
    exact this
  · refine ⟨fun w => hlc.nonneg _, fun a b t h0 h1 => ?_⟩
    have := hlc.2 (r - a.1 * r, a.2) (r - b.1 * r, b.2) t h0 h1
    convert this using 2
    ext <;> simp; ring

namespace IsNiceDensity

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

lemma integrable_quad (z : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (C : ℝ)
    (hC : ∀ y, |q y| ≤ C * (1 + y ^ 2)) : Integrable (fun y => q y * G (z, y)) :=
  integrable_mul_sec hG.logConcave hG.integrable_moment z hq C hC

lemma integrable_maxSq (σ c t z : ℝ) :
    Integrable (fun y => (max (σ * (y - c) + t) 0) ^ 2 * G (z, y)) := by
  refine hG.integrable_quad z (q := fun y => (max (σ * (y - c) + t) 0) ^ 2) (by fun_prop)
    (2 * σ ^ 2 + 2 * (t - σ * c) ^ 2) fun y => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have e : σ * (y - c) + t = σ * y + (t - σ * c) := by ring
  rw [e]
  exact (max_zero_sq_le _).trans (sq_affine_le σ (t - σ * c) y)

lemma integrable_maxSq' (σ c z : ℝ) :
    Integrable (fun y => (max (σ * (y - c)) 0) ^ 2 * G (z, y)) := by
  simpa only [add_zero] using hG.integrable_maxSq σ c 0 z

lemma integrable_maxLin (σ c z : ℝ) :
    Integrable (fun y => 2 * max (σ * (y - c)) 0 * G (z, y)) := by
  refine hG.integrable_quad z (q := fun y => 2 * max (σ * (y - c)) 0) (by fun_prop)
    (1 + (2 * σ ^ 2 + 2 * (-(σ * c)) ^ 2)) fun y => ?_
  have e : σ * (y - c) = σ * y + -(σ * c) := by ring
  have h1 := abs_max_zero_le (σ * (y - c))
  have h2 := sq_affine_le σ (-(σ * c)) y
  rw [← e] at h2
  rw [abs_mul, abs_two]
  have h3 : 2 * |σ * (y - c)| ≤ 1 + (σ * (y - c)) ^ 2 := by
    nlinarith [sq_abs (σ * (y - c)), sq_nonneg (|σ * (y - c)| - 1)]
  have h4 : 0 ≤ 2 * σ ^ 2 + 2 * (-(σ * c)) ^ 2 := by positivity
  nlinarith [sq_nonneg y]

lemma exists_joint_bound : ∃ G₁ : ℝ × ℝ → ℝ, Continuous G₁ ∧
    (∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) ∧
      |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2) := by
  obtain ⟨G₁, hc, hd, C₁, c₁, hc₁, h₁⟩ := hG.exists_deriv_bound
  obtain ⟨C₀, c₀, hc₀, h₀⟩ := hG.exists_gauss_bound
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h₀ 0 0)) (exp_pos _)
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h₁ 0 0)) (exp_pos _)
  refine ⟨G₁, hc, hd, max C₀ C₁, min c₀ c₁, lt_min hc₀ hc₁, fun z y => ⟨?_, ?_⟩⟩
  · refine (h₀ z y).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (hC₀.trans (le_max_left _ _)))
    nlinarith [min_le_left c₀ c₁, sq_nonneg y]
  · refine (h₁ z y).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (hC₀.trans (le_max_left _ _)))
    nlinarith [min_le_right c₀ c₁, sq_nonneg y]

/-- Positivity of the one-sided moments (`σ ≠ 0`). -/
lemma integral_maxSq_pos (σ c t z : ℝ) (hσ : σ ≠ 0) :
    0 < ∫ y, (max (σ * (y - c) + t) 0) ^ 2 * G (z, y) := by
  have hcont := hG.continuous
  have hf : Continuous (fun y => (max (σ * (y - c) + t) 0) ^ 2 * G (z, y)) := by fun_prop
  rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (sq_nonneg _) (hG.pos _).le)
    (hG.integrable_maxSq σ c t z)]
  refine hf.isOpen_support.measure_pos volume ⟨c + (|t| + 1) / σ, ?_⟩
  rw [Function.mem_support]
  have h1 : σ * (c + (|t| + 1) / σ - c) + t = |t| + 1 + t := by field_simp; ring
  have h2 : 0 < |t| + 1 + t := by linarith [neg_abs_le t]
  rw [h1, max_eq_left h2.le]
  exact (mul_pos (pow_pos h2 2) (hG.pos _)).ne'

lemma segMom_pos (γ r σ θ s : ℝ) (hσ : σ ≠ 0) : 0 < segMom G γ r σ θ s :=
  hG.integral_maxSq_pos σ (γ * (r - s * r)) (s * θ) (r - s * r) hσ

lemma isLogConcave_segMom (γ r σ θ : ℝ) : IsLogConcave (segMom G γ r σ θ) :=
  (isLogConcave_segIntegrand hG.logConcave γ r σ θ).integral_snd
    (f := fun w : ℝ × ℝ =>
      (max (σ * (w.2 - γ * (r - w.1 * r)) + w.1 * θ) 0) ^ 2 * G (r - w.1 * r, w.2))
    (fun s => hG.integrable_maxSq σ (γ * (r - s * r)) (s * θ) (r - s * r))

/-- Differentiation of `segMom` under the integral sign at `s = 0`. -/
lemma hasDerivAt_segMom_aux {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁)
    (hG₁d : ∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) ∧
      |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2))
    (γ r σ θ : ℝ) :
    Integrable (fun y => (2 * max (σ * (y - γ * r)) 0 * (σ * γ * r) * G (r, y) -
        r * ((max (σ * (y - γ * r)) 0) ^ 2 * G₁ (r, y))) +
        θ * (2 * max (σ * (y - γ * r)) 0 * G (r, y))) ∧
    HasDerivAt (segMom G γ r σ θ) (∫ y, ((2 * max (σ * (y - γ * r)) 0 * (σ * γ * r) * G (r, y) -
        r * ((max (σ * (y - γ * r)) 0) ^ 2 * G₁ (r, y))) +
        θ * (2 * max (σ * (y - γ * r)) 0 * G (r, y)))) 0 := by
  have hcont := hG.continuous
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hb 0 0).1) (exp_pos _)
  set B : ℝ := |σ * γ * r| + |σ * γ * r + θ| with hB
  set M : ℝ := 1 + (2 * σ ^ 2 + 2 * B ^ 2) with hM
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => (max (σ * (y - γ * (r - s * r)) + s * θ) 0) ^ 2 * G (r - s * r, y))
    (F' := fun s y => (2 * max (σ * (y - γ * (r - s * r)) + s * θ) 0 * (σ * γ * r) *
        G (r - s * r, y) - r * ((max (σ * (y - γ * (r - s * r)) + s * θ) 0) ^ 2 *
        G₁ (r - s * r, y))) + θ * (2 * max (σ * (y - γ * (r - s * r)) + s * θ) 0 *
        G (r - s * r, y)))
    (x₀ := 0) (bound := fun y => (2 * |σ * γ * r| + |r| + 2 * |θ|) * (M * C) *
      ((1 + y ^ 2) * Real.exp (-c * y ^ 2)))
    (s := Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (by fun_prop : Continuous _).aestronglyMeasurable)
    (hG.integrable_maxSq σ (γ * (r - 0 * r)) (0 * θ) (r - 0 * r))
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y s hs => by
      have hs' : |s| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
      obtain ⟨hg, hg1⟩ := hb (r - s * r) y
      have hwe : σ * (y - γ * (r - s * r)) + s * θ =
          σ * y + (-(σ * γ * r) + s * (σ * γ * r + θ)) := by ring
      have hcB : |-(σ * γ * r) + s * (σ * γ * r + θ)| ≤ B := by
        refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hs'
      have hcB2 : (-(σ * γ * r) + s * (σ * γ * r + θ)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcB 2
      have hw2 : (σ * (y - γ * (r - s * r)) + s * θ) ^ 2 ≤
          (2 * σ ^ 2 + 2 * B ^ 2) * (1 + y ^ 2) := by
        rw [hwe]
        refine (sq_affine_le _ _ _).trans ?_
        gcongr
      have hY : 1 ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
      have hw0 : 0 ≤ 2 * σ ^ 2 + 2 * B ^ 2 := by positivity
      have hm : |max (σ * (y - γ * (r - s * r)) + s * θ) 0| ≤ M * (1 + y ^ 2) := by
        refine (abs_max_zero_le _).trans ?_
        have := sq_abs (σ * (y - γ * (r - s * r)) + s * θ)
        nlinarith [sq_nonneg (|σ * (y - γ * (r - s * r)) + s * θ| - 1)]
      have hQ : (max (σ * (y - γ * (r - s * r)) + s * θ) 0) ^ 2 ≤ M * (1 + y ^ 2) := by
        refine (max_zero_sq_le _).trans (hw2.trans ?_)
        nlinarith
      rw [Real.norm_eq_abs]
      refine (deriv_integrand_bound hm hQ hg hg1).trans (le_of_eq ?_)
      ring)
    (integrable_quad_gauss hc _)
    (ae_of_all _ fun y s _ => by
      have hw : HasDerivAt (fun s => σ * (y - γ * (r - s * r)) + s * θ) (σ * γ * r + θ) s := by
        have := (hasDerivAt_mul_const (σ * γ * r + θ) :
          HasDerivAt (fun s : ℝ => s * (σ * γ * r + θ)) _ s).const_add (σ * (y - γ * r))
        convert this using 1
        funext s; ring
      have hz : HasDerivAt (fun s => r - s * r) (-r) s :=
        (hasDerivAt_mul_const r : HasDerivAt (fun s : ℝ => s * r) r s).const_sub r
      have h1 : HasDerivAt (fun s => (max (σ * (y - γ * (r - s * r)) + s * θ) 0) ^ 2)
          (2 * max (σ * (y - γ * (r - s * r)) + s * θ) 0 * (σ * γ * r + θ)) s :=
        (hasDerivAt_max_zero_sq _).comp s hw
      have h2' := (hG₁d (r - s * r) y).comp s hz
      have h2 : HasDerivAt (fun s => G (r - s * r, y)) (G₁ (r - s * r, y) * -r) s := h2'
      have := h1.mul h2
      convert this using 1
      ring)
  simp only [zero_mul, sub_zero, add_zero] at key
  exact key

/-- `∫ (y - γ z)² G(z,y) dy = S_γ(z)`. -/
lemma integral_sq_shift (γ z : ℝ) : ∫ y, (y - γ * z) ^ 2 * G (z, y) = shearMoment G γ z := by
  have hfun : (fun y => (y - γ * z) ^ 2 * G (z, y)) = fun y =>
      (y ^ 2 * G (z, y) - (2 * γ * z) * (y ^ 1 * G (z, y))) +
        (γ ^ 2 * z ^ 2) * (y ^ 0 * G (z, y)) := by
    funext y; ring
  have i2 := hG.integrable_pow_mul 2 z
  have i1 := (hG.integrable_pow_mul 1 z).const_mul (2 * γ * z)
  have i0 := (hG.integrable_pow_mul 0 z).const_mul (γ ^ 2 * z ^ 2)
  have i21 : Integrable (fun y => y ^ 2 * G (z, y) - (2 * γ * z) * (y ^ 1 * G (z, y))) :=
    i2.sub i1
  rw [hfun, integral_add i21 i0, integral_sub i2 i1, integral_const_mul,
    integral_const_mul]
  rfl

/-- `H₊ + H₋ = ∫ (y - c)² G`. -/
lemma integral_maxSq_add (c z : ℝ) :
    (∫ y, (max (1 * (y - c)) 0) ^ 2 * G (z, y)) + (∫ y, (max (-1 * (y - c)) 0) ^ 2 * G (z, y)) =
      ∫ y, (y - c) ^ 2 * G (z, y) := by
  rw [← integral_add (hG.integrable_maxSq' 1 c z) (hG.integrable_maxSq' (-1) c z)]
  congr 1
  funext y
  rw [sq_eq_max_sq_add (y - c), one_mul, neg_one_mul]
  ring

lemma segMom_add (γ r s : ℝ) :
    segMom G γ r 1 0 s + segMom G γ r (-1) 0 s = shearMoment G γ (r - s * r) := by
  unfold segMom
  simp only [mul_zero, add_zero]
  rw [hG.integral_maxSq_add, hG.integral_sq_shift]

lemma differentiable_shearMoment (γ : ℝ) : Differentiable ℝ (shearMoment G γ) := by
  have h0 := hG.differentiable_secMoment' 0
  have h1 := hG.differentiable_secMoment' 1
  have h2 := hG.differentiable_secMoment' 2
  show Differentiable ℝ (fun z => secMoment G 2 z - 2 * γ * z * secMoment G 1 z +
    γ ^ 2 * z ^ 2 * secMoment G 0 z)
  fun_prop

omit hG in
lemma segMom_zero (γ r σ θ : ℝ) :
    segMom G γ r σ θ 0 = ∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y) := by
  simp only [segMom, zero_mul, sub_zero, add_zero]

/-- Jensen at the central section: `H_σ(0, θ) ≥ θ² p(0)` for `θ ≥ 0`. -/
lemma segMom_one_ge (γ r σ θ : ℝ) (hθ : 0 ≤ θ) :
    θ ^ 2 * secMoment G 0 0 ≤ segMom G γ r σ θ 1 := by
  have hK : segMom G γ r σ θ 1 = ∫ y, (max (σ * (y - 0) + θ) 0) ^ 2 * G (0, y) := by
    simp only [segMom, one_mul, sub_self, mul_zero]
  rw [hK]
  have hpt : ∀ y, θ ^ 2 * (y ^ 0 * G (0, y)) + (2 * θ * σ) * (y ^ 1 * G (0, y)) ≤
      (max (σ * (y - 0) + θ) 0) ^ 2 * G (0, y) := by
    intro y
    have hg := (hG.pos (0, y)).le
    have : θ ^ 2 + 2 * θ * σ * y ≤ (max (σ * (y - 0) + θ) 0) ^ 2 := by
      rw [sub_zero]
      rcases le_total 0 (σ * y + θ) with h | h
      · rw [max_eq_left h]; nlinarith [sq_nonneg (σ * y)]
      · rw [max_eq_right h]; nlinarith [mul_nonneg hθ (neg_nonneg.2 h)]
    calc _ = (θ ^ 2 + 2 * θ * σ * y) * G (0, y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hg
  have hi0 := (hG.integrable_pow_mul 0 0).const_mul (θ ^ 2)
  have hi1 := (hG.integrable_pow_mul 1 0).const_mul (2 * θ * σ)
  have hi01 : Integrable (fun y => θ ^ 2 * (y ^ 0 * G (0, y)) +
      (2 * θ * σ) * (y ^ 1 * G (0, y))) := hi0.add hi1
  have := integral_mono hi01 (hG.integrable_maxSq σ 0 θ 0) hpt
  rw [integral_add hi0 hi1, integral_const_mul, integral_const_mul] at this
  have h1 : ∫ y, y ^ 1 * G (0, y) = 0 := secMoment_one_zero hG.even
  rw [h1, mul_zero, add_zero] at this
  exact this

/-- `E₊ - E₋ = 2 (P₁ - γ r p)`. -/
lemma integral_maxLin_sub (γ r : ℝ) :
    (∫ y, 2 * max (1 * (y - γ * r)) 0 * G (r, y)) -
        (∫ y, 2 * max (-1 * (y - γ * r)) 0 * G (r, y)) =
      2 * (secMoment G 1 r - γ * r * secMoment G 0 r) := by
  rw [← integral_sub (hG.integrable_maxLin 1 (γ * r) r) (hG.integrable_maxLin (-1) (γ * r) r)]
  have hfun : (fun y => 2 * max (1 * (y - γ * r)) 0 * G (r, y) -
      2 * max (-1 * (y - γ * r)) 0 * G (r, y)) =
      fun y => 2 * (y ^ 1 * G (r, y)) - (2 * γ * r) * (y ^ 0 * G (r, y)) := by
    funext y
    have : max (1 * (y - γ * r)) 0 - max (-1 * (y - γ * r)) 0 = y - γ * r := by
      rcases le_total (y - γ * r) 0 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    linear_combination (2 * G (r, y)) * this
  rw [hfun, integral_sub ((hG.integrable_pow_mul 1 r).const_mul _)
    ((hG.integrable_pow_mul 0 r).const_mul _), integral_const_mul, integral_const_mul]
  unfold secMoment
  ring

/-- Cauchy–Schwarz in the form `e (E₊ + E₋) ≤ H₊ + H₋ + e² p`. -/
lemma integral_cs (γ r e : ℝ) :
    e * ((∫ y, 2 * max (1 * (y - γ * r)) 0 * G (r, y)) +
        (∫ y, 2 * max (-1 * (y - γ * r)) 0 * G (r, y))) ≤
      (∫ y, (max (1 * (y - γ * r)) 0) ^ 2 * G (r, y)) +
        (∫ y, (max (-1 * (y - γ * r)) 0) ^ 2 * G (r, y)) + e ^ 2 * secMoment G 0 r := by
  have iEp := (hG.integrable_maxLin 1 (γ * r) r).const_mul e
  have iEm := (hG.integrable_maxLin (-1) (γ * r) r).const_mul e
  have iHp := hG.integrable_maxSq' 1 (γ * r) r
  have iHm := hG.integrable_maxSq' (-1) (γ * r) r
  have ip := (hG.integrable_pow_mul 0 r).const_mul (e ^ 2)
  have iE : Integrable (fun y => e * (2 * max (1 * (y - γ * r)) 0 * G (r, y)) +
      e * (2 * max (-1 * (y - γ * r)) 0 * G (r, y))) := iEp.add iEm
  have iH : Integrable (fun y => (max (1 * (y - γ * r)) 0) ^ 2 * G (r, y) +
      (max (-1 * (y - γ * r)) 0) ^ 2 * G (r, y)) := iHp.add iHm
  have iHH : Integrable (fun y => (max (1 * (y - γ * r)) 0) ^ 2 * G (r, y) +
      (max (-1 * (y - γ * r)) 0) ^ 2 * G (r, y) + e ^ 2 * (y ^ 0 * G (r, y))) := iH.add ip
  have hpt : ∀ y, e * (2 * max (1 * (y - γ * r)) 0 * G (r, y)) +
      e * (2 * max (-1 * (y - γ * r)) 0 * G (r, y)) ≤
      (max (1 * (y - γ * r)) 0) ^ 2 * G (r, y) + (max (-1 * (y - γ * r)) 0) ^ 2 * G (r, y) +
        e ^ 2 * (y ^ 0 * G (r, y)) := by
    intro y
    have hg := (hG.pos (r, y)).le
    rcases le_total (y - γ * r) 0 with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (-1 * (y - γ * r) - e)) hg]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (1 * (y - γ * r) - e)) hg]
  have := integral_mono iE iHH hpt
  rw [integral_add iEp iEm, integral_add iH ip, integral_add iHp iHm,
    integral_const_mul, integral_const_mul, integral_const_mul] at this
  rw [mul_add]
  exact this

end IsNiceDensity

end BNT
