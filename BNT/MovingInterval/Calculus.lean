/-
# Section 4.3, calculus part

For differentiable `Q₀ > 0` (even), `Q₁` (odd), `Q₂` (even) and `r > 0`, put
`W_k(t) = ∫_{t-r}^{t+r} Q_k`. If `𝓜 = W₂ - W₁²/W₀` is maximal at `t = 0`, then
`𝓜''(0) = 2 Q₂'(r) - 4 Q₁(r)² / ∫₀ʳ Q₀ ≤ 0`.
-/
import BNT.Defs

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- `t ↦ ∫_{t-r}^{t+r} Q` has derivative `Q(t+r) - Q(t-r)`. -/
lemma hasDerivAt_integral_window {Q : ℝ → ℝ} (hQ : Continuous Q) (r t : ℝ) :
    HasDerivAt (fun t => ∫ z in (t - r)..(t + r), Q z) (Q (t + r) - Q (t - r)) t := by
  have hΦ : ∀ x, HasDerivAt (fun u => ∫ z in (0 : ℝ)..u, Q z) (Q x) x :=
    fun x => (hQ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have e : (fun t => ∫ z in (t - r)..(t + r), Q z) =
      fun t => (∫ z in (0 : ℝ)..(t + r), Q z) - ∫ z in (0 : ℝ)..(t - r), Q z :=
    funext fun t => (intervalIntegral.integral_interval_sub_left (hQ.intervalIntegrable _ _)
      (hQ.intervalIntegrable _ _)).symm
  rw [e]
  exact ((hΦ (t + r)).comp_add_const t r).sub ((hΦ (t - r)).comp_sub_const t r)

/-- `t ↦ Q(t+r) - Q(t-r)` has derivative `Q'(t+r) - Q'(t-r)`. -/
lemma hasDerivAt_window_diff {Q : ℝ → ℝ} (hQ : Differentiable ℝ Q) (r t : ℝ) :
    HasDerivAt (fun t => Q (t + r) - Q (t - r)) (deriv Q (t + r) - deriv Q (t - r)) t :=
  ((hQ (t + r)).hasDerivAt.comp_add_const t r).sub ((hQ (t - r)).hasDerivAt.comp_sub_const t r)

/-- Second derivative test at a global maximum: if `f' = D` everywhere, `f` is maximal at `0`
and `D'(0) = d`, then `d ≤ 0`. -/
lemma le_zero_of_isMax_of_hasDerivAt {f D : ℝ → ℝ} {d : ℝ} (hf : ∀ t, HasDerivAt f (D t) t)
    (hD : HasDerivAt D d 0) (hmax : ∀ t, f t ≤ f 0) : d ≤ 0 := by
  by_contra hd
  push Not at hd
  have hderiv : deriv f = D := funext fun t => (hf t).deriv
  have hloc : IsLocalMax f 0 := Filter.Eventually.of_forall hmax
  have hD0 : D 0 = 0 := hloc.hasDerivAt_eq_zero (hf 0)
  have hmin : IsLocalMin f 0 := by
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ (hf 0).continuousAt
    · rw [hderiv, hD.deriv]; exact hd
    · rw [hderiv, hD0]
  -- `f` is constant near `0`, hence `D = 0` near `0`
  have hconst : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmin] with t ht
    exact le_antisymm (hmax t) ht
  have hDev : D =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have h := hconst.deriv
    rw [hderiv] at h
    filter_upwards [h] with t ht
    rw [ht, deriv_const]
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) d 0 := hD.congr_of_eventuallyEq hDev.symm
  have := h0.unique (hasDerivAt_const 0 0)
  linarith

/-- **Calculus of Section 4.3.** -/
lemma window_second_deriv {Q₀ Q₁ Q₂ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h₀ : Differentiable ℝ Q₀) (h₁ : Differentiable ℝ Q₁) (h₂ : Differentiable ℝ Q₂)
    (hpos : ∀ z, 0 < Q₀ z) (he₀ : ∀ z, Q₀ (-z) = Q₀ z) (ho₁ : ∀ z, Q₁ (-z) = -Q₁ z)
    (he₂ : ∀ z, Q₂ (-z) = Q₂ z)
    (hmax : ∀ t, (∫ z in (t - r)..(t + r), Q₂ z) -
        (∫ z in (t - r)..(t + r), Q₁ z) ^ 2 / (∫ z in (t - r)..(t + r), Q₀ z) ≤
      (∫ z in (0 - r)..(0 + r), Q₂ z) -
        (∫ z in (0 - r)..(0 + r), Q₁ z) ^ 2 / (∫ z in (0 - r)..(0 + r), Q₀ z)) :
    deriv Q₂ r ≤ 2 * Q₁ r ^ 2 / ∫ s in (0 : ℝ)..r, Q₀ s := by
  obtain ⟨W₀, hW₀⟩ : ∃ W : ℝ → ℝ, W = fun t => ∫ z in (t - r)..(t + r), Q₀ z := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W : ℝ → ℝ, W = fun t => ∫ z in (t - r)..(t + r), Q₁ z := ⟨_, rfl⟩
  obtain ⟨W₂, hW₂⟩ : ∃ W : ℝ → ℝ, W = fun t => ∫ z in (t - r)..(t + r), Q₂ z := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V : ℝ → ℝ, V = fun t => Q₀ (t + r) - Q₀ (t - r) := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ V : ℝ → ℝ, V = fun t => Q₁ (t + r) - Q₁ (t - r) := ⟨_, rfl⟩
  obtain ⟨V₂, hV₂⟩ : ∃ V : ℝ → ℝ, V = fun t => Q₂ (t + r) - Q₂ (t - r) := ⟨_, rfl⟩
  have hdW₀ : ∀ t, HasDerivAt W₀ (V₀ t) t := fun t => by
    rw [hW₀, hV₀]; exact hasDerivAt_integral_window h₀.continuous r t
  have hdW₁ : ∀ t, HasDerivAt W₁ (V₁ t) t := fun t => by
    rw [hW₁, hV₁]; exact hasDerivAt_integral_window h₁.continuous r t
  have hdW₂ : ∀ t, HasDerivAt W₂ (V₂ t) t := fun t => by
    rw [hW₂, hV₂]; exact hasDerivAt_integral_window h₂.continuous r t
  have hdV₀ := hasDerivAt_window_diff h₀ r 0
  have hdV₁ := hasDerivAt_window_diff h₁ r 0
  have hdV₂ := hasDerivAt_window_diff h₂ r 0
  rw [← hV₀] at hdV₀
  rw [← hV₁] at hdV₁
  rw [← hV₂] at hdV₂
  have hW₀pos : ∀ t, 0 < W₀ t := fun t => by
    rw [hW₀]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (h₀.continuous.intervalIntegrable _ _)
      (fun x _ => hpos x) (by linarith)
  -- values at `0`
  have hW₁0 : W₁ 0 = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -r) (b := r) Q₁
    simp only [ho₁, intervalIntegral.integral_neg, neg_neg] at h
    rw [hW₁]
    simp only [zero_sub, zero_add]
    linarith
  have hW₀0 : W₀ 0 = 2 * ∫ s in (0 : ℝ)..r, Q₀ s := by
    have h := intervalIntegral.integral_comp_neg (a := -r) (b := 0) Q₀
    simp only [he₀, neg_neg, neg_zero] at h
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (h₀.continuous.intervalIntegrable (μ := volume) (-r) 0)
      (h₀.continuous.intervalIntegrable (μ := volume) 0 r)
    rw [hW₀]
    simp only [zero_sub, zero_add]
    rw [← hadd, h]
    ring
  have hV₁0 : V₁ 0 = 2 * Q₁ r := by
    rw [hV₁]
    simp only [zero_sub, zero_add, ho₁]
    ring
  have hodd : deriv Q₂ (-r) = -deriv Q₂ r := by
    have h := deriv_comp_neg (f := Q₂) (x := r)
    simp only [he₂] at h
    linarith
  have hU₂0 : deriv Q₂ (0 + r) - deriv Q₂ (0 - r) = 2 * deriv Q₂ r := by
    simp only [zero_sub, zero_add, hodd]
    ring
  -- the derivative of `𝓜 = W₂ - W₁² / W₀`
  have hM : ∀ t, HasDerivAt (fun t => W₂ t - W₁ t ^ 2 / W₀ t)
      (V₂ t - (2 * W₁ t * V₁ t * W₀ t - W₁ t ^ 2 * V₀ t) / W₀ t ^ 2) t := by
    intro t
    have := (hdW₂ t).sub (((hdW₁ t).pow 2).div (hdW₀ t) (hW₀pos t).ne')
    convert this using 1
    norm_num
  -- the second derivative at `0`
  have hD : HasDerivAt (fun t => V₂ t - (2 * W₁ t * V₁ t * W₀ t - W₁ t ^ 2 * V₀ t) / W₀ t ^ 2)
      ((deriv Q₂ (0 + r) - deriv Q₂ (0 - r)) - 2 * V₁ 0 ^ 2 / W₀ 0) 0 := by
    have := hdV₂.sub (((((hdW₁ 0).const_mul 2).mul hdV₁).mul (hdW₀ 0)).sub
      (((hdW₁ 0).pow 2).mul hdV₀) |>.div ((hdW₀ 0).pow 2) (pow_ne_zero 2 (hW₀pos 0).ne'))
    convert this using 1
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hW₁0]
    have hw := (hW₀pos 0).ne'
    generalize W₀ 0 = w at hw ⊢
    field_simp
    ring
  have key := le_zero_of_isMax_of_hasDerivAt hM hD (fun t => by
    have h := hmax t
    rw [hW₀, hW₁, hW₂]
    exact h)
  rw [hU₂0, hV₁0, hW₀0] at key
  have hμ : 0 < ∫ s in (0 : ℝ)..r, Q₀ s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (h₀.continuous.intervalIntegrable _ _)
      (fun x _ => hpos x) hr
  generalize ∫ s in (0 : ℝ)..r, Q₀ s = μ at *
  generalize deriv Q₂ r = S at *
  generalize Q₁ r = q at *
  have e : 2 * (2 * q) ^ 2 / (2 * μ) = 2 * (2 * q ^ 2 / μ) := by
    field_simp
  rw [e] at key
  linarith

end BNT
