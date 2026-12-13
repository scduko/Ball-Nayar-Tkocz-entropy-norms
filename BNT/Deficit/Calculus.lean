/-
# Convexity of `N_q - g` from a lower bound on the second derivative

`N_q(t)'' = N_q(t) · secondVar1 / I(t)²` for `q ≠ 1` (with `I = ∫ P_t^q`) and
`N_1(t)'' = N_1(t) · secondVar1`. If this dominates `g''`, then `N_q - g` is convex.
-/
import BNT.EntropyCalculus

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace DefLoc

/-- If `I > 0` is twice differentiable and `g'' ≤ I^e · e (I I'' + q/(1-q) I'²) / I²` with
`e = (1-q)⁻¹`, then `I ^ e - g` is convex. -/
lemma convexOn_rpow_sub_of_hasDerivAt {I I' I'' g g' g'' : ℝ → ℝ} {q : ℝ} (hq : q ≠ 1)
    (hI : ∀ t, HasDerivAt I (I' t) t) (hI' : ∀ t, HasDerivAt I' (I'' t) t)
    (hpos : ∀ t, 0 < I t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hsv : ∀ t, g'' t ≤
      I t ^ (1 - q)⁻¹ * ((1 - q)⁻¹ * (I t * I'' t + q / (1 - q) * I' t ^ 2)) / I t ^ 2) :
    ConvexOn ℝ univ (fun t => I t ^ (1 - q)⁻¹ - g t) := by
  set e := (1 - q)⁻¹ with he
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have he1 : e - 1 = q / (1 - q) := by rw [he]; field_simp; ring
  refine convexOn_univ_of_hasDerivAt2 (f' := fun t => e * I t ^ (e - 1) * I' t - g' t)
    (f'' := fun t =>
      e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t) - g'' t)
    (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · convert ((hI t).rpow_const (p := e) (Or.inl (hpos t).ne')).sub (hg t) using 1
    ring
  · convert ((((hI t).rpow_const (p := e - 1) (Or.inl (hpos t).ne')).const_mul e).mul
      (hI' t)).sub (hg' t) using 1
    ring
  · have hIt := (hpos t).ne'
    have h1 : I t ^ (e - 1) = I t ^ (e - 1 - 1) * I t := by
      rw [← Real.rpow_add_one hIt, sub_add_cancel]
    have h2 : I t ^ e = I t ^ (e - 1 - 1) * I t ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (hpos t)]
      congr 1
      push_cast
      ring
    have key : e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t) =
        I t ^ e * (e * (I t * I'' t + q / (1 - q) * I' t ^ 2)) / I t ^ 2 := by
      rw [h2, h1]
      generalize I t ^ (e - 1 - 1) = X
      rw [he1]
      field_simp
      ring
    show 0 ≤ e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t) - g'' t
    rw [key]
    linarith [hsv t]

/-- If `H` is twice differentiable and `g'' ≤ e^H (H'' + H'²)`, then `exp H - g` is convex. -/
lemma convexOn_exp_sub_of_hasDerivAt {H H' H'' g g' g'' : ℝ → ℝ}
    (hH : ∀ t, HasDerivAt H (H' t) t) (hH' : ∀ t, HasDerivAt H' (H'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hsv : ∀ t, g'' t ≤ Real.exp (H t) * (H'' t + H' t ^ 2)) :
    ConvexOn ℝ univ (fun t => Real.exp (H t) - g t) := by
  refine convexOn_univ_of_hasDerivAt2 (f' := fun t => Real.exp (H t) * H' t - g' t)
    (f'' := fun t => Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t - g'' t)
    (fun t => (hH t).exp.sub (hg t)) (fun t => (((hH t).exp).mul (hH' t)).sub (hg' t))
    fun t => ?_
  have h := hsv t
  have e : Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t =
      Real.exp (H t) * (H'' t + H' t ^ 2) := by ring
  show 0 ≤ Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t - g'' t
  rw [e]
  linarith

end DefLoc

theorem GoodFamily.convexOn_entropyPow_sub {P P' P'' : ℝ → ℝ → ℝ} (h : GoodFamily P P' P'')
    {q : ℝ} (hq : 0 < q) {g g' g'' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hsv : ∀ t, g'' t ≤ entropyPow q (P t) * secondVar1 q (P t) (P' t) (P'' t) /
      (if q = 1 then 1 else (∫ z, P t z ^ q) ^ 2)) :
    ConvexOn ℝ univ (fun t => entropyPow q (P t) - g t) := by
  have hcP : ∀ t, Continuous (P t) := fun t => (h.cont t).1
  have hcP' : ∀ t, Continuous (P' t) := fun t => (h.cont t).2.1
  have hcP'' : ∀ t, Continuous (P'' t) := fun t => (h.cont t).2.2
  have hne : ∀ t z, P t z ≠ 0 := fun t z => (h.pos t z).ne'
  by_cases hq1 : q = 1
  · subst hq1
    have hW : PolyGaussDom P :=
      (h.polyGaussDom_rpow one_pos).congr fun t z => Real.rpow_one (P t z)
    have hF₀ : PolyGaussDom (fun t z => Real.negMulLog (P t z)) :=
      (h.polyBdd_log.neg.polyGaussDom_mul hW).congr fun t z => by rw [Real.negMulLog]; ring
    have hF₁ : PolyGaussDom (fun t z => -((1 + Real.log (P t z)) * P' t z)) :=
      ((((PolyBdd.const 1).add h.polyBdd_log).mul h.polyBdd_ratio₁).neg.polyGaussDom_mul
        hW).congr fun t z => by have := hne t z; field_simp
    have hF₂ : PolyGaussDom
        (fun t z => -(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) :=
      (((h.polyBdd_ratio₁.mul h.polyBdd_ratio₁).add (((PolyBdd.const 1).add
        h.polyBdd_log).mul h.polyBdd_ratio₂)).neg.polyGaussDom_mul hW).congr fun t z => by
          have := hne t z; field_simp
    have hc₀ : ∀ t, Continuous (fun z => Real.negMulLog (P t z)) := fun t =>
      Real.continuous_negMulLog.comp (hcP t)
    have hc₁ : ∀ t, Continuous (fun z => -((1 + Real.log (P t z)) * P' t z)) := fun t =>
      ((continuous_const.add ((hcP t).log (hne t))).mul (hcP' t)).neg
    have hc₂ : ∀ t, Continuous
        (fun z => -(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) := fun t =>
      ((((hcP' t).pow 2).div (hcP t) (hne t)).add
        ((continuous_const.add ((hcP t).log (hne t))).mul (hcP'' t))).neg
    have hd₀ : ∀ t z, HasDerivAt (fun s => Real.negMulLog (P s z))
        (-((1 + Real.log (P t z)) * P' t z)) t := fun t z => by
      refine ((Real.hasDerivAt_negMulLog (hne t z)).comp t (h.hasDerivAt₁ t z)).congr_deriv ?_
      ring
    have hd₁ : ∀ t z, HasDerivAt (fun s => -((1 + Real.log (P s z)) * P' s z))
        (-(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) t := fun t z => by
      convert ((((h.hasDerivAt₁ t z).log (hne t z)).const_add 1).mul (h.hasDerivAt₂ t z)).neg
        using 1
      ring
    have hfun : (fun t => entropyPow 1 (P t) - g t) =
        fun t => Real.exp (∫ z, Real.negMulLog (P t z)) - g t :=
      funext fun t => by rw [entropyPow, ite_eq_left rfl]
    rw [hfun]
    refine DefLoc.convexOn_exp_sub_of_hasDerivAt
      (hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀)
      (hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁) hg hg' fun t => ?_
    have := hsv t
    rw [entropyPow, secondVar1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, div_one] at this
    simpa only [integral_neg] using this
  · have hcr : ∀ (r : ℝ) t, Continuous (fun z => P t z ^ r) := fun r t =>
      (hcP t).rpow_const fun z => Or.inl (hne t z)
    have hF₀ : PolyGaussDom (fun t z => P t z ^ q) := h.polyGaussDom_rpow hq
    have hF₁ : PolyGaussDom (fun t z => q * P t z ^ (q - 1) * P' t z) :=
      (((PolyBdd.const q).mul h.polyBdd_ratio₁).polyGaussDom_mul hF₀).congr fun t z => by
        rw [Real.rpow_sub_one (hne t z)]
        ring
    have hF₂ : PolyGaussDom (fun t z =>
        q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) :=
      ((((PolyBdd.const (q * (q - 1))).mul (h.polyBdd_ratio₁.mul h.polyBdd_ratio₁)).add
        ((PolyBdd.const q).mul h.polyBdd_ratio₂)).polyGaussDom_mul hF₀).congr fun t z => by
          rw [Real.rpow_sub (h.pos t z) q 2, Real.rpow_sub_one (hne t z), Real.rpow_two]
          ring
    have hc₀ : ∀ t, Continuous (fun z => P t z ^ q) := hcr q
    have hc₁ : ∀ t, Continuous (fun z => q * P t z ^ (q - 1) * P' t z) := fun t =>
      (continuous_const.mul (hcr _ t)).mul (hcP' t)
    have hc₂ : ∀ t, Continuous (fun z =>
        q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) := fun t =>
      ((continuous_const.mul (hcr _ t)).mul ((hcP' t).pow 2)).add
        ((continuous_const.mul (hcr _ t)).mul (hcP'' t))
    have hd₀ : ∀ t z, HasDerivAt (fun s => P s z ^ q) (q * P t z ^ (q - 1) * P' t z) t :=
      fun t z => by
        convert (h.hasDerivAt₁ t z).rpow_const (p := q) (Or.inl (hne t z)) using 1
        ring
    have hd₁ : ∀ t z, HasDerivAt (fun s => q * P s z ^ (q - 1) * P' s z)
        (q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) t :=
      fun t z => by
        convert (((h.hasDerivAt₁ t z).rpow_const (p := q - 1) (Or.inl (hne t z))).const_mul
          q).mul (h.hasDerivAt₂ t z) using 1
        rw [show q - 1 - 1 = q - 2 by ring]
        ring
    have hpos : ∀ t, 0 < ∫ z, P t z ^ q := fun t => by
      have hnn : ∀ z, 0 ≤ P t z ^ q := fun z => (Real.rpow_pos_of_pos (h.pos t z) q).le
      rw [integral_pos_iff_support_of_nonneg hnn (hF₀.integrable hc₀ t)]
      have : Function.support (fun z => P t z ^ q) = univ :=
        Function.support_eq_univ fun z => (Real.rpow_pos_of_pos (h.pos t z) q).ne'
      rw [this, Real.volume_univ]
      exact ENNReal.zero_lt_top
    have hfun : (fun t => entropyPow q (P t) - g t) =
        fun t => (∫ z, P t z ^ q) ^ (1 - q)⁻¹ - g t :=
      funext fun t => by rw [entropyPow, ite_eq_right hq1]
    rw [hfun]
    refine DefLoc.convexOn_rpow_sub_of_hasDerivAt (I := fun t => ∫ z, P t z ^ q) hq1
      (hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀)
      (hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁) hpos hg hg' fun t => ?_
    have := hsv t
    rw [entropyPow, secondVar1, ite_eq_right hq1, ite_eq_right hq1, ite_eq_right hq1] at this
    exact this

end BNT
