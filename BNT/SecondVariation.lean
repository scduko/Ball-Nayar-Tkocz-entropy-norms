/-
# Lemma 2.1 in the paper's form

For a regularized pair `(Z, Y)` with density `F`, write `p`, `P₁`, `P₂` for the mass, first moment
and second moment of the section at `z`, `m = P₁/p` for the conditional mean,
`M = P₂ - P₁²/p` for the unnormalized centered second moment, `a = -p'/p`, `B = -M'/p`, and
`w = p^q / ∫ p^q`. Lemma 2.1 is the identity (2.1),

`N_q''(0) / (q N_q(0)) = E_w[a B] - Var_w(m')`,

for the second derivative at `t = 0` of `N_q(t) = N_q(Z + tY)`. Applied to the sheared pair
`(Z + tY, Y)` it gives the second derivative at every `t`.

The differentiation is done in `GoodFamily.exists_hasDerivAt_entropyPow`: along a good family
`N_q'' = N_q · secondVar1 / (∫ p^q)²` (for `q = 1` the factor `(∫ p^q)² = 1` is absent), and
`secondVar1 = q · varGap` by `secondVar1_eq`.
-/
import BNT.RegularConvexity
import BNT.Deficit.Regular

open MeasureTheory Real Set

namespace BNT

/-- The right side of (2.1), `E_w[a B] - Var_w(m')`, for the section moments `p`, `P₁`, `P₂`
of a planar density, with `w = p^q / ∫ p^q`. -/
noncomputable def variationForm (q : ℝ) (p P₁ P₂ : ℝ → ℝ) : ℝ :=
  (∫ z, p z ^ q / (∫ x, p x ^ q) * (logSlope p z * momSlope p P₁ P₂ z)) -
    ((∫ z, p z ^ q / (∫ x, p x ^ q) * deriv (condMean p P₁) z ^ 2) -
      (∫ z, p z ^ q / (∫ x, p x ^ q) * deriv (condMean p P₁) z) ^ 2)

/-- `variationForm` is `varGap` divided by `(∫ p^q)²`. -/
theorem variationForm_eq_varGap (q : ℝ) (p P₁ P₂ : ℝ → ℝ) :
    variationForm q p P₁ P₂ = varGap q p P₁ P₂ / (∫ z, p z ^ q) ^ 2 := by
  unfold variationForm varGap
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, p x ^ q := ⟨_, rfl⟩
  rw [← hI]
  have h : ∀ X : ℝ → ℝ, ∫ z, p z ^ q / I * X z = (∫ z, p z ^ q * X z) / I := by
    intro X
    rw [← integral_div]
    congr 1
    funext z
    ring
  rw [h fun z => logSlope p z * momSlope p P₁ P₂ z, h fun z => deriv (condMean p P₁) z ^ 2,
    h fun z => deriv (condMean p P₁) z]
  by_cases hI0 : I = 0
  · simp [hI0]
  · field_simp
    ring

/-- Along a good family, `t ↦ N_q(P t)` is twice differentiable, with second derivative
`N_q · secondVar1 / I²`, where `I = ∫ P^q` (the factor `I²` is absent at `q = 1`). -/
theorem GoodFamily.exists_hasDerivAt_entropyPow {P P' P'' : ℝ → ℝ → ℝ} (h : GoodFamily P P' P'')
    {q : ℝ} (hq : 0 < q) :
    ∃ N' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => entropyPow q (P t)) (N' t) t) ∧
      ∀ t, HasDerivAt N' (entropyPow q (P t) * secondVar1 q (P t) (P' t) (P'' t) /
        (if q = 1 then 1 else (∫ z, P t z ^ q) ^ 2)) t := by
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
    obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun t => ∫ z, Real.negMulLog (P t z) := ⟨_, rfl⟩
    obtain ⟨H1, hH1def⟩ : ∃ H1 : ℝ → ℝ,
      H1 = fun t => ∫ z, -((1 + Real.log (P t z)) * P' t z) := ⟨_, rfl⟩
    obtain ⟨H2, hH2def⟩ : ∃ H2 : ℝ → ℝ,
      H2 = fun t => ∫ z, -(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z) := ⟨_, rfl⟩
    have hH : ∀ t, HasDerivAt H (H1 t) t := by
      subst hHdef hH1def
      exact hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀
    have hH' : ∀ t, HasDerivAt H1 (H2 t) t := by
      subst hH1def hH2def
      exact hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁
    have hN : ∀ t, entropyPow 1 (P t) = Real.exp (H t) := fun t => by
      rw [entropyPow, ite_eq_left rfl, hHdef]
    have hsv : ∀ t, secondVar1 1 (P t) (P' t) (P'' t) = H2 t + H1 t ^ 2 := fun t => by
      rw [secondVar1, ite_eq_left rfl, hH1def, hH2def]
      simp only [integral_neg]
    refine ⟨fun t => Real.exp (H t) * H1 t, fun t => ?_, fun t => ?_⟩
    · rw [funext hN]
      exact (hH t).exp
    · convert ((hH t).exp).mul (hH' t) using 1
      rw [hN, hsv, ite_eq_left rfl]
      ring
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
    obtain ⟨I, hIdef⟩ : ∃ I : ℝ → ℝ, I = fun t => ∫ z, P t z ^ q := ⟨_, rfl⟩
    obtain ⟨I1, hI1def⟩ : ∃ I1 : ℝ → ℝ,
      I1 = fun t => ∫ z, q * P t z ^ (q - 1) * P' t z := ⟨_, rfl⟩
    obtain ⟨I2, hI2def⟩ : ∃ I2 : ℝ → ℝ, I2 = fun t => ∫ z,
      (q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) := ⟨_, rfl⟩
    have hpos : ∀ t, 0 < I t := fun t => by
      rw [hIdef]
      have hnn : ∀ z, 0 ≤ P t z ^ q := fun z => (Real.rpow_pos_of_pos (h.pos t z) q).le
      change 0 < ∫ z, P t z ^ q
      rw [integral_pos_iff_support_of_nonneg hnn (hF₀.integrable hc₀ t)]
      have : Function.support (fun z => P t z ^ q) = univ :=
        Function.support_eq_univ fun z => (Real.rpow_pos_of_pos (h.pos t z) q).ne'
      rw [this, Real.volume_univ]
      exact ENNReal.zero_lt_top
    have hI : ∀ t, HasDerivAt I (I1 t) t := by
      subst hIdef hI1def
      exact hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀
    have hI' : ∀ t, HasDerivAt I1 (I2 t) t := by
      subst hI1def hI2def
      exact hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = (1 - q)⁻¹ := ⟨_, rfl⟩
    have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have he1 : e - 1 = q / (1 - q) := by rw [he]; field_simp; ring
    have hN : ∀ t, entropyPow q (P t) = I t ^ e := fun t => by
      rw [entropyPow, ite_eq_right hq1, hIdef, he]
    have hsv : ∀ t, secondVar1 q (P t) (P' t) (P'' t) =
        e * (I t * I2 t + q / (1 - q) * I1 t ^ 2) := fun t => by
      rw [secondVar1, ite_eq_right hq1, hIdef, hI1def, hI2def, he]
    have hIq : ∀ t, ∫ z, P t z ^ q = I t := fun t => by rw [hIdef]
    refine ⟨fun t => e * I t ^ (e - 1) * I1 t, fun t => ?_, fun t => ?_⟩
    · rw [funext hN]
      convert (hI t).rpow_const (p := e) (Or.inl (hpos t).ne') using 1
      ring
    · convert (((hI t).rpow_const (p := e - 1) (Or.inl (hpos t).ne')).const_mul e).mul (hI' t)
        using 1
      rw [hN, hsv, ite_eq_right hq1, hIq]
      have hIt := (hpos t).ne'
      have h1 : I t ^ (e - 1) = I t ^ (e - 1 - 1) * I t := by
        rw [← Real.rpow_add_one hIt, sub_add_cancel]
      have h2 : I t ^ e = I t ^ (e - 1 - 1) * I t ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (hpos t)]
        congr 1
        push_cast
        ring
      rw [h2, h1]
      generalize I t ^ (e - 1 - 1) = X
      rw [he1]
      field_simp
      ring

/-- For a regularized pair, `t ↦ N_q(Z + tY)` is twice differentiable and its second derivative
at `t` is given by (2.1) for the sheared pair `(Z + tY, Y)`. -/
theorem IsRegular.exists_hasDerivAt_entropyPow_variationForm {F : ℝ × ℝ → ℝ} (hF : IsRegular F)
    {q : ℝ} (hq : 0 < q) :
    ∃ N' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => entropyPow q (lineDensity F t)) (N' t) t) ∧
      ∀ t, HasDerivAt N' (q * entropyPow q (lineDensity F t) *
        variationForm q (secMoment (shear t F) 0) (secMoment (shear t F) 1)
          (secMoment (shear t F) 2)) t := by
  obtain ⟨N', h1, h2⟩ := hF.goodFamily.exists_hasDerivAt_entropyPow hq
  refine ⟨N', h1, fun t => ?_⟩
  convert h2 t using 1
  have hS := hF.sectionData t
  have e : lineDensity F t = secMoment (shear t F) 0 :=
    funext fun z => (secMoment_shear F t z).symm
  have hp1 : ∫ z, secMoment (shear t F) 0 z = 1 := by
    rw [← e]; exact hF.isEvenLogConcaveDensity.integral_lineDensity t
  rw [variationForm_eq_varGap, e, secondVar1_eq hq hS hp1]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_left rfl]
    simp only [Real.rpow_one, hp1]
    ring
  · rw [ite_eq_right hq1]
    ring

/-- **Lemma 2.1**, (2.1): for a regularized pair,
`N_q''(0) = q N_q(0) (E_w[a B] - Var_w(m'))`. -/
theorem IsRegular.second_variation {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ} (hq : 0 < q) :
    iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0 =
      q * entropyPow q (lineDensity F 0) *
        variationForm q (secMoment F 0) (secMoment F 1) (secMoment F 2) := by
  obtain ⟨N', h1, h2⟩ := hF.exists_hasDerivAt_entropyPow_variationForm hq
  have hd : deriv (fun t => entropyPow q (lineDensity F t)) = N' :=
    funext fun s => (h1 s).deriv
  have e : shear 0 F = F := by funext x; simp [shear]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (h2 0).deriv, e]

/-- Lemma 2.1 at an arbitrary parameter `t`, for the sheared pair `(Z + tY, Y)`. -/
theorem IsRegular.second_variation_shear {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ} (hq : 0 < q)
    (t : ℝ) :
    iteratedDeriv 2 (fun s => entropyPow q (lineDensity F s)) t =
      q * entropyPow q (lineDensity F t) *
        variationForm q (secMoment (shear t F) 0) (secMoment (shear t F) 1)
          (secMoment (shear t F) 2) := by
  obtain ⟨N', h1, h2⟩ := hF.exists_hasDerivAt_entropyPow_variationForm hq
  have hd : deriv (fun s => entropyPow q (lineDensity F s)) = N' :=
    funext fun s => (h1 s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, (h2 t).deriv]

/-- For a regularized pair `t ↦ N_q(Z + tY)` is twice differentiable. -/
theorem IsRegular.exists_hasDerivAt_entropyPow {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ}
    (hq : 0 < q) :
    ∃ N' N'' : ℝ → ℝ, ∀ t,
      HasDerivAt (fun t => entropyPow q (lineDensity F t)) (N' t) t ∧ HasDerivAt N' (N'' t) t := by
  obtain ⟨N', h1, h2⟩ := hF.exists_hasDerivAt_entropyPow_variationForm hq
  exact ⟨N', _, fun t => ⟨h1 t, h2 t⟩⟩

end BNT
