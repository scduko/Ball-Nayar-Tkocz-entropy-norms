/-
# Comparison with the square: crossing arguments for concave functions

Inequalities for a concave function `ζ` on `[0, 1]` with `0 ≤ ζ` and `∫₀¹ ζ = 1` (the superlevel
length of a normalized half-chord function), with the weight `W(u) = q u^{q-1}`, `0 < q < 1`:

* `∫₀¹ W ζ ≤ 2/(1+q)` (`integral_weight_le`): `W - 2/(1+q)` changes sign once, from `+` to `-`,
  and is orthogonal to `1 - u`.
* if `∫₀¹ W ζ = 1 + λ_q t` with `0 ≤ t ≤ 1` then `∫₀¹ ζ³ ≥ 1 + t²`
  (`one_add_sq_le_integral_cube`). After the tangent inequality for `s ↦ s³` at
  `ζ_□(u) = 1 + t (1 - 2u)` this reduces to `∫₀¹ g ζ ≥ 0`, where
  `g = 3 ζ_□² - (3 + t²) - (2t/λ_q)(W - 1)` has vanishing integral and first moment and the sign
  pattern `-, +, -` on `(0, 1)`; comparing `ζ` with its chord through the two sign changes
  gives the claim (`integral_mul_concave_nonneg`).
-/
import BNT.Planar.SquareComparison.Superlevel

open MeasureTheory Real Set

namespace BNT

namespace SquareComparison

/-! ### Concave functions and chords -/

theorem concaveOn_three_point {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {x y z : ℝ}
    (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  have hxz : 0 < z - x := by linarith
  have h : ((z - y) / (z - x)) • f x + ((y - x) / (z - x)) • f z ≤
      f (((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z) :=
    hf.2 hx hz (div_nonneg (by linarith) hxz.le) (div_nonneg (by linarith) hxz.le)
      (by field_simp; ring)
  have e : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hxz.le
  have e' : (z - x) * ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) =
      (z - y) * f x + (y - x) * f z := by
    field_simp
  linarith

/-- A concave function lies above its chord between the endpoints of the chord, and below it
outside. -/
theorem chord_cmp {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a < b) {u : ℝ} (hu : u ∈ s) :
    (u ≤ a → f u ≤ f a + (f b - f a) / (b - a) * (u - a)) ∧
    (a ≤ u → u ≤ b → f a + (f b - f a) / (b - a) * (u - a) ≤ f u) ∧
    (b ≤ u → f u ≤ f a + (f b - f a) / (b - a) * (u - a)) := by
  have hba : 0 < b - a := by linarith
  have key : (b - a) * (f a + (f b - f a) / (b - a) * (u - a)) =
      (b - u) * f a + (u - a) * f b := by
    field_simp
    ring
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · refine le_of_mul_le_mul_left ?_ hba
    rw [key]
    rcases h.eq_or_lt with rfl | h
    · nlinarith
    · have := concaveOn_three_point hf hu hb h hab
      nlinarith
  · refine le_of_mul_le_mul_left ?_ hba
    rw [key]
    rcases h1.eq_or_lt with rfl | h1
    · nlinarith
    · rcases h2.eq_or_lt with rfl | h2
      · nlinarith
      · have := concaveOn_three_point hf ha hb h1 h2
        nlinarith
  · refine le_of_mul_le_mul_left ?_ hba
    rw [key]
    rcases h.eq_or_lt with rfl | h
    · nlinarith
    · have := concaveOn_three_point hf ha hu hab h
      nlinarith

/-! ### Integrals on `[0, 1]` -/

theorem intervalIntegrable_mul_bdd {f b : ℝ → ℝ} {a c M : ℝ}
    (hf : IntervalIntegrable f volume a c) (hb : Measurable b) (hM : ∀ x, |b x| ≤ M) :
    IntervalIntegrable (fun x => f x * b x) volume a c :=
  ⟨hf.1.mul_bdd hb.aestronglyMeasurable (Filter.Eventually.of_forall hM),
    hf.2.mul_bdd hb.aestronglyMeasurable (Filter.Eventually.of_forall hM)⟩

theorem intervalIntegrable_of_measurable_bdd {b : ℝ → ℝ} {a c M : ℝ} (hb : Measurable b)
    (hM : ∀ x, |b x| ≤ M) : IntervalIntegrable b volume a c := by
  have h := intervalIntegrable_mul_bdd
    (intervalIntegrable_const (μ := volume) (a := a) (b := c) (c := (1 : ℝ))) hb hM
  simpa using h

theorem rpow_sub_one_intervalIntegrable {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun u : ℝ => u ^ (q - 1)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem rpow_intervalIntegrable {q : ℝ} (hq : 0 < q) :
    IntervalIntegrable (fun u : ℝ => u ^ q) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem mul_rpow_sub_one {u : ℝ} (hu : 0 < u) (q : ℝ) : u * u ^ (q - 1) = u ^ q := by
  rw [Real.rpow_sub_one hu.ne']
  field_simp

/-- The integrands that occur: a cubic polynomial plus a combination of `u^{q-1}` and `u^q`. -/
noncomputable def normalForm (q c₀ c₁ c₂ c₃ d₀ d₁ u : ℝ) : ℝ :=
  c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + d₀ * u ^ (q - 1) + d₁ * u ^ q

theorem normalForm_intervalIntegrable {q : ℝ} (hq : 0 < q) (c₀ c₁ c₂ c₃ d₀ d₁ : ℝ) :
    IntervalIntegrable (normalForm q c₀ c₁ c₂ c₃ d₀ d₁) volume 0 1 := by
  have hp : IntervalIntegrable (fun u : ℝ => c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ => c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3).intervalIntegrable
      0 1
  exact (hp.add ((rpow_sub_one_intervalIntegrable hq).const_mul d₀)).add
    ((rpow_intervalIntegrable hq).const_mul d₁)

theorem integral_normalForm {q : ℝ} (hq : 0 < q) (c₀ c₁ c₂ c₃ d₀ d₁ : ℝ) :
    ∫ u in (0 : ℝ)..1, normalForm q c₀ c₁ c₂ c₃ d₀ d₁ u =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + d₀ / q + d₁ / (q + 1) := by
  have hp : IntervalIntegrable (fun u : ℝ => c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ => c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3).intervalIntegrable
      0 1
  have e1 : ∫ u in (0 : ℝ)..1, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 := by
    have h : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun u : ℝ => c₀ * u + c₁ * u ^ 2 / 2 + c₂ * u ^ 3 / 3 + c₃ * u ^ 4 / 4)
        (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) u := by
      intro u _
      have := ((((hasDerivAt_id u).const_mul c₀).add
        (((hasDerivAt_pow 2 u).const_mul c₁).div_const 2)).add
        (((hasDerivAt_pow 3 u).const_mul c₂).div_const 3)).add
        (((hasDerivAt_pow 4 u).const_mul c₃).div_const 4)
      refine this.congr_deriv ?_
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h hp]
    ring
  have e2 : ∫ u in (0 : ℝ)..1, u ^ (q - 1) = 1 / q := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [hq.ne']
  have e3 : ∫ u in (0 : ℝ)..1, u ^ q = 1 / (q + 1) := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [(by linarith : q + 1 ≠ 0)]
  unfold normalForm
  rw [intervalIntegral.integral_add
      (hp.add ((rpow_sub_one_intervalIntegrable hq).const_mul d₀))
      ((rpow_intervalIntegrable hq).const_mul d₁),
    intervalIntegral.integral_add hp ((rpow_sub_one_intervalIntegrable hq).const_mul d₀),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e1, e2, e3]
  ring

/-! ### The upper bound for `∫ W ζ` -/

/-- `∫₀¹ q u^{q-1} ζ(u) du ≤ 2/(1+q)` for concave `ζ ≥ 0` on `[0, 1]` with `∫₀¹ ζ = 1`. -/
theorem integral_weight_le {ζ : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hζ : ConcaveOn ℝ (Icc 0 1) ζ) (hζ0 : ∀ u, 0 ≤ ζ u) {M : ℝ} (hζM : ∀ u, ζ u ≤ M)
    (hζm : Measurable ζ) (hint : ∫ u in (0 : ℝ)..1, ζ u = 1) :
    ∫ u in (0 : ℝ)..1, ζ u * (q * u ^ (q - 1)) ≤ 2 / (1 + q) := by
  have habs : ∀ u, |ζ u| ≤ M := fun u => abs_le.2 ⟨by linarith [hζ0 u, hζM u], hζM u⟩
  have hζi : IntervalIntegrable ζ volume 0 1 := intervalIntegrable_of_measurable_bdd hζm habs
  have hζW : IntervalIntegrable (fun u => ζ u * (q * u ^ (q - 1))) volume 0 1 := by
    have h := intervalIntegrable_mul_bdd ((rpow_sub_one_intervalIntegrable hq).const_mul q) hζm habs
    refine h.congr_uIoo (fun u _ => ?_)
    ring
  set c : ℝ := 2 / (1 + q) with hc
  have hc0 : 0 < c := by positivity
  have hcq : 1 < c / q := by
    rw [hc, div_div, lt_div_iff₀ (by positivity)]
    nlinarith
  set u₁ : ℝ := (c / q) ^ (q - 1)⁻¹ with hu₁
  have hu₁0 : 0 < u₁ := Real.rpow_pos_of_pos (by positivity) _
  have hu₁1 : u₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hcq (inv_lt_zero.2 (by linarith))
  have hW₁ : q * u₁ ^ (q - 1) = c := by
    rw [hu₁, Real.rpow_inv_rpow (by positivity) (by linarith : q - 1 ≠ 0)]
    field_simp
  set m : ℝ := (ζ 1 - ζ u₁) / (1 - u₁) with hm
  have hm' : m * (1 - u₁) = ζ 1 - ζ u₁ := by
    rw [hm, div_mul_cancel₀]
    linarith
  have key : ∀ u ∈ Ioo (0 : ℝ) 1, ζ u * (q * u ^ (q - 1)) ≤ c * ζ u +
      normalForm q (-(c * (ζ u₁ - m * u₁))) (-(c * m)) 0 0 (q * (ζ u₁ - m * u₁)) (q * m) u := by
    intro u hu
    have hcmp := chord_cmp hζ (a := u₁) (b := 1) ⟨hu₁0.le, hu₁1.le⟩ ⟨zero_le_one, le_rfl⟩ hu₁1
      (u := u) ⟨hu.1.le, hu.2.le⟩
    have hN : normalForm q (-(c * (ζ u₁ - m * u₁))) (-(c * m)) 0 0 (q * (ζ u₁ - m * u₁)) (q * m) u =
        (q * u ^ (q - 1) - c) * (ζ u₁ + m * (u - u₁)) := by
      unfold normalForm
      rw [← mul_rpow_sub_one hu.1 q]
      ring
    rw [hN]
    have hsign : (q * u ^ (q - 1) - c) * (ζ u - (ζ u₁ + m * (u - u₁))) ≤ 0 := by
      rcases le_total u u₁ with h | h
      · have hW : c ≤ q * u ^ (q - 1) := by
          rw [← hW₁]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu.1 h (by linarith)) hq.le
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hW) (sub_nonpos.2 (hcmp.1 h))
      · have hW : q * u ^ (q - 1) ≤ c := by
          rw [← hW₁]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu₁0 h (by linarith)) hq.le
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hW) (sub_nonneg.2 (hcmp.2.1 h hu.2.le))
    nlinarith
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hζW
    ((hζi.const_mul c).add (normalForm_intervalIntegrable hq _ _ _ _ _ _)) key
  rw [intervalIntegral.integral_add (hζi.const_mul c)
      (normalForm_intervalIntegrable hq _ _ _ _ _ _),
    intervalIntegral.integral_const_mul, hint, integral_normalForm hq] at hmono
  have hT : -(c * (ζ u₁ - m * u₁)) + -(c * m) / 2 + 0 / 3 + 0 / 4 + q * (ζ u₁ - m * u₁) / q +
      q * m / (q + 1) = (q - 1) / (1 + q) * (ζ u₁ + m * (1 - u₁)) := by
    rw [hc]
    field_simp
    ring
  rw [hT, hm'] at hmono
  have h1 : (q - 1) / (1 + q) * (ζ u₁ + (ζ 1 - ζ u₁)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · linarith [hζ0 1]
  linarith

/-! ### The two-crossing inequality -/

/-- If `g` has vanishing integral and first moment on `(0, 1)` and its positivity set is an
interval, then `∫₀¹ g ζ ≥ 0` for every concave `ζ`. -/
theorem integral_mul_concave_nonneg {g ζ : ℝ → ℝ} {M : ℝ} (hζ : ConcaveOn ℝ (Icc 0 1) ζ)
    (hM : ∀ u ∈ Ioo (0 : ℝ) 1, ζ u ≤ M) (hg : IntervalIntegrable g volume 0 1)
    (hgζ : IntervalIntegrable (fun u => g u * ζ u) volume 0 1)
    (h0 : ∫ u in (0 : ℝ)..1, g u = 0) (h1 : ∫ u in (0 : ℝ)..1, u * g u = 0)
    (hS : ∀ x y z, 0 < x → x < y → y < z → z < 1 → 0 < g x → 0 < g z → 0 < g y)
    (hopen : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x → ∃ y ∈ Ioo (0 : ℝ) 1, x < y ∧ 0 < g y) :
    0 ≤ ∫ u in (0 : ℝ)..1, g u * ζ u := by
  obtain ⟨α, m, hαm⟩ : ∃ α m : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, g u * (α + m * u) ≤ g u * ζ u := by
    by_cases hex : ∃ x ∈ Ioo (0 : ℝ) 1, 0 < g x
    · obtain ⟨x₀, hx₀, gx₀⟩ := hex
      obtain ⟨y₀, hy₀, hxy₀, gy₀⟩ := hopen x₀ hx₀ gx₀
      set S : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ 0 < g x} with hSdef
      have hne : S.Nonempty := ⟨x₀, hx₀, gx₀⟩
      have hbb : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
      have hba : BddAbove S := ⟨1, fun x hx => hx.1.2.le⟩
      set a : ℝ := sInf S with ha
      set b : ℝ := sSup S with hb
      have ha0 : 0 ≤ a := le_csInf hne (fun x hx => hx.1.1.le)
      have hb1 : b ≤ 1 := csSup_le hne (fun x hx => hx.1.2.le)
      have hax : a ≤ x₀ := csInf_le hbb ⟨hx₀, gx₀⟩
      have hyb : y₀ ≤ b := le_csSup hba ⟨hy₀, gy₀⟩
      have hab : a < b := by linarith
      have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
      have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb1⟩
      refine ⟨ζ a - (ζ b - ζ a) / (b - a) * a, (ζ b - ζ a) / (b - a), fun u hu => ?_⟩
      have hcmp := chord_cmp hζ haI hbI hab (u := u) ⟨hu.1.le, hu.2.le⟩
      have e : ζ a - (ζ b - ζ a) / (b - a) * a + (ζ b - ζ a) / (b - a) * u =
          ζ a + (ζ b - ζ a) / (b - a) * (u - a) := by ring
      rw [e]
      rcases lt_or_ge u a with hua | hua
      · have hgu : g u ≤ 0 := by
          by_contra hcon
          exact absurd (csInf_le hbb (show u ∈ S from ⟨hu, not_le.1 hcon⟩)) (not_le.2 hua)
        exact mul_le_mul_of_nonpos_left (hcmp.1 hua.le) hgu
      · rcases lt_or_ge b u with hbu | hbu
        · have hgu : g u ≤ 0 := by
            by_contra hcon
            exact absurd (le_csSup hba (show u ∈ S from ⟨hu, not_le.1 hcon⟩)) (not_le.2 hbu)
          exact mul_le_mul_of_nonpos_left (hcmp.2.2 hbu.le) hgu
        · rcases hua.eq_or_lt with hua' | hua'
          · rw [← hua']
            simp
          · rcases hbu.eq_or_lt with hbu' | hbu'
            · have : ζ a + (ζ b - ζ a) / (b - a) * (b - a) = ζ b := by
                rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]
                ring
              rw [hbu', this]
            · obtain ⟨s₁, hs₁, hs₁u⟩ := exists_lt_of_csInf_lt hne hua'
              obtain ⟨s₂, hs₂, hus₂⟩ := exists_lt_of_lt_csSup hne hbu'
              have hgu : 0 < g u := hS s₁ u s₂ hs₁.1.1 hs₁u hus₂ hs₂.1.2 hs₁.2 hs₂.2
              exact mul_le_mul_of_nonneg_left (hcmp.2.1 hua hbu) hgu.le
    · refine ⟨M, 0, fun u hu => ?_⟩
      have h1 : g u ≤ 0 := not_lt.1 (fun h => hex ⟨u, hu, h⟩)
      have h2 := hM u hu
      nlinarith
  have hi : IntervalIntegrable (fun u => g u * (α + m * u)) volume 0 1 :=
    hg.mul_continuousOn (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi hgζ hαm
  have hig : IntervalIntegrable (fun u => u * g u) volume 0 1 := hg.continuousOn_mul (by fun_prop)
  have e : ∫ u in (0 : ℝ)..1, g u * (α + m * u) =
      α * (∫ u in (0 : ℝ)..1, g u) + m * ∫ u in (0 : ℝ)..1, u * g u := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hg.const_mul α) (hig.const_mul m)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [e, h0, h1] at hmono
  simpa using hmono

/-! ### The weight `g = 3 ζ_□² - (3 + t²) - (2t/λ_q)(W - 1)` -/

/-- `2t/λ_q`. -/
noncomputable def kap (q t : ℝ) : ℝ := 2 * t * (1 + q) / (1 - q)

/-- `g(u) = 3 ζ_□(u)² - (3 + t²) - (2t/λ_q)(q u^{q-1} - 1)` with `ζ_□(u) = 1 + t(1 - 2u)`. -/
noncomputable def gfun (q t u : ℝ) : ℝ :=
  3 * (1 + t * (1 - 2 * u)) ^ 2 - (3 + t ^ 2) - kap q t * (q * u ^ (q - 1) - 1)

/-- The derivative of `gfun`. -/
noncomputable def gfun' (q t u : ℝ) : ℝ :=
  -12 * t * (1 + t * (1 - 2 * u)) - kap q t * (q * ((q - 1) * u ^ (q - 1 - 1)))

/-- The second derivative of `gfun`. -/
noncomputable def gfun'' (q t u : ℝ) : ℝ :=
  24 * t ^ 2 - kap q t * (q * ((q - 1) * ((q - 1 - 1) * u ^ (q - 1 - 1 - 1))))

theorem hasDerivAt_gfun (q t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gfun q t) (gfun' q t u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (q - 1)) ((q - 1) * u ^ (q - 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun u : ℝ => 1 + t * (1 - 2 * u)) (t * (-2)) u := by
    have := ((((hasDerivAt_id u).const_mul 2).const_sub 1).const_mul t).const_add 1
    simpa using this
  have h3 := (((h2.fun_pow 2).const_mul 3).sub_const (3 + t ^ 2)).sub
    (((h1.const_mul q).sub_const 1).const_mul (kap q t))
  refine h3.congr_deriv ?_
  unfold gfun'
  norm_num
  ring

theorem hasDerivAt_gfun' (q t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (gfun' q t) (gfun'' q t u) u := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (q - 1 - 1)) ((q - 1 - 1) * u ^ (q - 1 - 1 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have h2 : HasDerivAt (fun u : ℝ => 1 + t * (1 - 2 * u)) (t * (-2)) u := by
    have := ((((hasDerivAt_id u).const_mul 2).const_sub 1).const_mul t).const_add 1
    simpa using this
  have h3 := (h2.const_mul (-12 * t)).sub
    (((h1.const_mul (q - 1)).const_mul q).const_mul (kap q t))
  refine h3.congr_deriv ?_
  unfold gfun''
  ring

theorem kap_nonneg {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) : 0 ≤ kap q t :=
  div_nonneg (by positivity) (by linarith)

theorem gfun''_mono {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) : gfun'' q t u ≤ gfun'' q t v := by
  have hpow : v ^ (q - 1 - 1 - 1) ≤ u ^ (q - 1 - 1 - 1) :=
    Real.rpow_le_rpow_of_nonpos hu huv (by linarith)
  have hK : 0 ≤ kap q t * (q * ((q - 1) * (q - 1 - 1))) :=
    mul_nonneg (kap_nonneg hq hq1 ht)
      (mul_nonneg hq.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
  have := mul_le_mul_of_nonneg_left hpow hK
  unfold gfun''
  linarith

theorem gfun_one_neg {q t : ℝ} (hq1 : q < 1) (ht : 0 < t) (ht1 : t ≤ 1) : gfun q t 1 < 0 := by
  have e : kap q t * (q * (1 : ℝ) ^ (q - 1) - 1) = -(2 * t * (1 + q)) := by
    unfold kap
    rw [Real.one_rpow]
    have : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp
    ring
  unfold gfun
  rw [e]
  nlinarith

/-- The positivity set of `gfun` in `(0, 1)` is an interval. -/
theorem gfun_pos_of_pos {q t : ℝ} (hq : 0 < q) (hq1 : q < 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1) (gx : 0 < gfun q t x)
    (gz : 0 < gfun q t z) : 0 < gfun q t y := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [gfun, kap] at gx
  by_contra hy
  rw [not_lt] at hy
  have g1 : gfun q t 1 < 0 := gfun_one_neg hq1 ht ht1
  have hy0 : 0 < y := hx.trans hxy
  have hz0 : 0 < z := hy0.trans hyz
  have mvt : ∀ a b : ℝ, 0 < a → a < b →
      ∃ c ∈ Ioo a b, gfun' q t c = (gfun q t b - gfun q t a) / (b - a) := fun a b ha hab =>
    exists_hasDerivAt_eq_slope (gfun q t) (gfun' q t) hab
      (fun u hu => (hasDerivAt_gfun q t (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hasDerivAt_gfun q t (ha.trans hu.1))
  have mvt' : ∀ a b : ℝ, 0 < a → a < b →
      ∃ c ∈ Ioo a b, gfun'' q t c = (gfun' q t b - gfun' q t a) / (b - a) := fun a b ha hab =>
    exists_hasDerivAt_eq_slope (gfun' q t) (gfun'' q t) hab
      (fun u hu => (hasDerivAt_gfun' q t (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hasDerivAt_gfun' q t (ha.trans hu.1))
  obtain ⟨ξ₁, hξ₁, e₁⟩ := mvt x y hx hxy
  obtain ⟨ξ₂, hξ₂, e₂⟩ := mvt y z hy0 hyz
  obtain ⟨ξ₃, hξ₃, e₃⟩ := mvt z 1 hz0 hz
  have d₁ : gfun' q t ξ₁ < 0 := by
    rw [e₁]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have d₂ : 0 < gfun' q t ξ₂ := by
    rw [e₂]
    exact div_pos (by linarith) (by linarith)
  have d₃ : gfun' q t ξ₃ < 0 := by
    rw [e₃]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have h23 : ξ₂ < ξ₃ := hξ₂.2.trans hξ₃.1
  have hξ₁0 : 0 < ξ₁ := hx.trans hξ₁.1
  have hξ₂0 : 0 < ξ₂ := hy0.trans hξ₂.1
  obtain ⟨η₁, hη₁, f₁⟩ := mvt' ξ₁ ξ₂ hξ₁0 h12
  obtain ⟨η₂, hη₂, f₂⟩ := mvt' ξ₂ ξ₃ hξ₂0 h23
  have s₁ : 0 < gfun'' q t η₁ := by
    rw [f₁]
    exact div_pos (by linarith) (by linarith)
  have s₂ : gfun'' q t η₂ < 0 := by
    rw [f₂]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have := gfun''_mono hq hq1 ht.le (hξ₁0.trans hη₁.1) (hη₁.2.trans hη₂.1).le
  linarith

theorem gfun_eq_normalForm (q t u : ℝ) :
    gfun q t u = normalForm q (6 * t + 2 * t ^ 2 + kap q t) (-(12 * t * (1 + t))) (12 * t ^ 2) 0
      (-(kap q t * q)) 0 u := by
  unfold gfun normalForm
  ring

theorem gfun_intervalIntegrable {q : ℝ} (hq : 0 < q) (t : ℝ) :
    IntervalIntegrable (gfun q t) volume 0 1 := by
  have h := normalForm_intervalIntegrable hq (6 * t + 2 * t ^ 2 + kap q t) (-(12 * t * (1 + t)))
    (12 * t ^ 2) 0 (-(kap q t * q)) 0
  refine h.congr_uIoo (fun u _ => ?_)
  exact (gfun_eq_normalForm q t u).symm

theorem integral_gfun {q : ℝ} (hq : 0 < q) (t : ℝ) : ∫ u in (0 : ℝ)..1, gfun q t u = 0 := by
  simp_rw [gfun_eq_normalForm]
  rw [integral_normalForm hq]
  field_simp
  ring

theorem integral_id_mul_gfun {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    ∫ u in (0 : ℝ)..1, u * gfun q t u = 0 := by
  have e : ∫ u in (0 : ℝ)..1, u * gfun q t u = ∫ u in (0 : ℝ)..1,
      normalForm q 0 (6 * t + 2 * t ^ 2 + kap q t) (-(12 * t * (1 + t))) (12 * t ^ 2) 0
        (-(kap q t * q)) u := by
    apply intervalIntegral.integral_congr_uIoo
    intro u hu
    rw [uIoo_of_le zero_le_one] at hu
    dsimp only
    unfold gfun normalForm
    rw [← mul_rpow_sub_one hu.1 q]
    ring
  rw [e, integral_normalForm hq]
  unfold kap
  have : (1 : ℝ) - q ≠ 0 := by linarith
  field_simp
  ring

/-! ### The variance comparison -/

/-- If `ζ ≥ 0` is concave on `[0, 1]` with `∫₀¹ ζ = 1` and `∫₀¹ q u^{q-1} ζ(u) du = 1 + λ_q t`,
`0 ≤ t ≤ 1`, then `∫₀¹ ζ³ ≥ 1 + t²`. -/
theorem one_add_sq_le_integral_cube {ζ : ℝ → ℝ} {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hζ : ConcaveOn ℝ (Icc 0 1) ζ) (hζ0 : ∀ u, 0 ≤ ζ u) {M : ℝ} (hζM : ∀ u, ζ u ≤ M)
    (hζm : Measurable ζ) (hint : ∫ u in (0 : ℝ)..1, ζ u = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : ∫ u in (0 : ℝ)..1, ζ u * (q * u ^ (q - 1)) = 1 + (1 - q) / (1 + q) * t) :
    1 + t ^ 2 ≤ ∫ u in (0 : ℝ)..1, ζ u ^ 3 := by
  have habs : ∀ u, |ζ u| ≤ M := fun u => abs_le.2 ⟨by linarith [hζ0 u, hζM u], hζM u⟩
  have hM0 : 0 ≤ M := (hζ0 0).trans (hζM 0)
  have hζi : IntervalIntegrable ζ volume 0 1 := intervalIntegrable_of_measurable_bdd hζm habs
  have hζW : IntervalIntegrable (fun u => ζ u * (q * u ^ (q - 1))) volume 0 1 := by
    have h := intervalIntegrable_mul_bdd ((rpow_sub_one_intervalIntegrable hq).const_mul q) hζm habs
    refine h.congr_uIoo (fun u _ => ?_)
    ring
  have hgi : IntervalIntegrable (gfun q t) volume 0 1 := gfun_intervalIntegrable hq t
  have hgζ : IntervalIntegrable (fun u => gfun q t u * ζ u) volume 0 1 :=
    intervalIntegrable_mul_bdd hgi hζm habs
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..1, gfun q t u * ζ u := by
    refine integral_mul_concave_nonneg hζ (fun u _ => hζM u) hgi hgζ (integral_gfun hq t)
      (integral_id_mul_gfun hq hq1 t)
      (fun x y z hx hxy hyz hz gx gz => gfun_pos_of_pos hq hq1 ht0 ht1 hx hxy hyz hz gx gz) ?_
    intro x hx gx
    have hc : ContinuousAt (gfun q t) x := (hasDerivAt_gfun q t hx.1).continuousAt
    have h1 : ∀ᶠ y in nhdsWithin x (Ioi x), 0 < gfun q t y :=
      (hc.eventually (lt_mem_nhds gx)).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ y in nhdsWithin x (Ioi x), y ∈ Ioo x 1 := Ioo_mem_nhdsGT hx.2
    obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
    exact ⟨y, ⟨hx.1.trans hy2.1, hy2.2⟩, hy2.1, hy1⟩
  have hcube : IntervalIntegrable (fun u => ζ u ^ 3) volume 0 1 := by
    refine intervalIntegrable_of_measurable_bdd (M := M ^ 3) (hζm.pow_const 3) (fun u => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs u) 3
  have hpoly : IntervalIntegrable (fun u : ℝ => 2 * (1 + t * (1 - 2 * u)) ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ => 2 * (1 + t * (1 - 2 * u)) ^ 3).intervalIntegrable 0 1
  have epoly : ∫ u in (0 : ℝ)..1, 2 * (1 + t * (1 - 2 * u)) ^ 3 = 2 * (1 + t ^ 2) := by
    have e : ∀ u : ℝ, 2 * (1 + t * (1 - 2 * u)) ^ 3 = normalForm 1 (2 * (1 + t) ^ 3)
        (-(12 * t * (1 + t) ^ 2)) (24 * t ^ 2 * (1 + t)) (-(16 * t ^ 3)) 0 0 u := by
      intro u
      unfold normalForm
      ring
    simp_rw [e]
    rw [integral_normalForm one_pos]
    ring
  have key : ∀ u ∈ Ioo (0 : ℝ) 1, gfun q t u * ζ u + (3 + t ^ 2 - kap q t) * ζ u +
      kap q t * (ζ u * (q * u ^ (q - 1))) - 2 * (1 + t * (1 - 2 * u)) ^ 3 ≤ ζ u ^ 3 := by
    intro u hu
    have hs : 0 ≤ 1 + t * (1 - 2 * u) := by nlinarith [hu.1, hu.2]
    have e : gfun q t u * ζ u + (3 + t ^ 2 - kap q t) * ζ u +
        kap q t * (ζ u * (q * u ^ (q - 1))) = 3 * (1 + t * (1 - 2 * u)) ^ 2 * ζ u := by
      unfold gfun
      ring
    rw [e]
    nlinarith [mul_nonneg (sq_nonneg (ζ u - (1 + t * (1 - 2 * u))))
      (add_nonneg (hζ0 u) (mul_nonneg zero_le_two hs))]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (((hgζ.add (hζi.const_mul _)).add (hζW.const_mul _)).sub hpoly) hcube key
  rw [intervalIntegral.integral_sub ((hgζ.add (hζi.const_mul _)).add (hζW.const_mul _)) hpoly,
    intervalIntegral.integral_add (hgζ.add (hζi.const_mul _)) (hζW.const_mul _),
    intervalIntegral.integral_add hgζ (hζi.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hint, hA, epoly] at hmono
  have hκ : kap q t * ((1 - q) / (1 + q) * t) = 2 * t ^ 2 := by
    unfold kap
    have : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp
  nlinarith

end SquareComparison

end BNT
