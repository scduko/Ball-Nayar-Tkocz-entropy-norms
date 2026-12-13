/-
# The three-dimensional example: every deficit constant is `O(q⁻²)`

Let `F` be the planar marginal of the uniform law on `K_q`, `p_t` the density of `Z + t Y`,
`N(t) = N_q(p_t)` and `σ(t) = σ(p_t)`. If `c` is a deficit constant for the uniform law on `K_q`,
then `N - c σ` is convex and even in `t`, so `c (σ(t) - σ(0)) ≤ N(t) - N(0)`.

To bound `N(t)` from above we bound `∫ p_t^q` from below by the tangent line inequality
`p_t^q ≥ p_0^q + q p_0^{q-1} (p_t - p_0)` and the pointwise bound
`p_t ≥ p_0 - k_q t² (2 δ² δ'² + (16/3) Q δ³)` on the support of `Z`. With `u = z/(1 - z)` we have
`δ = u/√q`, `δ' = (1 + u)²/√q`, `Q = 2 (1 + u)³/√q` and `(1 - δ²)^{q-1} ≤ e^{-3u²/4}` for `q ≥ 4`,
so the weight `p_0^{q-1} (2 δ² δ'² + (16/3) Q δ³)` is at most `13 e¹² k_q^{q-1} / q²`. Since
`∫ p_0^q ≥ k_q^q / 2`, this gives `∫ p_t^q ≥ (1 - 52 e¹² t²/q) ∫ p_0^q` and
`N(t) - N(0) ≤ 104 e¹² t² N(0) / (q (q - 1))`, while `σ(t) - σ(0) ≥ t² Var(Y)/3 ≥ t²/384` and
`N(0) ≤ 4`.
-/
import BNT.ThreeDim.Sections

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace BNT

namespace ThreeDim

/-! ### The weight -/

/-- On the support of `Z` we have `1 ≤ (1 + √q)(1 - s)`. -/
lemma one_le_mul_one_sub {q : ℝ} (hq : 0 < q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hδ : delta q s ≤ 1) : 1 ≤ (1 + √q) * (1 - s) := by
  have h := (delta_le_iff hq (by rw [abs_of_nonneg hs0]; exact hs1) 1).1 hδ
  rw [abs_of_nonneg hs0] at h
  linarith

/-- The weight `(1 - δ²)^{q-1} (2 δ² δ'² + (16/3) Q δ³)` is at most `13 e¹² / q²` on the support
of `Z`. -/
lemma weight_le {q : ℝ} (hq : 4 ≤ q) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hδ : delta q s ≤ 1) :
    (1 - delta q s ^ 2) ^ (q - 1) *
        (2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3) ≤
      13 * Real.exp 12 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hr : 0 < √q := Real.sqrt_pos.2 hq0
  have hr2 : √q ^ 2 = q := Real.sq_sqrt hq0.le
  have hw : 0 < 1 - s := by linarith
  have hw' : 1 - s ≠ 0 := hw.ne'
  set u := s / (1 - s) with hu
  have hu0 : 0 ≤ u := div_nonneg hs0 hw.le
  have hδu : delta q s = u / √q := by
    unfold delta
    rw [abs_of_nonneg hs0, hu]
    field_simp
  have hδ0 : 0 ≤ delta q s := by rw [hδu]; positivity
  have hv : 1 / (1 - s) = 1 + u := by
    rw [hu]
    field_simp
    ring
  have hδ2 : delta q s ^ 2 = u ^ 2 / q := by rw [hδu, div_pow, hr2]
  have hds := dslope_nonneg q hs1
  have hdc := dcurv_nonneg q hs1
  -- the polynomial factor
  have hE : 2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3 ≤
      13 * (1 + u) ^ 6 / q ^ 2 := by
    have e1 : dslope q s = (1 + u) ^ 2 / √q := by
      unfold dslope
      rw [← hv]
      field_simp
    have e2 : dcurv q s = 2 * (1 + u) ^ 3 / √q := by
      unfold dcurv
      rw [← hv]
      field_simp
    have e : 2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3 =
        (2 * (u ^ 2 * (1 + u) ^ 4) + 32 / 3 * (u ^ 3 * (1 + u) ^ 3)) / q ^ 2 := by
      have hr4 : q ^ 2 = √q ^ 4 := by
        calc q ^ 2 = (√q ^ 2) ^ 2 := by rw [hr2]
          _ = √q ^ 4 := by ring
      rw [e1, e2, hδu, hr4]
      field_simp
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : u ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ hu0 (by linarith) 2
    have h2 : u ^ 3 ≤ (1 + u) ^ 3 := pow_le_pow_left₀ hu0 (by linarith) 3
    have a1 : u ^ 2 * (1 + u) ^ 4 ≤ (1 + u) ^ 2 * (1 + u) ^ 4 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have a2 : u ^ 3 * (1 + u) ^ 3 ≤ (1 + u) ^ 3 * (1 + u) ^ 3 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have e6 : (1 + u) ^ 2 * (1 + u) ^ 4 = (1 + u) ^ 6 := by ring
    have e6' : (1 + u) ^ 3 * (1 + u) ^ 3 = (1 + u) ^ 6 := by ring
    have pos : 0 ≤ (1 + u) ^ 6 := by positivity
    rw [e6] at a1
    rw [e6'] at a2
    linarith
  -- the exponential factors
  have hx1 : delta q s ^ 2 ≤ 1 := by nlinarith
  have hP : (1 - delta q s ^ 2) ^ (q - 1) ≤ Real.exp (-(3 / 4 * u ^ 2)) := by
    rw [hδ2] at hx1 ⊢
    calc (1 - u ^ 2 / q) ^ (q - 1) ≤ Real.exp (-(u ^ 2 / q)) ^ (q - 1) :=
          Real.rpow_le_rpow (by linarith) (Real.one_sub_le_exp_neg _) (by linarith)
      _ = Real.exp (-(u ^ 2 / q) * (q - 1)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (-(3 / 4 * u ^ 2)) := by
          apply Real.exp_le_exp.2
          have h1 : 3 / 4 ≤ (q - 1) / q := by
            rw [le_div_iff₀ hq0]
            linarith
          have h2 : u ^ 2 / q * (q - 1) = u ^ 2 * ((q - 1) / q) := by ring
          nlinarith [sq_nonneg u]
  have hV : (1 + u) ^ 6 ≤ Real.exp (12 + 3 / 4 * u ^ 2) := by
    calc (1 + u) ^ 6 ≤ Real.exp u ^ 6 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) 6
      _ = Real.exp (6 * u) := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (12 + 3 / 4 * u ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith [sq_nonneg (u - 4)])
  have hE0 : 0 ≤ 2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3 := by
    positivity
  calc (1 - delta q s ^ 2) ^ (q - 1) *
        (2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3)
      ≤ Real.exp (-(3 / 4 * u ^ 2)) * (13 * (1 + u) ^ 6 / q ^ 2) :=
        mul_le_mul hP hE hE0 (Real.exp_pos _).le
    _ ≤ Real.exp (-(3 / 4 * u ^ 2)) * (13 * Real.exp (12 + 3 / 4 * u ^ 2) / q ^ 2) := by
        gcongr
    _ = 13 * Real.exp 12 / q ^ 2 := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp

/-! ### The integral `∫ p_t^q` -/

/-- The tangent line inequality for `x ↦ x^q`. -/
lemma rpow_tangent {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 < q) :
    a ^ q + q * a ^ (q - 1) * (b - a) ≤ b ^ q := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simpa using Real.rpow_nonneg hb q
  · have hs : -1 ≤ (b - a) / a := by
      rw [le_div_iff₀ ha']
      linarith
    have h := one_add_mul_self_le_rpow_one_add hs hq.le
    have e : 1 + (b - a) / a = b / a := by
      field_simp
      ring
    rw [e, Real.div_rpow hb ha'.le, le_div_iff₀ (Real.rpow_pos_of_pos ha' q)] at h
    rw [Real.rpow_sub_one ha'.ne']
    have e' : (1 + q * ((b - a) / a)) * a ^ q = a ^ q + q * (a ^ q / a) * (b - a) := by
      field_simp
    linarith

/-- The pointwise comparison of `p_0^q` and `p_t^q`. -/
lemma rpow_lineDensity_le {q : ℝ} (hq : 4 ≤ q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 4 * (1 + √q) ^ 2 * t ≤ 1) (s : ℝ) :
    lineDensity (planarDensity q) 0 s ^ q ≤ lineDensity (planarDensity q) t s ^ q +
      (Icc (-1 : ℝ) 1).indicator (fun _ => kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) s := by
  have hq0 : 0 < q := by linarith
  have hF := isEvenLogConcaveDensity_planarDensity hq0
  have hk := kq_nonneg q
  have hpt : 0 ≤ lineDensity (planarDensity q) t s := hF.lineDensity_nonneg t s
  have hind : 0 ≤ (Icc (-1 : ℝ) 1).indicator
      (fun _ => kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) s :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases hs : |s| < 1 ∧ delta q s ≤ 1
  swap
  · have hcut : cut q s = 1 := by
      unfold cut
      split_ifs with h
      · exact min_eq_right (not_le.1 fun h' => hs ⟨h, h'⟩).le
      · rfl
    rw [lineDensity_planarDensity_zero, hcut]
    have e : kq q * (1 - 1 ^ 2) = 0 := by ring
    rw [e, Real.zero_rpow hq0.ne']
    exact add_nonneg (Real.rpow_nonneg hpt q) hind
  obtain ⟨hs1, hδ⟩ := hs
  have hs0' : 0 ≤ |s| := abs_nonneg s
  have hδ' : delta q |s| ≤ 1 := by rwa [delta_abs]
  have hev : lineDensity (planarDensity q) t |s| = lineDensity (planarDensity q) t s := by
    rcases abs_choice s with h | h <;> rw [h]
    exact hF.lineDensity_even t s
  -- the smallness conditions
  have hsq : 1 ≤ √q := Real.one_le_sqrt.2 (by linarith)
  have hρw : 1 ≤ (1 + √q) * (1 - |s|) := one_le_mul_one_sub hq0 hs0' hs1 hδ'
  set ρ := 1 + √q with hρ
  set w := 1 - |s| with hw
  have hρ2 : 2 ≤ ρ := by linarith
  have hw0 : 0 < w := by rw [hw]; linarith
  have ha : t * ρ ≤ 1 / 8 := by
    nlinarith [mul_nonneg (mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ ρ))
      (by linarith : (0 : ℝ) ≤ ρ - 2)]
  have hb : t ≤ w / 8 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hρw), mul_le_mul_of_nonneg_right ha hw0.le]
  have hc : t ≤ w ^ 2 / 4 := by
    have h1 : t * ρ ^ 2 ≤ 1 / 4 := by linarith
    have h2 : 1 ≤ (ρ * w) ^ 2 := one_le_pow₀ hρw
    have h3 := mul_nonneg ht0 (sub_nonneg.2 h2)
    have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg w)
    nlinarith
  have c1 : t ≤ (1 - |s|) / 2 := by rw [← hw]; linarith
  have c2 : t * dslope q |s| ≤ 1 / 4 := by
    unfold dslope
    rw [← hw, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg w]
  have c3 : t ^ 2 * dcurv q |s| ≤ 1 / 4 := by
    unfold dcurv
    rw [← hw, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : t ^ 2 ≤ w / 8 * (w ^ 2 / 4) := by
      rw [sq]
      exact mul_le_mul hb hc ht0 (by positivity)
    have h2 : 0 ≤ w ^ 3 := by positivity
    have h3 : w ^ 3 ≤ √q * w ^ 3 := le_mul_of_one_le_left h2 hsq
    nlinarith
  have hge := lineDensity_planarDensity_ge (by linarith : (1 : ℝ) ≤ q) hs0' hs1 ht0 c1 c2 c3
  have hwt := weight_le hq hs0' hs1 hδ'
  rw [hev, delta_abs] at hge
  rw [delta_abs] at hwt
  have hδ0 : 0 ≤ delta q s := delta_nonneg q hs1.le
  have hW0 : 0 ≤ 1 - delta q s ^ 2 := by nlinarith
  rw [lineDensity_planarDensity_zero, cut_eq_delta hs1 hδ,
    indicator_of_mem (show s ∈ Icc (-1 : ℝ) 1 from abs_le.1 hs1.le)]
  set P := kq q * (1 - delta q s ^ 2) with hP
  set E := 2 * delta q s ^ 2 * dslope q |s| ^ 2 + 16 / 3 * dcurv q |s| * delta q s ^ 3 with hE
  set pt := lineDensity (planarDensity q) t s with hpt'
  have hP0 : 0 ≤ P := mul_nonneg hk hW0
  have htan := rpow_tangent hP0 hpt (by linarith : (1 : ℝ) < q)
  have hPpow : P ^ (q - 1) = kq q ^ (q - 1) * (1 - delta q s ^ 2) ^ (q - 1) :=
    Real.mul_rpow hk hW0
  have hkq : kq q ^ (q - 1) * kq q = kq q ^ q := by
    rw [← Real.rpow_add_one' hk (by linarith), sub_add_cancel]
  have hA : 0 ≤ q * P ^ (q - 1) := mul_nonneg hq0.le (Real.rpow_nonneg hP0 _)
  have h1 : -(kq q * t ^ 2 * E) ≤ pt - P := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hA
  have h3 : q * P ^ (q - 1) * (kq q * t ^ 2 * E) =
      q * kq q ^ q * t ^ 2 * ((1 - delta q s ^ 2) ^ (q - 1) * E) := by
    rw [hPpow]
    linear_combination (q * (1 - delta q s ^ 2) ^ (q - 1) * t ^ 2 * E) * hkq
  have h4 : q * kq q ^ q * t ^ 2 * ((1 - delta q s ^ 2) ^ (q - 1) * E) ≤
      q * kq q ^ q * t ^ 2 * (13 * Real.exp 12 / q ^ 2) :=
    mul_le_mul_of_nonneg_left hwt (by positivity)
  have h5 : q * kq q ^ q * t ^ 2 * (13 * Real.exp 12 / q ^ 2) =
      kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q := by
    field_simp
  linarith

lemma integrable_rpow_lineDensity {q : ℝ} (hq : 0 < q) (t : ℝ) :
    Integrable fun s => lineDensity (planarDensity q) t s ^ q := by
  have hF := isEvenLogConcaveDensity_planarDensity hq
  exact (hF.lineDensity_isLogConcave t).integrable_rpow (hF.lineDensity_even t)
    (hF.integrable_lineDensity t) hq

/-- `∫ p_0^q ≤ ∫ p_t^q + 26 e¹² k_q^q t² / q` for small `t ≥ 0`. -/
lemma integral_rpow_lineDensity_le {q : ℝ} (hq : 4 ≤ q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 4 * (1 + √q) ^ 2 * t ≤ 1) :
    ∫ s, lineDensity (planarDensity q) 0 s ^ q ≤
      (∫ s, lineDensity (planarDensity q) t s ^ q) +
        2 * (kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) := by
  have hq0 : 0 < q := by linarith
  have hind : Integrable ((Icc (-1 : ℝ) 1).indicator
      fun _ : ℝ => kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  calc ∫ s, lineDensity (planarDensity q) 0 s ^ q
      ≤ ∫ s, (lineDensity (planarDensity q) t s ^ q + (Icc (-1 : ℝ) 1).indicator
          (fun _ => kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) s) :=
        integral_mono (integrable_rpow_lineDensity hq0 0)
          ((integrable_rpow_lineDensity hq0 t).add hind)
          (fun s => rpow_lineDensity_le hq ht0 ht s)
    _ = (∫ s, lineDensity (planarDensity q) t s ^ q) +
          2 * (kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) := by
        rw [integral_add (integrable_rpow_lineDensity hq0 t) hind,
          integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
        norm_num

/-- `∫ p_0^q ≥ k_q^q / 2`: on `|s| ≤ 1/3` we have `δ² ≤ 1/(4q)`, hence `p_0^q ≥ (3/4) k_q^q`. -/
lemma integral_rpow_lineDensity_zero_ge {q : ℝ} (hq : 4 ≤ q) :
    kq q ^ q / 2 ≤ ∫ s, lineDensity (planarDensity q) 0 s ^ q := by
  have hq0 : 0 < q := by linarith
  have hF := isEvenLogConcaveDensity_planarDensity hq0
  have hk := kq_nonneg q
  have hr : 0 < √q := Real.sqrt_pos.2 hq0
  have hind : Integrable ((Icc (-(1 / 3) : ℝ) (1 / 3)).indicator
      fun _ : ℝ => 3 / 4 * kq q ^ q) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hpt : ∀ s, (Icc (-(1 / 3) : ℝ) (1 / 3)).indicator (fun _ : ℝ => 3 / 4 * kq q ^ q) s ≤
      lineDensity (planarDensity q) 0 s ^ q := by
    intro s
    by_cases hs : s ∈ Icc (-(1 / 3) : ℝ) (1 / 3)
    swap
    · rw [indicator_of_notMem hs]
      exact Real.rpow_nonneg (hF.lineDensity_nonneg 0 s) q
    rw [indicator_of_mem hs, lineDensity_planarDensity_zero]
    have hs' : |s| ≤ 1 / 3 := abs_le.2 hs
    have hs1 : |s| < 1 := by linarith
    have hδ : delta q s ≤ 1 / (2 * √q) := by
      rw [delta_le_iff hq0 hs1]
      have e : 1 / (2 * √q) * (√q * (1 - |s|)) = (1 - |s|) / 2 := by
        field_simp
      rw [e]
      linarith
    have hc2 : cut q s ^ 2 ≤ 1 / (4 * q) := by
      have h1 : cut q s ≤ 1 / (2 * √q) := (cut_le_delta q hs1).trans hδ
      have h2 := pow_le_pow_left₀ (cut_nonneg q s) h1 2
      rwa [div_pow, one_pow, mul_pow, Real.sq_sqrt hq0.le, (by norm_num : (2 : ℝ) ^ 2 = 4)] at h2
    have hq4 : 1 / (4 * q) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hB : (3 : ℝ) / 4 ≤ (1 - 1 / (4 * q)) ^ q := by
      have h := one_add_mul_self_le_rpow_one_add (s := -(1 / (4 * q))) (by linarith)
        (by linarith : (1 : ℝ) ≤ q)
      have e : 1 + q * (-(1 / (4 * q))) = 3 / 4 := by
        field_simp
        norm_num
      rw [e, ← sub_eq_add_neg] at h
      exact h
    calc 3 / 4 * kq q ^ q ≤ (1 - 1 / (4 * q)) ^ q * kq q ^ q :=
          mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hk q)
      _ = (kq q * (1 - 1 / (4 * q))) ^ q := by
          rw [Real.mul_rpow hk (by linarith), mul_comm]
      _ ≤ (kq q * (1 - cut q s ^ 2)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg hk (by linarith))
            (mul_le_mul_of_nonneg_left (by linarith) hk) hq0.le
  calc kq q ^ q / 2
      = ∫ s, (Icc (-(1 / 3) : ℝ) (1 / 3)).indicator (fun _ : ℝ => 3 / 4 * kq q ^ q) s := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc]
        norm_num
        ring
    _ ≤ ∫ s, lineDensity (planarDensity q) 0 s ^ q :=
        integral_mono hind (integrable_rpow_lineDensity hq0 0) hpt

/-- `k_q ≥ 1/2`, since `p_0 ≤ k_q` is supported in `[-1, 1]`. -/
lemma half_le_kq {q : ℝ} (hq : 0 < q) : 1 / 2 ≤ kq q := by
  have hF := isEvenLogConcaveDensity_planarDensity hq
  have hk := kq_nonneg q
  have h1 := hF.integral_lineDensity 0
  have hind : Integrable ((Icc (-1 : ℝ) 1).indicator fun _ : ℝ => kq q) :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hpt : ∀ s, lineDensity (planarDensity q) 0 s ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => kq q) s := by
    intro s
    rw [lineDensity_planarDensity_zero]
    by_cases hs : s ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hs]
      nlinarith [sq_nonneg (cut q s)]
    · rw [indicator_of_notMem hs]
      have h : 1 ≤ |s| := by
        by_contra h
        rw [not_le] at h
        exact hs (abs_le.1 h.le)
      rw [cut_eq_one h]
      norm_num
  have h2 := integral_mono (hF.integrable_lineDensity 0) hind hpt
  rw [h1, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc] at h2
  norm_num at h2
  linarith

/-! ### Entropy exponentials -/

/-- `(1 - x)^{-r} ≤ 1 + 2 r x` for `0 ≤ x ≤ 1/2` and `0 ≤ r ≤ 1`. -/
lemma one_sub_rpow_neg_le {x r : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 - x) ^ (-r) ≤ 1 + 2 * r * x := by
  have h1 : 0 < 1 - x := by linarith
  have hs : -1 ≤ (1 - x)⁻¹ - 1 := by
    have := inv_pos.2 h1
    linarith
  have h := rpow_one_add_le_one_add_mul_self hs hr0 hr1
  rw [add_sub_cancel] at h
  rw [Real.rpow_neg h1.le, ← Real.inv_rpow h1.le]
  refine h.trans ?_
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1]
    nlinarith
  nlinarith

/-- `N(t) ≤ N(0) (1 + 104 e¹² t² / (q (q - 1)))` for small `t ≥ 0`. -/
lemma entropyPow_lineDensity_le {q : ℝ} (hq : 4 ≤ q) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : 4 * (1 + √q) ^ 2 * t ≤ 1) (ht' : 104 * Real.exp 12 * t ^ 2 ≤ 1) :
    entropyPow q (lineDensity (planarDensity q) t) ≤
      entropyPow q (lineDensity (planarDensity q) 0) *
        (1 + 104 * Real.exp 12 * t ^ 2 / (q * (q - 1))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hne : q ≠ 1 := by linarith
  have hk : 0 < kq q := lt_of_lt_of_le (by norm_num) (half_le_kq hq0)
  have hkq : 0 < kq q ^ q := Real.rpow_pos_of_pos hk q
  have h0 := integral_rpow_lineDensity_zero_ge hq
  have h1 := integral_rpow_lineDensity_le hq ht0 ht
  simp only [entropyPow, hne, ↓reduceIte]
  set I0 := ∫ s, lineDensity (planarDensity q) 0 s ^ q with hI0
  set It := ∫ s, lineDensity (planarDensity q) t s ^ q with hIt
  have hI0pos : 0 < I0 := by linarith [half_pos hkq]
  set x := 52 * Real.exp 12 * t ^ 2 / q with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ hq0]
    nlinarith [Real.exp_pos 12]
  have h2 : I0 * (1 - x) ≤ It := by
    have e : 2 * (kq q ^ q * t ^ 2 * (13 * Real.exp 12) / q) = kq q ^ q / 2 * x := by
      rw [hx]
      ring
    have h3 := mul_le_mul_of_nonneg_right h0 hx0
    nlinarith
  have hpos : 0 < I0 * (1 - x) := mul_pos hI0pos (by linarith)
  have hexp : (1 - q)⁻¹ ≤ 0 := inv_nonpos.2 (by linarith)
  calc It ^ (1 - q)⁻¹ ≤ (I0 * (1 - x)) ^ (1 - q)⁻¹ := Real.rpow_le_rpow_of_nonpos hpos h2 hexp
    _ = I0 ^ (1 - q)⁻¹ * (1 - x) ^ (1 - q)⁻¹ := Real.mul_rpow hI0pos.le (by linarith)
    _ ≤ I0 ^ (1 - q)⁻¹ * (1 + 104 * Real.exp 12 * t ^ 2 / (q * (q - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hI0pos.le _)
        have e : (1 - q)⁻¹ = -(q - 1)⁻¹ := by rw [← inv_neg, neg_sub]
        rw [e]
        refine (one_sub_rpow_neg_le hx0 hx1 (inv_nonneg.2 hq1.le)
          (inv_le_one_of_one_le₀ (by linarith))).trans ?_
        rw [hx]
        apply le_of_eq
        field_simp
        ring

/-- `N(0) ≤ 4`. -/
lemma entropyPow_lineDensity_zero_le {q : ℝ} (hq : 4 ≤ q) :
    entropyPow q (lineDensity (planarDensity q) 0) ≤ 4 := by
  have hq0 : 0 < q := by linarith
  have hne : q ≠ 1 := by linarith
  have hk := half_le_kq hq0
  have h0 := integral_rpow_lineDensity_zero_ge hq
  simp only [entropyPow, hne, ↓reduceIte]
  have h1 : ((1 : ℝ) / 2) ^ (2 * (q - 1)) ≤ ∫ s, lineDensity (planarDensity q) 0 s ^ q := by
    calc ((1 : ℝ) / 2) ^ (2 * (q - 1)) ≤ (1 / 2) ^ (q + 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = (1 / 2) ^ q / 2 := by
          rw [Real.rpow_add_one (by norm_num)]
          ring
      _ ≤ kq q ^ q / 2 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hk hq0.le) (by norm_num)
      _ ≤ ∫ s, lineDensity (planarDensity q) 0 s ^ q := h0
  have hpos : (0 : ℝ) < (1 / 2) ^ (2 * (q - 1)) := Real.rpow_pos_of_pos (by norm_num) _
  calc (∫ s, lineDensity (planarDensity q) 0 s ^ q) ^ (1 - q)⁻¹
      ≤ (((1 : ℝ) / 2) ^ (2 * (q - 1))) ^ (1 - q)⁻¹ :=
        Real.rpow_le_rpow_of_nonpos hpos h1 (inv_nonpos.2 (by linarith))
    _ = ((1 : ℝ) / 2) ^ (-2 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        have : (1 - q) ≠ 0 := by
          intro h
          apply hne
          linarith
        field_simp
        ring
    _ = 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]
        norm_num

/-! ### Second moments -/

lemma planarMoment_one_one {q : ℝ} (hq : 0 < q) : planarMoment (planarDensity q) 1 1 = 0 := by
  have hF := isEvenLogConcaveDensity_planarDensity hq
  have hint : Integrable fun x : ℝ × ℝ => x.1 ^ 1 * x.2 ^ 1 * planarDensity q x := by
    simpa using Det.integrable_mul_fst_snd hF
  unfold planarMoment
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have h : ∀ z : ℝ, ∫ y, z * y * planarDensity q (z, y) = 0 := fun z =>
    Det.integral_eq_zero_of_odd fun y => by rw [planarDensity_neg_snd]; ring
  simp [h]

lemma planarMoment_two_zero_le_one {q : ℝ} (hq : 0 < q) :
    planarMoment (planarDensity q) 2 0 ≤ 1 := by
  have hF := isEvenLogConcaveDensity_planarDensity hq
  have hint : Integrable fun x : ℝ × ℝ => x.1 ^ 2 * x.2 ^ 0 * planarDensity q x := by
    simpa using hF.integrable_sq_fst
  rw [← hF.integral_eq_one]
  refine integral_mono hint hF.integrable fun x => ?_
  simp only [pow_zero, mul_one]
  by_cases h : |x.1| < 1
  · have h1 : x.1 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x.1]
    nlinarith [planarDensity_nonneg q x]
  · rw [planarDensity_eq_zero_of_fst (not_lt.1 h)]
    simp

lemma planarMoment_zero_two_le_one {q : ℝ} (hq : 0 < q) :
    planarMoment (planarDensity q) 0 2 ≤ 1 := by
  have hF := isEvenLogConcaveDensity_planarDensity hq
  have hint : Integrable fun x : ℝ × ℝ => x.1 ^ 0 * x.2 ^ 2 * planarDensity q x := by
    simpa using hF.integrable_sq_snd
  rw [← hF.integral_eq_one]
  refine integral_mono hint hF.integrable fun x => ?_
  simp only [pow_zero, one_mul]
  by_cases h : |x.2| < 1
  · have h1 : x.2 ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x.2]
    nlinarith [planarDensity_nonneg q x]
  · rw [planarDensity_eq_zero_of_snd (not_lt.1 h)]
    simp

/-- `Var(Y) ≥ 1/128`: on `|z| ≤ 1/2`, `1/2 ≤ y ≤ 3/4` the density is at least `1/8`. -/
lemma planarMoment_zero_two_ge {q : ℝ} (hq : 4 ≤ q) :
    1 / 128 ≤ planarMoment (planarDensity q) 0 2 := by
  have hq0 : 0 < q := by linarith
  have hF := isEvenLogConcaveDensity_planarDensity hq0
  have hk := half_le_kq hq0
  have hint : Integrable fun x : ℝ × ℝ => x.1 ^ 0 * x.2 ^ 2 * planarDensity q x := by
    simpa using hF.integrable_sq_snd
  set R : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (1 / 2) (3 / 4) with hR
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hvol : (volume : Measure (ℝ × ℝ)).real R = 1 / 4 := by
    rw [hR, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc,
      Real.volume_real_Icc]
    norm_num
  have hind : Integrable (R.indicator fun _ : ℝ × ℝ => (1 : ℝ) / 32) :=
    (continuousOn_const.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).integrable_indicator hRm
  have hsq : 2 ≤ √q := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq
  have hpt : ∀ x, R.indicator (fun _ : ℝ × ℝ => (1 : ℝ) / 32) x ≤
      x.1 ^ 0 * x.2 ^ 2 * planarDensity q x := by
    intro x
    by_cases hx : x ∈ R
    swap
    · rw [indicator_of_notMem hx]
      have := planarDensity_nonneg q x
      positivity
    rw [indicator_of_mem hx]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    have hz : |x.1| ≤ 1 / 2 := abs_le.2 ⟨h1, h2⟩
    have hy : |x.2| = x.2 := abs_of_nonneg (by linarith)
    have hδ : delta q x.1 ≤ 1 / 2 := by
      rw [delta_le_iff hq0 (by linarith)]
      nlinarith
    have hF' : 1 / 8 ≤ planarDensity q x := by
      rw [planarDensity, ite_eq_left (by linarith : |x.1| < 1)]
      have h5 : max |x.2| (delta q x.1) ≤ 3 / 4 := max_le (by rw [hy]; exact h4) (by linarith)
      have h6 : (1 : ℝ) / 4 ≤ max 0 (1 - max |x.2| (delta q x.1)) :=
        le_max_of_le_right (by linarith)
      have hk' : (1 : ℝ) / 2 ≤ 2 / (volume (body q)).toReal := hk
      nlinarith
    have h7 : (1 : ℝ) / 4 ≤ x.2 ^ 2 := by nlinarith
    simp only [pow_zero, one_mul]
    nlinarith
  calc (1 : ℝ) / 128 = ∫ x, R.indicator (fun _ : ℝ × ℝ => (1 : ℝ) / 32) x := by
        rw [integral_indicator_const _ hRm, hvol]
        norm_num
    _ ≤ planarMoment (planarDensity q) 0 2 := integral_mono hind hint hpt

/-! ### Convexity along the line -/

/-- The density of `Z - t Y` is that of `Z + t Y`, by the symmetry `y ↦ -y`. -/
lemma lineDensity_planarDensity_neg (q t : ℝ) :
    lineDensity (planarDensity q) (-t) = lineDensity (planarDensity q) t := by
  funext z
  simp only [lineDensity]
  rw [← integral_neg_eq_self]
  congr 1
  funext y
  have e : z - -t * -y = z - t * y := by ring
  rw [e, planarDensity_neg_snd]

/-- An even convex function is minimal at the origin. -/
lemma lineConvex_zero_le {q c : ℝ} (h : LineConvex q c (planarDensity q)) (t : ℝ) :
    entropyPow q (lineDensity (planarDensity q) 0) -
        c * stdDev (lineDensity (planarDensity q) 0) ≤
      entropyPow q (lineDensity (planarDensity q) t) -
        c * stdDev (lineDensity (planarDensity q) t) := by
  have h1 := h.2 (mem_univ t) (mem_univ (-t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, lineDensity_planarDensity_neg] at h1
  have e : (1 : ℝ) / 2 * t + 1 / 2 * -t = 0 := by ring
  rw [e] at h1
  linarith

/-! ### The upper bound -/

/-- **The three-dimensional example.** For `q ≥ 4`, every deficit constant `c` for the uniform
law on `K_q` satisfies `c ≤ 212992 e¹² / q²`. -/
theorem deficitConst_le {q : ℝ} (hq : 4 ≤ q) {c : ℝ}
    (hc : IsDeficitConstFor q c (uniformDensity (body q))) :
    c ≤ 212992 * Real.exp 12 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hE := Real.exp_pos 12
  have hf := (body_isSymmConvexBody hq0).isEvenLogConcaveDensityOn
  have hF := isEvenLogConcaveDensity_planarDensity hq0
  have hLC : LineConvex q c (planarDensity q) :=
    hc.lineConvex hf hq0 linearIndependent_single_fin_three (measurable_planarDensity q) hF
      (law_planarDensity hq0)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact hc0.trans (by positivity)
  -- a small slope `t > 0`
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 4 * (1 + √q) ^ 2 * t ≤ 1 ∧
      104 * Real.exp 12 * t ^ 2 ≤ 1 := by
    set D := 4 * (1 + √q) ^ 2 + 104 * Real.exp 12 with hD
    have hρ : 0 ≤ 4 * (1 + √q) ^ 2 := by positivity
    have hD1 : 1 ≤ D := by nlinarith [Real.add_one_le_exp (12 : ℝ)]
    have hD0 : 0 < D := by linarith
    refine ⟨1 / D, by positivity, by rw [div_le_one hD0]; exact hD1, ?_, ?_⟩
    · rw [mul_one_div, div_le_one hD0]
      linarith
    · have h1 : (1 / D) ^ 2 ≤ 1 / D := by
        rw [div_pow, one_pow]
        exact div_le_div_of_nonneg_left zero_le_one hD0 (by nlinarith)
      calc 104 * Real.exp 12 * (1 / D) ^ 2 ≤ 104 * Real.exp 12 * (1 / D) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hD0]
            linarith
  have hmin := lineConvex_zero_le hLC t
  have hNt := entropyPow_lineDensity_le hq ht0.le ht2 ht3
  have hN0 := entropyPow_lineDensity_zero_le hq
  -- standard deviations
  set a := planarMoment (planarDensity q) 2 0 with ha
  set b := planarMoment (planarDensity q) 0 2 with hb
  have hσt : stdDev (lineDensity (planarDensity q) t) = √(a + t ^ 2 * b) := by
    rw [hF.stdDev_lineDensity, planarMoment_one_one hq0]
    congr 1
    ring
  have hσ0 : stdDev (lineDensity (planarDensity q) 0) = √a := by
    rw [hF.stdDev_lineDensity]
    congr 1
    ring
  have ha0 : 0 < a := hF.planarMoment_two_zero_pos
  have ha1 : a ≤ 1 := planarMoment_two_zero_le_one hq0
  have hb0 : 1 / 128 ≤ b := planarMoment_zero_two_ge hq
  have hb1 : b ≤ 1 := planarMoment_zero_two_le_one hq0
  have ht2' : 0 < t ^ 2 := pow_pos ht0 2
  have ht21 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have htb : 0 ≤ t ^ 2 * b := mul_nonneg ht2'.le (by linarith)
  have htb1 : t ^ 2 * b ≤ 1 := by nlinarith
  have hσ : t ^ 2 * b ≤ 3 * (√(a + t ^ 2 * b) - √a) := by
    have h1 : √a ≤ 1 := Real.sqrt_le_one.2 ha1
    have h2 : √(a + t ^ 2 * b) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : √a ≤ √(a + t ^ 2 * b) := Real.sqrt_le_sqrt (by linarith)
    have h4 : √(a + t ^ 2 * b) ^ 2 = a + t ^ 2 * b := Real.sq_sqrt (by linarith)
    have h5 : √a ^ 2 = a := Real.sq_sqrt ha0.le
    nlinarith [Real.sqrt_nonneg a]
  rw [hσt, hσ0] at hmin
  set N0 := entropyPow q (lineDensity (planarDensity q) 0) with hN0def
  set Nt := entropyPow q (lineDensity (planarDensity q) t) with hNtdef
  have hpos : 0 ≤ 104 * Real.exp 12 * t ^ 2 / (q * (q - 1)) := by positivity
  have h6 : c * (√(a + t ^ 2 * b) - √a) ≤ 416 * Real.exp 12 * t ^ 2 / (q * (q - 1)) := by
    have h := mul_le_mul_of_nonneg_right hN0 hpos
    have e : 4 * (104 * Real.exp 12 * t ^ 2 / (q * (q - 1))) =
        416 * Real.exp 12 * t ^ 2 / (q * (q - 1)) := by ring
    nlinarith
  have h7 : c * (t ^ 2 * b) ≤ 3 * (416 * Real.exp 12 * t ^ 2 / (q * (q - 1))) := by
    have h := mul_le_mul_of_nonneg_left hσ hc0.le
    linarith
  have h8 : c * t ^ 2 / 128 ≤ c * (t ^ 2 * b) := by
    nlinarith [mul_pos hc0 ht2']
  have h9 : c ≤ 159744 * Real.exp 12 / (q * (q - 1)) := by
    have e : 3 * (416 * Real.exp 12 * t ^ 2 / (q * (q - 1))) * 128 =
        159744 * Real.exp 12 / (q * (q - 1)) * t ^ 2 := by ring
    have h : c * t ^ 2 ≤ 159744 * Real.exp 12 / (q * (q - 1)) * t ^ 2 := by linarith
    exact le_of_mul_le_mul_right h ht2'
  calc c ≤ 159744 * Real.exp 12 / (q * (q - 1)) := h9
    _ ≤ 212992 * Real.exp 12 / q ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (mul_pos hE hq0).le (sub_nonneg.2 hq)]

end ThreeDim

end BNT
