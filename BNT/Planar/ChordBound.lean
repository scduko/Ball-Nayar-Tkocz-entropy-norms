/-
# Eliminating the chord midpoints (Section 8.2)

A one-dimensional inequality: for a concave upper boundary `g` with nonincreasing slope `a` and
half-chord `ℓ(z) = (g(z) + g(-z))/2` vanishing at `±R`, the covariance of the boundary slopes
satisfies `-Cov_w(g', f') ≥ (E_w |ℓ'|)²` for the weight `w = ℓ^q / ∫ ℓ^q`. Since
`∫₀^R ℓ^q (-ℓ') = ℓ(0)^{q+1}/(q+1)`, the right side is `(ℓ(0)^{q+1} / ((q+1) ∫₀^R ℓ^q))²`.
This is (8.4).

The upper slope is `g'(z) = a(z)` and the lower slope is `f'(z) = a(-z)`. Folding the integrals
onto `[0, R]`, where `u(z) = a(-z)` is nondecreasing and `v(z) = a(z)` is nonincreasing, the
weight `w = ℓ^q` being even, the inequality `-Cov_w(g', f') ≥ (E_w |ℓ'|)²` becomes
`(∫₀^R w) (∫₀^R w u v) ≤ (∫₀^R w u) (∫₀^R w v)`, which is Chebyshev's integral inequality. This
is the bound `Var_w(m') ≤ Var_w(|ℓ'|)` of the paper, since `m' = (u + v)/2` and
`|ℓ'| = (u - v)/2` on `[0, R]`.
-/
import BNT.Planar.ChordBody

open MeasureTheory Real Set

namespace BNT

namespace ChordAux.SlopeData

variable {R : ℝ} {a g : ℝ → ℝ}

/-- The exact integral `∫₀^R ℓ^q ℓ' = -ℓ(0)^{q+1}/(q+1)`, where `ℓ' = (a(z) - a(-z))/2` almost
everywhere. -/
lemma integral_rpow_mul_slope (hS : SlopeData R a g) {q : ℝ} (hq : 0 < q) :
    ∫ z in (0 : ℝ)..R, halfChord g z ^ q * ((a z - a (-z)) / 2) =
      -(g 0 ^ (q + 1) / (q + 1)) := by
  set σ : ℝ → ℝ := fun z => (a z - a (-z)) / 2 with hσ
  have hσanti : Antitone σ := fun x y h => by
    simp only [hσ]; linarith [hS.anti h, hS.anti (neg_le_neg h)]
  have hσint : ∀ x y, IntervalIntegrable σ volume x y := fun x y => hσanti.intervalIntegrable
  have hℓ : halfChord g = fun u => g 0 + ∫ s in (0 : ℝ)..u, σ s := funext hS.halfChord_eq
  -- `ℓ` is differentiable at the continuity points of the slope
  have hderiv : ∀ x, ContinuousAt σ x → HasDerivAt (halfChord g) (σ x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, σ s) (σ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hσint 0 x)
        hσanti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hx
    rw [hℓ]
    exact h1.const_add (g 0)
  have hq1 : q + 1 ≠ 0 := by linarith
  have hF : ∀ x ∈ Ioo 0 R \ {x | ¬ContinuousAt σ x},
      HasDerivAt (fun z => halfChord g z ^ (q + 1) / (q + 1)) (halfChord g x ^ q * σ x) x := by
    rintro x ⟨-, hxc⟩
    have hxc' : ContinuousAt σ x := not_not.1 hxc
    have h := ((hderiv x hxc').rpow_const (p := q + 1) (Or.inr (by linarith))).div_const (q + 1)
    convert h using 1
    rw [add_sub_cancel_right]
    field_simp
  have hcont : ContinuousOn (fun z => halfChord g z ^ (q + 1) / (q + 1)) (Icc 0 R) :=
    ((hS.continuous_halfChord.rpow_const fun _ => Or.inr (by linarith)).div_const _).continuousOn
  have hint : IntervalIntegrable (fun z => halfChord g z ^ q * σ z) volume 0 R :=
    (hσint 0 R).continuousOn_mul
      (hS.continuous_halfChord.rpow_const fun _ => Or.inr hq.le).continuousOn
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ hS.R_pos.le
    hσanti.countable_not_continuousAt hcont hF hint
  rw [h, hS.halfChord_R, halfChord_zero, Real.zero_rpow hq1]
  ring

/-- The chord bound (8.4) for global slope data. -/
theorem chord_covariance_bound (hS : SlopeData R a g) {q : ℝ} (hq : 0 < q) :
    (g 0 ^ (q + 1) / ((q + 1) * ∫ r in (0 : ℝ)..R, halfChord g r ^ q)) ^ 2 ≤
      ((∫ z in (-R)..R, halfChord g z ^ q * a z) / ∫ z in (-R)..R, halfChord g z ^ q) ^ 2 -
        (∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z))) /
          ∫ z in (-R)..R, halfChord g z ^ q := by
  have hR := hS.R_pos
  set w : ℝ → ℝ := fun z => halfChord g z ^ q with hw
  have hwc : Continuous w := hS.continuous_halfChord.rpow_const fun _ => Or.inr hq.le
  have hwe : ∀ z, w (-z) = w z := fun z => by simp only [hw, halfChord_neg]
  have hmono : Monotone fun z => a (-z) := fun x y h => hS.anti (neg_le_neg h)
  -- integrability
  have i1 : ∀ x y, IntervalIntegrable w volume x y := fun x y => hwc.intervalIntegrable x y
  have i2 : ∀ x y, IntervalIntegrable (fun z => w z * a z) volume x y := fun x y =>
    (hS.intervalIntegrable x y).continuousOn_mul hwc.continuousOn
  have i3 : ∀ x y, IntervalIntegrable (fun z => w z * a (-z)) volume x y := fun x y =>
    (hmono.intervalIntegrable (μ := volume) (a := x) (b := y)).continuousOn_mul hwc.continuousOn
  have i4 : ∀ x y, IntervalIntegrable (fun z => w z * (a z * a (-z))) volume x y := fun x y =>
    (intervalIntegrable_mul_comp_neg hS.anti x y).continuousOn_mul hwc.continuousOn
  set A := ∫ z in (0 : ℝ)..R, w z with hA
  set U := ∫ z in (0 : ℝ)..R, w z * a (-z) with hU
  set V := ∫ z in (0 : ℝ)..R, w z * a z with hV
  set Q := ∫ z in (0 : ℝ)..R, w z * (a z * a (-z)) with hQ
  -- folding onto `[0, R]`
  have hD : ∫ z in (-R)..R, w z = 2 * A := by
    rw [integral_neg_self_eq hR.le (i1 _ _)]
    simp_rw [hwe]
    rw [hA, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have hN : ∫ z in (-R)..R, w z * a z = U + V := by
    rw [integral_neg_self_eq hR.le (i2 _ _)]
    simp_rw [hwe]
    rw [intervalIntegral.integral_add (i2 _ _) (i3 _ _)]
    ring
  have hP : ∫ z in (-R)..R, w z * (a z * a (-z)) = 2 * Q := by
    rw [integral_neg_self_eq hR.le (i4 _ _)]
    simp_rw [hwe, neg_neg]
    rw [hQ, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun z _ => by ring
  -- the exact integral of `ℓ^q |ℓ'|`
  have hF : g 0 ^ (q + 1) / (q + 1) = (U - V) / 2 := by
    have h := hS.integral_rpow_mul_slope hq
    have e : ∫ z in (0 : ℝ)..R, w z * ((a z - a (-z)) / 2) = (V - U) / 2 := by
      have e' : ∀ z, w z * ((a z - a (-z)) / 2) = (w z * a z - w z * a (-z)) / 2 :=
        fun z => by ring
      simp_rw [e']
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (i2 _ _) (i3 _ _)]
    rw [e] at h
    linarith
  -- Chebyshev's inequality
  have hC : A * Q ≤ U * V := by
    have e4 : (fun z => w z * (a (-z) * a z)) = fun z => w z * (a z * a (-z)) :=
      funext fun z => by ring
    have h := chebyshev_integral_anti (w := w) (u := fun z => a (-z)) (v := a) hR.le
      (fun z hz => rpow_nonneg (hS.halfChord_nonneg ⟨by linarith [hz.1], hz.2⟩) q)
      (hmono.monotoneOn _) (hS.anti.antitoneOn _) (i1 _ _) (i3 _ _) (i2 _ _)
      (by rw [e4]; exact i4 _ _)
    rw [e4] at h
    exact h
  have hApos : 0 < A :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (i1 _ _)
      (fun z hz => rpow_pos_of_pos (hS.halfChord_pos ⟨by linarith [hz.1], hz.2⟩) q) hR
  -- algebra
  rw [hD, hN, hP]
  have e1 : g 0 ^ (q + 1) / ((q + 1) * A) = (U - V) / 2 / A := by rw [← hF, div_div]
  rw [e1]
  have key : ((U + V) / (2 * A)) ^ 2 - 2 * Q / (2 * A) - ((U - V) / 2 / A) ^ 2 =
      (U * V - A * Q) / A ^ 2 := by
    field_simp
    ring
  have hnn : 0 ≤ (U * V - A * Q) / A ^ 2 := div_nonneg (by linarith) (by positivity)
  linarith

end ChordAux.SlopeData

/-- **The chord bound (8.4).** -/
theorem chord_covariance_bound {q : ℝ} (hq : 0 < q) {R : ℝ} (hR : 0 < R) {a g : ℝ → ℝ}
    (ha : AntitoneOn a (Icc (-R) R))
    (hg : ∀ z ∈ Icc (-R) R, g z = g 0 + ∫ s in (0 : ℝ)..z, a s)
    (hend : g R + g (-R) = 0) (h0 : 0 < g 0) :
    (g 0 ^ (q + 1) / ((q + 1) * ∫ r in (0 : ℝ)..R, halfChord g r ^ q)) ^ 2 ≤
      ((∫ z in (-R)..R, halfChord g z ^ q * a z) / ∫ z in (-R)..R, halfChord g z ^ q) ^ 2 -
        (∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z))) /
          ∫ z in (-R)..R, halfChord g z ^ q := by
  obtain ⟨a', g', hS, ha', hg'⟩ := ChordAux.exists_slopeData hR ha hg hend h0
  have h := hS.chord_covariance_bound hq
  have hz0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hsub1 : ∀ z ∈ uIcc (-R) R, z ∈ Icc (-R) R := by
    rw [uIcc_of_le (by linarith)]; exact fun z hz => hz
  have hsub2 : ∀ z ∈ uIcc 0 R, z ∈ Icc (-R) R := by
    rw [uIcc_of_le hR.le]; exact fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hneg : ∀ z ∈ Icc (-R) R, -z ∈ Icc (-R) R := fun z hz =>
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have e1 : ∫ r in (0 : ℝ)..R, halfChord g' r ^ q = ∫ r in (0 : ℝ)..R, halfChord g r ^ q :=
    intervalIntegral.integral_congr fun z hz => by
      simp only [ChordAux.halfChord_congr hg' (hsub2 z hz)]
  have e2 : ∫ z in (-R)..R, halfChord g' z ^ q * a' z =
      ∫ z in (-R)..R, halfChord g z ^ q * a z :=
    intervalIntegral.integral_congr fun z hz => by
      simp only [ChordAux.halfChord_congr hg' (hsub1 z hz), ha' z (hsub1 z hz)]
  have e3 : ∫ z in (-R)..R, halfChord g' z ^ q = ∫ z in (-R)..R, halfChord g z ^ q :=
    intervalIntegral.integral_congr fun z hz => by
      simp only [ChordAux.halfChord_congr hg' (hsub1 z hz)]
  have e4 : ∫ z in (-R)..R, halfChord g' z ^ q * (a' z * a' (-z)) =
      ∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z)) :=
    intervalIntegral.integral_congr fun z hz => by
      simp only [ChordAux.halfChord_congr hg' (hsub1 z hz), ha' z (hsub1 z hz),
        ha' (-z) (hneg z (hsub1 z hz))]
  rw [hg' 0 hz0, e1, e2, e3, e4] at h
  exact h

end BNT
