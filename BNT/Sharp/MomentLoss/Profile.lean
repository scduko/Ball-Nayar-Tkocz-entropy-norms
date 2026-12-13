/-
# Profiles: one-sided first moments as functions of the shift

In the proof of Lemma 6.1 the one-sided first moments `A(s) = ∫ (y - s)₊ f(y) dy` of a section
`f` enter only through the relations `A' = -P`, `P' = -f` (with `P(s) = ∫_{y > s} f` the tail
mass), the bound `0 ≤ f ≤ 1`, a lower bound `c ≤ P(0)` and a Lipschitz bound for `f` near `0`.
We collect these in the structure `IsProfile` and prove the consequences used later: `A` is
positive and strictly decreasing, the second order expansion of `A` at `0` with a cubic remainder,
and the corresponding third order expansion of the inverse function of `A` near the level `A(0)`.
-/
import Mathlib

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace MomentLoss

/-- If `h 0 = 0` and `h' ≥ 0` on `[0, σ]`, then `h ≥ 0` on `[0, σ]`. -/
lemma nonneg_of_hasDerivAt_nonneg {h h' : ℝ → ℝ} {σ : ℝ}
    (hd : ∀ s ∈ Icc 0 σ, HasDerivAt h (h' s) s) (h0 : h 0 = 0)
    (hn : ∀ s ∈ Icc 0 σ, 0 ≤ h' s) : ∀ s ∈ Icc 0 σ, 0 ≤ h s := by
  intro s hs
  have hmono : MonotoneOn h (Icc 0 σ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 σ)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)
  have := hmono (left_mem_Icc.2 (hs.1.trans hs.2)) hs hs.1
  rwa [h0] at this

/-- If `h 0 = 0` and `|h'| ≤ K sⁿ` on `[0, σ]`, then `|h| ≤ K sⁿ⁺¹/(n+1)` on `[0, σ]`. -/
lemma abs_le_of_hasDerivAt_abs_le {h h' : ℝ → ℝ} {σ K : ℝ} (n : ℕ)
    (hd : ∀ s ∈ Icc 0 σ, HasDerivAt h (h' s) s) (h0 : h 0 = 0)
    (hb : ∀ s ∈ Icc 0 σ, |h' s| ≤ K * s ^ n) :
    ∀ s ∈ Icc 0 σ, |h s| ≤ K * s ^ (n + 1) / (n + 1) := by
  have hpow : ∀ s : ℝ, HasDerivAt (fun s => K * s ^ (n + 1) / (n + 1)) (K * s ^ n) s := by
    intro s
    have := ((hasDerivAt_pow (n + 1) s).const_mul K).div_const ((n : ℝ) + 1)
    convert this using 1
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    field_simp
  intro s hs
  have h1 := nonneg_of_hasDerivAt_nonneg (h := fun s => K * s ^ (n + 1) / (n + 1) - h s)
    (h' := fun s => K * s ^ n - h' s) (fun x hx => (hpow x).sub (hd x hx)) (by simp [h0])
    (fun x hx => sub_nonneg.2 ((le_abs_self _).trans (hb x hx))) s hs
  have h2 := nonneg_of_hasDerivAt_nonneg (h := fun s => K * s ^ (n + 1) / (n + 1) + h s)
    (h' := fun s => K * s ^ n + h' s) (fun x hx => (hpow x).add (hd x hx)) (by simp [h0])
    (fun x hx => by have := neg_abs_le (h' x); have := hb x hx; linarith) s hs
  rw [abs_le]
  constructor <;> linarith

/-- Inverting the expansion `v = P τ - g₀ τ²/2 + O(τ³)` to third order:
`τ = v/P + g₀ v²/(2P³) + O(v³)`. -/
lemma inverse_expansion {c P g₀ τ v : ℝ} (hc : 0 < c) (hP : c ≤ P) (hg0 : 0 ≤ g₀)
    (hg1 : g₀ ≤ 1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ c / 2) (hv : v ≤ c ^ 2 / 4)
    (h : |v - P * τ + g₀ * τ ^ 2 / 2| ≤ 2 / c * τ ^ 3 / 6) :
    |τ - v / P - g₀ * v ^ 2 / (2 * P ^ 3)| ≤ 7 / c ^ 5 * v ^ 3 := by
  have hP0 : 0 < P := hc.trans_le hP
  obtain ⟨x, hx⟩ : ∃ x, x = v / P := ⟨_, rfl⟩
  have hvx : v = P * x := by rw [hx]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = 2 / c * τ ^ 3 / 6 := ⟨_, rfl⟩
  have hk' : 3 * c * k = τ ^ 3 := by rw [hk]; field_simp; ring
  rw [← hk, hvx, abs_le] at h
  have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have hτ3 : 0 ≤ τ ^ 3 := pow_nonneg hτ0 3
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  -- `τ ≤ 2x`
  have h1 : τ ^ 2 ≤ c / 2 * τ := by nlinarith
  have h2 : 12 * k ≤ c * τ := by
    have : τ ^ 3 ≤ c ^ 2 / 4 * τ := by nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hτ)]
    have : 3 * c * k ≤ c * (c * τ / 4) := by rw [hk']; linarith
    have := le_of_mul_le_mul_left (by linarith : c * (3 * k) ≤ c * (c * τ / 4)) hc
    linarith
  have h3 : P * τ ≤ P * (3 / 2 * x) := by
    have : g₀ * τ ^ 2 ≤ τ ^ 2 := mul_le_of_le_one_left hτ2 hg1
    have : c * τ ≤ P * τ := mul_le_mul_of_nonneg_right hP hτ0
    linarith [h.1]
  have hτx : τ ≤ 3 / 2 * x := le_of_mul_le_mul_left h3 hP0
  have hx0 : 0 ≤ x := by linarith
  have hxc : x ≤ c / 4 := by
    have : P * x ≤ P * (c / 4) := by
      rw [← hvx]
      have : c * (c / 4) ≤ P * (c / 4) := mul_le_mul_of_nonneg_right hP (by positivity)
      linarith
    exact le_of_mul_le_mul_left this hP0
  -- `|τ - x| ≤ (8/3) x² / c`
  have hτ2x : τ ^ 2 ≤ 9 / 4 * x ^ 2 := by nlinarith
  have hτ3x : τ ^ 3 ≤ 27 / 8 * x ^ 3 := by
    have : τ ^ 3 ≤ (3 / 2 * x) ^ 3 := pow_le_pow_left₀ hτ0 hτx 3
    linarith [this, show (3 / 2 * x) ^ 3 = 27 / 8 * x ^ 3 by ring]
  have hx3 : c * x ^ 3 ≤ c * (c / 4 * x ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith [sq_nonneg x]
  have hkx : c * k ≤ c * (9 / 32 * x ^ 2) := by
    have : 3 * c * k ≤ 27 / 8 * x ^ 3 := by rw [hk']; exact hτ3x
    have h4 : x ^ 3 ≤ c / 4 * x ^ 2 := le_of_mul_le_mul_left hx3 hc
    nlinarith
  have hkx' : k ≤ 9 / 32 * x ^ 2 := le_of_mul_le_mul_left hkx hc
  obtain ⟨e, he⟩ : ∃ e, e = τ - x := ⟨_, rfl⟩
  have hPe : |P * e| ≤ 3 / 2 * x ^ 2 := by
    have hg : g₀ * τ ^ 2 ≤ τ ^ 2 := mul_le_of_le_one_left hτ2 hg1
    have hg' : 0 ≤ g₀ * τ ^ 2 := mul_nonneg hg0 hτ2
    rw [he, abs_le]
    constructor <;> nlinarith [h.1, h.2]
  have he' : c * |e| ≤ 3 / 2 * x ^ 2 := by
    have : c * |e| ≤ P * |e| := mul_le_mul_of_nonneg_right hP (abs_nonneg e)
    rw [abs_mul, abs_of_pos hP0] at hPe
    linarith
  -- the target
  obtain ⟨T, hT⟩ : ∃ T, T = τ - x - g₀ * x ^ 2 / (2 * P) := ⟨_, rfl⟩
  have hgoal : τ - v / P - g₀ * v ^ 2 / (2 * P ^ 3) = T := by
    rw [hT, hvx]; field_simp
  rw [hgoal]
  have hPT : P * T = g₀ * (e * (τ + x)) / 2 - (P * x - P * τ + g₀ * τ ^ 2 / 2) := by
    rw [hT, he]; field_simp; ring
  have hcPT : c * |P * T| ≤ 9 / 2 * x ^ 3 + c * k := by
    have h5 : |g₀ * (e * (τ + x)) / 2| ≤ |e| * (5 / 4 * x) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg (by linarith : 0 ≤ τ + x),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : g₀ * (|e| * (τ + x)) ≤ 1 * (|e| * (5 / 2 * x)) :=
        mul_le_mul hg1 (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg e))
          (mul_nonneg (abs_nonneg e) (by linarith)) zero_le_one
      linarith
    have h6 : |P * x - P * τ + g₀ * τ ^ 2 / 2| ≤ k := abs_le.2 h
    have h7 : |P * T| ≤ |e| * (5 / 4 * x) + k := by
      rw [hPT]; exact (abs_sub _ _).trans (add_le_add h5 h6)
    have h8 : c * (|e| * (5 / 4 * x)) ≤ 3 / 2 * x ^ 2 * (5 / 4 * x) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he' (by positivity)
    have h13 := mul_le_mul_of_nonneg_left h7 hc.le
    have h14 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    linarith
  have hfin : c ^ 2 * |T| ≤ 7 * x ^ 3 := by
    have h9 : c * |T| ≤ |P * T| := by
      rw [abs_mul, abs_of_pos hP0]; exact mul_le_mul_of_nonneg_right hP (abs_nonneg T)
    have h10 : c * k ≤ 27 / 24 * x ^ 3 := by linarith
    have h11 := mul_le_mul_of_nonneg_left h9 hc.le
    have h12 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    linarith
  have hxv : c ^ 3 * x ^ 3 ≤ v ^ 3 := by
    have : c * x ≤ v := by rw [hvx]; exact mul_le_mul_of_nonneg_right hP hx0
    calc c ^ 3 * x ^ 3 = (c * x) ^ 3 := by ring
      _ ≤ v ^ 3 := pow_le_pow_left₀ (by positivity) this 3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc |T| * c ^ 5 = c ^ 3 * (c ^ 2 * |T|) := by ring
    _ ≤ c ^ 3 * (7 * x ^ 3) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 7 * (c ^ 3 * x ^ 3) := by ring
    _ ≤ 7 * v ^ 3 := by linarith

/-- A *profile*: a one-sided first moment `A`, its tail mass `P` and its density `g`, related by
`A' = -P`, `P' = -g`, with `0 ≤ g ≤ 1`, `P > 0`, `A → 0` at infinity, `A` integrable on
`(0, ∞)`, the lower bound `c ≤ P(0)`, and the Lipschitz bound `|g(v) - g(0)| ≤ (2/c) v` on
`[0, c/2]`. -/
structure IsProfile (A P g : ℝ → ℝ) (c : ℝ) : Prop where
  hasDerivAt_A : ∀ s, HasDerivAt A (-P s) s
  hasDerivAt_P : ∀ s, HasDerivAt P (-g s) s
  g_nonneg : ∀ s, 0 ≤ g s
  g_le_one : ∀ s, g s ≤ 1
  P_pos : ∀ s, 0 < P s
  tendsto_A : Tendsto A atTop (𝓝 0)
  integrableOn_A : IntegrableOn A (Ioi 0)
  c_pos : 0 < c
  c_le : c ≤ P 0
  lip : ∀ v ∈ Icc 0 (c / 2), |g v - g 0| ≤ 2 / c * v

namespace IsProfile

variable {A P g : ℝ → ℝ} {c : ℝ} (h : IsProfile A P g c)
include h

lemma strictAnti : StrictAnti A :=
  strictAnti_of_deriv_neg fun s => by
    rw [(h.hasDerivAt_A s).deriv]; exact neg_neg_of_pos (h.P_pos s)

lemma continuous : Continuous A :=
  continuous_iff_continuousAt.2 fun s => (h.hasDerivAt_A s).continuousAt

lemma pos (s : ℝ) : 0 < A s :=
  lt_of_le_of_lt (h.strictAnti.antitone.le_of_tendsto h.tendsto_A (s + 1))
    (h.strictAnti (lt_add_one s))

lemma antitone_P : Antitone P :=
  antitone_of_deriv_nonpos (fun s => (h.hasDerivAt_P s).differentiableAt) fun s => by
    rw [(h.hasDerivAt_P s).deriv]; exact neg_nonpos.2 (h.g_nonneg s)

/-- `P(s) ≥ P(0) - s` since `g ≤ 1`. -/
lemma sub_le_P {s : ℝ} (hs : 0 ≤ s) : P 0 - s ≤ P s := by
  have := nonneg_of_hasDerivAt_nonneg (h := fun t => P t - P 0 + t) (h' := fun t => -g t + 1)
    (σ := s) (fun t _ => ((h.hasDerivAt_P t).sub_const (P 0)).add (hasDerivAt_id' t)) (by simp)
    (fun t _ => by linarith [h.g_le_one t]) s (right_mem_Icc.2 hs)
  linarith

/-- `A(0) - A(s) ≤ P(0) s`. -/
lemma drop_le {s : ℝ} (hs : 0 ≤ s) : A 0 - A s ≤ P 0 * s := by
  have := nonneg_of_hasDerivAt_nonneg (h := fun t => A t - A 0 + P 0 * t)
    (h' := fun t => -P t + P 0 * 1) (σ := s)
    (fun t _ => ((h.hasDerivAt_A t).sub_const (A 0)).add
      ((hasDerivAt_id' t).const_mul (P 0))) (by simp)
    (fun t ht => by linarith [h.antitone_P ht.1]) s (right_mem_Icc.2 hs)
  linarith

/-- `A(0) - A(s) ≥ P(0) s - s²/2`. -/
lemma le_drop {s : ℝ} (hs : 0 ≤ s) : P 0 * s - s ^ 2 / 2 ≤ A 0 - A s := by
  have := nonneg_of_hasDerivAt_nonneg (h := fun t => A 0 - A t - P 0 * t + t ^ 2 / 2)
    (h' := fun t => P t - P 0 + t) (σ := s)
    (fun t _ => by
      have := (((h.hasDerivAt_A t).const_sub (A 0)).sub
        ((hasDerivAt_id' t).const_mul (P 0))).add (((hasDerivAt_id' t).pow 2).div_const 2)
      convert this using 1
      simp) (by simp)
    (fun t ht => by linarith [h.sub_le_P ht.1]) s (right_mem_Icc.2 hs)
  linarith

/-- The bathtub bound `A(0) > P(0)²/2`. -/
lemma sq_lt_apply_zero : P 0 ^ 2 / 2 < A 0 := by
  have := h.le_drop (h.P_pos 0).le
  have := h.pos (P 0)
  nlinarith

/-- Second order expansion of `A` at `0` with cubic remainder. -/
lemma taylor {s : ℝ} (hs : s ∈ Icc 0 (c / 2)) :
    |A 0 - A s - P 0 * s + g 0 * s ^ 2 / 2| ≤ 2 / c * s ^ 3 / 6 := by
  have hψ : ∀ t ∈ Icc 0 (c / 2),
      |P t - P 0 + g 0 * t| ≤ 2 / c * t ^ (1 + 1) / ((1 : ℕ) + 1) :=
    abs_le_of_hasDerivAt_abs_le (h := fun t => P t - P 0 + g 0 * t)
      (h' := fun t => -g t + g 0 * 1) 1
      (fun t _ => ((h.hasDerivAt_P t).sub_const (P 0)).add
        ((hasDerivAt_id' t).const_mul (g 0)))
      (by simp) (fun t ht => by
        have := h.lip t ht
        rw [abs_sub_comm] at this
        rw [pow_one]
        convert this using 2
        ring)
  have hφ := abs_le_of_hasDerivAt_abs_le (h := fun t => A 0 - A t - P 0 * t + g 0 * t ^ 2 / 2)
      (h' := fun t => P t - P 0 + g 0 * t) (K := 2 / c / 2) 2
      (fun t _ => by
        have := (((h.hasDerivAt_A t).const_sub (A 0)).sub
          ((hasDerivAt_id' t).const_mul (P 0))).add
          ((((hasDerivAt_id' t).pow 2).const_mul (g 0)).div_const 2)
        convert this using 1
        simp; ring) (by simp)
      (fun t ht => by
        have := hψ t ht
        convert this using 1
        push_cast; ring) s hs
  convert hφ using 1
  push_cast; ring

/-- Third order expansion of the inverse function of `A` below the level `A(0)`: if
`A(τ) = A(0) - v` with `τ ≥ 0` and `v ≤ c²/4`, then
`τ = v/P(0) + g(0) v²/(2 P(0)³) + O(v³)`. -/
lemma level_expansion {v τ : ℝ} (hv : v ≤ c ^ 2 / 4) (hτ : 0 ≤ τ) (hA : A τ = A 0 - v) :
    |τ - v / P 0 - g 0 * v ^ 2 / (2 * P 0 ^ 3)| ≤ 7 / c ^ 5 * v ^ 3 := by
  have hc := h.c_pos
  have hτc : τ ≤ c / 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := h.strictAnti hlt
    have h2 := h.le_drop (s := c / 2) (by positivity)
    have h3 : c * (c / 2) ≤ P 0 * (c / 2) := mul_le_mul_of_nonneg_right h.c_le (by positivity)
    nlinarith [pow_pos hc 2]
  have ht := h.taylor ⟨hτ, hτc⟩
  rw [hA] at ht
  refine inverse_expansion hc h.c_le (h.g_nonneg 0) (h.g_le_one 0) hτ hτc hv ?_
  convert ht using 2
  ring

end IsProfile

end MomentLoss

end BNT
