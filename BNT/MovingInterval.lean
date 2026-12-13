/-
# Section 4.3: moving an interval across the origin

For a nice density `G`, `r > 0` and `γ ∈ ℝ`, with `b = m(r) - γ r` and `μ_r = ∫₀ʳ p`:
`S_γ'(r) ≤ 2 p(r)² b² / μ_r`.

Proof (paper): let `U_r` be uniform on `[-r, r]`, independent of `(Z, Y)`. The law of
`(Z + U_r, Y - γ Z)` is even and log-concave (Prékopa), and its section moments at `t`
(times `2r`) are `W_k(t) = ∫_{t-r}^{t+r} Q_k` where `Q_k(z) = ∫ (y - γ z)^k G(z,y) dy`.
By Lemma 4.2 the function `𝓜 = W₂ - W₁²/W₀` is maximal at `t = 0`, so `𝓜''(0) ≤ 0`; and
`𝓜''(0) = 2 S_γ'(r) - 4 p(r)² b² / μ_r` since `W₀(0) = 2 μ_r`, `W₁(0) = 0`, `W₁'(0) = 2 p(r) b`,
`W₂''(0) = 2 S_γ'(r)`.
-/
import BNT.MovingInterval.Smoothing
import BNT.MovingInterval.Calculus

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace IsNiceDensity

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

/-- **Moving an interval across the origin** (Section 4.3):
`S_γ'(r) ≤ 2 p(r)² b² / μ_r` with `b = m(r) - γ r` and `μ_r = ∫₀ʳ p`. -/
lemma moving_interval {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    deriv (shearMoment G γ) r ≤
      2 * secMoment G 0 r ^ 2 * (condMean (secMoment G 0) (secMoment G 1) r - γ * r) ^ 2 /
        ∫ s in (0 : ℝ)..r, secMoment G 0 s := by
  have h0 : shearSec G γ 0 = secMoment G 0 := funext (shearSec_zero γ)
  have h1 : shearSec G γ 1 = fun z => secMoment G 1 z - γ * z * secMoment G 0 z :=
    funext (hG.shearSec_one γ)
  have h2 : shearSec G γ 2 = shearMoment G γ := funext (hG.shearSec_two γ)
  have hd0 := hG.differentiable_secMoment' 0
  have hd1 := hG.differentiable_secMoment' 1
  have hd2 := hG.differentiable_secMoment' 2
  have key := window_second_deriv (Q₀ := shearSec G γ 0) (Q₁ := shearSec G γ 1)
    (Q₂ := shearSec G γ 2) hr (by rw [h0]; exact hd0) (by rw [h1]; fun_prop)
    (by rw [h2]; unfold shearMoment; fun_prop) (fun z => by rw [h0]; exact hG.secMoment_zero_pos z)
    (fun z => by rw [h0]; exact hG.secMoment_zero_even z)
    (fun z => by rw [h1]; simp only [hG.secMoment_one_odd, hG.secMoment_zero_even]; ring)
    (fun z => by
      rw [h2]
      simp only [shearMoment, hG.secMoment_one_odd, hG.secMoment_zero_even,
        hG.secMoment_two_even]
      ring)
    (hG.movDens_central γ hr.le)
  rw [h0, h1, h2] at key
  refine key.trans (le_of_eq ?_)
  unfold condMean
  dsimp only
  have := (hG.secMoment_zero_pos r).ne'
  generalize ∫ s in (0 : ℝ)..r, secMoment G 0 s = μ
  generalize secMoment G 0 r = p at *
  generalize secMoment G 1 r = P at *
  field_simp

end IsNiceDensity

end BNT
