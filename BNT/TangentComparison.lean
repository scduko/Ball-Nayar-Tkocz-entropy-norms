/-
# Section 4.4: comparison with the central section

For a nice density `G`, `r > 0`, `γ ∈ ℝ`, put `b = m(r) - γ r`, `x = log (p(0)/p(r))`,
`v = M(r)/p(r)`. Then `-r S_γ'(r)/p(r) ≥ (x - 2) b² + (x - 3/2) v`.

Proof (paper): the one-sided moments `H_±(z,t) = ∫ (±(y - γ z) + t)₊² G(z,y) dy` are
log-concave in `(z,t)` (Prékopa), so `log H_±` lies below its tangent plane at `(r, 0)`.
Evaluating at `(0, θ_±)` with `θ_± = √u_±` and using Jensen `H_±(0,t) ≥ p(0) t²` for `t ≥ 0`
gives `-r ∂_z H_±(r,0)/p(r) ≥ (x-1) u_± - η_±²`, where `u_± = E[(±V)₊²]`, `η_± = E[(±V)₊]` for
`V` distributed as the sheared section at `r` (mean `b`, variance `v`). Summing and using
`u₊ + u₋ = v + b²`, `η₊² + η₋² ≤ v/2 + b²` gives the claim.

In the formalization the tangent-plane inequality is used along the segment
`s ↦ (r - s r, s θ)` only (`segMom`, see `BNT/TangentComparison/OneSided.lean`).
-/
import BNT.TangentComparison.OneSided

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The final algebra of Section 4.4. -/
lemma tangent_algebra {x pr P₁ P₂ γ r Hp Hm Ep Em Dp Dm : ℝ} (hpr : 0 < pr) (hHp : 0 ≤ Hp)
    (hHm : 0 ≤ Hm) (Tp : x * Hp ≤ Dp + Real.sqrt (Hp / pr) * Ep)
    (Tm : x * Hm ≤ Dm + Real.sqrt (Hm / pr) * Em)
    (F1 : Hp + Hm = P₂ - 2 * γ * r * P₁ + γ ^ 2 * r ^ 2 * pr)
    (F2 : Ep - Em = 2 * (P₁ - γ * r * pr))
    (F3 : (Ep + Em) / (2 * pr) * (Ep + Em) ≤ Hp + Hm + ((Ep + Em) / (2 * pr)) ^ 2 * pr) :
    (x - 2) * (P₁ / pr - γ * r) ^ 2 + (x - 3 / 2) * ((P₂ - P₁ ^ 2 / pr) / pr) ≤
      (Dp + Dm) / pr := by
  have amgm : ∀ H E : ℝ, 0 ≤ H → Real.sqrt (H / pr) * E ≤ H + E ^ 2 / (4 * pr) := by
    intro H E hH
    have ht := Real.sq_sqrt (div_nonneg hH hpr.le)
    generalize Real.sqrt (H / pr) = t at ht ⊢
    have hH' : H = pr * t ^ 2 := by rw [ht]; field_simp
    rw [hH', ← sub_nonneg]
    have : pr * t ^ 2 + E ^ 2 / (4 * pr) - t * E = (2 * pr * t - E) ^ 2 / (4 * pr) := by
      field_simp; ring
    rw [this]; positivity
  have hp := amgm Hp Ep hHp
  have hm := amgm Hm Em hHm
  have hR : (Ep + Em) ^ 2 / (4 * pr) ≤ Hp + Hm := by
    have e1 : (Ep + Em) / (2 * pr) * (Ep + Em) = 2 * ((Ep + Em) ^ 2 / (4 * pr)) := by
      field_simp; ring
    have e2 : ((Ep + Em) / (2 * pr)) ^ 2 * pr = (Ep + Em) ^ 2 / (4 * pr) := by
      field_simp; ring
    linarith
  have hQ : Ep ^ 2 / (4 * pr) + Em ^ 2 / (4 * pr) =
      ((Ep + Em) ^ 2 / (4 * pr) + (Ep - Em) ^ 2 / (4 * pr)) / 2 := by
    field_simp; ring
  have hW : (Ep - Em) ^ 2 / (4 * pr) = pr * (P₁ / pr - γ * r) ^ 2 := by
    rw [F2]; field_simp; ring
  have hS : Hp + Hm = pr * ((P₂ - P₁ ^ 2 / pr) / pr) + pr * (P₁ / pr - γ * r) ^ 2 := by
    rw [F1]; field_simp; ring
  rw [le_div_iff₀ hpr]
  generalize (P₁ / pr - γ * r) = b at *
  generalize ((P₂ - P₁ ^ 2 / pr) / pr) = v at *
  generalize (Ep + Em) ^ 2 / (4 * pr) = R at *
  generalize (Ep - Em) ^ 2 / (4 * pr) = W at *
  have hx : x * Hp + x * Hm = x * (pr * v + pr * b ^ 2) := by rw [← mul_add, hS]
  linarith

namespace IsNiceDensity

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

/-- The tangent-line inequality for one sign `σ`: with `H = H_σ(r,0)`, `E = ∂_t H_σ(r,0)`,
`D = -r ∂_z H_σ(r,0)` and `θ = √(H/p(r))`, we get `x H ≤ D + θ E`. -/
lemma tangent_step {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁)
    (hG₁d : ∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) ∧
      |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2))
    (γ r σ : ℝ) (hσ : σ ≠ 0) :
    Real.log (secMoment G 0 0 / secMoment G 0 r) *
        (∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y)) ≤
      (∫ y, (2 * max (σ * (y - γ * r)) 0 * (σ * γ * r) * G (r, y) -
          r * ((max (σ * (y - γ * r)) 0) ^ 2 * G₁ (r, y)))) +
        Real.sqrt ((∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y)) / secMoment G 0 r) *
          (∫ y, 2 * max (σ * (y - γ * r)) 0 * G (r, y)) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.sqrt ((∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y)) /
      secMoment G 0 r) := ⟨_, rfl⟩
  rw [← hθ]
  have hpr := hG.secMoment_zero_pos r
  have hp0 := hG.secMoment_zero_pos 0
  have hK0 : segMom G γ r σ θ 0 = ∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y) :=
    segMom_zero γ r σ θ
  have hH : 0 < ∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y) := by
    rw [← hK0]; exact hG.segMom_pos γ r σ θ 0 hσ
  have hθ0 : 0 ≤ θ := hθ ▸ Real.sqrt_nonneg _
  have hK1 := hG.segMom_one_ge γ r σ θ hθ0
  -- derivative at `s = 0`
  obtain ⟨hint0, -⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r σ 0
  obtain ⟨-, hder⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r σ θ
  simp only [zero_mul, add_zero] at hint0
  rw [integral_add hint0 ((hG.integrable_maxLin σ (γ * r) r).const_mul θ),
    integral_const_mul] at hder
  -- tangent line of the concave function `log ∘ segMom`
  have hcc := concaveOn_log_of_isLogConcave (hG.isLogConcave_segMom γ r σ θ)
    (fun s => hG.segMom_pos γ r σ θ s hσ)
  have hlogd := hder.log (hG.segMom_pos γ r σ θ 0 hσ).ne'
  have hsl := hcc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hlogd
  rw [slope_def_field, hK0] at hsl
  simp only [sub_zero, div_one] at hsl
  generalize hHd : (∫ y, (max (σ * (y - γ * r)) 0) ^ 2 * G (r, y)) = H at *
  generalize (∫ y, 2 * max (σ * (y - γ * r)) 0 * G (r, y)) = E at *
  generalize (∫ y, (2 * max (σ * (y - γ * r)) 0 * (σ * γ * r) * G (r, y) -
          r * ((max (σ * (y - γ * r)) 0) ^ 2 * G₁ (r, y)))) = D at *
  generalize segMom G γ r σ θ 1 = K1 at *
  have hθ2 : θ ^ 2 = H / secMoment G 0 r := by rw [hθ]; exact Real.sq_sqrt (div_nonneg hH.le hpr.le)
  have hθpos : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.2 (div_pos hH hpr)
  have hlog1 : Real.log (θ ^ 2 * secMoment G 0 0) ≤ Real.log K1 :=
    Real.log_le_log (by positivity) hK1
  have hlogeq : Real.log (θ ^ 2 * secMoment G 0 0) =
      Real.log H + Real.log (secMoment G 0 0 / secMoment G 0 r) := by
    rw [hθ2, ← Real.log_mul hH.ne' (div_pos hp0 hpr).ne']
    congr 1
    field_simp
  have h : Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ (D + θ * E) / H := by linarith
  rw [le_div_iff₀ hH] at h
  linarith

/-- `D₊ + D₋ = -r S_γ'(r)`. -/
lemma deriv_sum {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁)
    (hG₁d : ∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) ∧
      |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2))
    (γ r : ℝ) :
    (∫ y, (2 * max (1 * (y - γ * r)) 0 * (1 * γ * r) * G (r, y) -
          r * ((max (1 * (y - γ * r)) 0) ^ 2 * G₁ (r, y)))) +
      (∫ y, (2 * max (-1 * (y - γ * r)) 0 * (-1 * γ * r) * G (r, y) -
          r * ((max (-1 * (y - γ * r)) 0) ^ 2 * G₁ (r, y)))) =
      -r * deriv (shearMoment G γ) r := by
  obtain ⟨-, hdp⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r 1 0
  obtain ⟨-, hdm⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r (-1) 0
  simp only [zero_mul, add_zero] at hdp hdm
  have hsum := hdp.add hdm
  have hfun : segMom G γ r 1 0 + segMom G γ r (-1) 0 =
      fun s => shearMoment G γ (r - s * r) := funext fun s => hG.segMom_add γ r s
  rw [hfun] at hsum
  have hS : HasDerivAt (shearMoment G γ) (deriv (shearMoment G γ) r) (r - 0 * r) := by
    rw [zero_mul, sub_zero]; exact (hG.differentiable_shearMoment γ r).hasDerivAt
  have hz : HasDerivAt (fun s : ℝ => r - s * r) (-r) 0 :=
    (hasDerivAt_mul_const r).const_sub r
  have hcomp := hS.comp (0 : ℝ) hz
  have := hsum.unique hcomp
  linarith

/-- **Comparison with the central section** (Section 4.4):
`-r S_γ'(r)/p(r) ≥ (x - 2) b² + (x - 3/2) v`. -/
lemma tangent_comparison {r : ℝ} (hr : 0 < r) (γ : ℝ) :
    (Real.log (secMoment G 0 0 / secMoment G 0 r) - 2) *
        (condMean (secMoment G 0) (secMoment G 1) r - γ * r) ^ 2 +
      (Real.log (secMoment G 0 0 / secMoment G 0 r) - 3 / 2) *
        (centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r / secMoment G 0 r) ≤
      -r * deriv (shearMoment G γ) r / secMoment G 0 r := by
  have _ := hr
  obtain ⟨G₁, hG₁c, hG₁d, C, c, hc, hb⟩ := hG.exists_joint_bound
  have Tp := hG.tangent_step hG₁c hG₁d hc hb γ r 1 one_ne_zero
  have Tm := hG.tangent_step hG₁c hG₁d hc hb γ r (-1) (by norm_num)
  have hsum := hG.deriv_sum hG₁c hG₁d hc hb γ r
  have F1 := hG.integral_maxSq_add (γ * r) r
  rw [hG.integral_sq_shift] at F1
  unfold shearMoment at F1
  have F2 := hG.integral_maxLin_sub γ r
  have F3 := hG.integral_cs γ r (((∫ y, 2 * max (1 * (y - γ * r)) 0 * G (r, y)) +
    (∫ y, 2 * max (-1 * (y - γ * r)) 0 * G (r, y))) / (2 * secMoment G 0 r))
  have hHp : 0 ≤ ∫ y, (max (1 * (y - γ * r)) 0) ^ 2 * G (r, y) :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hG.pos _).le
  have hHm : 0 ≤ ∫ y, (max (-1 * (y - γ * r)) 0) ^ 2 * G (r, y) :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hG.pos _).le
  rw [← hsum]
  unfold condMean centMoment
  exact tangent_algebra (hG.secMoment_zero_pos r) hHp hHm Tp Tm F1 F2 F3

end IsNiceDensity

end BNT
