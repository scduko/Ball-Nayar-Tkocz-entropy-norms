/-
# Section 4.3, analytic part: smoothing a nice density by a uniform interval

For a nice density `G`, `γ ∈ ℝ` and `r ≥ 0` we consider the planar function
`G'(t, y) = ∫ 1_{[t-r, t+r]}(z) G(z, y + γ z) dz`, which (up to the factor `2r`) is the density
of `(Z + U_r, Y - γ Z)` with `U_r` uniform on `[-r, r]` independent of `(Z, Y)`.
It is log-concave (Prékopa), even, has finite second moments on vertical lines, and its
section moments are `∫_{t-r}^{t+r} Q_k` with `Q_k(z) = ∫ (y - γ z)^k G(z, y) dy`.
-/
import BNT.NiceDensity

open MeasureTheory Real Set Filter Topology

namespace BNT

section LogConcaveIndicator

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The indicator function of a convex set is log-concave. -/
lemma isLogConcave_indicator_one {S : Set E} (hS : Convex ℝ S) :
    IsLogConcave (S.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x, fun x y θ h0 h1 => ?_⟩
  have hnn : ∀ w, 0 ≤ S.indicator (fun _ => (1 : ℝ)) w :=
    fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have : (1 - θ) • x + θ • y ∈ S := hS hx hy (by linarith) h0 (by ring)
      simp [hx, hy, this]
    · rw [Set.indicator_of_notMem hy, Real.zero_rpow h0'.ne', mul_zero]
      exact hnn _
  · rw [Set.indicator_of_notMem hx, Real.zero_rpow (by linarith), zero_mul]
    exact hnn _

end LogConcaveIndicator

/-- The integrand `((t, y), z) ↦ 1_{[t-r, t+r]}(z) G(z, y + γ z)`. -/
noncomputable def movInt (G : ℝ × ℝ → ℝ) (γ r : ℝ) (w : (ℝ × ℝ) × ℝ) : ℝ :=
  (Icc (w.1.1 - r) (w.1.1 + r)).indicator (fun _ => (1 : ℝ)) w.2 * G (w.2, w.1.2 + γ * w.2)

/-- The planar function `G'(t, y) = ∫ 1_{[t-r, t+r]}(z) G(z, y + γ z) dz`. -/
noncomputable def movDens (G : ℝ × ℝ → ℝ) (γ r : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ z, movInt G γ r (x, z)

/-- The sheared section moments `Q_k(z) = ∫ (y - γ z)^k G(z, y) dy`. -/
noncomputable def shearSec (G : ℝ × ℝ → ℝ) (γ : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∫ y, (y - γ * z) ^ k * G (z, y)

lemma movInt_eq (G : ℝ × ℝ → ℝ) (γ r : ℝ) (x : ℝ × ℝ) (z : ℝ) :
    movInt G γ r (x, z) = (Icc (x.1 - r) (x.1 + r)).indicator (fun z => G (z, x.2 + γ * z)) z := by
  by_cases hz : z ∈ Icc (x.1 - r) (x.1 + r)
  · simp [movInt, Set.indicator_of_mem hz]
  · simp [movInt, Set.indicator_of_notMem hz]

lemma isLogConcave_movInt {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G) (γ r : ℝ) :
    IsLogConcave (movInt G γ r) := by
  have hS : Convex ℝ {w : (ℝ × ℝ) × ℝ | w.2 ∈ Icc (w.1.1 - r) (w.1.1 + r)} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx.1 ha
    have h2 := mul_le_mul_of_nonneg_left hx.2 ha
    have h3 := mul_le_mul_of_nonneg_left hy.1 hb
    have h4 := mul_le_mul_of_nonneg_left hy.2 hb
    have h5 : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    constructor <;> nlinarith
  have h1 : IsLogConcave (fun w : (ℝ × ℝ) × ℝ =>
      (Icc (w.1.1 - r) (w.1.1 + r)).indicator (fun _ => (1 : ℝ)) w.2) := by
    have := isLogConcave_indicator_one hS
    convert this using 1
    funext w
    rfl
  have h2 : IsLogConcave (fun w : (ℝ × ℝ) × ℝ => G (w.2, w.1.2 + γ * w.2)) := by
    refine ⟨fun w => hlc.nonneg _, fun a b θ h0 h1 => ?_⟩
    have := hlc.2 (a.2, a.1.2 + γ * a.2) (b.2, b.1.2 + γ * b.2) θ h0 h1
    convert this using 2
    ext
    · simp
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
  exact h1.mul h2

namespace IsNiceDensity

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

lemma integrable_movInt (γ r : ℝ) (x : ℝ × ℝ) : Integrable (fun z => movInt G γ r (x, z)) := by
  have : (fun z => movInt G γ r (x, z)) =
      (Icc (x.1 - r) (x.1 + r)).indicator (fun z => G (z, x.2 + γ * z)) :=
    funext fun z => movInt_eq G γ r x z
  rw [this]
  have hc : Continuous fun z => G (z, x.2 + γ * z) := by
    have := hG.continuous
    fun_prop
  exact hc.integrableOn_Icc.integrable_indicator measurableSet_Icc

lemma isLogConcave_movDens (γ r : ℝ) : IsLogConcave (movDens G γ r) :=
  IsLogConcave.integral_snd (f := movInt G γ r) (isLogConcave_movInt hG.logConcave γ r)
    (hG.integrable_movInt γ r)

lemma movDens_even (γ r : ℝ) (x : ℝ × ℝ) : movDens G γ r (-x) = movDens G γ r x := by
  obtain ⟨a, b⟩ := x
  unfold movDens
  rw [← integral_neg_eq_self (fun z => movInt G γ r ((a, b), z))]
  congr 1
  funext z
  have he := hG.even (z, -b + γ * z)
  simp only [Prod.neg_mk] at he
  have hm : z ∈ Icc (-a - r) (-a + r) ↔ -z ∈ Icc (a - r) (a + r) := by
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [movInt, Prod.neg_mk]
  by_cases hz : z ∈ Icc (-a - r) (-a + r)
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hm.1 hz), ← he]
    have : -(-b + γ * z) = b + γ * -z := by ring
    rw [this]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (hm.2 h))]
    simp

/-- Joint integrability of `(y, z) ↦ y^k 1_{[t-r,t+r]}(z) G(z, y + γ z)`. -/
lemma integrable_movInt_prod (γ r : ℝ) (k : ℕ) (t : ℝ) :
    Integrable (fun q : ℝ × ℝ => q.1 ^ k * movInt G γ r ((t, q.1), q.2))
      (volume.prod volume) := by
  obtain ⟨C, c, hc, hdec⟩ := hG.decay
  have hC : 0 ≤ C := by
    have := (hG.pos (0, 0)).le.trans (hdec (0, 0))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  obtain ⟨R, hR⟩ : ∃ R, R = |t| + |r| := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * Real.exp (c * γ ^ 2 * R ^ 2) := ⟨_, rfl⟩
  have hc2 : 0 < c / 2 := half_pos hc
  have hf1 := integrable_gaussDom k C' hc2
  have hf2 : Integrable ((Icc (t - r) (t + r)).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine (hf1.mul_prod hf2).mono' ?_ (ae_of_all _ fun q => ?_)
  · have hm : Measurable (fun q : ℝ × ℝ => q.1 ^ k * movInt G γ r ((t, q.1), q.2)) := by
      simp only [movInt]
      have hGm := hG.continuous.measurable
      refine (measurable_fst.pow_const k).mul
        ((((measurable_const.indicator measurableSet_Icc).comp measurable_snd)).mul ?_)
      exact hGm.comp (by fun_prop)
    exact hm.aestronglyMeasurable
  · obtain ⟨y, z⟩ := q
    dsimp only
    by_cases hz : z ∈ Icc (t - r) (t + r)
    · rw [Set.indicator_of_mem hz, mul_one]
      apply norm_pow_mul_le_gaussDom
      simp only [movInt]
      rw [Set.indicator_of_mem hz, one_mul, abs_of_pos (hG.pos _)]
      refine (hdec _).trans ?_
      rw [hC', mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      dsimp only
      have hz2 : z ^ 2 ≤ R ^ 2 := by
        have : |z| ≤ R := by
          rw [hR, abs_le]
          obtain ⟨h1, h2⟩ := hz
          constructor <;> linarith [le_abs_self t, neg_abs_le t, le_abs_self r, neg_abs_le r]
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have key : y ^ 2 / 2 - γ ^ 2 * R ^ 2 ≤ z ^ 2 + (y + γ * z) ^ 2 := by
        nlinarith [sq_nonneg (y + 2 * γ * z), mul_le_mul_of_nonneg_left hz2 (sq_nonneg γ),
          sq_nonneg z]
      have := mul_le_mul_of_nonneg_left key hc.le
      nlinarith
    · rw [Set.indicator_of_notMem hz, mul_zero]
      simp [movInt, Set.indicator_of_notMem hz]

lemma integrable_pow_movDens (γ r : ℝ) (k : ℕ) (t : ℝ) :
    Integrable (fun y => y ^ k * movDens G γ r (t, y)) := by
  have := (hG.integrable_movInt_prod γ r k t).integral_prod_left
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [movDens]
  rw [integral_const_mul]

lemma integrable_moment_movDens (γ r : ℝ) (t : ℝ) :
    Integrable (fun y => (1 + y ^ 2) * movDens G γ r (t, y)) := by
  have h := (hG.integrable_pow_movDens γ r 0 t).add (hG.integrable_pow_movDens γ r 2 t)
  convert h using 2 with y
  simp only [Pi.add_apply]
  ring

/-- The section moments of `G'` are integrals of the sheared section moments of `G`. -/
lemma secMoment_movDens (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (t : ℝ) :
    secMoment (movDens G γ r) k t = ∫ z in (t - r)..(t + r), shearSec G γ k z := by
  unfold secMoment
  calc ∫ y, y ^ k * movDens G γ r (t, y)
      = ∫ y, ∫ z, y ^ k * movInt G γ r ((t, y), z) := by
        congr 1
        funext y
        rw [movDens, integral_const_mul]
    _ = ∫ z, ∫ y, y ^ k * movInt G γ r ((t, y), z) :=
        integral_integral_swap (f := fun y z => y ^ k * movInt G γ r ((t, y), z))
          (hG.integrable_movInt_prod γ r k t)
    _ = ∫ z, (Icc (t - r) (t + r)).indicator (shearSec G γ k) z := by
        congr 1
        funext z
        by_cases hz : z ∈ Icc (t - r) (t + r)
        · rw [Set.indicator_of_mem hz]
          simp only [movInt, Set.indicator_of_mem hz, one_mul]
          rw [shearSec, ← integral_add_right_eq_self (fun y => (y - γ * z) ^ k * G (z, y))
            (γ * z)]
          simp only [add_sub_cancel_right]
        · rw [Set.indicator_of_notMem hz]
          simp [movInt, Set.indicator_of_notMem hz]
    _ = ∫ z in (t - r)..(t + r), shearSec G γ k z := by
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (by linarith)]

omit hG in
lemma shearSec_zero (γ : ℝ) (z : ℝ) : shearSec G γ 0 z = secMoment G 0 z := by
  simp [shearSec, secMoment]

lemma shearSec_one (γ : ℝ) (z : ℝ) :
    shearSec G γ 1 z = secMoment G 1 z - γ * z * secMoment G 0 z := by
  unfold shearSec secMoment
  have hfun : (fun y => (y - γ * z) ^ 1 * G (z, y)) =
      fun y => y ^ 1 * G (z, y) - (γ * z) * (y ^ 0 * G (z, y)) := by
    funext y; ring
  rw [hfun, integral_sub (hG.integrable_pow_mul 1 z) ((hG.integrable_pow_mul 0 z).const_mul _),
    integral_const_mul]

lemma shearSec_two (γ : ℝ) (z : ℝ) : shearSec G γ 2 z = shearMoment G γ z := by
  unfold shearSec shearMoment secMoment
  have hfun : (fun y => (y - γ * z) ^ 2 * G (z, y)) = fun y =>
      (y ^ 2 * G (z, y) - (2 * γ * z) * (y ^ 1 * G (z, y))) +
        (γ ^ 2 * z ^ 2) * (y ^ 0 * G (z, y)) := by
    funext y; ring
  have i2 : Integrable (fun y => y ^ 2 * G (z, y)) := hG.integrable_pow_mul 2 z
  have i1 : Integrable (fun y => 2 * γ * z * (y ^ 1 * G (z, y))) :=
    (hG.integrable_pow_mul 1 z).const_mul _
  have i0 : Integrable (fun y => γ ^ 2 * z ^ 2 * (y ^ 0 * G (z, y))) :=
    (hG.integrable_pow_mul 0 z).const_mul _
  have i21 : Integrable (fun y => y ^ 2 * G (z, y) - 2 * γ * z * (y ^ 1 * G (z, y))) :=
    i2.sub i1
  rw [hfun, integral_add i21 i0, integral_sub i2 i1, integral_const_mul,
    integral_const_mul]

/-- **Lemma 4.2 applied to the smoothed density**: with `W_k(t) = ∫_{t-r}^{t+r} Q_k`, the function
`W₂ - W₁²/W₀` is maximal at `t = 0`. -/
lemma movDens_central (γ : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (∫ z in (t - r)..(t + r), shearSec G γ 2 z) -
        (∫ z in (t - r)..(t + r), shearSec G γ 1 z) ^ 2 /
          (∫ z in (t - r)..(t + r), shearSec G γ 0 z) ≤
      (∫ z in (0 - r)..(0 + r), shearSec G γ 2 z) -
        (∫ z in (0 - r)..(0 + r), shearSec G γ 1 z) ^ 2 /
          (∫ z in (0 - r)..(0 + r), shearSec G γ 0 z) := by
  have h := central_section (G := movDens G γ r) (hG.isLogConcave_movDens γ r)
    (hG.movDens_even γ r) (hG.integrable_moment_movDens γ r) t
  simp only [centMoment, hG.secMoment_movDens γ hr] at h
  exact h

end IsNiceDensity

end BNT
