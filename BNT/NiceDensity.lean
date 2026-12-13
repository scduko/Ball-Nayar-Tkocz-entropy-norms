/-
# Nice planar densities: basic properties of section moments

The regularity class `IsNiceDensity` in which Section 4 is formalized (it contains every shear
of a regularized pair, `IsRegular.isNiceDensity_shear`), and the basic properties of the section
moments
`p = secMoment G 0`, `P₁ = secMoment G 1`, `P₂ = secMoment G 2` of a nice density.
-/
import BNT.CentralSection

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The qualitative regularity of a planar density under which Section 4 is formalized:
positive, even, log-concave,
continuous, with Gaussian decay of the density and of its continuous partial derivative in the
first variable. -/
structure IsNiceDensity (G : ℝ × ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < G x
  even : ∀ x, G (-x) = G x
  logConcave : IsLogConcave G
  continuous : Continuous G
  decay : ∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ × ℝ, G x ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2))
  deriv_fst : ∃ G₁ : ℝ × ℝ → ℝ, Continuous G₁ ∧
    (∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ x : ℝ × ℝ, |G₁ x| ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2))

/-- `S_γ(z) = ∫ (y - γ z)² G(z,y) dy`, written via section moments. -/
noncomputable def shearMoment (G : ℝ × ℝ → ℝ) (γ z : ℝ) : ℝ :=
  secMoment G 2 z - 2 * γ * z * secMoment G 1 z + γ ^ 2 * z ^ 2 * secMoment G 0 z

/-! ### Gaussian domination helpers -/

/-- The integrable dominating function `C ‖y^k e^{-c y²}‖`. -/
lemma integrable_gaussDom (k : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => C * ‖y ^ k * Real.exp (-c * y ^ 2)‖) := by
  have : Integrable (fun y : ℝ => y ^ k * Real.exp (-c * y ^ 2)) := by
    have hk : (-1 : ℝ) < (k : ℝ) := by have := k.cast_nonneg (α := ℝ); linarith
    simpa using integrable_rpow_mul_exp_neg_mul_sq hc hk
  exact this.norm.const_mul C

lemma norm_pow_mul_le_gaussDom {k : ℕ} {C c a y : ℝ} (h : |a| ≤ C * Real.exp (-c * y ^ 2)) :
    ‖y ^ k * a‖ ≤ C * ‖y ^ k * Real.exp (-c * y ^ 2)‖ := by
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc |y ^ k| * |a| ≤ |y ^ k| * (C * Real.exp (-c * y ^ 2)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = C * (|y ^ k| * Real.exp (-c * y ^ 2)) := by ring

/-- A planar Gaussian bound gives a Gaussian bound in the second variable, uniformly in the
first. -/
lemma gauss_bound_snd {f : ℝ × ℝ → ℝ} {C c : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ × ℝ, |f x| ≤ C * Real.exp (-c * (x.1 ^ 2 + x.2 ^ 2))) (z y : ℝ) :
    |f (z, y)| ≤ C * Real.exp (-c * y ^ 2) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h (0, 0))) (Real.exp_pos _)
  refine (h (z, y)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have := sq_nonneg z
  dsimp only
  nlinarith

/-- Log-concavity (multiplicative form) of a positive function gives concavity of its log. -/
lemma concaveOn_log_of_isLogConcave {f : ℝ → ℝ} (hf : IsLogConcave f) (hpos : ∀ x, 0 < f x) :
    ConcaveOn ℝ univ (fun x => Real.log (f x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hf.2 x y b hb (by linarith)
  have ha' : 1 - b = a := by linarith
  rw [ha'] at h
  simp only [smul_eq_mul] at h ⊢
  calc a * Real.log (f x) + b * Real.log (f y) = Real.log (f x ^ a * f y ^ b) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne'
          (Real.rpow_pos_of_pos (hpos y) b).ne', Real.log_rpow (hpos x), Real.log_rpow (hpos y)]
    _ ≤ Real.log (f (a * x + b * y)) :=
        Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hpos x) a)
          (Real.rpow_pos_of_pos (hpos y) b)) h

/-- The derivative of an even function vanishes at the origin. -/
lemma deriv_zero_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) : deriv f 0 = 0 := by
  have h := deriv_comp_neg f 0
  simp only [hf, neg_zero] at h
  linarith

/-- For a positive, differentiable, even, log-concave `f` on `ℝ`, `-f'/f ≥ 0` on `[0, ∞)`. -/
lemma logSlope_nonneg_of_even {f : ℝ → ℝ} (hf : IsLogConcave f) (hpos : ∀ x, 0 < f x)
    (hd : Differentiable ℝ f) (heven : ∀ x, f (-x) = f x) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ logSlope f s := by
  have hderiv : ∀ x, HasDerivAt (fun x => Real.log (f x)) (deriv f x / f x) x :=
    fun x => (hd x).hasDerivAt.log (hpos x).ne'
  have hanti := (concaveOn_log_of_isLogConcave hf hpos).antitoneOn_deriv
    (fun x _ => (hderiv x).differentiableAt)
  have h := hanti (mem_univ 0) (mem_univ s) hs
  rw [(hderiv 0).deriv, (hderiv s).deriv, deriv_zero_of_even heven, zero_div] at h
  unfold logSlope
  rw [neg_div]
  linarith

/-- FTC for the log-slope: `∫₀ʳ (-f'/f) = log (f 0 / f r)`. -/
lemma integral_logSlope {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, logSlope f s = Real.log (f 0 / f r) := by
  have hderiv : ∀ s, HasDerivAt (fun s => -Real.log (f s)) (logSlope f s) s := by
    intro s
    have := ((hd s).hasDerivAt.log (hpos s).ne').neg
    convert this using 1
    simp [logSlope, neg_div]
  have hcont : Continuous (logSlope f) :=
    hc.neg.div hd.continuous fun s => (hpos s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable _ _), Real.log_div (hpos 0).ne' (hpos r).ne']
  ring

/-- The upper half `L ≤ x` of equation (4.1), with `L ≥ 0`, for a general positive `C¹` function
whose log-slope is nonnegative on `[0, ∞)`. (The lower half `x/2 ≤ L` is
`SmallDrop.half_drop_le_avgDrop_of`.) -/
lemma avgDrop_le_drop_of {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) (ha : ∀ s, 0 ≤ s → 0 ≤ logSlope f s) {r : ℝ} (hr : 0 < r) :
    0 ≤ avgDrop (logSlope f) r ∧ avgDrop (logSlope f) r ≤ Real.log (f 0 / f r) := by
  have hac : Continuous (logSlope f) := hc.neg.div hd.continuous fun s => (hpos s).ne'
  have hI := integral_logSlope hpos hd hc r
  unfold avgDrop
  constructor
  · apply div_nonneg _ hr.le
    apply intervalIntegral.integral_nonneg hr.le
    intro s hs
    exact mul_nonneg hs.1 (ha s hs.1)
  · rw [div_le_iff₀ hr, ← hI]
    calc ∫ s in (0 : ℝ)..r, s * logSlope f s ≤ ∫ s in (0 : ℝ)..r, r * logSlope f s :=
          intervalIntegral.integral_mono_on hr.le
            ((continuous_id.mul hac).intervalIntegrable _ _)
            ((continuous_const.mul hac).intervalIntegrable _ _)
            (fun s hs => mul_le_mul_of_nonneg_right hs.2 (ha s hs.1))
      _ = (∫ s in (0 : ℝ)..r, logSlope f s) * r := by
          rw [intervalIntegral.integral_const_mul]; ring

/-- AM–GM on `[0, r]` for a general positive `C¹` function: the mean of `f(s)/f(r)` is at least
`e^{L(r)}`, the exponential of the mean of `log (f(s)/f(r))`. -/
lemma amgm_drop_of {f : ℝ → ℝ} (hpos : ∀ x, 0 < f x) (hd : Differentiable ℝ f)
    (hc : Continuous (deriv f)) {r : ℝ} (hr : 0 < r) :
    r * f r * Real.exp (avgDrop (logSlope f) r) ≤ ∫ s in (0 : ℝ)..r, f s := by
  have hac : Continuous (logSlope f) := hc.neg.div hd.continuous fun s => (hpos s).ne'
  obtain ⟨L, hL⟩ : ∃ L, L = avgDrop (logSlope f) r := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun s => Real.log (f s) - Real.log (f r) := ⟨_, rfl⟩
  have hu_cont : Continuous u := by
    rw [hu]; exact (hd.continuous.log fun s => (hpos s).ne').sub continuous_const
  have hderiv : ∀ s, HasDerivAt (fun s => s * u s) (u s - s * logSlope f s) s := by
    intro s
    have := (hasDerivAt_id s).mul (((hd s).hasDerivAt.log (hpos s).ne').sub_const
      (Real.log (f r)))
    rw [hu]
    convert this using 1
    · funext x
      simp only [Pi.mul_apply, id]
    · simp only [logSlope, id]
      field_simp
      ring
  have hsa : Continuous fun s => s * logSlope f s := continuous_id.mul hac
  have hIbp : ∫ s in (0 : ℝ)..r, (u s - s * logSlope f s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      ((hu_cont.sub hsa).intervalIntegrable _ _)]
    simp [hu]
  have hIu : ∫ s in (0 : ℝ)..r, u s = r * L := by
    rw [intervalIntegral.integral_sub (hu_cont.intervalIntegrable _ _)
      (hsa.intervalIntegrable _ _), sub_eq_zero] at hIbp
    rw [hIbp, hL]
    unfold avgDrop
    field_simp
  have hpt : ∀ s, f r * Real.exp L * (1 - L) + f r * Real.exp L * u s ≤ f s := by
    intro s
    have h1 := Real.add_one_le_exp (u s - L)
    have h2 : f s = f r * Real.exp (u s) := by
      rw [hu, Real.exp_sub, Real.exp_log (hpos s), Real.exp_log (hpos r)]
      field_simp [(hpos r).ne']
    have h3 : Real.exp (u s) = Real.exp L * Real.exp (u s - L) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2, h3]
    have h4 : 0 < f r * Real.exp L := mul_pos (hpos r) (Real.exp_pos L)
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le]
  calc r * f r * Real.exp L
        = ∫ s in (0 : ℝ)..r, (f r * Real.exp L * (1 - L) + f r * Real.exp L * u s) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hu_cont.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul, hIu, smul_eq_mul]
          ring
    _ ≤ ∫ s in (0 : ℝ)..r, f s :=
          intervalIntegral.integral_mono_on hr.le
            ((continuous_const.add (hu_cont.const_mul _)).intervalIntegrable _ _)
            (hd.continuous.intervalIntegrable _ _) (fun s _ => hpt s)

namespace IsNiceDensity

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

lemma exists_gauss_bound :
    ∃ C c : ℝ, 0 < c ∧ ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) := by
  obtain ⟨C, c, hc, h⟩ := hG.decay
  exact ⟨C, c, hc, gauss_bound_snd hc fun x => by rw [abs_of_pos (hG.pos x)]; exact h x⟩

lemma exists_deriv_bound : ∃ G₁ : ℝ × ℝ → ℝ, Continuous G₁ ∧
    (∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ z y, |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2) := by
  obtain ⟨G₁, hc, hd, C, c, hc', h⟩ := hG.deriv_fst
  exact ⟨G₁, hc, hd, C, c, hc', gauss_bound_snd hc' h⟩

lemma integrable_pow_mul (k : ℕ) (z : ℝ) : Integrable (fun y => y ^ k * G (z, y)) := by
  obtain ⟨C, c, hc, h⟩ := hG.exists_gauss_bound
  have hcont := hG.continuous
  exact Integrable.mono' (integrable_gaussDom k C hc)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y => norm_pow_mul_le_gaussDom (h z y))

/-- Differentiation under the integral sign: `P_k' (z) = ∫ y^k ∂₁G(z,y) dy`. -/
lemma hasDerivAt_secMoment {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁)
    (hG₁d : ∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) {C c : ℝ} (hc : 0 < c)
    (hG₁b : ∀ z y, |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2)) (k : ℕ) (z : ℝ) :
    HasDerivAt (secMoment G k) (∫ y, y ^ k * G₁ (z, y)) z := by
  have hcont := hG.continuous
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z y => y ^ k * G (z, y)) (F' := fun z y => y ^ k * G₁ (z, y)) (x₀ := z)
    (bound := fun y => C * ‖y ^ k * Real.exp (-c * y ^ 2)‖) (s := univ) univ_mem
    (Eventually.of_forall fun z' => (by fun_prop : Continuous _).aestronglyMeasurable)
    (hG.integrable_pow_mul k z) (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun y z' _ => norm_pow_mul_le_gaussDom (hG₁b z' y))
    (integrable_gaussDom k C hc)
    (ae_of_all _ fun y z' _ => (hG₁d z' y).const_mul (y ^ k))
  exact this.2

omit hG in
lemma continuous_integral_deriv {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁) {C c : ℝ} (hc : 0 < c)
    (hG₁b : ∀ z y, |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2)) (k : ℕ) :
    Continuous (fun z => ∫ y, y ^ k * G₁ (z, y)) :=
  continuous_of_dominated (bound := fun y => C * ‖y ^ k * Real.exp (-c * y ^ 2)‖)
    (fun z => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun z => ae_of_all _ fun y => norm_pow_mul_le_gaussDom (hG₁b z y))
    (integrable_gaussDom k C hc) (ae_of_all _ fun y => by fun_prop)

lemma differentiable_secMoment' (k : ℕ) : Differentiable ℝ (secMoment G k) := by
  obtain ⟨G₁, hc, hd, C, c, hc', h⟩ := hG.exists_deriv_bound
  exact fun z => (hG.hasDerivAt_secMoment hc hd hc' h k z).differentiableAt

lemma continuous_deriv_secMoment' (k : ℕ) : Continuous (deriv (secMoment G k)) := by
  obtain ⟨G₁, hc, hd, C, c, hc', h⟩ := hG.exists_deriv_bound
  have : deriv (secMoment G k) = fun z => ∫ y, y ^ k * G₁ (z, y) :=
    funext fun z => (hG.hasDerivAt_secMoment hc hd hc' h k z).deriv
  rw [this]
  exact continuous_integral_deriv hc hc' h k

lemma secMoment_neg (k : ℕ) (z : ℝ) : secMoment G k (-z) = (-1) ^ k * secMoment G k z := by
  have h := (integral_neg_eq_self (fun y => y ^ k * G (-z, y)) volume).symm
  unfold secMoment
  rw [h, ← integral_const_mul]
  congr 1
  funext y
  have := hG.even (z, y)
  simp only [Prod.neg_mk] at this
  rw [this, neg_pow]
  ring

lemma secMoment_zero_pos (z : ℝ) : 0 < secMoment G 0 z := by
  have hint := hG.integrable_pow_mul 0 z
  simp only [pow_zero, one_mul] at hint
  unfold secMoment
  simp only [pow_zero, one_mul]
  rw [integral_pos_iff_support_of_nonneg (fun y => (hG.pos _).le) hint]
  have : Function.support (fun y => G (z, y)) = univ := by
    ext y; simp [(hG.pos _).ne']
  rw [this]
  simp

lemma differentiable_secMoment {k : ℕ} (hk : k ≤ 2) : Differentiable ℝ (secMoment G k) := by
  have _ := hk
  exact hG.differentiable_secMoment' k

lemma continuous_deriv_secMoment {k : ℕ} (hk : k ≤ 2) : Continuous (deriv (secMoment G k)) := by
  have _ := hk
  exact hG.continuous_deriv_secMoment' k

lemma integrable_moment (z : ℝ) : Integrable (fun y => (1 + y ^ 2) * G (z, y)) := by
  have h := (hG.integrable_pow_mul 0 z).add (hG.integrable_pow_mul 2 z)
  convert h using 2 with y
  simp only [Pi.add_apply]
  ring

lemma secMoment_zero_even (z : ℝ) : secMoment G 0 (-z) = secMoment G 0 z := by
  simpa using hG.secMoment_neg 0 z

lemma secMoment_one_odd (z : ℝ) : secMoment G 1 (-z) = -secMoment G 1 z := by
  simpa using hG.secMoment_neg 1 z

lemma secMoment_two_even (z : ℝ) : secMoment G 2 (-z) = secMoment G 2 z := by
  simpa using hG.secMoment_neg 2 z

lemma isLogConcave_secMoment_zero : IsLogConcave (secMoment G 0) := by
  have h := hG.logConcave.integral_snd (fun z => by simpa using hG.integrable_pow_mul 0 z)
  convert h using 1
  funext z
  simp [secMoment]

lemma logSlope_secMoment_zero_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ logSlope (secMoment G 0) s :=
  logSlope_nonneg_of_even hG.isLogConcave_secMoment_zero hG.secMoment_zero_pos
    (hG.differentiable_secMoment' 0) hG.secMoment_zero_even hs

/-- `0 ≤ L(r) ≤ x(r) = log (p(0)/p(r))`: the upper half of equation (4.1). (The lower half
`x/2 ≤ L` is `SmallDrop.half_drop_le_avgDrop`.) -/
lemma avgDrop_le_drop {r : ℝ} (hr : 0 < r) :
    0 ≤ avgDrop (logSlope (secMoment G 0)) r ∧
      avgDrop (logSlope (secMoment G 0)) r ≤
        Real.log (secMoment G 0 0 / secMoment G 0 r) := by
  exact avgDrop_le_drop_of hG.secMoment_zero_pos (hG.differentiable_secMoment' 0)
    (hG.continuous_deriv_secMoment' 0) (fun s hs => hG.logSlope_secMoment_zero_nonneg hs) hr

/-- The arithmetic mean of `p(s)/p(r)` on `[0,r]` is at least its geometric mean `e^{L(r)}`. -/
lemma amgm_drop {r : ℝ} (hr : 0 < r) :
    r * secMoment G 0 r * Real.exp (avgDrop (logSlope (secMoment G 0)) r) ≤
      ∫ s in (0 : ℝ)..r, secMoment G 0 s := by
  exact amgm_drop_of hG.secMoment_zero_pos (hG.differentiable_secMoment' 0)
    (hG.continuous_deriv_secMoment' 0) hr

/-- Equation (4.3): `Q_r(b) = r (B - 2 b d + a b²)` for `γ = (m(r) - b)/r`. -/
lemma shear_quadratic {r : ℝ} (hr : 0 < r) (b : ℝ) :
    2 * b ^ 2 - r * deriv (shearMoment G ((condMean (secMoment G 0) (secMoment G 1) r - b) / r)) r /
        secMoment G 0 r =
      r * (momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r -
        2 * b * (deriv (condMean (secMoment G 0) (secMoment G 1)) r -
          condMean (secMoment G 0) (secMoment G 1) r / r) +
        logSlope (secMoment G 0) r * b ^ 2) := by
  have hpos := hG.secMoment_zero_pos r
  have hp := ((hG.differentiable_secMoment' 0) r).hasDerivAt
  have h1 := ((hG.differentiable_secMoment' 1) r).hasDerivAt
  have h2 := ((hG.differentiable_secMoment' 2) r).hasDerivAt
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (condMean (secMoment G 0) (secMoment G 1) r - b) / r := ⟨_, rfl⟩
  rw [← hγ]
  have hS : HasDerivAt (shearMoment G γ) (deriv (secMoment G 2) r -
      2 * γ * (secMoment G 1 r + r * deriv (secMoment G 1) r) +
      γ ^ 2 * (2 * r * secMoment G 0 r + r ^ 2 * deriv (secMoment G 0) r)) r := by
    have := (h2.sub (((hasDerivAt_id' r).const_mul (2 * γ)).mul h1)).add
      ((((hasDerivAt_id' r).pow 2).const_mul (γ ^ 2)).mul hp)
    convert this using 1
    · funext z
      simp only [shearMoment, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    · simp
      ring
  have hm : HasDerivAt (condMean (secMoment G 0) (secMoment G 1))
      ((deriv (secMoment G 1) r * secMoment G 0 r - secMoment G 1 r * deriv (secMoment G 0) r) /
        secMoment G 0 r ^ 2) r := h1.div hp hpos.ne'
  have hM : HasDerivAt (centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2))
      (deriv (secMoment G 2) r - (2 * secMoment G 1 r * deriv (secMoment G 1) r *
        secMoment G 0 r - secMoment G 1 r ^ 2 * deriv (secMoment G 0) r) /
        secMoment G 0 r ^ 2) r := by
    have := h2.sub ((h1.pow 2).div hp hpos.ne')
    convert this using 1
    · funext z
      simp [centMoment]
    · norm_num [Pi.pow_apply]
  rw [hS.deriv]
  unfold momSlope logSlope
  rw [hM.deriv, hm.deriv]
  unfold condMean at hγ ⊢
  subst hγ
  generalize deriv (secMoment G 0) r = p' at *
  generalize deriv (secMoment G 1) r = P₁' at *
  generalize deriv (secMoment G 2) r = P₂' at *
  generalize secMoment G 0 r = p at *
  generalize secMoment G 1 r = P₁ at *
  generalize secMoment G 2 r = P₂ at *
  field_simp
  ring

lemma centMoment_nonneg (z : ℝ) :
    0 ≤ centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) z := by
  have hp := hG.secMoment_zero_pos z
  obtain ⟨m, hm⟩ : ∃ m, m = secMoment G 1 z / secMoment G 0 z := ⟨_, rfl⟩
  have key : 0 ≤ ∫ y, (y - m) ^ 2 * G (z, y) :=
    integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hG.pos _).le
  have hfun : (fun y => (y - m) ^ 2 * G (z, y)) = fun y =>
      (y ^ 2 * G (z, y) - (2 * m) * (y ^ 1 * G (z, y))) + m ^ 2 * (y ^ 0 * G (z, y)) := by
    funext y; ring
  have i2 : Integrable (fun y => y ^ 2 * G (z, y)) := hG.integrable_pow_mul 2 z
  have i1 : Integrable (fun y => 2 * m * (y ^ 1 * G (z, y))) :=
    (hG.integrable_pow_mul 1 z).const_mul _
  have i0 : Integrable (fun y => m ^ 2 * (y ^ 0 * G (z, y))) :=
    (hG.integrable_pow_mul 0 z).const_mul _
  have i21 : Integrable (fun y => y ^ 2 * G (z, y) - 2 * m * (y ^ 1 * G (z, y))) := i2.sub i1
  have e1 := integral_add i21 i0
  have e2 := integral_sub i2 i1
  rw [hfun, e1, e2, integral_const_mul, integral_const_mul] at key
  have key' : 0 ≤ secMoment G 2 z - 2 * m * secMoment G 1 z + m ^ 2 * secMoment G 0 z := key
  clear key e1 e2 hfun i0 i1 i2 i21
  unfold centMoment
  subst hm
  generalize secMoment G 0 z = p at hp key' ⊢
  generalize secMoment G 1 z = P₁ at key' ⊢
  generalize secMoment G 2 z = P₂ at key' ⊢
  have : P₂ - 2 * (P₁ / p) * P₁ + (P₁ / p) ^ 2 * p = P₂ - P₁ ^ 2 / p := by
    field_simp
    ring
  linarith

end IsNiceDensity

end BNT
