/-
# The curvature criterion (Proposition 5.1), with an arbitrary constant

`BNT.IsCurvatureConst q c` says that `N_q - c σ` is convex along the line of projections of every
regularized pair. As in Proposition 5.1, this gives the deficit bound (1.3) with constant `c` for
every centrally symmetric log-concave law in every dimension
(`BNT.IsCurvatureConst.isDeficitConst`). Conversely a deficit constant for a given law makes
`N_{q,X} - c σ_X` convex (`BNT.IsDeficitConstFor.convexOn`).

The proofs follow those of `BNT.convexOn_entropyPow_sub_stdDev`, `BNT.entropyPow_deficit` and
`BNT.IsEvenLogConcaveDensityOn.entropyNorm_deficit`, which are the case `c = deficitConst q`.
The collinear case needs `c σ(Z) ≤ N_q(Z)` for a one-dimensional even log-concave `Z`
(`BNT.IsCurvatureConst.mul_stdDev_le`). We obtain it from convexity along the lines of
`(Z, Z')` with `Z'` an independent copy: with `φ(t) = N_q(Z + t Z') - c σ(Z + t Z')`, convex and
even, homogeneity gives `φ(t) = t φ(1/t) ≥ t φ(0)` for `t > 0`, and `φ(0) ≥ 0` follows by
continuity at `0`.
-/
import BNT.BestConst.Defs

open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace

namespace BNT

/-! ### Planar pairs -/

/-- A curvature constant gives convexity along the lines of every even log-concave pair
(approximation by regularized pairs, as in Proposition 5.1). -/
theorem IsCurvatureConst.lineConvex {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q)
    {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) : LineConvex q c F :=
  ConvexOn.of_tendsto ((eventually_isRegular_regSeq hF).mono fun j hj => h (regSeq F j) hj)
    fun t => (tendsto_entropyPow_regSeq hF hq t).sub
      ((DefMain.tendsto_stdDev_regSeq hF t).const_mul c)

/-- The pair deficit (5.4) from convexity along the line through `Z` and `Y`. -/
theorem pair_deficit_of_lineConvex {q c : ℝ} {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F)
    (h : LineConvex q c (vshear F)) :
    c * (stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y)) -
        stdDev (fun s => ∫ y, F (s - y, y))) ≤
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y)) -
        entropyPow q (fun s => ∫ y, F (s - y, y)) := by
  have hconv : ConvexOn ℝ univ (fun t => entropyPow q (lineDensity (vshear F) t) -
      c * stdDev (lineDensity (vshear F) t)) := h
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have e0 : lineDensity (vshear F) 0 = fun z => ∫ y, F (z, y) := funext (lineDensity_vshear_zero F)
  have e1 : lineDensity (vshear F) 1 = fun y => ∫ z, F (z, y) := funext (lineDensity_vshear_one F)
  have eh : lineDensity (vshear F) (1 / 2) = fun s => 2 * lineDensity F 1 (2 * s) :=
    funext lineDensity_vshear_half'
  have eS : lineDensity F 1 = fun s => ∫ y, F (s - y, y) := by
    funext s; simp only [lineDensity, one_mul]
  rw [e0, e1, eh, DefMain.entropyPow_scale_two hF, DefMain.stdDev_scale _ two_pos, eS] at h
  linarith

/-- The pair deficit (5.4) with an arbitrary curvature constant. -/
theorem IsCurvatureConst.pair_deficit {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q)
    {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) :
    c * (stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y)) -
        stdDev (fun s => ∫ y, F (s - y, y))) ≤
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y)) -
        entropyPow q (fun s => ∫ y, F (s - y, y)) :=
  pair_deficit_of_lineConvex hF (h.lineConvex hq hF.vshear')

namespace Generic

/-- The change of variables `y ↦ (z - y) / t`: `Z + t Y = t (Y + Z / t)`, so the density of
`Z + t Y` is the rescaled density of `Y + Z / t`. -/
lemma lineDensity_eq_scale_swap (F : ℝ × ℝ → ℝ) {t : ℝ} (ht : t ≠ 0) (z : ℝ) :
    lineDensity F t z = |t|⁻¹ * lineDensity (fun x => F x.swap) t⁻¹ (t⁻¹ * z) := by
  simp only [lineDensity, Prod.swap_prod_mk]
  have h1 : ∀ y, F (y, t⁻¹ * z - t⁻¹ * y) = (fun u => F (z - t * u, u)) (t⁻¹ * (z - y)) := by
    intro y
    simp only
    congr 1
    ext
    · simp only
      field_simp
      ring
    · simp only
      ring
  simp_rw [h1]
  rw [integral_sub_left_eq_self (fun y => (fun u => F (z - t * u, u)) (t⁻¹ * y)) volume z,
    Measure.integral_comp_mul_left (fun u => F (z - t * u, u)) t⁻¹, inv_inv, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 ht), one_mul]

/-- The line densities of an even log-concave pair are even log-concave densities. -/
lemma isEvenDensity_lineDensity {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    HigherDim.IsEvenDensity (lineDensity F t) :=
  ⟨(hF.lineDensity_isLogConcave t).measurable, hF.lineDensity_isLogConcave t,
    hF.integrable_lineDensity t, hF.integral_lineDensity t, hF.lineDensity_even t⟩

/-- `σ(c Z) = |c| σ(Z)` for an even density. -/
lemma stdDev_scale_abs {p : ℝ → ℝ} (hp : HigherDim.IsEvenDensity p) {c : ℝ} (hc : c ≠ 0) :
    stdDev (fun s => |c|⁻¹ * p (c⁻¹ * s)) = |c| * stdDev p := by
  have hd : 0 < |c|⁻¹ := inv_pos.2 (abs_pos.2 hc)
  have e : (fun s => |c|⁻¹ * p (c⁻¹ * s)) = fun s => |c|⁻¹ * p (|c|⁻¹ * s) := by
    funext s
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h, inv_neg]
      congr 1
      rw [neg_mul, hp.even]
    · rw [abs_of_pos h]
  rw [e, DefMain.stdDev_scale p hd, div_inv_eq_mul, mul_comm]

/-- Homogeneity along the lines of a pair: `φ(t) = |t| φ'(1/t)` for `t ≠ 0`, where
`φ(t) = N_q(Z + t Y) - c σ(Z + t Y)` and `φ'(s) = N_q(Y + s Z) - c σ(Y + s Z)`. -/
lemma entropyPow_sub_stdDev_lineDensity_swap {q : ℝ} (hq : 0 < q) (c : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : IsEvenLogConcaveDensity F) {t : ℝ} (ht : t ≠ 0) :
    entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t) =
      |t| * (entropyPow q (lineDensity (fun x => F x.swap) t⁻¹) -
        c * stdDev (lineDensity (fun x => F x.swap) t⁻¹)) := by
  have hp := isEvenDensity_lineDensity (DefMain.isEvenLogConcaveDensity_swap hF) t⁻¹
  have e : lineDensity F t = fun z => |t|⁻¹ * lineDensity (fun x => F x.swap) t⁻¹ (t⁻¹ * z) :=
    funext fun z => lineDensity_eq_scale_swap F ht z
  rw [e, hp.entropyPow_scale hq ht, stdDev_scale_abs hp ht]
  ring

end Generic

/-- If `N_q - c σ` is convex along the lines `Z + t Y` and `Y + t Z`, then `c σ(Z) ≤ N_q(Z)`.
With `φ(t) = N_q(Z + t Y) - c σ(Z + t Y)` and `ψ(s) = N_q(Y + s Z) - c σ(Y + s Z)`, homogeneity
gives `φ(±t) = t ψ(±1/t)` for `t > 0`, midpoint convexity of `ψ` gives
`t ψ(0) ≤ (φ(t) + φ(-t)) / 2`, and `φ` is continuous at `0`. -/
theorem mul_stdDev_le_of_lineConvex {q c : ℝ} (hq : 0 < q) {F : ℝ × ℝ → ℝ}
    (hF : IsEvenLogConcaveDensity F) (h1 : LineConvex q c F)
    (h2 : LineConvex q c (fun x => F x.swap)) :
    c * stdDev (lineDensity F 0) ≤ entropyPow q (lineDensity F 0) := by
  set φ : ℝ → ℝ := fun t => entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t)
    with hφ
  set ψ : ℝ → ℝ := fun s => entropyPow q (lineDensity (fun x => F x.swap) s) -
    c * stdDev (lineDensity (fun x => F x.swap) s) with hψ
  have h1' : ConvexOn ℝ univ φ := h1
  have h2' : ConvexOn ℝ univ ψ := h2
  have hcont : Continuous φ := continuousOn_univ.1 (h1'.continuousOn isOpen_univ)
  -- homogeneity and midpoint convexity of `ψ` at `±1/t`
  have hkey : ∀ t : ℝ, 0 < t → t * ψ 0 ≤ (φ t + φ (-t)) / 2 := by
    intro t ht
    have hm := h2'.2 (mem_univ t⁻¹) (mem_univ (-t⁻¹)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hm
    rw [show (1 / 2 : ℝ) * t⁻¹ + 1 / 2 * -t⁻¹ = 0 by ring] at hm
    have e1 : φ t = t * ψ t⁻¹ := by
      have := Generic.entropyPow_sub_stdDev_lineDensity_swap hq c hF ht.ne'
      rwa [abs_of_pos ht] at this
    have e2 : φ (-t) = t * ψ (-t⁻¹) := by
      have := Generic.entropyPow_sub_stdDev_lineDensity_swap hq c hF (neg_ne_zero.2 ht.ne')
      rwa [abs_neg, abs_of_pos ht, inv_neg] at this
    have := mul_le_mul_of_nonneg_left hm ht.le
    rw [e1, e2]
    linarith
  -- let `t → 0⁺`
  have hlim1 : Tendsto (fun t : ℝ => t * ψ 0) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * ψ 0) (𝓝 0) (𝓝 (0 * ψ 0)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun t : ℝ => (φ t + φ (-t)) / 2) (𝓝[>] 0) (𝓝 (φ 0)) := by
    have hc2 : Continuous fun t : ℝ => (φ t + φ (-t)) / 2 :=
      (hcont.add (hcont.comp continuous_neg)).div_const 2
    have := hc2.tendsto 0
    simp only [neg_zero] at this
    rw [show (φ 0 + φ 0) / 2 = φ 0 by ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : 0 ≤ φ 0 := le_of_tendsto_of_tendsto hlim1 hlim2
    (eventually_nhdsWithin_of_forall fun t ht => hkey t ht)
  simp only [hφ] at h0
  linarith

/-! ### One-dimensional laws -/

/-- `c σ(Z) ≤ N_q(Z)` for an even log-concave `Z` and a curvature constant `c`. -/
theorem IsCurvatureConst.mul_stdDev_le {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q)
    {p : ℝ → ℝ} (hp : HigherDim.IsEvenDensity p) : c * stdDev p ≤ entropyPow q p := by
  -- the pair `(Z, Z')` with `Z'` an independent copy of `Z`
  set F : ℝ × ℝ → ℝ := fun x => p x.1 * p x.2 with hFdef
  have hF : IsEvenLogConcaveDensity F := by
    refine ⟨?_, ?_, ?_, fun x => ?_⟩
    · exact (hp.logConcave.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).mul
        (hp.logConcave.comp_linearMap (LinearMap.snd ℝ ℝ ℝ))
    · rw [Measure.volume_eq_prod]
      exact hp.integrable.mul_prod hp.integrable
    · rw [Measure.volume_eq_prod, integral_prod_mul, hp.integral_eq_one, mul_one]
    · simp only [hFdef, Prod.fst_neg, Prod.snd_neg, hp.even]
  have e0 : lineDensity F 0 = p := by
    funext z
    rw [lineDensity_zero]
    simp only [hFdef]
    rw [integral_const_mul, hp.integral_eq_one, mul_one]
  have := mul_stdDev_le_of_lineConvex hq hF (h.lineConvex hq hF)
    (h.lineConvex hq (DefMain.isEvenLogConcaveDensity_swap hF))
  rwa [e0] at this

/-! ### Laws on `ℝⁿ` -/

section HigherDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- The standard deviation `σ_X` is subadditive. -/
theorem IsEvenLogConcaveDensityOn.stdDevNorm_add_le (hf : IsEvenLogConcaveDensityOn f) (u v : E) :
    stdDevNorm f (u + v) ≤ stdDevNorm f u + stdDevNorm f v := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_add, HigherDim.stdDevNorm_zero, zero_add]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨F, hF, -, -, -, -, -, -, s1, s2, s3⟩ := hf.planar_eqs huv
    rw [s1, s2, s3]
    exact (stdDev_add_lt hF).le
  · obtain ⟨a, rfl⟩ := HigherDim.exists_eq_smul_of_not_linearIndependent hu huv
    rw [HigherDim.add_smul_self, HigherDim.stdDevNorm_smul, HigherDim.stdDevNorm_smul]
    have h : |1 + a| ≤ 1 + |a| := (abs_add_le 1 a).trans (by simp)
    have hσ : 0 ≤ stdDevNorm f u := Real.sqrt_nonneg _
    nlinarith

/-- Deficit constants form a down-set. -/
theorem IsDeficitConstFor.mono {q c c' : ℝ} (hf : IsEvenLogConcaveDensityOn f)
    (h : IsDeficitConstFor q c f) (hc : c' ≤ c) : IsDeficitConstFor q c' f := by
  intro u v
  have hσ : 0 ≤ stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v) :=
    sub_nonneg.2 (hf.stdDevNorm_add_le u v)
  exact (mul_le_mul_of_nonneg_right hc hσ).trans (h u v)

/-- A deficit constant for `X` makes `N_{q,X} - c σ_X` convex. -/
theorem IsDeficitConstFor.convexOn {q c : ℝ} (hf : IsEvenLogConcaveDensityOn f) (hq : 0 < q)
    (h : IsDeficitConstFor q c f) :
    ConvexOn ℝ univ (fun w : E => entropyNorm q f w - c * stdDevNorm f w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  -- subadditivity at `a • x`, `b • y`, then homogeneity
  have h1 := h (a • x) (b • y)
  rw [hf.entropyNorm_smul hq, hf.entropyNorm_smul hq, HigherDim.stdDevNorm_smul,
    HigherDim.stdDevNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  simp only [smul_eq_mul]
  linarith

/-- `c σ_X(u) ≤ N_{q,X}(u)` for a curvature constant `c`: this handles the collinear case of the
deficit bound. -/
lemma IsCurvatureConst.mul_stdDevNorm_le {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q)
    (hf : IsEvenLogConcaveDensityOn f) (u : E) :
    c * stdDevNorm f u ≤ entropyNorm q f u := by
  by_cases hu : u = 0
  · simp [hu, entropyNorm, HigherDim.stdDevNorm_zero]
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hu
  rw [HigherDim.entropyNorm_eq_of_law hu hp.measurable hp.nonneg hlaw,
    HigherDim.stdDevNorm_eq_of_law hf.measurable hf.nonneg hp.measurable hp.nonneg hlaw]
  exact h.mul_stdDev_le hq hp

/-- **Proposition 5.1** (sufficiency): a curvature constant is a deficit constant for every
centrally symmetric log-concave law. -/
theorem IsCurvatureConst.isDeficitConstFor {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q)
    (hf : IsEvenLogConcaveDensityOn f) : IsDeficitConstFor q c f := by
  intro u v
  by_cases hu : u = 0
  · subst hu
    rw [zero_add, HigherDim.stdDevNorm_zero]
    simp [entropyNorm]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨F, hF, h1, h2, h3, -, -, -, s1, s2, s3⟩ := hf.planar_eqs huv
    rw [h1, h2, h3, s1, s2, s3]
    exact h.pair_deficit hq hF
  · obtain ⟨a, rfl⟩ := HigherDim.exists_eq_smul_of_not_linearIndependent hu huv
    rw [HigherDim.add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq,
      HigherDim.stdDevNorm_smul, HigherDim.stdDevNorm_smul]
    have hδ : 0 ≤ 1 + |a| - |1 + a| := by
      have h : |1 + a| ≤ 1 + |a| := (abs_add_le 1 a).trans (by simp)
      linarith
    have hkey := mul_le_mul_of_nonneg_left (h.mul_stdDevNorm_le hq hf u) hδ
    have e1 : c * (stdDevNorm f u + |a| * stdDevNorm f u - |1 + a| * stdDevNorm f u) =
        (1 + |a| - |1 + a|) * (c * stdDevNorm f u) := by ring
    have e2 : entropyNorm q f u + |a| * entropyNorm q f u - |1 + a| * entropyNorm q f u =
        (1 + |a| - |1 + a|) * entropyNorm q f u := by ring
    rw [e1, e2]
    exact hkey

end HigherDim

/-- **Proposition 5.1** (sufficiency). -/
theorem IsCurvatureConst.isDeficitConst {q c : ℝ} (h : IsCurvatureConst q c) (hq : 0 < q) :
    IsDeficitConst q c :=
  fun _ _ hf => h.isDeficitConstFor hq hf

/-- The constant `c_q` of (5.10) is a curvature constant. -/
theorem isCurvatureConst_deficitConst {q : ℝ} (hq : 0 < q) :
    IsCurvatureConst q (deficitConst q) :=
  fun _ hF => hF.convexOn_entropyPow_sub_stdDev hq

end BNT
