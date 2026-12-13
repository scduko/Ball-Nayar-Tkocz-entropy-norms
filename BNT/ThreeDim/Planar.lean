/-
# The planar marginal of the uniform law on `K_q`

The fibre of `K_q` over `(z, y)` has length `2 (1 - max(|y|, δ(z)))₊` for `|z| < 1`, so the first
two coordinates of a uniform point of `K_q` have density
`F(z, y) = k_q (1 - max(|y|, δ(z)))₊` on `|z| < 1`, with `k_q = 2 / |K_q|`. This density is
centrally symmetric and log-concave, since `max(|y|, δ(z))` is convex on `|z| < 1`.

With the cut height `d(z) = min(δ(z), 1)` (`d(z) = 1` for `|z| ≥ 1`) it has the global form
`F(z, y) = k_q ((1 - |y|)₊ - (d(z) - |y|)₊)`: a triangle with a smaller triangle removed.
-/
import BNT.ThreeDim.Body

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace BNT

namespace ThreeDim

/-- The planar marginal of the uniform law on `K_q`: the density of its first two coordinates,
`k_q (1 - max(|y|, δ(z)))₊` on `|z| < 1`, with `k_q = 2 / |K_q|`. -/
noncomputable def planarDensity (q : ℝ) (x : ℝ × ℝ) : ℝ :=
  if |x.1| < 1 then 2 / (volume (body q)).toReal * max 0 (1 - max |x.2| (delta q x.1)) else 0

/-- The normalizing constant `k_q = 2 / |K_q|`. -/
noncomputable def kq (q : ℝ) : ℝ := 2 / (volume (body q)).toReal

/-- The cut height `d(z) = min(δ(z), 1)` for `|z| < 1`, and `1` otherwise. -/
noncomputable def cut (q z : ℝ) : ℝ := if |z| < 1 then min (delta q z) 1 else 1

lemma kq_nonneg (q : ℝ) : 0 ≤ kq q := div_nonneg (by norm_num) ENNReal.toReal_nonneg

lemma cut_nonneg (q z : ℝ) : 0 ≤ cut q z := by
  unfold cut
  split_ifs with h
  · exact le_min (delta_nonneg q h.le) zero_le_one
  · exact zero_le_one

lemma cut_le_one (q z : ℝ) : cut q z ≤ 1 := by
  unfold cut
  split_ifs with h
  · exact min_le_right _ _
  · exact le_rfl

lemma cut_le_delta (q : ℝ) {z : ℝ} (hz : |z| < 1) : cut q z ≤ delta q z := by
  rw [cut, ite_eq_left hz]
  exact min_le_left _ _

lemma cut_eq_delta {q z : ℝ} (hz : |z| < 1) (h : delta q z ≤ 1) : cut q z = delta q z := by
  rw [cut, ite_eq_left hz, min_eq_left h]

lemma cut_eq_one {q z : ℝ} (hz : 1 ≤ |z|) : cut q z = 1 := by
  rw [cut, ite_eq_right (not_lt.2 hz)]

lemma measurable_delta (q : ℝ) : Measurable (delta q) := by
  unfold delta
  exact continuous_abs.measurable.div
    (measurable_const.mul (measurable_const.sub continuous_abs.measurable))

lemma measurable_cut (q : ℝ) : Measurable (cut q) :=
  Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
    ((measurable_delta q).min measurable_const) measurable_const

/-- The global form of the planar density: a triangle with a smaller triangle removed. -/
lemma planarDensity_eq (q z y : ℝ) :
    planarDensity q (z, y) = kq q * (max 0 (1 - |y|) - max 0 (cut q z - |y|)) := by
  unfold planarDensity cut kq
  by_cases hz : |z| < 1
  · simp only [hz, ite_true]
    congr 1
    have hd := delta_nonneg q hz.le
    rcases le_or_gt 1 (delta q z) with h1 | h1
    · rw [min_eq_right h1, max_eq_left (by linarith [le_max_right |y| (delta q z)])]
      ring
    · rw [min_eq_left h1.le]
      rcases le_or_gt |y| (delta q z) with h2 | h2
      · rw [max_eq_right h2, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [max_eq_left h2.le, max_eq_left (b := delta q z - |y|) (by linarith)]
        ring
  · simp only [hz, ite_false]
    ring

lemma measurable_planarDensity (q : ℝ) : Measurable (planarDensity q) := by
  have h : planarDensity q =
      fun x => kq q * (max 0 (1 - |x.2|) - max 0 (cut q x.1 - |x.2|)) := by
    funext x
    exact planarDensity_eq q x.1 x.2
  rw [h]
  have h2 : Measurable fun x : ℝ × ℝ => |x.2| := continuous_abs.measurable.comp measurable_snd
  have h3 : Measurable fun x : ℝ × ℝ => max 0 (1 - |x.2|) :=
    measurable_const.max (measurable_const.sub h2)
  have h4 : Measurable fun x : ℝ × ℝ => cut q x.1 := (measurable_cut q).comp measurable_fst
  have h5 : Measurable fun x : ℝ × ℝ => max 0 (cut q x.1 - |x.2|) :=
    measurable_const.max (h4.sub h2)
  exact measurable_const.mul (h3.sub h5)

lemma planarDensity_nonneg (q : ℝ) (x : ℝ × ℝ) : 0 ≤ planarDensity q x := by
  unfold planarDensity
  split_ifs
  · exact mul_nonneg (kq_nonneg q) (le_max_left _ _)
  · exact le_rfl

lemma planarDensity_neg (q : ℝ) (x : ℝ × ℝ) : planarDensity q (-x) = planarDensity q x := by
  simp [planarDensity, delta_neg]

lemma planarDensity_neg_snd (q z y : ℝ) : planarDensity q (z, -y) = planarDensity q (z, y) := by
  simp [planarDensity]

lemma planarDensity_eq_zero_of_fst {q : ℝ} {x : ℝ × ℝ} (h : 1 ≤ |x.1|) :
    planarDensity q x = 0 := by
  rw [planarDensity, ite_eq_right (not_lt.2 h)]

lemma planarDensity_eq_zero_of_snd {q : ℝ} {x : ℝ × ℝ} (h : 1 ≤ |x.2|) :
    planarDensity q x = 0 := by
  unfold planarDensity
  split_ifs
  · rw [max_eq_left (by linarith [le_max_left |x.2| (delta q x.1)]), mul_zero]
  · rfl

/-- The fibre of `K_q` over `(z, y)` has length `2 (1 - max(|y|, δ(z)))₊`. -/
lemma integral_uniformDensity_fibre (q z y : ℝ) :
    ∫ s, uniformDensity (body q) !₂[z, y, s] = planarDensity q (z, y) := by
  unfold planarDensity uniformDensity
  by_cases hz : |z| < 1
  · simp only [hz, ite_true]
    set m := max |y| (delta q z) with hm
    have key : (fun s : ℝ => (body q).indicator (fun _ => (volume (body q)).toReal⁻¹)
        (!₂[z, y, s] : EuclideanSpace ℝ (Fin 3))) =
        (Icc (-(1 - m)) (1 - m)).indicator fun _ => (volume (body q)).toReal⁻¹ := by
      funext s
      have hmem : (!₂[z, y, s] : EuclideanSpace ℝ (Fin 3)) ∈ body q ↔
          s ∈ Icc (-(1 - m)) (1 - m) := by
        simp only [body, mem_ofPred_eq, mem_Icc, ← abs_le]
        simp [hz, hm]
        constructor <;> intro h <;> linarith
      by_cases hs : s ∈ Icc (-(1 - m)) (1 - m)
      · rw [indicator_of_mem hs, indicator_of_mem (hmem.2 hs)]
      · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hmem.1 h))]
    rw [key, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul]
    rcases le_total 0 (1 - m) with h | h
    · rw [max_eq_left (by linarith), max_eq_right h]
      ring
    · rw [max_eq_right (by linarith), max_eq_left h]
      ring
  · simp only [hz, ite_false]
    have : ∀ s : ℝ, (!₂[z, y, s] : EuclideanSpace ℝ (Fin 3)) ∉ body q := fun s h => by
      simp [body] at h
      exact hz h.1
    simp [indicator_of_notMem (this _)]

/-- The first two coordinates of a uniform point of `K_q` have density `planarDensity q`. -/
theorem law_planarDensity {q : ℝ} (hq : 0 < q) :
    (lawOf (uniformDensity (body q))).map
        (fun x => (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
          ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (planarDensity q x) := by
  have hf := (body_isSymmConvexBody hq).isEvenLogConcaveDensityOn
  rw [hf.lawOf_map_fin_three]
  congr 1
  funext p
  rw [integral_uniformDensity_fibre]

/-- The planar density is log-concave: `1 - max(|y|, δ(z))` is concave on `|z| < 1`. -/
lemma isLogConcave_planarDensity {q : ℝ} (hq : 0 < q) : IsLogConcave (planarDensity q) := by
  refine ⟨planarDensity_nonneg q, fun x y θ h0 h1 => ?_⟩
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  have hk := kq_nonneg q
  by_cases hx : |x.1| < 1 ∧ 0 < 1 - max |x.2| (delta q x.1)
  swap
  · have : planarDensity q x = 0 := by
      unfold planarDensity
      split_ifs with h
      · rw [max_eq_left (not_lt.1 fun h' => hx ⟨h, h'⟩), mul_zero]
      · rfl
    rw [this, Real.zero_rpow (by linarith), zero_mul]
    exact planarDensity_nonneg q _
  by_cases hy : |y.1| < 1 ∧ 0 < 1 - max |y.2| (delta q y.1)
  swap
  · have : planarDensity q y = 0 := by
      unfold planarDensity
      split_ifs with h
      · rw [max_eq_left (not_lt.1 fun h' => hy ⟨h, h'⟩), mul_zero]
      · rfl
    rw [this, Real.zero_rpow h0'.ne', mul_zero]
    exact planarDensity_nonneg q _
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hθ : 0 ≤ 1 - θ := by linarith
  have hm1 : |((1 - θ) • x + θ • y).1| < 1 := by
    simpa using abs_combo_lt_one hx1 hy1 hθ h0 (by ring)
  have hconv := max_abs_delta_convex hq (y := x.2) (y' := y.2) hx1 hy1 hθ h0 (by ring)
  have e1 : ((1 - θ) • x + θ • y).1 = (1 - θ) * x.1 + θ * y.1 := by simp
  have e2 : ((1 - θ) • x + θ • y).2 = (1 - θ) * x.2 + θ * y.2 := by simp
  unfold planarDensity
  rw [ite_eq_left hx1, ite_eq_left hy1, ite_eq_left hm1, max_eq_right hx2.le,
    max_eq_right hy2.le, e1, e2]
  rw [show 2 / (volume (body q)).toReal = kq q from rfl]
  have hk' : kq q ^ (1 - θ) * kq q ^ θ = kq q := by
    rw [← Real.rpow_add' hk (by ring_nf; norm_num)]
    ring_nf
    exact Real.rpow_one _
  calc (kq q * (1 - max |x.2| (delta q x.1))) ^ (1 - θ) *
        (kq q * (1 - max |y.2| (delta q y.1))) ^ θ
      = kq q * ((1 - max |x.2| (delta q x.1)) ^ (1 - θ) *
          (1 - max |y.2| (delta q y.1)) ^ θ) := by
        rw [Real.mul_rpow hk hx2.le, Real.mul_rpow hk hy2.le]
        linear_combination ((1 - max |x.2| (delta q x.1)) ^ (1 - θ) *
          (1 - max |y.2| (delta q y.1)) ^ θ) * hk'
    _ ≤ kq q * ((1 - θ) * (1 - max |x.2| (delta q x.1)) +
          θ * (1 - max |y.2| (delta q y.1))) :=
        mul_le_mul_of_nonneg_left
          (Real.geom_mean_le_arith_mean2_weighted hθ h0 hx2.le hy2.le (by ring)) hk
    _ ≤ kq q * max 0 (1 - max |(1 - θ) * x.2 + θ * y.2|
          (delta q ((1 - θ) * x.1 + θ * y.1))) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) hk
        linarith

/-- The planar density is a centrally symmetric log-concave probability density. -/
theorem isEvenLogConcaveDensity_planarDensity {q : ℝ} (hq : 0 < q) :
    IsEvenLogConcaveDensity (planarDensity q) := by
  have hf := (body_isSymmConvexBody hq).isEvenLogConcaveDensityOn
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 3) =>
      (⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 3) (1 : ℝ), x⟫_ℝ) :=
    (HigherDim.measurable_inner_left _).prodMk (HigherDim.measurable_inner_left _)
  -- total mass
  have hmass : ∫⁻ x, ENNReal.ofReal (planarDensity q x) = 1 := by
    have h1 := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) (law_planarDensity hq)
    simp only [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [← h1, lawOf, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.logConcave.1),
      hf.integral_eq_one, ENNReal.ofReal_one]
  have hint : Integrable (planarDensity q) :=
    ⟨(measurable_planarDensity q).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (planarDensity_nonneg q))).2
        (by rw [hmass]; exact ENNReal.one_lt_top)⟩
  refine ⟨isLogConcave_planarDensity hq, hint, ?_, planarDensity_neg q⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (planarDensity_nonneg q))
    (measurable_planarDensity q).aestronglyMeasurable, hmass, ENNReal.toReal_one]

end ThreeDim

end BNT
