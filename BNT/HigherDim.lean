/-
# Entropy norms in `ℝⁿ` (Theorem 1.1)

Let `X` have an even log-concave density `f` on a finite-dimensional real inner
product space `E` (for example `EuclideanSpace ℝ (Fin n)`). For `v ∈ E` the projection `⟪v, X⟫`
has a density for `v ≠ 0` (`projDensity f v`, the Radon–Nikodym derivative of its law), and
`N_{q,X}(v) = N_q(⟪v, X⟫)`, extended by `0` at the origin (`entropyNorm q f v` for finite `q`,
`entropyNormTop f v` for `q = ∞`), is a norm for every `0 < q ≤ ∞`. For finite `q` its triangle
deficit dominates `c_q` times that of the standard deviation `σ_X(v) = √Var⟪v, X⟫`
(`stdDevNorm f v`), and equality in the triangle inequality holds exactly when one vector is zero
or the vectors are positive multiples of each other.
For finite `q`, the unit ball is strictly convex. Theorem 1.3 also uses the paper’s separate
identification of a dilate of this ball with the cross-section body, for `q = 1 + s`.

For linearly independent `u, v` the pair `(⟪u, X⟫, ⟪v, X⟫)` has an even log-concave density on
`ℝ²` by Prékopa's theorem; we use the Prékopa–Leindler inequality on finite-dimensional spaces
from TauCeti (`TauCeti.LogConcave.lintegral_prod_right`, `TauCeti.hasPrekopaLeindler_volume`), and
TauCeti's disintegration of Lebesgue measure along a subspace and its orthogonal complement
(`Submodule.lintegral_eq_lintegral_lintegral_add`), in `BNT/HigherDim/Projection.lean`.

More generally every surjective linear image of `X` has an even log-concave density
(`BNT.HigherDim.exists_density_map`, in `BNT/HigherDim/Projection.lean`). For independent `u, v`
the planar results apply to the marginals `Z`, `Y`, `Z + Y` of the density of
`(⟪u, X⟫, ⟪v, X⟫)` (`BNT/HigherDim/Planar.lean`); collinear pairs reduce to homogeneity and the
one-dimensional bounds `σ ≤ 1/p(0) ≤ N_q` of `BNT/HigherDim/OneDim.lean`. Strict convexity of the
unit balls follows from the equality cases and continuity (`BNT/HigherDim/StrictConvex.lean`).
-/
import BNT.Deficit
import BNT.Infinity
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import BNT.HigherDim.OneDim
import BNT.HigherDim.Planar
import BNT.HigherDim.Projection
import BNT.HigherDim.StrictConvex

open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace

namespace BNT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An even log-concave probability density on `E` (centered at the origin). -/
structure IsEvenLogConcaveDensityOn (f : E → ℝ) : Prop where
  measurable : Measurable f
  logConcave : IsLogConcave f
  integrable : Integrable f
  integral_eq_one : ∫ x, f x = 1
  even : ∀ x, f (-x) = f x

/-- The law of a random vector with density `f`. -/
noncomputable def lawOf (f : E → ℝ) : Measure E := volume.withDensity fun x => ENNReal.ofReal (f x)

/-- For `v ≠ 0`, a density of `⟪v, X⟫` when `X` has density `f`, obtained from the Radon–Nikodym
derivative of its law. For `v = 0` this formula does not represent the point mass. -/
noncomputable def projDensity (f : E → ℝ) (v : E) (s : ℝ) : ℝ :=
  (((lawOf f).map fun x => ⟪v, x⟫_ℝ).rnDeriv volume s).toReal

open Classical in
/-- The entropy norm `N_{q,X}(v) = N_q(⟪v, X⟫)`, extended by `0` at the origin. -/
noncomputable def entropyNorm (q : ℝ) (f : E → ℝ) (v : E) : ℝ :=
  if v = 0 then 0 else entropyPow q (projDensity f v)

open Classical in
/-- The entropy norm of order `∞`. -/
noncomputable def entropyNormTop (f : E → ℝ) (v : E) : ℝ :=
  if v = 0 then 0 else entropyPowTop (projDensity f v)

/-- The standard deviation `σ_X(v) = √Var⟪v, X⟫`. -/
noncomputable def stdDevNorm (f : E → ℝ) (v : E) : ℝ :=
  Real.sqrt ((∫ x, ⟪v, x⟫_ℝ ^ 2 * f x) - (∫ x, ⟪v, x⟫_ℝ * f x) ^ 2)

/-! ### Laws of projections -/

namespace HigherDim

variable {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
lemma measurable_inner_left (w : E) : Measurable fun x : E => ⟪w, x⟫_ℝ :=
  (continuous_const.inner continuous_id).measurable

/-- If the law of `⟪w, X⟫` has density `p`, then `projDensity f w = p` almost everywhere. -/
lemma projDensity_ae_eq {w : E} {p : ℝ → ℝ} (hpm : Measurable p) (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s)) :
    projDensity f w =ᵐ[volume] p := by
  have h1 := Measure.rnDeriv_withDensity (volume : Measure ℝ) hpm.ennreal_ofReal
  unfold projDensity
  rw [h]
  filter_upwards [h1] with s hs
  rw [hs, ENNReal.toReal_ofReal (hp0 s)]

lemma entropyNorm_eq_of_law {q : ℝ} {w : E} (hw : w ≠ 0) {p : ℝ → ℝ} (hpm : Measurable p)
    (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s)) :
    entropyNorm q f w = entropyPow q p := by
  simp only [entropyNorm, hw, ↓reduceIte]
  exact entropyPow_congr_ae (projDensity_ae_eq hpm hp0 h)

lemma entropyNormTop_eq_of_law {w : E} (hw : w ≠ 0) {p : ℝ → ℝ} (hpm : Measurable p)
    (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s)) :
    entropyNormTop f w = entropyPowTop p := by
  simp only [entropyNormTop, hw, ↓reduceIte]
  exact entropyPowTop_congr_ae (projDensity_ae_eq hpm hp0 h)

/-- `E g(⟪w, X⟫) = ∫ g p` when `⟪w, X⟫` has density `p`. -/
lemma integral_comp_inner_mul {w : E} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {p : ℝ → ℝ}
    (hpm : Measurable p) (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s))
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x, g ⟪w, x⟫_ℝ * f x = ∫ s, g s * p s := by
  have h1 : ∫ x, g ⟪w, x⟫_ℝ * f x = ∫ x, g ⟪w, x⟫_ℝ ∂(lawOf f) := by
    rw [lawOf, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]
  rw [h1, ← integral_map (measurable_inner_left w).aemeasurable hg.aestronglyMeasurable, h,
    integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (hp0 s), smul_eq_mul, mul_comm]

lemma stdDevNorm_eq_of_law {w : E} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {p : ℝ → ℝ}
    (hpm : Measurable p) (hp0 : ∀ s, 0 ≤ p s)
    (h : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s)) :
    stdDevNorm f w = stdDev p := by
  have h2 := integral_comp_inner_mul hfm hf0 hpm hp0 h (g := fun s => s ^ 2) (by fun_prop)
  have h1 := integral_comp_inner_mul hfm hf0 hpm hp0 h (g := fun s => s) continuous_id
  rw [stdDevNorm, stdDev, h1, h2]

lemma stdDevNorm_smul (c : ℝ) (w : E) : stdDevNorm f (c • w) = |c| * stdDevNorm f w := by
  unfold stdDevNorm
  simp_rw [real_inner_smul_left, mul_pow, mul_assoc, integral_const_mul]
  rw [show c ^ 2 * (∫ x, ⟪w, x⟫_ℝ ^ 2 * f x) - (c * ∫ x, ⟪w, x⟫_ℝ * f x) ^ 2 =
      c ^ 2 * ((∫ x, ⟪w, x⟫_ℝ ^ 2 * f x) - (∫ x, ⟪w, x⟫_ℝ * f x) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma stdDevNorm_zero : stdDevNorm f 0 = 0 := by
  simp [stdDevNorm]

/-- `⟪c w, X⟫ = c ⟪w, X⟫`. -/
lemma law_smul (c : ℝ) (w : E) :
    (lawOf f).map (fun x => ⟪c • w, x⟫_ℝ) =
      ((lawOf f).map fun x => ⟪w, x⟫_ℝ).map fun s => c * s := by
  rw [Measure.map_map (measurable_const_mul c) (measurable_inner_left w)]
  congr 1
  funext x
  simp [real_inner_smul_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma surjective_innerₛₗ {w : E} (hw : w ≠ 0) : Function.Surjective (innerₛₗ ℝ w) := by
  intro s
  refine ⟨(s / ⟪w, w⟫_ℝ) • w, ?_⟩
  rw [innerₛₗ_apply_apply, real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.2 hw)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma surjective_inner_prod {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    Function.Surjective ((innerₛₗ ℝ u).prod (innerₛₗ ℝ v)) := by
  rw [← LinearMap.range_eq_top]
  by_contra h
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  have hφab : ∀ z y : ℝ, φ (z, y) = z * φ (1, 0) + y * φ (0, 1) := by
    intro z y
    have e : ((z, y) : ℝ × ℝ) = z • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0 : φ (1, 0) • u + φ (0, 1) • v = 0 := by
    set w := φ (1, 0) • u + φ (0, 1) • v
    have hx := hφ (LinearMap.mem_range_self _ w)
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, hφab, innerₛₗ_apply_apply,
      innerₛₗ_apply_apply] at hx
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    calc ⟪w, w⟫_ℝ = ⟪u, w⟫_ℝ * φ (1, 0) + ⟪v, w⟫_ℝ * φ (0, 1) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
          ring
      _ = 0 := hx
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 huv _ _ h0
  apply hφ0
  refine LinearMap.ext fun x => ?_
  rw [show x = (x.1, x.2) from rfl, hφab, ha, hb]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma exists_eq_smul_of_not_linearIndependent {u v : E} (hu : u ≠ 0)
    (h : ¬ LinearIndependent ℝ ![u, v]) : ∃ c : ℝ, v = c • u := by
  rw [LinearIndependent.pair_iff' hu] at h
  push Not at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma add_smul_self (u : E) (c : ℝ) : u + c • u = (1 + c) • u := by
  rw [add_smul, one_smul]

end HigherDim

namespace IsEvenLogConcaveDensityOn

variable {f : E → ℝ} (hf : IsEvenLogConcaveDensityOn f)
include hf

open HigherDim

lemma nonneg (x : E) : 0 ≤ f x := hf.logConcave.nonneg x

/-- For `w ≠ 0`, `⟪w, X⟫` has an even log-concave density. -/
lemma exists_law_inner {w : E} (hw : w ≠ 0) :
    ∃ p : ℝ → ℝ, IsEvenDensity p ∧
      (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s) := by
  obtain ⟨p, hpm, hplc, hpi, hp1, hpe, hlaw⟩ := exists_density_map (volume : Measure ℝ)
    hf.measurable hf.logConcave hf.integrable hf.integral_eq_one hf.even (innerₛₗ ℝ w)
    (surjective_innerₛₗ hw)
  have hA : ⇑(innerₛₗ ℝ w) = fun x => ⟪w, x⟫_ℝ := by
    funext x
    rw [innerₛₗ_apply_apply]
  rw [hA] at hlaw
  exact ⟨p, ⟨hpm, hplc, hpi, hp1, hpe⟩, hlaw⟩

lemma exists_planar_aux {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ F : ℝ × ℝ → ℝ, Measurable F ∧ IsEvenLogConcaveDensity F ∧
      (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
        volume.withDensity fun x => ENNReal.ofReal (F x) := by
  obtain ⟨F, hFm, hFlc, hFi, hF1, hFe, hlaw⟩ := exists_density_map (volume : Measure (ℝ × ℝ))
    hf.measurable hf.logConcave hf.integrable hf.integral_eq_one hf.even
    ((innerₛₗ ℝ u).prod (innerₛₗ ℝ v)) (surjective_inner_prod huv)
  have hA : ⇑((innerₛₗ ℝ u).prod (innerₛₗ ℝ v)) = fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) := by
    funext x
    rw [LinearMap.prod_apply, Function.prod_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply]
  rw [hA] at hlaw
  exact ⟨F, hFm, ⟨hFlc, hFi, hF1, hFe⟩, hlaw⟩

/-- For linearly independent `u, v`, the laws of `⟪u, X⟫`, `⟪v, X⟫` and `⟪u + v, X⟫` are the
laws of `Z`, `Y`, `Z + Y` for a pair `(Z, Y)` with an even log-concave planar density. -/
lemma planar_laws {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ F : ℝ × ℝ → ℝ, Measurable F ∧ IsEvenLogConcaveDensity F ∧
      (lawOf f).map (fun x => ⟪u, x⟫_ℝ) =
        volume.withDensity (fun z => ENNReal.ofReal (∫ y, F (z, y))) ∧
      (lawOf f).map (fun x => ⟪v, x⟫_ℝ) =
        volume.withDensity (fun y => ENNReal.ofReal (∫ z, F (z, y))) ∧
      (lawOf f).map (fun x => ⟪u + v, x⟫_ℝ) =
        volume.withDensity (fun s => ENNReal.ofReal (∫ y, F (s - y, y))) := by
  obtain ⟨F, hFm, hF, hlaw⟩ := hf.exists_planar_aux huv
  have hA : Measurable fun x : E => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ) :=
    (measurable_inner_left u).prodMk (measurable_inner_left v)
  refine ⟨F, hFm, hF, ?_, ?_, ?_⟩
  · rw [← map_fst_withDensity_ofReal hF hFm, ← hlaw, Measure.map_map measurable_fst hA]
    rfl
  · rw [← map_snd_withDensity_ofReal hF hFm, ← hlaw, Measure.map_map measurable_snd hA]
    rfl
  · rw [← map_add_withDensity_ofReal hF hFm, ← hlaw,
      Measure.map_map (g := fun x : ℝ × ℝ => x.1 + x.2) (measurable_fst.add measurable_snd) hA]
    congr 1
    funext x
    simp [inner_add_left]

lemma planar_eqs {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ F : ℝ × ℝ → ℝ, IsEvenLogConcaveDensity F ∧
      (∀ q, entropyNorm q f u = entropyPow q (fun z => ∫ y, F (z, y))) ∧
      (∀ q, entropyNorm q f v = entropyPow q (fun y => ∫ z, F (z, y))) ∧
      (∀ q, entropyNorm q f (u + v) = entropyPow q (fun s => ∫ y, F (s - y, y))) ∧
      entropyNormTop f u = entropyPowTop (fun z => ∫ y, F (z, y)) ∧
      entropyNormTop f v = entropyPowTop (fun y => ∫ z, F (z, y)) ∧
      entropyNormTop f (u + v) = entropyPowTop (fun s => ∫ y, F (s - y, y)) ∧
      stdDevNorm f u = stdDev (fun z => ∫ y, F (z, y)) ∧
      stdDevNorm f v = stdDev (fun y => ∫ z, F (z, y)) ∧
      stdDevNorm f (u + v) = stdDev (fun s => ∫ y, F (s - y, y)) := by
  obtain ⟨F, hFm, hF, h1, h2, h3⟩ := hf.planar_laws huv
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hv : v ≠ 0 := by simpa using huv.ne_zero 1
  have huv0 : u + v ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.1 huv 1 1 (by simpa using h0)).1
    exact one_ne_zero this
  have m1 := measurable_marginal_fst hFm
  have m2 := measurable_marginal_snd hFm
  have m3 := measurable_marginal_add hFm
  have n1 := marginal_fst_nonneg hF
  have n2 := marginal_snd_nonneg hF
  have n3 := marginal_add_nonneg hF
  exact ⟨F, hF, fun q => entropyNorm_eq_of_law hu m1 n1 h1,
    fun q => entropyNorm_eq_of_law hv m2 n2 h2, fun q => entropyNorm_eq_of_law huv0 m3 n3 h3,
    entropyNormTop_eq_of_law hu m1 n1 h1, entropyNormTop_eq_of_law hv m2 n2 h2,
    entropyNormTop_eq_of_law huv0 m3 n3 h3,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m1 n1 h1,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m2 n2 h2,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg m3 n3 h3⟩

omit hf in
/-- The law of `⟪c w, X⟫` for `c ≠ 0`. -/
lemma law_smul_eq {w : E} {p : ℝ → ℝ}
    (hlaw : (lawOf f).map (fun x => ⟪w, x⟫_ℝ) = volume.withDensity fun s => ENNReal.ofReal (p s))
    {c : ℝ} (hc : c ≠ 0) :
    (lawOf f).map (fun x => ⟪c • w, x⟫_ℝ) =
      volume.withDensity fun s => ENNReal.ofReal (|c|⁻¹ * p (c⁻¹ * s)) := by
  rw [law_smul, hlaw, map_mul_left_withDensity hc]

/-- For linearly independent `u, v`, the pair `(⟪u, X⟫, ⟪v, X⟫)` has an even log-concave
density on `ℝ²` (Prékopa). -/
theorem exists_planar {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ F : ℝ × ℝ → ℝ, IsEvenLogConcaveDensity F ∧
      (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
        volume.withDensity fun x => ENNReal.ofReal (F x) := by
  obtain ⟨F, -, hF, hlaw⟩ := hf.exists_planar_aux huv
  exact ⟨F, hF, hlaw⟩

theorem entropyNorm_pos {q : ℝ} (hq : 0 < q) {v : E} (hv : v ≠ 0) : 0 < entropyNorm q f v := by
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hv
  rw [entropyNorm_eq_of_law hv hp.measurable hp.nonneg hlaw]
  exact hp.entropyPow_pos hq

omit hf in
lemma entropyNorm_nonneg (q : ℝ) (v : E) : 0 ≤ entropyNorm q f v := by
  unfold entropyNorm
  split_ifs
  · exact le_rfl
  · exact entropyPow_nonneg fun _ => ENNReal.toReal_nonneg

theorem entropyNorm_smul {q : ℝ} (hq : 0 < q) (c : ℝ) (v : E) :
    entropyNorm q f (c • v) = |c| * entropyNorm q f v := by
  by_cases hc : c = 0
  · simp [hc, entropyNorm]
  by_cases hv : v = 0
  · simp [hv, entropyNorm]
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hv
  rw [entropyNorm_eq_of_law (smul_ne_zero hc hv) (hp.measurable_scale c)
    (fun s => mul_nonneg (inv_nonneg.2 (abs_nonneg c)) (hp.nonneg _)) (law_smul_eq hlaw hc),
    entropyNorm_eq_of_law hv hp.measurable hp.nonneg hlaw, hp.entropyPow_scale hq hc]

/-- **Theorem 1.1**: the triangle inequality for `N_{q,X}`, `0 < q < ∞`. -/
theorem entropyNorm_add_le {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q f (u + v) ≤ entropyNorm q f u + entropyNorm q f v := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_add]
    simp [entropyNorm]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨F, hF, h1, h2, h3, -⟩ := hf.planar_eqs huv
    rw [h1, h2, h3]
    by_cases hq1 : q = 1
    · subst hq1
      simpa only [entropyPow, ↓reduceIte] using bnt_conjecture hF
    · simpa only [entropyPow, hq1, ↓reduceIte] using renyi_triangle hF hq hq1
  · obtain ⟨c, rfl⟩ := exists_eq_smul_of_not_linearIndependent hu huv
    have hN := entropyNorm_nonneg (f := f) q u
    rw [add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq]
    have h : |1 + c| ≤ 1 + |c| := (abs_add_le 1 c).trans (by simp)
    nlinarith

/-- `c_q σ_X(u) ≤ N_{q,X}(u)`: this handles the collinear case of the deficit bound. -/
lemma deficitConst_mul_stdDevNorm_le {q : ℝ} (hq : 0 < q) (u : E) :
    deficitConst q * stdDevNorm f u ≤ entropyNorm q f u := by
  by_cases hu : u = 0
  · simp [hu, entropyNorm, stdDevNorm_zero]
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hu
  rw [entropyNorm_eq_of_law hu hp.measurable hp.nonneg hlaw,
    stdDevNorm_eq_of_law hf.measurable hf.nonneg hp.measurable hp.nonneg hlaw]
  have hσ : 0 ≤ stdDev p := Real.sqrt_nonneg _
  calc deficitConst q * stdDev p ≤ 1 * stdDev p :=
        mul_le_mul_of_nonneg_right (deficitConst_le_one hq) hσ
    _ ≤ (p 0)⁻¹ := by rw [one_mul]; exact hp.stdDev_le
    _ ≤ entropyPow q p := hp.inv_le_entropyPow hq

/-- **Theorem 1.1**, the deficit bound (1.3). -/
theorem entropyNorm_deficit {q : ℝ} (hq : 0 < q) (u v : E) :
    deficitConst q * (stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v)) ≤
      entropyNorm q f u + entropyNorm q f v - entropyNorm q f (u + v) := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_add, stdDevNorm_zero]
    simp [entropyNorm]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨F, hF, h1, h2, h3, -, -, -, s1, s2, s3⟩ := hf.planar_eqs huv
    rw [h1, h2, h3, s1, s2, s3]
    exact entropyPow_deficit hF hq
  · obtain ⟨c, rfl⟩ := exists_eq_smul_of_not_linearIndependent hu huv
    rw [add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq, stdDevNorm_smul,
      stdDevNorm_smul]
    have hδ : 0 ≤ 1 + |c| - |1 + c| := by
      have h : |1 + c| ≤ 1 + |c| := (abs_add_le 1 c).trans (by simp)
      linarith
    have hkey := mul_le_mul_of_nonneg_left (hf.deficitConst_mul_stdDevNorm_le hq u) hδ
    have e1 : deficitConst q * (stdDevNorm f u + |c| * stdDevNorm f u - |1 + c| * stdDevNorm f u) =
        (1 + |c| - |1 + c|) * (deficitConst q * stdDevNorm f u) := by ring
    have e2 : entropyNorm q f u + |c| * entropyNorm q f u - |1 + c| * entropyNorm q f u =
        (1 + |c| - |1 + c|) * entropyNorm q f u := by ring
    rw [e1, e2]
    exact hkey

/-- **Theorem 1.1**, equality cases: for finite `q`, equality holds in the triangle inequality
exactly when `u = 0`, `v = 0`, or `v` is a positive multiple of `u`. -/
theorem entropyNorm_add_eq_iff {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q f (u + v) = entropyNorm q f u + entropyNorm q f v ↔
      u = 0 ∨ v = 0 ∨ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hu, hv, hc⟩ := hcon
    by_cases huv : LinearIndependent ℝ ![u, v]
    · obtain ⟨F, hF, h1, h2, h3, -⟩ := hf.planar_eqs huv
      rw [h1, h2, h3] at h
      exact (entropyPow_add_lt hF hq).ne h
    · obtain ⟨c, rfl⟩ := exists_eq_smul_of_not_linearIndependent hu huv
      have hc0 : c < 0 := by
        rcases lt_trichotomy c 0 with h0 | h0 | h0
        · exact h0
        · subst h0
          simp at hv
        · exact absurd rfl (hc c h0)
      rw [add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq] at h
      have hN := hf.entropyNorm_pos hq hu
      have hlt : |1 + c| < 1 + |c| := by
        rw [abs_of_neg hc0]
        rcases le_or_gt 0 (1 + c) with h1 | h1
        · rw [abs_of_nonneg h1]
          linarith
        · rw [abs_of_neg h1]
          linarith
      nlinarith
  · rintro (rfl | rfl | ⟨c, hc, rfl⟩)
    · rw [zero_add]
      simp [entropyNorm]
    · rw [add_zero]
      simp [entropyNorm]
    · rw [add_smul_self, hf.entropyNorm_smul hq, hf.entropyNorm_smul hq,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + c), abs_of_pos hc]
      ring

/-- The unit ball of `N_{q,X}` is strictly convex (the analytic input to Theorem 1.3, for
`q = 1 + s`). -/
theorem strictConvex_entropyNorm_ball {q : ℝ} (hq : 0 < q) :
    StrictConvex ℝ {v : E | entropyNorm q f v ≤ 1} :=
  strictConvex_normLike (hf.entropyNorm_smul hq) (hf.entropyNorm_add_le hq)
    fun u v h => (hf.entropyNorm_add_eq_iff hq u v).1 h

theorem entropyNormTop_pos {v : E} (hv : v ≠ 0) : 0 < entropyNormTop f v := by
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hv
  rw [entropyNormTop_eq_of_law hv hp.measurable hp.nonneg hlaw]
  exact hp.entropyPowTop_pos

omit hf in
lemma entropyNormTop_nonneg (v : E) : 0 ≤ entropyNormTop f v := by
  unfold entropyNormTop
  split_ifs
  · exact le_rfl
  · exact entropyPowTop_nonneg _

theorem entropyNormTop_smul (c : ℝ) (v : E) :
    entropyNormTop f (c • v) = |c| * entropyNormTop f v := by
  by_cases hc : c = 0
  · simp [hc, entropyNormTop]
  by_cases hv : v = 0
  · simp [hv, entropyNormTop]
  obtain ⟨p, hp, hlaw⟩ := hf.exists_law_inner hv
  rw [entropyNormTop_eq_of_law (smul_ne_zero hc hv) (hp.measurable_scale c)
    (fun s => mul_nonneg (inv_nonneg.2 (abs_nonneg c)) (hp.nonneg _)) (law_smul_eq hlaw hc),
    entropyNormTop_eq_of_law hv hp.measurable hp.nonneg hlaw, hp.entropyPowTop_scale hc]

/-- **Theorem 1.1** at `q = ∞`. -/
theorem entropyNormTop_add_le (u v : E) :
    entropyNormTop f (u + v) ≤ entropyNormTop f u + entropyNormTop f v := by
  by_cases hu : u = 0
  · subst hu
    rw [zero_add]
    simp [entropyNormTop]
  by_cases huv : LinearIndependent ℝ ![u, v]
  · obtain ⟨F, hF, -, -, -, h1, h2, h3, -⟩ := hf.planar_eqs huv
    rw [h1, h2, h3]
    exact infinity_triangle hF
  · obtain ⟨c, rfl⟩ := exists_eq_smul_of_not_linearIndependent hu huv
    have hN := entropyNormTop_nonneg (f := f) u
    rw [add_smul_self, hf.entropyNormTop_smul, hf.entropyNormTop_smul]
    have h : |1 + c| ≤ 1 + |c| := (abs_add_le 1 c).trans (by simp)
    nlinarith

end IsEvenLogConcaveDensityOn

end BNT
