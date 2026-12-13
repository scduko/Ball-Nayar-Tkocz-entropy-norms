/-
# Convergence along nested subsets of a planar body

Let `P 0 ⊆ P 1 ⊆ ⋯ ⊆ K` be measurable subsets of a compact planar set `K` which exhaust `K` up to a
Lebesgue-null set. Then the areas, the integrals of integrable functions, and, for almost every
`z`, the lengths of the sections by the lines `{(z - t y, y)}` converge. Consequently the densities
of `Z + t Y` for the uniform laws on `P j` converge almost everywhere to the one for `K`, with a
uniform bound and a common bounded support, and dominated convergence applies to integral
functionals of these densities.
-/
import BNT.Planar.Approx.Nested

open MeasureTheory Set Filter Topology

namespace BNT

namespace PlanarApprox

/-- The section `{y | (z - t y, y) ∈ A}` of a planar set `A`. -/
def lineSection (A : Set (ℝ × ℝ)) (t z : ℝ) : Set ℝ := {y | (z - t * y, y) ∈ A}

lemma lineSection_mono {A B : Set (ℝ × ℝ)} (h : A ⊆ B) (t z : ℝ) :
    lineSection A t z ⊆ lineSection B t z := fun _ hy => h hy

lemma measurableSet_lineSection {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (t z : ℝ) :
    MeasurableSet (lineSection A t z) :=
  hA.preimage (by fun_prop)

/-- The density of `Z + t Y` for the uniform law on `A` is the normalized length of the
sections of `A`. -/
lemma lineDensity_uniformDensity {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (t z : ℝ) :
    lineDensity (uniformDensity A) t z =
      (volume A).toReal⁻¹ * (volume (lineSection A t z)).toReal := by
  have h : (fun y => uniformDensity A (z - t * y, y)) =
      (lineSection A t z).indicator fun _ => (volume A).toReal⁻¹ := by
    funext y
    rfl
  rw [lineDensity, h, integral_indicator_const _ (measurableSet_lineSection hA t z), smul_eq_mul,
    mul_comm]
  rfl

lemma measurable_lineDensity_uniformDensity {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (t : ℝ) :
    Measurable (lineDensity (uniformDensity A) t) := by
  have h : lineDensity (uniformDensity A) t =
      fun z => (volume A).toReal⁻¹ * (volume (lineSection A t z)).toReal :=
    funext fun z => lineDensity_uniformDensity hA t z
  rw [h]
  have hm : MeasurableSet ((fun x : ℝ × ℝ => (x.1 - t * x.2, x.2)) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  exact (measurable_measure_prodMk_left hm).ennreal_toReal.const_mul _

section Nested

variable {K : Set (ℝ × ℝ)} {P : ℕ → Set (ℝ × ℝ)}

lemma iUnion_ae_eq_of_null (hPK : ∀ j, P j ⊆ K) (hnull : volume (K \ ⋃ j, P j) = 0) :
    (⋃ j, P j : Set (ℝ × ℝ)) =ᵐ[volume] K := by
  refine ae_eq_set.2 ⟨?_, hnull⟩
  rw [sdiff_eq_empty.2 (iUnion_subset hPK)]
  exact measure_empty

/-- The areas of nested subsets exhausting `K` up to a null set converge to the area of `K`. -/
lemma tendsto_volume_nested (hmono : Monotone P) (hPK : ∀ j, P j ⊆ K)
    (hnull : volume (K \ ⋃ j, P j) = 0) :
    Tendsto (fun j => volume (P j)) atTop (𝓝 (volume K)) := by
  rw [← measure_congr (iUnion_ae_eq_of_null hPK hnull)]
  exact tendsto_measure_iUnion_atTop hmono

/-- The integrals over nested subsets exhausting `K` up to a null set converge to the integral
over `K`. -/
lemma tendsto_setIntegral_nested (hPm : ∀ j, MeasurableSet (P j)) (hmono : Monotone P)
    (hPK : ∀ j, P j ⊆ K) (hnull : volume (K \ ⋃ j, P j) = 0) {φ : ℝ × ℝ → ℝ}
    (hφ : IntegrableOn φ K) :
    Tendsto (fun j => ∫ x in P j, φ x) atTop (𝓝 (∫ x in K, φ x)) := by
  rw [← setIntegral_congr_set (iUnion_ae_eq_of_null hPK hnull)]
  exact tendsto_setIntegral_of_monotone hPm hmono (hφ.mono_set (iUnion_subset hPK))

/-- For almost every `z`, the lengths of the sections of nested subsets exhausting `K` up to a
null set converge to the length of the section of `K`. -/
lemma ae_tendsto_volume_lineSection (hmono : Monotone P) (hPK : ∀ j, P j ⊆ K)
    (hnull : volume (K \ ⋃ j, P j) = 0) (t : ℝ) :
    ∀ᵐ z : ℝ, Tendsto (fun j => volume (lineSection (P j) t z)) atTop
      (𝓝 (volume (lineSection K t z))) := by
  have h0 : volume ((fun x : ℝ × ℝ => (x.1 - t * x.2, x.2)) ⁻¹' (K \ ⋃ j, P j)) = 0 :=
    (measurePreserving_shearMap t).quasiMeasurePreserving.preimage_null hnull
  rw [Measure.volume_eq_prod] at h0
  filter_upwards [Measure.measure_ae_null_of_prod_null h0] with z hz
  have hU : (⋃ j, lineSection (P j) t z : Set ℝ) =ᵐ[volume] lineSection K t z := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 (iUnion_subset fun j => lineSection_mono (hPK j) t z)]
      exact measure_empty
    · refine measure_mono_null ?_ hz
      rintro y ⟨hyK, hyU⟩
      refine ⟨hyK, fun h => hyU ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, hj⟩
  rw [← measure_congr hU]
  exact tendsto_measure_iUnion_atTop fun i j hij => lineSection_mono (hmono hij) t z

/-- **Convergence of the densities of `Z + t Y` along nested subsets.** The densities for the
uniform laws on `P j` are uniformly bounded, vanish outside a common bounded interval, and
converge almost everywhere to the density for the uniform law on `K`. -/
theorem lineDensity_nested (hKc : IsCompact K) (hPm : ∀ j, MeasurableSet (P j))
    (hP0 : 0 < volume (P 0)) (hmono : Monotone P) (hPK : ∀ j, P j ⊆ K)
    (hnull : volume (K \ ⋃ j, P j) = 0) (t : ℝ) :
    ∃ C ρ : ℝ, (∀ j z, 0 ≤ lineDensity (uniformDensity (P j)) t z) ∧
      (∀ j z, lineDensity (uniformDensity (P j)) t z ≤ C) ∧
      (∀ j z, ρ < |z| → lineDensity (uniformDensity (P j)) t z = 0) ∧
      ∀ᵐ z : ℝ, Tendsto (fun j => lineDensity (uniformDensity (P j)) t z) atTop
        (𝓝 (lineDensity (uniformDensity K) t z)) := by
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  -- the sections of `K` lie in `[-R, R]` and are empty for `|z| > R (1 + |t|)`
  have hcoord : ∀ {a b : ℝ}, (a, b) ∈ K → |a| ≤ R ∧ |b| ≤ R := by
    intro a b hab
    have h := hR hab
    rw [mem_closedBall_zero_iff, Prod.norm_def] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  have hsecK : ∀ z, lineSection K t z ⊆ Icc (-R) R := fun z y hy => abs_le.1 (hcoord hy).2
  have hsec0 : ∀ z, R * (1 + |t|) < |z| → lineSection K t z = ∅ := by
    intro z hz
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨h1, h2⟩ := hcoord hy
    have h3 : |z| ≤ |z - t * y| + |t| * |y| := by
      rw [← abs_mul]
      calc |z| = |(z - t * y) + t * y| := by ring_nf
        _ ≤ |z - t * y| + |t * y| := abs_add_le _ _
    have h4 : |t| * |y| ≤ |t| * R := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    nlinarith
  have hsecfin : ∀ z, volume (lineSection K t z) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (hsecK z))
  -- the normalizing constants
  have hvfin : ∀ j, volume (P j) ≠ ⊤ := fun j => ne_top_of_le_ne_top hKfin (measure_mono (hPK j))
  have hv0 : 0 < (volume (P 0)).toReal := ENNReal.toReal_pos hP0.ne' (hvfin 0)
  have hvj : ∀ j, (volume (P 0)).toReal ≤ (volume (P j)).toReal := fun j =>
    ENNReal.toReal_mono (hvfin j) (measure_mono (hmono (Nat.zero_le j)))
  have hinv : ∀ j, (volume (P j)).toReal⁻¹ ≤ (volume (P 0)).toReal⁻¹ := fun j =>
    inv_anti₀ hv0 (hvj j)
  have hsecj : ∀ j z, (volume (lineSection (P j) t z)).toReal ≤ (volume (Icc (-R) R)).toReal :=
    fun j z => ENNReal.toReal_mono measure_Icc_lt_top.ne
      (measure_mono ((lineSection_mono (hPK j) t z).trans (hsecK z)))
  refine ⟨(volume (P 0)).toReal⁻¹ * (volume (Icc (-R) R)).toReal, R * (1 + |t|),
    fun j z => ?_, fun j z => ?_, fun j z hz => ?_, ?_⟩
  · rw [lineDensity_uniformDensity (hPm j)]
    positivity
  · rw [lineDensity_uniformDensity (hPm j)]
    exact mul_le_mul (hinv j) (hsecj j z) ENNReal.toReal_nonneg (inv_nonneg.2 hv0.le)
  · rw [lineDensity_uniformDensity (hPm j),
      subset_empty_iff.1 ((lineSection_mono (hPK j) t z).trans (hsec0 z hz).subset)]
    simp
  · have hvol : Tendsto (fun j => (volume (P j)).toReal⁻¹) atTop (𝓝 (volume K).toReal⁻¹) := by
      refine Tendsto.inv₀ ((ENNReal.tendsto_toReal hKfin).comp
        (tendsto_volume_nested hmono hPK hnull)) ?_
      exact (hv0.trans_le (ENNReal.toReal_mono hKfin (measure_mono (hPK 0)))).ne'
    filter_upwards [ae_tendsto_volume_lineSection hmono hPK hnull t] with z hz
    simp_rw [lineDensity_uniformDensity (hPm _), lineDensity_uniformDensity hKc.measurableSet]
    exact hvol.mul ((ENNReal.tendsto_toReal (hsecfin z)).comp hz)

end Nested

/-- **Dominated convergence for integral functionals of densities.** If the functions `p j` are
uniformly bounded, vanish outside a common bounded interval and converge almost everywhere to
`p'`, then `∫ w(z) ψ(p j z) dz → ∫ w(z) ψ(p' z) dz` for continuous `w`, `ψ` with `ψ 0 = 0`. -/
theorem tendsto_integral_mul_comp_of_bounded {p : ℕ → ℝ → ℝ} {p' : ℝ → ℝ} {C ρ : ℝ}
    (hmeas : ∀ j, AEStronglyMeasurable (p j) volume) (h0 : ∀ j z, 0 ≤ p j z)
    (hC : ∀ j z, p j z ≤ C) (hρ : ∀ j z, ρ < |z| → p j z = 0)
    (hlim : ∀ᵐ z : ℝ, Tendsto (fun j => p j z) atTop (𝓝 (p' z))) {w ψ : ℝ → ℝ}
    (hw : Continuous w) (hψ : Continuous ψ) (hψ0 : ψ 0 = 0) :
    Tendsto (fun j => ∫ z, w z * ψ (p j z)) atTop (𝓝 (∫ z, w z * ψ (p' z))) := by
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc (-ρ) ρ))
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn (s := Icc 0 C))
  refine tendsto_integral_of_dominated_convergence
    ((Icc (-ρ) ρ).indicator fun _ => Mw * Mψ)
    (fun j => hw.aestronglyMeasurable.mul (hψ.comp_aestronglyMeasurable (hmeas j)))
    ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne))
    (fun j => ae_of_all _ fun z => ?_) ?_
  · by_cases hz : z ∈ Icc (-ρ) ρ
    · rw [indicator_of_mem hz, norm_mul]
      exact mul_le_mul (hMw z hz) (hMψ _ ⟨h0 j z, hC j z⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hMw z hz))
    · rw [indicator_of_notMem hz, hρ j z (not_le.1 fun h => hz (abs_le.1 h)), hψ0, mul_zero,
        norm_zero]
  · filter_upwards [hlim] with z hz
    exact ((hψ.tendsto _).comp hz).const_mul _

end PlanarApprox

end BNT
