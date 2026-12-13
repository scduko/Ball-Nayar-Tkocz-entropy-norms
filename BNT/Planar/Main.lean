/-
# The exact constant for uniform measures in the plane (Theorem 8.1)

A centrally symmetric planar convex body is approximated from within by centrally symmetric
polygons, with convergence of the entropy exponentials and standard deviations of all projections.
Hence `N_q - min Γ_q · σ` is convex along lines of projections for every centrally symmetric
planar convex body, and `min_{0 ≤ t ≤ 1} Γ_q(t)` is a deficit constant for all uniform laws on
centrally symmetric convex bodies in the plane. The square shows that it is the best one.
-/
import BNT.Planar.Polygon
import BNT.Square.Upper
import BNT.Planar.Approx.Convergence

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- Approximation of a centrally symmetric planar convex body by centrally symmetric polygons:
the entropy exponentials and standard deviations of all projections converge. -/
theorem exists_symmPolygon_approx {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    ∃ S : ℕ → Finset (ℝ × ℝ), (∀ j, (interior (symmPolygon (S j))).Nonempty) ∧
      ∀ q : ℝ, 0 < q → ∀ t : ℝ,
        Tendsto (fun j => entropyPow q (lineDensity (uniformDensity (symmPolygon (S j))) t)) atTop
          (𝓝 (entropyPow q (lineDensity (uniformDensity K) t))) ∧
        Tendsto (fun j => stdDev (lineDensity (uniformDensity (symmPolygon (S j))) t)) atTop
          (𝓝 (stdDev (lineDensity (uniformDensity K) t))) := by
  obtain ⟨S, hS, hmono, hSK, hnull⟩ := exists_nested_symmPolygon hK
  refine ⟨S, hS, fun q hq t => ?_⟩
  have hPm : ∀ j, MeasurableSet (symmPolygon (S j)) := fun j =>
    PlanarApprox.measurableSet_symmPolygon (S j)
  -- uniform bounds and almost everywhere convergence of the densities of `Z + t Y`
  obtain ⟨C, ρ, h0, hC, hρ, hlim⟩ := PlanarApprox.lineDensity_nested hK.2.1 hPm
    (Measure.measure_pos_of_nonempty_interior volume (hS 0)) hmono hSK hnull t
  have key : ∀ w ψ : ℝ → ℝ, Continuous w → Continuous ψ → ψ 0 = 0 →
      Tendsto (fun j => ∫ z, w z * ψ (lineDensity (uniformDensity (symmPolygon (S j))) t z)) atTop
        (𝓝 (∫ z, w z * ψ (lineDensity (uniformDensity K) t z))) := fun w ψ hw hψ hψ0 =>
    PlanarApprox.tendsto_integral_mul_comp_of_bounded
      (fun j => (PlanarApprox.measurable_lineDensity_uniformDensity (hPm j) t).aestronglyMeasurable)
      h0 hC hρ hlim hw hψ hψ0
  constructor
  · unfold entropyPow
    split_ifs with hq1
    · -- the Shannon case
      have h := key (fun _ => 1) Real.negMulLog continuous_const Real.continuous_negMulLog
        Real.negMulLog_zero
      simp only [one_mul] at h
      exact (Real.continuous_exp.tendsto _).comp h
    · have h := key (fun _ => 1) (fun x => x ^ q) continuous_const
        (Real.continuous_rpow_const hq.le) (Real.zero_rpow hq.ne')
      simp only [one_mul] at h
      have hpos := DefMain.integral_rpow_lineDensity_pos hK.isEvenLogConcaveDensity hq t
      exact (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp h
  · unfold stdDev
    have h2 := key (fun z => z ^ 2) id (continuous_pow 2) continuous_id rfl
    have h1 := key (fun z => z) id continuous_id continuous_id rfl
    exact (Real.continuous_sqrt.tendsto _).comp (h2.sub (h1.pow 2))

/-- **Theorem 8.1**, lower bound, planar form: `N_q - min Γ_q · σ` is convex along the lines of
projections of the uniform law on a centrally symmetric planar convex body. -/
theorem lineConvex_uniformDensity {q : ℝ} (hq : 0 < q) {K : Set (ℝ × ℝ)}
    (hK : IsSymmConvexBody K) : LineConvex q (planarConst q) (uniformDensity K) := by
  obtain ⟨S, hS, hlim⟩ := exists_symmPolygon_approx hK
  exact ConvexOn.of_tendsto (Eventually.of_forall fun j => lineConvex_symmPolygon hq (hS j))
    fun t => ((hlim q hq t).1).sub (((hlim q hq t).2).const_mul (planarConst q))

/-- **Theorem 8.1**, lower bound: `min_{0 ≤ t ≤ 1} Γ_q(t)` is a deficit constant for the uniform
law on every centrally symmetric convex body in the plane. -/
theorem isDeficitConstUnif_two_planarConst {q : ℝ} (hq : 0 < q) :
    IsDeficitConstUnif q 2 (planarConst q) :=
  isDeficitConstUnif_two_of_lineConvex hq fun _ hK => lineConvex_uniformDensity hq hK

/-- **Meckes' bound** `det Σ ≤ |K|² / 144` for centrally symmetric planar convex bodies, in
unnormalized form. -/
theorem det_moment_le {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    (∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2 ≤
      (volume K).toReal ^ 4 / 144 := by
  obtain ⟨S, hS, hmono, hSK, hnull⟩ := exists_nested_symmPolygon hK
  have hPm : ∀ j, MeasurableSet (symmPolygon (S j)) := fun j =>
    PlanarApprox.measurableSet_symmPolygon (S j)
  -- the moments and the areas of the polygons converge
  have key : ∀ φ : ℝ × ℝ → ℝ, Continuous φ →
      Tendsto (fun j => ∫ x in symmPolygon (S j), φ x) atTop (𝓝 (∫ x in K, φ x)) := fun φ hφ =>
    PlanarApprox.tendsto_setIntegral_nested hPm hmono hSK hnull
      (hφ.continuousOn.integrableOn_compact hK.2.1)
  have hvol : Tendsto (fun j => (volume (symmPolygon (S j))).toReal) atTop
      (𝓝 (volume K).toReal) :=
    (ENNReal.tendsto_toReal hK.2.1.measure_lt_top.ne).comp
      (PlanarApprox.tendsto_volume_nested hmono hSK hnull)
  exact le_of_tendsto_of_tendsto'
    (((key (fun x => x.1 ^ 2) (by fun_prop)).mul (key (fun x => x.2 ^ 2) (by fun_prop))).sub
      ((key (fun x => x.1 * x.2) (by fun_prop)).pow 2))
    ((hvol.pow 4).div_const 144) fun j => det_moment_le_of_polygon (S j) (hS j)

end BNT
