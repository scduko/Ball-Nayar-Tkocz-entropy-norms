/-
# The square: (7.2) and the endpoint `q = ∞` in the paper's form

* `Square.iteratedDeriv_entropyPow_div_stdDev`: equation (7.2), `N_q''(t)/σ''(t) = Γ_q(t)` for the
  square and `0 < t < 1`.
* `Square.isLeast_planarConst`: `min_{[0,1]} Γ_q = Γ_q(t_q)` is attained on `[0, 1]`.
* `Square.not_deficit_entropyNormTop`: at `q = ∞` the deficit bound (1.3) fails for the uniform
  law on the square, for every positive constant (Section 7.1).
-/
import BNT.Square.Upper

open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal

namespace BNT

namespace Square

/-- **Equation (7.2)**: for `0 < t < 1` the ratio of the second derivatives of
`N_q(U + tV)` and `σ(U + tV)`, `(U, V)` uniform on the square `[-1, 1]²`, is `Γ_q(t)`. -/
theorem iteratedDeriv_entropyPow_div_stdDev {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun s => entropyPow q (lineDensity (uniformDensity squareBody) s)) t /
      iteratedDeriv 2 (fun s => stdDev (lineDensity (uniformDensity squareBody) s)) t =
      Square.gamma q t := by
  have hI : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
  have hN0 : (fun s => entropyPow q (lineDensity (uniformDensity squareBody) s)) =ᶠ[nhds t]
      fun s => 2 * Square.pow q s := by
    filter_upwards [hI] with s hs
    exact Square.entropyPow_lineDensity hq (Ioo_subset_Icc_self hs)
  have hN1 : deriv (fun s => 2 * Square.pow q s) =ᶠ[nhds t]
      fun s => 2 * (Square.pow q s ^ q / (1 + q)) := by
    filter_upwards [hI] with s hs
    exact ((Square.Upper.hasDerivAt_pow hq (Ioo_subset_Icc_self hs)).const_mul 2).deriv
  have hN2 : iteratedDeriv 2 (fun s => entropyPow q (lineDensity (uniformDensity squareBody) s)) t
      = 2 * (q / (1 + q) ^ 2 * Square.pow q t ^ (2 * q - 1)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hN0.deriv.trans hN1).deriv_eq]
    exact ((Square.Upper.hasDerivAt_pow_rpow hq (Ioo_subset_Icc_self ht)).const_mul 2).deriv
  have hS0 : (fun s => stdDev (lineDensity (uniformDensity squareBody) s)) =
      fun s : ℝ => √((1 + s ^ 2) / 3) := funext Square.stdDev_lineDensity
  have hS1 : deriv (fun s : ℝ => √((1 + s ^ 2) / 3)) =
      fun s => s / (3 * √((1 + s ^ 2) / 3)) :=
    funext fun s => (Square.Upper.hasDerivAt_sigma s).deriv
  have hS2 : iteratedDeriv 2 (fun s => stdDev (lineDensity (uniformDensity squareBody) s)) t
      = 1 / (9 * √((1 + t ^ 2) / 3) ^ 3) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hS0, hS1]
    exact (Square.Upper.hasDerivAt_sigma' t).deriv
  rw [hN2, hS2, Square.gamma, Square.Upper.rpow_three_halves_eq]
  have hσ : 0 < √((1 + t ^ 2) / 3) := Real.sqrt_pos.2 (by positivity)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination (-3 * Square.pow q t ^ (2 * q - 1)) * h3

/-- `planarConst q = Γ_q(t_q)` is the least value of `Γ_q` on `[0, 1]`. -/
theorem isLeast_planarConst {q : ℝ} (hq : 0 < q) :
    IsLeast (Square.gamma q '' Icc 0 1) (planarConst q) :=
  ⟨⟨Square.tq q, Square.tq_mem_Icc hq, rfl⟩, by
    rintro _ ⟨t, ht, rfl⟩
    exact planarConst_le_gamma hq ht⟩

/-- **No positive deficit constant at `q = ∞`** (Section 7.1): for the uniform law on the square
`[-1, 1]²` and every `c > 0`, the deficit bound (1.3) fails for `N_∞`. -/
theorem not_deficit_entropyNormTop {c : ℝ} (hc : 0 < c) :
    ¬ ∀ u v : EuclideanSpace ℝ (Fin 2),
      c * (stdDevNorm (uniformDensity squareBodyE) u + stdDevNorm (uniformDensity squareBodyE) v
          - stdDevNorm (uniformDensity squareBodyE) (u + v)) ≤
        entropyNormTop (uniformDensity squareBodyE) u +
          entropyNormTop (uniformDensity squareBodyE) v -
          entropyNormTop (uniformDensity squareBodyE) (u + v) := by
  intro h
  have hf : IsEvenLogConcaveDensityOn (uniformDensity squareBodyE) :=
    isSymmConvexBody_squareBodyE.isEvenLogConcaveDensityOn
  have hF := isSymmConvexBody_squareBody.isEvenLogConcaveDensity
  have hFm := isSymmConvexBody_squareBody.measurable_uniformDensity
  have hlaw : (lawOf (uniformDensity squareBodyE)).map
      (fun x => (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (uniformDensity squareBody x) := by
    have hE : uniformDensity squareBodyE = ofPlane (uniformDensity squareBody) :=
      uniformDensity_preimage_plane (measurableSet_Icc.prod measurableSet_Icc)
    rw [hE]
    exact lawOf_ofPlane_map hFm hF.logConcave.nonneg
  have key : ∀ t : ℝ,
      entropyNormTop (uniformDensity squareBodyE)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        entropyPowTop (lineDensity (uniformDensity squareBody) t) ∧
      stdDevNorm (uniformDensity squareBodyE)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        stdDev (lineDensity (uniformDensity squareBody) t) := by
    intro t
    have hw : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro h0
      have := (LinearIndependent.pair_iff.1 linearIndependent_single_fin_two 1 t
        (by simpa using h0)).1
      exact one_ne_zero this
    have hA : Measurable fun x : EuclideanSpace ℝ (Fin 2) =>
        (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ,
          ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) :=
      (HigherDim.measurable_inner_left _).prodMk (HigherDim.measurable_inner_left _)
    have hlaw' : (lawOf (uniformDensity squareBodyE)).map
        (fun x => ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ) =
        volume.withDensity fun s =>
          ENNReal.ofReal (lineDensity (uniformDensity squareBody) t s) := by
      rw [← map_line_withDensity_ofReal hF hFm t, ← hlaw,
        Measure.map_map (g := fun x : ℝ × ℝ => x.1 + t * x.2)
          (measurable_fst.add (measurable_const.mul measurable_snd)) hA]
      congr 1
      funext x
      simp [inner_add_left, real_inner_smul_left]
    exact ⟨HigherDim.entropyNormTop_eq_of_law hw (measurable_lineDensity hFm t)
        (hF.lineDensity_nonneg t) hlaw',
      (hf.entropyNorm_line linearIndependent_single_fin_two hFm hF hlaw 1 t).2⟩
  apply Square.not_convexOn_entropyPowTop_sub hc
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have h1 := h (a • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    (b • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [hf.entropyNormTop_smul, hf.entropyNormTop_smul, HigherDim.stdDevNorm_smul,
    HigherDim.stdDevNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  have hpt : a • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
      b • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (a • s + b • t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, smul_eq_mul, smul_eq_mul,
      add_add_add_comm, ← add_smul, hab, one_smul]
  rw [hpt] at h1
  simp only [(key _).1, (key _).2, smul_eq_mul] at h1
  simp only [smul_eq_mul]
  linarith

end Square

end BNT
