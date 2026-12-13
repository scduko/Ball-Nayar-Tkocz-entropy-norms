/-
# The curvature bound for polygons (Section 8)

For the uniform law on a chord body satisfying Meckes' determinant bound, the covariance identity
(8.3), the chord bound (8.4), and the comparison with the square (Lemma 8.2) give the curvature
bound `N_q''(0) ≥ min Γ_q · σ''(0)`.

For a centrally symmetric polygon the sheared polygon `{(z + s y, y)}` is a chord body for all but
finitely many `s` (we exclude every parameter at which two of the points `±P`, `P ∈ S`, have the
same abscissa; these include the parameters at which an edge becomes vertical). Hence
`s ↦ N_q(Z + s Y) - min Γ_q · σ(Z + s Y)` is convex between exceptional parameters. At an
exceptional parameter its left derivative is at most its right derivative, because `N_q` is convex
(Theorem 1.1) and `σ` is smooth. Thus it is convex on the whole line.

The auxiliary files in `BNT/Planar/Polygon/` contain:

* `Normalize.lean`, `Curvature.lean` : the normalization `ℓ(0) = 1`, `|K| = 4` of the half-chord
  and the dictionary between the uniform law on a chord body and its half-chord, giving the
  curvature bound `min Γ_q · σ''(0) ≤` (right side of (8.4));
* `Concave.lean` : concave Lipschitz functions are primitives of antitone functions;
* `ChordStructure.lean` : the convex hull of a finite centrally symmetric set with pairwise
  distinct abscissas is a chord body;
* `Glue.lean` : convexity of `N - ψ` across finitely many exceptional points.
-/
import BNT.Planar.ChordVariation
import BNT.Planar.ChordBound
import BNT.Planar.SquareComparison
import BNT.Planar.Meckes
import BNT.Planar.Polygon.Glue
import BNT.Planar.Polygon.ChordStructure
import BNT.Planar.Polygon.Curvature
import BNT.Convexity

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- **The curvature bound** (from (8.6) and Lemma 8.2) for a chord body satisfying the
determinant bound: `N_q''(0) ≥ min Γ_q · σ''(0)`, where `σ''(0) = det Σ / σ(0)³`. -/
theorem IsChordBody.curvature {K : Set (ℝ × ℝ)} {R : ℝ} {a g : ℝ → ℝ}
    (hK : IsChordBody K R a g) {q : ℝ} (hq : 0 < q)
    (hdet : (∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2 ≤
      (volume K).toReal ^ 4 / 144) :
    ∃ (N' : ℝ → ℝ) (N'' : ℝ),
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => entropyPow q (lineDensity (uniformDensity K) t)) (N' t) t) ∧
      HasDerivAt N' N'' 0 ∧
      planarConst q * ((planarMoment (uniformDensity K) 2 0 * planarMoment (uniformDensity K) 0 2 -
          planarMoment (uniformDensity K) 1 1 ^ 2) /
        (planarMoment (uniformDensity K) 2 0 * √(planarMoment (uniformDensity K) 2 0))) ≤ N'' := by
  obtain ⟨N', hN', hN''⟩ := hK.second_variation hq
  refine ⟨N', _, hN', hN'', ?_⟩
  have hbound := chord_covariance_bound hq hK.R_pos hK.anti hK.g_eq hK.g_end hK.g_zero_pos
  have hF := hK.isSymmConvexBody.isEvenLogConcaveDensity
  have hNnn : 0 ≤ q * entropyPow q (lineDensity (uniformDensity K) 0) :=
    mul_nonneg hq.le (HigherDim.entropyPow_nonneg fun z => hF.lineDensity_nonneg 0 z)
  exact (Polygon.curvature_bound hK hq hdet).trans (mul_le_mul_of_nonneg_left hbound hNnn)

namespace Polygon

/-- The horizontal shear `(z, y) ↦ (z + s y, y)` is linear. -/
lemma isLinearMap_shear (s : ℝ) : IsLinearMap ℝ (fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) :=
  ⟨fun x y => by ext <;> simp; ring, fun c x => by ext <;> simp; ring⟩

/-- A shear maps a set with nonempty interior to a set with nonempty interior. -/
lemma interior_shear_image_nonempty (s : ℝ) {K : Set (ℝ × ℝ)} (h : (interior K).Nonempty) :
    (interior ((fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' K)).Nonempty := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(p.1 + s * p.2, p.2), ?_⟩
  rw [mem_interior]
  refine ⟨(fun x : ℝ × ℝ => (x.1 - s * x.2, x.2)) ⁻¹' interior K, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨(x.1 - s * x.2, x.2), interior_subset hx, by ext <;> simp⟩
  · exact isOpen_interior.preimage (by fun_prop)
  · simpa using hp

/-- The second moments of a sheared density. -/
lemma planarMoment_shear {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (s : ℝ) :
    planarMoment (shear s F) 2 0 =
        planarMoment F 2 0 + 2 * s * planarMoment F 1 1 + s ^ 2 * planarMoment F 0 2 ∧
      planarMoment (shear s F) 1 1 = planarMoment F 1 1 + s * planarMoment F 0 2 ∧
      planarMoment (shear s F) 0 2 = planarMoment F 0 2 := by
  have key : ∀ t, planarMoment (shear s F) 2 0 + 2 * t * planarMoment (shear s F) 1 1 +
      t ^ 2 * planarMoment (shear s F) 0 2 =
      planarMoment F 2 0 + 2 * (s + t) * planarMoment F 1 1 + (s + t) ^ 2 * planarMoment F 0 2 := by
    intro t
    rw [← (hF.shear' s).integral_sq_lineDensity t, lineDensity_shear,
      hF.integral_sq_lineDensity (s + t)]
  have h0 := key 0
  have h1 := key 1
  have h2 := key (-1)
  refine ⟨by linarith, by linarith, by linarith⟩

end Polygon

/-- The image of a centrally symmetric polygon under a shear is a centrally symmetric polygon. -/
theorem shear_image_symmPolygon (s : ℝ) (S : Finset (ℝ × ℝ)) :
    (fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' symmPolygon S =
      symmPolygon (S.image fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) := by
  have e : (fun x : ℝ × ℝ => ((-x).1 + s * (-x).2, (-x).2)) =
      fun x => -(x.1 + s * x.2, x.2) := by
    funext x
    ext <;> simp
    ring
  unfold symmPolygon
  rw [(Polygon.isLinearMap_shear s).image_convexHull, image_union, Finset.coe_image, image_image,
    image_image, e]

/-- For all but finitely many `s` (those at which two generating points have the same abscissa),
the sheared polygon is a chord body; in particular it has no vertical edge. -/
theorem exists_finset_isChordBody_shear {S : Finset (ℝ × ℝ)}
    (hS : (interior (symmPolygon S)).Nonempty) :
    ∃ E : Finset ℝ, ∀ s ∉ E, ∃ (R : ℝ) (a g : ℝ → ℝ),
      IsChordBody ((fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' symmPolygon S) R a g := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℝ × ℝ), T = S ∪ S.image (fun x => -x) := ⟨_, rfl⟩
  have hTK : symmPolygon S = convexHull ℝ (T : Set (ℝ × ℝ)) := by
    rw [hT, symmPolygon, Finset.coe_union, Finset.coe_image]
  have hTsymm : ∀ P ∈ T, -P ∈ T := by
    intro P hP
    rw [hT, Finset.mem_union, Finset.mem_image] at hP ⊢
    rcases hP with hP | ⟨Q, hQ, rfl⟩
    · exact Or.inr ⟨P, hP, rfl⟩
    · exact Or.inl (by simpa using hQ)
  refine ⟨(T ×ˢ T).image (fun PQ => (PQ.1.1 - PQ.2.1) / (PQ.2.2 - PQ.1.2)), fun s hs => ?_⟩
  have hKs : (fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' symmPolygon S =
      convexHull ℝ ((T.image fun x : ℝ × ℝ => (x.1 + s * x.2, x.2) : Finset (ℝ × ℝ)) :
        Set (ℝ × ℝ)) := by
    rw [hTK, (Polygon.isLinearMap_shear s).image_convexHull, Finset.coe_image]
  have hint : (interior ((fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' symmPolygon S)).Nonempty :=
    Polygon.interior_shear_image_nonempty s hS
  rw [hKs] at hint ⊢
  refine Polygon.isChordBody_convexHull ?_ hint ?_
  · intro P hP
    rw [Finset.mem_image] at hP ⊢
    obtain ⟨Q, hQ, rfl⟩ := hP
    refine ⟨-Q, hTsymm Q hQ, ?_⟩
    ext <;> simp
    ring
  · intro P hP P' hP' h
    rw [Finset.mem_image] at hP hP'
    obtain ⟨Q, hQ, rfl⟩ := hP
    obtain ⟨Q', hQ', rfl⟩ := hP'
    simp only at h
    by_contra hne
    have hQne : Q ≠ Q' := fun h => hne (by rw [h])
    have h2 : Q'.2 - Q.2 ≠ 0 := by
      intro h2
      apply hQne
      have h3 : Q.2 = Q'.2 := by linarith
      ext
      · rw [h3] at h
        linarith
      · exact h3
    apply hs
    rw [Finset.mem_image]
    refine ⟨(Q, Q'), Finset.mem_product.2 ⟨hQ, hQ'⟩, ?_⟩
    simp only
    rw [div_eq_iff h2]
    linarith

namespace Polygon

/-- At a parameter `s` at which the sheared polygon is a chord body, `N_q` is differentiable near
`s`, its derivative is differentiable at `s`, and `N_q''(s) ≥ min Γ_q · σ''(s)`. -/
lemma exists_second_deriv {q : ℝ} (hq : 0 < q) {S : Finset (ℝ × ℝ)}
    (hS : (interior (symmPolygon S)).Nonempty) {s R : ℝ} {a g : ℝ → ℝ}
    (hch : IsChordBody ((fun x : ℝ × ℝ => (x.1 + s * x.2, x.2)) '' symmPolygon S) R a g) :
    ∃ (N' : ℝ → ℝ) (N'' : ℝ),
      (∀ᶠ u in 𝓝 s, HasDerivAt
        (fun t => entropyPow q (lineDensity (uniformDensity (symmPolygon S)) t)) (N' u) u) ∧
      HasDerivAt N' N'' s ∧
      planarConst q * ((planarMoment (uniformDensity (symmPolygon S)) 2 0 *
            planarMoment (uniformDensity (symmPolygon S)) 0 2 -
          planarMoment (uniformDensity (symmPolygon S)) 1 1 ^ 2) /
        ((planarMoment (uniformDensity (symmPolygon S)) 2 0 +
            2 * s * planarMoment (uniformDensity (symmPolygon S)) 1 1 +
            s ^ 2 * planarMoment (uniformDensity (symmPolygon S)) 0 2) *
          √(planarMoment (uniformDensity (symmPolygon S)) 2 0 +
            2 * s * planarMoment (uniformDensity (symmPolygon S)) 1 1 +
            s ^ 2 * planarMoment (uniformDensity (symmPolygon S)) 0 2))) ≤ N'' := by
  have hbody := isSymmConvexBody_symmPolygon hS
  have hF := hbody.isEvenLogConcaveDensity
  have hdet := det_moment_le_of_polygon (S.image fun x : ℝ × ℝ => (x.1 + s * x.2, x.2))
    (by rw [← shear_image_symmPolygon]; exact interior_shear_image_nonempty s hS)
  rw [← shear_image_symmPolygon] at hdet
  obtain ⟨N', N'', h1, h2, h3⟩ := hch.curvature hq hdet
  rw [← shear_uniformDensity] at h1 h3
  obtain ⟨m20, m11, m02⟩ := planarMoment_shear hF s
  rw [m20, m11, m02] at h3
  have hfun : (fun t => entropyPow q (lineDensity (shear s (uniformDensity (symmPolygon S))) t)) =
      fun t => entropyPow q (lineDensity (uniformDensity (symmPolygon S)) (s + t)) := by
    funext t
    rw [lineDensity_shear]
  rw [hfun] at h1
  refine ⟨fun u => N' (u - s), N'', ?_, ?_, ?_⟩
  · have ht : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 0) := by
      have h := (continuous_sub_right s).tendsto s
      rwa [sub_self] at h
    filter_upwards [ht.eventually h1] with u hu
    have h := HasDerivAt.comp_sub_const u s hu
    convert h using 1
    funext x
    simp
  · exact HasDerivAt.comp_sub_const s s (by rwa [sub_self])
  · have e : (planarMoment (uniformDensity (symmPolygon S)) 2 0 +
          2 * s * planarMoment (uniformDensity (symmPolygon S)) 1 1 +
          s ^ 2 * planarMoment (uniformDensity (symmPolygon S)) 0 2) *
          planarMoment (uniformDensity (symmPolygon S)) 0 2 -
        (planarMoment (uniformDensity (symmPolygon S)) 1 1 +
          s * planarMoment (uniformDensity (symmPolygon S)) 0 2) ^ 2 =
        planarMoment (uniformDensity (symmPolygon S)) 2 0 *
            planarMoment (uniformDensity (symmPolygon S)) 0 2 -
          planarMoment (uniformDensity (symmPolygon S)) 1 1 ^ 2 := by
      ring
    rw [e] at h3
    exact h3

end Polygon

/-- **Theorem 8.1 for polygons**: `N_q - min Γ_q · σ` is convex along the lines of projections
of the uniform law on a centrally symmetric polygon. -/
theorem lineConvex_symmPolygon {q : ℝ} (hq : 0 < q) {S : Finset (ℝ × ℝ)}
    (hS : (interior (symmPolygon S)).Nonempty) :
    LineConvex q (planarConst q) (uniformDensity (symmPolygon S)) := by
  have hbody := isSymmConvexBody_symmPolygon hS
  have hF := hbody.isEvenLogConcaveDensity
  obtain ⟨E, hE⟩ := exists_finset_isChordBody_shear hS
  obtain ⟨F, hFdef⟩ : ∃ F, F = uniformDensity (symmPolygon S) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = planarMoment F 2 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = planarMoment F 1 1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = planarMoment F 0 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = planarConst q := ⟨_, rfl⟩
  have hlocal : ∀ s ∉ E, ∃ (N' : ℝ → ℝ) (N'' : ℝ),
      (∀ᶠ u in 𝓝 s, HasDerivAt (fun t => entropyPow q (lineDensity F t)) (N' u) u) ∧
      HasDerivAt N' N'' s ∧
      c * ((a * d - b ^ 2) /
        ((a + 2 * s * b + s ^ 2 * d) * √(a + 2 * s * b + s ^ 2 * d))) ≤ N'' := by
    intro s hs
    obtain ⟨R, a', g, hch⟩ := hE s hs
    rw [hFdef, ha, hb, hd, hc, hFdef]
    exact Polygon.exists_second_deriv hq hS hch
  rw [← hFdef] at hF
  have hQpos : ∀ t, 0 < a + 2 * t * b + t ^ 2 * d := fun t => by
    rw [ha, hb, hd]
    exact Det.quad_pos hF t
  have hfun : (fun t => entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t)) =
      fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d) := by
    funext t
    rw [hF.stdDev_lineDensity, ha, hb, hd]
  unfold LineConvex
  rw [← hFdef, ← hc, hfun]
  have hN := convexOn_entropyPow_lineDensity hF hq
  have hψ : ∀ t, HasDerivAt (fun t => c * √(a + 2 * t * b + t ^ 2 * d))
      (c * (b + t * d) / √(a + 2 * t * b + t ^ 2 * d)) t :=
    fun t => DefMain.hasDerivAt_mul_sqrt_quad c a b d (hQpos t)
  have hψ' : ∀ t, HasDerivAt (fun t => c * (b + t * d) / √(a + 2 * t * b + t ^ 2 * d))
      (c * (a * d - b ^ 2) / ((a + 2 * t * b + t ^ 2 * d) * √(a + 2 * t * b + t ^ 2 * d))) t :=
    fun t => DefMain.hasDerivAt_mul_div_sqrt_quad c a b d (hQpos t)
  refine Polygon.convexOn_univ_of_finite_exceptions hN (fun t => (hψ t).differentiableAt) E
    fun x z hxz hdisj => ?_
  -- twice differentiability with nonnegative second derivative between exceptional parameters
  have key : ∀ s ∈ Ioo x z,
      DifferentiableAt ℝ
        (fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d)) s ∧
      ∃ D, HasDerivAt
        (deriv fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d)) D s ∧
        0 ≤ D := by
    intro s hs
    have hsE : s ∉ E := fun h => Set.disjoint_left.1 hdisj hs h
    obtain ⟨N', N'', h1, h2, h3⟩ := hlocal s hsE
    have hφ1 : ∀ᶠ u in 𝓝 s, HasDerivAt
        (fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d))
        (N' u - c * (b + u * d) / √(a + 2 * u * b + u ^ 2 * d)) u :=
      h1.mono fun u hu => hu.sub (hψ u)
    have hderiv_eq :
        (deriv fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d))
          =ᶠ[𝓝 s] fun u => N' u - c * (b + u * d) / √(a + 2 * u * b + u ^ 2 * d) :=
      hφ1.mono fun u hu => hu.deriv
    have hφ2 := h2.sub (hψ' s)
    refine ⟨hφ1.self_of_nhds.differentiableAt, _, hφ2.congr_of_eventuallyEq hderiv_eq, ?_⟩
    rw [mul_div_assoc]
    linarith
  have hcont : ContinuousOn
      (fun t => entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d)) (Icc x z) :=
    ((hN.continuousOn isOpen_univ).mono (subset_univ _)).sub
      (continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt).continuousOn
  refine convexOn_of_deriv2_nonneg (convex_Icc x z) hcont ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun s hs => (key s hs).1.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨D, hD, -⟩ := (key s hs).2
    exact hD.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨D, hD, hD0⟩ := (key s hs).2
    show 0 ≤ deriv (deriv fun t =>
      entropyPow q (lineDensity F t) - c * √(a + 2 * t * b + t ^ 2 * d)) s
    rw [hD.deriv]
    exact hD0

end BNT
