/-
# Nested inner polygons of a centrally symmetric planar convex body

A centrally symmetric planar convex body `K` contains an increasing sequence of centrally
symmetric polygons with nonempty interior whose union covers `K` up to a Lebesgue-null set
(the union contains the interior of `K`, and the boundary of a convex set is null).
-/
import BNT.Planar.Defs

open MeasureTheory Set Filter Topology

namespace BNT

namespace PlanarApprox

lemma symmPolygon_mono {S T : Finset (ℝ × ℝ)} (h : S ⊆ T) : symmPolygon S ⊆ symmPolygon T :=
  convexHull_mono (union_subset_union (Finset.coe_subset.2 h) (image_mono (Finset.coe_subset.2 h)))

lemma subset_symmPolygon (S : Finset (ℝ × ℝ)) : (S : Set (ℝ × ℝ)) ⊆ symmPolygon S :=
  subset_union_left.trans (subset_convexHull ℝ _)

lemma convex_symmPolygon (S : Finset (ℝ × ℝ)) : Convex ℝ (symmPolygon S) :=
  convex_convexHull ℝ _

lemma isCompact_symmPolygon (S : Finset (ℝ × ℝ)) : IsCompact (symmPolygon S) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (S.finite_toSet.union (S.finite_toSet.image _))

lemma measurableSet_symmPolygon (S : Finset (ℝ × ℝ)) : MeasurableSet (symmPolygon S) :=
  (isCompact_symmPolygon S).measurableSet

/-- A centrally symmetric polygon with vertices in a centrally symmetric convex set is contained
in it. -/
lemma symmPolygon_subset {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K)
    {S : Finset (ℝ × ℝ)} (h : (S : Set (ℝ × ℝ)) ⊆ K) : symmPolygon S ⊆ K := by
  refine convexHull_min (union_subset h ?_) hconv
  rintro _ ⟨x, hx, rfl⟩
  exact hsymm x (h hx)

end PlanarApprox

open PlanarApprox in
/-- **Nested inner polygons.** A centrally symmetric planar convex body contains an increasing
sequence of centrally symmetric polygons with nonempty interior which exhausts it up to a
Lebesgue-null set. -/
theorem exists_nested_symmPolygon {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    ∃ S : ℕ → Finset (ℝ × ℝ), (∀ j, (interior (symmPolygon (S j))).Nonempty) ∧
      Monotone (fun j => symmPolygon (S j)) ∧ (∀ j, symmPolygon (S j) ⊆ K) ∧
      volume (K \ ⋃ j, symmPolygon (S j)) = 0 := by
  obtain ⟨hconv, hcomp, hint, hsymm⟩ := hK
  -- a finite subset of `K` with full affine span
  obtain ⟨s, hsK, hsind, hsspan⟩ :=
    isOpen_interior.exists_subset_affineIndependent_span_eq_top hint
  have hsfin : s.Finite := (finiteDimensional_iff_setFinite ℝ hsind).1 inferInstance
  -- a dense sequence in `K`
  obtain ⟨d, hdK, hdc, hKd⟩ := hcomp.exists_countable_dense_subset
  have hdne : d.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hKd
    obtain ⟨x, hx⟩ := hint
    exact hKd (interior_subset hx)
  obtain ⟨f, rfl⟩ := hdc.exists_eq_range hdne
  let S : ℕ → Finset (ℝ × ℝ) := fun j => hsfin.toFinset ∪ (Finset.range (j + 1)).image f
  have hSmono : Monotone S := fun i j hij =>
    Finset.union_subset_union_right
      (Finset.image_subset_image (Finset.range_subset_range.2 (by omega)))
  have hSK : ∀ j, (S j : Set (ℝ × ℝ)) ⊆ K := by
    intro j x hx
    simp only [S, Finset.coe_union, Finite.coe_toFinset, Finset.coe_image, mem_union,
      mem_image] at hx
    rcases hx with hx | ⟨n, -, rfl⟩
    · exact interior_subset (hsK hx)
    · exact hdK (mem_range_self n)
  have hPmono : Monotone (fun j => symmPolygon (S j)) := fun i j hij =>
    symmPolygon_mono (hSmono hij)
  have hPint : ∀ j, (interior (symmPolygon (S j))).Nonempty := by
    intro j
    rw [symmPolygon, interior_convexHull_nonempty_iff_affineSpan_eq_top]
    refine top_unique (hsspan ▸ affineSpan_mono ℝ ?_)
    intro x hx
    exact Or.inl (by simp [S, hx])
  refine ⟨S, hPint, hPmono, fun j => symmPolygon_subset hconv hsymm (hSK j), ?_⟩
  -- the union is convex and dense in `K`, hence contains the interior of `K`
  set U := ⋃ j, symmPolygon (S j) with hU
  have hUconv : Convex ℝ U := hPmono.directed_le.convex_iUnion fun j => convex_symmPolygon _
  have hUint : (interior U).Nonempty :=
    (hPint 0).mono (interior_mono (subset_iUnion (fun j => symmPolygon (S j)) 0))
  have hKU : K ⊆ closure U := by
    refine hKd.trans (closure_mono (range_subset_iff.2 fun n => mem_iUnion.2 ⟨n, ?_⟩))
    exact subset_symmPolygon _ (by simp [S]; exact Or.inr ⟨n, by omega, rfl⟩)
  have hKint : interior K ⊆ U :=
    calc interior K ⊆ interior (closure U) := interior_mono hKU
      _ = interior U := hUconv.interior_closure_eq_interior_of_nonempty_interior hUint
      _ ⊆ U := interior_subset
  refine measure_mono_null (t := frontier K) ?_ (hconv.addHaar_frontier volume)
  rintro x ⟨hxK, hxU⟩
  exact ⟨subset_closure hxK, fun h => hxU (hKint h)⟩

end BNT
