/-
# Centrally symmetric polygons
-/
import BNT.BestConst.Bridge

open MeasureTheory Real Set
open scoped Pointwise

namespace BNT

/-- The centrally symmetric convex polygon spanned by a finite set `S` of points of the plane:
the convex hull of `S ∪ -S`. -/
def symmPolygon (S : Finset (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ ((S : Set (ℝ × ℝ)) ∪ (fun x => -x) '' (S : Set (ℝ × ℝ)))

/-- A centrally symmetric polygon with nonempty interior is a centrally symmetric convex body. -/
theorem isSymmConvexBody_symmPolygon {S : Finset (ℝ × ℝ)}
    (hS : (interior (symmPolygon S)).Nonempty) :
    IsSymmConvexBody (symmPolygon S) := by
  refine ⟨convex_convexHull ℝ _, ?_, hS, ?_⟩
  · exact Set.Finite.isCompact_convexHull (𝕜 := ℝ)
      ((S.finite_toSet).union ((S.finite_toSet).image _))
  · intro x hx
    have hneg : -((S : Set (ℝ × ℝ)) ∪ (fun x => -x) '' (S : Set (ℝ × ℝ))) =
        (S : Set (ℝ × ℝ)) ∪ (fun x => -x) '' (S : Set (ℝ × ℝ)) := by
      rw [Set.image_neg_eq_neg, Set.union_neg, neg_neg, Set.union_comm]
    have : -x ∈ -symmPolygon S := Set.neg_mem_neg.mpr hx
    rwa [symmPolygon, ← convexHull_neg, hneg] at this

end BNT
