/-
# The covariance determinant of a centrally symmetric planar polygon (Section 8.3)

For a centrally symmetric convex polygon `K` in the plane, `det Σ ≤ |K|² / 144`, where `Σ` is the
covariance matrix of the uniform law on `K` (Meckes). Equivalently, for the unnormalized second
moments, `(∫_K x²)(∫_K y²) - (∫_K x y)² ≤ |K|⁴ / 144`, with equality for parallelograms.

The proof removes vertices: moving a vertex `B` parallel to the line through its neighbours `A`,
`C` (and `-B` symmetrically) preserves the area, and the determinant is a convex function of the
displacement, so it is at most its value at an endpoint of the motion, where the polygon has
fewer vertices.

The proof is organized as follows.

* `BNT/Planar/Meckes/Plane.lean` : the determinant `det2` of two vectors, null lines, affine maps
  of the plane and the change of variables formula.
* `BNT/Planar/Meckes/Moments.lean` : `BNT.Meckes.momDet`, its behaviour under linear maps and
  the equality `BNT.Meckes.momDet_parallelogram` for parallelograms.
* `BNT/Planar/Meckes/Decomp.lean` : `BNT.Meckes.Config` and the decomposition of the polygon
  into the polygon without the vertices `±B` and the two triangles at `±B`.
* `BNT/Planar/Meckes/Move.lean` : the vertex motion `BNT.Meckes.Config.exists_move`.
* `BNT/Planar/Meckes/Induction.lean` : the induction on the number of vertices,
  `BNT.Meckes.momDet_le_of_symm`.
-/
import BNT.Planar.Defs
import BNT.Planar.Meckes.Induction

open MeasureTheory Real Set

namespace BNT

set_option linter.unusedVariables false in
/-- **Meckes' bound** for centrally symmetric polygons, in unnormalized form. (The bound also
holds for degenerate polygons, for which both sides vanish, so the hypothesis `hS` is not used
in the proof.) -/
theorem det_moment_le_of_polygon (S : Finset (ℝ × ℝ)) (hS : (interior (symmPolygon S)).Nonempty) :
    (∫ x in symmPolygon S, x.1 ^ 2) * (∫ x in symmPolygon S, x.2 ^ 2) -
        (∫ x in symmPolygon S, x.1 * x.2) ^ 2 ≤
      (volume (symmPolygon S)).toReal ^ 4 / 144 := by
  classical
  have hsymm : ∀ P ∈ S ∪ S.image (fun x => -x), -P ∈ S ∪ S.image (fun x => -x) := by
    intro P hP
    rcases Finset.mem_union.mp hP with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h
      rw [neg_neg]
      exact Finset.mem_union_left _ hQ
  have h := Meckes.momDet_le_of_symm _ (S ∪ S.image (fun x => -x)) le_rfl hsymm
  rw [Finset.coe_union, Finset.coe_image] at h
  exact h

end BNT
