/-
# Bodies and laws symmetric about an arbitrary point

The paper's central symmetry allows any center. `IsSymmConvexBody` and
`IsEvenLogConcaveDensityOn` fix the center at the origin. Since `N_{q,X}` and `σ_X` do not change
when the law is translated (`IsEvenLogConcaveDensityOn.translate_eq`), the statements about
uniform laws on origin-symmetric bodies extend to all translates.

* `IsEvenLogConcaveDensityOn.translate`: a translate of an even log-concave density is symmetric
  about the translation vector.
* `uniformDensity_vadd`: the uniform density on `a + K`.
* `IsSymmConvexBody.isSymmLogConcaveDensityOn_vadd`: the uniform law on `a + K` is symmetric about
  `a`.
* `IsDeficitConstFor.translate`, `IsDeficitConstUnif.vadd`: a deficit constant for uniform laws
  on origin-symmetric convex bodies is a deficit constant for uniform laws on all centrally
  symmetric convex bodies. In particular Theorems 1.2 and 8.1 apply to them.
-/
import BNT.HigherDim.Center
import BNT.BestConst.Bridge

open MeasureTheory Real Set
open scoped InnerProductSpace Pointwise

namespace BNT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A translate of an even log-concave density is symmetric about the translation vector. -/
theorem IsEvenLogConcaveDensityOn.translate {f : E → ℝ} (hf : IsEvenLogConcaveDensityOn f)
    (a : E) : IsSymmLogConcaveDensityOn (fun x => f (x - a)) a := by
  refine ⟨hf.measurable.comp (measurable_id.sub_const a), ⟨fun x => hf.nonneg _, ?_⟩,
    hf.integrable.comp_sub_right a, ?_, fun x => ?_⟩
  · intro x y θ h0 h1
    have h := hf.logConcave.2 (x - a) (y - a) θ h0 h1
    have e : (1 - θ) • (x - a) + θ • (y - a) = (1 - θ) • x + θ • y - a := by module
    rwa [e] at h
  · rw [integral_sub_right_eq_self (fun x => f x) a, hf.integral_eq_one]
  · show f (a - x - a) = f (a + x - a)
    rw [show a - x - a = -x by abel, show a + x - a = x by abel]
    exact hf.even x

/-- The uniform density on the translate `a + K`. -/
theorem uniformDensity_vadd (K : Set E) (a : E) :
    uniformDensity (a +ᵥ K) = fun x => uniformDensity K (x - a) := by
  funext x
  have hv : volume (a +ᵥ K) = volume K := measure_vadd volume a K
  have hx : x ∈ a +ᵥ K ↔ x - a ∈ K := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  by_cases h : x - a ∈ K
  · simp only [uniformDensity, Set.indicator_of_mem (hx.2 h), Set.indicator_of_mem h, hv]
  · simp only [uniformDensity, Set.indicator_of_notMem (mt hx.1 h), Set.indicator_of_notMem h]

/-- The uniform law on a translate `a + K` of an origin-symmetric convex body is a log-concave law
symmetric about `a`. -/
theorem IsSymmConvexBody.isSymmLogConcaveDensityOn_vadd {K : Set E} (hK : IsSymmConvexBody K)
    (a : E) : IsSymmLogConcaveDensityOn (uniformDensity (a +ᵥ K)) a := by
  rw [uniformDensity_vadd]
  exact hK.isEvenLogConcaveDensityOn.translate a

/-- The deficit bound (1.3) with constant `c` is invariant under translations of an even
log-concave law. -/
theorem IsDeficitConstFor.translate {q c : ℝ} {f : E → ℝ} (hf : IsEvenLogConcaveDensityOn f)
    (h : IsDeficitConstFor q c f) (a : E) : IsDeficitConstFor q c (fun x => f (x - a)) := by
  intro u v
  rw [(hf.translate_eq a q u).1, (hf.translate_eq a q v).1, (hf.translate_eq a q (u + v)).1,
    (hf.translate_eq a q u).2.2, (hf.translate_eq a q v).2.2, (hf.translate_eq a q (u + v)).2.2]
  exact h u v

/-- A deficit constant for the uniform laws on origin-symmetric convex bodies in `ℝⁿ` is a deficit
constant for the uniform law on every translate of such a body, that is, on every centrally
symmetric convex body. -/
theorem IsDeficitConstUnif.vadd {q c : ℝ} {n : ℕ} (h : IsDeficitConstUnif q n c)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmConvexBody K)
    (a : EuclideanSpace ℝ (Fin n)) : IsDeficitConstFor q c (uniformDensity (a +ᵥ K)) := by
  rw [uniformDensity_vadd]
  exact (h K hK).translate hK.isEvenLogConcaveDensityOn a

end BNT
