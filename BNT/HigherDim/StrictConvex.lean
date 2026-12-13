/-
# Strict convexity of the unit ball of a norm with trivial equality cases

An absolutely homogeneous, subadditive function `N` on a finite-dimensional real normed space is
continuous; if equality `N (u + v) = N u + N v` only holds when `u = 0`, `v = 0` or `v` is a
positive multiple of `u`, then its unit ball `{N ≤ 1}` is strictly convex.
-/
import BNT.Defs

open Set Filter Topology

namespace BNT.HigherDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section NormLike

variable {N : E → ℝ} (hsmul : ∀ (c : ℝ) (v : E), N (c • v) = |c| * N v)
  (hadd : ∀ u v : E, N (u + v) ≤ N u + N v)
include hsmul

lemma normLike_zero : N 0 = 0 := by
  simpa using hsmul 0 0

lemma normLike_neg (v : E) : N (-v) = N v := by
  simpa using hsmul (-1) v

include hadd

lemma normLike_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → E) :
    N (∑ i ∈ s, a i • b i) ≤ ∑ i ∈ s, |a i| * N (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normLike_zero hsmul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc N (a i • b i + ∑ j ∈ s, a j • b j) ≤ N (a i • b i) + N (∑ j ∈ s, a j • b j) := hadd _ _
      _ ≤ |a i| * N (b i) + ∑ j ∈ s, |a j| * N (b j) := by rw [hsmul]; linarith

lemma normLike_sub_le (v w : E) : |N v - N w| ≤ N (v - w) := by
  rw [abs_le]
  constructor
  · have h := hadd v (w - v)
    rw [add_sub_cancel, ← neg_sub, normLike_neg hsmul] at h
    linarith
  · have h := hadd w (v - w)
    rw [add_sub_cancel] at h
    linarith

variable [FiniteDimensional ℝ E]

lemma continuous_normLike : Continuous N := by
  set b := Module.finBasis ℝ E
  set g : E → ℝ := fun v => ∑ i, |b.equivFun v i| * N (b i) with hg_def
  have hb : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional _
  have hg : Continuous g := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp hb).abs.mul continuous_const
  have hle : ∀ v, N v ≤ g v := fun v => by
    conv_lhs => rw [← b.sum_equivFun v]
    exact normLike_sum_le hsmul hadd _ _ _
  have hg0 : g 0 = 0 := by simp [hg_def]
  refine continuous_iff_continuousAt.2 fun w => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun v => g (v - w)) (fun _ => dist_nonneg) (fun v => ?_) ?_
  · exact (Real.dist_eq _ _).le.trans ((normLike_sub_le hsmul hadd v w).trans (hle _))
  · have hc : Continuous fun v => g (v - w) := hg.comp (continuous_id.sub continuous_const)
    simpa [hg0] using hc.tendsto w

/-- The unit ball of a norm-like function whose triangle inequality is strict for vectors that
are not nonnegatively proportional is strictly convex. -/
theorem strictConvex_normLike
    (heq : ∀ u v : E, N (u + v) = N u + N v → u = 0 ∨ v = 0 ∨ ∃ c : ℝ, 0 < c ∧ v = c • u) :
    StrictConvex ℝ {v : E | N v ≤ 1} := by
  have hcont := continuous_normLike hsmul hadd
  intro x hx y hy hxy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy
  have hlt : N (a • x + b • y) < 1 := by
    have h1 := hadd (a • x) (b • y)
    rw [hsmul, hsmul, abs_of_pos ha, abs_of_pos hb] at h1
    have h2 : a * N x + b * N y ≤ 1 := by nlinarith
    refine lt_of_le_of_ne (h1.trans h2) fun h => ?_
    have hNx : N x = 1 := by nlinarith
    have hNy : N y = 1 := by nlinarith
    have heq' : N (a • x + b • y) = N (a • x) + N (b • y) := by
      rw [hsmul, hsmul, abs_of_pos ha, abs_of_pos hb]
      linarith
    rcases heq _ _ heq' with h0 | h0 | ⟨c, hc, h0⟩
    · rw [smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · linarith
      · rw [h0, normLike_zero hsmul] at hNx
        norm_num at hNx
    · rw [smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · linarith
      · rw [h0, normLike_zero hsmul] at hNy
        norm_num at hNy
    · have hy' : y = (c * a / b) • x := by
        rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← smul_smul, ← h0, smul_smul,
          inv_mul_cancel₀ hb.ne', one_smul]
      have hN := hsmul (c * a / b) x
      rw [← hy', hNy, hNx, mul_one, abs_of_pos (by positivity)] at hN
      apply hxy
      rw [hy', ← hN, one_smul]
  have hopen : IsOpen {v : E | N v < 1} := isOpen_lt hcont continuous_const
  have hsub : {v : E | N v < 1} ⊆ {v : E | N v ≤ 1} := fun v (hv : N v < 1) => le_of_lt hv
  exact interior_mono hsub (by rw [hopen.interior_eq]; exact hlt)

end NormLike

end BNT.HigherDim
