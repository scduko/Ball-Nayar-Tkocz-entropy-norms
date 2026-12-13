/-
# Gluing convexity across finitely many exceptional points

Let `φ = N - ψ` on the line, where `N` is convex and `ψ` is differentiable. If `φ` is convex on
every closed interval whose interior avoids a finite set `E`, then `φ` is convex on the whole
line: at a point `e ∈ E` the slopes of `φ` to the left of `e` are at most its slopes to the right
of `e`, because this holds for `N` by convexity and the slopes of `ψ` on both sides converge to
`ψ'(e)`.
-/
import BNT.Defs

open Set Filter Topology

namespace BNT

namespace Polygon

/-- The slope inequality at a junction point `e`: if `N` is convex, `ψ` is differentiable at `e`,
and `N - ψ` is convex on `[x, e]` and on `[e, z]`, then the slope of `N - ψ` on `[x, e]` is at
most its slope on `[e, z]`. -/
lemma slope_le_slope_of_convexOn_sub {N ψ : ℝ → ℝ} {x e z : ℝ} (hxe : x < e) (hez : e < z)
    (hN : ConvexOn ℝ univ N) (hψ : DifferentiableAt ℝ ψ e)
    (hl : ConvexOn ℝ (Icc x e) (fun s => N s - ψ s))
    (hr : ConvexOn ℝ (Icc e z) (fun s => N s - ψ s)) :
    ((N e - ψ e) - (N x - ψ x)) / (e - x) ≤ ((N z - ψ z) - (N e - ψ e)) / (z - e) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hslope := hψ.hasDerivAt.tendsto_slope
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨η, hη, hηs⟩ := hslope (δ / 2) (by positivity)
  set u := max x (e - η / 2) with hu
  set w := min z (e + η / 2) with hw
  have hxu : x ≤ u := le_max_left _ _
  have hue : u < e := max_lt hxe (by linarith)
  have hwz : w ≤ z := min_le_left _ _
  have hew : e < w := lt_min hez (by linarith)
  have hu' : e - η / 2 ≤ u := le_max_right _ _
  have hw' : w ≤ e + η / 2 := min_le_right _ _
  have h1 := hl.secant_mono (a := e) (x := x) (y := u) ⟨hxe.le, le_rfl⟩ ⟨le_rfl, hxe.le⟩
    ⟨hxu, hue.le⟩ hxe.ne hue.ne hxu
  have h2 := hr.secant_mono (a := e) (x := w) (y := z) ⟨le_rfl, hez.le⟩ ⟨hew.le, hwz⟩
    ⟨hez.le, le_rfl⟩ hew.ne' hez.ne' hwz
  have h3 := hN.secant_mono (a := e) (x := u) (y := w) (mem_univ _) (mem_univ _) (mem_univ _)
    hue.ne hew.ne' (hue.trans hew).le
  have h4 := hηs (x := u) hue.ne (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h5 := hηs (x := w) hew.ne' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, slope_def_field, abs_lt] at h4 h5
  have e1 : ((N e - ψ e) - (N x - ψ x)) / (e - x) = ((N x - ψ x) - (N e - ψ e)) / (x - e) := by
    rw [← neg_div_neg_eq]; ring_nf
  have e2 : ((N u - ψ u) - (N e - ψ e)) / (u - e) =
      (N u - N e) / (u - e) - (ψ u - ψ e) / (u - e) := by
    ring
  have e3 : ((N w - ψ w) - (N e - ψ e)) / (w - e) =
      (N w - N e) / (w - e) - (ψ w - ψ e) / (w - e) := by
    ring
  rw [e1]
  rw [e2] at h1
  rw [e3] at h2
  linarith [h4.1, h4.2, h5.1, h5.2]

/-- Gluing two adjacent intervals of convexity of `N - ψ`. -/
lemma convexOn_Icc_of_convexOn_sub {N ψ : ℝ → ℝ} {x e z : ℝ} (hxe : x < e) (hez : e < z)
    (hN : ConvexOn ℝ univ N) (hψ : DifferentiableAt ℝ ψ e)
    (hl : ConvexOn ℝ (Icc x e) (fun s => N s - ψ s))
    (hr : ConvexOn ℝ (Icc e z) (fun s => N s - ψ s)) :
    ConvexOn ℝ (Icc x z) (fun s => N s - ψ s) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc x z) ?_
  intro u v w hu hw huv hvw
  rcases le_or_gt w e with hwe | hew
  · exact hl.slope_mono_adjacent ⟨hu.1, (huv.trans hvw).le.trans hwe⟩
      ⟨hu.1.trans (huv.trans hvw).le, hwe⟩ huv hvw
  rcases le_or_gt e u with heu | hue
  · exact hr.slope_mono_adjacent ⟨heu, (huv.trans hvw).le.trans hw.2⟩
      ⟨heu.trans (huv.trans hvw).le, hw.2⟩ huv hvw
  -- now `u < e < w`
  have key : ∀ u' w', x ≤ u' → u' < e → e < w' → w' ≤ z →
      ((N e - ψ e) - (N u' - ψ u')) / (e - u') ≤ ((N w' - ψ w') - (N e - ψ e)) / (w' - e) :=
    fun u' w' hu' hu'e hew' hw' => slope_le_slope_of_convexOn_sub hu'e hew' hN hψ
      (hl.subset (Icc_subset_Icc_left hu') (convex_Icc _ _))
      (hr.subset (Icc_subset_Icc_right hw') (convex_Icc _ _))
  rcases lt_trichotomy v e with hve | rfl | hev
  · have h1 := hl.slope_mono_adjacent (x := u) (y := v) (z := e) ⟨hu.1, hue.le⟩ ⟨hxe.le, le_rfl⟩
      huv hve
    have h2 := key v w (hu.1.trans huv.le) hve hew hw.2
    refine h1.trans ?_
    rw [le_div_iff₀ (sub_pos.2 hvw)]
    set s₁ := ((N e - ψ e) - (N v - ψ v)) / (e - v) with hs₁
    set s₂ := ((N w - ψ w) - (N e - ψ e)) / (w - e) with hs₂
    have e1 : (N e - ψ e) - (N v - ψ v) = s₁ * (e - v) := by
      rw [hs₁, div_mul_cancel₀ _ (sub_pos.2 hve).ne']
    have e2 : (N w - ψ w) - (N e - ψ e) = s₂ * (w - e) := by
      rw [hs₂, div_mul_cancel₀ _ (sub_pos.2 hew).ne']
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_pos.2 hew).le]
  · exact key u w hu.1 huv hvw hw.2
  · have h1 := hr.slope_mono_adjacent (x := e) (y := v) (z := w) ⟨le_rfl, hez.le⟩ ⟨hew.le, hw.2⟩
      hev hvw
    have h2 := key u v hu.1 hue hev (hvw.le.trans hw.2)
    refine le_trans ?_ h1
    rw [div_le_iff₀ (sub_pos.2 huv)]
    set s₁ := ((N e - ψ e) - (N u - ψ u)) / (e - u) with hs₁
    set s₂ := ((N v - ψ v) - (N e - ψ e)) / (v - e) with hs₂
    have e1 : (N e - ψ e) - (N u - ψ u) = s₁ * (e - u) := by
      rw [hs₁, div_mul_cancel₀ _ (sub_pos.2 hue).ne']
    have e2 : (N v - ψ v) - (N e - ψ e) = s₂ * (v - e) := by
      rw [hs₂, div_mul_cancel₀ _ (sub_pos.2 hev).ne']
    nlinarith [mul_le_mul_of_nonneg_right h2 (sub_pos.2 hue).le]

/-- **Gluing lemma.** Let `N` be convex and `ψ` differentiable on the line. If `N - ψ` is convex
on every closed interval whose interior avoids the finite set `E`, then `N - ψ` is convex. -/
theorem convexOn_univ_of_finite_exceptions {N ψ : ℝ → ℝ} (hN : ConvexOn ℝ univ N)
    (hψ : Differentiable ℝ ψ) (E : Finset ℝ)
    (h : ∀ x z, x < z → Disjoint (Ioo x z) (E : Set ℝ) →
      ConvexOn ℝ (Icc x z) (fun s => N s - ψ s)) :
    ConvexOn ℝ univ (fun s => N s - ψ s) := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hc := h (min x y) (max x y + 1)
      (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)))
      (by simp)
    exact hc.2 ⟨min_le_left _ _, (le_max_left _ _).trans (lt_add_one _).le⟩
      ⟨min_le_right _ _, (le_max_right _ _).trans (lt_add_one _).le⟩ ha hb hab
  | insert e E he ih =>
    refine ih fun x z hxz hd => ?_
    by_cases hmem : e ∈ Ioo x z
    · have hd1 : Disjoint (Ioo x e) ((insert e E : Finset ℝ) : Set ℝ) := by
        rw [Set.disjoint_left]
        intro y hy hyE
        rw [Finset.coe_insert, Set.mem_insert_iff] at hyE
        rcases hyE with rfl | hyE
        · exact lt_irrefl _ hy.2
        · exact Set.disjoint_left.1 hd ⟨hy.1, hy.2.trans hmem.2⟩ hyE
      have hd2 : Disjoint (Ioo e z) ((insert e E : Finset ℝ) : Set ℝ) := by
        rw [Set.disjoint_left]
        intro y hy hyE
        rw [Finset.coe_insert, Set.mem_insert_iff] at hyE
        rcases hyE with rfl | hyE
        · exact lt_irrefl _ hy.1
        · exact Set.disjoint_left.1 hd ⟨hmem.1.trans hy.1, hy.2⟩ hyE
      exact convexOn_Icc_of_convexOn_sub hmem.1 hmem.2 hN (hψ e) (h x e hmem.1 hd1)
        (h e z hmem.2 hd2)
    · refine h x z hxz ?_
      rw [Set.disjoint_left]
      intro y hy hyE
      rw [Finset.coe_insert, Set.mem_insert_iff] at hyE
      rcases hyE with rfl | hyE
      · exact hmem hy
      · exact Set.disjoint_left.1 hd hy hyE

end Polygon

end BNT
