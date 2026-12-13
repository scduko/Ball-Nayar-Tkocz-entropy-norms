/-
# Polygons with no vertical edge are chord bodies

Let `K` be a compact convex centrally symmetric planar set with nonempty interior, and suppose
that `K` lies in a cone `|B₂ - y| ≤ L (B₁ - x)` with apex at a point `B ∈ K`. Then `K` is a chord
body over `[-B₁, B₁]`: its upper boundary `g(x) = sup {y | (x, y) ∈ K}` is concave and
`L`-Lipschitz, the vertical fibres over `±B₁` are the single points `±B`, and
`K = {|x| ≤ B₁, -g(-x) ≤ y ≤ g(x)}`.

The convex hull of a finite centrally symmetric set whose points have pairwise distinct abscissas
lies in such a cone, with apex at the point of largest abscissa.
-/
import BNT.Planar.ChordBody
import BNT.Planar.Polygon.Concave

open Set Filter Topology MeasureTheory

namespace BNT

namespace Polygon

/-- The upper boundary of a planar set: the supremum of the vertical fibre over `x`. -/
noncomputable def upperBdry (K : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup {y | (x, y) ∈ K}

/-- The upper boundary point of a nonempty fibre of a compact set belongs to the set. -/
lemma upperBdry_mem {K : Set (ℝ × ℝ)} (hK : IsCompact K) {x y : ℝ} (hy : (x, y) ∈ K) :
    (x, upperBdry K x) ∈ K ∧ y ≤ upperBdry K x := by
  have hfib : IsCompact {y | (x, y) ∈ K} := by
    have hcl : IsClosed {y | (x, y) ∈ K} :=
      hK.isClosed.preimage (continuous_const.prodMk continuous_id)
    refine IsCompact.of_isClosed_subset (hK.image continuous_snd) hcl ?_
    intro y hy
    exact ⟨(x, y), hy, rfl⟩
  exact ⟨hfib.sSup_mem ⟨y, hy⟩, le_csSup hfib.bddAbove hy⟩

/-- A compact convex centrally symmetric planar set with nonempty interior which lies in a cone
with apex at one of its points `B` is a chord body over `[-B₁, B₁]`. -/
theorem isChordBody_of_cone {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (hint : (interior K).Nonempty) (hsymm : ∀ p ∈ K, -p ∈ K) {B : ℝ × ℝ} (hB : B ∈ K) {L : ℝ}
    (hcone : ∀ p ∈ K, p.1 ≤ B.1 ∧ |B.2 - p.2| ≤ L * (B.1 - p.1)) :
    ∃ a : ℝ → ℝ, IsChordBody K B.1 a (upperBdry K) := by
  set R := B.1 with hR
  set g := upperBdry K with hg
  have hcone' : ∀ p ∈ K, -R ≤ p.1 ∧ |B.2 + p.2| ≤ L * (R + p.1) := by
    intro p hp
    have h := hcone (-p) (hsymm p hp)
    simp only [Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add] at h
    exact ⟨by linarith [h.1], h.2⟩
  -- an interior point
  obtain ⟨p₀, hp₀⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp₀)
  have hmem : ∀ u v : ℝ, |u| < ε → |v| < ε → (p₀.1 + u, p₀.2 + v) ∈ K := by
    intro u v hu hv
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simpa using ⟨hu, hv⟩
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (by positivity)]; linarith
  have hε2' : |-(ε / 2)| < ε := by rw [abs_neg]; exact hε2
  have h0ε : |(0 : ℝ)| < ε := by simpa using hε
  have hRpos : 0 < R := by
    have h1 := (hcone _ (hmem (ε / 2) 0 hε2 h0ε)).1
    have h2 := (hcone' _ (hmem (-(ε / 2)) 0 hε2' h0ε)).1
    simp only at h1 h2
    linarith
  have hnegB : -B ∈ K := hsymm B hB
  -- the fibres over `[-R, R]` are nonempty
  have hfib : ∀ x ∈ Icc (-R) R, ∃ y, (x, y) ∈ K := by
    intro x hx
    have h := hconv hB hnegB (a := (R + x) / (2 * R)) (b := (R - x) / (2 * R))
      (div_nonneg (by linarith [hx.1]) (by positivity))
      (div_nonneg (by linarith [hx.2]) (by positivity)) (by field_simp; ring)
    refine ⟨x / R * B.2, ?_⟩
    convert h using 1
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul]
      rw [← hR]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul]
      field_simp
      ring
  have hgmem : ∀ x ∈ Icc (-R) R, (x, g x) ∈ K := fun x hx => by
    obtain ⟨y, hy⟩ := hfib x hx
    exact (upperBdry_mem hcomp hy).1
  have hgle : ∀ x y, (x, y) ∈ K → y ≤ g x := fun x y hy => (upperBdry_mem hcomp hy).2
  have hRmem : R ∈ Icc (-R) R := ⟨by linarith, le_rfl⟩
  have hRmem' : -R ∈ Icc (-R) R := ⟨le_rfl, by linarith⟩
  have h0mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hRpos.le⟩
  have hD : ∀ x ∈ Icc (-R) R, |B.2 - g x| ≤ L * (R - x) := fun x hx =>
    (hcone _ (hgmem x hx)).2
  have hU : ∀ x ∈ Icc (-R) R, |B.2 + g x| ≤ L * (R + x) := fun x hx =>
    (hcone' _ (hgmem x hx)).2
  have hgR : g R = B.2 := by
    have h := hD R hRmem
    rw [sub_self, mul_zero] at h
    have := abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    linarith
  have hgR' : g (-R) = -B.2 := by
    have h := hU (-R) hRmem'
    rw [add_neg_cancel, mul_zero] at h
    have := abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    linarith
  -- concavity
  have hconc : ConcaveOn ℝ (Icc (-R) R) g := by
    refine ⟨convex_Icc _ _, fun x hx y hy s t hs ht hst => ?_⟩
    have h := hconv (hgmem x hx) (hgmem y hy) hs ht hst
    exact hgle _ _ h
  -- the Lipschitz bound
  have hord : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, x < y → |g y - g x| ≤ L * (y - x) := by
    intro x hx y hy hxy
    rw [abs_le]
    constructor
    · rcases eq_or_lt_of_le hy.2 with hyR | hyR
      · rw [hyR, hgR]
        have := (abs_le.1 (hD x hx)).1
        linarith
      · have h := hconc.slope_anti_adjacent hx hRmem hxy hyR
        have h1 : -L ≤ (g R - g y) / (R - y) := by
          rw [le_div_iff₀ (sub_pos.2 hyR), hgR]
          have := (abs_le.1 (hD y hy)).1
          linarith
        have h2 := h1.trans h
        rw [le_div_iff₀ (sub_pos.2 hxy)] at h2
        linarith
    · rcases eq_or_lt_of_le hx.1 with hxR | hxR
      · rw [← hxR, hgR']
        have := (abs_le.1 (hU y hy)).2
        linarith
      · have h := hconc.slope_anti_adjacent hRmem' hy hxR hxy
        have h1 : (g x - g (-R)) / (x - -R) ≤ L := by
          rw [div_le_iff₀ (by linarith), hgR']
          have := (abs_le.1 (hU x hx)).2
          linarith
        have h2 := h.trans h1
        rw [div_le_iff₀ (sub_pos.2 hxy)] at h2
        linarith
  have hlip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |g y - g x| ≤ L * |y - x| := by
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · rw [abs_of_pos (sub_pos.2 h)]
      exact hord x hx y hy h
    · simp [h]
    · rw [abs_sub_comm, abs_sub_comm y x, abs_of_pos (sub_pos.2 h)]
      exact hord y hy x hx h
  obtain ⟨a, ha_anti, ha_eq⟩ := exists_antitoneOn_integral_of_concaveOn hRpos hconc hlip
  -- positivity at the centre
  have hg0 : 0 < g 0 := by
    have h1 := hmem 0 (ε / 2) h0ε hε2
    have h2 := hsymm _ (hmem 0 (-(ε / 2)) h0ε hε2')
    have h := hconv h1 h2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h3 : (1 / 2 : ℝ) • (p₀.1 + 0, p₀.2 + ε / 2) + (1 / 2 : ℝ) • -(p₀.1 + 0, p₀.2 + -(ε / 2)) =
        (0, ε / 2) := by
      ext
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul]
        ring
    rw [h3] at h
    have := hgle _ _ h
    linarith
  refine ⟨a, hRpos, ha_anti, ha_eq, by rw [hgR, hgR']; ring, hg0, ?_⟩
  ext p
  simp only [chordSet, mem_ofPred_eq]
  constructor
  · intro hp
    have hp1 : p.1 ∈ Icc (-R) R := ⟨(hcone' p hp).1, (hcone p hp).1⟩
    refine ⟨hp1, ?_, hgle _ _ hp⟩
    have := hgle (-p.1) (-p.2) (hsymm p hp)
    linarith
  · rintro ⟨hp1, hlo, hhi⟩
    have hfc : Convex ℝ {y | (p.1, y) ∈ K} := by
      intro y hy y' hy' s t hs ht hst
      have h := hconv hy hy' hs ht hst
      have e : s • (p.1, y) + t • (p.1, y') = (p.1, s • y + t • y') := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [← add_mul, hst, one_mul]
        · simp
      rw [e] at h
      exact h
    have hup : g p.1 ∈ {y | (p.1, y) ∈ K} := hgmem p.1 hp1
    have hdown : -g (-p.1) ∈ {y | (p.1, y) ∈ K} := by
      have h := hsymm _ (hgmem (-p.1) ⟨by linarith [hp1.2], by linarith [hp1.1]⟩)
      simpa using h
    exact hfc.ordConnected.out hdown hup ⟨hlo, hhi⟩

open scoped Pointwise in
/-- The convex hull of a finite centrally symmetric set of points of the plane with pairwise
distinct abscissas, when it has nonempty interior, is a chord body. -/
theorem isChordBody_convexHull {T : Finset (ℝ × ℝ)} (hsymm : ∀ P ∈ T, -P ∈ T)
    (hint : (interior (convexHull ℝ (T : Set (ℝ × ℝ)))).Nonempty)
    (hinj : ∀ P ∈ T, ∀ P' ∈ T, P.1 = P'.1 → P = P') :
    ∃ (R : ℝ) (a g : ℝ → ℝ), IsChordBody (convexHull ℝ (T : Set (ℝ × ℝ))) R a g := by
  have hT : T.Nonempty := by
    have h : (convexHull ℝ (T : Set (ℝ × ℝ))).Nonempty := hint.mono interior_subset
    rwa [convexHull_nonempty_iff, Finset.coe_nonempty] at h
  obtain ⟨B, hBT, hBmax⟩ := T.exists_max_image (fun P => P.1) hT
  obtain ⟨L, hL⟩ : ∃ L, ∀ P ∈ T, |B.2 - P.2| / (B.1 - P.1) ≤ L := by
    obtain ⟨P₀, -, hP₀⟩ := T.exists_max_image (fun P => |B.2 - P.2| / (B.1 - P.1)) hT
    exact ⟨_, hP₀⟩
  have hLT : ∀ P ∈ T, P.1 ≤ B.1 ∧ |B.2 - P.2| ≤ L * (B.1 - P.1) := by
    intro P hP
    refine ⟨hBmax P hP, ?_⟩
    by_cases hPB : P = B
    · rw [hPB, sub_self, sub_self, abs_zero, mul_zero]
    · have hlt : P.1 < B.1 := lt_of_le_of_ne (hBmax P hP) fun h => hPB (hinj P hP B hBT h)
      have hle : |B.2 - P.2| / (B.1 - P.1) ≤ L := hL P hP
      calc |B.2 - P.2| = |B.2 - P.2| / (B.1 - P.1) * (B.1 - P.1) := by
            rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
        _ ≤ L * (B.1 - P.1) := mul_le_mul_of_nonneg_right hle (sub_pos.2 hlt).le
  have hCconv : Convex ℝ {p : ℝ × ℝ | p.1 ≤ B.1 ∧ |B.2 - p.2| ≤ L * (B.1 - p.1)} := by
    intro p hp p' hp' s t hs ht hst
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hp1', hp2'⟩ := hp'
    rw [abs_le] at hp2 hp2'
    have e1 : s * B.1 + t * B.1 = B.1 := by rw [← add_mul, hst, one_mul]
    have e2 : s * B.2 + t * B.2 = B.2 := by rw [← add_mul, hst, one_mul]
    have e3 : s * (L * B.1) + t * (L * B.1) = L * B.1 := by rw [← add_mul, hst, one_mul]
    have m1 := mul_le_mul_of_nonneg_left hp1 hs
    have m1' := mul_le_mul_of_nonneg_left hp1' ht
    have m2 := mul_le_mul_of_nonneg_left hp2.1 hs
    have m2' := mul_le_mul_of_nonneg_left hp2'.1 ht
    have m3 := mul_le_mul_of_nonneg_left hp2.2 hs
    have m3' := mul_le_mul_of_nonneg_left hp2'.2 ht
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, abs_le]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hK : ∀ p ∈ convexHull ℝ (T : Set (ℝ × ℝ)),
      p.1 ≤ B.1 ∧ |B.2 - p.2| ≤ L * (B.1 - p.1) :=
    fun p hp => convexHull_min (fun P hP => hLT P hP) hCconv hp
  have hKsymm : ∀ p ∈ convexHull ℝ (T : Set (ℝ × ℝ)), -p ∈ convexHull ℝ (T : Set (ℝ × ℝ)) := by
    intro p hp
    have h : convexHull ℝ (T : Set (ℝ × ℝ)) ⊆ -convexHull ℝ (T : Set (ℝ × ℝ)) :=
      convexHull_min (fun P hP => Set.mem_neg.2 (subset_convexHull ℝ _ (hsymm P hP)))
        (convex_convexHull ℝ _).neg
    exact Set.mem_neg.1 (h hp)
  obtain ⟨a, ha⟩ := isChordBody_of_cone (convex_convexHull ℝ _)
    (T.finite_toSet.isCompact_convexHull ℝ) hint hKsymm (subset_convexHull ℝ _ hBT) hK
  exact ⟨B.1, a, _, ha⟩

end Polygon

end BNT
