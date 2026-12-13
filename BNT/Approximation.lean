/-
# Removing the regularization (Proposition 5.1, second part)

Given an even log-concave planar density `F`, we truncate it to `min (F, j)` on the box
`[-j, j]²`, normalize, and add an independent isotropic Gaussian of standard deviation
`1/(j+1)`. For all large `j` the resulting densities `regSeq F j` are regularized pairs
(`eventually_isRegular_regSeq`), and the entropy exponentials of their line densities converge to
those of `F`.
-/
import BNT.RegularConvexity
import BNT.LogConcave1D
import BNT.Approximation.GaussConv
import BNT.Approximation.LogConcaveAux

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- `min (F, j)` restricted to the box `[-j, j]²`. -/
noncomputable def truncate (F : ℝ × ℝ → ℝ) (j : ℕ) (x : ℝ × ℝ) : ℝ :=
  if |x.1| ≤ j ∧ |x.2| ≤ j then min (F x) j else 0

/-- The normalized truncation. -/
noncomputable def seed (F : ℝ × ℝ → ℝ) (j : ℕ) (x : ℝ × ℝ) : ℝ :=
  truncate F j x / ∫ y, truncate F j y

/-- The regularized approximants. -/
noncomputable def regSeq (F : ℝ × ℝ → ℝ) (j : ℕ) : ℝ × ℝ → ℝ :=
  gaussReg (1 / ((j : ℝ) + 1)) (seed F j)

/-! ### Truncations -/

namespace Approx

section Truncate

variable {F : ℝ × ℝ → ℝ}

lemma truncate_eq_indicator (F : ℝ × ℝ → ℝ) (j : ℕ) :
    truncate F j = {x : ℝ × ℝ | |x.1| ≤ j ∧ |x.2| ≤ j}.indicator (fun x => min (F x) j) := by
  funext x
  simp only [truncate, Set.indicator_apply, Set.mem_ofPred_eq]

lemma measurableSet_box (j : ℕ) : MeasurableSet {x : ℝ × ℝ | |x.1| ≤ j ∧ |x.2| ≤ j} := by
  have : {x : ℝ × ℝ | |x.1| ≤ j ∧ |x.2| ≤ j} =
      {x : ℝ × ℝ | |x.1| ≤ j} ∩ {x : ℝ × ℝ | |x.2| ≤ j} := rfl
  rw [this]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (by fun_prop) measurable_const)

lemma convex_box (j : ℕ) : Convex ℝ {x : ℝ × ℝ | |x.1| ≤ j ∧ |x.2| ≤ j} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have key : ∀ u v : ℝ, |u| ≤ j → |v| ≤ j → |a * u + b * v| ≤ j := by
    intro u v hu hv
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * j + b * j := by gcongr
      _ = j := by rw [← add_mul, hab, one_mul]
  exact ⟨key _ _ hx.1 hy.1, key _ _ hx.2 hy.2⟩

lemma truncate_nonneg (hF : IsEvenLogConcaveDensity F) (j : ℕ) (x : ℝ × ℝ) :
    0 ≤ truncate F j x := by
  unfold truncate
  split_ifs
  · exact le_min (hF.logConcave.nonneg x) (Nat.cast_nonneg j)
  · exact le_rfl

lemma truncate_le (hF : IsEvenLogConcaveDensity F) (j : ℕ) (x : ℝ × ℝ) :
    truncate F j x ≤ F x := by
  unfold truncate
  split_ifs
  · exact min_le_left _ _
  · exact hF.logConcave.nonneg x

lemma truncate_le_nat (F : ℝ × ℝ → ℝ) (j : ℕ) (x : ℝ × ℝ) : truncate F j x ≤ j := by
  unfold truncate
  split_ifs
  · exact min_le_right _ _
  · exact Nat.cast_nonneg j

lemma truncate_mono (hF : IsEvenLogConcaveDensity F) {j j' : ℕ} (h : j ≤ j') (x : ℝ × ℝ) :
    truncate F j x ≤ truncate F j' x := by
  have hjj : (j : ℝ) ≤ j' := Nat.cast_le.2 h
  unfold truncate
  split_ifs with h1 h2 h2
  · exact min_le_min_left _ hjj
  · exact absurd ⟨h1.1.trans hjj, h1.2.trans hjj⟩ h2
  · exact le_min (hF.logConcave.nonneg x) (Nat.cast_nonneg _)
  · exact le_rfl

lemma truncate_even (hF : IsEvenLogConcaveDensity F) (j : ℕ) (x : ℝ × ℝ) :
    truncate F j (-x) = truncate F j x := by
  simp only [truncate, Prod.fst_neg, Prod.snd_neg, abs_neg, hF.even]

lemma eventually_truncate_eq (F : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    ∀ᶠ j : ℕ in atTop, truncate F j x = F x := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max |x.1| |x.2|) (F x))
  filter_upwards [eventually_ge_atTop N] with j hj
  have hNj : (N : ℝ) ≤ j := Nat.cast_le.2 hj
  have h1 : |x.1| ≤ j := ((le_max_left _ _).trans (le_max_left _ _)).trans (hN.trans hNj)
  have h2 : |x.2| ≤ j := ((le_max_right _ _).trans (le_max_left _ _)).trans (hN.trans hNj)
  have h3 : F x ≤ j := (le_max_right _ _).trans (hN.trans hNj)
  simp only [truncate]
  rw [ite_eq_left ⟨h1, h2⟩, min_eq_left h3]

lemma truncate_isLogConcave (hF : IsEvenLogConcaveDensity F) (j : ℕ) :
    IsLogConcave (truncate F j) := by
  rw [truncate_eq_indicator]
  exact isLogConcave_indicator (isLogConcave_min_const hF.logConcave (Nat.cast_nonneg j))
    (convex_box j)

lemma integrable_truncate (hF : IsEvenLogConcaveDensity F) (j : ℕ) :
    Integrable (truncate F j) := by
  refine hF.integrable.mono' ?_ (ae_of_all _ fun x => ?_)
  · rw [truncate_eq_indicator]
    exact ((continuous_id.min continuous_const).comp_aestronglyMeasurable
      hF.integrable.aestronglyMeasurable).indicator (measurableSet_box j)
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg hF j x)]
    exact truncate_le hF j x

lemma tendsto_integral_truncate (hF : IsEvenLogConcaveDensity F) :
    Tendsto (fun j : ℕ => ∫ x, truncate F j x) atTop (𝓝 1) := by
  rw [← hF.integral_eq_one]
  refine tendsto_integral_of_dominated_convergence F
    (fun j => (integrable_truncate hF j).aestronglyMeasurable) hF.integrable
    (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg hF j x)]
    exact truncate_le hF j x
  · exact tendsto_const_nhds.congr' ((eventually_truncate_eq F x).mono fun j hj => hj.symm)

lemma integral_truncate_nonneg (hF : IsEvenLogConcaveDensity F) (j : ℕ) :
    0 ≤ ∫ x, truncate F j x :=
  integral_nonneg (truncate_nonneg hF j)

lemma integral_truncate_le_one (hF : IsEvenLogConcaveDensity F) (j : ℕ) :
    ∫ x, truncate F j x ≤ 1 := by
  rw [← hF.integral_eq_one]
  exact integral_mono (integrable_truncate hF j) hF.integrable (truncate_le hF j)

lemma eventually_half_lt_integral_truncate (hF : IsEvenLogConcaveDensity F) :
    ∀ᶠ j : ℕ in atTop, 1 / 2 < ∫ x, truncate F j x :=
  (tendsto_order.1 (tendsto_integral_truncate hF)).1 _ (by norm_num)

lemma eventually_integral_truncate_pos (hF : IsEvenLogConcaveDensity F) :
    ∀ᶠ j : ℕ in atTop, 0 < ∫ x, truncate F j x :=
  (eventually_half_lt_integral_truncate hF).mono fun _ hj => lt_trans (by norm_num) hj

lemma seed_nonneg (hF : IsEvenLogConcaveDensity F) (j : ℕ) (x : ℝ × ℝ) : 0 ≤ seed F j x :=
  div_nonneg (truncate_nonneg hF j x) (integral_truncate_nonneg hF j)

lemma seed_isSeed (hF : IsEvenLogConcaveDensity F) {j : ℕ} (hc : 0 < ∫ x, truncate F j x) :
    IsSeed (seed F j) j where
  logConcave := isLogConcave_div_const (truncate_isLogConcave hF j) hc
  even x := by simp only [seed, truncate_even hF]
  integrable := (integrable_truncate hF j).div_const _
  integral_eq_one := by
    simp only [seed]
    rw [integral_div, div_self hc.ne']
  bdd := ⟨j / ∫ x, truncate F j x,
    fun x => div_le_div_of_nonneg_right (truncate_le_nat F j x) hc.le⟩
  support x hx := by
    by_contra h
    apply hx
    simp only [seed, truncate, ite_eq_right h, zero_div]

end Truncate

end Approx

theorem eventually_isRegular_regSeq {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) :
    ∀ᶠ j : ℕ in atTop, IsRegular (regSeq F j) := by
  filter_upwards [Approx.eventually_integral_truncate_pos hF] with j hj
  exact ⟨seed F j, j, 1 / ((j : ℝ) + 1), by positivity, Approx.seed_isSeed hF hj, rfl⟩

/-- Dominated convergence for entropy exponentials: pointwise a.e. convergence of densities with a
common exponential majorant implies convergence of `N_q`. -/
theorem tendsto_entropyPow_of_dominated {q : ℝ} (hq : 0 < q) {p : ℕ → ℝ → ℝ} {p₀ : ℝ → ℝ}
    (hnn : ∀ j z, 0 ≤ p j z) (hmeas : ∀ᶠ j in atTop, AEStronglyMeasurable (p j)) {A c : ℝ}
    (hc : 0 < c) (hdom : ∀ᶠ j in atTop, ∀ z, p j z ≤ A * Real.exp (-c * |z|))
    (hlim : ∀ᵐ z, Tendsto (fun j => p j z) atTop (𝓝 (p₀ z)))
    (hpos : 0 < ∫ z, p₀ z ^ q) :
    Tendsto (fun j => entropyPow q (p j)) atTop (𝓝 (entropyPow q p₀)) := by
  have hA : 0 ≤ A := by
    obtain ⟨j, hj⟩ := hdom.exists
    have := hj 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (hnn j 0).trans this
  have hbound : ∀ r : ℝ, 0 < r → Integrable (fun z : ℝ => (A * Real.exp (-c * |z|)) ^ r) := by
    intro r hr
    have e : (fun z : ℝ => (A * Real.exp (-c * |z|)) ^ r) =
        fun z => A ^ r * Real.exp (-(c * r) * |z|) := by
      funext z
      rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring
    rw [e]
    exact (integrable_exp_neg_mul_abs (mul_pos hc hr)).const_mul _
  have hle : ∀ r : ℝ, 0 ≤ r → ∀ᶠ j in atTop, ∀ z, p j z ^ r ≤ (A * Real.exp (-c * |z|)) ^ r :=
    fun r hr => hdom.mono fun j hj z => Real.rpow_le_rpow (hnn j z) (hj z) hr
  unfold entropyPow
  split_ifs with h1
  · refine (Real.continuous_exp.tendsto _).comp ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 * (A * Real.exp (-c * |z|)) ^ (1 / 2 : ℝ) + (A * Real.exp (-c * |z|)) ^ (2 : ℝ))
      ?_ ?_ (((hbound _ (by norm_num)).const_mul 2).add (hbound _ (by norm_num))) ?_
    · exact hmeas.mono fun j hj => Real.continuous_negMulLog.comp_aestronglyMeasurable hj
    · filter_upwards [hle (1 / 2) (by norm_num), hle 2 (by norm_num)] with j hj1 hj2
      exact ae_of_all _ fun z => (norm_negMulLog_le (hnn j z)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hj1 z) (by norm_num)) (hj2 z))
    · exact hlim.mono fun z hz => (Real.continuous_negMulLog.tendsto _).comp hz
  · have hI : Tendsto (fun j => ∫ z, p j z ^ q) atTop (𝓝 (∫ z, p₀ z ^ q)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => (A * Real.exp (-c * |z|)) ^ q) ?_ ?_ (hbound q hq) ?_
      · exact hmeas.mono fun j hj => (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hj
      · filter_upwards [hle q hq.le] with j hj
        exact ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn j z) q)]
          exact hj z
      · exact hlim.mono fun z hz => ((Real.continuous_rpow_const hq.le).tendsto _).comp hz
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto).comp hI

/-! ### Line densities of truncations and of the approximants -/

namespace Approx

section Lines

variable {F : ℝ × ℝ → ℝ}

lemma integrable_truncate_section (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t z : ℝ) :
    Integrable (fun y => truncate F j (z - t * y, y)) := by
  refine (hF.integrable_section t z).mono' ?_ (ae_of_all _ fun y => ?_)
  · have e : (fun y => truncate F j (z - t * y, y)) =
        {y : ℝ | |z - t * y| ≤ j ∧ |y| ≤ j}.indicator (fun y => min (F (z - t * y, y)) j) := by
      funext y
      simp only [truncate, Set.indicator_apply, Set.mem_ofPred_eq]
    have hms : MeasurableSet {y : ℝ | |z - t * y| ≤ j ∧ |y| ≤ j} := by
      have : {y : ℝ | |z - t * y| ≤ j ∧ |y| ≤ j} =
          {y : ℝ | |z - t * y| ≤ j} ∩ {y : ℝ | |y| ≤ j} := rfl
      rw [this]
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    rw [e]
    exact ((continuous_id.min continuous_const).comp_aestronglyMeasurable
      (hF.integrable_section t z).aestronglyMeasurable).indicator hms
  · rw [Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg hF j _)]
    exact truncate_le hF j _

lemma lineDensity_truncate_nonneg (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t z : ℝ) :
    0 ≤ lineDensity (truncate F j) t z :=
  integral_nonneg fun _ => truncate_nonneg hF j _

lemma lineDensity_truncate_mono (hF : IsEvenLogConcaveDensity F) {j j' : ℕ} (h : j ≤ j')
    (t z : ℝ) : lineDensity (truncate F j) t z ≤ lineDensity (truncate F j') t z :=
  integral_mono (integrable_truncate_section hF j t z) (integrable_truncate_section hF j' t z)
    fun _ => truncate_mono hF h _

lemma lineDensity_truncate_le (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t z : ℝ) :
    lineDensity (truncate F j) t z ≤ lineDensity F t z :=
  integral_mono (integrable_truncate_section hF j t z) (hF.integrable_section t z)
    fun _ => truncate_le hF j _

lemma tendsto_lineDensity_truncate (hF : IsEvenLogConcaveDensity F) (t z : ℝ) :
    Tendsto (fun j : ℕ => lineDensity (truncate F j) t z) atTop (𝓝 (lineDensity F t z)) :=
  tendsto_integral_of_dominated_convergence (fun y => F (z - t * y, y))
    (fun j => (integrable_truncate_section hF j t z).aestronglyMeasurable)
    (hF.integrable_section t z)
    (fun j => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncate_nonneg hF j _)]
      exact truncate_le hF j _)
    (ae_of_all _ fun _ => tendsto_const_nhds.congr'
      ((eventually_truncate_eq F _).mono fun _ hj => hj.symm))

lemma lineDensity_truncate_isLogConcave (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t : ℝ) :
    IsLogConcave (lineDensity (truncate F j) t) :=
  lineDensity_isLogConcave_of (truncate_isLogConcave hF j) t (integrable_truncate_section hF j t)

lemma lineDensity_truncate_even (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t z : ℝ) :
    lineDensity (truncate F j) t (-z) = lineDensity (truncate F j) t z :=
  lineDensity_even_of_even (truncate_even hF j) t z

/-- The width of the Gaussian in the line densities of the approximants. -/
noncomputable def regWidth (j : ℕ) (t : ℝ) : ℝ := 1 / ((j : ℝ) + 1) * √(1 + t ^ 2)

lemma regWidth_pos (j : ℕ) (t : ℝ) : 0 < regWidth j t := by
  unfold regWidth; positivity

lemma regWidth_sq_le (j : ℕ) (t : ℝ) : regWidth j t ^ 2 ≤ 1 + t ^ 2 := by
  unfold regWidth
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h0 : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
  have : (1 / ((j : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg t]

lemma tendsto_regWidth (t : ℝ) : Tendsto (fun j : ℕ => regWidth j t) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (√(1 + t ^ 2))
  rw [zero_mul] at this
  exact this

lemma lineDensity_regSeq_nonneg (hF : IsEvenLogConcaveDensity F) (j : ℕ) (t z : ℝ) :
    0 ≤ lineDensity (regSeq F j) t z := by
  have hσ : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
  unfold lineDensity regSeq gaussReg
  refine integral_nonneg fun y => integral_nonneg fun x' => ?_
  exact mul_nonneg (seed_nonneg hF j x')
    (mul_nonneg (gauss1_nonneg_of_nonneg hσ _) (gauss1_nonneg_of_nonneg hσ _))

/-- The line densities of the approximants are Gaussian convolutions of the line densities of
the truncations, normalized. -/
lemma lineDensity_regSeq_eq (hF : IsEvenLogConcaveDensity F) {j : ℕ}
    (hc : 0 < ∫ x, truncate F j x) (t z : ℝ) :
    lineDensity (regSeq F j) t z =
      (∫ u, lineDensity (truncate F j) t u * gauss1 (regWidth j t) (z - u)) /
        ∫ x, truncate F j x := by
  have hσ : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hseed := seed_isSeed hF hc
  have hS := regWidth_pos j t
  have h1 : lineDensity (regSeq F j) t z =
      ∫ x', seed F j x' * gauss1 (regWidth j t) (z - x'.1 - t * x'.2) := by
    rw [← secMoment_shear, regSeq, secMoment_shear_gaussReg hσ hseed]
    simp_rw [kernD_zero_zero hσ]
    rfl
  rw [h1]
  set G : ℝ × ℝ → ℝ := fun x' => seed F j x' * gauss1 (regWidth j t) (z - x'.1 - t * x'.2)
    with hGdef
  have hG : Integrable G :=
    hseed.integrable.mul_bdd ((continuous_gauss1' _).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (gauss1_nonneg_of_nonneg hS.le _)]
        exact gauss1_le_const hS.le _)
  rw [← integral_comp_of_measurePreserving (measurePreserving_shearMap t) hG]
  have hG' : Integrable (fun x : ℝ × ℝ => G (x.1 - t * x.2, x.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_shearMap t).integrable_comp_of_integrable hG
  have hprod : ∫ x : ℝ × ℝ, G (x.1 - t * x.2, x.2) = ∫ u, ∫ b, G (u - t * b, b) := by
    rw [Measure.volume_eq_prod, integral_prod _ hG']
  rw [hprod, ← integral_div]
  congr 1
  funext u
  simp only [hGdef]
  have e : ∀ b : ℝ, z - (u - t * b) - t * b = z - u := fun b => by ring
  simp_rw [e]
  rw [integral_mul_const]
  unfold lineDensity
  simp only [seed]
  rw [integral_div]
  ring

/-- `∫ ℓ^q > 0` for the line density `ℓ` of an even log-concave probability density. -/
lemma integral_lineDensity_rpow_pos (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q)
    (t : ℝ) : 0 < ∫ z, lineDensity F t z ^ q := by
  have hnn : ∀ z, 0 ≤ lineDensity F t z ^ q :=
    fun z => Real.rpow_nonneg (hF.lineDensity_nonneg t z) q
  have hint := (hF.lineDensity_isLogConcave t).integrable_rpow (hF.lineDensity_even t)
    (hF.integrable_lineDensity t) hq
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun h0 => ?_)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h0.symm
  have h : ∫ z, lineDensity F t z = 0 := by
    rw [integral_congr_ae (g := 0) (hae.mono fun z hz =>
      (Real.rpow_eq_zero (hF.lineDensity_nonneg t z) hq.ne').1 hz)]
    simp
  rw [hF.integral_lineDensity t] at h
  exact one_ne_zero h

end Lines

end Approx

/-- Line densities of the approximants converge almost everywhere. -/
theorem ae_tendsto_lineDensity_regSeq {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    ∀ᵐ z, Tendsto (fun j : ℕ => lineDensity (regSeq F j) t z) atTop
      (𝓝 (lineDensity F t z)) := by
  set ℓ := lineDensity F t with hℓdef
  set h : ℕ → ℝ → ℝ := fun j => lineDensity (truncate F j) t with hhdef
  set S : ℕ → ℝ := fun j => Approx.regWidth j t with hSdef
  have hℓlc := hF.lineDensity_isLogConcave t
  have hℓeven := hF.lineDensity_even t
  have hhlc : ∀ j, IsLogConcave (h j) := fun j => Approx.lineDensity_truncate_isLogConcave hF j t
  have hhnn : ∀ j u, 0 ≤ h j u := fun j => Approx.lineDensity_truncate_nonneg hF j t
  have hS : ∀ j, 0 < S j := fun j => Approx.regWidth_pos j t
  have hφ : ∀ j v, 0 ≤ gauss1 (S j) v := fun j => Approx.gauss1_nonneg_of_nonneg (hS j).le
  have hcount : ({z | ¬ContinuousAt ℓ z} ∪ ⋃ j, {z | ¬ContinuousAt (h j) z}).Countable :=
    (Approx.countable_not_continuousAt_of_isLogConcave_even hℓlc hℓeven).union
      (countable_iUnion fun j => Approx.countable_not_continuousAt_of_isLogConcave_even (hhlc j)
        (Approx.lineDensity_truncate_even hF j t))
  filter_upwards [hcount.ae_notMem volume] with z hz
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hz
  obtain ⟨hℓz, hhz⟩ := hz
  have hS0 : Tendsto S atTop (𝓝 0) := Approx.tendsto_regWidth t
  have hbdd : ∀ g : ℝ → ℝ, (∀ u, 0 ≤ g u) → (∀ u, g u ≤ ℓ u) → ∀ u, |g u| ≤ ℓ 0 := by
    intro g h0 h1 u
    rw [abs_of_nonneg (h0 u)]
    exact (h1 u).trans (hℓlc.le_zero_of_even hℓeven u)
  have hℓbdd := hbdd ℓ (hF.lineDensity_nonneg t) (fun _ => le_rfl)
  have hhbdd : ∀ j, ∀ u, |h j u| ≤ ℓ 0 := fun j =>
    hbdd (h j) (hhnn j) (Approx.lineDensity_truncate_le hF j t)
  have hint : ∀ j, Integrable (fun u => h j u * gauss1 (S j) (z - u)) := fun j =>
    Approx.integrable_mul_gauss1 (hhlc j).measurable.aestronglyMeasurable (hhbdd j) (hS j) z
  rw [tendsto_order]
  constructor
  · -- lower bound: compare with a fixed truncation `h j₀ ≤ h j`
    intro a ha
    obtain ⟨j₀, hj₀⟩ :=
      ((Approx.tendsto_lineDensity_truncate hF t z).eventually (lt_mem_nhds ha)).exists
    have hlow := Approx.tendsto_integral_mul_gauss1 (hhlc j₀).measurable (hhbdd j₀) (hhz j₀) hS hS0
    filter_upwards [hlow.eventually (lt_mem_nhds hj₀), eventually_ge_atTop j₀,
      Approx.eventually_integral_truncate_pos hF] with j h1 h2 h3
    rw [Approx.lineDensity_regSeq_eq hF h3]
    calc a < ∫ u, h j₀ u * gauss1 (S j) (z - u) := h1
      _ ≤ ∫ u, h j u * gauss1 (S j) (z - u) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_) (hint j)
            (ae_of_all _ fun u => ?_)
          · exact mul_nonneg (hhnn j₀ u) (hφ j _)
          · exact mul_le_mul_of_nonneg_right (Approx.lineDensity_truncate_mono hF h2 t u) (hφ j _)
      _ ≤ (∫ u, h j u * gauss1 (S j) (z - u)) / ∫ x, truncate F j x :=
          le_div_self (integral_nonneg fun u => mul_nonneg (hhnn j u) (hφ j _)) h3
            (Approx.integral_truncate_le_one hF j)
  · -- upper bound: `h j ≤ ℓ`
    intro b hb
    have hup := (Approx.tendsto_integral_mul_gauss1 hℓlc.measurable hℓbdd hℓz hS hS0).div
      (Approx.tendsto_integral_truncate hF) one_ne_zero
    rw [div_one] at hup
    filter_upwards [hup.eventually (gt_mem_nhds hb), Approx.eventually_integral_truncate_pos hF]
      with j h1 h2
    rw [Approx.lineDensity_regSeq_eq hF h2]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ h2.le) h1
    refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_)
      (Approx.integrable_mul_gauss1 hℓlc.measurable.aestronglyMeasurable hℓbdd (hS j) z)
      (ae_of_all _ fun u => ?_)
    · exact mul_nonneg (hhnn j u) (hφ j _)
    · exact mul_le_mul_of_nonneg_right (Approx.lineDensity_truncate_le hF j t u) (hφ j _)

/-- A common exponential majorant for the line densities of the approximants. -/
theorem exists_dominating_regSeq {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    ∃ A c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ z,
      lineDensity (regSeq F j) t z ≤ A * Real.exp (-c * |z|) := by
  obtain ⟨A₀, c₀, hc₀, hA₀b⟩ := (hF.lineDensity_isLogConcave t).exists_exp_bound
    (hF.lineDensity_even t) (hF.integrable_lineDensity t)
  have hA₀ : 0 ≤ A₀ := by
    have := (hF.lineDensity_nonneg t 0).trans (hA₀b 0)
    simpa using this
  refine ⟨2 * (A₀ * (√2 * Real.exp (c₀ ^ 2 * (1 + t ^ 2)))), c₀, hc₀, ?_⟩
  filter_upwards [Approx.eventually_half_lt_integral_truncate hF] with j hj z
  have hc : 0 < ∫ x, truncate F j x := lt_trans (by norm_num) hj
  rw [Approx.lineDensity_regSeq_eq hF hc t z]
  have h1 := Approx.integral_mul_gauss1_le_of_exp (Approx.lineDensity_truncate_nonneg hF j t) hc₀.le
    (Approx.regWidth_pos j t) (fun u => (Approx.lineDensity_truncate_le hF j t u).trans (hA₀b u)) z
  have h2 : Real.exp (c₀ ^ 2 * Approx.regWidth j t ^ 2) ≤ Real.exp (c₀ ^ 2 * (1 + t ^ 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Approx.regWidth_sq_le j t) (sq_nonneg _))
  have hX : 0 ≤ ∫ u, lineDensity (truncate F j) t u * gauss1 (Approx.regWidth j t) (z - u) :=
    integral_nonneg fun u => mul_nonneg (Approx.lineDensity_truncate_nonneg hF j t u)
      (Approx.gauss1_nonneg_of_nonneg (Approx.regWidth_pos j t).le _)
  calc (∫ u, lineDensity (truncate F j) t u * gauss1 (Approx.regWidth j t) (z - u)) /
        ∫ x, truncate F j x
      ≤ (∫ u, lineDensity (truncate F j) t u * gauss1 (Approx.regWidth j t) (z - u)) / (1 / 2) :=
        div_le_div_of_nonneg_left hX (by norm_num) hj.le
    _ = 2 * ∫ u, lineDensity (truncate F j) t u * gauss1 (Approx.regWidth j t) (z - u) := by ring
    _ ≤ 2 * (A₀ * (√2 * Real.exp (c₀ ^ 2 * Approx.regWidth j t ^ 2) * Real.exp (-c₀ * |z|))) := by
        gcongr
    _ ≤ 2 * (A₀ * (√2 * Real.exp (c₀ ^ 2 * (1 + t ^ 2)))) * Real.exp (-c₀ * |z|) := by
        rw [mul_assoc 2, mul_assoc A₀]
        gcongr

theorem tendsto_entropyPow_regSeq {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) {q : ℝ}
    (hq : 0 < q) (t : ℝ) :
    Tendsto (fun j : ℕ => entropyPow q (lineDensity (regSeq F j) t)) atTop
      (𝓝 (entropyPow q (lineDensity F t))) := by
  obtain ⟨A, c, hc, hdom⟩ := exists_dominating_regSeq hF t
  have hreg := eventually_isRegular_regSeq hF
  refine tendsto_entropyPow_of_dominated hq (fun j z => ?_) ?_ hc hdom
    (ae_tendsto_lineDensity_regSeq hF t) ?_
  · -- nonnegativity of the Gaussian convolution of a nonnegative seed
    exact Approx.lineDensity_regSeq_nonneg hF j t z
  · exact hreg.mono fun j hj =>
      (hj.goodFamily.cont t).1.aestronglyMeasurable
  · -- `∫ p^q > 0` for a probability density `p`
    exact Approx.integral_lineDensity_rpow_pos hF hq t

/-- Pointwise limits of convex functions are convex. -/
theorem ConvexOn.of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ j in atTop, ConvexOn ℝ univ (f j))
    (hlim : ∀ t, Tendsto (fun j => f j t) atTop (𝓝 (g t))) : ConvexOn ℝ univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : Tendsto (fun j => f j (a • x + b • y)) atTop (𝓝 (g (a • x + b • y))) := hlim _
  have h2 : Tendsto (fun j => a • f j x + b • f j y) atTop (𝓝 (a • g x + b • g y)) :=
    ((hlim x).const_smul a).add ((hlim y).const_smul b)
  exact le_of_tendsto_of_tendsto h1 h2
    (hf.mono fun j hj => hj.2 (mem_univ x) (mem_univ y) ha hb hab)

end BNT
