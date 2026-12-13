/-
# One-sided moments of a section and the matched shifts (6.4)

For a nice density `G` we write
`oneSq G σ c z = ∫ (σ (y - c))₊² G(z,y) dy` and `oneLin G σ c z = ∫ 2 (σ (y - c))₊ G(z,y) dy`
for the one-sided second and (twice the) first moments of the section at `z` about `c`
(`σ = ±1`). In the notation of Section 4.4, for the sheared density and `c = γ r`,
`oneSq G (±1) (γ r) r = H_±(r, 0) = p(r) u_±`, `oneLin G (±1) (γ r) r = 2 p(r) η_±`, and at the
central section `oneSq G (±1) (-t) 0 = H_±(0, ±t)`.

Main statements:
* `tangent_general`: the tangent inequality (4.6) for an arbitrary real shift `θ`;
* `matched_ineq`: if `t` matches the two ratios, `H₊(0,t)/H₊(r,0) = H₋(0,-t)/H₋(r,0)`, then
  `S log ((H₊(0,t) + H₋(0,-t))/S) ≤ -r S_γ'(r) + 2 t p(r) b` (this is (6.4));
* `exists_matched`: existence of a matching shift in a prescribed interval `[-T, T]`;
* `oneLin_add_ge`, `oneLin_sq_le`: the density cap (5.9) for first moments and the
  Cauchy–Schwarz bound `H_± ≥ p η_±²`.
-/
import BNT.Sharp.SmallDrop.Elementary
import BNT.Deficit.Integrated

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace SmallDrop

/-- One-sided second moment of the section at `z` about `c`: `∫ (σ (y - c))₊² G(z,y) dy`. -/
noncomputable def oneSq (G : ℝ × ℝ → ℝ) (σ c z : ℝ) : ℝ :=
  ∫ y, (max (σ * (y - c)) 0) ^ 2 * G (z, y)

/-- Twice the one-sided first moment of the section at `z` about `c`:
`∫ 2 (σ (y - c))₊ G(z,y) dy`. -/
noncomputable def oneLin (G : ℝ × ℝ → ℝ) (σ c z : ℝ) : ℝ :=
  ∫ y, 2 * max (σ * (y - c)) 0 * G (z, y)

/-- The endpoint `s = 1` of the segment `s ↦ (r - s r, s t)` is the central section, shifted by
`t` (`σ = 1`). -/
lemma segMom_one_pos (G : ℝ × ℝ → ℝ) (γ r t : ℝ) : segMom G γ r 1 t 1 = oneSq G 1 (-t) 0 := by
  unfold segMom oneSq
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e2 : r - 1 * r = 0 := by ring
  simp only [e2]
  have e : (1 : ℝ) * (y - γ * 0) + 1 * t = 1 * (y - -t) := by ring
  rw [e]

/-- The endpoint `s = 1` of the segment `s ↦ (r - s r, -s t)` is the central section, shifted by
`-t` (`σ = -1`). -/
lemma segMom_one_neg (G : ℝ × ℝ → ℝ) (γ r t : ℝ) :
    segMom G γ r (-1) (-t) 1 = oneSq G (-1) (-t) 0 := by
  unfold segMom oneSq
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have e2 : r - 1 * r = 0 := by ring
  simp only [e2]
  have e : (-1 : ℝ) * (y - γ * 0) + 1 * -t = -1 * (y - -t) := by ring
  rw [e]

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

lemma oneSq_pos (σ c z : ℝ) (hσ : σ ≠ 0) : 0 < oneSq G σ c z := by
  have := hG.integral_maxSq_pos σ c 0 z hσ
  simpa only [oneSq, add_zero] using this

/-- `H₊ + H₋ = ∫ (y - c)² G(z,y) dy = P₂ - 2 c P₁ + c² p`. -/
lemma oneSq_add (c z : ℝ) : oneSq G 1 c z + oneSq G (-1) c z =
    secMoment G 2 z - 2 * c * secMoment G 1 z + c ^ 2 * secMoment G 0 z := by
  unfold oneSq
  rw [hG.integral_maxSq_add c z]
  have hfun : (fun y => (y - c) ^ 2 * G (z, y)) = fun y =>
      (y ^ 2 * G (z, y) - (2 * c) * (y ^ 1 * G (z, y))) + (c ^ 2) * (y ^ 0 * G (z, y)) := by
    funext y; ring
  have i2 := hG.integrable_pow_mul 2 z
  have i1 := (hG.integrable_pow_mul 1 z).const_mul (2 * c)
  have i0 := (hG.integrable_pow_mul 0 z).const_mul (c ^ 2)
  have i21 : Integrable (fun y => y ^ 2 * G (z, y) - (2 * c) * (y ^ 1 * G (z, y))) := i2.sub i1
  rw [hfun, integral_add i21 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul]
  rfl

/-- `E₊ - E₋ = 2 (P₁ - c p)`. -/
lemma oneLin_sub (c z : ℝ) : oneLin G 1 c z - oneLin G (-1) c z =
    2 * (secMoment G 1 z - c * secMoment G 0 z) := by
  unfold oneLin
  rw [← integral_sub (hG.integrable_maxLin 1 c z) (hG.integrable_maxLin (-1) c z)]
  have hfun : (fun y => 2 * max (1 * (y - c)) 0 * G (z, y) -
      2 * max (-1 * (y - c)) 0 * G (z, y)) =
      fun y => 2 * (y ^ 1 * G (z, y)) - (2 * c) * (y ^ 0 * G (z, y)) := by
    funext y
    have : max (1 * (y - c)) 0 - max (-1 * (y - c)) 0 = y - c := by
      rcases le_total (y - c) 0 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    linear_combination (2 * G (z, y)) * this
  rw [hfun, integral_sub ((hG.integrable_pow_mul 1 z).const_mul _)
    ((hG.integrable_pow_mul 0 z).const_mul _), integral_const_mul, integral_const_mul]
  unfold secMoment
  ring

/-- Cauchy–Schwarz with a free parameter: `e E_σ ≤ H_σ + e² p`. -/
lemma oneLin_mul_le (σ c z e : ℝ) :
    e * oneLin G σ c z ≤ oneSq G σ c z + e ^ 2 * secMoment G 0 z := by
  have iE := (hG.integrable_maxLin σ c z).const_mul e
  have iH := hG.integrable_maxSq' σ c z
  have ip := (hG.integrable_pow_mul 0 z).const_mul (e ^ 2)
  have iHH : Integrable (fun y => (max (σ * (y - c)) 0) ^ 2 * G (z, y) +
      e ^ 2 * (y ^ 0 * G (z, y))) := iH.add ip
  have hpt : ∀ y, e * (2 * max (σ * (y - c)) 0 * G (z, y)) ≤
      (max (σ * (y - c)) 0) ^ 2 * G (z, y) + e ^ 2 * (y ^ 0 * G (z, y)) := by
    intro y
    have hg := (hG.pos (z, y)).le
    nlinarith [mul_nonneg (sq_nonneg (max (σ * (y - c)) 0 - e)) hg]
  have := integral_mono iE iHH hpt
  rw [integral_add iH ip, integral_const_mul, integral_const_mul] at this
  exact this

/-- Cauchy–Schwarz: `E_σ² ≤ 4 p H_σ`, i.e. `H_± ≥ p η_±²`. -/
lemma oneLin_sq_le (σ c z : ℝ) :
    oneLin G σ c z ^ 2 ≤ 4 * secMoment G 0 z * oneSq G σ c z := by
  have hp := hG.secMoment_zero_pos z
  have h := oneLin_mul_le hG σ c z (oneLin G σ c z / (2 * secMoment G 0 z))
  generalize oneLin G σ c z = E at h ⊢
  generalize oneSq G σ c z = H at h ⊢
  generalize secMoment G 0 z = p at h hp ⊢
  have e1 : E / (2 * p) * E = 2 * (E ^ 2 / (4 * p)) := by field_simp; ring
  have e2 : (E / (2 * p)) ^ 2 * p = E ^ 2 / (4 * p) := by field_simp; ring
  rw [e1, e2] at h
  have h' : E ^ 2 / (4 * p) ≤ H := by linarith
  rw [div_le_iff₀ (by positivity)] at h'
  linarith

/-- The density cap (5.9) for first moments, in the crude form `∫ |y - c| g(y) dy ≥ μ²/(8Λ)` for
`0 ≤ g ≤ Λ` of mass `μ`, with `Λ = 1`: `E₊ + E₋ ≥ p² / 4`. -/
lemma oneLin_add_ge (hG1 : ∀ x, G x ≤ 1) (c z : ℝ) :
    secMoment G 0 z ^ 2 / 4 ≤ oneLin G 1 c z + oneLin G (-1) c z := by
  have hp := hG.secMoment_zero_pos z
  obtain ⟨s, hs⟩ : ∃ s, s = secMoment G 0 z / 4 := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have iEp := hG.integrable_maxLin 1 c z
  have iEm := hG.integrable_maxLin (-1) c z
  have iE : Integrable (fun y => 2 * max (1 * (y - c)) 0 * G (z, y) +
      2 * max (-1 * (y - c)) 0 * G (z, y)) := iEp.add iEm
  have ig := (hG.integrable_pow_mul 0 z).const_mul (2 * s)
  have iind : Integrable ((Icc (c - s) (c + s)).indicator (fun _ : ℝ => 2 * s)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have iL : Integrable (fun y => 2 * s * (y ^ 0 * G (z, y)) -
      (Icc (c - s) (c + s)).indicator (fun _ : ℝ => 2 * s) y) := ig.sub iind
  have hpt : ∀ y, 2 * s * (y ^ 0 * G (z, y)) -
      (Icc (c - s) (c + s)).indicator (fun _ : ℝ => 2 * s) y ≤
      2 * max (1 * (y - c)) 0 * G (z, y) + 2 * max (-1 * (y - c)) 0 * G (z, y) := by
    intro y
    have hg := (hG.pos (z, y)).le
    have hg1 := hG1 (z, y)
    have habs : max (1 * (y - c)) 0 + max (-1 * (y - c)) 0 = |y - c| := by
      rcases le_total (y - c) 0 with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos h]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg h]; ring
    have e : 2 * max (1 * (y - c)) 0 * G (z, y) + 2 * max (-1 * (y - c)) 0 * G (z, y) =
        2 * |y - c| * G (z, y) := by rw [← habs]; ring
    rw [e]
    simp only [pow_zero, one_mul]
    by_cases hy : y ∈ Icc (c - s) (c + s)
    · rw [indicator_of_mem hy]
      have h0 : 0 ≤ 2 * |y - c| * G (z, y) := by positivity
      nlinarith
    · rw [indicator_of_notMem hy, sub_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have h1 : s ≤ |y - c| := by
        rcases hy with hy | hy
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
  have hI : ∫ y, (Icc (c - s) (c + s)).indicator (fun _ : ℝ => 2 * s) y = 4 * s ^ 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have h := integral_mono iL iE hpt
  rw [integral_sub ig iind, integral_add iEp iEm, integral_const_mul, hI] at h
  unfold oneLin
  have hp' : ∫ y, y ^ 0 * G (z, y) = secMoment G 0 z := rfl
  rw [hp'] at h
  have e : secMoment G 0 z ^ 2 / 4 = 2 * s * secMoment G 0 z - 4 * s ^ 2 := by
    rw [hs]; ring
  rw [e]
  exact h

/-- At the central section, a shift away from the half-line does not increase the one-sided
moment beyond the full second moment (`σ = 1`). -/
lemma oneSq_pos_central_le {t : ℝ} (ht : t ≤ 0) : oneSq G 1 (-t) 0 ≤ secMoment G 2 0 := by
  unfold oneSq secMoment
  refine integral_mono (hG.integrable_maxSq' 1 (-t) 0) (hG.integrable_pow_mul 2 0) fun y =>
    mul_le_mul_of_nonneg_right ?_ (hG.pos _).le
  rcases le_total (1 * (y - -t)) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg y]
  · rw [max_eq_left h]; nlinarith [mul_nonneg (neg_nonneg.2 ht) h, sq_nonneg t]

/-- At the central section, a shift away from the half-line does not increase the one-sided
moment beyond the full second moment (`σ = -1`). -/
lemma oneSq_neg_central_le {t : ℝ} (ht : 0 ≤ t) : oneSq G (-1) (-t) 0 ≤ secMoment G 2 0 := by
  unfold oneSq secMoment
  refine integral_mono (hG.integrable_maxSq' (-1) (-t) 0) (hG.integrable_pow_mul 2 0) fun y =>
    mul_le_mul_of_nonneg_right ?_ (hG.pos _).le
  rcases le_total (-1 * (y - -t)) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg y]
  · rw [max_eq_left h]; nlinarith [mul_nonneg ht h, sq_nonneg t]

lemma continuous_oneSq_pos_central : Continuous (fun t => oneSq G 1 (-t) 0) := by
  have h := continuous_integral_shift hG.logConcave hG.integrable_moment 0
    (φ := fun u => (max (1 * u) 0) ^ 2) (by fun_prop)
    (fun u => by rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact max_zero_sq_le u)
  simpa only [oneSq, sub_neg_eq_add] using h

lemma continuous_oneSq_neg_central : Continuous (fun t => oneSq G (-1) (-t) 0) := by
  have h := continuous_integral_shift hG.logConcave hG.integrable_moment 0
    (φ := fun u => (max (-1 * u) 0) ^ 2) (by fun_prop)
    (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := max_zero_sq_le (-1 * u)
      nlinarith)
  simpa only [oneSq, sub_neg_eq_add] using h

/-- `H₊(0,t) + H₋(0,-t) = ∫ (y + t)² G(0,y) dy = P₂(0) + t² p(0)`. -/
lemma oneSq_central_add (t : ℝ) : oneSq G 1 (-t) 0 + oneSq G (-1) (-t) 0 =
    secMoment G 2 0 + t ^ 2 * secMoment G 0 0 := by
  rw [oneSq_add hG, secMoment_one_zero hG.even]
  ring

/-- The tangent inequality (4.6) for an arbitrary real shift `θ`: with `H = H_σ(r,0)`,
`E = ∂_t H_σ(r,0)`, `D = -r ∂_z H_σ(r,0)` and `K = H_σ(0,θ)` (the value at the endpoint `s = 1`
of the segment), `H log (K/H) ≤ D + θ E`. -/
lemma tangent_general {G₁ : ℝ × ℝ → ℝ} (hG₁c : Continuous G₁)
    (hG₁d : ∀ z y, HasDerivAt (fun z => G (z, y)) (G₁ (z, y)) z) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ z y, |G (z, y)| ≤ C * Real.exp (-c * y ^ 2) ∧
      |G₁ (z, y)| ≤ C * Real.exp (-c * y ^ 2))
    (γ r σ θ : ℝ) (hσ : σ ≠ 0) :
    oneSq G σ (γ * r) r * Real.log (segMom G γ r σ θ 1 / oneSq G σ (γ * r) r) ≤
      (∫ y, (2 * max (σ * (y - γ * r)) 0 * (σ * γ * r) * G (r, y) -
          r * ((max (σ * (y - γ * r)) 0) ^ 2 * G₁ (r, y)))) +
        θ * oneLin G σ (γ * r) r := by
  have hK0 : segMom G γ r σ θ 0 = oneSq G σ (γ * r) r := IsNiceDensity.segMom_zero γ r σ θ
  have hH : 0 < oneSq G σ (γ * r) r := oneSq_pos hG σ (γ * r) r hσ
  have hK1 : 0 < segMom G γ r σ θ 1 := hG.segMom_pos γ r σ θ 1 hσ
  -- derivative at `s = 0`
  obtain ⟨hint0, -⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r σ 0
  obtain ⟨-, hder⟩ := hG.hasDerivAt_segMom_aux hG₁c hG₁d hc hb γ r σ θ
  simp only [zero_mul, add_zero] at hint0
  rw [integral_add hint0 ((hG.integrable_maxLin σ (γ * r) r).const_mul θ),
    integral_const_mul] at hder
  -- tangent line of the concave function `log ∘ segMom`
  have hcc := concaveOn_log_of_isLogConcave (hG.isLogConcave_segMom γ r σ θ)
    (fun s => hG.segMom_pos γ r σ θ s hσ)
  have hlogd := hder.log (hG.segMom_pos γ r σ θ 0 hσ).ne'
  have hsl := hcc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hlogd
  rw [slope_def_field, hK0] at hsl
  simp only [sub_zero, div_one] at hsl
  rw [Real.log_div hK1.ne' hH.ne']
  rw [le_div_iff₀ hH] at hsl
  unfold oneLin
  linarith

/-- **Matched shifts** (6.4). If `H₊(0,t)/H₊(r,0) = H₋(0,-t)/H₋(r,0)`, then with
`S = H₊(r,0) + H₋(r,0) = S_γ(r)`,
`S log ((H₊(0,t) + H₋(0,-t))/S) ≤ -r S_γ'(r) + 2 t (P₁(r) - γ r p(r))`. -/
lemma matched_ineq (γ r t : ℝ)
    (hmatch : oneSq G 1 (-t) 0 * oneSq G (-1) (γ * r) r =
      oneSq G (-1) (-t) 0 * oneSq G 1 (γ * r) r) :
    (oneSq G 1 (γ * r) r + oneSq G (-1) (γ * r) r) *
        Real.log ((oneSq G 1 (-t) 0 + oneSq G (-1) (-t) 0) /
          (oneSq G 1 (γ * r) r + oneSq G (-1) (γ * r) r)) ≤
      -r * deriv (shearMoment G γ) r +
        t * (2 * (secMoment G 1 r - γ * r * secMoment G 0 r)) := by
  obtain ⟨G₁, hG₁c, hG₁d, C, c, hc, hb⟩ := hG.exists_joint_bound
  have Tp := tangent_general hG hG₁c hG₁d hc hb γ r 1 t one_ne_zero
  have Tm := tangent_general hG hG₁c hG₁d hc hb γ r (-1) (-t) (by norm_num)
  rw [segMom_one_pos] at Tp
  rw [segMom_one_neg] at Tm
  have hsum := hG.deriv_sum hG₁c hG₁d hc hb γ r
  have hE := oneLin_sub hG (γ * r) r
  have h := matched_sum (oneSq_pos hG 1 (γ * r) r one_ne_zero)
    (oneSq_pos hG (-1) (γ * r) r (by norm_num)) hmatch Tp Tm
  rw [hsum, hE] at h
  exact h

/-- Existence of a matching shift in `[-T, T]`, as soon as `T²` dominates the ratios
`M₀ H_±/H_∓` (here `p(0) = 1`). -/
lemma exists_matched (hp0 : secMoment G 0 0 = 1) {Hp Hm T : ℝ} (hHp : 0 ≤ Hp) (hHm : 0 ≤ Hm)
    (hT : 0 ≤ T) (h1 : secMoment G 2 0 * Hp ≤ T ^ 2 * Hm)
    (h2 : secMoment G 2 0 * Hm ≤ T ^ 2 * Hp) :
    ∃ t, |t| ≤ T ∧ oneSq G 1 (-t) 0 * Hm = oneSq G (-1) (-t) 0 * Hp := by
  have hcont : Continuous (fun t => oneSq G 1 (-t) 0 * Hm - oneSq G (-1) (-t) 0 * Hp) :=
    ((continuous_oneSq_pos_central hG).mul continuous_const).sub
      ((continuous_oneSq_neg_central hG).mul continuous_const)
  have hposT : 0 ≤ oneSq G 1 (-T) 0 * Hm - oneSq G (-1) (-T) 0 * Hp := by
    have ha := oneSq_central_add hG T
    have hb := oneSq_neg_central_le hG hT
    rw [hp0, mul_one] at ha
    have hK : T ^ 2 ≤ oneSq G 1 (-T) 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hK hHm, mul_le_mul_of_nonneg_right hb hHp]
  have hnegT : oneSq G 1 (- -T) 0 * Hm - oneSq G (-1) (- -T) 0 * Hp ≤ 0 := by
    have ha := oneSq_central_add hG (-T)
    have hb := oneSq_pos_central_le hG (neg_nonpos.2 hT)
    rw [hp0, mul_one, neg_sq] at ha
    have hK : T ^ 2 ≤ oneSq G (-1) (- -T) 0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hK hHp, mul_le_mul_of_nonneg_right hb hHm]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (by linarith : -T ≤ T) hcont.continuousOn
    ⟨hnegT, hposT⟩
  refine ⟨t, abs_le.2 ⟨ht.1, ht.2⟩, ?_⟩
  have : oneSq G 1 (-t) 0 * Hm - oneSq G (-1) (-t) 0 * Hp = 0 := hzero
  linarith

end SmallDrop

end BNT
