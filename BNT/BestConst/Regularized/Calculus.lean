/-
# Twice differentiable functions of one real variable

Elementary facts used for Proposition 5.1 in the paper's form. The functions `t ↦ N_q(Z + tY)`
are twice differentiable, but their second derivatives are not known to be continuous, so we work
with `Differentiable ℝ f ∧ Differentiable ℝ (deriv f)` rather than with `ContDiff`.

* `BNT.Prop51.TwiceDiffAt f t` : `f` is differentiable near `t` and `f'` is differentiable at
  `t`; this is stable under local changes of `f`, and `s ↦ ψ(s) n(φ(s))` has this property for
  `n` twice differentiable and `ψ`, `φ` of class `C²` at `t`.
* `BNT.Prop51.deriv2_nonneg_of_convexOn` : a convex differentiable function has `f'' ≥ 0`.
* `BNT.Prop51.deriv2_mul_comp_affine` : the second derivative of `s ↦ α f(t₀ + s κ)`.
-/
import BNT.Defs

open Filter Topology Set

namespace BNT

namespace Prop51

/-- A function with a first and a second derivative everywhere. -/
lemma exists_hasDerivAt_iff_differentiable {f : ℝ → ℝ} :
    (∃ f' f'' : ℝ → ℝ, ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t) ↔
      Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
  constructor
  · rintro ⟨f', f'', h⟩
    have hd : deriv f = f' := funext fun t => (h t).1.deriv
    exact ⟨fun t => (h t).1.differentiableAt, hd ▸ fun t => (h t).2.differentiableAt⟩
  · rintro ⟨h1, h2⟩
    exact ⟨deriv f, deriv (deriv f), fun t => ⟨(h1 t).hasDerivAt, (h2 t).hasDerivAt⟩⟩

/-- `f` is differentiable near `t` and its derivative is differentiable at `t`. -/
def TwiceDiffAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s) ∧ DifferentiableAt ℝ (deriv f) t

lemma TwiceDiffAt.congr {f g : ℝ → ℝ} {t : ℝ} (hg : TwiceDiffAt g t) (hfg : f =ᶠ[𝓝 t] g) :
    TwiceDiffAt f t := by
  refine ⟨?_, hg.2.congr_of_eventuallyEq hfg.deriv⟩
  filter_upwards [hg.1, hfg.eventuallyEq_nhds] with s hs hfs
  exact hs.congr_of_eventuallyEq hfs

/-- A function which is twice differentiable at every point. -/
lemma differentiable_of_twiceDiffAt {f : ℝ → ℝ} (h : ∀ t, TwiceDiffAt f t) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) :=
  ⟨fun t => (h t).1.self_of_nhds, fun t => (h t).2⟩

/-- `s ↦ ψ(s) n(φ(s))` is twice differentiable at `t` if `n` is twice differentiable and `ψ`, `φ`
are of class `C²` at `t`. -/
lemma twiceDiffAt_mul_comp {n ψ φ : ℝ → ℝ} {t : ℝ} (hn : Differentiable ℝ n)
    (hn' : Differentiable ℝ (deriv n)) (hψ : ContDiffAt ℝ 2 ψ t) (hφ : ContDiffAt ℝ 2 φ t) :
    TwiceDiffAt (fun s => ψ s * n (φ s)) t := by
  have hψe : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ψ s :=
    (hψ.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have hφe : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ φ s :=
    (hφ.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  have hψ1 : DifferentiableAt ℝ (deriv ψ) t := by
    have h : ContDiffAt ℝ 1 (deriv ψ) t := hψ.derivWithin (m := 1) (by norm_num)
    exact h.differentiableAt (by simp)
  have hφ1 : DifferentiableAt ℝ (deriv φ) t := by
    have h : ContDiffAt ℝ 1 (deriv φ) t := hφ.derivWithin (m := 1) (by norm_num)
    exact h.differentiableAt (by simp)
  have hd : deriv (fun s => ψ s * n (φ s)) =ᶠ[𝓝 t]
      fun s => deriv ψ s * n (φ s) + ψ s * (deriv n (φ s) * deriv φ s) := by
    filter_upwards [hψe, hφe] with s hs1 hs2
    exact (hs1.hasDerivAt.mul ((hn (φ s)).hasDerivAt.comp s hs2.hasDerivAt)).deriv
  refine ⟨?_, DifferentiableAt.congr_of_eventuallyEq ?_ hd⟩
  · filter_upwards [hψe, hφe] with s hs1 hs2
    exact hs1.mul ((hn (φ s)).comp s hs2)
  · have h1 : DifferentiableAt ℝ ψ t := hψe.self_of_nhds
    have h2 : DifferentiableAt ℝ φ t := hφe.self_of_nhds
    exact (hψ1.mul ((hn (φ t)).comp t h2)).add
      (h1.mul (((hn' (φ t)).comp t h2).mul hφ1))

/-- A convex differentiable function has a nonnegative second derivative. -/
lemma deriv2_nonneg_of_convexOn {f : ℝ → ℝ} (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (t : ℝ) : 0 ≤ deriv (deriv f) t :=
  (monotoneOn_univ.1 (hc.monotoneOn_deriv fun x _ => hd x)).deriv_nonneg

/-- The second derivative of `s ↦ α f(t₀ + s κ)`. -/
lemma deriv2_mul_comp_affine {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (α t₀ κ s : ℝ) :
    deriv (deriv fun s => α * f (t₀ + s * κ)) s = α * κ ^ 2 * deriv (deriv f) (t₀ + s * κ) := by
  have haff : ∀ s : ℝ, HasDerivAt (fun s : ℝ => t₀ + s * κ) κ s := fun s => by
    simpa using ((hasDerivAt_id s).mul_const κ).const_add t₀
  have h1 : deriv (fun s => α * f (t₀ + s * κ)) = fun s => α * (deriv f (t₀ + s * κ) * κ) :=
    funext fun s => (((hf _).hasDerivAt.comp s (haff s)).const_mul α).deriv
  rw [h1]
  have h2 := ((((hf' _).hasDerivAt.comp s (haff s)).mul_const κ).const_mul α).deriv
  rw [show (fun s => α * (deriv f (t₀ + s * κ) * κ)) =
    fun y => α * ((deriv f ∘ fun s => t₀ + s * κ) y * κ) from rfl, h2]
  ring

/-- The second derivative of `N - c σ`. -/
lemma deriv2_sub_const_mul {N σ : ℝ → ℝ} (hN : Differentiable ℝ N)
    (hN' : Differentiable ℝ (deriv N)) (hσ : Differentiable ℝ σ)
    (hσ' : Differentiable ℝ (deriv σ)) (c t : ℝ) :
    deriv (deriv fun s => N s - c * σ s) t = deriv (deriv N) t - c * deriv (deriv σ) t := by
  have h1 : deriv (fun s => N s - c * σ s) = fun s => deriv N s - c * deriv σ s :=
    funext fun s => ((hN s).hasDerivAt.sub ((hσ s).hasDerivAt.const_mul c)).deriv
  rw [h1]
  exact ((hN' t).hasDerivAt.sub ((hσ' t).hasDerivAt.const_mul c)).deriv

end Prop51

end BNT
