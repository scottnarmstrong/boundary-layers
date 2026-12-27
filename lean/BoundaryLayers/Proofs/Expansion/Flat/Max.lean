/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Expansion
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The maximum principle for smooth functions on a bounded smooth domain in the plane.
Expansion paper, Section 10. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Flat

/-- The Laplacian, computed along the coordinate lines. -/
def lap (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∑ i, iteratedDeriv 2 (fun s : ℝ => f (x + s • basis i)) 0

theorem contDiffAt_of_smoothNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Point 2)} {f : Point 2 → F} (hf : SmoothNear K f) {x : Point 2} (hx : x ∈ K) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨U, hU, hKU, h⟩ := hf
  exact h.contDiffAt (hU.mem_nhds (hKU hx))

theorem contDiffAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point 2 → F} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x) (v : Point 2) :
    ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • v)) 0 := by
  have h1 : ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) := by
    simpa using hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
  exact h1.comp (0 : ℝ) (by fun_prop)

theorem lap_sub {f g : Point 2 → ℝ} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : lap (fun y => f y - g y) x = lap f x - lap g x := by
  simp only [lap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    iteratedDeriv_fun_sub (contDiffAt_line hf _) (contDiffAt_line hg _)

theorem lap_add {f g : Point 2 → ℝ} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) : lap (fun y => f y + g y) x = lap f x + lap g x := by
  simp only [lap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    iteratedDeriv_fun_add (contDiffAt_line hf _) (contDiffAt_line hg _)

theorem lap_const_mul (c : ℝ) (f : Point 2 → ℝ) (x : Point 2) :
    lap (fun y => c * f y) x = c * lap f x := by
  simp only [lap, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul_field c _

theorem lap_neg (f : Point 2 → ℝ) (x : Point 2) : lap (fun y => -f y) x = -lap f x := by
  have h := lap_const_mul (-1) f x
  simpa using h

/-- A local maximum has a nonpositive second derivative. -/
theorem iteratedDeriv_two_nonpos {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hmax : IsLocalMax φ 0) : iteratedDeriv 2 φ 0 ≤ 0 := by
  by_contra hpos
  rw [not_le, iteratedDeriv_succ, iteratedDeriv_one] at hpos
  have hmin : IsLocalMin φ 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hφ.continuousAt
  have hc : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmin, hmax] with s h1 h2
    exact le_antisymm h2 h1
  have h0 : deriv (deriv φ) 0 = deriv (deriv fun _ : ℝ => φ 0) 0 := hc.deriv.deriv_eq
  rw [h0] at hpos
  simp at hpos

theorem isOpen_interior_domain (Ω : SmoothDomain 2) : IsOpen Ω.interior := by
  obtain ⟨ρ, hρ, h, -⟩ := Ω.definingFunction
  rw [h]
  exact isOpen_lt hρ.continuous continuous_const

theorem mem_boundary_of_closure {Ω : SmoothDomain 2} {x : Point 2} (hx : x ∈ closure Ω.interior)
    (h : x ∉ Ω.interior) : x ∈ Ω.boundary := by
  rw [SmoothDomain.boundary, (isOpen_interior_domain Ω).frontier_eq]
  exact ⟨hx, h⟩

/-- The maximum principle for subharmonic functions. -/
theorem max_principle (Ω : SmoothDomain 2) {v : Point 2 → ℝ}
    (hv : SmoothNear (closure Ω.interior) v) (hsub : ∀ x ∈ Ω.interior, 0 ≤ lap v x) {M : ℝ}
    (hb : ∀ p ∈ Ω.boundary, v p ≤ M) : ∀ x ∈ closure Ω.interior, v x ≤ M := by
  intro x hx
  have hK : IsCompact (closure Ω.interior) := Ω.bounded.isCompact_closure
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun y : Point 2 => y) continuousOn_id
  have key : ∀ δ > 0, v x ≤ M + δ * R ^ 2 := by
    intro δ hδ
    have hcont : ContinuousOn (fun y => v y + δ * ‖y‖ ^ 2) (closure Ω.interior) := by
      intro y hy
      exact ((contDiffAt_of_smoothNear hv hy).continuousAt.add (by fun_prop)).continuousWithinAt
    obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hcont
    have hzb : z ∈ Ω.boundary := by
      refine mem_boundary_of_closure hz fun hzi => ?_
      have hvz := contDiffAt_of_smoothNear hv hz
      have hqz : ContDiffAt ℝ ∞ (fun y : Point 2 => δ * ‖y‖ ^ 2) z :=
        ((contDiff_norm_sq ℝ).contDiffAt).const_smul δ
      have hnon : lap (fun y => v y + δ * ‖y‖ ^ 2) z ≤ 0 := by
        refine Finset.sum_nonpos fun i _ => iteratedDeriv_two_nonpos
          (contDiffAt_line (hvz.add hqz) _) ?_
        have hnhds : ∀ᶠ s : ℝ in 𝓝 0, z + s • basis i ∈ Ω.interior := by
          have hc : Continuous fun s : ℝ => z + s • (basis i : Point 2) := by fun_prop
          exact hc.continuousAt.preimage_mem_nhds
            ((isOpen_interior_domain Ω).mem_nhds (by simpa using hzi))
        filter_upwards [hnhds] with s hs
        simpa using hzmax (subset_closure hs)
      have hq : lap (fun y : Point 2 => δ * ‖y‖ ^ 2) z = 4 * δ := by
        have h1 : ∀ i : Fin 2, iteratedDeriv 2
            (fun s : ℝ => δ * ‖z + s • (basis i : Point 2)‖ ^ 2) 0 = 2 * δ := by
          intro i
          have h2 : (fun s : ℝ => δ * ‖z + s • (basis i : Point 2)‖ ^ 2) =
              fun s => δ * ‖z‖ ^ 2 + 2 * δ * inner ℝ z (basis i : Point 2) * s + δ * s ^ 2 := by
            funext s
            have hb1 : ‖(basis i : Point 2)‖ = 1 := by simp [basis]
            rw [norm_add_sq_real, inner_smul_right, norm_smul, hb1, Real.norm_eq_abs,
              mul_one, sq_abs]
            ring
          have h3 : ∀ a b c : ℝ, iteratedDeriv 2 (fun s => a + b * s + c * s ^ 2) 0 = 2 * c := by
            intro a b c
            have h4 : deriv (fun s => a + b * s + c * s ^ 2) = fun s => b + c * (2 * s) := by
              funext s
              have h5 := (((hasDerivAt_id s).const_mul b).const_add a).add
                ((hasDerivAt_pow 2 s).const_mul c)
              simpa [Pi.add_def] using h5.deriv
            rw [iteratedDeriv_succ, iteratedDeriv_one, h4]
            have h6 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c).const_add b
            simp [mul_comm]
          rw [h2, h3]
        simp only [lap, h1, Fin.sum_univ_two]
        ring
      rw [lap_add hvz hqz, hq] at hnon
      have := hsub z hzi
      linarith
    have h1 : v x + δ * ‖x‖ ^ 2 ≤ v z + δ * ‖z‖ ^ 2 := hzmax hx
    have h2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR z hz) 2
    have h3 := hb z hzb
    have h4 := mul_le_mul_of_nonneg_left h2 hδ.le
    have h5 : 0 ≤ δ * ‖x‖ ^ 2 := by positivity
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos : 0 < R ^ 2 + 1 := by positivity
  refine (key (η / (R ^ 2 + 1)) (div_pos hη hpos)).trans ?_
  have : η / (R ^ 2 + 1) * R ^ 2 ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  linarith

/-- A smooth function which is harmonic in the domain. -/
def Harm (Ω : SmoothDomain 2) (s : Point 2 → ℝ) : Prop :=
  SmoothNear (closure Ω.interior) s ∧ ∀ x ∈ Ω.interior, lap s x = 0

theorem abs_le_of_harm {Ω : SmoothDomain 2} {s : Point 2 → ℝ} (hs : Harm Ω s) {M : ℝ}
    (hb : ∀ p ∈ Ω.boundary, |s p| ≤ M) : ∀ x ∈ closure Ω.interior, |s x| ≤ M := by
  intro x hx
  have h1 := max_principle Ω hs.1 (fun y hy => (hs.2 y hy).ge)
    (fun p hp => (abs_le.1 (hb p hp)).2) x hx
  have hneg : SmoothNear (closure Ω.interior) fun y => -s y := by
    obtain ⟨U, hU, hKU, h⟩ := hs.1
    exact ⟨U, hU, hKU, h.neg⟩
  have h2 := max_principle Ω hneg (fun y hy => by rw [lap_neg, hs.2 y hy, neg_zero])
    (M := M) (fun p hp => by have := (abs_le.1 (hb p hp)).1; linarith) x hx
  exact abs_le.2 ⟨by linarith, h1⟩

theorem Harm.sub {Ω : SmoothDomain 2} {s t : Point 2 → ℝ} (hs : Harm Ω s) (ht : Harm Ω t) :
    Harm Ω (fun y => s y - t y) := by
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨U, hU, hKU, h⟩ := hs.1
    obtain ⟨V, hV, hKV, h'⟩ := ht.1
    exact ⟨U ∩ V, hU.inter hV, subset_inter hKU hKV,
      (h.mono inter_subset_left).sub (h'.mono inter_subset_right)⟩
  · rw [lap_sub (contDiffAt_of_smoothNear hs.1 (subset_closure hx))
      (contDiffAt_of_smoothNear ht.1 (subset_closure hx)), hs.2 x hx, ht.2 x hx, sub_zero]

theorem Harm.const_mul {Ω : SmoothDomain 2} {s : Point 2 → ℝ} (hs : Harm Ω s) (c : ℝ) :
    Harm Ω (fun y => c * s y) := by
  refine ⟨?_, fun x hx => by rw [lap_const_mul, hs.2 x hx, mul_zero]⟩
  obtain ⟨U, hU, hKU, h⟩ := hs.1
  exact ⟨U, hU, hKU, contDiffOn_const.mul h⟩

theorem Harm.sum {Ω : SmoothDomain 2} {s : ℕ → Point 2 → ℝ} (hs : ∀ n, Harm Ω (s n)) (N : ℕ) :
    Harm Ω (fun y => ∑ n ∈ Finset.range N, s n y) := by
  induction N with
  | zero =>
    refine ⟨⟨univ, isOpen_univ, subset_univ _, by simpa using contDiffOn_const⟩, fun x _ => ?_⟩
    simp [lap]
  | succ N ih =>
    have h := Harm.sub ih (Harm.const_mul (hs N) (-1))
    have e : (fun y => ∑ n ∈ Finset.range (N + 1), s n y) =
        fun y => (∑ n ∈ Finset.range N, s n y) - -1 * s N y := by
      funext y
      rw [Finset.sum_range_succ]
      ring
    rw [e]
    exact h

/-- The second derivative along a line is the second directional derivative. -/
theorem iteratedDeriv_two_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Point 2 → F} {x : Point 2} (hf : ContDiffAt ℝ ∞ f x) (v : Point 2) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • v)) 0 =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have h2 : ContDiffAt ℝ 2 f x :=
    hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top)
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => x + r • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hx0 : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous fun s : ℝ => x + s • v := by fun_prop
    simpa using hc.tendsto 0
  have h1 : deriv (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 0] fun s => fderiv ℝ f (x + s • v) v := by
    filter_upwards [hx0.eventually (h2.eventually (by simp))] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have h3 : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1.deriv_eq]
  have h4 : HasFDerivAt (fun y => fderiv ℝ f y v) (fderiv ℝ (fun y => fderiv ℝ f y v) x)
      (x + (0 : ℝ) • v) := by simpa using h3.hasFDerivAt
  exact (h4.comp_hasDerivAt (0 : ℝ) (hline 0)).deriv

/-- A field which solves the Laplace equation has a harmonic component. -/
theorem harm_of_field {Ω : SmoothDomain 2} {u : Field 2 1}
    (hu : SmoothNear (closure Ω.interior) u)
    (heq : ∀ x ∈ Ω.interior, ellipticOp (identityCoeff 2 1) u x = 0) :
    Harm Ω (fun y => u y 0) := by
  have hsm : SmoothNear (closure Ω.interior) fun y => u y 0 := by
    obtain ⟨U, hU, hKU, h⟩ := hu
    exact ⟨U, hU, hKU, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn h⟩
  refine ⟨hsm, fun x hx => ?_⟩
  have hux := contDiffAt_of_smoothNear hu (subset_closure hx)
  have hflux : ∀ i, flux (identityCoeff 2 1) u i = fun y => fderiv ℝ u y (basis i) := by
    intro i
    funext y
    ext α
    have hα : α = 0 := Subsingleton.elim _ _
    subst hα
    simp only [flux, vec, identityCoeff, derivCoord, Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> simp
  have h1 : lap (fun y => u y 0) x =
      (∑ i, derivCoord i (flux (identityCoeff 2 1) u i) x) 0 := by
    rw [lap, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [derivCoord, hflux, ← iteratedDeriv_two_line hux]
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).iteratedFDeriv_comp_left
      (contDiffAt_line hux (basis i)) (i := 2) le_rfl
    have h3 := congrArg (fun T => T fun _ => (1 : ℝ)) h2
    simpa [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def] using h3
  have h4 : ∑ i, derivCoord i (flux (identityCoeff 2 1) u i) x = 0 := by
    have h5 := heq x hx
    rwa [ellipticOp, neg_eq_zero] at h5
  rw [h1, h4]
  rfl

end BoundaryLayers.Flat
