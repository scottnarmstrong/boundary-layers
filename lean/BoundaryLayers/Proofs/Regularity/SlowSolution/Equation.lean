/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.ModeField
import BoundaryLayers.Proofs.Regularity.BallLimit.Layer

/-! Equation and conormal trace of the Fourier modes. -/

open ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

@[expose] public def complexGradient (f : Point d → PhaseVec (Fin m)) (x : Point d) : PhaseGrad d m :=
  WithLp.toLp 2 fun a => fderiv ℝ f x (basis a.1) a.2

@[expose] public def complexDivergence (Q : Point d → PhaseGrad d m) (x : Point d) : PhaseVec (Fin m) :=
  WithLp.toLp 2 fun α => ∑ i, fderiv ℝ (fun y => Q y (i, α)) x (basis i)

private def modeFluxMap (T : PhaseGrad d m →L[ℂ] PhaseGrad d m)
    (n ξ : Point d) (g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)) :
    PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  T.comp (Complex.I • normalMap ξ - (normalMap n).comp g)

private theorem modeGradient_eq {g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)}
    {n ξ : Point d} {p : ℝ} {a : PhaseVec (Fin m)} {x : Point d}
    (hx : -1 / 2 < p * (-inner ℝ n x)) :
    let u := complexMode g n ξ p a x
    complexGradient (complexMode g n ξ p a) x =
      (p : ℂ) • (Complex.I • phaseNormal ξ u - phaseNormal n (g u)) := by
  intro u
  ext ⟨i, α⟩
  change fderiv ℝ (complexMode g n ξ p a) x (basis i) α = _
  rw [complexMode_fderiv _ _ _ _ _ _ hx]
  simp [u, phaseNormal, basis, EuclideanSpace.inner_single_right]
  ring

private theorem modeFlux_eq {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)}
    {n ξ : Point d} {p : ℝ} {a : PhaseVec (Fin m)} {x : Point d}
    (hx : -1 / 2 < p * (-inner ℝ n x)) :
    T (complexGradient (complexMode g n ξ p a) x) =
      (p : ℂ) • modeFluxMap T n ξ g (complexMode g n ξ p a x) := by
  rw [modeGradient_eq hx, map_smul]
  rfl

private theorem modeFlux_divergence {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)} {n ξ : Point d} {p : ℝ}
    {a : PhaseVec (Fin m)} {x : Point d} (hx : -1 / 2 < p * (-inner ℝ n x)) :
    let u := complexMode g n ξ p a x
    let P := modeFluxMap T n ξ g
    complexDivergence (fun y => T (complexGradient (complexMode g n ξ p a) y)) x =
      (p : ℂ) ^ 2 • (Complex.I • phaseContract ξ (P u) - phaseContract n (P (g u))) := by
  intro u P
  have hc : Continuous (fun y : Point d => p * (-inner ℝ n y)) :=
    continuous_const.mul (innerSL ℝ n).continuous.neg
  have heq : (fun y => T (complexGradient (complexMode g n ξ p a) y)) =ᶠ[nhds x]
      fun y => (p : ℂ) • P (complexMode g n ξ p a y) := by
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hx] with y hy
    exact modeFlux_eq hy
  ext α
  change ∑ i, fderiv ℝ (fun y => T (complexGradient (complexMode g n ξ p a) y) (i, α)) x (basis i) = _
  have hterm (i : Fin d) :
      fderiv ℝ (fun y => T (complexGradient (complexMode g n ξ p a) y) (i, α)) x (basis i) =
      (p : ℂ) ^ 2 * (Complex.I * ((ξ i : ℂ) * P u (i, α)) -
        (n i : ℂ) * P (g u) (i, α)) := by
    let proj := EuclideanSpace.proj (i, α) (𝕜 := ℂ)
    let L := ((p : ℂ) • proj.comp P).restrictScalars ℝ
    have hL : (fun y => T (complexGradient (complexMode g n ξ p a) y) (i, α)) =ᶠ[nhds x]
        L ∘ complexMode g n ξ p a := heq.fun_comp fun v => v (i, α)
    rw [hL.fderiv_eq, (L.hasFDerivAt.comp x
      ((complexMode_smooth g n ξ p a).differentiable (by simp) x).hasFDerivAt).fderiv, comp_apply,
      complexMode_fderiv _ _ _ _ _ _ hx]
    change (p : ℂ) * P (((p * inner ℝ ξ (basis i) : ℝ) : ℂ) •
        (Complex.I • u) - ((p * inner ℝ n (basis i) : ℝ) : ℂ) • g u) (i, α) = _
    simp [map_sub, map_smul, basis, EuclideanSpace.inner_single_right]
    ring
  simp_rw [hterm]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, phaseContract,
    Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]

public theorem graph_mode_equation {T : PhaseGrad d m →L[ℂ] PhaseGrad d m}
    {n ξ : Point d} {K : ℝ} (hK : 0 < K) (hl : (oneMode T n ξ).IsLayer K)
    {X : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m)}
    (hX : GraphInvariant (oneMode T n ξ).generator X)
    {p : ℝ} {a : PhaseVec (Fin m)} {x : Point d} (hx : -1 / 2 < p * (-inner ℝ n x)) :
    let g := graphGenerator (oneMode T n ξ).generator X
    let f := complexMode g n ξ p a
    let Q := fun y => T (complexGradient f y)
    phaseContract n (Q x) = (p : ℂ) • X (f x) ∧ complexDivergence Q x = 0 := by
  intro g f Q
  let o := oneMode T n ξ
  let P := modeFluxMap T n ξ g
  have hop (v : PhaseVec (Fin m)) : P v = o.flux (v, X v) := by
    have hs : g v = o.slope (v, X v) := congrArg Prod.fst (mode_generator_components n ξ (v, X v))
    change T (Complex.I • normalMap ξ v - normalMap n (g v)) = _
    rw [hs]
    rfl
  have hn (v : PhaseVec (Fin m)) : phaseContract n (P v) = X v := by
    rw [hop]
    exact mode_normal_flux hK hl (v, X v)
  have hξ (v : PhaseVec (Fin m)) : Complex.I • phaseContract ξ (P v) = X (g v) := by
    rw [hop]
    have h := congrArg Prod.snd (mode_generator_components (T := T) n ξ (v, X v))
    exact h.symm.trans (hX v)
  constructor
  · change phaseContract n (T (complexGradient f x)) = _
    rw [modeFlux_eq hx, ← BallLimit.adjoint_normalMap, map_smul, BallLimit.adjoint_normalMap]
    rw [hn]
  · change complexDivergence (fun y => T (complexGradient f y)) x = 0
    rw [modeFlux_divergence hx]
    change (p : ℂ) ^ 2 • (Complex.I • phaseContract ξ (P (f x)) -
      phaseContract n (P (g (f x)))) = 0
    rw [hξ, hn, sub_self, smul_zero]

end BoundaryLayers.SlowSolutionProof
