/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Series
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Coordinates
public import BoundaryLayers.Proofs.Regularity.SlowSolution.OneMode

/-! A single oscillating potential in physical coordinates. -/

open ContinuousLinearMap NormedSpace
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

@[expose] public def complexMode (g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (n ξ : Point d) (p : ℝ) (a : PhaseVec (Fin m)) (x : Point d) : PhaseVec (Fin m) :=
  oscillatingFlow g (p • slowCoordinates n ξ x) a

public theorem complexMode_smooth (g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (n ξ : Point d) (p : ℝ) (a : PhaseVec (Fin m)) : ContDiff ℝ ∞ (complexMode g n ξ p a) :=
  ((ContinuousLinearMap.apply ℂ _ a).restrictScalars ℝ).contDiff.comp
    ((oscillatingFlow_smooth g).comp (p • slowCoordinates n ξ).contDiff)

private theorem mode_eq_near (g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (n ξ : Point d) (p : ℝ) (a : PhaseVec (Fin m)) {x : Point d}
    (hx : -1 / 2 < p * (-inner ℝ n x)) :
    complexMode g n ξ p a =ᶠ[nhds x]
      fun y => Complex.exp (((p * inner ℝ ξ y : ℝ) : ℂ) * Complex.I) •
        exp (((p * (-inner ℝ n y) : ℝ) : ℂ) • g) a := by
  have hL : Continuous (fun y => p * (-inner ℝ n y)) :=
    continuous_const.mul (innerSL ℝ n).continuous.neg
  have h := (extendedFlow_near hx g).comp_tendsto hL.continuousAt
  filter_upwards [h] with y hy
  simp only [Function.comp_apply] at hy
  simp only [complexMode, oscillatingFlow, slowCoordinates_apply, Prod.smul_mk, smul_eq_mul, hy,
    smul_apply]

public theorem complexMode_fderiv (g : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m))
    (n ξ v : Point d) (p : ℝ) (a : PhaseVec (Fin m)) {x : Point d}
    (hx : -1 / 2 < p * (-inner ℝ n x)) :
    fderiv ℝ (complexMode g n ξ p a) x v =
      ((p * inner ℝ ξ v : ℝ) : ℂ) • (Complex.I • complexMode g n ξ p a x) -
      ((p * inner ℝ n v : ℝ) : ℂ) • g (complexMode g n ξ p a x) := by
  let L : Point d →L[ℝ] ℝ := p • innerSL ℝ ξ
  let D : Point d →L[ℝ] ℝ := p • (-innerSL ℝ n)
  let τ : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * Complex.I)
  let u : ℝ → PhaseVec (Fin m) := fun t => exp ((t : ℂ) • g) a
  have hτ (s : ℝ) : HasDerivAt τ (Complex.I * τ s) s := by
    rw [show τ = fun t : ℝ => exp ((t : ℂ) • Complex.I) by
      funext t; dsimp [τ]; rw [Complex.exp_eq_exp_ℂ]]
    exact hasDerivAt_exp_smul_const' Complex.I s
  have hu (t : ℝ) : HasDerivAt u (g (u t)) t := by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) g t
    exact ((ContinuousLinearMap.apply ℂ _ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hline : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL : HasDerivAt (fun r : ℝ => L (x + r • v)) (L v) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hline
  have hD : HasDerivAt (fun r : ℝ => D (x + r • v)) (D v) 0 :=
    D.hasFDerivAt.comp_hasDerivAt 0 hline
  have h := ((hτ (L (x + (0 : ℝ) • v))).scomp 0 hL).smul
    ((hu (D (x + (0 : ℝ) • v))).scomp 0 hD)
  have hEq := mode_eq_near g n ξ p a hx
  have hval : complexMode g n ξ p a x = τ (L x) • u (D x) := hEq.eq_of_nhds
  rw [hEq.fderiv_eq, hval]
  have hF : DifferentiableAt ℝ (fun y => τ (L y) • u (D y)) x :=
    ((hτ (L x)).differentiableAt.comp x L.differentiableAt).smul
      ((hu (D x)).differentiableAt.comp x D.differentiableAt)
  have hfd : HasFDerivAt (fun y => τ (L y) • u (D y))
      (fderiv ℝ (fun y => τ (L y) • u (D y)) x) (x + (0 : ℝ) • v) := by
    simpa using hF.hasFDerivAt
  have hdr := hfd.comp_hasDerivAt 0 hline
  have hh := hdr.unique h
  simp only [Function.comp_apply, zero_smul, add_zero] at hh
  change fderiv ℝ (fun y => τ (L y) • u (D y)) x v = _
  rw [hh]
  have hLv : L v = p * inner ℝ ξ v := rfl
  have hDv : D v = -(p * inner ℝ n v) := by
    change p * -inner ℝ n v = _
    rw [mul_neg]
  rw [hLv, hDv, add_comm]
  simp only [Complex.real_smul, neg_smul, smul_neg, map_smul,
    smul_smul, sub_eq_add_neg]
  congr 1
  apply congrArg Neg.neg
  change τ (L x) • ((↑(p * inner ℝ n v) : ℂ) • g (u (D x))) = _
  rw [smul_smul, mul_comm]

end BoundaryLayers.SlowSolutionProof
