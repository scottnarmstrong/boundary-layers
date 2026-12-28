/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer
public import BoundaryLayers.Defs.Regularity.Ball

/-! The outputs with finitely many modes converge faster than every power of the number of modes, uniformly in the
normal, and the limits are the true outputs at the good normals. -/

@[expose] public section

open Filter Topology

noncomputable section

namespace BoundaryLayers

/-- An array of Fourier coefficients with finite Sobolev norm of order `s`. -/
def ModeSobolev {d : ℕ} {F : Type*} [NormedAddCommGroup F] (s : ℤ) (u : PhaseMode d → F) : Prop :=
  Summable fun k => (phaseWeight 1 s k * ‖u k‖) ^ 2

/-- The Fourier coefficients of the tangential field `∑ T_ij w_ij`. -/
def tangentArray {d m : ℕ} (n : Point d) (w : Fin d → Fin d → Field d m) (k : PhaseMode d) : PhaseGrad d m :=
  ∑ i, ∑ j, phaseNormal (tangent n i j) (phaseSlice (w i j) k)

/-- Bounds in every Sobolev norm, uniform in the number of modes and in the normal. -/
def RegBallBound.Stmt : Prop :=
  ∀ d s : ℕ, ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R : ℕ), ‖n‖ = 1 →
        (∀ f : PhaseSeq d (PhaseVec (Fin m)), ModeSobolev (s + 1) f →
          phaseNorm s (ballFlux L R n f) ≤ C * phaseNorm (s + 1) f) ∧
        ∀ g : PhaseSeq d (PhaseGrad d m), ModeSobolev (s + 1) g →
          phaseNorm s (ballGradient L R n g) ≤ C * phaseNorm (s + 1) g

/-- The outputs with `R` and with more than `R` modes differ by less than every power of `1 / R`. -/
def RegBallCauchy.Stmt : Prop :=
  ∀ d s N : ℕ, ∃ r s' : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)),
      SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A → PhaseKernelRep A 1 0 L →
      ∀ (n : Point d) (R R' : ℕ), ‖n‖ = 1 → 1 ≤ R → R ≤ R' →
        (∀ f : PhaseSeq d (PhaseVec (Fin m)), ModeSobolev s' f →
          phaseNorm s (ballFlux L R' n f - ballFlux L R n f : PhaseSeq d (PhaseVec (Fin m))) ≤
            C * ((R : ℝ) ^ N)⁻¹ * phaseNorm s' f) ∧
        ∀ g : PhaseSeq d (PhaseGrad d m), ModeSobolev s' g →
          phaseNorm s (ballGradient L R' n g - ballGradient L R n g : PhaseSeq d (PhaseGrad d m)) ≤
            C * ((R : ℝ) ^ N)⁻¹ * phaseNorm s' g

/-- At a Diophantine normal the outputs converge to the outputs of the layer: to the conormal derivative for given
boundary values, and to minus the tangential gradient of the boundary values for a given conormal derivative. -/
def RegBallExact.Stmt : Prop :=
  ∀ (d m : ℕ) (ell : ℝ) (A : Coeff d m) (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (n : Point d) (v : LiftFunction d m), 2 ≤ d → 0 < ell →
    SmoothCoefficients A → Elliptic ell A → PhaseKernelRep A 1 0 L → Diophantine n →
    (∀ (f : Field d m) (x : PhaseSeq d (PhaseVec (Fin m))), PhaseSolves A n (.inl f) v → (∀ k, x k = phaseSlice f k) →
      ∀ k, Tendsto (fun R : ℕ => ballFlux L R n x k) atTop (𝓝 (phaseSlice (traceFlux A n v) k))) ∧
    ∀ (w : Fin d → Fin d → Field d m) (x : PhaseSeq d (PhaseGrad d m)), PhaseSolves A n (.inr w) v →
      (∀ k, x k = tangentArray n w k) →
      ∀ k, Tendsto (fun R : ℕ => ballGradient L R n x k) atTop
        (𝓝 (-(Complex.I • phaseNormal (project n (phaseFreq k)) (phaseU n v 0 k))))

end BoundaryLayers
