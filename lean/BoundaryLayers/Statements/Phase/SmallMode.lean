/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Probe

/-! The grazing-mode trace estimate from a two-scale adjoint test. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

/-- NOTE §4. A homogenized constant-coefficient test with unit trace or conormal
p times a unit vector. Constants depend on d,m,ell,M, uniformly in the mode and normal.
Used by PhaseSmallMode. -/
def PhaseProbeSolve.Stmt : Prop :=
  ∀ (d m : ℕ) (ell M : ℝ), 2 ≤ d → 0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (H : Tensor d m), Elliptic ell (fun _ => H) → CoefficientBound 0 M (fun _ => H) →
    ∀ (n : Point d) (k : PhaseMode d), Diophantine n → k ≠ 0 →
      ∀ β : PhaseVec (Fin m), ‖β‖ ≤ 1 →
      ∃ uD uN : ℝ → PhaseVec (Fin m),
        PhaseProbe H n k uD ∧ PhaseProbe H n k uN ∧
        PhaseProbeBound n k uD C ∧ PhaseProbeBound n k uN C ∧
        uD 0 = β ∧
        phaseContract n (phaseTensor H (phaseProbeE n k uN 0)) = phaseP n k • β ∧
        ‖uN 0‖ ≤ C

/-- NOTE §4. Exact two-scale flux expansion for the corrected probe.
Used by PhaseProbeIdentity. -/
def PhaseProbeFlux.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m),
    SmoothCoefficients A → IsCorrector A χ →
    HasFluxPotential A (effective A χ) χ Φ →
    ∀ (n : Point d) (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m)), ‖n‖ = 1 →
      SmoothNear (Ici (0 : ℝ)) u →
      let e := phaseProbeGradient n k u
      let W := fun z : Point d × ℝ =>
        phaseProbeField k u z + phaseChiAct χ (z.1 - z.2 • n) (e z)
      ∀ z : Point d × ℝ, 0 ≤ z.2 →
        phaseTensor (A (z.1 - z.2 • n))
            (WithLp.toLp 2 (fun a : Fin d × Fin m => liftDeriv n a.1 W z a.2)) =
          phaseTensor (effective A χ) (e z) +
            WithLp.toLp 2 (fun a : Fin d × Fin m =>
              ∑ l, liftDeriv n l (fun x => phasePhiAct Φ l a.1
                (x.1 - x.2 • n) (e x)) z a.2) +
            phaseProbeR A χ Φ n e z

/-- NOTE §4. Exact skew integration by parts for the corrected adjoint probe.
All terms are integrable and the skew term uses the tangential gradient at the face.
Used by PhaseProbeError. -/
def PhaseProbeIdentity.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (χ : Corrector d m) (Φ : FluxPotential d m),
    SmoothCoefficients A → IsCorrector (adjoint A) χ →
    HasFluxPotential (adjoint A) (effective (adjoint A) χ) χ Φ →
    ∀ (n : Point d) (v : LiftFunction d m), Diophantine n →
      LiftClass n v → LiftEquation A n v →
    ∀ (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m)), k ≠ 0 →
      PhaseProbe (effective (adjoint A) χ) n k u →
      let H := effective (adjoint A) χ
      let e := phaseProbeGradient n k u
      let h := traceFlux A n v
      let b := fun y : Point d =>
        let E := phaseLiftE n v (y, 0)
        E - phaseNormal n (phaseContract n E)
      let face := fun y => inner ℂ (b y) (phaseProbeFace Φ n y (e (y, 0)))
      let corr := fun y => inner ℂ (phaseComplex (h y)) (phaseChiAct χ y (e (y, 0)))
      let rem := fun z => inner ℂ (phaseLiftE n v z) (phaseProbeR (adjoint A) χ Φ n e z)
      Integrable face (torus d) ∧ Integrable corr (torus d) ∧
      Integrable rem (cylinderMeasure d) ∧
      inner ℂ (phaseSlice h k) (u 0) -
          inner ℂ (phaseU n v 0 k) (phaseContract n (phaseTensor H (phaseProbeE n k u 0))) =
        average face - average corr + ∫ z, rem z ∂cylinderMeasure d

/-- NOTE §4. Two-scale testing against a single-mode solution for the effective adjoint.
The coefficient order depends on d,s; the constant also on m,ell,M.
Used by PhaseSmallMode. -/
def PhaseProbeError.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (χ : Corrector d m), IsCorrector (adjoint A) χ →
    ∀ (n : Point d) (v : LiftFunction d m), Diophantine n →
      LiftClass n v → LiftEquation A n v →
    ∀ (k : PhaseMode d) (u : ℝ → PhaseVec (Fin m)), k ≠ 0 → phaseP n k ≤ 1 / 4 →
      PhaseProbe (effective (adjoint A) χ) n k u →
      let f := phaseU n v 0
      let h := phaseSlice (traceFlux A n v)
      let e := phaseProbeE n k u
      let μ := volume.restrict (Ioi (0 : ℝ))
      let p := phaseP n k
      phaseWeight 1 s k *
        ‖inner ℂ (h k) (u 0) -
          inner ℂ (f k) (phaseContract n (phaseTensor (effective (adjoint A) χ) (e 0)))‖ ≤
        C * (‖e 0‖ * (phaseNorm s h + phaseNorm s (fun j => phaseP n j • f j)) +
          (p * normLp 2 μ e + normLp 2 μ (deriv e)) *
            normLp 2 μ (fun t => phaseNorm s (phaseE n v t)))

/-- NOTE §4. Small grazing-mode estimates in both directions. The coefficient order
depends on d,s; the constant also on m,ell,M. Used by PhaseTraceModes. -/
def PhaseSmallMode.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (v : LiftFunction d m), Diophantine n →
      LiftClass n v → LiftEquation A n v →
    ∀ k : PhaseMode d, k ≠ 0 → phaseP n k ≤ 1 / 4 →
      let f := phaseU n v 0
      let h := phaseSlice (traceFlux A n v)
      let p := phaseP n k
      let B := phaseNorm s h + phaseNorm s (fun j => phaseP n j • f j) +
        normLp 2 (volume.restrict (Ioi (0 : ℝ))) (fun t => phaseNorm s (phaseE n v t))
      phaseWeight 1 s k * ‖h k‖ ≤ C * p * (B + phaseWeight 1 s k * ‖f k‖) ∧
      phaseWeight 1 s k * ‖f k‖ ≤ C * (B + phaseWeight 1 s k * ‖h k‖ / p)

/-- NOTE §§3, 4. Modewise trace and normalized conormal controlled by input with
two derivatives of loss. The coefficient order depends on d,s; the constant also
on m,ell,M. Used by PhaseGradientL1 and PhaseLayerEstimates. -/
def PhaseTraceModes.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (g : PhaseInput d m) (v : LiftFunction d m),
      Diophantine n → PhaseSolves A n g v →
      ∀ k, phaseWeight 1 s k *
        (‖phaseU n v 0 k‖ + ‖phaseNormalizedFlux A n v k‖) ≤
          C * phaseInputNorm (s + 2) g

end BoundaryLayers
