/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems
public import BoundaryLayers.Defs.Main.HigherOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Corrector columns and zero-data test problems on the fixed domain. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §§4–6. The logarithmic loss at microscopic scale. -/
def bdryLog (ε : ℝ) : ℝ := Real.log (2 + ε⁻¹)

/-- PROOF §§4–5. Distance to the true boundary of the fixed domain. -/
def bdryDepth (Ω : Domain d) (x : Point d) : ℝ := Metric.infDist x (boundary Ω)

/-- PROOF §§4.1–4.2 and 6.3. The affine-plus-periodic field at physical scale. -/
def affineCell (χ : Corrector d m) (ε : ℝ) (k : Fin d) (β : Fin m) : Field d m :=
  fun x => affine k β x + ε • χ k β (ε⁻¹ • x)

/-- PROOF §§4.1–4.2. The curved corrector remainder, after the affine and periodic terms. -/
def bdryRemainder (χ U : Corrector d m) (ε : ℝ) (k : Fin d) (β : Fin m) : Field d m :=
  fun x => U k β x - affineCell χ ε k β x

/-- PROOF §§4.1–4.2. The constant homogenized flux of one affine input. -/
def affineFlux (H : Tensor d m) (k : Fin d) (β : Fin m) : FluxField d m :=
  fun _ => vec fun (i, α) => H i k α β

/-- PROOF §§4–6. On the Neumann branch normalize the remainder by its volume mean. -/
def IsBdryCorrector (Ω : Domain d) (bc : BoundaryCondition) (A : Coeff d m)
    (H : Tensor d m) (χ : Corrector d m) (ε : ℝ) (U : Corrector d m) : Prop :=
  ∀ k β, SmoothNear (closure Ω.interior) (U k β) ∧
    EqOn (ellipticOp (oscillating A ε) (U k β)) 0 Ω.interior ∧
    HasBoundaryCondition bc (boundary Ω) Ω.normal (oscillating A ε) (U k β)
      (match bc with
       | .dirichlet => affine k β
       | .conormal => normalFlux Ω.normal (affineFlux H k β)) ∧
    (bc = .conormal → Integrable (bdryRemainder χ U ε k β) (bulk Ω) ∧
      (∫ x, bdryRemainder χ U ε k β x ∂bulk Ω) = 0)

/-- PROOF §§5–6. Classical homogeneous boundary problem with source F.
The conormal case uses the same mean convention as ClassicalNeumann. -/
def BdryTestSolution (Ω : Domain d) (bc : BoundaryCondition) (A : Coeff d m)
    (F u : Field d m) : Prop :=
  SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp A u) F Ω.interior ∧
    HasBoundaryCondition bc (boundary Ω) Ω.normal A u 0 ∧
    (bc = .conormal → Integrable u (bulk Ω) ∧ (∫ x, u x ∂bulk Ω) = 0)

end BoundaryLayers
