/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Bdry.Potential
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Mollification and the first-order expansion on the fixed domain. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- PROOF §5. A fixed smooth unit-mass bump, dilated after normalization. -/
def bdryMollifier (d : ℕ) (ε : ℝ) (x : Point d) : ℝ :=
  let b : ContDiffBump (0 : Point d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  (ε⁻¹ ^ d) * b.normed volume (ε⁻¹ • x)

/-- PROOF §5. Bochner convolution of an extension with the rescaled mollifier. -/
def bdryMollify (ε : ℝ) (V : Field d m) (x : Point d) : Value m :=
  ∫ y, bdryMollifier d ε (x - y) • V y

/-- PROOF §§5.1–5.3. The smooth regularized gradient and the three estimates used.
Here M already contains the norm of the source. -/
def BdrySmoothingBounds (Ω : Domain d) (ε M : ℝ) (u₀ : Field d m)
    (f : FluxField d m) : Prop :=
  ContDiff ℝ ∞ f ∧ LpBound 2 (bulk Ω) (f - gradVec u₀) (ε * M) ∧
  LpBound 2 volume f M ∧ LpBound 2 volume (fderiv ℝ f) M ∧
  LpBound 2 volume (iteratedFDeriv ℝ 2 f) (ε⁻¹ * M)

/-- PROOF §5. Corrector column minus the affine input. -/
def bdryShift (U : Corrector d m) (k : Fin d) (β : Fin m) : Field d m :=
  U k β - affine k β

/-- PROOF §5. Contract a table of columns against a stacked spatial/system gradient. -/
def bdryApply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : Fin d → Fin m → Point d → E) (f : FluxField d m) (x : Point d) : E :=
  ∑ k, ∑ β, f x (k, β) • U k β x

/-- PROOF §§5.1–5.3. The remainder in the expansion by the domain correctors. -/
def bdryExpansion (u u₀ : Field d m) (U : Corrector d m) (f : FluxField d m) :
    Field d m :=
  fun x => u x - u₀ x - bdryApply (bdryShift U) f x

/-- PROOF §5.3. The part of the weak residual that supplies the natural boundary
flux and can be differentiated without differentiating the flux defect. -/
def bdryResidual (A : Coeff d m) (H : Tensor d m) (ε : ℝ) (U : Corrector d m)
    (u₀ : Field d m) (f : FluxField d m) : FluxField d m :=
  let Aε := oscillating A ε
  let Kdf : FluxField d m := fun x => vec fun (i, α) =>
    ∑ k, ∑ β, derivCoord i f x (k, β) * (bdryShift U k β x) α
  actOnGradient (fun x => H - Aε x) (gradVec u₀ - f) - actOnGradient Aε Kdf

/-- PROOF §5.3. The strong volume source from the divergence-free flux columns. -/
def bdryResidualSource (A : Coeff d m) (H : Tensor d m) (ε : ℝ) (U : Corrector d m)
    (f : FluxField d m) : Field d m :=
  fun x => ∑ k, ∑ β, ∑ i,
    derivCoord i f x (k, β) • fluxRow (bdryFluxDefect A H U ε k β) i x

/-- PROOF §§4–6. The smooth problems and corrector used in an expansion at positive scale. -/
def BdryExpansionProblem (Ω : Domain d) (bc : BoundaryCondition)
    (A : Coeff d m) (H : Tensor d m) (χ U : Corrector d m)
    (ε : ℝ) (F u u₀ : Field d m) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ SmoothNear (closure Ω.interior) F ∧
    BdryTestSolution Ω bc (oscillating A ε) F u ∧
    BdryTestSolution Ω bc (fun _ => H) F u₀ ∧ IsBdryCorrector Ω bc A H χ ε U

end BoundaryLayers
