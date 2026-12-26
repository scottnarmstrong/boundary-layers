/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer

/-! Polynomially weighted phase multiplication and energy. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace BoundaryLayers

/-- NOTE §3. The unscaled coefficient kernel and its weighted conjugation.
The order depends only on d and s, and the constants also on m,ell,M.
Used by PhaseWeightedEnergy and PhaseGradientL1. -/
def PhaseWeightedOperator.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ), 0 < ell → 0 ≤ M →
    ∃ K > 0, ∃ eps₀ > 0, eps₀ ≤ 1 ∧
    ∀ (A : Coeff d m), Elliptic ell A → SmoothCoefficients A → CoefficientBound r M A →
    ∀ eps : ℝ, 0 < eps → eps ≤ eps₀ →
      ∃ L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m),
        PhaseAccretive (ell / 2) K L ∧ PhaseKernelRep A eps s L

/-- NOTE §3. The weighted kernel acts on every smooth periodic gradient slice.
Used by PhaseWeightedEnergy and PhaseRealAxis. -/
def PhaseKernelAction.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (eps : ℝ) (s : ℤ), SmoothCoefficients A → 0 < eps →
    ∀ L, PhaseKernelRep A eps s L →
    ∀ (e : Point d → Vec (Fin d × Fin m)), TorusSmooth e →
    ∀ x : PhaseSeq d (PhaseGrad d m), PhaseRep eps s (phaseSlice e) x →
      PhaseRep eps s (phaseSlice (actOnGradient A e)) (L x)

/-- NOTE §3. Finite projected energy controls the weighted trace and the weighted
conormal. The constant depends only on d,m,s,M. Used by PhaseSmallMode and PhaseTraceModes. -/
def PhaseFaceEnergy.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), ∃ r : ℕ, ∀ (m : ℕ) (M : ℝ), 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → CoefficientBound r M A →
    ∀ (n : Point d) (v : LiftFunction d m), Diophantine n →
      LiftClass n v → LiftEquation A n v →
      let f := phaseU n v 0
      let h := phaseSlice (traceFlux A n v)
      let pf := fun k => phaseP n k • f k
      phaseNorm s h + phaseNorm s pf ≤
        C * normLp 2 (volume.restrict (Ioi (0 : ℝ)))
          (fun t => phaseNorm (s + 1) (phaseE n v t))

/-- NOTE §3. Modal Green identity for a moving test with finite projected energy.
The zero mode uses zero normal flux. Used by PhaseEnergyCore. -/
def PhaseModalGreen.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n : Point d) (v : LiftFunction d m),
    SmoothCoefficients A → Diophantine n → LiftClass n v → LiftEquation A n v →
    ∀ (k : PhaseMode d) (w : ℝ → PhaseVec (Fin m)),
      SmoothNear (Ici (0 : ℝ)) w →
      (k ≠ 0 → MemLp w 2 (volume.restrict (Ioi (0 : ℝ)))) →
      let D := fun t => Complex.I • phaseNormal (phaseFreq k) (w t) -
        phaseNormal n (deriv w t)
      MemLp D 2 (volume.restrict (Ioi (0 : ℝ))) →
      Integrable (fun t => inner ℂ (phaseQ A n v t k) (D t))
        (volume.restrict (Ioi (0 : ℝ))) ∧
      (∫ t in Ioi (0 : ℝ), inner ℂ (phaseQ A n v t k) (D t)) =
        inner ℂ (phaseSlice (traceFlux A n v) k) (w 0)

/-- NOTE §3. Weighted energy in terms of either fractional boundary energy norm.
The order depends only on d,s; the constant also on m,ell,M.
Used by PhaseWeightedEnergy. -/
def PhaseEnergyCore.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (v : LiftFunction d m), Diophantine n →
      LiftClass n v → LiftEquation A n v →
      let D := fun t => phaseNorm s (phaseE n v t)
      let f := phaseU n v 0
      let h := phaseSlice (traceFlux A n v)
      LpBound 2 (volume.restrict (Ioi (0 : ℝ))) D (C * phaseTraceEnergy n s f) ∧
      LpBound 2 (volume.restrict (Ioi (0 : ℝ))) D (C * phaseFluxEnergy n s h)

/-- NOTE §3. Weighted energy with one derivative of input loss, including negative
integer orders. The coefficient order depends on d,s; the constant also on m,ell,M.
Used by PhaseTraceModes and PhaseGradientL1. -/
def PhaseWeightedEnergy.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), 2 ≤ d → ∃ r : ℕ, ∀ (m : ℕ) (ell M : ℝ),
    0 < m → 0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → Elliptic ell A → CoefficientBound r M A →
    ∀ (n : Point d) (g : PhaseInput d m) (v : LiftFunction d m),
      Diophantine n → PhaseSolves A n g v →
      LpBound 2 (volume.restrict (Ioi (0 : ℝ)))
        (fun t => phaseNorm s (phaseE n v t)) (C * phaseInputNorm (s + 1) g)

end BoundaryLayers
