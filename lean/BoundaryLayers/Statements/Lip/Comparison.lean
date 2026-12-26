/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Local

/-! Dilation and the constant-coefficient comparison of PROOF §2.2. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§2.2–2.3. Dilation of a classical patch about the origin,
with gradient transformation and the L² volume factor. No constant is used. -/
def LipDilation.Stmt : Prop :=
  ∀ {d m : ℕ} (D : Set (Point d)) (n : Point d → Point d) (p : Point d)
    (bc : BoundaryCondition) (A : Coeff d m) (u : Field d m) (f : Value m) (r s : ℝ),
    IsOpen D → 0 < r → 0 < s →
    let T := fun x : Point d => s • x
    let p' := s⁻¹ • p
    let D' := T ⁻¹' D
    let n' := n ∘ T
    let A' := A ∘ T
    let u' := u ∘ T
    SmoothCoeffNear (closure (lipCap D p r)) A →
    (ConstantPatch bc D n p r A f u ↔
      (ConstantPatch bc D' n' p' (r / s) A' (s ^ 2 • f) u' ∧
        (∀ x ∈ closure (lipCap D' p' (r / s)), gradVec u' x = s • gradVec u (T x)) ∧
        normLp 2 (volume.restrict (lipCap D p r)) u =
          s ^ ((d : ℝ) / 2) * normLp 2 (volume.restrict (lipCap D' p' (r / s))) u'))

/-- PROOF §2.2, used by §2.3. Comparison on the quarter cap with a constant
source on both equations. The constant depends on Ω, d, m, ell and the order-(2d+6) bound.
The shared cell package identifies the effective tensor, including for the adjoint. -/
def LipOneStep.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (χ χstar : Corrector d m) (H : Tensor d m), HasCells A χ χstar H →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (bc : BoundaryCondition) (p : Point d) (r ε : ℝ) (f : Value m) (u : Field d m),
        LipRadius D r → LipCenter bc D p r → 0 < ε → ε ≤ r / 2 →
        ConstantPatch bc D n p r (oscillating A ε) f u →
        ∀ c : Value m, (bc = .dirichlet → c = 0) →
          ∃ v : Field d m, ConstantPatch bc D n p (r / 4) (fun _ => H) f v ∧
            let μ := volume.restrict (lipCap D p r)
            MemLp (fun x => u x - c) 2 μ ∧
            LpBound 2 (volume.restrict (lipCap D p (r / 4))) (u - v)
              (C * Real.sqrt (ε / r) *
                (normLp 2 μ (fun x => u x - c) + r ^ (2 + (d : ℝ) / 2) * ‖f‖))

end BoundaryLayers
