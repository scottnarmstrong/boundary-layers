/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.BoundaryNorms

/-! Classical, transposition and weak boundary value problems. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ} {ι : Type*}

/-- Classical homogeneous Dirichlet solution, smooth on a neighborhood of the closed domain, with the prescribed
trace. AKMP, (1.1); SZ16, (1.10). -/
def ClassicalDirichlet (Ω : Domain d) (A : Coeff d m) (g u : Field d m) : Prop :=
  SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp A u) 0 Ω.interior ∧
  EqOn u g (boundary Ω)

/-- Bounded Dirichlet solution of the constant-coefficient problem by transposition. Against smooth adjoint tests
vanishing on the boundary, the volume integral equals minus the pairing of the datum with the outward adjoint
conormal. AKMP, (1.7). -/
def BoundedDirichlet (Ω : Domain d) (H : Tensor d m) (g u : Field d m) : Prop :=
  MemLp g ⊤ (surface Ω) ∧ MemLp u ⊤ (bulk Ω) ∧
  ∀ φ : Field d m, SmoothNear (closure Ω.interior) φ → EqOn φ 0 (boundary Ω) →
    Integrable (fun x => inner ℝ (u x) (ellipticOp (adjoint (fun _ => H)) φ x)) (bulk Ω) ∧
    Integrable (fun x => inner ℝ (g x)
      (conormal (adjoint (fun _ => H)) (Ω.normal x) φ x)) (surface Ω) ∧
    (∫ x, inner ℝ (u x) (ellipticOp (adjoint (fun _ => H)) φ x) ∂bulk Ω) =
      -(∫ x, inner ℝ (g x) (conormal (adjoint (fun _ => H)) (Ω.normal x) φ x) ∂surface Ω)

/-- Classical Neumann solution with volume source F, outward conormal g, smoothness near the closed domain and zero
volume mean. SZ16, (1.1) and (9.1). -/
def ClassicalNeumann (Ω : Domain d) (A : Coeff d m) (F g u : Field d m) : Prop :=
  SmoothNear (closure Ω.interior) u ∧ EqOn (ellipticOp A u) F Ω.interior ∧
  (∀ x ∈ boundary Ω, conormal A (Ω.normal x) u x = g x) ∧
  Integrable u (bulk Ω) ∧ ∫ x, u x ∂bulk Ω = 0

/-- An L² field with L² weak coordinate derivatives, characterized by integration by parts against smooth compactly
supported interior tests. SZ16, Section 1. -/
def HasWeakGradient (Ω : Domain d) (u : Field d m) (D : Fin d → Field d m) : Prop :=
  MemLp u 2 (bulk Ω) ∧ (∀ i, MemLp (D i) 2 (bulk Ω)) ∧
  ∀ i (φ : Field d m), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ → tsupport φ ⊆ Ω.interior →
    Integrable (fun x => inner ℝ (u x) (derivCoord i φ x)) (bulk Ω) ∧
    Integrable (fun x => inner ℝ (D i x) (φ x)) (bulk Ω) ∧
    (∫ x, inner ℝ (u x) (derivCoord i φ x) ∂bulk Ω) =
      -(∫ x, inner ℝ (D i x) (φ x) ∂bulk Ω)

/-- Pair the flux formed from a weak gradient D with a test gradient, contracting derivative index j with H_ij.
SZ16, Section 1. -/
def weakFluxPairing (H : Tensor d m) (D : Fin d → Field d m) (φ : Field d m)
    (x : Point d) : ℝ :=
  ∑ i, ∑ j, ∑ α, ∑ β, H i j α β * D j x β * derivCoord i φ x α

/-- A zero-volume-mean variational H¹ Neumann solution with L² source F. The flux tested against gradients equals
the volume source pairing plus the boundary functional b. SZ16, (1.6) and (9.3). -/
def WeakNeumann (Ω : Domain d) (H : Tensor d m) (F : Field d m)
    (b : Field d m → ℝ) (u : Field d m) : Prop :=
  MemLp F 2 (bulk Ω) ∧ Integrable u (bulk Ω) ∧ (∫ x, u x ∂bulk Ω) = 0 ∧
  ∃ D, HasWeakGradient Ω u D ∧
    ∀ φ : Field d m, SmoothNear (closure Ω.interior) φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (bulk Ω) ∧
      Integrable (fun x => weakFluxPairing H D φ x) (bulk Ω) ∧
      (∫ x, weakFluxPairing H D φ x ∂bulk Ω) =
        (∫ x, inner ℝ (F x) (φ x) ∂bulk Ω) + b φ

/-- Sum of tangential derivatives of array components g_ij along n_i e_j − n_j e_i. For oscillating data the
derivative acts on the whole diagonal datum. SZ16, (1.1). -/
def TangentialDatum (Ω : Domain d) (g : Point d → Vec (NeumannIndex d m))
    (x : Point d) : Value m :=
  vec fun α => ∑ i, ∑ j, (fderiv ℝ g x (tangent (Ω.normal x) i j)) (i, j, α)

/-- The boundary functional for zero-order load g0 and the tangential derivative of an array g, integrated by parts
onto the smooth test. SZ16, (1.6) and Section 6. -/
def neumannBoundary (Ω : Domain d) (g0 : Field d m)
    (g : Point d → Vec (NeumannIndex d m)) (φ : Field d m) : ℝ :=
  (∫ x, inner ℝ (g0 x) (φ x) ∂surface Ω) -
    ∫ x, ∑ i, ∑ j, ∑ α, g x (i, j, α) *
      (fderiv ℝ φ x (tangent (Ω.normal x) i j)) α ∂surface Ω

end BoundaryLayers
