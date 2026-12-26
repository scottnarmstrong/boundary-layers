/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Integration by parts on the true boundary. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.1, used in §§2.1–2.2, 5.1–5.2 and 8.2. Divergence theorem for a
smooth flux with compact support on unbounded members of the class. -/
def DomainDivergence.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n →
    ∀ G : FluxField d m, SmoothNear (closure D) G →
      (Bornology.IsBounded D ∨ HasCompactSupport G) →
      Integrable (fluxDiv G) (volume.restrict D) ∧
      Integrable (normalFlux n G) (domainSurface D) ∧
      (∫ x in D, fluxDiv G x) = ∫ x, normalFlux n G x ∂domainSurface D

/-- PROOF §1.1, used in §§1.2, 2.2, 3.1–3.3 and 6.1–6.2. Green's first identity
uses the outward conormal and the full tensor. One compact factor suffices on unbounded sets. -/
def DomainGreen.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n →
    ∀ (A : Coeff d m) (u v : Field d m), SmoothCoeffNear (closure D) A →
      SmoothNear (closure D) u → SmoothNear (closure D) v →
      (Bornology.IsBounded D ∨ HasCompactSupport u ∨ HasCompactSupport v) →
      Integrable (gradientPair A (gradVec u) (gradVec v)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (ellipticOp A u x) (v x)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (conormal A (n x) u x) (v x)) (domainSurface D) ∧
      (∫ x in D, gradientPair A (gradVec u) (gradVec v) x) =
        (∫ x in D, inner ℝ (ellipticOp A u x) (v x)) +
        ∫ x, inner ℝ (conormal A (n x) u x) (v x) ∂domainSurface D

/-- PROOF §1.1, used in §§3.3, 4.2, 6.2 and 8.1. The fields `Tᵢⱼ` generate
skew pairs on the surface with no zero-order term. -/
def TangentialGreen.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (i j : Fin d) (u v : Field d m),
    SmoothNear (boundary Ω) u → SmoothNear (boundary Ω) v →
    let f := fun x => inner ℝ (fderiv ℝ u x (tangent (Ω.normal x) i j)) (v x)
    let g := fun x => inner ℝ (u x) (fderiv ℝ v x (tangent (Ω.normal x) i j))
    Integrable f (surface Ω) ∧ Integrable g (surface Ω) ∧
      (∫ x, f x ∂surface Ω) = -(∫ x, g x ∂surface Ω)

/-- PROOF §1.1, used in §7 to identify classical and distributional tangential
gradients on the reference surface. -/
def SurfaceGreen.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (u : Point d → ℝ) (X : Point d → Point d),
    SmoothNear (boundary Ω) u → SmoothNear (boundary Ω) X →
    (∀ x ∈ boundary Ω, inner ℝ (X x) (Ω.normal x) = 0) →
    let f := fun x => u x * surfaceDiv Ω X x
    let g := fun x => fderiv ℝ u x (X x)
    Integrable f (surface Ω) ∧ Integrable g (surface Ω) ∧
      (∫ x, f x ∂surface Ω) = -(∫ x, g x ∂surface Ω)

end BoundaryLayers
