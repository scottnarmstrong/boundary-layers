/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Cell.Rescale
public import BoundaryLayers.Defs.Cell.Solve
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Rescaling, divergence integration by parts and mean-zero pairings. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace BoundaryLayers

/-- PROOF §2, §4, §7 and §8. Chain rule and transport of derivative bounds.
The bound is uniform in the scale and phase. -/
def CellRescale.Stmt : Prop :=
  ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point d → E), ContDiff ℝ ∞ f → ∀ (ε : ℝ) (a : Point d), 0 < ε →
    let g := fun x => f (a + ε⁻¹ • x)
    ContDiff ℝ ∞ g ∧
      (∀ (w : List (Fin d)) x, cellDerivs w g x =
        (ε⁻¹ ^ w.length) • cellDerivs w f (a + ε⁻¹ • x)) ∧
      ∀ k B, CellJetBound k B f → ∀ w : List (Fin d), w.length ≤ k →
        ∀ x, ‖cellDerivs w g x‖ ≤ (ε⁻¹ ^ w.length) * B

/-- PROOF §2.1–2.2 and §5.1. The smooth compactly supported pairing with a
rescaled flux defect admits one integration by parts with its potential. -/
def CellRescaledDivPairing.Stmt : Prop :=
  ∀ (d m : ℕ) (b : Fin d → Field d m) (Φ : Fin d → Fin d → Field d m),
    (∀ j i, TorusSmooth (Φ j i)) → (∀ i, cellDiv (fun j => Φ j i) = b i) →
    ∀ (W : Fin d → Field d m), (∀ i, ContDiff ℝ ∞ (W i) ∧ HasCompactSupport (W i)) →
      ∀ (ε : ℝ) (a : Point d), 0 < ε →
      let f := fun x => ∑ i, inner ℝ (b i (a + ε⁻¹ • x)) (W i x)
      let g := fun x => ∑ j, ∑ i, inner ℝ (Φ j i (a + ε⁻¹ • x)) (derivCoord j (W i) x)
      Integrable f ∧ Integrable g ∧ (∫ x, f x) = -ε * ∫ x, g x

/-- SZ16 L749–754, PROOF §4.2 and §7. Contracting a divergence of a skew potential
with an outward normal gives a tangential derivative. The phase and point are arbitrary. -/
def CellTangentialFlux.Stmt : Prop :=
  ∀ (d m : ℕ) (b : Fin d → Field d m) (Φ : Fin d → Fin d → Field d m),
    (∀ j i, TorusSmooth (Φ j i) ∧ Φ j i = -(Φ i j)) →
    (∀ i, cellDiv (fun j => Φ j i) = b i) →
    ∀ (n a x : Point d) (ε : ℝ), 0 < ε →
      (∑ i, n i • b i (a + ε⁻¹ • x)) =
        (ε / 2) • ∑ i, ∑ j,
          fderiv ℝ (fun y => Φ j i (a + ε⁻¹ • y)) x (tangent n i j)

/-- PROOF §8.2. Approximation of a scalar integrable weak-gradient test by smooth
functions, in the volume `W^{1,1}` norm. -/
def CellWOneApproximation.Stmt : Prop :=
  ∀ (d : ℕ) (Ω : Domain d) (h : Point d → ℝ) (Dh : Fin d → Point d → ℝ),
    CellWOneTest Ω h Dh → ∀ δ > 0,
      ∃ v : Point d → ℝ, ContDiff ℝ ∞ v ∧
        Integrable v (bulk Ω) ∧ (∀ i, Integrable (derivCoord i v) (bulk Ω)) ∧
        (∫ x, |v x - h x| ∂bulk Ω) +
          (∑ i, ∫ x, |derivCoord i v x - Dh i x| ∂bulk Ω) < δ

/-- PROOF §8.2. A rescaled mean-zero periodic field paired against a scalar (W^{1,1})
test is (O(ε)). The constant depends only on `Ω,d` and a sup bound on the flux primitive.
There is no boundary value or boundary smoothness hypothesis on the test. -/
def CellOscillatingMean.Stmt : Prop :=
  ∀ (d m : ℕ) (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (f : Field d m) (Z : Fin d → Field d m) (M : ℝ),
      (∀ i, TorusSmooth (Z i) ∧ CellJetBound 0 M (Z i)) → cellDiv Z = f →
      ∀ (h : Point d → ℝ) (Dh : Fin d → Point d → ℝ), CellWOneTest Ω h Dh →
      ∀ (ε : ℝ) (a : Point d), 0 < ε →
        let g := fun x => h x • f (a + ε⁻¹ • x)
        Integrable g (bulk Ω) ∧
        ‖∫ x, g x ∂bulk Ω‖ ≤ C * ε * M *
          ((∫ x, |h x| ∂bulk Ω) + ∑ i, ∫ x, |Dh i x| ∂bulk Ω)

/-- AKMP L421–468, PROOF §6.4. A projected frequency bound controls the error in
averaging with a smooth compactly supported planar weight. The constant depends only
on `d,r`, and the estimate is uniform in the plane map, phase, scale and lower bound. -/
def TorusPlaneAveraging.Stmt : Prop :=
  ∀ (d r : ℕ), ∃ C > 0,
    ∀ (N : Point (d - 1) →L[ℝ] Point d) (κ ε : ℝ), 0 < κ → 0 < ε →
      (∀ z : Fin d → ℤ, z ≠ 0 →
        κ * ‖lattice z‖ ^ (-2 : ℝ) ≤ ‖N.adjoint (lattice z)‖) →
      ∀ (f : Point d → ℝ) (B : ℝ) (h : Point (d - 1) → ℝ) (a : Point d),
        TorusSmooth f → CellJetBound (2 * r + d + 2) B f →
        ContDiff ℝ ∞ h → HasCompactSupport h →
        let g := fun x => h x * (f (a + ε⁻¹ • N x) - average f)
        Integrable g ∧ Integrable (fun x => ‖iteratedFDeriv ℝ r h x‖) ∧
        |∫ x, g x| ≤ C * B * (ε / κ) ^ r * ∫ x, ‖iteratedFDeriv ℝ r h x‖

end BoundaryLayers
