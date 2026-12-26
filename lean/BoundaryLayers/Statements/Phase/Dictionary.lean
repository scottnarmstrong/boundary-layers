/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Layer

/-! Conversion between smooth lifted profiles and weighted real-line spectra. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform

noncomputable section

namespace BoundaryLayers

/-- NOTE §3. A smooth periodic slice has a genuine weighted spectrum at every
integer order. At order zero Parseval gives its cell L² norm. Used by PhaseDepthSpectra,
PhaseWeightedEnergy and PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseSpectrumParseval.Stmt : Prop :=
  ∀ {d : ℕ} {ι : Type} [Fintype ι] (g : Point d → Vec ι), TorusSmooth g →
    MemLp g 2 (torus d) ∧ phaseNorm 0 (phaseSlice g) = normLp 2 (torus d) g ∧
    ∀ (eps : ℝ) (s : ℤ), 0 < eps →
      ∃ x : PhaseSeq d (PhaseVec ι), PhaseRep eps s (phaseSlice g) x ∧
        (eps = 1 → ‖x‖ = phaseNorm s (phaseSlice g))

/-- NOTE §3. Moving phase differentiation and flux divergence, including the bottom
and zero mean conormal. Used by PhaseRealAxis and PhaseWeightedEnergy. -/
def PhaseMovingCalculus.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n : Point d) (v : LiftFunction d m),
    SmoothCoefficients A → ‖n‖ = 1 → LiftClass n v → LiftEquation A n v →
    ∀ k : PhaseMode d,
      let U := fun t => phaseU n v t k
      let Q := fun t => phaseQ A n v t k
      let E := fun t => phaseE n v t k
      SmoothNear (Ici (0 : ℝ)) U ∧ SmoothNear (Ici (0 : ℝ)) Q ∧
      (∀ t ≥ 0, E t = Complex.I • phaseNormal (phaseFreq k) (U t) -
        phaseNormal n (deriv U t)) ∧
      (∀ t > 0, Complex.I • phaseContract (phaseFreq k) (Q t) =
        phaseContract n (deriv Q t)) ∧
      phaseContract n (Q 0) = phaseSlice (traceFlux A n v) k ∧
      (k = 0 → phaseSlice (traceFlux A n v) k = 0)

/-- NOTE §§3, 5. Genuine weighted Hilbert-valued moving spectra, zero at negative depths.
Qualitative L¹ membership at a fixed good normal follows from the tail energy estimate. Used by
PhaseRealAxis and PhaseGradientL1. -/
def PhaseDepthSpectra.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n : Point d) (v : LiftFunction d m),
    2 ≤ d → 0 < m → SmoothCoefficients A → (∃ ell > 0, Elliptic ell A) →
    Diophantine n → LiftClass n v → LiftEquation A n v →
    ∀ (eps : ℝ) (s : ℤ), 0 < eps →
      ∃ E Q : ℝ → PhaseSeq d (PhaseGrad d m),
        Integrable E ∧ Integrable Q ∧ MemLp E 2 volume ∧ MemLp Q 2 volume ∧
        (∀ t > 0, PhaseRep eps s (phaseE n v t) (E t) ∧
          PhaseRep eps s (phaseQ A n v t) (Q t)) ∧
        (∀ t ≤ 0, E t = 0 ∧ Q t = 0)

/-- NOTE §5. Transform of the actual zero-extended weighted gradient satisfies
the projected equations; coordinate Fourier integrals commute with the weights.
Used by PhaseGradientL1. -/
def PhaseRealAxis.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n : Point d) (v : LiftFunction d m),
    SmoothCoefficients A → Diophantine n → LiftClass n v → LiftEquation A n v →
    ∀ (eps : ℝ) (s : ℤ), 0 < eps →
    ∀ L, PhaseKernelRep A eps s L →
    ∀ (E Q : ℝ → PhaseSeq d (PhaseGrad d m)), Integrable E → Integrable Q →
      (∀ t > 0, PhaseRep eps s (phaseE n v t) (E t) ∧
        PhaseRep eps s (phaseQ A n v t) (Q t)) →
      (∀ t ≤ 0, E t = 0 ∧ Q t = 0) →
      PhaseAxisEq n L (fun k => phaseWeight eps s k • phaseU n v 0 k)
        (fun k => phaseWeight eps s k • phaseNormalizedFlux A n v k) (𝓕 E) ∧
      ∀ k τ, (𝓕 E) τ k = phaseWeight eps s k •
          (𝓕 (fun t => if 0 < t then phaseE n v t k else 0)) τ ∧
        (L ((𝓕 E) τ)) k = phaseWeight eps s k •
          (𝓕 (fun t => if 0 < t then phaseQ A n v t k else 0)) τ

/-- NOTE §§3, 4. The tangential symbols of the prescribed divergence datum and
the trace derivatives. Used by PhaseWeightedEnergy, PhaseTraceModes,
PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseTangentFourier.Stmt : Prop :=
  ∀ {d m : ℕ} (n : Point d) (v : LiftFunction d m)
    (w : Fin d → Fin d → Field d m),
    LiftClass n v → (∀ i j, TorusSmooth (w i j)) →
    ∀ k,
      phaseSlice (liftTangentDatum n w) k =
        ∑ i, ∑ j, cellSymbol k (tangent n i j) • phaseSlice (w i j) k ∧
      ∀ a : NeumannIndex d m, phaseSlice (traceTangents n v) k a =
        cellSymbol k (tangent n a.1 a.2.1) * phaseU n v 0 k a.2.2

/-- NOTE §§4, 6. Smoothness of the true face outputs. Used by PhaseDirichletPair and
PhaseNeumannPair. -/
def PhaseFaceJet.Stmt : Prop :=
  ∀ {d m : ℕ} (A : Coeff d m) (n : Point d) (v : LiftFunction d m),
    SmoothCoefficients A → LiftClass n v →
    TorusSmooth (traceFlux A n v) ∧ TorusSmooth (traceTangents n v)

/-- NOTE §§3–6. Lattice weights at scale eps and scale one are equivalent, and a
sufficient inverse lattice power is summable. Used by PhaseWeightedEnergy,
PhaseGradientL1 and PhaseLayerEstimates. -/
def PhaseWeightFacts.Stmt : Prop :=
  ∀ d : ℕ, ∃ b : ℕ, Summable (fun k : PhaseMode d => phaseWeight 1 (-(b : ℤ)) k) ∧
    ∀ s : ℤ, ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
      ∃ C ≥ 1, ∀ k : PhaseMode d,
        0 < phaseWeight eps s k ∧
        phaseWeight eps s k ≤ C * phaseWeight 1 s k ∧
        phaseWeight 1 s k ≤ C * phaseWeight eps s k

/-- NOTE §4. Weighted Fourier pairing against a smooth modulation of a single
character. The order depends on d,s and the constant also on the coefficient jet.
Used by PhaseProbeError. -/
def PhaseModulatedPair.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), ∃ r : ℕ, ∃ C > 0,
    ∀ (a : Point d → ℂ) (u : Point d → ℝ) (B : ℝ),
      TorusSmooth a → CellJetBound r B a → TorusSmooth u →
    ∀ k, phaseWeight 1 s k * ‖average (fun y => (u y : ℂ) * a y * cellCharacter k y)‖ ≤
      C * B * phaseNorm s (cellCoeff (fun y => (u y : ℂ)))

/-- NOTE §6. Fourier Sobolev duality (including one derivative on either factor).
The constant depends on d,s and the component count. Used by PhaseCrossPair and
PhaseNeumannPair. -/
def PhaseSlicePair.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ) {ι : Type} [Fintype ι], ∃ C > 0,
    ∀ (f g : Point d → Vec ι), TorusSmooth f → TorusSmooth g →
      |phasePair f g| ≤ phaseNorm s (phaseSlice f) * phaseNorm (-s) (phaseSlice g) ∧
      ∀ a : Point d, |phasePair f (fun x => fderiv ℝ g x a)| ≤
        C * ‖a‖ * phaseNorm (s + 1) (phaseSlice f) * phaseNorm (-s) (phaseSlice g)

/-- NOTE §§5, 6. A coefficient multiplier is bounded at signed Sobolev orders.
The coefficient order depends on d,s; constants also on m,M. Used by PhaseCrossPair
and PhaseFaceEnergy. -/
def PhaseMultiplier.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), ∃ r : ℕ, ∀ (m : ℕ) (M : ℝ), 0 ≤ M → ∃ C > 0,
    ∀ (A : Coeff d m), SmoothCoefficients A → CoefficientBound r M A →
    ∀ (e : Point d → Vec (Fin d × Fin m)), TorusSmooth e →
      phaseNorm s (phaseSlice (actOnGradient A e)) ≤ C * phaseNorm s (phaseSlice e)

/-- NOTE §6. Jet bounds control the signed Fourier norms of smooth data, and
smaller orders have smaller norms. The sufficient order depends on d,s, and the
constant also on the component count. Used by PhaseDirichletPair and PhaseNeumannPair. -/
def PhaseInputSizes.Stmt : Prop :=
  ∀ (d : ℕ) (s : ℤ), ∃ r : ℕ, ∀ {ι : Type} [Fintype ι], ∃ C > 0,
    ∀ (f : Point d → Vec ι), TorusSmooth f →
      (∀ B, CellJetBound r B f → phaseNorm s (phaseSlice f) ≤ C * B) ∧
      ∀ s' ≤ s, phaseNorm s' (phaseSlice f) ≤ phaseNorm s (phaseSlice f)

end BoundaryLayers
