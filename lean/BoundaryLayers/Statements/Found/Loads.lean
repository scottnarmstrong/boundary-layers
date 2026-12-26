/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Bounded volume and boundary functionals on gradient tests. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §§1.2, 2.1–2.2, 3.1 and 3.3. A cap-supported scalar source and a
finite-energy flux source define a bounded energy load. The constant uses d. -/
def LocalizedVolumeLoad.Stmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∃ C > 0,
    ∀ {m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n → ∀ (bc : BoundaryCondition) (p : Point d) (r : ℝ),
      p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) → 0 < r →
      ∀ (f : Field d m) (G : FluxField d m),
        SmoothNear (closure D) f → EqOn f 0 (D \ Metric.ball p r) →
        (bc = .conormal → (∫ x in D, f x) = 0) → MemLp G 2 (volume.restrict D) →
        Integrable f (volume.restrict D) ∧ MemLp f 2 (volume.restrict D) ∧
        BoundedEnergyLoad bc D (volumeLoad D f G)
          (C * r * normLp 2 (volume.restrict D) f + normLp 2 (volume.restrict D) G)

/-- PROOF §§2.1–2.2 and 3.1–3.3. Test a volume-load solution against another energy
representative. The flux and scalar terms are integrable even in dimension two. -/
def EnergyTestVolume.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
    2 ≤ d → InDomainClass Ω D n →
    ∀ (bc : BoundaryCondition) (p : Point d) (r M : ℝ) (A : Coeff d m),
      p ∈ closure D → (bc = .dirichlet → p ∈ frontier D) → 0 < r →
      SmoothCoeffNear (closure D) A → ScaledCoeffBound 0 1 D M A →
      ∀ (f v : Field d m) (G W V : FluxField d m),
        SmoothNear (closure D) f → EqOn f 0 (D \ Metric.ball p r) →
        (bc = .conormal → (∫ x in D, f x) = 0) → MemLp G 2 (volume.restrict D) →
        EnergyEquation bc D A (volumeLoad D f G) W →
        EnergyGradient bc D V → LocalEnergyRepresentative bc D v V →
        Integrable (gradientPair A W V) (volume.restrict D) ∧
        Integrable (fun x => inner ℝ (f x) (v x)) (volume.restrict D) ∧
        Integrable (fun x => inner ℝ (G x) (V x)) (volume.restrict D) ∧
        (∫ x in D, gradientPair A W V x) =
          (∫ x in D, inner ℝ (f x) (v x)) + ∫ x in D, inner ℝ (G x) (V x)

/-- PROOF §§3.3, 4.2 and 6.3. Represent a compatible cap-supported L² scalar load
by a flux supported in the cap. The L² constant depends on d. -/
def CapFluxRepresentation.Stmt : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∃ C > 0,
    ∀ {m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d),
      InDomainClass Ω D n → ∀ p ∈ closure D, ∀ r : ℝ, 0 < r →
      ∀ f : Field d m, MemLp f 2 (volume.restrict D) →
      f =ᵐ[volume.restrict (D \ Metric.ball p r)] 0 →
      (∫ x in D, f x) = 0 →
      ∃ G : FluxField d m, EqOn G 0 (D \ Metric.ball p r) ∧
        Integrable f (volume.restrict D) ∧ LpBound 2 (volume.restrict D) G
          (C * r * normLp 2 (volume.restrict D) f) ∧
        ∀ φ : Field d m, EnergyTest .conormal D φ →
          Integrable (fun x => inner ℝ (f x) (φ x)) (volume.restrict D) ∧
          Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (volume.restrict D) ∧
          (∫ x in D, inner ℝ (f x) (φ x)) = ∫ x in D, inner ℝ (G x) (gradVec φ x)

end BoundaryLayers
