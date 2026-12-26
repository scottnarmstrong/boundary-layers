/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Geometry
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Surface measure and coarea in an inward collar. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.1, used in §§3.2, 5.2 and 6.4. The graph area identity in the Hausdorff
normalization of `surface`. -/
def GraphSurfaceArea.Stmt : Prop :=
  ∀ {d : ℕ} (D : Set (Point d)) (p ν : Point d) (ρ : ℝ)
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (h : Point (d - 1) → ℝ),
    2 ≤ d → 0 < ρ → BoundaryGraph D p ν ρ E h →
    let γ := fun z => p + E z - h z • ν
    let U := Metric.ball (0 : Point (d - 1)) ρ
    Measure.map γ ((volume.restrict U).withDensity
      (fun z => ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ h z‖ ^ 2)))) =
      (domainSurface D).restrict (γ '' U)

/-- PROOF §1.1, used in §§3.2, 3.3, 5.2 and 6.4. The upper surface-ball bound holds
for arbitrary centers and radii. Its constant depends only on the reference domain and d. -/
def DomainSurfaceBall.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (p : Point d) (r : ℝ), 0 < r →
        domainSurface D (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ (d - 1))

/-- PROOF §1.1, used in §§2.1, 5.1–5.3 and 6.4. Coarea in the inward collar as a
measure identity. The common width and density bounds depend only on Ω and d. -/
def DomainCollar.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d →
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < c ∧ c ≤ C ∧
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      let S := frontier D ×ˢ Ioo (0 : ℝ) ρ
      let Φ := fun yt : Point d × ℝ => collarPoint n yt.1 yt.2
      ∃ J : Point d × ℝ → ℝ, Measurable J ∧
        (∀ yt ∈ S, c ≤ J yt ∧ J yt ≤ C) ∧
        InjOn Φ S ∧ Φ '' S = boundaryStrip D ρ ∧
        (∀ yt ∈ S, Metric.infEDist (Φ yt) (frontier D) = ENNReal.ofReal yt.2) ∧
        ∀ a : ℝ, 0 < a → a ≤ ρ →
          let μ := (domainSurface D).prod (volume.restrict (Ioo 0 a))
          AEMeasurable Φ μ ∧
          Measure.map Φ (μ.withDensity (fun yt => ENNReal.ofReal (J yt))) =
            volume.restrict (boundaryStrip D a)

/-- PROOF §§1.1 and 6.4. The volume of the strip is linear in its width on the
reference domain. The constant can use the total area of that domain. -/
def FixedCollarVolume.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0, ∀ a : ℝ, 0 < a →
    volume (boundaryStrip Ω.interior a) ≤ ENNReal.ofReal (C * a)

/-- PROOF §5.2. The volume of a strip in a ball is its width times the surface
scale. The constants depend on Ω and d, before the domain, center and radii. -/
def LocalCollarVolume.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ ρ > 0, ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (p : Point d) (a r : ℝ), 0 < a → a ≤ r → a ≤ ρ →
        volume (boundaryStrip D a ∩ Metric.ball p r) ≤
          ENNReal.ofReal (C * a * r ^ (d - 1))

/-- PROOF §§2.1 and 2.2. The cutoff vanishes in the inner strip and is one beyond
the outer strip. The constants depend only on Ω and d. -/
def CollarCutoff.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ ρ > 0, ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ ε : ℝ, 0 < ε → ε ≤ ρ →
        ∃ ζ : Point d → ℝ, SmoothNear (closure D) ζ ∧
          (∀ x ∈ closure D, 0 ≤ ζ x ∧ ζ x ≤ 1 ∧ ‖fderiv ℝ ζ x‖ ≤ C / ε) ∧
          EqOn ζ 0 (frontier D ∪ boundaryStrip D ε) ∧
          EqOn ζ 1 (D \ boundaryStrip D (2 * ε))

end BoundaryLayers
