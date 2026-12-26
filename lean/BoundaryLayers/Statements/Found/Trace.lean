/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Found.Problems

/-! Smooth traces, strips, and the extension used in the expansion. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §1.1, used in §§1.2 and 5.3. Multiplicative trace for smooth fields.
The constant depends on Ω and d. -/
def DomainTrace.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (v : Point d → F),
      SmoothNear (closure Ω.interior) v →
      MemLp v 2 (bulk Ω) ∧ MemLp (fun x => fderiv ℝ v x) 2 (bulk Ω) ∧
      MemLp v 2 (surface Ω) ∧
      normLp 2 (surface Ω) v ^ 2 ≤ C *
        (normLp 2 (bulk Ω) v * normLp 2 (bulk Ω) (fun x => fderiv ℝ v x) +
          normLp 2 (bulk Ω) v ^ 2)

/-- PROOF §1.1, used in §§3.3, 4.2 and 6.3. Local multiplicative trace at a true
face. The constant depends on Ω and d, before the member of the class and the radius. -/
def CapTrace.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
    ∀ p ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (v : Point d → F),
      SmoothNear (closure (D ∩ Metric.ball p r)) v →
      let μ := volume.restrict (D ∩ Metric.ball p r)
      let σ := (domainSurface D).restrict (Metric.ball p (r / 2))
      MemLp v 2 μ ∧ MemLp (fun x => fderiv ℝ v x) 2 μ ∧ MemLp v 2 σ ∧
      normLp 2 σ v ^ 2 ≤ C *
        (normLp 2 μ v * normLp 2 μ (fun x => fderiv ℝ v x) +
          r⁻¹ * normLp 2 μ v ^ 2)

/-- PROOF §§1.1 and 2.1. Strip mass of a finite-H¹ smooth field. The constant depends
on Ω and d, before dilation, center, normal, offset and strip width. -/
def DomainStripL2.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (v : Point d → F),
      SmoothNear (closure D) v → MemLp v 2 (volume.restrict D) →
      MemLp (fun x => fderiv ℝ v x) 2 (volume.restrict D) →
      ∀ a : ℝ, 0 < a →
        LpBound 2 (volume.restrict (boundaryStrip D a)) v
          (C * Real.sqrt a * (normLp 2 (volume.restrict D) v +
            normLp 2 (volume.restrict D) (fun x => fderiv ℝ v x)))

/-- PROOF §§1.1 and 6.4. The squared maximal normal-ray value on a fixed short collar
is integrable and bounded by the squared H¹ norm. The constants depend on Ω and d. -/
def CollarRayTrace.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ ρ > 0, ∃ C > 0,
    ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (v : Point d → F), SmoothNear (closure Ω.interior) v →
      let R := fun y => sSup ((fun t => ‖v (collarPoint Ω.normal y t)‖ ^ 2) '' Icc 0 ρ)
      MemLp v 2 (bulk Ω) ∧ MemLp (fun x => fderiv ℝ v x) 2 (bulk Ω) ∧
      Integrable R (surface Ω) ∧ (∫ y, R y ∂surface Ω) ≤
        C * (normLp 2 (bulk Ω) v ^ 2 +
          normLp 2 (bulk Ω) (fun x => fderiv ℝ v x) ^ 2)

/-- PROOF §§5 and 5.2. Extend the smooth fields that enter the argument to weak H¹
on full space. The constant depends on Ω and d. -/
def SmoothH1Extend.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ C > 0,
    ∀ {m : ℕ} (v : Field d m), SmoothNear (closure Ω.interior) v →
      MemLp v 2 (bulk Ω) ∧ MemLp (gradVec v) 2 (bulk Ω) ∧
      ∃ (V : Field d m) (W : FluxField d m),
        HasWeakGradientOn univ V W ∧ EqOn V v Ω.interior ∧
        W =ᵐ[bulk Ω] gradVec v ∧
        normLp 2 volume V + normLp 2 volume W ≤
          C * (normLp 2 (bulk Ω) v + normLp 2 (bulk Ω) (gradVec v))

end BoundaryLayers
