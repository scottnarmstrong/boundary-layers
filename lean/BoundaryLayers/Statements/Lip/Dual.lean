/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Lip.Energy
public import BoundaryLayers.Defs.Lip.Local

/-! Off-support adjoint estimates of PROOF §§3.1 and 3.3. -/

@[expose] public section

open MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers

/-- PROOF §3.3, used for both localized Neumann adjoints. An energy gradient has
a smooth representative off the source, with the constant volume source and zero
conormal there. No quantitative constant is used. -/
def LipOffRepresentative.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (D : Set (Point d)) (n : Point d → Point d)
    (p : Point d) (a ell : ℝ) (A : Coeff d m) (F : Field d m) (G W : FluxField d m)
    (f : Value m), 2 ≤ d → InDomainClass Ω D n → 0 < a → Elliptic ell A →
    SmoothCoeffNear (closure D) A →
    EqOn F (fun _ => f) (D \ Metric.ball p a) → EqOn G 0 (D \ Metric.ball p a) →
    (∀ φ : Field d m, EnergyTest .conormal D φ →
      Integrable (fun x => inner ℝ (F x) (φ x)) (volume.restrict D) ∧
      Integrable (fun x => inner ℝ (G x) (gradVec φ x)) (volume.restrict D)) →
    EnergyEquation .conormal D A (volumeLoad D F G) W →
    ∃ u : Field d m, LipOffEnergy .conormal D p a A (volumeLoad D F G) u W ∧
      EqOn (ellipticOp A u) (fun _ => f) (D \ Metric.closedBall p a) ∧
      HasBoundaryCondition .conormal (frontier D \ Metric.closedBall p a) n A u 0

/-- PROOF §3.3, used in §§3.3, 4.2, 6.3 and 7.2. An L² weak flux source may
reach the physical face. Constants depend on Ω, d, m, ell and the order-(2d+6) bound.
The gradient bound includes interior and physical boundary targets. -/
def LipDipoleGradient.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      ∀ (p : Point d) (a ε : ℝ) (G : FluxField d m),
        p ∈ closure D → 0 < a → 0 < ε → MemLp G 2 (volume.restrict D) →
        EqOn G 0 (D \ Metric.ball p a) →
        ∃ (u : Field d m) (W : FluxField d m),
          LipOffEnergy .conormal D p a (adjoint (oscillating A ε)) (volumeLoad D 0 G) u W ∧
          LpBound 2 (volume.restrict D) W (C * normLp 2 (volume.restrict D) G) ∧
          MemLp G 1 (volume.restrict D) ∧
          ∀ y ∈ closure D, let r := dist p y
            4 * a ≤ r → (LipRadius D r ∨ D = Ω.interior) →
            ‖gradVec u y‖ ≤ C * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) G

/-- PROOF §3.1, used by §§3.2 and 7.2. A localized Dirichlet adjoint with source
at depth δ, including values and gradients in the far interior of a half-space.
Constants depend on Ω, d, m, ell and the order-(2d+6) coefficient bound. -/
def LipDirichletOffSource.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ C > 0,
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      D ≠ univ → ∀ (p : Point d) (ε : ℝ) (F : Field d m), p ∈ D → 0 < ε →
        let δ := Metric.infDist p (frontier D)
        EnergyTest .dirichlet (Metric.ball p (δ / 4)) F →
        ∃ u : Field d m,
          LipEnergy .dirichlet D (adjoint (oscillating A ε)) F 0 u ∧
          EqOn (ellipticOp (adjoint (oscillating A ε)) u) F D ∧
          EqOn u 0 (frontier D) ∧ MemLp F 1 (volume.restrict D) ∧
          ∀ y ∈ closure D, let r := dist p y
            0 < r → δ / 2 ≤ r → (LipRadius D r ∨ D = Ω.interior) →
            ‖u y‖ ≤ C * δ * r ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) F ∧
            ‖gradVec u y‖ ≤ C * δ * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) F

/-- PROOF §3.3, used by the dipole value estimate and §§4.2, 6.3 and 7.2. Integrate a
decaying gradient to one constant. On the fixed domain a single anchor works for all
fields with the same source center. On flat domains all radii are allowed.
The constants depend only on Ω and d. -/
def LipDecayToConstant.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
    ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
      (D = Ω.interior ∨ D = univ ∨ ∃ ν b, ‖ν‖ = 1 ∧ D = halfSpace ν b) →
      ∀ p ∈ closure D, ∃ z : Point d,
        (D = Ω.interior → z ∈ D ∧ 2 * K * ρ ≤ dist p z) ∧
        ∀ {m : ℕ} (a M : ℝ) (u : Field d m),
          0 < a → (D = Ω.interior → a ≤ ρ) → 0 ≤ M →
          SmoothNear (closure D \ Metric.closedBall p a) u →
          (∀ y ∈ closure D, 4 * a ≤ dist p y →
            ‖gradVec u y‖ ≤ M * (dist p y) ^ (-(d : ℝ))) →
          ∃ c : Value m, (D = Ω.interior → c = u z) ∧
            ∀ y ∈ closure D, K * a ≤ dist p y →
              ‖u y - c‖ ≤ C * M * (dist p y) ^ (1 - (d : ℝ))

/-- PROOF §3.3, used in §§4.2, 6.3 and 7.2. Flux-source gradient and value estimates
with one common additive constant removed. The source radius on the fixed domain is
bounded by a positive geometric threshold. Constants depend on Ω, d, m, ell and
the order-(2d+6) coefficient bound. -/
def LipDipoleValue.Stmt : Prop :=
  ∀ {d : ℕ} (Ω : Domain d), 2 ≤ d → ∀ (m : ℕ) (ell M : ℝ),
    0 < ell → 0 ≤ M → ∃ ρ K C : ℝ, 0 < ρ ∧ 4 ≤ K ∧ 0 < C ∧
    ∀ A : Coeff d m, Elliptic ell A → SmoothCoefficients A →
      CoefficientBound (2 * d + 6) M A →
      ∀ (D : Set (Point d)) (n : Point d → Point d), InDomainClass Ω D n →
        (D = Ω.interior ∨ D = univ ∨ ∃ ν b, ‖ν‖ = 1 ∧ D = halfSpace ν b) →
        ∀ (p : Point d) (a ε : ℝ) (G : FluxField d m),
          p ∈ closure D → 0 < a → (D = Ω.interior → a ≤ ρ) → 0 < ε →
          MemLp G 2 (volume.restrict D) → EqOn G 0 (D \ Metric.ball p a) →
          ∃ (u : Field d m) (W : FluxField d m) (c : Value m),
            LipOffEnergy .conormal D p a (adjoint (oscillating A ε))
              (volumeLoad D 0 G) u W ∧
            LpBound 2 (volume.restrict D) W (C * normLp 2 (volume.restrict D) G) ∧
            MemLp G 1 (volume.restrict D) ∧
            ∀ y ∈ closure D, let r := dist p y
              K * a ≤ r →
              ‖u y - c‖ ≤ C * r ^ (1 - (d : ℝ)) * normLp 1 (volume.restrict D) G ∧
              ‖gradVec u y‖ ≤ C * r ^ (-(d : ℝ)) * normLp 1 (volume.restrict D) G

/-- PROOF §§3.3 and 6.4. Compensated scalar source on the fixed domain, including
sources in L² that reach the face. The exterior equation has the constant source
given by the negative volume mean. The constant depends on Ω, dimensions,
ellipticity and A. -/
def LipScalarOffGradient.Stmt : Prop :=
  ∀ {d m : ℕ} (Ω : Domain d) (ell : ℝ) (A : Coeff d m),
    2 ≤ d → Elliptic ell A → SmoothCoefficients A → ∃ C > 0,
    ∀ (p : Point d) (a ε : ℝ) (F : Field d m),
      p ∈ closure Ω.interior → 0 < a → 0 < ε → MemLp F 2 (bulk Ω) →
      EqOn F 0 (Ω.interior \ Metric.ball p a) →
      let F₀ := fun x => F x - volumeMean Ω.interior F
      ∃ (u : Field d m) (W : FluxField d m),
        LipOffEnergy .conormal Ω.interior p a (adjoint (oscillating A ε))
          (volumeLoad Ω.interior F₀ 0) u W ∧
        (∫ x, u x ∂bulk Ω) = 0 ∧ MemLp F 1 (bulk Ω) ∧
        LpBound 2 (bulk Ω) W (C * normLp 2 (bulk Ω) F) ∧
        EqOn (ellipticOp (adjoint (oscillating A ε)) u) (fun _ => -volumeMean Ω.interior F)
          (Ω.interior \ Metric.closedBall p a) ∧
        HasBoundaryCondition .conormal (boundary Ω \ Metric.closedBall p a) Ω.normal
          (adjoint (oscillating A ε)) u 0 ∧
        ∀ y ∈ closure Ω.interior, let r := dist p y
          4 * a ≤ r → ‖gradVec u y‖ ≤ C * r ^ (1 - (d : ℝ)) * normLp 1 (bulk Ω) F

end BoundaryLayers
