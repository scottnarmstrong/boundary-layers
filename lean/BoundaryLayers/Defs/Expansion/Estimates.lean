/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Expansion.Data
public import BoundaryLayers.Defs.Cell.Solve
public import BoundaryLayers.Defs.Lift.Flux

/-! Scaled bounds for derivatives, half-space problems with a frozen normal, and the classes of layer fields.
Expansion paper, Sections 4 and 6. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-! ## Scaled derivatives -/

/-- All derivatives of `u` of order at most `r` at the points `z` of `S`, in directions measured by the linear map
`L`, are bounded by `B z`. Order zero is included. Expansion paper, Section 4.1. -/
def JetBound {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : V →L[ℝ] E) (r : ℕ) (S : Set E) (B : E → ℝ) (u : E → F) : Prop :=
  ∀ i ≤ r, ∀ z ∈ S, ‖(iteratedFDeriv ℝ i u z).compContinuousLinearMap fun _ => L‖ ≤ B z

/-- The first variable is measured in units of the length `s`. -/
def slowScale (d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) :
    Point d × E →L[ℝ] Point d × E :=
  (s • ContinuousLinearMap.fst ℝ (Point d) E).prod (ContinuousLinearMap.snd ℝ (Point d) E)

/-- The weight `ω_M(t) = (1 + t/T)^(-M)`. -/
def layerWeight (T : ℝ) (M : ℕ) (t : ℝ) : ℝ := ((1 + t / T) ^ M)⁻¹

/-! ## Half-space problems with a fixed normal, in the moving phase `y` -/

/-- `D = ∇_y - ν ∂_t`, component `i`, for functions of `(y,t)`. -/
def phaseD (ν : Point d) (i : Fin d) (W : LiftFunction d m) (z : Point d × ℝ) : Value m :=
  fderiv ℝ W z (basis i, -ν i)

/-- `D · (A(y) D W + G) = 0`, `W = h` at `t = 0`, with square integrable `D W`. Expansion paper, (IV). -/
structure HalfSolution (A : Coeff d m) (ν : Point d) (h : Field d m) (G : Fin d → LiftFunction d m)
    (W : LiftFunction d m) : Prop where
  smooth : SmoothNear (cylinder d) W
  periodic : ∀ t ≥ 0, Periodic fun y => W (y, t)
  energy : ∀ i, MemLp (phaseD ν i W) 2 (cylinderMeasure d)
  equation : ∀ y t, 0 < t →
    ∑ i, phaseD ν i (fun z => act (A z.1) (fun j => phaseD ν j W z) i + G i z) (y, t) = 0
  trace : ∀ y, W (y, 0) = h y

/-- The projections of the lattice vectors on the plane orthogonal to `ν` are not small unless they are zero. -/
def ModeGap (H : ℝ) (σ : ℕ) (ν : Point d) (T : ℝ) : Prop :=
  ∀ k : Fin d → ℤ, project ν (lattice k) ≠ 0 → (H * T * ‖lattice k‖ ^ σ)⁻¹ ≤ ‖project ν (lattice k)‖

/-- The function is constant along the planes orthogonal to `ν`: it contains only free modes. -/
def IsFree {F : Type*} (ν : Point d) (b : Point d → F) : Prop := ∀ y v, inner ℝ ν v = 0 → b (y + v) = b y

/-- All derivatives decay faster than every power of the depth. -/
def RapidLift (G : LiftFunction d m) : Prop :=
  ∀ r M : ℕ, ∃ B : ℝ, ∀ z ∈ cylinder d, ∀ i ≤ r, ‖iteratedFDeriv ℝ i G z‖ ≤ B * ((1 + z.2) ^ M)⁻¹

/-- `∑ ‖t^a ∇^j F‖` over `j ≤ r` and the components, in `L²` of one period times `(0,∞)`. -/
def momentNorm (a r : ℕ) (F : Fin d → LiftFunction d m) : ℝ :=
  ∑ i, ∑ j ∈ Finset.range (r + 1),
    normLp 2 (cylinderMeasure d) fun z => z.2 ^ a • iteratedFDeriv ℝ j (F i) z

/-- The slow variable in `U`, any phase, depth `t ≥ 0`. -/
def depthSet (U : Set (Point d)) : Set (Point d × Point d × ℝ) := {z | z.1 ∈ U ∧ 0 ≤ z.2.2}

/-- All derivatives decay faster than every power of the depth, locally uniformly in the slow variable. -/
def LocallyRapid (U : Set (Point d)) (G : LayerField d m) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ r M : ℕ, ∃ B : ℝ, ∀ z ∈ depthSet K, ∀ i ≤ r,
    ‖iteratedFDeriv ℝ i G z‖ ≤ B * ((1 + z.2.2) ^ M)⁻¹

/-! ## One piece of the boundary -/

/-- The conditions on one piece with closed support `S`, frozen normal `ν` and depth scale `T`, at `q = ε^(1/4)`.
Expansion paper, (2.2) and (2.3). -/
structure FrozenPiece (Ω : SmoothDomain d) (q H : ℝ) (σ : ℕ) (S : Set (Point d)) (ν : Point d) (T : ℝ) : Prop where
  q_mem : q ∈ Ioc (0 : ℝ) 1
  subset : S ⊆ Ω.boundary
  closed : IsClosed S
  unit : ‖ν‖ = 1
  scale : 1 ≤ T ∧ T ≤ q⁻¹
  close : ∀ p ∈ S, ‖Ω.normal p - ν‖ ≤ H * q / T
  gap : ModeGap H σ ν T

/-- A smooth periodic function of `(p,y)`, constant along the normals of the boundary and supported in `S`. -/
structure IsTraceField {Ω : SmoothDomain d} (col : Collar Ω) (S : Set (Point d))
    (h : Point d × Point d → Value m) : Prop where
  smooth : SmoothNear (col.region ×ˢ univ) h
  periodic : ∀ p ∈ col.region, Periodic fun y => h (p, y)
  foot : ∀ p ∈ col.region, ∀ y, h (p, y) = h (col.foot p, y)
  support : ∀ p ∈ col.region, col.foot p ∉ S → ∀ y, h (p, y) = 0

/-- A smooth periodic function of `(p,y,t)`, constant along the normals of the boundary and supported in `S`. -/
structure IsLayerField {Ω : SmoothDomain d} (col : Collar Ω) (S : Set (Point d)) (F : LayerField d m) : Prop where
  smooth : SmoothNear (layerSet col) F
  periodic : ∀ p ∈ col.region, ∀ t ≥ 0, Periodic fun y => F (p, y, t)
  foot : ∀ z ∈ layerSet col, F z = F (col.foot z.1, z.2)
  support : ∀ z ∈ layerSet col, col.foot z.1 ∉ S → F z = 0

/-- A layer field whose derivatives all decay faster than every power of the depth. -/
def RapidLayer {Ω : SmoothDomain d} (col : Collar Ω) (S : Set (Point d)) (F : LayerField d m) : Prop :=
  IsLayerField col S F ∧ ∀ r M : ℕ, ∃ B : ℝ,
    JetBound (ContinuousLinearMap.id ℝ _) r (layerSet col) (fun z => B * ((1 + z.2.2) ^ M)⁻¹) F

/-- The bound `|F(t)|_r ≤ B(t)` on one piece, slow derivatives measured with the length `lam`. -/
def LayerBound {Ω : SmoothDomain d} (col : Collar Ω) (lam : ℝ) (r : ℕ) (B : ℝ → ℝ) (F : LayerField d m) : Prop :=
  JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col) (fun z => B z.2.2) F

/-- `|Z(t)|_r + (1+t)(|DZ(t)|_r + |Q(t)|_r) ≤ Θ ω_M(t)`, up to a fixed factor. Expansion paper, (6.10). -/
structure StepBounds {Ω : SmoothDomain d} (col : Collar Ω) (ν : Point d) (lam T : ℝ) (r M : ℕ) (Θ : ℝ)
    (Z : LayerField d m) (Q : Fin d → LayerField d m) : Prop where
  value : LayerBound col lam r (fun t => Θ * layerWeight T M t) Z
  gradient : ∀ i, LayerBound col lam r (fun t => Θ * layerWeight T M t / (1 + t)) (frozenD ν i Z)
  flux : ∀ i, LayerBound col lam r (fun t => Θ * layerWeight T M t / (1 + t)) (Q i)

end BoundaryLayers
