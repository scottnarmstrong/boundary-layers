/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Frame
public import BoundaryLayers.Proofs.Regularity.BallSlope.Graph
public import BoundaryLayers.Proofs.Regularity.BallSlope.AtPole
public import BoundaryLayers.Proofs.Regularity.BallSlope.Decay
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy

/-! The decaying flow defined by the fast columns. -/

open Filter ContinuousLinearMap
open scoped Topology

namespace BoundaryLayers.BallSlope

open Ball

@[expose] public noncomputable def evolve {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (z : E) (t : ℝ) : E :=
  (NormedSpace.exp ((t : ℂ) • A) : E →L[ℂ] E) z

public theorem evolve_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (z : E) : evolve A z 0 = z :=
  Graphs.flow_zero A z

public theorem evolve_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →L[ℂ] E) (z : E) (t : ℝ) :
    HasDerivAt (evolve A z) (A (evolve A z t)) t :=
  Graphs.derivFlow A t z

public theorem evolve_intertwine {V U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (M : U →L[ℂ] U) (g : V →L[ℂ] V) (B : V →L[ℂ] U) (hinv : ∀ f, M (B f) = B (g f))
    (f : V) (t : ℝ) : evolve M (B f) t = B (evolve g f t) :=
  (Graphs.flowIntertwine g M B (fun f => (hinv f).symm) t f).symm

public theorem evolve_bound {V U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (M : U →L[ℂ] U) (g : V →L[ℂ] V) (B : V →L[ℂ] U) (hinv : ∀ f, M (B f) = B (g f))
    {C b : ℝ} (hg : ∀ (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • g)‖ ≤ C * Real.exp (-(t * b)))
    (f : V) (t : ℝ) (ht : 0 ≤ t) :
    ‖evolve M (B f) t‖ ≤ (‖B‖ * C * ‖f‖) * Real.exp (-(t * b)) := by
  rw [evolve_intertwine M g B hinv]
  refine (le_opNorm B _).trans ?_
  apply (mul_le_mul_of_nonneg_left ((le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hg t ht) (norm_nonneg f))) (norm_nonneg B)).trans_eq
  ring

variable {d m R : ℕ} (ν : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "F" => activeModes R ν
local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι₀" => (includeArray F J : V →L[ℂ] U)
local notation "π₀" => ContinuousLinearMap.adjoint ι₀

public theorem restrict_evolve_at_pole (P : V →L[ℂ] U) (X g : V →L[ℂ] V)
    (hinv : ∀ f, (ballOps L R J ν).generator (ι₀ f + P f, ι₀ (X f)) =
      (ι₀ (g f) + P (g f), ι₀ (X (g f))))
    (hP : ∀ f, π₀ (P f) = 0) (f : V) (t : ℝ) :
    let z := evolve (ballOps L R J ν).generator (ι₀ f + P f, ι₀ (X f)) t
    (π₀ z.1, π₀ z.2) = evolve (ballOps L R F ν).generator (f, X f) t ∧
      z.2 = ι₀ (π₀ z.2) := by
  dsimp only
  let B : V →L[ℂ] U × U := (ι₀ + P).prod ((ι₀).comp X)
  let B' : V →L[ℂ] V × V := (ContinuousLinearMap.id ℂ V).prod X
  have hB (v : V) : (π₀ (B v).1, π₀ (B v).2) = B' v := by
    change (π₀ (ι₀ v + P v), π₀ (ι₀ (X v))) = (v, X v)
    rw [map_add, fast_restrict_include ν, fast_restrict_include ν, hP, add_zero]
  have hInv (v : V) : (ballOps L R F ν).generator (B' v) = B' (g v) := by
    rw [← hB, ← hB]
    change (ballOps L R F ν).generator (π₀ (ι₀ v + P v), π₀ (ι₀ (X v))) = _
    rw [fast_restrict_include ν, ← generator_at_pole ν L, hinv]
    rfl
  change (π₀ (evolve _ (B f) t).1, π₀ (evolve _ (B f) t).2) = evolve _ (B' f) t ∧ _
  rw [evolve_intertwine _ g B hinv, evolve_intertwine _ g B' hInv]
  refine ⟨hB _, ?_⟩
  change (evolve (ballOps L R J ν).generator (B f) t).2 =
    ι₀ (π₀ (evolve (ballOps L R J ν).generator (B f) t).2)
  rw [evolve_intertwine _ g B hinv]
  change ι₀ (X (evolve g f t)) = ι₀ (π₀ (ι₀ (X (evolve g f t))))
  rw [fast_restrict_include ν]

end BoundaryLayers.BallSlope
