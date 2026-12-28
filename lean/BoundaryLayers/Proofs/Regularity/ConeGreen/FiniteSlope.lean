/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastSlope
public import BoundaryLayers.Proofs.Regularity.ConeGreen.FastGreenSlope

/-! The finite Dirichlet cone slope with its explicit Green coefficient. -/

open Filter Set MeasureTheory
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} {k : PhaseMode (D + 1)}
  {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "L'" => ContinuousLinearMap.adjoint L

public structure FiniteDirichletState (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ]
    PhaseSeq (D + 1) (PhaseGrad (D + 1) m)) (k₀ : PhaseMode (D + 1))
    (x : PhaseSeq (D + 1) (PhaseVec (Fin m))) (z : ℝ → U × U) : Prop where
  boundary : (z 0).1 = arrayRestrict J _ x
  evolution : ∀ t, HasDerivAt z ((ballOps L R J (direction k₀)).generator (z t)) t
  gradient : ∀ t, (ballOps L R J (direction k₀)).gradient (z t) =
    (ballOps L R (activeModes R (direction k₀)) (direction k₀)).gradient (ballState L R (direction k₀) x t)
  flux : ∀ t, (ballOps L R J (direction k₀)).flux (z t) =
    (ballOps L R (activeModes R (direction k₀)) (direction k₀)).flux (ballState L R (direction k₀) x t)

public theorem finite_dirichlet_slope
    {T : ℤ → PhaseGrad (D + 1) m →L[ℂ] PhaseGrad (D + 1) m}
    (x y : PhaseSeq (D + 1) (PhaseVec (Fin m)))
    (hBlock : RegSlowBlock.Stmt) (hD : 1 ≤ D) (hell : 0 < ell)
    (hL : PhaseAccretive ell M L) (hk : PrimitiveVector k) (hkR : ‖lattice k‖ ≤ R)
    (hT : ∀ c ∈ slowIndices R k, ShiftedTensor L R (c • k) (T c)) :
    ∃ z w : ℝ → U × U,
      FiniteDirichletState L k x z ∧ FiniteDirichletState L' k y w ∧
      ∀ ω, ‖ω‖ = 1 → inner ℝ ν ω = 0 →
      let G := -∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R J ν)
        (ballOps L' R J ν) (normalArray ω) (z t) (w t)
      Tendsto (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) *
        (inner ℂ y (ballFlux L R (nearPoint ν ω r) x) - inner ℂ y (ballFlux L R ν x)))
        (𝓝[>] 0) (𝓝 (G + ∑ c ∈ slowIndices R k, (‖phaseFreq (c • k)‖ : ℂ) *
          inner ℂ (ballTail L' R ν y (c • k))
            (symbol (T c) ν (slowFreq c ω) (ballTail L R ν x (c • k))))) := by
  obtain ⟨δ, b, v, h, C, data⟩ := exists_fast_dirichlet (R := R) k L x hL hell hk.1
  obtain ⟨δ', b', v', h', C', data'⟩ :=
    exists_fast_dirichlet (R := R) k L' y (accretive_adjoint L hL) hell hk.1
  obtain ⟨zc, hzc₀, hzc, hzcB, hzcQ, hz, hzMatch⟩ := data.complete hk.1 hL hell
  obtain ⟨wc, hwc₀, hwc, hwcB, hwcQ, hw, hwMatch⟩ :=
    data'.complete hk.1 (accretive_adjoint L hL) hell
  let z := fun t => evolve (ballOps L R J ν).generator (v ν, h ν) t + zc t
  let w := fun t => evolve (ballOps L' R J ν).generator (v' ν, h' ν) t + wc t
  have z0 : (z 0).1 = arrayRestrict J _ x := by
    rw [show z 0 = (v ν, h ν) + (arrayRestrict J _ x - v ν, 0) from by simp only [z, evolve_zero, hzc₀]]
    change v ν + (arrayRestrict J _ x - v ν) = _
    abel
  have w0 : (w 0).1 = arrayRestrict J _ y := by
    rw [show w 0 = (v' ν, h' ν) + (arrayRestrict J _ y - v' ν, 0) from by simp only [w, evolve_zero, hwc₀]]
    change v' ν + (arrayRestrict J _ y - v' ν) = _
    abel
  refine ⟨z, w, ⟨z0, hz, fun t => (hzMatch t).1, fun t => (hzMatch t).2⟩,
    ⟨w0, hw, fun t => (hwMatch t).1, fun t => (hwMatch t).2⟩, ?_⟩
  intro ω hω ho G
  have hs := slope_of_fast_dirichlet hBlock hD hell hL hk hkR hT data data' hω ho
  have hg := fast_green_slope data data' hk.1 hell hL hω ho hzc₀ hwc₀ hzc hwc hzcB hwcB hzcQ hwcQ
  dsimp only at hs
  rw [hg] at hs
  exact hs

end BoundaryLayers.ConeGreen
