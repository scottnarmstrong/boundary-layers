/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Ball
public import BoundaryLayers.Defs.Regularity.Sphere

/-! The first order of the layers at a rational direction: the limits of the layers far from the boundary, the currents
in the layers, and the Dirichlet-to-Neumann map of an operator with constant coefficients for one frequency. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace BoundaryLayers

variable {d m : ℕ}

/-- The state at depth `t` of the layer with modes of length at most `R` and with the boundary values `x`. -/
def ballState (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d)
    (x : PhaseSeq d (PhaseVec (Fin m))) (t : ℝ) :
    ModeArray (activeModes R n) (PhaseVec (Fin m)) × ModeArray (activeModes R n) (PhaseVec (Fin m)) :=
  let M := (ballOps L R (activeModes R n) n).generator
  NormedSpace.exp ((t : ℂ) • M) (arrayRestrict _ _ x, forwardGraph M (arrayRestrict _ _ x))

/-- The limits as `t → ∞` of the potentials of this layer, after removal of the oscillation `exp (i a t)`. For the
modes in the ball `|k| ≤ R` they are different from zero only for the modes which are parallel to `n`. Outside of the
ball `ballTail` equals the coefficient of `x`. -/
def ballTail (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d)
    (x : PhaseSeq d (PhaseVec (Fin m))) (k : PhaseMode d) : PhaseVec (Fin m) :=
  x k + ∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ))) •
    arrayExtend (modeBall d R) (PhaseVec (Fin m))
      ((ballOps L R (activeModes R n) n).slope (ballState L R n x t)) k

/-- The state at depth `t` of the layer whose conormal derivative is the tangential divergence of `x`. -/
def ballFluxState (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d)
    (x : PhaseSeq d (PhaseGrad d m)) (t : ℝ) :
    ModeArray (activeModes R n) (PhaseVec (Fin m)) × ModeArray (activeModes R n) (PhaseVec (Fin m)) :=
  let o := ballOps L R (activeModes R n) n
  let h := -ContinuousLinearMap.adjoint o.tangent (arrayRestrict _ _ x)
  NormedSpace.exp ((t : ℂ) • o.generator) (ContinuousLinearMap.inverse (forwardGraph o.generator) h, h)

/-- The total current in this layer: the prescribed field `x` at the boundary and the integral of the flux over the
depth, after removal of the oscillation. -/
def ballCurrent (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d)
    (x : PhaseSeq d (PhaseGrad d m)) (k : PhaseMode d) : PhaseGrad d m :=
  x k + ∫ t in Ioi (0 : ℝ), Complex.exp (-(Complex.I * ((phaseA n k * t : ℝ) : ℂ))) •
    arrayExtend (modeBall d R) (PhaseGrad d m)
      ((ballOps L R (activeModes R n) n).flux (ballFluxState L R n x t)) k

/-- The layer operators of the constant coefficient `T` for one frequency `ξ` and the normal `n`. -/
def oneMode (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) :
    LayerOps (PhaseVec (Fin m)) (PhaseVec (Fin m)) (PhaseGrad d m) where
  normal := normalMap n
  tangent := Complex.I • normalMap ξ
  phase := 0
  embed := ContinuousLinearMap.id ℂ _
  coeff := T

/-- The Dirichlet-to-Neumann matrix of the constant coefficient `T` in a half-space with outer normal `n`, for boundary
values with the frequency `ξ`. -/
def symbol (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) (n ξ : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseVec (Fin m) :=
  forwardGraph (oneMode T n ξ).generator

/-- `T` is the homogenized matrix computed with the frequencies `k - j`, `|k| ≤ R`: for every `ζ` there is a field whose
coefficient at `k = j` is `ζ`, whose other coefficients are those of a gradient, and whose flux is orthogonal to
gradients. The number `T ζ` is the mean of the flux. -/
def ShiftedTensor (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (j : PhaseMode d)
    (T : PhaseGrad d m →L[ℂ] PhaseGrad d m) : Prop :=
  ∀ ζ, ∃ (E : PhaseSeq d (PhaseGrad d m)) (χ : PhaseMode d → PhaseVec (Fin m)),
    E j = ζ ∧ (∀ k ∈ modeBall d R, k ≠ j → E k = Complex.I • phaseNormal (phaseFreq k - phaseFreq j) (χ k)) ∧
    (∀ k ∉ modeBall d R, k ≠ j → E k = 0) ∧ T ζ = L E j ∧
    ∀ k ∈ modeBall d R, k ≠ j → phaseContract (phaseFreq k - phaseFreq j) (L E k) = 0

/-- A real tensor, as a complex linear map. -/
def tensorMap (H : Tensor d m) : PhaseGrad d m →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => WithLp.toLp 2 fun a : Fin d × Fin m => ∑ i, ∑ β, (H a.1 i a.2 β : ℂ) * ζ (i, β)
      map_add' := fun f g => by ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by ext a; simp [Finset.mul_sum, mul_left_comm] }

/-- The integers `c ≠ 0` for which the mode `c k` has length at most `R`. -/
def slowIndices (R : ℕ) (k : PhaseMode d) : Finset ℤ :=
  open Classical in
  (Finset.Icc (-(R : ℤ)) R).filter fun c => c ≠ 0 ∧ c • k ∈ modeBall d R

/-- The unit tangential frequency of the mode `c k` for the normal `√(1 - ρ²) ν + ρ ω`, in the limit `ρ → 0`. -/
def slowFreq (c : ℤ) (ω : Point d) : Point d := (-(Int.sign c : ℝ)) • ω

/-- The point of the unit sphere at the distance `r` from the axis `ν`, in the direction `ω`. -/
def nearPoint (ν ω : Point d) (r : ℝ) : Point d := √(1 - r ^ 2) • ν + r • ω

end BoundaryLayers
