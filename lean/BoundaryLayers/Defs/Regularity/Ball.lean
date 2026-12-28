/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Phase.Spectrum
public import BoundaryLayers.Defs.Regularity.Pole
public import BoundaryLayers.Defs.Regularity.Sphere

/-! The layer problem with finitely many Fourier modes. The coefficient enters only through a bounded operator `L` on
square-summable gradient arrays with positive real part, so that the weighted problems are of the same form. -/

@[expose] public section

noncomputable section

namespace BoundaryLayers

namespace LayerOps

variable {F U W G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The layer in which only the potentials in the range of `fast` are kept. -/
def fastPart (o : LayerOps U W G) (fast : F →L[ℂ] U) : LayerOps F W G where
  normal := o.normal
  tangent := o.tangent.comp fast
  phase := (ContinuousLinearMap.adjoint fast).comp (o.phase.comp fast)
  embed := o.embed.comp fast
  coeff := o.coeff

end LayerOps

/-- The map from potentials to fluxes for the solutions which decay in the depth: the invariant graph with nonnegative
energy. It is unique if all tangential frequencies are positive. -/
def forwardGraph {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (M : U × U →L[ℂ] U × U) : U →L[ℂ] U :=
  open Classical in
  if h : ∃ X : U →L[ℂ] U, GraphInvariant M X ∧ ∀ u, 0 ≤ (inner ℂ u (X u)).re then h.choose else 0

variable {d m : ℕ} {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The modes of length at most `R`. -/
def modeBall (d R : ℕ) : Finset (PhaseMode d) :=
  open Classical in
  (Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R).filter fun k => ‖lattice k‖ ≤ R

/-- The modes of length at most `R` which are not parallel to `n`. -/
def activeModes (R : ℕ) (n : Point d) : Finset (PhaseMode d) :=
  open Classical in
  (modeBall d R).filter fun k => project n (phaseFreq k) ≠ 0

/-- Arrays indexed by finitely many modes. -/
abbrev ModeArray (S : Finset (PhaseMode d)) (H : Type*) [NormedAddCommGroup H] := PiLp 2 (fun _ : S => H)

/-- Extension by zero to all modes. -/
def arrayExtend (S : Finset (PhaseMode d)) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ModeArray S H →L[ℂ] PhaseSeq d H :=
  ∑ k : S, (lp.singleContinuousLinearMap ℂ (fun _ : PhaseMode d => H) 2 k.1).comp (PiLp.proj 2 (fun _ : S => H) k)

/-- Restriction to finitely many modes. -/
def arrayRestrict (S : Finset (PhaseMode d)) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : PhaseSeq d H →L[ℂ] ModeArray S H :=
  ContinuousLinearMap.adjoint (arrayExtend S H)

/-- An operator which acts on every mode separately. -/
def arrayDiag (S : Finset (PhaseMode d)) (T : PhaseMode d → H →L[ℂ] H') : ModeArray S H →L[ℂ] ModeArray S H' :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : S => H')).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (T k.1).comp (PiLp.proj 2 (fun _ : S => H) k))

/-- The tensor product with a real vector, as a linear map. -/
def normalMap (n : Point d) : PhaseVec (Fin m) →L[ℂ] PhaseGrad d m :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseNormal n
      map_add' := fun f g => by ext a; simp [phaseNormal, mul_add]
      map_smul' := fun c f => by ext a; simp [phaseNormal, mul_left_comm] }

/-- The layer with the modes of length at most `R` and the potentials in the modes `S`, for the normal `n`. -/
def ballOps (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (S : Finset (PhaseMode d))
    (n : Point d) : LayerOps (ModeArray S (PhaseVec (Fin m))) (ModeArray (modeBall d R) (PhaseVec (Fin m)))
      (ModeArray (modeBall d R) (PhaseGrad d m)) where
  normal := arrayDiag _ fun _ => normalMap n
  tangent := (arrayRestrict _ _).comp ((arrayExtend S _).comp
    (arrayDiag S fun k => Complex.I • normalMap (project n (phaseFreq k))))
  phase := arrayDiag S fun k => (Complex.I * (phaseA n k : ℂ)) • ContinuousLinearMap.id ℂ _
  embed := (arrayRestrict _ _).comp (arrayExtend S _)
  coeff := (arrayRestrict _ _).comp (L.comp (arrayExtend _ _))

/-- The map from the boundary values to the conormal derivatives, with finitely many modes. -/
def ballFlux (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d) :
    PhaseSeq d (PhaseVec (Fin m)) →L[ℂ] PhaseSeq d (PhaseVec (Fin m)) :=
  (arrayExtend (activeModes R n) _).comp
    ((forwardGraph (ballOps L R (activeModes R n) n).generator).comp (arrayRestrict _ _))

/-- The map from a tangential field `g` to the tangential gradient of the boundary values, for the solution whose
conormal derivative is the adjoint tangential derivative of `g`, with finitely many modes. -/
def ballGradient (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)) (R : ℕ) (n : Point d) :
    PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m) :=
  let o := ballOps L R (activeModes R n) n
  (arrayExtend _ _).comp (o.tangent.comp ((ContinuousLinearMap.inverse (forwardGraph o.generator)).comp
    ((ContinuousLinearMap.adjoint o.tangent).comp (arrayRestrict _ _))))

end BoundaryLayers
