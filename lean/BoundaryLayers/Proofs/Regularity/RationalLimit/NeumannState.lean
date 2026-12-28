/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Finite
import BoundaryLayers.Proofs.Regularity.BallExact.Finite
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact

/-! The Neumann trajectory and its conormal data. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers.RationalLimit

open BallExact BallLimit

variable {d m : ℕ}

public theorem neumann_state_as_dirichlet
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (x : PhaseSeq d (PhaseGrad d m))
    {ell : ℝ} (hell : 0 < ell) (hac : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re)
    (hn : ‖n‖ = 1) :
    let o := ballOps L R (activeModes R n) n
    let h := -o.tangent.adjoint (arrayRestrict _ _ x)
    let u := (forwardGraph o.generator).inverse h
    ballFluxState L R n x = ballState L R n (arrayExtend (activeModes R n) _ u) := by
  intro o h u
  obtain ⟨_, hi, _, _, _⟩ := graph_data L R n hell hac hn
  have he : forwardGraph o.generator u = h :=
    ContinuousLinearMap.IsInvertible.self_apply_inverse hi h
  funext t
  unfold ballFluxState ballState
  rw [BallLimit.restrict_extend]
  change _ = NormedSpace.exp ((t : ℂ) • o.generator) (u, forwardGraph o.generator u)
  rw [he]

public theorem neumann_state_face
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {A : Coeff d m} {v : LiftFunction d m}
    {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j))
    (hv : NeumannLift A n (liftTangentDatum n w) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ k, x k = tangentArray n w k)
    (j : activeModes R n) :
    (ballFluxState L R n x 0).2 j = phaseSlice (traceFlux A n v) j.1 := by
  have hface : traceFlux A n v = liftTangentDatum n w := funext hv.2.2.2.2.2.2
  rw [datum_conormal w hw hv.1 hface]
  simp only [ballFluxState, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self]
  rw [PiLp.neg_apply]
  rw [tangent_adjoint_at L (active_subset R n), neg_smul, neg_neg, restrict_at, hx]

end BoundaryLayers.RationalLimit
