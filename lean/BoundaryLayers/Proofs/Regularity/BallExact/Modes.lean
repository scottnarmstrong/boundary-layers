/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallExact.Finite
import BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.MovingCalculus

/-! The moving equations on the retained modes. -/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}

private theorem normal_frequency (n : Point d) (k : PhaseMode d) (u : PhaseVec (Fin m))
    (v : PhaseVec (Fin m)) :
    Complex.I • phaseNormal (phaseFreq k) u - phaseNormal n v =
      tangentialMap n k u - phaseNormal n (v - (Complex.I * (phaseA n k : ℂ)) • u) := by
  apply PiLp.ext
  intro a
  simp [tangentialMap, normalMap, phaseNormal, phaseA, project]
  ring

private theorem contract_frequency (n : Point d) (k : PhaseMode d) (q : PhaseGrad d m) :
    phaseContract (phaseFreq k) q =
      phaseContract (project n (phaseFreq k)) q + (phaseA n k : ℂ) • phaseContract n q := by
  apply PiLp.ext
  intro a
  simp [phaseContract, project, phaseA, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

public theorem finite_normal_coord
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    (z : VB (activeModes R n) m × VB (activeModes R n) m) (k : modeBall d R) :
    phaseContract n ((finiteOps L R n).flux z k) = arrayExtend (activeModes R n) _ z.2 k.1 := by
  have h := congrArg (fun w : VB (modeBall d R) m => w k) (normal_flux L R n hell hL hn z)
  simpa only [finiteOps, ballOps, diag_adjoint, diag_at, normal_adjoint,
    ContinuousLinearMap.comp_apply, restrict_at] using h

public theorem finite_gradient_coord
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {z : ℝ → VB (activeModes R n) m × VB (activeModes R n) m}
    (hz : ∀ t, HasDerivAt z ((finiteOps L R n).generator (z t)) t)
    (k : activeModes R n) (t : ℝ) :
    let j : modeBall d R := ⟨k.1, active_subset R n k.2⟩
    (finiteOps L R n).gradient (z t) j =
      Complex.I • phaseNormal (phaseFreq k.1) ((z t).1 k) -
        phaseNormal n (deriv (fun s => (z s).1 k) t) := by
  let o := finiteOps L R n
  let j : modeBall d R := ⟨k.1, active_subset R n k.2⟩
  let P : VB (activeModes R n) m →L[ℂ] PhaseVec (Fin m) := PiLp.proj 2 _ k
  have h := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz t).fst
  change HasDerivAt (fun s => (z s).1 k) ((o.generator (z t)).1 k) t at h
  have he : (o.generator (z t)).1 k =
      (Complex.I * (phaseA n k.1 : ℂ)) • (z t).1 k + o.slope (z t) j := by
    change o.phase (z t).1 k + o.embed.adjoint (o.slope (z t)) k = _
    rw [embed_adjoint_at L (active_subset R n)]
    rfl
  change o.tangent (z t).1 j - phaseNormal n (o.slope (z t) j) = _
  rw [normal_frequency, h.deriv, he, tangent_at L (active_subset R n), add_sub_cancel_left]

public theorem finite_divergence_coord
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) {ell : ℝ} (hell : 0 < ell)
    (hL : ∀ g, ell * ‖g‖ ^ 2 ≤ (inner ℂ g (L g)).re) (hn : ‖n‖ = 1)
    {z : ℝ → VB (activeModes R n) m × VB (activeModes R n) m}
    (hz : ∀ t, HasDerivAt z ((finiteOps L R n).generator (z t)) t)
    (k : activeModes R n) (t : ℝ) :
    let j : modeBall d R := ⟨k.1, active_subset R n k.2⟩
    let q := fun s => (finiteOps L R n).flux (z s) j
    phaseContract n (deriv q t) = Complex.I • phaseContract (phaseFreq k.1) (q t) := by
  let o := finiteOps L R n
  let j : modeBall d R := ⟨k.1, active_subset R n k.2⟩
  let q := fun s => o.flux (z s) j
  let P : VB (activeModes R n) m →L[ℂ] PhaseVec (Fin m) := PiLp.proj 2 _ k
  let Q : (VB (activeModes R n) m × VB (activeModes R n) m) →L[ℂ] PhaseGrad d m :=
    (PiLp.proj 2 _ j).comp o.flux
  have hq := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz t)
  change HasDerivAt q _ t at hq
  have hh := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hz t).snd
  change HasDerivAt (fun s => (z s).2 k) ((o.generator (z t)).2 k) t at hh
  have hc (s : ℝ) : phaseContract n (q s) = (z s).2 k :=
    (finite_normal_coord L R n hell hL hn (z s) j).trans (extend_at (z s).2 k)
  have hd := contract_comp_deriv n (hq.differentiableAt.hasDerivAt)
  rw [funext hc] at hd
  change phaseContract n (deriv q t) = _
  rw [← hd.deriv, hh.deriv, contract_frequency, smul_add, smul_smul, hc t]
  change (Complex.I * (phaseA n k.1 : ℂ)) • (z t).2 k - o.tangent.adjoint (o.flux (z t)) k = _
  rw [tangent_adjoint_at L (active_subset R n), neg_smul, sub_neg_eq_add, add_comm]

public theorem gradient_off
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n : Point d) (z : VB (activeModes R n) m × VB (activeModes R n) m)
    (k : modeBall d R) (hk : k.1 ∉ activeModes R n) :
    (finiteOps L R n).gradient z k = -phaseNormal n ((finiteOps L R n).slope z k) := by
  change (finiteOps L R n).tangent z.1 k -
    phaseNormal n ((finiteOps L R n).slope z k) = _
  rw [tangent_off L z.1 k hk, zero_sub]

end BoundaryLayers.BallExact
