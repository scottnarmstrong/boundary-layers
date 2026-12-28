/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteGreenMode
import BoundaryLayers.Proofs.Regularity.ConeGreen.FiniteModePair
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integration of the finite mixed Green form mode by mode. -/

open MeasureTheory Set

namespace BoundaryLayers.ConeGreen

open Ball RationalLimit

variable {d m : ℕ}

@[expose] public noncomputable def finiteCrossMode
    (L K : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (R : ℕ) (n ω : Point d) (x y : PhaseSeq d (PhaseVec (Fin m))) (j : PhaseMode d) (t : ℝ) : ℂ :=
  inner ℂ (finiteDepthMode L R n x j t)
    (rotatedContract n ω j (fun s => ballDirichletFlux K R n y s j) t)

private theorem finiteCrossMode_eq {D m R : ℕ} {k : PhaseMode (D + 1)}
    {L K : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    {x y : PhaseSeq (D + 1) (PhaseVec (Fin m))} (hn : ‖direction k‖ = 1)
    {z w : ℝ → ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m)) ×
      ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m))}
    (hz : FiniteDirichletState L k x z) (hw : FiniteDirichletState K k y w)
    (ω : Point (D + 1)) (j : modeBall (D + 1) R) (t : ℝ) :
    finiteCrossMode L K R (direction k) ω x y j t =
      inner ℂ (fixedDepth (ballOps L R (nonzeroModes (D + 1) R) (direction k)) (z t) j)
        (phaseContract ω ((ballOps K R (nonzeroModes (D + 1) R) (direction k)).flux (w t) j)) := by
  let n := direction k
  let ρ := phaseRotation n j t
  let a := fixedDepth (ballOps L R (nonzeroModes (D + 1) R) n) (z t) j
  let q := (ballOps K R (nonzeroModes (D + 1) R) n).flux (w t) j
  have hD : finiteDepthMode L R n x j t = ρ • a := by
    have h := recovered_dirichlet_depth L n hn x hz.evolution hz.boundary hz.gradient j t
    rw [map_smul] at h
    exact h.symm
  have hQ : ballDirichletFlux K R n y t j = q := by
    have h := BallLimit.extend_of_mem (modeBall (D + 1) R)
      ((ballOps K R (activeModes R n) n).flux (ballState K R n y t)) j.2
    exact h.trans (congrArg (fun Q : ModeArray (modeBall (D + 1) R) (PhaseGrad (D + 1) m) => Q j) (hw.flux t).symm)
  have hCQ : rotatedContract n ω j (fun s => ballDirichletFlux K R n y s j) t = ρ • phaseContract ω q := by
    rw [← phaseContractCLM_apply ω q]
    exact congrArg (fun Q : PhaseGrad (D + 1) m => ρ • phaseContractCLM ω Q) hQ
  calc
    _ = inner ℂ (ρ • a) (ρ • phaseContract ω q) := congrArg₂ (inner ℂ) hD hCQ
    _ = _ := phaseRotation_inner n j t _ _

public theorem finite_green_integral_eq {D m R : ℕ} {k : PhaseMode (D + 1)}
    {L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m)}
    {x y : PhaseSeq (D + 1) (PhaseVec (Fin m))} (hn : ‖direction k‖ = 1)
    {z w : ℝ → ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m)) ×
      ModeArray (nonzeroModes (D + 1) R) (PhaseVec (Fin m))}
    (hz : FiniteDirichletState L k x z) (hw : FiniteDirichletState (ContinuousLinearMap.adjoint L) k y w)
    (ω : Point (D + 1))
    (h₁ : ∀ j, IntegrableOn
      (finiteCrossMode (ContinuousLinearMap.adjoint L) L R (direction k) ω y x j) (Ioi 0))
    (h₂ : ∀ j, IntegrableOn
      (finiteCrossMode L (ContinuousLinearMap.adjoint L) R (direction k) ω x y j) (Ioi 0)) :
    (-∫ t in Ioi (0 : ℝ), mixedIntegrand (ballOps L R (nonzeroModes (D + 1) R) (direction k))
      (ballOps (ContinuousLinearMap.adjoint L) R (nonzeroModes (D + 1) R) (direction k))
      (normalArray ω) (z t) (w t)).re =
    -(∑' j, ∫ t in Ioi (0 : ℝ), finiteGreenMode L R (direction k) ω x y j t) := by
  let n := direction k
  let K := ContinuousLinearMap.adjoint L
  let o := ballOps L R (nonzeroModes (D + 1) R) n
  let p := ballOps K R (nonzeroModes (D + 1) R) n
  let g := fun t => mixedIntegrand o p (normalArray ω) (z t) (w t)
  let T := modeBall (D + 1) R
  have hId (t : ℝ) :
      g t = ∑ j : T, (finiteCrossMode K L R n ω y x j t +
        (starRingEnd ℂ) (finiteCrossMode L K R n ω x y j t)) := by
    change inner ℂ (normalArray ω (fixedDepth p (w t))) (o.flux (z t)) +
      inner ℂ (p.flux (w t)) (normalArray ω (fixedDepth o (z t))) = _
    rw [← inner_conj_symm (𝕜 := ℂ) (p.flux (w t)) (normalArray ω (fixedDepth o (z t))),
      normalArray_inner_modes, normalArray_inner_modes, map_sum (starRingEnd ℂ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg₂ (· + ·) (finiteCrossMode_eq hn hw hz ω j t).symm
      (congrArg (starRingEnd ℂ) (finiteCrossMode_eq hn hz hw ω j t).symm)
  have hg : IntegrableOn g (Ioi 0) := by
    rw [funext hId]
    exact integrable_finsetSum _ fun j _ => (h₁ j).add (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (h₂ j))
  have hre (t : ℝ) : (Complex.reCLM (g t)) = ∑ j : T, finiteGreenMode L R n ω x y j t := by
    rw [hId, Complex.reCLM_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.add_re, Complex.conj_re]
    rfl
  change (-∫ t in Ioi (0 : ℝ), g t).re = _
  rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hg]
  simp_rw [hre]
  congr 1
  rw [tsum_eq_sum (s := T)]
  · rw [← Finset.sum_attach T (fun j => ∫ t in Ioi (0 : ℝ), finiteGreenMode L R n ω x y j t),
      Finset.attach_eq_univ, integral_finsetSum]
    intro j _
    exact (Complex.reCLM.integrable_comp (h₁ j)).add (Complex.reCLM.integrable_comp (h₂ j))
  · intro j hj
    have hzj : finiteGreenMode L R n ω x y j = (0 : ℝ → ℝ) :=
      funext (finiteGreenMode_off L R n ω x y hj)
    exact (congrArg (fun g : ℝ → ℝ => ∫ t in Ioi (0 : ℝ), g t) hzj).trans
      (integral_zero' ℝ ℝ (μ := volume.restrict (Ioi (0 : ℝ))))

end BoundaryLayers.ConeGreen
