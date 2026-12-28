/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.RationalLimit.Recovery
import BoundaryLayers.Proofs.Lift.ForcedProfiles.Assembly
import BoundaryLayers.Proofs.Lift.EnergyCore.Main
import BoundaryLayers.Proofs.Lift.SmoothRepresentative.Recovery
import BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Lift.ForcedProfiles.ForcedProfiles
import all BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve
import BoundaryLayers.Proofs.Rate.Classical.RateCoefficientFinite

/-! Conormal solvability before tail normalization. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers.RationalLimit

variable {d m : ℕ}

public theorem conormal_exists (hd : 2 ≤ d) {ell : ℝ} {A : Coeff d m}
    (hA : SmoothCoefficients A) (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0)
    {w : Fin d → Fin d → Field d m} (hw : ∀ i j, TorusSmooth (w i j)) :
    ∃ v : LiftFunction d m, LiftClass (direction k) v ∧ LiftEquation A (direction k) v ∧
      Integrable (fun θ => v (θ,0)) (torus d) ∧ average (fun θ => v (θ,0)) = 0 ∧
      ∀ θ, (∑ i, direction k i • liftFlux A (direction k) v i (θ,0)) =
        liftTangentDatum (direction k) w θ := by
  let n := direction k
  have hn : ‖n‖ = 1 := direction_norm hk
  obtain ⟨_, _, hZ⟩ := LiftTangentExtension.proof d m
  obtain ⟨Z, hZD, _, hZdiv, hZface, _⟩ := hZ n hn w hw
  obtain ⟨M, hM, hbd⟩ := RateCoefficientFinite.proof A 0 hA
  obtain ⟨Cp, hCp, hp⟩ := LiftEnergyPhase.proof d 0 hd m ell M he.1 hM.le
  obtain ⟨_, _, hd'⟩ := LiftEnergyNormal.proof d 0 hd m ell M Cp he.1 hM.le hCp.le
  let hZp := stack_mem hZD
  obtain ⟨W, hW, _, _⟩ := LiftEnergySolve.proof d m .conormal A ell hA he n (hZp.toLp _)
  obtain ⟨J, hJ0, hJ, hJb⟩ := hp A he hA hbd .conormal n Z hZD hZp W hW
  obtain ⟨K, hK0, hK, _⟩ := hd' A he hA hbd .conormal n hn Z hZD hZp W hW J hJ0 hJ hJb
  obtain ⟨F, hF, hrep⟩ := LiftEnergySmooth.proof d m K hK
  let hFp := stack_mem hF
  have hFW : hFp.toLp (liftStack F) = W := by
    apply Lp.ext
    exact hFp.coeFn_toLp.trans (by simpa only [liftDerivs, hK0] using hrep [])
  have hWF : LiftEnergyEq .conormal A n (hZp.toLp _) (hFp.toLp _) := by rwa [hFW]
  obtain ⟨v, hv, hgrad, hint, havg⟩ := recover_conormal hk F hF hFp hWF.1
  obtain ⟨heqn, hface⟩ := (LiftEnergyStrong.proof d m .conormal A n hA hn Z F
    hZD hF hZp hFp hWF.1).mp hWF
  let Q := fun i z => vec fun α => liftAct A n (liftStack F) z (i, α) - Z i z α
  have hq (i : Fin d) : EqOn (fun z => liftFlux A n v i z - Z i z) (Q i) (cylinder d) := by
    intro z hz
    apply PiLp.ext
    intro α
    change (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * liftDeriv n j v z β) - Z i z α =
      (∑ j, ∑ β, A (z.1-z.2 • n) i j α β * F j z β) - Z i z α
    have hgrad' (j : Fin d) : liftDeriv n j v z = F j z := hgrad j z.1 z.2 hz
    simp only [hgrad']
  refine ⟨v, hv, ?_, hint, havg, ?_⟩
  · intro θ t ht
    have heq := heqn θ t ht
    have hder (i : Fin d) : liftDeriv n i (Q i) (θ,t) =
        liftDeriv n i (liftFlux A n v i) (θ,t) - liftDeriv n i (Z i) (θ,t) := by
      unfold liftDeriv
      rw [← (openEq (hq i) (z := (θ,t)) ht).fderiv_eq,
        fderiv_fun_sub
          (diffOnCylinder (DataComparisonAux.flux_smooth hA n ⟨hv.1, hv.2.1⟩ i).smooth ht.le)
          (diffOnCylinder (hZD i).1 ht.le)]
      rfl
    rwa [Finset.sum_congr rfl (fun i _ => hder i), Finset.sum_sub_distrib, hZdiv θ t ht,
      sub_zero] at heq
  · intro θ
    have h := hface rfl θ
    have he : (∑ i, n i • (liftFlux A n v i (θ,0) - Z i (θ,0))) = ∑ i, n i • Q i (θ,0) :=
      Finset.sum_congr rfl (fun i _ => congrArg (n i • ·)
        (hq i (show (θ, (0 : ℝ)) ∈ cylinder d from (le_rfl : (0 : ℝ) ≤ 0))))
    rw [← he, show (∑ i, n i • (liftFlux A n v i (θ,0) - Z i (θ,0))) =
        (∑ i, n i • liftFlux A n v i (θ,0)) - ∑ i, n i • Z i (θ,0) by
      simp only [smul_sub, Finset.sum_sub_distrib], hZface θ, sub_eq_zero] at h
    exact h

end BoundaryLayers.RationalLimit
