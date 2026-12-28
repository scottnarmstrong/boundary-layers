/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.Family
public import BoundaryLayers.Defs.Lift.Boundary
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Regularity.ConeGreen.Mixed
import all BoundaryLayers.Proofs.Regularity.ConeSum.NeumannPair
import all BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier
import BoundaryLayers.Proofs.Regularity.BallLimit.Arrays
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiating the normal-dependent prescribed Neumann datum in finite modes. -/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open Ball BallSlope ConeGreen ContinuousLinearMap

variable {d m R : ℕ}
variable {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}

private theorem datum_fourier_projected (n : Point d) {g : Fin d → Fin d → Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) (j : PhaseMode d) :
    Complex.I • phaseContract (project n (phaseFreq j)) (tangentArray n g j) =
      phaseSlice (liftTangentDatum n g) j := by
  rw [ConeSum.contract_tangent]
  symm
  apply PiLp.ext
  intro α
  simp only [phaseSlice, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp,
    smul_eq_mul]
  rw [← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) =>
      tangent_component (hg i l) (tangent n i l) α j))]
  unfold liftTangentDatum cellCoeff average
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    intro l _
    exact tangent_integrable (hg i l) (tangent n i l) α j
  · intro i _
    exact integrable_finsetSum _ fun l _ =>
      tangent_integrable (hg i l) (tangent n i l) α j

private theorem datum_fourier (n : Point d) {g : Fin d → Fin d → Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) (j : PhaseMode d) :
    Complex.I • phaseContract (phaseFreq (j : PhaseMode d)) (tangentArray n g j) =
      phaseSlice (liftTangentDatum n g) j := by
  rw [← datum_fourier_projected n hg j]
  congr 1
  have hC (a : Point d) (x : PhaseGrad d m) :
      phaseContractCLM a x = phaseContract a x := phaseContractCLM_apply _ _
  unfold tangentArray
  simp_rw [← hC, map_sum]
  simp_rw [hC, ConeSum.contract_normal, ConeSum.tangent_dot_project]

public theorem datum_zero_mode (n : Point d) {g : Fin d → Fin d → Field d m}
    (hg : ∀ i j, TorusSmooth (g i j)) : phaseSlice (liftTangentDatum n g) 0 = 0 := by
  rw [← datum_fourier n hg, Ball.phaseFreq_zero]
  have hz (z : PhaseGrad d m) : phaseContract (0 : Point d) z = 0 := by
    ext i
    simp [phaseContract]
  rw [hz, smul_zero]

private theorem neumannDatum_mode (n : Point d) (z : PhaseSeq d (PhaseGrad d m))
    (j : nonzeroModes d R) :
    neumannDatum (R := R) (nonzeroModes d R) n L z j =
      Complex.I • phaseContract (project n (phaseFreq (j : PhaseMode d))) (z j) := by
  unfold neumannDatum
  rw [PiLp.neg_apply, adjoint_ball_tangent n L (nonzeroModes_subset _ _),
    Ball.restrict_apply, neg_smul, neg_neg]

@[expose] public def datumModes (R : ℕ) (b : Field d m) : ModeArray (nonzeroModes d R) (PhaseVec (Fin m)) :=
  WithLp.toLp 2 (fun j => phaseSlice b j)

/-- The fixed-array change of the datum and the change of the input array together give the derivative of the prescribed flux. -/
public theorem datum_derivative_add
    (Z : Point d →L[ℝ] PhaseSeq d (PhaseGrad d m))
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    (hZ : ∀ n j, Z n j = tangentArray n g j)
    {ν w : Point d} (hν : ‖ν‖ = 1) (hw : ‖w‖ = 1) (ho : inner ℝ ν w = 0)
    (hd : DifferentiableAt ℝ (fun n => neumannDatum (R := R) (nonzeroModes d R) (unitNormal n) L (Z ν)) ν) :
    fderiv ℝ (fun n => neumannDatum (R := R) (nonzeroModes d R) (unitNormal n) L (Z ν)) ν w +
      neumannDatum (R := R) (nonzeroModes d R) ν L (Z w) = datumModes R (liftTangentDatum w g) := by
  apply PiLp.ext
  intro j
  let n := nearPoint ν w
  let f := fun n => neumannDatum (R := R) (nonzeroModes d R) (unitNormal n) L (Z ν)
  let P := Complex.I • phaseContractCLM (m := m) (phaseFreq (j : PhaseMode d))
  let T := fun r => Complex.I • phaseContractCLM (m := m) (project (n r) (phaseFreq (j : PhaseMode d)))
  let ev := lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseGrad d m) 2 j
  let Zj := (ev.restrictScalars ℝ).comp Z
  have hZj (p : Point d) : Zj p = Z p j := rfl
  let ef := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : nonzeroModes d R => PhaseVec (Fin m)) j).restrictScalars ℝ
  have hz : Tendsto (fun r : ℝ => r⁻¹ • (Zj (n r) - Zj ν)) (𝓝[>] 0) (𝓝 (Zj w)) := by
    simpa only [Function.comp_def, n, map_smul, map_sub] using
      (Zj.continuous.tendsto w).comp (nearPoint_secant ν w)
  have hfull : Tendsto (fun r : ℝ => r⁻¹ • (P (Zj (n r)) - P (Zj ν))) (𝓝[>] 0) (𝓝 (P (Zj w))) := by
    simpa only [Function.comp_def, n, map_smul_of_tower, map_sub] using
      (P.continuous.tendsto (Zj w)).comp hz
  have hfix' : HasDerivAt (fun r => ef (f (n r))) (ef (fderiv ℝ f ν w)) 0 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (nearPoint_deriv ν w) (nearPoint_zero ν w).symm
    exact ef.hasFDerivAt.comp_hasDerivAt 0 h
  have hfix : Tendsto (fun r : ℝ => r⁻¹ • (ef (f (n r)) - ef (f ν))) (𝓝[>] 0)
      (𝓝 (ef (fderiv ℝ f ν w))) := by
    simpa only [zero_add, n, nearPoint_zero] using hfix'.tendsto_slope_zero_right
  have hnr : Tendsto n (𝓝[>] 0) (𝓝 ν) := by
    have hc := (nearPoint_deriv ν w).continuousAt
    rw [ContinuousAt, nearPoint_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hdir : Tendsto (fun r => project (n r) (phaseFreq (j : PhaseMode d))) (𝓝[>] 0) (𝓝 (project ν (phaseFreq (j : PhaseMode d)))) := by
    have hp : Continuous (fun a : Point d => project a (phaseFreq (j : PhaseMode d))) := by unfold project; fun_prop
    exact (hp.tendsto ν).comp hnr
  have hvar : Tendsto (fun r => T r (r⁻¹ • (Zj (n r) - Zj ν))) (𝓝[>] 0)
      (𝓝 (neumannDatum (R := R) (nonzeroModes d R) ν L (Z w) j)) := by
    have h := continuous_phaseContract.continuousAt.tendsto.comp (hdir.prodMk_nhds hz)
    have h' := h.const_smul Complex.I
    rw [neumannDatum_mode]
    simpa only [T, smul_apply, phaseContractCLM_apply, Function.comp_def, hZj] using h'
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖n r‖ = 1 := by
    have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hr] with r hp hr
    exact nearPoint_unit hν hw ho (by rw [abs_of_pos hp]; exact hr.le)
  have hTd (r : ℝ) : T r (Zj (n r)) = P (Zj (n r)) := by
    change Complex.I • phaseContractCLM (project (n r) (phaseFreq (j : PhaseMode d))) (Z (n r) j) =
      Complex.I • phaseContractCLM (phaseFreq (j : PhaseMode d)) (Z (n r) j)
    rw [hZ, phaseContractCLM_apply, phaseContractCLM_apply, datum_fourier_projected _ hg, datum_fourier _ hg]
  have hbase : ef (f ν) = P (Zj ν) := by
    change neumannDatum (R := R) (nonzeroModes d R) (unitNormal ν) L (Z ν) j = _
    rw [unitNormal_unit hν, neumannDatum_mode]
    simpa only [T, P, Zj, n, nearPoint_zero, smul_apply, phaseContractCLM_apply, hZj]
      using hTd 0
  have hlim := (hfix.add hvar).congr' (show ∀ᶠ r : ℝ in 𝓝[>] 0,
      r⁻¹ • (ef (f (n r)) - ef (f ν)) + T r (r⁻¹ • (Zj (n r) - Zj ν)) =
        r⁻¹ • (P (Zj (n r)) - P (Zj ν)) from by
      filter_upwards [ht] with r hn
      have he : ef (f (n r)) = T r (Zj ν) := by
        change neumannDatum (R := R) (nonzeroModes d R) (unitNormal (n r)) L (Z ν) j = _
        rw [unitNormal_unit hn, neumannDatum_mode]
        simp only [T, smul_apply, hZj, phaseContractCLM_apply]
      rw [he, hbase, (T r).map_smul_of_tower, map_sub, ← smul_add, ← hTd r]
      congr 1
      abel)
  have heq := tendsto_nhds_unique hlim hfull
  simp only [P, smul_apply, phaseContractCLM_apply, hZj] at heq
  change ef (fderiv ℝ f ν w) + neumannDatum (R := R) (nonzeroModes d R) ν L (Z w) j =
    Complex.I • phaseContract (phaseFreq (j : PhaseMode d)) (Z w j) at heq
  rw [hZ, datum_fourier w hg] at heq
  change (fderiv ℝ f ν w) j + neumannDatum (R := R) (nonzeroModes d R) ν L (Z w) j =
    phaseSlice (liftTangentDatum w g) j at heq
  simpa only [PiLp.add_apply, datumModes] using heq

end BoundaryLayers.ConeGreenNeumann
