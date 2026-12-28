/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Cones
import BoundaryLayers.Proofs.Regularity.NeumannTrace.ModalBounds
import all BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import all BoundaryLayers.Proofs.Lift.TailEnergy.TailAux

/-! The boundary trace of Neumann layers near a rational normal. -/

noncomputable section

namespace BoundaryLayers

open NeumannTrace SlowSolutionProof

public theorem ConeTrace.Neumann.main : ConeTrace.Neumann.Stmt := by
  intro D m ell A χ χstar H g k hD he hA hcell hg hk
  let ν := direction k
  let d := D + 1
  obtain ⟨J, v₀, hJ, hv₀, hmodal⟩ := output_modes hD he hA hcell hg hk
  obtain ⟨_, _, heH, _⟩ := hcell.2.2.2.2.2.2.2.2
  let a (ω : Point d) := extendSlow k (traceMode H k J ω)
  let Φ (ω : Point d) (y : Point d) := realVector (synthesize (a ω) y)
  refine ⟨J, v₀, hJ, hv₀, Φ, ?_, ?_⟩
  · intro ω hw hνw
    exact ⟨(correction heH hk hJ.1 hw hνw).1, (correction heH hk hJ.1 hw hνw).2.1⟩
  · intro s
    obtain ⟨B, hB, hB'⟩ := hmodal (s + d + 2)
    obtain ⟨M, _, hM⟩ := traceMode_rapid heH hk hJ.1 (d + 2)
    let S : ℝ := ∑' j : PhaseMode d, ((1 + ‖lattice j‖) ^ (d + 2))⁻¹
    have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
    refine ⟨B * (2 * Real.pi) ^ s * S, ?_⟩
    intro ω r v hw hνw hr hr' hd hv i hi θ
    have ha : Summable (fun j => ‖a ω j‖) :=
      ((KernelTools.summable_weight_inv d).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _)
        (hM ω hw hνw)
    have hf := TailAux.sliceSmooth hv.1.1 hv.1.2.1 (le_refl (0 : ℝ))
    have hf₀ := TailAux.sliceSmooth hv₀.1.1 hv₀.1.2.1 (le_refl (0 : ℝ))
    have hrB := hB' ω r v hw hνw hr hr' hd hv
    have hp := phase_error hf hf₀ (a ω) ha (correction heH hk hJ.1 hw hνw).2.2
      (by positivity : 0 ≤ B * r) hrB i hi θ
    refine hp.trans ?_
    change B * r * (2 * Real.pi) ^ i * S ≤ B * (2 * Real.pi) ^ s * S * r
    calc
      _ ≤ B * r * (2 * Real.pi) ^ s * S := by
        gcongr
        linarith [Real.pi_gt_three]
      _ = _ := by ring

end BoundaryLayers
