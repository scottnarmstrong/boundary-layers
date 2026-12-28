/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Defs.Regularity.Kernel
import BoundaryLayers.Proofs.Regularity.Main
import BoundaryLayers.Proofs.Regularity.BallLimit.Bound
import BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy
import BoundaryLayers.Proofs.Regularity.Series.Main
import BoundaryLayers.Proofs.Regularity.Outputs.Main
import BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import BoundaryLayers.Proofs.Regularity.KernelTools.Algebra
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Main
import BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair

/-! Kernel representations of the data. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers.PointExpansion

variable {D m : ℕ}

private theorem outputs : RegOutputs.Stmt :=
  RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof RegBallBound.proof RegSeries.proof

public theorem dirichlet_series (hD : 1 ≤ D) (hm : 0 < m)
    {Ω : Domain (D + 1)} {ell : ℝ} {A : Coeff (D + 1) m} {χ χstar H g gbar}
    (hell : Elliptic ell A) (hA : SmoothCoefficients A) (hCells : HasCells A χ χstar H)
    (hData : DirichletData Ω A H χstar g gbar) :
    ∃ C e K₀ B K, IsFrame e ∧ KernelSeries C e K₀ B K ∧
      gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x := by
  choose M _ hM using finiteCoefficient hA
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨C, hC⟩ := RegKernelDirichlet.of_inputs outputs RegSynthesis.proof RegKernelAlgebra.proof
    D m ell M hD hm hell.1
  obtain ⟨K₀, B, K, hK, hk⟩ := hC A χ χstar H e hA hell hM hCells he
  refine ⟨C, e, K₀, B, K, he, hK, ?_⟩
  have hDio := (DioBoundaryTail.proof (by omega : 2 ≤ D + 1) Ω).2.1
  filter_upwards [ae_on_boundary Ω, hDio] with x hx hn
  obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2 x hx
  refine hAvg.trans (kernelMean_eq_average hInt fun θ i => ?_).symm
  rw [hk _ V hn.2 hV θ]
  rfl

public theorem neumann_series (hD : 1 ≤ D) (hm : 0 < m)
    {Ω : Domain (D + 1)} {ell : ℝ} {A : Coeff (D + 1) m} {χ χstar H g gbar}
    (hell : Elliptic ell A) (hA : SmoothCoefficients A) (hCells : HasCells A χ χstar H)
    (hData : NeumannData Ω A H χstar g gbar) :
    ∃ C e K₀ B K, IsFrame e ∧ KernelSeries C e K₀ B K ∧
      gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x := by
  choose M _ hM using finiteCoefficient hA
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨C, hC⟩ := RegKernelNeumann.of_inputs outputs RegSynthesis.proof RegKernelAlgebra.proof
    D m ell M hD hm hell.1
  obtain ⟨K₀, B, K, hK, hk⟩ := hC A χ χstar H e hA hell hM hCells he
  refine ⟨C, e, K₀, B, K, he, hK, ?_⟩
  filter_upwards [ae_on_boundary Ω, hData.2.1] with x hx hn
  obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2.2 x hx hn
  obtain ⟨hIntegrable, hMean⟩ :=
    TraceNeumannKernelFormula.proof χstar H V (Ω.normal x) (fun θ => g (x, θ)) hInt
  refine (PiLp.ext fun (j, k, γ) => hAvg j k γ).trans
    (hMean.symm.trans (kernelMean_eq_average hIntegrable fun θ i => ?_).symm)
  rw [hk _ V hV θ]
  rfl

end BoundaryLayers.PointExpansion
