/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Structure
public import BoundaryLayers.Statements.Regularity.Kernel
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Regularity.Points.Kernel
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair

/-! The formulas for the homogenized boundary data with their kernels. -/

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

private theorem ae_on_boundary {d : ℕ} (Ω : Domain d) :
    ∀ᵐ x ∂surface Ω, x ∈ boundary Ω :=
  ae_restrict_mem isClosed_frontier.measurableSet

private theorem kernelMean_eq_average {d : ℕ} {ι : Type} [Fintype ι]
    {K : Point d → Point d → Vec (ι × ι)} {g : BoundaryInput d ι} {n x : Point d}
    {f : Point d → Vec ι} (hf : Integrable f (torus d))
    (h : ∀ θ i, f θ i = ∑ j, K n θ (i, j) * g (x, θ) j) :
    kernelMean K g n x = average f := by
  apply PiLp.ext
  intro i
  change average (fun θ => ∑ j, K n θ (i, j) * g (x, θ) j) = average f i
  rw [show (fun θ => ∑ j, K n θ (i, j) * g (x, θ) j) = fun θ => f θ i from
    funext fun θ => (h θ i).symm]
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).integral_comp_comm hf

private theorem kernel_continuousOn_sphere {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {C e K₀ B K} (he : IsFrame e) (hK : KernelSeries (D := D) (W := W) C e K₀ B K) :
    ContinuousOn (fun z : Point (D + 1) × Point (D + 1) => K z.1 z.2) (Metric.sphere 0 1 ×ˢ univ) :=
  (PointExpansion.kernelSeries_continuous he hK).mono fun z hz =>
    ⟨by simpa only [mem_ofPred_eq, mem_sphere_zero_iff_norm] using hz.1, mem_univ z.2⟩

/-- The Dirichlet kernel represents the effective data almost everywhere. -/
public theorem Structure.Dirichlet.of_inputs (h1 : RegDirichletKernel.Stmt) : Structure.Dirichlet.Stmt := by
  intro D m hD hm
  obtain ⟨r, hr⟩ := h1 D m hD hm
  refine ⟨r, fun ell => ?_⟩
  by_cases hell : 0 < ell
  · obtain ⟨C, hC⟩ := hr ell hell
    refine ⟨C, fun M A χ χstar H e hEll hSmooth hBound hCells hFrame => ?_⟩
    obtain ⟨K₀, B, K, hSeries, hKernel⟩ := hC M A χ χstar H e hSmooth hEll hBound hCells hFrame
    refine ⟨K₀, B, K, kernel_continuousOn_sphere hFrame hSeries, hSeries, fun Ω g gbar _ hData => ?_⟩
    have hDio := (DioBoundaryTail.proof (by omega : 2 ≤ D + 1) Ω).2.1
    filter_upwards [ae_on_boundary Ω, hDio] with x hx hn
    obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2 x hx
    refine hAvg.trans (kernelMean_eq_average hInt fun θ i => ?_).symm
    rw [hKernel _ V hn.2 hV θ]
    rfl
  · exact ⟨0, fun _ _ _ _ _ _ hEll => (hell hEll.1).elim⟩

/-- The Neumann kernel represents the effective array almost everywhere. -/
public theorem Structure.Neumann.of_inputs (h2 : RegNeumannKernel.Stmt) : Structure.Neumann.Stmt := by
  intro D m hD hm
  obtain ⟨r, hr⟩ := h2 D m hD hm
  refine ⟨r, fun ell => ?_⟩
  by_cases hell : 0 < ell
  · obtain ⟨C, hC⟩ := hr ell hell
    refine ⟨C, fun M A χ χstar H e hEll hSmooth hBound hCells hFrame => ?_⟩
    obtain ⟨K₀, B, K, hSeries, hKernel⟩ := hC M A χ χstar H e hSmooth hEll hBound hCells hFrame
    refine ⟨K₀, B, K, kernel_continuousOn_sphere hFrame hSeries, hSeries, fun Ω g gbar _ hData => ?_⟩
    filter_upwards [ae_on_boundary Ω, hData.2.1] with x hx hn
    obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2.2 x hx hn
    obtain ⟨hIntegrable, hMean⟩ :=
      TraceNeumannKernelFormula.proof χstar H V (Ω.normal x) (fun θ => g (x, θ)) hInt
    refine (PiLp.ext fun (j, k, γ) => hAvg j k γ).trans
      (hMean.symm.trans (kernelMean_eq_average hIntegrable fun θ i => ?_).symm)
    rw [hKernel _ V hV θ]
    rfl
  · exact ⟨0, fun _ _ _ _ _ _ hEll => (hell hEll.1).elim⟩

end BoundaryLayers
