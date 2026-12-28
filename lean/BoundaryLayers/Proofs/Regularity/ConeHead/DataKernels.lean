/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
public import BoundaryLayers.Defs.Main.Structure
import BoundaryLayers.Proofs.Regularity.Main
import BoundaryLayers.Proofs.Regularity.Outputs.Main
import BoundaryLayers.Proofs.Regularity.Series.Main
import BoundaryLayers.Proofs.Regularity.BallLimit.Cauchy
import BoundaryLayers.Proofs.Regularity.KernelTools.Synthesis
import BoundaryLayers.Proofs.Regularity.KernelTools.Algebra
import all BoundaryLayers.Proofs.Regularity.KernelDirichlet.Main
import all BoundaryLayers.Proofs.Regularity.KernelNeumann.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Lift.EnergyCore.EnergyCore
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import BoundaryLayers.Proofs.Dio.InverseMomentAndSampling.Main
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns
import BoundaryLayers.Proofs.Trace.AveragedL2PhasePairing.PhasePair
import all BoundaryLayers.Proofs.Regularity.Points.Means
import BoundaryLayers.Proofs.Regularity.Points.Kernel
import BoundaryLayers.Proofs.Regularity.Charts.Main

/-! The kernels and flux potentials for the boundary data. -/

open Set MeasureTheory
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeHead

variable {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m} {χ χstar : Corrector (D + 1) m}
  {H : Tensor (D + 1) m} {Ω : Domain (D + 1)}

private theorem outputs : RegOutputs.Stmt :=
  RegOutputs.of_inputs RegBallPole.proof RegBallCauchy.proof RegBallBound.proof RegSeries.proof

public theorem dirichlet_kernel (hD : 1 ≤ D) (hm : 0 < m) (hA : Elliptic ell A)
    (hs : SmoothCoefficients A) (hc : HasCells A χ χstar H) :
    ∃ C e K₀ B K, IsFrame e ∧ KernelSeries C e K₀ B K ∧
      ∀ n V, Diophantine n → DirichletLayers A χstar n V → ∀ t,
        K n t = vec fun a : Fin m × Fin m => dirichletMultiplier A H χstar V n t a.1 a.2 := by
  choose M _ hM using finiteCoefficient hs
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨C, hC⟩ := RegKernelDirichlet.of_inputs outputs RegSynthesis.proof RegKernelAlgebra.proof
    D m ell M hD hm hA.1
  obtain ⟨K₀, B, K, hK, hval⟩ := hC A χ χstar H e hs hA hM hc he
  exact ⟨C, e, K₀, B, K, he, hK, hval⟩

public theorem neumann_kernel (hD : 1 ≤ D) (hm : 0 < m) (hA : Elliptic ell A)
    (hs : SmoothCoefficients A) (hc : HasCells A χ χstar H) :
    ∃ C e K₀ B K, IsFrame e ∧ KernelSeries C e K₀ B K ∧
      ∀ n V, NeumannLayers A H χstar n V → ∀ t,
        K n t = vec fun a : NeumannIndex (D + 1) m × NeumannIndex (D + 1) m =>
          ∑ β, neumannPrefactor H n a.1.1 a.1.2.2 β *
            fderiv ℝ (fun y => affine a.1.2.1 β y + χstar a.1.2.1 β y + V a.1.2.1 β (y, 0)) t
              (tangent n a.2.1 a.2.2.1) a.2.2.2 := by
  choose M _ hM using finiteCoefficient hs
  obtain ⟨e, he⟩ := exists_frame D
  obtain ⟨C, hC⟩ := RegKernelNeumann.of_inputs outputs RegSynthesis.proof RegKernelAlgebra.proof
    D m ell M hD hm hA.1
  obtain ⟨K₀, B, K, hK, hval⟩ := hC A χ χstar H e hs hA hM hc he
  exact ⟨C, e, K₀, B, K, he, hK, hval⟩

public theorem neumann_potentials (hs : SmoothCoefficients A) (hc : HasCells A χ χstar H) :
    ∃ b : Fin (D + 1) → Fin m → Fin (D + 1) → Fin (D + 1) → Field (D + 1) m,
      (∀ l β i j, TorusSmooth (b l β i j)) ∧
      (∀ l β n, liftTangentDatum n (b l β) = neumannLiftDatum A H χstar n l β) := by
  obtain ⟨_, _, hΦ⟩ := CellFluxPotential.proof (D + 1) m
  have hadj := (CellAdjointCoefficients.proof (D + 1) m 1 A).2.1 hs
  obtain ⟨Φ, hΦs, _⟩ := hΦ (adjoint A) χstar hadj hc.2.1
  refine ⟨fun l β i j t => (-1 / 2 : ℝ) • Φ j i l β t, ?_, fun l β n => ?_⟩
  · intro l β i j
    exact ⟨(hΦs.1 j i l β).1.const_smul _, fun t z =>
      congrArg ((-1 / 2 : ℝ) • ·) ((hΦs.1 j i l β).2.1 t z)⟩
  · exact KernelNeumann.primitive hc hΦs n l β

public theorem dirichlet_kernel_ae (hD : 1 ≤ D) {g : BoundaryInput (D + 1) (Fin m)}
    {gbar : Field (D + 1) m} {K : Point (D + 1) → Point (D + 1) → Vec (Fin m × Fin m)}
    (hData : DirichletData Ω A H χstar g gbar)
    (hK : ∀ n V, Diophantine n → DirichletLayers A χstar n V → ∀ t,
      K n t = vec fun a : Fin m × Fin m => dirichletMultiplier A H χstar V n t a.1 a.2) :
    gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x := by
  have hDio := (DioBoundaryTail.proof (by omega : 2 ≤ D + 1) Ω).2.1
  filter_upwards [ae_on_boundary Ω, hDio] with x hx hn
  obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2 x hx
  refine hAvg.trans (kernelMean_eq_average hInt fun t i => ?_).symm
  rw [hK _ V hn.2 hV t]
  rfl

public theorem neumann_kernel_ae {g : BoundaryInput (D + 1) (NeumannIndex (D + 1) m)}
    {gbar : Point (D + 1) → Vec (NeumannIndex (D + 1) m)}
    {K : Point (D + 1) → Point (D + 1) → Vec (NeumannIndex (D + 1) m × NeumannIndex (D + 1) m)}
    (hData : NeumannData Ω A H χstar g gbar)
    (hK : ∀ n V, NeumannLayers A H χstar n V → ∀ t,
      K n t = vec fun a : NeumannIndex (D + 1) m × NeumannIndex (D + 1) m =>
        ∑ β, neumannPrefactor H n a.1.1 a.1.2.2 β *
          fderiv ℝ (fun y => affine a.1.2.1 β y + χstar a.1.2.1 β y + V a.1.2.1 β (y, 0)) t
            (tangent n a.2.1 a.2.2.1) a.2.2.2) :
    gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x := by
  filter_upwards [ae_on_boundary Ω, hData.2.1] with x hx hn
  obtain ⟨_, V, hV, hInt, hAvg⟩ := hData.2.2 x hx hn
  obtain ⟨hIntegrable, hMean⟩ :=
    TraceNeumannKernelFormula.proof χstar H V (Ω.normal x) (fun t => g (x, t)) hInt
  refine (PiLp.ext fun (j, k, γ) => hAvg j k γ).trans
    (hMean.symm.trans (kernelMean_eq_average hIntegrable fun t i => ?_).symm)
  rw [hK _ V hV t]
  rfl

private theorem phase_product_continuous {ι : Type} [Fintype ι]
    {g : BoundaryInput (D + 1) ι} {K : Point (D + 1) → Point (D + 1) → Vec (ι × ι)}
    (hKc : ContinuousOn (Function.uncurry K) ({n : Point (D + 1) | ‖n‖ = 1} ×ˢ univ))
    (hg : SmoothDatum g) :
    ContinuousOn (fun z : Point (D + 1) × Point (D + 1) =>
      LocalForm.matrixContract (K (Ω.normal z.1) z.2) (g z)) (boundary Ω ×ˢ univ) := by
  let S := boundary Ω ×ˢ (univ : Set (Point (D + 1)))
  obtain ⟨_, _, _, hunit⟩ := Ω.definingFunction
  obtain ⟨U, _, hU, hns⟩ := Ω.smoothNormal
  suffices ContinuousOn (fun z : Point (D + 1) × Point (D + 1) =>
      LocalForm.matrixContract (K (Ω.normal z.1) z.2) (g z)) S from this
  refine ?_
  ·
    have hn : ContinuousOn (Ω.normal ∘ Prod.fst) S :=
      (hns.continuousOn.mono hU).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hpair := hn.prodMk (continuous_snd.continuousOn :
      ContinuousOn (Prod.snd : Point (D + 1) × Point (D + 1) → Point (D + 1)) (boundary Ω ×ˢ univ))
    have hK' := hKc.comp hpair (fun z hz => ⟨(hunit z.1 hz.1).2.1, trivial⟩)
    exact (LocalForm.matrixContract.continuous.comp_continuousOn hK').clm_apply hg.1.continuous.continuousOn

public theorem kernel_representation {ι : Type} [Fintype ι]
    {g : BoundaryInput (D + 1) ι} {gbar v : Point (D + 1) → Vec ι}
    {C e K₀ B K} (hD : 1 ≤ D) (he : IsFrame e) (hK : KernelSeries (W := Vec (ι × ι)) C e K₀ B K)
    (hg : SmoothDatum g) (hv : ContinuousDatum Ω gbar v)
    (hEq : gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x) :
    ∀ x ∈ boundary Ω, v x = kernelMean K g (Ω.normal x) x := by
  let F (x t : Point (D + 1)) := LocalForm.matrixContract (K (Ω.normal x) t) (g (x, t))
  have hF : ContinuousOn (Function.uncurry F) (boundary Ω ×ˢ univ) :=
    phase_product_continuous (PointExpansion.kernelSeries_continuous he hK) hg
  have hcompact : IsCompact (boundary Ω) := Metric.isCompact_of_isClosed_isBounded
    isClosed_frontier (Ω.bounded.closure.subset frontier_subset_closure)
  have hmean (x : Point (D + 1)) (hx : x ∈ boundary Ω) :
      kernelMean K g (Ω.normal x) x = average (F x) := by
    have hc : Continuous (F x) := PointExpansion.continuous_phase hF hx
    have hi : Integrable (F x) (torus (D + 1)) := PointExpansion.phase_integrable hc
    exact kernelMean_eq_average hi (fun _ _ => rfl)
  have hw : ContinuousDatum Ω gbar (fun x => average (F x)) := by
    refine ⟨PointExpansion.continuousOn_average hcompact hF, ?_⟩
    filter_upwards [hEq, ae_on_boundary Ω] with x hx hxb
    exact (hmean x hxb).symm.trans hx.symm
  exact fun x hx => ((RegCharts.proof D Ω hD).2.2 ι gbar v _ hv hw hx).trans (hmean x hx).symm

public theorem diophantine_dense_in_chart {U : Set (Point D)}
    {ψ : Point D → Point (D + 1)} (hD : 1 ≤ D) (hψ : BoundaryChart Ω U ψ) :
    U ⊆ closure {y | Diophantine (Ω.normal (ψ y))} := by
  have hDio := (DioBoundaryTail.proof (by omega : 2 ≤ D + 1) Ω).2.1.mono fun _ h => h.2
  obtain ⟨c, _, hsample⟩ := DioGoodSample.proof (by omega : 2 ≤ D + 1) Ω
  intro y hy
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let W := U ∩ Metric.ball y ε
  have hyW : y ∈ W := ⟨hy, Metric.mem_ball_self hε⟩
  have hW : BoundaryChart Ω W ψ :=
    ⟨hψ.isOpen.inter Metric.isOpen_ball, hψ.smooth.mono inter_subset_left,
      fun _ hz => hψ.mapsTo _ hz.1, hψ.injOn.mono inter_subset_left,
      fun _ hz => hψ.immersion _ hz.1⟩
  have himg := chart_image_mem_nhds hD RegCharts.proof hW hyW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp himg
  obtain ⟨x, hx, hxd, _⟩ := hsample {x | Diophantine (Ω.normal x)} hDio (ψ y)
    (hψ.mapsTo _ hy) (min δ 1) (lt_min hδ zero_lt_one) (min_le_right _ _)
  have hxball : x ∈ Metric.ball (ψ y) δ := by
    rw [Metric.mem_ball, dist_comm]
    exact hxd.trans_le (min_le_left _ _)
  obtain ⟨z, hz, rfl⟩ := hball ⟨hxball, hx.1⟩
  exact ⟨z, hx.2, by rw [dist_comm]; exact Metric.mem_ball.mp hz.2⟩

end BoundaryLayers.ConeHead
