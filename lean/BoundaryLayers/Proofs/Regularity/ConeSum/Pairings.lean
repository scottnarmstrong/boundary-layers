/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeSum.Common
public import BoundaryLayers.Statements.Regularity.Limit
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Lift.VariationalTests.Assembly
import BoundaryLayers.Proofs.Regularity.KernelDirichlet.Phase
import BoundaryLayers.Proofs.Regularity.Outputs.Diag
import all BoundaryLayers.Proofs.Phase.WeightedPhasePairings.SlicePair
import all BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.WeightedEnergy
import all BoundaryLayers.Proofs.Lift.VariationalTests.VariationalTests

/-! The physical face pairing and the rational Dirichlet limit. -/

noncomputable section

open Filter MeasureTheory Set Topology

namespace BoundaryLayers.ConeSum

variable {d m : ℕ}

/-- A smooth real slice has a square-summable spectrum of every order. -/
public theorem smoothArray {ι : Type} [Fintype ι] {f : Point d → Vec ι} (hf : TorusSmooth f) :
    ∃ x : PhaseSeq d (PhaseVec ι), (∀ k, x k = phaseSlice f k) ∧
      ∀ s : ℕ, ModeSobolev s x := by
  have h := (PhaseSpectrumParseval.proof f hf).2.2
  obtain ⟨x, hx, _⟩ := h 1 0 one_pos
  have hx' (k : PhaseMode d) : x k = phaseSlice f k := by
    simpa only [phaseWeight, zpow_zero, one_smul] using hx k
  refine ⟨x, hx', fun s => ?_⟩
  obtain ⟨xs, hxs, _⟩ := h 1 s one_pos
  simpa only [ModeSobolev, hx'] using sq_summable hxs

/-- Parseval for the real part of the Hilbert space pairing. -/
public theorem realPair {ι : Type} [Fintype ι]
    {f g : Point d → Vec ι} (hf : TorusSmooth f) (hg : TorusSmooth g)
    {x y : PhaseSeq d (PhaseVec ι)} (hx : ∀ k, x k = phaseSlice f k)
    (hy : ∀ k, y k = phaseSlice g k) :
    (inner ℂ x y).re = phasePair f g := by
  have hs := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) x y)
  apply hs.unique
  simpa only [Complex.reCLM_apply, hx, hy] using block_parseval_pair f g hf hg

/-- The limit of the finite flux pairing is the given layer's phase average. -/
public theorem dirichletPair {ell : ℝ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    {f f' : Field d m} {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {x y T : PhaseSeq d (PhaseVec (Fin m))}
    (hd : 2 ≤ d) (he : Elliptic ell A) (hs : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : Diophantine n) (hf : TorusSmooth f) (hf' : TorusSmooth f')
    (hv : DirichletLift A n f v)
    (hx : ∀ k, x k = phaseSlice f k) (hy : ∀ k, y k = phaseSlice f' k)
    (hT : Tendsto (fun R : ℕ => ballFlux L R n x) atTop (𝓝 T)) :
    (inner ℂ y T).re = phasePair f' (traceFlux A n v) :=
  realPair hf' (PhaseFaceJet.proof A n v hs hv.1).1 hy
    (KernelDirichlet.phase_limit hd he hs hL hn ⟨hf, hv⟩ hx hT)

/-- The rational Dirichlet tail is independent of the lift used to identify it. -/
public theorem dirichletLimitUnique {ell : ℝ} {A : Coeff d m} {n : Point d}
    (he : Elliptic ell A) (hs : SmoothCoefficients A) (hn : ‖n‖ = 1)
    {f φ ψ : Field d m} (hφ : LayerLimit A n f φ) (hψ : LayerLimit A n f ψ) :
    φ = ψ := by
  obtain ⟨_, v, hv, hvlim⟩ := hφ
  obtain ⟨_, w, hw, hwlim⟩ := hψ
  let G : Fin d → LiftFunction d m := fun _ => 0
  have hF {u} (hu : DirichletLift A n f u) : LiftForced .dirichlet A n f G u := by
    refine ⟨zero_flux_data, hu.1, ?_, hu.2.2⟩
    simpa only [G, Pi.zero_apply, sub_zero, LiftEquation] using hu.2.1
  have heq := LiftForcedUnique.proof d m A ell hs he .dirichlet n hn (by simp)
    f G v w (hF hv) (hF hw)
  funext θ
  apply tendsto_nhds_unique (hvlim θ)
  exact (hwlim θ).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq ht).symm)

end BoundaryLayers.ConeSum
