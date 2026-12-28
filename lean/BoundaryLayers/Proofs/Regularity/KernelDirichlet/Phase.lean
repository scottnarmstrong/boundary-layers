/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Kernel
import BoundaryLayers.Proofs.Regularity.BallExact.Exact
import BoundaryLayers.Proofs.Phase.AccretiveWeightedOperator.WeightedOperator
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.Assembly
import BoundaryLayers.Proofs.Phase.WeightedSpectraAndLattice.SpectrumParseval
import BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.FaceJet
import BoundaryLayers.Proofs.Cell.CellColumns.Main
import BoundaryLayers.Proofs.Cell.Fourier.Main
import all BoundaryLayers.Proofs.Cell.PeriodicParts.PeriodicParts
import all BoundaryLayers.Proofs.Phase.SignedDatumEnergyAndFaceEnergy.WeightedEnergy

/-! Identification of the synthesized Dirichlet face output. -/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.KernelDirichlet

variable {d m : ℕ}

/-- The unweighted coefficient operator for the finite Dirichlet problems. -/
public theorem exists_kernel {ell : ℝ} {M : ℕ → ℝ} {A : Coeff d m}
    (he : Elliptic ell A) (hs : SmoothCoefficients A)
    (hb : ∀ r, CoefficientBound r (M r) A) :
    ∃ L, PhaseKernelRep A 1 0 L := by
  obtain ⟨r, hr⟩ := PhaseWeightedOperator.proof d 0
  let M' := max (M r) 0
  have hB : CoefficientBound r M' A :=
    fun j hj y hy i k α β => (hb r j hj y hy i k α β).trans (le_max_left _ _)
  obtain ⟨K, _, eps, heps, _, hL⟩ := hr m ell M' he.1 (le_max_right _ _)
  obtain ⟨L, _, hrep⟩ := hL A he hs hB eps heps le_rfl
  exact ⟨L, fun j k x => by simpa [phaseWeight] using hrep j k x⟩

/-- Bounds on the fixed adjoint cell inputs to the phase problems. -/
public theorem cell_input_bounds (d m : ℕ) (ell : ℝ) (M : ℕ → ℝ) (he : 0 < ell) :
    ∃ B : ℕ → ℝ, ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      IsCorrector A χ →
      ∀ k β, ∃ x : PhaseSeq d (PhaseVec (Fin m)),
        (∀ q, x q = phaseSlice (fun y => -χ k β y) q) ∧
        ∀ s : ℕ, ModeSobolev s x ∧ phaseNorm s x ≤ B s := by
  classical
  have hb (s : ℕ) : ∃ B : ℝ, ∀ (A : Coeff d m) (χ : Corrector d m),
      Elliptic ell A → SmoothCoefficients A → (∀ r, CoefficientBound r (M r) A) →
      IsCorrector A χ → ∀ k β, phaseNorm s (phaseSlice (fun y => -χ k β y)) ≤ B := by
    obtain ⟨r, hr⟩ := PhaseInputSizes.proof d s
    obtain ⟨C, _, hC⟩ := hr (ι := Fin m)
    let M' := max (M (r + d + 2)) 0
    obtain ⟨J, _, hJ⟩ := CellCorrectorBounds.proof d m r ell M' he (le_max_right _ _)
    refine ⟨C * J, ?_⟩
    intro A χ hE hS hM hχ k β
    have hf : TorusSmooth (fun y => -χ k β y) :=
      ⟨(hχ k β).1.neg, fun y z => congrArg Neg.neg ((hχ k β).2.1 y z)⟩
    apply (hC _ hf).1
    have hB : CoefficientBound (r + d + 2) M' A :=
      fun j hj y hy i l α γ => (hM _ j hj y hy i l α γ).trans (le_max_left _ _)
    have hj := hJ A χ hE hS hB hχ k β
    intro w hw y
    have hneg (w : List (Fin d)) :
        cellDerivs w (fun y => -χ k β y) = fun y => -cellDerivs w (χ k β) y := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [cellDerivs, cellDerivs, ih]
        funext x
        change fderiv ℝ (-(cellDerivs w (χ k β))) x (basis i) = _
        rw [fderiv_neg]
        rfl
    rw [hneg, norm_neg]
    exact hj w hw y
  choose B hB using hb
  refine ⟨B, ?_⟩
  intro A χ hE hS hM hχ k β
  let f : Field d m := fun y => -χ k β y
  have hf : TorusSmooth f :=
    ⟨(hχ k β).1.neg, fun y z => congrArg Neg.neg ((hχ k β).2.1 y z)⟩
  have hs := (PhaseSpectrumParseval.proof f hf).2.2
  obtain ⟨x, hx, _⟩ := hs 1 0 one_pos
  have hentries (q : PhaseMode d) : x q = phaseSlice f q := by
    simpa [phaseWeight] using hx q
  refine ⟨x, hentries, fun s => ⟨?_, ?_⟩⟩
  · obtain ⟨xs, hxs, _⟩ := hs 1 s one_pos
    simpa only [ModeSobolev, hentries] using sq_summable hxs
  · simpa only [phaseNorm, hentries] using hB s A χ hE hS hM hχ k β

public theorem phase_limit {ell : ℝ} {A : Coeff d m} {n : Point d} {v : LiftFunction d m}
    {f : Field d m} {L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m)}
    {x T : PhaseSeq d (PhaseVec (Fin m))}
    (hd : 2 ≤ d) (he : Elliptic ell A) (hs : SmoothCoefficients A) (hL : PhaseKernelRep A 1 0 L)
    (hn : Diophantine n) (hv : PhaseSolves A n (.inl f) v)
    (hx : ∀ k, x k = phaseSlice f k)
    (hT : Tendsto (fun R : ℕ => ballFlux L R n x) atTop (𝓝 T)) :
    ∀ k, T k = phaseSlice (traceFlux A n v) k := by
  intro k
  have hk := (RegBallExact.proof d m ell A L n v hd he.1 hs he hL hn).1 f x hv hx k
  let ev := lp.evalCLM ℂ (fun _ : PhaseMode d => PhaseVec (Fin m)) 2 k
  exact tendsto_nhds_unique (ev.continuous.continuousAt.tendsto.comp hT) hk

public theorem phase_invert {g : Field d m} {T : PhaseSeq d (PhaseVec (Fin m))}
    (hg : TorusSmooth g) (hT : ∀ k, T k = phaseSlice g k) (y : Point d) (α : Fin m) :
    (phaseSynthesis T y α).re = g y α := by
  let u : PhaseMode d → PhaseVec (Fin m) := fun k =>
    Complex.exp ((inner ℝ (phaseFreq k) y : ℝ) * Complex.I) • T k
  let gC : PhaseVec (Fin m) := WithLp.toLp 2 (fun β => (g y β : ℂ))
  have hcoord (β : Fin m) : HasSum (fun k => u k β) (gC β) := by
    let coord : Value m →L[ℝ] ℝ := PiLp.proj 2 _ β
    have hs : TorusSmooth (fun x => (g x β : ℂ)) :=
      ⟨Complex.ofRealCLM.contDiff.comp (coord.contDiff.comp hg.1),
        fun x z => congrArg (fun v : Value m => (v β : ℂ)) (hg.2 x z)⟩
    convert TorusFourierInversion.proof d _ hs y using 1
    funext k
    rw [cellCharacter_exp]
    simp [u, hT, phaseSlice, cellSymbol, phaseFreq, real_inner_smul_left, mul_comm]
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m => ℂ)
  have hp : HasSum (fun k => e (u k)) (e gC) := Pi.hasSum.mpr hcoord
  have h : HasSum u gC := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using e.symm.toContinuousLinearMap.hasSum hp
  change ((∑' k, u k) α).re = _
  rw [h.tsum_eq]
  exact Complex.ofReal_re _

end BoundaryLayers.KernelDirichlet
