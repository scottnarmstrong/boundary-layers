/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Solve
public import BoundaryLayers.Statements.Cell.Trial
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
public import BoundaryLayers.Proofs.Cell.GalerkinLimit.SmoothCompact
public import BoundaryLayers.Proofs.Cell.GalerkinLimit.GalerkinLimit

/-! The normalized periodic solve used in the cell equations of SLN L839–865
and SZ17 L491–498. -/

open Set
open scoped ContDiff

noncomputable section
namespace BoundaryLayers

variable {d m : ℕ}

private theorem finite_bound {ι : Type} [Fintype ι] (f : ι → ℝ) :
    ∃ B ≥ 0, ∀ i, f i ≤ B := by
  classical
  let b i := max 0 (f i)
  have h₀ i : 0 ≤ b i := le_max_left _ _
  refine ⟨∑ i, b i, Finset.sum_nonneg (fun i _ => h₀ i), fun i => ?_⟩
  exact (le_max_right 0 (f i)).trans (Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i))

private theorem coefficient_bound {A : Coeff d m} (hA : SmoothCoefficients A) (k : ℕ) :
    ∃ M ≥ 0, CoefficientBound k M A := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc 0 1)
  let S := e.symm '' K
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS : IsCompact S := hK.image e.symm.continuous
  have hcell : cell d ⊆ S := by
    intro x hx
    exact ⟨e x, fun i _ => ⟨(hx i).1, (hx i).2.le⟩, e.symm_apply_apply x⟩
  let P := Fin (k + 1) × Fin d × Fin d × Fin m × Fin m
  have hb (p : P) : ∃ M, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ p.1.val (fun y => A y p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) x‖ ≤ M :=
    hS.exists_bound_of_continuousOn
      ((hA.2 _ _ _ _).continuous_iteratedFDeriv (by simp)).continuousOn
  obtain ⟨M, hM, hbound⟩ := finite_bound (fun p : P => (hb p).choose)
  refine ⟨M, hM, fun r hr x hx i j α β => ?_⟩
  let p : P := (⟨r, Nat.lt_succ_of_le hr⟩, i, j, α, β)
  exact ((hb p).choose_spec x (hcell hx)).trans (hbound p)

private theorem shared_data_jets {F : Fin d → Field d m} {g : Field d m}
    (hF : ∀ i, TorusSmooth (F i)) (hg : TorusSmooth g) (k : ℕ) :
    ∃ B, (∀ i, TorusSmooth (F i) ∧ CellJetBound k B (F i)) ∧ CellJetBound k B g := by
  have hFb i := (TorusSmoothData.proof d (F i) (hF i)).2 k
  obtain ⟨Bg, -, hBg⟩ := (TorusSmoothData.proof d g hg).2 k
  obtain ⟨BF, -, hBF⟩ := finite_bound (fun i => (hFb i).choose)
  refine ⟨max BF Bg, fun i => ⟨hF i, fun w hw x => ?_⟩, fun w hw x => ?_⟩
  · exact ((hFb i).choose_spec.2 w hw x).trans ((hBF i).trans (le_max_left _ _))
  · exact (hBg w hw x).trans (le_max_right _ _)

private theorem trial_derivs_mem {V : Submodule ℝ (Field d m)}
    (hV : ∀ v ∈ V, CellUnknown v ∧ ∀ i, derivCoord i v ∈ V) {v : Field d m} (hv : v ∈ V)
    (w : List (Fin d)) : cellDerivs w v ∈ V := by
  induction w with
  | nil => exact hv
  | cons i w ih => exact (hV _ ih).2 i

/-- Coercivity at each finite cutoff and uniform variational estimates give
a smooth, normalized classical solution. -/
public theorem TorusPeriodicSolve.of_inputs
    (hspace : TorusGalerkinSpace.Stmt) (hexists : TorusGalerkinExists.Stmt)
    (hvariational : TorusVariationalBounds.Stmt) (hpoincare : TorusPoincare.Stmt)
    (hsobolev : TorusSobolev.Stmt)
    (hdecay : TorusFourierDecay.Stmt) (hinv : TorusFourierInversion.Stmt)
    (hsynth : TorusFourierSynthesis.Stmt) : TorusPeriodicSolve.Stmt := by
  classical
  intro d m ell A F g hell hA hF hg
  choose u hu using hexists d m ell A F g hell hA hF hg.1
  have hunknown N : CellUnknown (u N) := ((hspace d m N).2.1 _ (hu N).1).1
  have hjets (k : ℕ) : ∃ B, ∀ N, CellJetBound k B (u N) := by
    let r := k + d + 2
    obtain ⟨M, hM, hA_bound⟩ := coefficient_bound hA r
    obtain ⟨B, hF_bound, hg_bound⟩ := shared_data_jets hF hg.1 r
    obtain ⟨C, -, hC⟩ := hvariational d m r ell M hell.1 hM
    obtain ⟨D, -, hD⟩ := hsobolev d m k
    let b := (2 * Real.pi)⁻¹
    have hb : 0 ≤ b := by dsimp [b]; positivity
    refine ⟨D * (b * (C * B)), fun N => hD (u N) _ (hunknown N).1 (fun w hw => ?_)⟩
    have hV := (hspace d m N).2.1
    have hnorm := hC A F g B hell hA hA_bound hF_bound hg.1 hg_bound
      (cellModes d m N) (u N) hV (hu N).1 (hu N).2 w hw
    have hP := hpoincare d m (cellDerivs w (u N))
      (hV _ (trial_derivs_mem hV (hu N).1 w)).1
    exact ⟨hP.1, hP.2.trans (mul_le_mul_of_nonneg_left hnorm hb)⟩
  obtain ⟨s, v, hs, hv, hconv⟩ :=
    TorusSmoothCompact.of_inputs hdecay hinv hsynth d m u hunknown hjets
  exact ⟨v, hv, TorusGalerkinLimit.of_inputs hspace hinv
    d m A F g hA hF hg u s v hu hs hv hconv⟩

end BoundaryLayers
