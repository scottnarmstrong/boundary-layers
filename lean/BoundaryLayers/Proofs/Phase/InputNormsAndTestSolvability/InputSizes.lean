/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Phase.Dictionary
import BoundaryLayers.Proofs.Cell.Fourier.Main
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient

/-! NOTE §6, using the Fourier expansion and decay of AKMP L445–463. -/

open scoped BigOperators ENNReal ContDiff

noncomputable section

namespace BoundaryLayers

private theorem weight_mono {d : ℕ} (k : PhaseMode d) {s t : ℤ} (h : s ≤ t) :
    phaseWeight 1 s k ≤ phaseWeight 1 t k := by
  unfold phaseWeight
  exact zpow_le_zpow_right₀ (by linarith [norm_nonneg (lattice k)]) h

private theorem weight_nonneg {d : ℕ} (k : PhaseMode d) (s : ℤ) :
    0 ≤ phaseWeight 1 s k := by
  unfold phaseWeight
  positivity

private def coord {ι : Type} [Fintype ι] (a : ι) : Vec ι →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ => ℝ) a)

private theorem coord_smooth {d : ℕ} {ι : Type} [Fintype ι]
    {f : Point d → Vec ι} (hf : TorusSmooth f) (a : ι) :
    TorusSmooth (fun y => coord a (f y)) :=
  ⟨(coord a).contDiff.comp hf.1, fun x z => congrArg (coord a) (hf.2 x z)⟩

private theorem coord_derivs {d : ℕ} {ι : Type} [Fintype ι]
    {f : Point d → Vec ι} (hf : TorusSmooth f) (a : ι) (w : List (Fin d)) :
    cellDerivs w (fun y => coord a (f y)) = fun y => coord a (cellDerivs w f y) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [cellDerivs, ih]
    funext x
    have hd := (((TorusSmoothData.proof d f hf).1 w).1.1.differentiable (by simp)) x
    exact congrArg (fun T : Point d →L[ℝ] ℂ => T (basis i))
      (((coord a).hasFDerivAt.comp x hd.hasFDerivAt).fderiv)

private theorem coord_jet {d r : ℕ} {ι : Type} [Fintype ι]
    {f : Point d → Vec ι} (hf : TorusSmooth f) {B : ℝ}
    (hB : CellJetBound r B f) (a : ι) :
    CellJetBound r B (fun y => coord a (f y)) := by
  intro w hw x
  rw [coord_derivs hf a w]
  change ‖((cellDerivs w f x a : ℝ) : ℂ)‖ ≤ B
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le _ a).trans (hB w hw x)

private theorem block_norm_le {ι : Type} [Fintype ι] (v : PhaseVec ι) :
    ‖v‖ ≤ ∑ a, ‖v a‖ := by
  let b := EuclideanSpace.basisFun ι ℂ
  calc
    ‖v‖ = ‖∑ a, v a • b a‖ := congrArg norm (b.sum_repr v).symm
    _ ≤ ∑ a, ‖v a • b a‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, b.norm_eq_one]

public theorem PhaseInputSizes.of_inputs (hspec : PhaseSpectrumParseval.Stmt) :
    PhaseInputSizes.Stmt := by
  intro d s
  let k := s.toNat
  obtain ⟨D, hD, hdec⟩ := TorusFourierDecay.proof d k
  refine ⟨k + d + 2, ?_⟩
  intro ι inst
  classical
  refine ⟨(Fintype.card ι + 1 : ℝ) * D, by positivity, ?_⟩
  intro f hf
  obtain ⟨x, hx, hxn⟩ := (hspec f hf).2.2 1 s (by norm_num)
  have hnorm := hxn rfl
  constructor
  · intro B hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 0)
    have hcoord (a : ι) := hdec (fun y => coord a (f y)) B
      (coord_smooth hf a) (coord_jet hf hB a)
    have hpoint (j : PhaseMode d) :
        ‖x j‖ ≤ ∑ a : ι, cellWeight j ^ k * ‖cellCoeff (fun y => coord a (f y)) j‖ := by
      rw [hx j, norm_smul, Real.norm_of_nonneg (weight_nonneg j s)]
      have hw : phaseWeight 1 s j ≤ cellWeight j ^ k := by
        calc
          _ ≤ phaseWeight 1 (k : ℤ) j := weight_mono j (by dsimp [k]; omega)
          _ = _ := by simp [phaseWeight, cellWeight]
      calc
        _ ≤ cellWeight j ^ k * ‖phaseSlice f j‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ ≤ cellWeight j ^ k * ∑ a, ‖phaseSlice f j a‖ :=
          mul_le_mul_of_nonneg_left (block_norm_le _) (by unfold cellWeight; positivity)
        _ = _ := by rw [Finset.mul_sum]; rfl
    rw [← hnorm]
    apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
    intro S
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum : ∑ j ∈ S, ‖x j‖ ≤ (Fintype.card ι + 1 : ℝ) * D * B := by
      calc
        _ ≤ ∑ j ∈ S, ∑ a : ι, cellWeight j ^ k * ‖cellCoeff (fun y => coord a (f y)) j‖ :=
          Finset.sum_le_sum fun j _ => hpoint j
        _ = ∑ a : ι, ∑ j ∈ S, cellWeight j ^ k * ‖cellCoeff (fun y => coord a (f y)) j‖ :=
          Finset.sum_comm
        _ ≤ ∑ _a : ι, D * B := Finset.sum_le_sum fun a _ =>
          ((hcoord a).1.sum_le_tsum S (fun _ _ => by unfold cellWeight; positivity)).trans (hcoord a).2
        _ ≤ _ := by simp; nlinarith
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (by gcongr)
  · intro t ht
    obtain ⟨y, hy, hyn⟩ := (hspec f hf).2.2 1 t (by norm_num)
    rw [← hnorm, ← hyn rfl]
    apply lp.norm_mono (by norm_num)
    intro j
    rw [hx j, hy j, norm_smul, norm_smul, Real.norm_of_nonneg (weight_nonneg j s),
      Real.norm_of_nonneg (weight_nonneg j t)]
    exact mul_le_mul_of_nonneg_right (weight_mono j ht) (norm_nonneg _)

end BoundaryLayers
