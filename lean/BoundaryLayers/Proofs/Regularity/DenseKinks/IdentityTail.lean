/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.DenseKinks.IdentityLayer
import all BoundaryLayers.Proofs.Regularity.DenseKinks.CellVariation
import all BoundaryLayers.Proofs.Regularity.RationalLimit.DirichletTail
import BoundaryLayers.Proofs.Cell.FourierNorms.Synthesis
import Mathlib.Analysis.Normed.Group.Tannery

/-! Identification of the free Dirichlet tail coefficients at the identity. -/

open Filter Set MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ}

/-- At the identity the tail has the input's coefficients on the free modes. -/
public theorem identity_tail_slice {k : PhaseMode d} (hk : k ≠ 0)
    {f φ : Field d 1} (hf : TorusSmooth f)
    (hφ : LayerLimit (Kink.isotropic (fun _ : Point d => 1)) (direction k) f φ)
    {j : PhaseMode d} (hj : project (direction k) (phaseFreq j) = 0) :
    phaseSlice φ j = phaseSlice f j := by
  let A : Coeff d 1 := Kink.isotropic (fun _ => 1)
  let n := direction k
  have hA : SmoothCoefficients A := isotropic_smooth ⟨contDiff_const, fun _ _ => rfl⟩
  have he : Elliptic (1 / 2) A := by
    simpa [A, denseCoefficient] using
      (coefficient_elliptic (a := fun _ : Point d => 0) (η := 0) (S := 0)
        (fun _ => by simp) (by norm_num))
  have hn := RationalLimit.direction_norm hk
  obtain ⟨_, v, hv, hlim⟩ := hφ
  obtain ⟨x, hx, _⟩ := (PhaseSpectrumParseval.proof f hf).2.2 1 0 one_pos
  have hx' (j : PhaseMode d) : x j = phaseSlice f j := by simpa [phaseWeight] using hx j
  let c (j : PhaseMode d) :=
    phaseSlice f j - phaseContractCLM n
      (∫ t in Ioi 0, RationalLimit.phaseRotation n j t • phaseE n v t j)
  obtain ⟨hcoeff, _, hbound⟩ :=
    RationalLimit.tail_data (ContinuousLinearMap.id ℂ _) hA he identity_kernel_rep hk hf hv x hx'
  obtain ⟨b, hb, _⟩ := PhaseWeightFacts.proof d
  have hbs : Summable (fun j : PhaseMode d => ((1 + ‖lattice j‖) ^ b)⁻¹) := by
    simpa [phaseWeight, zpow_neg, zpow_natCast] using hb
  have hrapid (r : ℕ) : Summable (fun j : PhaseMode d => cellWeight j ^ r * ‖c j 0‖) := by
    obtain ⟨C, _, hB, _⟩ := hbound (r + b)
    refine (hbs.mul_left C).of_nonneg_of_le (fun j => by unfold cellWeight; positivity) fun j => ?_
    have hBj : ‖c j‖ ≤ C * ((1 + ‖lattice j‖) ^ (r + b))⁻¹ :=
      le_of_tendsto (hcoeff j).norm ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hB t ht j)
    calc
      _ ≤ cellWeight j ^ r * (C * ((1 + ‖lattice j‖) ^ (r + b))⁻¹) :=
        mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ 0).trans hBj) (by unfold cellWeight; positivity)
      _ = _ := by
        unfold cellWeight
        rw [pow_add, mul_inv]
        field_simp [show 1 + ‖lattice j‖ ≠ 0 by positivity]
  let z : Point d → ℂ := fun θ => ∑' i : PhaseMode d, c i 0 * cellCharacter i θ
  have hz := (TorusFourierSynthesis.proof d (fun i => c i 0) hrapid).2.1
  have hφz (θ : Point d) : (φ θ 0 : ℂ) = z θ := by
    apply tendsto_nhds_unique
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous).tendsto
        (φ θ) |>.comp (hlim θ))
    obtain ⟨C, _, hB, _⟩ := hbound b
    have hsum : Tendsto (fun t : ℝ => ∑' i : PhaseMode d,
        phaseSlice (fun y => v (y, t)) i 0 * cellCharacter i θ) atTop (𝓝 (z θ)) := by
      apply tendsto_tsum_of_dominated_convergence (hbs.mul_left C)
      · intro i
        exact (((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 1) 0).continuous.tendsto
          (c i)).comp (hcoeff i)).mul_const _
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht i
        rw [norm_mul, (TorusCharacterCalc.proof d i).2.1, mul_one]
        exact (PiLp.norm_apply_le _ 0).trans (hB t ht i)
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsm := TailAux.sliceSmooth hv.1.1 hv.1.2.1 ht
    have hs : TorusSmooth (fun y => (v (y, t) 0 : ℂ)) := by
      exact ⟨Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp hsm.1),
        fun x k => congrArg (fun w : Value 1 => (w 0 : ℂ)) (hsm.2 x k)⟩
    exact (TorusFourierInversion.proof d _ hs θ).tsum_eq
  have hc : c j = phaseSlice f j := by
    apply tendsto_nhds_unique (hcoeff j)
    apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht => (identity_free_slice hn hv hj ht).symm
  apply PiLp.ext
  intro α
  have ha : α = 0 := Subsingleton.elim _ _
  subst α
  change cellCoeff (fun θ => (φ θ 0 : ℂ)) j = _
  rw [funext hφz, hz j, hc]

end BoundaryLayers.DenseKinks
