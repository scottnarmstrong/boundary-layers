/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit
public import BoundaryLayers.Defs.Main.Cones
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import all BoundaryLayers.Proofs.Regularity.ConeSum.Current
import all BoundaryLayers.Proofs.Regularity.BallExact.Exact
import all BoundaryLayers.Proofs.Phase.SmoothOutputsAndTangentialSymbols.TangentFourier

/-! Comparison of the Neumann currents of two test potentials. -/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped BigOperators

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d m : ℕ}

private theorem liftTangentDatum_slice (n : Point d) {w : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (k : PhaseMode d) :
    phaseSlice (liftTangentDatum n w) k =
      Complex.I • phaseContract (phaseFreq k) (tangentArray n w k) := by
  have hslice : phaseSlice (liftTangentDatum n w) k =
      ∑ i, ∑ j, cellSymbol k (tangent n i j) • phaseSlice (w i j) k := by
    apply PiLp.ext
    intro α
    simp only [phaseSlice, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.ofLp_toLp, smul_eq_mul]
    rw [← Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
        tangent_component (hw i j) (tangent n i j) α k))]
    unfold liftTangentDatum cellCoeff average
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact (integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      tangent_integrable (hw i j) (tangent n i j) α k)).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
          tangent_integrable (hw i j) (tangent n i j) α k)
  rw [hslice]
  unfold tangentArray
  simp only [← phaseContractCLM_apply]
  simp only [map_sum, phaseContractCLM_apply,
    BallExact.contract_normal, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [cellSymbol, phaseFreq, real_inner_smul_left, mul_comm]

private theorem tangent_cross (a b : Point d) (i j : Fin d) :
    inner ℝ a (tangent b i j) = -inner ℝ b (tangent a i j) := by
  simp only [tangent, inner_sub_right, real_inner_smul_right, basis, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul]
  ring

private theorem tangent_contract_swap (a b : Point d) (w : Fin d → Fin d → Field d m)
    (j : PhaseMode d) :
    phaseContract a (tangentArray b w j) = -phaseContract b (tangentArray a w j) := by
  unfold tangentArray
  simp only [← phaseContractCLM_apply]
  simp only [map_sum, phaseContractCLM_apply, BallExact.contract_normal,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [tangent_cross, Complex.ofReal_neg, neg_smul]

private theorem tangent_contract_scale (r : ℝ) (ν ω : Point d) (w : Fin d → Fin d → Field d m)
    (j : PhaseMode d) :
    phaseContract ω (tangentArray (r • ν) w j) = (r : ℂ) • phaseContract ω (tangentArray ν w j) := by
  unfold tangentArray
  simp only [← phaseContractCLM_apply]
  simp only [map_sum, phaseContractCLM_apply, BallExact.contract_normal,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have ht : tangent (r • ν) i l = r • tangent ν i l := by
    simp [tangent, smul_sub, smul_smul]
  rw [ht, real_inner_smul_right, Complex.ofReal_mul]

/-- Off the zero mode, the contraction of the prescribed current with ω is determined
by the prescribed divergence at normal ω. -/
public theorem parallel_current_from_flux {k : PhaseMode d} (hk : k ≠ 0)
    {c : ℤ} (hc : c ≠ 0) (ω : Point d) {w w' : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (hw' : ∀ i j, TorusSmooth (w' i j))
    (he : liftTangentDatum ω w = liftTangentDatum ω w') :
    phaseContract ω (tangentArray (direction k) w (c • k)) =
      phaseContract ω (tangentArray (direction k) w' (c • k)) := by
  let r : ℝ := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
  have hr : r ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hc)
    (mul_ne_zero (by positivity) (by have := Ball.lattice_norm_ge hk; positivity))
  have hf : phaseFreq (c • k) = r • direction k := by
    rw [BallSlope.slow_frequency c hk, smul_smul]
  have h : phaseSlice (liftTangentDatum ω w) (c • k) =
      phaseSlice (liftTangentDatum ω w') (c • k) :=
    congrArg (fun f : Field d m => phaseSlice f (c • k)) he
  rw [liftTangentDatum_slice ω hw, liftTangentDatum_slice ω hw',
    tangent_contract_swap (phaseFreq (c • k)) ω w, tangent_contract_swap (phaseFreq (c • k)) ω w',
    hf, tangent_contract_scale, tangent_contract_scale,
    smul_neg, smul_neg, neg_inj, smul_smul, smul_smul] at h
  exact smul_right_injective _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr)) h

/-- Potentials prescribing the same flux at both normals have the same contracted slow current. -/
public theorem layer_current_from_flux {A : Coeff d m} {ell : ℝ} (hA : SmoothCoefficients A)
    (he : Elliptic ell A) {k : PhaseMode d} (hk : k ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (ω : Point d) {w w' : Fin d → Fin d → Field d m}
    (hw : ∀ i j, TorusSmooth (w i j)) (hw' : ∀ i j, TorusSmooth (w' i j))
    (hν : liftTangentDatum (direction k) w = liftTangentDatum (direction k) w')
    (hω : liftTangentDatum ω w = liftTangentDatum ω w')
    {J J' : Point d → Vec (Fin d × Fin m)}
    (hJ : LayerCurrent A (direction k) w J) (hJ' : LayerCurrent A (direction k) w' J') :
    phaseContract ω (phaseSlice J (c • k)) = phaseContract ω (phaseSlice J' (c • k)) := by
  obtain ⟨v, hv, _⟩ := hJ.2
  have hv' := hν ▸ hv
  have hn := RationalLimit.direction_norm hk
  rw [ConeSum.currentCoefficient hA he hk hn hw hJ hv c,
    ConeSum.currentCoefficient hA he hk hn hw' hJ' hv' c]
  simp only [← phaseContractCLM_apply]
  simp only [map_add, phaseContractCLM_apply]
  rw [parallel_current_from_flux hk hc ω hw hw' hω]

end BoundaryLayers.DenseKinks
