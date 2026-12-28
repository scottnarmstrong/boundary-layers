/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.SlowSolution.Pairing
public import BoundaryLayers.Proofs.Regularity.SlowSolution.Modes
public import BoundaryLayers.Proofs.Regularity.SlowSolution.RealField
import BoundaryLayers.Proofs.Regularity.SlowSolution.Decay

/-! Identify slow-period averages with the modal pairings. -/

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace BoundaryLayers.SlowSolutionProof

variable {d m : ℕ}

public theorem phaseCircle_trace {k : PhaseMode d} (hk : PrimitiveVector k)
    {φ : Field d m} (hφ : PlaneFunction (direction k) φ) (s : ℝ) (α : Fin m) :
    let p := ‖lattice k‖⁻¹
    circleSeries (fun c => phaseSlice φ (c • k)) (s : AddCircle p) α =
      (φ (-s • direction k) α : ℂ) := by
  intro p
  have hscalar : PlaneFunction (direction k) (fun x => (φ x α : ℂ)) :=
    ⟨smooth_complex_component hφ.1 α,
      fun x y h => congrArg (fun v : Value m => (v α : ℂ)) (hφ.2 x y h)⟩
  have hs := scalar_plane_series hk hscalar (-s • direction k)
  have ha : Summable (fun c : ℤ => ‖phaseSlice φ (c • k)‖) := by
    have h := (summable_phaseSlice hφ.1 0).comp_injective (mode_index_injective hk.1)
    simpa [Function.comp_def] using h
  have ht := (EuclideanSpace.proj α).hasSum
    (circleSeries_hasSum ha (s : AddCircle p))
  have hh := hs.congr_fun (g := fun c => (fourier (-c) (s : AddCircle p) • phaseSlice φ (c • k)) α)
    (fun c => by
      change fourier (-c) (s : AddCircle p) * cellCoeff (fun x => (φ x α : ℂ)) (c • k) =
        cellCoeff (fun x => (φ x α : ℂ)) (c • k) * cellCharacter (c • k) (-s • direction k)
      rw [boundary_character_circle hk.1, mul_comm])
  exact ht.unique hh

public theorem slowMean_circle_pairing {k : PhaseMode d} (hk : PrimitiveVector k)
    {e : Point d} (he : ‖e‖ = 1) {φ : Field d m} (hφ : PlaneFunction (direction k) φ)
    (a : ℤ → PhaseVec (Fin m)) (ha : Summable fun c => ‖a c‖) :
    slowMean k e (fun x => inner ℝ (slowValue (direction k) e φ x)
      (realVector (circleSeries a ((inner ℝ e x : ℝ) : AddCircle (‖lattice k‖⁻¹))))) =
      ∑' c : ℤ, (inner ℂ (phaseSlice φ (c • k)) (a c)).re := by
  let p := ‖lattice k‖⁻¹
  let : Fact (0 < p) := ⟨period_pos hk.1⟩
  let aφ := fun c : ℤ => phaseSlice φ (c • k)
  let f := circleSeries (p := p) aφ
  let g := circleSeries (p := p) a
  have hφsum : Summable (fun c => ‖aφ c‖) := by
    simpa [aφ, Function.comp_def] using
      (summable_phaseSlice hφ.1 0).comp_injective (mode_index_injective hk.1)
  have hf : Continuous f := circleSeries_continuous hφsum
  have hg : Continuous g := circleSeries_continuous ha
  let K := fun x : AddCircle p => inner ℂ (f x) (g x)
  have hK : Continuous K := hf.inner hg
  have hpoint (s : ℝ) :
      inner ℝ (slowValue (direction k) e φ (s • e))
        (realVector (circleSeries a ((inner ℝ e (s • e) : ℝ) : AddCircle (‖lattice k‖⁻¹)))) =
      (K (s : AddCircle p)).re := by
    have hs : inner ℝ e (s • e) = s := by simp [real_inner_smul_right, he]
    simp only [slowValue, hs, K, PiLp.inner_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [show f (s : AddCircle p) α = (φ (-s • direction k) α : ℂ) from phaseCircle_trace hk hφ s α]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, realVector, vec, PiLp.toLp_apply, g, conj_trivial]
    ring
  have h := Complex.reCLM.hasSum (mixed_fourier_pairing hf a ha)
  have hsum : (∑' c : ℤ, (inner ℂ (aφ c) (a c)).re) =
      (∫ x : AddCircle p, K x ∂AddCircle.haarAddCircle).re := by
    simpa only [f, circleSeries_coeff hφsum, K, g, circleSeries, Complex.reCLM_apply] using h.tsum_eq
  rw [hsum, slowMean]
  simp_rw [hpoint]
  have hInt : Integrable K AddCircle.haarAddCircle :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hInt]
  rw [show (∫ s in (0 : ℝ)..‖lattice k‖⁻¹, (K (s : AddCircle p)).re) =
      ∫ x : AddCircle p, (K x).re ∂volume by
    simpa only [p, zero_add] using AddCircle.intervalIntegral_preimage p (0 : ℝ) (fun x => (K x).re)]
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ p from (period_pos hk.1).le), smul_eq_mul, ← mul_assoc]
  have hp : 0 < ‖lattice k‖ := inv_pos.mp (period_pos hk.1)
  rw [show ‖lattice k‖ * p = 1 from mul_inv_cancel₀ hp.ne', one_mul]
  rfl

end BoundaryLayers.SlowSolutionProof
