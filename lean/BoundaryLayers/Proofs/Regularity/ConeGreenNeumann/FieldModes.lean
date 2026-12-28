/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.GradientPair
public import BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth
import BoundaryLayers.Proofs.Regularity.ConeGreen.RotateContract
import all BoundaryLayers.Proofs.Regularity.ConeGreen.DepthLimit
import all BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth

/-! Square-depth comparison after contracting the pole gradients and fluxes. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open ConeGreen NeumannTrace RationalLimit

variable {d m : ℕ}

local notation "depth" => volume.restrict (Ioi (0 : ℝ))

/-- Square-depth bounds and convergence for a single contracted mode. -/
public structure SquareModeData (u : ℝ → PhaseVec (Fin m))
    (uR : ℕ → ℝ → PhaseVec (Fin m)) (B : ℝ) : Prop where
  limit_mem : MemLp u 2 depth
  finite_mem : ∀ R, MemLp (uR R) 2 depth
  limit_bound : Real.sqrt (squareNorm u) ≤ B
  finite_bound : ∀ R, Real.sqrt (squareNorm (uR R)) ≤ B
  error_limit : Tendsto (fun R => squareNorm (uR R - u)) atTop (𝓝 0)

private theorem contract_tail_data (w : Point d) (j : PhaseMode d)
    {Q : ℝ → PhaseGrad d m} {QR : ℕ → ℝ → PhaseGrad d m}
    (hQ : MemLp Q 2 depth) (hR : ∀ R, MemLp (QR R) 2 depth)
    {C κ : ℝ} (hC : 0 ≤ C)
    (hB : ∀ R s, 0 ≤ s → (∫ t in Ioi s, ‖QR R t‖ ^ 2) ≤ C * Real.exp (-(κ * s)))
    (hlim : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖QR R t - Q t‖ ^ 2) atTop (𝓝 0)) :
    SquareModeData (fun t => phaseContractCLM w (Q t)) (fun R t => phaseContractCLM w (QR R t))
      (‖phaseContractCLM (m := m) w‖ * Real.sqrt (2 * C)) := by
  let P := phaseContractCLM (m := m) w
  have hc {E : ℝ → PhaseGrad d m} (hE : MemLp E 2 depth)
      (hB : (∫ t in Ioi (0 : ℝ), ‖E t‖ ^ 2) ≤ 2 * C) :
      Real.sqrt (squareNorm (fun t => P (E t))) ≤ ‖P‖ * Real.sqrt (2 * C) := by
    have h := rotatedContract_square_le 0 w j hE
    simp only [rotatedContract, phaseRotation, phaseA, inner_zero_left, zero_mul,
      Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h
    have h' := Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left hB (sq_nonneg ‖P‖)))
    rw [Real.sqrt_mul (sq_nonneg ‖P‖), Real.sqrt_sq (norm_nonneg _)] at h'
    exact h'
  have hE := exact_tail_bound hQ hR hB hlim 0 le_rfl
  have hER (R : ℕ) : (∫ t in Ioi (0 : ℝ), ‖QR R t‖ ^ 2) ≤ 2 * C := by
    have h := hB R 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    linarith
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hE
  refine ⟨P.comp_memLp' hQ, fun R => P.comp_memLp' (hR R), hc hQ hE, fun R => hc (hR R) (hER R), ?_⟩
  simpa only [squareNorm, Pi.sub_apply, rotatedContract, phaseRotation, phaseA, inner_zero_left,
    zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] using
    rotatedContract_square_limit 0 w j hQ hR hlim

public theorem contracted_gradient_data {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j) :
    ∃ B ≥ 0, ∀ j, SquareModeData
      (fun t => phaseContractCLM (direction k) (phaseE (direction k) v t j))
      (fun R t => phaseContractCLM (direction k) (finiteGradient L R (direction k) x t j)) B := by
  obtain ⟨C, κ, hC, _, hB⟩ := finite_gradient_depth L hε hacc hA he hL hk hg x hx
  refine ⟨‖phaseContractCLM (m := m) (direction k)‖ * Real.sqrt (2 * C), by positivity, fun j => ?_⟩
  obtain ⟨hu, hR, hl⟩ := gradient_mode_compare L hε hacc hA hL (direction_norm hk) hg hv x hx j
  exact contract_tail_data (direction k) j hu hR hC (fun R => hB R j) hl

public theorem contracted_flux_data {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    {v : LiftFunction d m} (hv : NeumannLift A (direction k) (liftTangentDatum (direction k) g) v)
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j)
    (w : Point d) (N : ℕ) :
    ∃ B ≥ 0, ∀ j, SquareModeData
      (fun t => phaseContractCLM w (phaseQ A (direction k) v t j))
      (fun R t => phaseContractCLM w (ballNeumannFlux L R (direction k) x t j))
      (B * ((1 + ‖lattice j‖) ^ N)⁻¹) := by
  obtain ⟨C, κ, hC, _, hB⟩ := neumann_mode_energy L hA he hL hk hg x hx N
  refine ⟨‖phaseContractCLM (m := m) w‖ * Real.sqrt (2 * C), by positivity, fun j => ?_⟩
  obtain ⟨hu, hR, hl⟩ := neumann_mode_compare L hε hacc.2 hA hL (direction_norm hk) hg hv x hx j
  let a := ((1 + ‖lattice j‖) ^ N)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 ≤ C * a ^ 2 := mul_nonneg hC (sq_nonneg _)
  have h := contract_tail_data w j hu hR hd (fun R => hB R j) hl
  have heq : Real.sqrt (2 * (C * a ^ 2)) = Real.sqrt (2 * C) * a := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * C), Real.sqrt_sq ha]
  simpa only [heq, mul_assoc] using h

end BoundaryLayers.ConeGreenNeumann
