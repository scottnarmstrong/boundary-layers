/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Limit
import all BoundaryLayers.Proofs.Phase.SignedWeightedBoundaryEnergy.EnergyCore
import all BoundaryLayers.Proofs.Phase.MovingCalculusAndModalGreen.ModalGreen

/-! Modal trace estimates. -/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace BoundaryLayers.BallExact

variable {d m : ℕ}

public abbrev depthMeasure : Measure ℝ := volume.restrict (Ioi 0)

public theorem smoothNear_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (hf : SmoothNear (Ici (0 : ℝ)) f)
    (hg : SmoothNear (Ici (0 : ℝ)) g) : SmoothNear (Ici (0 : ℝ)) (fun t => f t - g t) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  obtain ⟨V, hV, hsub', hg⟩ := hg
  exact ⟨U ∩ V, hU.inter hV, subset_inter hsub hsub',
    (hf.mono inter_subset_left).sub (hg.mono inter_subset_right)⟩

public theorem contract_comp_deriv (n : Point d) {q : ℝ → PhaseGrad d m} {q' : PhaseGrad d m}
    {t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s => phaseContract n (q s)) (phaseContract n q') t := by
  have h := ((phaseContractCLM n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hq
  change HasDerivAt (fun s => phaseContractCLM n (q s)) (phaseContractCLM n q') t at h
  simpa only [phaseContractCLM_apply] using h

public theorem normal_adjoint (n : Point d) (q : PhaseGrad d m) :
    (normalMap n).adjoint q = phaseContract n q := by
  apply ext_inner_right (𝕜 := ℂ)
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact innerNormal n q u

public theorem normal_norm (n : Point d) (u : PhaseVec (Fin m)) :
    ‖phaseNormal n u‖ = ‖n‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [normalNorm, mul_pow]

public theorem normal_inner (n b : Point d) (u v : PhaseVec (Fin m)) :
    inner ℂ (phaseNormal n u) (phaseNormal b v) =
      (inner ℝ n b : ℂ) * inner ℂ u v := normalInner n b u v

public theorem projection_orthogonal (n l : Point d) (hn : ‖n‖ = 1) :
    inner ℝ n (project n l) = 0 := by
  simp [project, inner_sub_right, real_inner_smul_right, hn]

public theorem positive_phaseP {n : Point d} (hn : Diophantine n) {k : PhaseMode d}
    (hk : k ≠ 0) : 0 < phaseP n k := phaseP_pos hn hk

public theorem gradient_trace (n l : Point d) (hn : ‖n‖ = 1)
    (u : ℝ → PhaseVec (Fin m)) (hu : SmoothNear (Ici 0) u)
    (e : ℝ → PhaseGrad d m) (he : MemLp e 2 depthMeasure)
    (heq : ∀ t ≥ 0, e t = Complex.I • phaseNormal l (u t) - phaseNormal n (deriv u t)) :
    (0 < ‖project n l‖ → MemLp u 2 depthMeasure) ∧
      ‖project n l‖ * ‖u 0‖ ^ 2 ≤ ∫ t, ‖e t‖ ^ 2 ∂depthMeasure :=
  modalTrace n l hn u hu e he heq

public theorem modal_pair (n l : Point d) {q : ℝ → PhaseGrad d m}
    {w : ℝ → PhaseVec (Fin m)}
    (hq : SmoothNear (Ici 0) q) (hw : SmoothNear (Ici 0) w)
    (hqL : MemLp q 2 depthMeasure) (hwL : MemLp w 2 depthMeasure)
    (hdiv : ∀ t > 0, phaseContract n (deriv q t) = Complex.I • phaseContract l (q t))
    {D : ℝ → PhaseGrad d m}
    (hD : MemLp D 2 depthMeasure)
    (hDeq : ∀ t > 0, D t = Complex.I • phaseNormal l (w t) - phaseNormal n (deriv w t)) :
    (∫ t, inner ℂ (q t) (D t) ∂depthMeasure) = inner ℂ (phaseContract n (q 0)) (w 0) := by
  let N := fun t => phaseContract n (q t)
  have hN : MemLp N 2 depthMeasure := by
    simpa only [N, Function.comp_def, phaseContractCLM_apply] using
      (phaseContractCLM n).comp_memLp' hqL
  let B := fun t => inner ℂ (N t) (w t)
  let G := fun t => inner ℂ (q t) (D t)
  have hG : Integrable G depthMeasure := innerIntegrable hqL hD
  have hB : Integrable B depthMeasure := innerIntegrable hN hwL
  have hcont : ContinuousWithinAt B (Ici 0) 0 :=
    ((contract_comp_deriv n (nearDeriv hq le_rfl)).inner ℂ
      (nearDeriv hw le_rfl)).continuousAt.continuousWithinAt
  have hder t (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt B (-G t) t := by
    have h := (contract_comp_deriv n (nearDeriv hq ht.le)).inner ℂ (nearDeriv hw ht.le)
    convert h using 1
    rw [hdiv t ht, inner_smul_left, Complex.conj_I]
    simp only [G, hDeq t ht, inner_sub_right, inner_smul_right, innerNormal]
    ring
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hder hG.neg hB
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hG.neg hlim
  change (∫ t, -G t ∂depthMeasure) = 0 - B 0 at heq
  simpa only [integral_neg, zero_sub, neg_inj] using heq

public theorem flux_trace (n l : Point d) (hn : ‖n‖ = 1) (hp : 0 < ‖project n l‖)
    {q : ℝ → PhaseGrad d m} (hq : SmoothNear (Ici 0) q) (hqL : MemLp q 2 depthMeasure)
    (hdiv : ∀ t > 0, phaseContract n (deriv q t) = Complex.I • phaseContract l (q t)) :
    ‖phaseContract n (q 0)‖ ^ 2 ≤ ‖project n l‖ * (∫ t, ‖q t‖ ^ 2 ∂depthMeasure) := by
  let h := phaseContract n (q 0)
  obtain ⟨w, hw, hw0, hwL, hD, henergy⟩ := modeExtension n l hn h
  have hpair := modal_pair n l hq ⟨univ, isOpen_univ, subset_univ _, hw.contDiffOn⟩ hqL
    (hwL hp) hdiv hD (fun _ _ => rfl)
  have hbound := integralPairLE hqL hD
  rw [hpair, hw0, henergy, inner_self_eq_norm_sq_to_K] at hbound
  change ‖((‖h‖ : ℝ) : ℂ) ^ 2‖ ≤ _ at hbound
  rw [norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hbound
  by_cases hz : ‖h‖ = 0
  · change ‖h‖ ^ 2 ≤ _
    rw [hz]
    exact le_of_eq (by norm_num) |>.trans
      (mul_nonneg (norm_nonneg _) (integral_nonneg fun t => sq_nonneg ‖q t‖))
  · have hh : ‖h‖ ≤ Real.sqrt (∫ t, ‖q t‖ ^ 2 ∂depthMeasure) * Real.sqrt ‖project n l‖ := by
      apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      simpa only [pow_two, mul_assoc] using hbound
    calc
      _ ≤ (Real.sqrt (∫ t, ‖q t‖ ^ 2 ∂depthMeasure) * Real.sqrt ‖project n l‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun t => sq_nonneg ‖q t‖),
          Real.sq_sqrt (norm_nonneg _), mul_comm]

end BoundaryLayers.BallExact
