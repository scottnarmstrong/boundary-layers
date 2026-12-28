/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.DepthLimit
public import BoundaryLayers.Proofs.Regularity.RationalLimit.TailCalculus

/-! Depth estimates after rotation and spatial contraction. -/

open Filter MeasureTheory Set
open scoped Topology

namespace BoundaryLayers.ConeGreen

open RationalLimit

variable {d m : ℕ} (n w : Point d) (j : PhaseMode d)

@[expose] public noncomputable def rotatedContract (E : ℝ → PhaseGrad d m) (t : ℝ) : PhaseVec (Fin m) :=
  phaseRotation n j t • phaseContractCLM w (E t)

public theorem rotatedContract_norm_le (E : ℝ → PhaseGrad d m) (t : ℝ) :
    ‖rotatedContract n w j E t‖ ≤ ‖phaseContractCLM (m := m) w‖ * ‖E t‖ := by
  unfold rotatedContract
  rw [norm_smul, norm_phaseRotation, one_mul]
  exact (phaseContractCLM w).le_opNorm _

public theorem rotatedContract_memLp {s : ℝ} {p : ENNReal} {E : ℝ → PhaseGrad d m}
    (hE : MemLp E p (volume.restrict (Ioi s))) :
    MemLp (rotatedContract n w j E) p (volume.restrict (Ioi s)) := by
  let Q := fun t => phaseContractCLM w (E t)
  have hQ : MemLp Q p (volume.restrict (Ioi s)) := (phaseContractCLM w).comp_memLp' hE
  refine hQ.congr_norm ((continuous_phaseRotation n j).aestronglyMeasurable.smul hQ.aestronglyMeasurable) ?_
  exact ae_of_all _ fun t => by simp [Q, rotatedContract, norm_smul, norm_phaseRotation]

public theorem rotatedContract_square_le {s : ℝ} {E : ℝ → PhaseGrad d m}
    (hE : MemLp E 2 (volume.restrict (Ioi s))) :
    (∫ t in Ioi s, ‖rotatedContract n w j E t‖ ^ 2) ≤
      ‖phaseContractCLM (m := m) w‖ ^ 2 * ∫ t in Ioi s, ‖E t‖ ^ 2 := by
  have hᵢ : IntegrableOn (fun t => ‖E t‖ ^ 2) (Ioi s) :=
    hE.integrable_norm_pow (p := 2) (by decide)
  have hq : IntegrableOn (fun t => ‖rotatedContract n w j E t‖ ^ 2) (Ioi s) :=
    (rotatedContract_memLp n w j hE).integrable_norm_pow (p := 2) (by decide)
  rw [← integral_const_mul]
  refine integral_mono hq (hᵢ.const_mul _) fun t => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (rotatedContract_norm_le n w j E t) 2

public theorem rotatedContract_square_limit {E : ℝ → PhaseGrad d m} {ER : ℕ → ℝ → PhaseGrad d m}
    (hE : MemLp E 2 (volume.restrict (Ioi (0 : ℝ))))
    (hER : ∀ R, MemLp (ER R) 2 (volume.restrict (Ioi (0 : ℝ))))
    (hlim : Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖ER R t - E t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ t in Ioi (0 : ℝ), ‖rotatedContract n w j (ER R) t -
      rotatedContract n w j E t‖ ^ 2) atTop (𝓝 0) := by
  have h := hlim.const_mul (‖phaseContractCLM (m := m) w‖ ^ 2)
  simp only [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ h
  exact Eventually.of_forall fun R => by
    have hR := rotatedContract_square_le n w j ((hER R).sub hE)
    simpa only [rotatedContract, Pi.sub_apply, map_sub, smul_sub] using hR

end BoundaryLayers.ConeGreen
