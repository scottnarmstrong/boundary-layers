/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreenNeumann.PolePotential
import all BoundaryLayers.Proofs.Regularity.NeumannTrace.Depth

/-! The recovered Neumann potential has a uniform exponential depth bound. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace BoundaryLayers.ConeGreenNeumann

open NeumannTrace RationalLimit

variable {d m : ℕ}

public theorem finitePolePotential_decay {A : Coeff d m}
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    {ell ε M : ℝ} (hε : 0 < ε) (hacc : PhaseAccretive ε M L)
    (hA : SmoothCoefficients A) (he : Elliptic ell A) (hL : PhaseKernelRep A 1 0 L)
    {k : PhaseMode d} (hk : k ≠ 0)
    {g : Fin d → Fin d → Field d m} (hg : ∀ i j, TorusSmooth (g i j))
    (x : PhaseSeq d (PhaseGrad d m)) (hx : ∀ j, x j = tangentArray (direction k) g j) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ R j t, 0 ≤ t →
      ‖finitePolePotential L R (direction k) x j t‖ ≤ C * Real.exp (-(c * t)) := by
  let n := direction k
  let P := (phaseContractCLM (m := m) n).restrictScalars ℝ
  obtain ⟨C, κ, hC, hκ, htail⟩ := finite_gradient_depth L hε hacc hA he hL hk hg x hx
  have hden : 0 < 1 - Real.exp (-(κ / 2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨‖P‖ * (Real.sqrt C / (1 - Real.exp (-(κ / 2)))), κ / 2, by positivity,
    by positivity, fun R j t ht => ?_⟩
  let G := fun s => finiteGradient L R n x s j
  let Q := fun s => phaseRotation n j s • G s
  let f := fun s => P (Q s)
  have hg2 : MemLp G 2 (volume.restrict (Ioi 0)) :=
    eval_mem (gradient_memLp L hε hacc R (direction_norm hk) x) j
  obtain ⟨hg1, _⟩ := integrable_depth_tail hg2 hC hκ (htail R j) 0 le_rfl
  obtain ⟨hGt, hGb⟩ := integrable_depth_tail hg2 hC hκ (htail R j) t ht
  have hQ : IntegrableOn Q (Ioi 0) := by
    refine hg1.norm.mono' ((continuous_phaseRotation n j).aestronglyMeasurable.smul hg1.aestronglyMeasurable)
      (Eventually.of_forall fun s => ?_)
    change ‖phaseRotation n j s • G s‖ ≤ ‖G s‖
    rw [norm_smul, norm_phaseRotation, one_mul]
  have hfi : IntegrableOn f (Ioi 0) := P.integrable_comp hQ
  have hrepr : finitePolePotential L R n x j t = ∫ s in Ioi t, f s := by
    change (∫ s in Ioi (0 : ℝ), f s) - (∫ s in 0..t, f s) = _
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hfi ht, sub_sub_cancel]
  rw [hrepr]
  calc
    _ ≤ ∫ s in Ioi t, ‖f s‖ := norm_integral_le_integral_norm _
    _ ≤ ‖P‖ * ∫ s in Ioi t, ‖G s‖ := by
      rw [← integral_const_mul]
      refine integral_mono (hfi.mono_set (Ioi_subset_Ioi ht)).norm (hGt.norm.const_mul _) fun s => ?_
      change ‖P (phaseRotation n j s • G s)‖ ≤ _
      exact (P.le_opNorm _).trans_eq (by rw [norm_smul, norm_phaseRotation, one_mul])
    _ ≤ ‖P‖ * (Real.sqrt C * Real.exp (-(κ * t / 2)) / (1 - Real.exp (-(κ / 2)))) :=
      mul_le_mul_of_nonneg_left hGb (norm_nonneg _)
    _ = _ := by
      rw [show κ * t / 2 = (κ / 2) * t by ring]
      ring

end BoundaryLayers.ConeGreenNeumann
