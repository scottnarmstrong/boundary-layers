/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Rate.PatchErrors
import BoundaryLayers.Proofs.Dio.TranslatedPlaneAveraging.Main

open MeasureTheory Set

noncomputable section

namespace BoundaryLayers

private theorem witness_ratio {ε a κ δ : ℝ} (hε : 0 < ε) (ha : 0 < a) (hκ : 0 < κ)
    (hw : ε ^ (1 - δ) ≤ 2 * a * κ) : ε / (a * κ) ≤ 2 * ε ^ δ := by
  have hp := Real.rpow_pos_of_pos hε δ
  apply (div_le_iff₀ (mul_pos ha hκ)).2
  calc
    ε = ε ^ (1 - δ) * ε ^ δ := by rw [← Real.rpow_add hε]; ring_nf; rw [Real.rpow_one]
    _ ≤ (2 * a * κ) * ε ^ δ := mul_le_mul_of_nonneg_right hw hp.le
    _ = _ := by ring

/-- Localized plane averaging at the good witness. AKMP L1342–1344 and L1570–1590. -/
public theorem RatePatchAverage.proof : RatePatchAverage.Stmt := by
  intro d N R hd hR
  obtain ⟨C, hC, hplane⟩ := DioPlaneAverage.proof d N R hd hR
  refine ⟨C * 2 ^ N, by positivity, ?_⟩
  intro n p E K η ε δ a B M hn hE hκ hε _ _ ha hw hM hK hj hη hs hweight
  obtain ⟨hKi, hηi, hprod, havg⟩ :=
    hplane n p E K η ε a B M hn hE hκ hε.1 ha hM hK hj hη hs hweight
  have hB : 0 ≤ B := (norm_nonneg _).trans (hj [] (by simp) 0)
  have hp : (ε / (a * dioKappa n)) ^ N ≤ (2 * ε ^ δ) ^ N :=
    pow_le_pow_left₀ (div_nonneg hε.1.le (mul_pos ha hκ).le) (witness_ratio hε.1 ha hκ hw) N
  have hrpow : (ε ^ δ) ^ N = ε ^ ((N : ℝ) * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.1.le, mul_comm δ]
  refine ⟨hKi, hηi, ?_, ?_⟩
  · simpa only [mul_comm] using hprod
  simp_rw [mul_comm (η _)]
  refine havg.trans ?_
  calc
    _ ≤ C * a ^ (d - 1) * M * B * (2 * ε ^ δ) ^ N :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [mul_pow, hrpow]; ring

end BoundaryLayers
