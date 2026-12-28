/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Main.Points
public import BoundaryLayers.Statements.Regularity.Kernel
import BoundaryLayers.Proofs.Regularity.LocalForm.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Main
import all BoundaryLayers.Proofs.Regularity.Charts.Main
import all BoundaryLayers.Proofs.Regularity.Points.Kernel
import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds

/-! Uniform kernel estimates. -/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace BoundaryLayers.PointsNorm

variable {D m : ℕ} {ι : Type} [Fintype ι]

/-- Recover the continuous datum from the almost-everywhere kernel representation. -/
public theorem kernel_representation (hD : 1 ≤ D) {Ω : Domain (D + 1)}
    {g : BoundaryInput (D + 1) ι} {gbar v : Point (D + 1) → Vec ι}
    {C e K₀ B} {K : Point (D + 1) → Point (D + 1) → Vec (ι × ι)}
    (he : IsFrame e) (hK : KernelSeries C e K₀ B K)
    (hg : SmoothDatum g) (hv : ContinuousDatum Ω gbar v)
    (ha : gbar =ᵐ[surface Ω] fun x => kernelMean K g (Ω.normal x) x) :
    EqOn v (fun x => kernelMean K g (Ω.normal x) x) (boundary Ω) :=
  RegCharts.eqOn_of_continuousDatum hD Ω hv
    ⟨kernel_continuous hD RegLocalForm.proof RegCharts.proof he hK hg, ha.symm⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in

omit [CompleteSpace W] in
/-- Successive truncations bound each positive-order coefficient. -/
public theorem positive_coefficient_bound {b : ℕ → W} {v : W} {C : ℕ → ℝ} {N : ℝ}
    (hN : 1 ≤ N)
    (h : ∀ l, ‖v - ∑ i ∈ Finset.range (l + 1), ((1 / 2 : ℝ) ^ i) • b i‖ ≤
      C l * N ^ l * (1 / 2 : ℝ) ^ (l + 1)) (j : ℕ) :
    ‖b (j + 1)‖ ≤ (|C j| + |C (j + 1)|) * N ^ (j + 1) := by
  let p := ∑ i ∈ Finset.range (j + 1), ((1 / 2 : ℝ) ^ i) • b i
  let t := ((1 / 2 : ℝ) ^ (j + 1)) • b (j + 1)
  have hdiff : t = (v - p) - (v - (p + t)) := by abel
  have h0 := h j
  have h1 := h (j + 1)
  rw [Finset.sum_range_succ] at h1
  have hb := (norm_sub_le (v - p) (v - (p + t))).trans (add_le_add h0 h1)
  rw [← hdiff] at hb
  have hp : 0 < (1 / 2 : ℝ) ^ (j + 1) := by positivity
  change ‖((1 / 2 : ℝ) ^ (j + 1)) • b (j + 1)‖ ≤ _ at hb
  rw [norm_smul, Real.norm_of_nonneg hp.le, pow_succ (1 / 2 : ℝ) (j + 1)] at hb
  apply le_of_mul_le_mul_left _ hp
  refine hb.trans ?_
  have hn : N ^ j ≤ N ^ (j + 1) := pow_le_pow_right₀ hN (Nat.le_succ j)
  have hfirst : C j * N ^ j ≤ |C j| * N ^ (j + 1) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
  have hsecond : C (j + 1) * N ^ (j + 1) * (1 / 2 : ℝ) ≤ |C (j + 1)| * N ^ (j + 1) := by
    calc
      _ ≤ |C (j + 1)| * N ^ (j + 1) * (1 / 2 : ℝ) := by gcongr; exact le_abs_self _
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
  rw [show C (j + 1) * N ^ (j + 1) * ((1 / 2 : ℝ) ^ (j + 1) * (1 / 2)) =
      (C (j + 1) * N ^ (j + 1) * (1 / 2)) * (1 / 2) ^ (j + 1) by ring,
    ← add_mul, add_mul (|C j|) (|C (j + 1)|)]
  exact (mul_le_mul_of_nonneg_right (add_le_add hfirst hsecond) hp.le).trans (by ring_nf; rfl)

end BoundaryLayers.PointsNorm
