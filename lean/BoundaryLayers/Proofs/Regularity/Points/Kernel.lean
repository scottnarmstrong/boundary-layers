/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Regularity.Kernel
import BoundaryLayers.Proofs.Regularity.LocalForm.Bounds
import BoundaryLayers.Proofs.Regularity.LocalForm.Cap
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Continuity of phase kernels. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace BoundaryLayers.PointExpansion

variable {D : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem cone_bound {B : (ℝ × Point D) × Point (D + 1) → W} {M : ℝ}
    (hB : ∀ z ∈ polarDomain (Point D) ×ˢ univ, ‖B z‖ ≤ M)
    (x : Point D) (y : Point (D + 1)) :
    ‖cone 0 (fun z => B (z, y)) x‖ ≤ ‖x‖ * M := by
  by_cases hx : x = 0
  · simp [hx, cone]
  · rw [cone, sub_zero, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB _ ⟨Series.coneCoords_mem hx, mem_univ _⟩) (norm_nonneg _)

private theorem cone_continuous {B : (ℝ × Point D) × Point (D + 1) → W} {M : ℝ}
    (hB : ∀ z ∈ polarDomain (Point D) ×ˢ univ, ‖B z‖ ≤ M)
    (hc : ContDiffOn ℝ ∞ B (polarDomain (Point D) ×ˢ univ)) :
    Continuous (fun z : Point D × Point (D + 1) => cone 0 (fun p => B (p, z.2)) z.1) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.1 = 0
  · rw [ContinuousAt, show cone 0 (fun p => B (p, z.2)) z.1 = 0 by simp [hz, cone],
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => cone_bound hB w.1 w.2) ?_
    have hc : ContinuousAt (fun w : Point D × Point (D + 1) => ‖w.1‖) z := continuous_fst.continuousAt.norm
    have ht := hc.tendsto.mul_const M
    simpa [hz] using ht
  · let P : Point D × Point (D + 1) → (ℝ × Point D) × Point (D + 1) :=
      fun w => ((‖w.1‖, ‖w.1‖⁻¹ • w.1), w.2)
    have hP : ContinuousAt P z := by
      have hn : ContinuousAt (fun w : Point D × Point (D + 1) => ‖w.1‖) z :=
        continuous_fst.continuousAt.norm
      exact (hn.prodMk ((hn.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuous_fst.continuousAt)).prodMk
        continuous_snd.continuousAt
    have hU : IsOpen (polarDomain (Point D) ×ˢ (univ : Set (Point (D + 1)))) :=
      (isOpen_Ioi.prod ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))).prod isOpen_univ
    have hmem : P z ∈ polarDomain (Point D) ×ˢ univ := ⟨Series.coneCoords_mem hz, mem_univ _⟩
    have hcont := ((hc.continuousOn.continuousAt (hU.mem_nhds hmem)).comp hP)
    have hsm := (continuous_fst.continuousAt.norm.smul hcont)
    change ContinuousAt (fun w : Point D × Point (D + 1) => ‖w.1‖ • B (P w)) z at hsm
    simpa only [cone, sub_zero, P] using hsm

/-- The phase kernel is jointly continuous on unit normals and phases. -/
public theorem kernelSeries_continuous [CompleteSpace W] {C e K₀ B K}
    (he : IsFrame e) (hK : KernelSeries (D := D) (W := W) C e K₀ B K) :
    ContinuousOn (Function.uncurry K) ({n : Point (D + 1) | ‖n‖ = 1} ×ˢ univ) := by
  classical
  let S := {n : Point (D + 1) | ‖n‖ = 1} ×ˢ (univ : Set (Point (D + 1)))
  let I := {k : Fin (D + 1) → ℤ // PrimitiveVector k}
  let F (k : I) (z : Point (D + 1) × Point (D + 1)) :=
    capCone (direction k.1) (e k.1) (fun p => B k.1 (p, z.2)) z.1
  let w (k : I) := max 0 (C 0 (D + 1 + 2)) * (‖lattice k.1‖ ^ (D + 1 + 2))⁻¹
  have hw (k : I) : 0 ≤ w k := by dsimp [w]; positivity
  have hb (k : I) (z) (hz : z ∈ polarDomain (Point D) ×ˢ univ) : ‖B k.1 z‖ ≤ w k := by
    simpa only [norm_iteratedFDeriv_zero] using
      (hK.profile_bound k.1 k.2 0 (D + 1 + 2) z hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hFn (k : I) (z : Point (D + 1) × Point (D + 1)) : ‖F k z‖ ≤ w k := by
    dsimp only [F]
    rw [capCone]
    split_ifs
    · let p := (e k.1).toContinuousLinearMap.adjoint z.1
      by_cases hp : p = 0
      · simpa [cone, hp, p] using hw k
      by_cases hr : 1 / 2 ≤ ‖p‖
      · rw [show cone 0 (fun t => B k.1 (t, z.2)) p = 0 by
          rw [cone, sub_zero, hK.support k.1 k.2 _ (Series.coneCoords_mem hp) hr, smul_zero]]
        simpa using hw k
      · exact (cone_bound (hb k) p z.2).trans
          (mul_le_of_le_one_left (hw k) (by linarith))
    · simpa using hw k
  have hFc (k : I) : ContinuousOn (F k) S := by
    let Q := (e k.1).toContinuousLinearMap.adjoint
    have hq : Continuous (fun z : Point (D + 1) × Point (D + 1) => (Q z.1, z.2)) :=
      (Q.continuous.comp continuous_fst).prodMk continuous_snd
    have hcut : Continuous (fun z : Point (D + 1) × Point (D + 1) =>
        Real.smoothTransition (4 * ⟪direction k.1, z.1⟫ - 2)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    refine (hcut.smul ((cone_continuous (hb k) (hK.profile k.1 k.2)).comp hq)).continuousOn.congr ?_
    intro z hz
    exact LocalForm.capCone_smooth_indicator (Series.norm_direction k.2) hz.1 (he k.1)
      (fun p hp hr => hK.support k.1 k.2 p hp hr z.2)
  have hsum := continuousOn_tsum hFc ((LocalForm.summable_height (D + 1)).mul_left _) (fun k z _ => hFn k z)
  have hbase : ContinuousOn K₀ S := hK.smooth.continuousOn.mono fun z hz => by
    have h : ‖z.1‖ = 1 := hz.1
    exact ⟨by norm_num [shell, h], hz.2⟩
  refine (hsum.add hbase).congr ?_
  intro z hz
  change K z.1 z.2 = (∑' k, F k z) + K₀ z
  rw [(hK.hasSum z.1 hz.1 z.2).tsum_eq, sub_add_cancel]

end BoundaryLayers.PointExpansion
