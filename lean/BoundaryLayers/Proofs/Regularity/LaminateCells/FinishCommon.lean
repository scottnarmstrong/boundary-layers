/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.LaminateCells.Expansions
public import BoundaryLayers.Proofs.Regularity.LaminateCells.Vertex
import BoundaryLayers.Proofs.Regularity.Charts.Main
import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
import BoundaryLayers.Proofs.Found.UnitBallWitnessAndSupportingCaps.Main
import BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere
import BoundaryLayers.Proofs.Dio.SurfaceTails.Main
import all BoundaryLayers.Proofs.Regularity.MainStructure.Structure
import BoundaryLayers.Proofs.Phase.InputNormsAndTestSolvability.InputSolve

/-! Continuity and the conversion from polar slope estimates to hemisphere estimates. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace BoundaryLayers.LaminateCells

variable {D : ℕ} {Ω : Domain (D + 1)}

public theorem on_boundary_of_ae {F G : Point (D + 1) → ℝ} (hD : 1 ≤ D)
    (hF : ContinuousOn F (boundary Ω)) (hG : ContinuousOn G (boundary Ω))
    (h : F =ᵐ[surface Ω] G) :
    EqOn F G (boundary Ω) := by
  let V : ℝ →L[ℝ] Value 1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (basis 0)
  have hh := (RegCharts.proof D Ω hD).2.2 (Fin 1) (V ∘ F) (V ∘ F) (V ∘ G)
    ⟨V.continuous.comp_continuousOn hF, EventuallyEq.rfl⟩
    ⟨V.continuous.comp_continuousOn hG, h.mono fun x hx => congrArg V hx.symm⟩
  intro x hx
  have H := congrArg (fun v : Value 1 => v 0) (hh hx)
  simpa [V, Function.comp_def, basis] using H

public theorem near_mem (hball : Ω.interior = Metric.ball 0 1) (hd : 2 ≤ D + 1)
    {i : Fin (D + 1)} {w : Point (D + 1)} (hw : ‖w‖ = 1) (hw₀ : w i = 0)
    {r : ℝ} (hr : |r| ≤ 1) : nearPoint (basis i) w r ∈ boundary Ω := by
  rw [(KinkBallNormal.proof Ω hd hball).1, Metric.mem_sphere, dist_zero_right]
  exact BallSlope.nearPoint_unit (by simp [basis]) hw ((inner_axis i w).trans hw₀) hr

public theorem rho_continuous {d : ℕ} (i : Fin d) : Continuous (Kink.rho i) := by
  unfold Kink.rho project
  fun_prop

public theorem pairing_vertex (hD : 1 ≤ D) (hd : 2 ≤ D + 1)
    (hball : Ω.interior = Metric.ball 0 1) (i : Fin (D + 1))
    {h : Point (D + 1) → ℝ} (hh : ContinuousOn h (Metric.sphere 0 1))
    (hbound : ∃ C, ∀ n, Diophantine n → |h n| ≤ C * Kink.rho i n) :
    h (basis i) = 0 := by
  obtain ⟨C, hC⟩ := hbound
  have hb := (KinkBallNormal.proof Ω hd hball).1
  have hf : ContinuousOn (fun n => |h n|) (boundary Ω) := hb ▸ hh.abs
  let G := fun n => min (|h n|) (C * Kink.rho i n)
  have hG : ContinuousOn G (boundary Ω) :=
    continuous_min.comp_continuousOn (hf.prodMk ((rho_continuous i).const_mul C).continuousOn)
  have hae : (fun n => |h n|) =ᵐ[surface Ω] G := by
    filter_upwards [ae_on_boundary Ω, (DioBoundaryTail.proof hd Ω).2.1] with n hnb hn
    have hg := hC n (by simpa only [(KinkBallNormal.proof Ω hd hball).2 n hnb] using hn.2)
    exact (min_eq_left hg).symm
  have hx : basis i ∈ boundary Ω := by rw [hb, Metric.mem_sphere, dist_zero_right]; simp [basis]
  have hr : Kink.rho i (basis i) = 0 := by
    unfold Kink.rho project
    simp [basis]
  have hEq := on_boundary_of_ae hD hf hG hae hx
  change |h (basis i)| = min (|h (basis i)|) (C * Kink.rho i (basis i)) at hEq
  rw [hr, mul_zero, min_eq_right (abs_nonneg _)] at hEq
  exact abs_eq_zero.mp hEq

public theorem slope_limit {u : ℝ → ℝ} {a C : ℝ}
    (h : ∀ r, 0 < r → r ≤ 1 / 2 → |u r - r * a| ≤ C * r ^ 2) :
    Tendsto (fun r => u r / r) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun r : ℝ => C * r)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, ht] with r hr hs
    change 0 < r at hr
    have heq : u r / r - a = (u r - r * a) / r := by field_simp
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    convert h r hr hs.le using 1; ring
  · simpa using (tendsto_id'.mpr
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C

public theorem slope_unique {ι : Type*} [Fintype ι]
    (v : Point (D + 1) → Vec ι) (j : ι) (i : Fin (D + 1))
    {w : Point (D + 1)} {b e C : ℝ}
    (hzero : v (basis i) j = 0)
    (h : ∀ r, 0 < r → r ≤ 1 / 2 →
      |v (nearPoint (basis i) w r) j - v (basis i) j - r * (b + e)| ≤ C * r ^ 2)
    (hl : Tendsto (fun r => v (nearPoint (basis i) w r) j / r) (𝓝[>] 0) (𝓝 e)) : b = 0 := by
  have h' := slope_limit (u := fun r => v (nearPoint (basis i) w r) j) (a := b + e)
    (fun r hr hs => by simpa only [hzero, sub_zero] using h r hr hs)
  have he := tendsto_nhds_unique h' hl
  linarith

public theorem compact_patch {ι : Type*} [Fintype ι] (hd : 2 ≤ D + 1)
    (hball : Ω.interior = Metric.ball 0 1) (F : Point (D + 1) → ι → ℝ)
    (hF : ∀ j, ContinuousOn (fun x => F x j) (boundary Ω ∩ {x | 1 / 2 ≤ axisDistance hd x}))
    {C : ℝ} (hC : ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ → axisDistance hd x ≤ 1 / 2 →
      ∀ j, |F x j| ≤ C * axisDistance hd x ^ 2) :
    ∃ B, ∀ x ∈ boundary Ω, 0 < x ⟨0, by omega⟩ →
      ∀ j, |F x j| ≤ B * axisDistance hd x ^ 2 := by
  have hdist : Continuous (axisDistance hd : Point (D + 1) → ℝ) := by
    unfold axisDistance
    fun_prop
  have hcompact : IsCompact (boundary Ω ∩ {x | 1 / 2 ≤ axisDistance hd x}) := by
    rw [(KinkBallNormal.proof Ω hd hball).1]
    exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const hdist)
  choose M hM using fun j => hcompact.exists_bound_of_continuousOn (hF j)
  let U := ∑ j, max (M j) 0
  have hu : 0 ≤ U := Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine ⟨max C (4 * U), fun x hx hx₀ j => ?_⟩
  by_cases hr : axisDistance hd x ≤ 1 / 2
  · exact (hC x hx hx₀ hr j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hb := hM j x ⟨hx, (lt_of_not_ge hr).le⟩
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ((le_max_left _ _).trans ((Finset.single_le_sum
      (fun (k : ι) _ => le_max_right (M k) 0) (Finset.mem_univ j)).trans ?_))
    have hs : 1 ≤ 4 * axisDistance hd x ^ 2 := by nlinarith [lt_of_not_ge hr]
    calc
      U ≤ (4 * U) * axisDistance hd x ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hs hu]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end BoundaryLayers.LaminateCells
