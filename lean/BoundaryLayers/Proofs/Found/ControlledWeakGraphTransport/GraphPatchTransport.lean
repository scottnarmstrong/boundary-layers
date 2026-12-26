/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Found.Shared
import BoundaryLayers.Proofs.Found.ClassGeometryAndCapVolume.DomainClass
import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.GraphShear
import BoundaryLayers.Proofs.Found.ControlledWeakGraphTransport.Coefficients

/-! Local graph coordinates and weak transport. SLN L6240–6261 gives the graph
patch and SLN L6336–6358 gives the scaling and tensor transformation.
The transformed source is evaluated at the physical point (the argument
in SLN L6341 is `NT⁻¹y`). -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace BoundaryLayers

/-- Flatten the graph patch, including the weak equation of the Dirichlet zero extension. -/
public theorem GraphPatchTransport.proof : GraphPatchTransport.Stmt := by
  intro q Ω hd
  obtain ⟨c, L, hc, hc1, hL, hcharts⟩ := graphPatchChart_exists DomainClassCharts.proof Ω hd
  let K := fun j => L j + L 1 ^ 2 + max 0 (patchCoeffConstant (q + 1) L (j - 1))
  have hLK (j : ℕ) : L j ≤ K j := by
    dsimp [K]
    linarith [sq_nonneg (L 1), le_max_left 0 (patchCoeffConstant (q + 1) L (j - 1))]
  have hK1 : L 1 ^ 2 ≤ K 1 := by
    dsimp [K]
    linarith [hL 1, le_max_left 0 (patchCoeffConstant (q + 1) L (1 - 1))]
  have hKC (k : ℕ) : patchCoeffConstant (q + 1) L k ≤ K (k + 1) := by
    dsimp [K]
    linarith [hL (k + 1), sq_nonneg (L 1), le_max_right 0 (patchCoeffConstant (q + 1) L k)]
  refine ⟨c, K, hc, hc1, fun j => (hL j).trans (hLK j), ?_⟩
  intro D n hD flat b r hr hsize hb
  obtain ⟨chart⟩ := hcharts D n hD flat b r hr hsize hb
  let a := c * r
  have ha : 0 < a := mul_pos hc hr
  have har : a ≤ r := mul_le_of_le_one_left hr.le hc1
  let H := flatRegion q flat
  let B := Metric.ball (0 : Point (q + 1)) 2
  have hH : IsOpen H := by
    cases flat with
    | false => exact isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last q)).continuous
    | true => exact isOpen_univ
  have hDopen := (DomainClassBasic.proof Ω D n hd hD).1
  refine ⟨chart.e, chart.e.symm, chart.smooth, chart.smooth_inv, chart.e.symm_apply_apply,
    chart.e.apply_symm_apply, chart.center, chart.image_ball, chart.covers_ball,
    fun z hz => ⟨chart.side z hz, chart.closure_side hz⟩, chart.map_volume, ?_, ?_⟩
  · intro j hj z _
    exact ⟨((chart.bounds j hj z).1).trans (mul_le_mul_of_nonneg_right (hLK j) ha.le),
      ((chart.bounds j hj (chart.e z)).2).trans (hLK j)⟩
  · intro m k ell M A
    dsimp only
    intro hEll hSmooth hBound
    let S := closure D ∩ Metric.ball b r
    let S' := closure H ∩ B
    have hSS : MapsTo chart.e S' S := fun z hz =>
      ⟨(chart.closure_side hz.2).2 hz.1, chart.image_ball ⟨z, hz.2, rfl⟩⟩
    have hP (z : Point (q + 1)) : ‖fderiv ℝ chart.e z‖ ≤ L 1 * a := by
      simpa only [norm_iteratedFDeriv_one] using (chart.bounds 1 (by decide) z).1
    have hQ (x : Point (q + 1)) : a * ‖fderiv ℝ chart.e.symm x‖ ≤ L 1 := by
      simpa only [norm_iteratedFDeriv_one, pow_one] using (chart.bounds 1 (by decide) x).2
    obtain ⟨hS', hA'⟩ :=
      patchPullCoeff_regular chart.smooth chart.smooth_inv hSS ha har hL chart.bounds hSmooth hBound
    refine ⟨patchPullCoeff_elliptic chart.smooth chart.smooth_inv ha (hL 1) hK1 hP hQ hEll,
      hS', ?_, ?_⟩
    · intro i j α β t ht z hz
      have hM : 0 ≤ M := by
        have hm := hBound i j α β 0 (Nat.zero_le k) (chart.e z) (hSS hz)
        rw [pow_zero, one_mul] at hm
        exact (norm_nonneg _).trans hm
      exact (hA' i j α β t ht z hz).trans (mul_le_mul_of_nonneg_right (hKC k) hM)
    · intro bc f u G W h
      exact patchWeakEquation_pull chart.smooth chart.smooth_inv (pow_pos (inv_pos.mpr ha) _)
        hDopen.measurableSet hH.measurableSet chart.image_ball chart.side
        (fun z _ => hP z) chart.map_volume chart.div_column h

end BoundaryLayers
