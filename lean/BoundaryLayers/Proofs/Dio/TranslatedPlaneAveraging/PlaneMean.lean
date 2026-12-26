/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Cell.Rescale
public import BoundaryLayers.Statements.Dio.Normals
public import BoundaryLayers.Statements.Dio.Oscillation
import BoundaryLayers.Proofs.Cell.CellQuotient.CellQuotient
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Translated plane averages and their localization to a ball.
AKMP L421–468, L470–487 and L1552–1590, SZ16 L789–802 and L2722–2729. -/

open MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace BoundaryLayers

-- Adjoint characterization of the tangential projection.
private theorem adjoint_norm_eq_project_norm {d : ℕ} {n : Point d}
    (E : Point (d - 1) →ₗᵢ[ℝ] Point d) (hn : ‖n‖ = 1)
    (hE : LinearMap.range E.toLinearMap = {u | inner ℝ u n = 0}) (v : Point d) :
    ‖E.toContinuousLinearMap.adjoint v‖ = ‖project n v‖ := by
  have hproj : inner ℝ (project n v) n = 0 := by
    rw [project, inner_sub_left, real_inner_smul_left, real_inner_comm n v,
      real_inner_self_eq_norm_sq, hn]
    ring
  have hv : project n v ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := by
    rw [hE]
    exact hproj
  obtain ⟨w, hw⟩ := hv
  change E w = project n v at hw
  have hadj : E.toContinuousLinearMap.adjoint v = w := by
    apply ext_inner_right ℝ
    intro t
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ v (E t) = inner ℝ w t
    have ht : E t ∈ (LinearMap.range E.toLinearMap : Set (Point d)) := ⟨t, rfl⟩
    rw [hE] at ht
    have horth : inner ℝ n (E t) = 0 := (real_inner_comm _ _).trans ht
    calc
      _ = inner ℝ (project n v) (E t) := by
        simp [project, inner_sub_left, real_inner_smul_left, horth]
      _ = _ := by rw [← hw, E.inner_map_map]
  rw [hadj, ← hw, E.norm_map]

/-- Use the projected-frequency estimate on the plane with phase `ε⁻¹ • p`.
AKMP L421–468 and L1552–1586. -/
public theorem DioOscillation.of_inputs (hplane : TorusPlaneAveraging.Stmt)
    (hkappa : ∀ d, DioKappaFacts.Stmt (d := d)) : DioOscillation.Stmt := by
  intro d N _
  obtain ⟨C, hC, hestimate⟩ := hplane d N
  refine ⟨C, hC, ?_⟩
  intro n p E K η ε B hn hE hκ hε hK hjet hη hsupp
  have hproj (z : Fin d → ℤ) (hz : z ≠ 0) :
      dioKappa n * ‖lattice z‖ ^ (-2 : ℝ) ≤
        ‖E.toContinuousLinearMap.adjoint (lattice z)‖ := by
    rw [adjoint_norm_eq_project_norm E hn hE]
    exact ((hkappa d).2.2 n hn).2 z hz
  obtain ⟨hg, hderiv, hbound⟩ :=
    hestimate E.toContinuousLinearMap (dioKappa n) ε hκ hε hproj
      K B η (ε⁻¹ • p) hK hjet hη hsupp
  have hKi : Integrable K (torus d) := ((TorusSmoothData.proof d K hK).1 []).2
  have hηi : Integrable η := hη.continuous.integrable_of_hasCompactSupport hsupp
  have hgi : Integrable (fun z => η z * (K (ε⁻¹ • (p + E z)) - average K)) := by
    simpa only [smul_add, LinearIsometry.coe_toContinuousLinearMap] using hg
  have hprod : Integrable (fun z => K (ε⁻¹ • (p + E z)) * η z) := by
    convert hgi.add (hηi.const_mul (average K)) using 1
    funext z
    change K (ε⁻¹ • (p + E z)) * η z =
      η z * (K (ε⁻¹ • (p + E z)) - average K) + average K * η z
    ring
  have hcenter :
      (∫ z, η z * (K (ε⁻¹ • (p + E z)) - average K)) =
        (∫ z, K (ε⁻¹ • (p + E z)) * η z) - average K * ∫ z, η z := by
    rw [← integral_const_mul, ← integral_sub hprod (hηi.const_mul _)]
    congr 1
    funext z
    ring
  refine ⟨hKi, hηi, hderiv, hprod, ?_⟩
  rw [← hcenter]
  simpa only [smul_add, LinearIsometry.coe_toContinuousLinearMap, mul_comm, mul_left_comm, mul_assoc]
    using hbound

private theorem integral_jet_le {m N : ℕ} {η : Point m → ℝ} {R a M : ℝ}
    (ha : 0 < a) (hsupp : tsupport η ⊆ Metric.ball 0 (R * a))
    (hjet : ∀ z, a ^ N * ‖iteratedFDeriv ℝ N η z‖ ≤ M)
    (hint : Integrable (fun z => ‖iteratedFDeriv ℝ N η z‖)) :
    (∫ z, ‖iteratedFDeriv ℝ N η z‖) ≤
      volume.real (Metric.ball (0 : Point m) R) * a ^ m * (M / a ^ N) := by
  let S := Metric.ball (0 : Point m) (R * a)
  have hzero (z : Point m) (hz : z ∉ S) : ‖iteratedFDeriv ℝ N η z‖ = 0 := by
    have hz' : z ∉ Function.support (iteratedFDeriv ℝ N η) :=
      fun h => hz (hsupp (support_iteratedFDeriv_subset N h))
    rw [Function.notMem_support.mp hz', norm_zero]
  have hvol : volume.real S = volume.real (Metric.ball (0 : Point m) R) * a ^ m := by
    dsimp [S, Measure.real]
    rw [mul_comm R a, Measure.addHaar_ball_mul_of_pos volume _ ha, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le _), mul_comm]
  calc
    (∫ z, ‖iteratedFDeriv ℝ N η z‖) = ∫ z in S, ‖iteratedFDeriv ℝ N η z‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _ in S, M / a ^ N :=
      setIntegral_mono_on hint.integrableOn (integrableOn_const measure_ball_lt_top.ne)
        Metric.isOpen_ball.measurableSet
        (fun z _ => (le_div_iff₀ (pow_pos ha N)).2 (by simpa only [mul_comm] using hjet z))
    _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol]

/-- Integrate the weight jet on the support ball to obtain the localized estimate.
AKMP L1552–1590 and PROOF §6.4. -/
public theorem DioPlaneAverage.of_inputs (hplane : TorusPlaneAveraging.Stmt)
    (hkappa : ∀ d, DioKappaFacts.Stmt (d := d)) : DioPlaneAverage.Stmt := by
  intro d N R hd hR
  obtain ⟨C, hC, hosc⟩ := DioOscillation.of_inputs hplane hkappa d N hd
  let V := volume.real (Metric.ball (0 : Point (d - 1)) R)
  have hV : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  refine ⟨C * V, mul_pos hC hV, ?_⟩
  intro n p E K η ε a B M hn hE hκ hε ha _ hK hjet hη hsupp hweight
  have hcompact : HasCompactSupport η :=
    (isCompact_closedBall 0 (R * a)).of_isClosed_subset (isClosed_tsupport η)
      (hsupp.trans Metric.ball_subset_closedBall)
  obtain ⟨hKi, hηi, hdi, hprod, hbound⟩ :=
    hosc n p E K η ε B hn hE hκ hε hK hjet hη hcompact
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hjet [] (by simp) 0)
  have hmass := integral_jet_le ha hsupp hweight hdi
  have hscale : (ε / dioKappa n) ^ N / a ^ N = (ε / (a * dioKappa n)) ^ N := by
    rw [← div_pow, div_div, mul_comm (dioKappa n) a]
  refine ⟨hKi, hηi, hprod, hbound.trans ?_⟩
  calc
    C * (ε / dioKappa n) ^ N * (∫ z, ‖iteratedFDeriv ℝ N η z‖) * B ≤
        C * (ε / dioKappa n) ^ N * (V * a ^ (d - 1) * (M / a ^ N)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by positivity)) hB
    _ = C * V * a ^ (d - 1) * M * B * (ε / (a * dioKappa n)) ^ N := by
      rw [← hscale]
      ring

end BoundaryLayers
