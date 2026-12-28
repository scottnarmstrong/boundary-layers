/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry
public import BoundaryLayers.Proofs.Regularity.BallSlope.Flows
public import BoundaryLayers.Proofs.Regularity.BallSlope.Modes
import all BoundaryLayers.Proofs.Regularity.Ball.Family
import all BoundaryLayers.Proofs.Regularity.Graphs.Energy
import all BoundaryLayers.Proofs.Regularity.Layer.Family
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smooth layer operations and scaled slow frequencies. -/

open Set Filter ContinuousLinearMap MeasureTheory
open scoped ContDiff Topology

namespace BoundaryLayers.BallSlope

open Ball RegLayer

variable {d m R : ℕ}

public theorem layer_smooth_at {ell M : ℝ} {ν : Point d} (hν : ‖ν‖ = 1)
    (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))
    (hell : 0 < ell) (hL : PhaseAccretive ell M L) :
    let o := fun n => ballOps L R (nonzeroModes d R) (unitNormal n)
    ContDiffAt ℝ ∞ (fun n => ContinuousLinearMap.adjoint (o n).tangent) ν ∧
      ContDiffAt ℝ ∞ (fun n => (o n).generator) ν ∧
      ContDiffAt ℝ ∞ (fun n => (o n).flux) ν := by
  dsimp only
  let S := Metric.ball ν (1 / 2)
  let J := nonzeroModes d R
  let o := fun n => ballOps L R J (unitNormal n)
  let K := 2 + max 0 M + ell⁻¹ + 4 * Real.pi * (R : ℝ)
  have hR0 : 0 ≤ 4 * Real.pi * (R : ℝ) := by positivity
  have hE0 : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell.le
  have hMax : 0 ≤ max 0 M := le_max_left _ _
  have hK : 2 ≤ K := by dsimp only [K]; linarith
  have hK0 : 0 < K := by linarith
  have hM : M ≤ K := by dsimp only [K]; linarith [le_max_right 0 M]
  have hEll : K⁻¹ ≤ ell := (inv_le_comm₀ hK0 hell).2 (by dsimp only [K]; linarith)
  have hFreq : 4 * Real.pi * (R : ℝ) ≤ K := by dsimp only [K]; linarith
  have hS : IsOpen S := Metric.isOpen_ball
  have hνS : S ∈ 𝓝 ν := Metric.ball_mem_nhds _ (by norm_num)
  have hNorm : ∀ n ∈ S, 1 / 4 ≤ ‖n‖ ∧ ‖n‖ ≤ 4 := by
    intro n hn
    have hd := Metric.mem_ball.mp hn
    rw [dist_eq_norm] at hd
    have hb := abs_le.mp ((abs_norm_sub_norm_le n ν).trans hd.le)
    rw [hν] at hb
    constructor <;> linarith [hb.1, hb.2]
  have hLayer : ∀ n ∈ S, (o n).IsLayer K := by
    intro n hn
    have hn0 : n ≠ 0 := norm_pos_iff.mp (by linarith [(hNorm n hn).1])
    exact ball_layer L R J _ (unitNormal_norm hn0) (nonzeroModes_subset _ _) hFreq hM hEll hL
  obtain ⟨a, hN⟩ := unitNormal_pb (d := d)
  obtain ⟨e, hFields⟩ := ballFields_pb (d := d) (m := m) a
  obtain ⟨hN', hT, hP, hE, hC⟩ := hFields S K unitNormal R J L hS hK (hN S hNorm K hK)
    (fun j hj => by
      rw [phaseFreq_norm]
      have hj' := (mem_nonzeroModes.mp hj).2
      exact (mul_le_mul_of_nonneg_left hj' (by positivity)).trans (by linarith))
    (hL.1.trans hM)
  obtain ⟨_, hFields'⟩ := RegLayerFamily.proof e
  obtain ⟨_, _, hQ, hA⟩ := hFields' _ _ _ _ o S K hK hS hLayer hN' hT hP hE hC
  exact ⟨(pb_adjoint hT hS).1.contDiffAt hνS, hA.1.contDiffAt hνS, hQ.1.contDiffAt hνS⟩

public theorem coercive_invertible {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U] {X : U →L[ℂ] U} {B : ℝ} (hB : 0 < B)
    (hX : ∀ f, B⁻¹ * ‖f‖ ^ 2 ≤ (inner ℂ f (X f)).re) : X.IsInvertible := by
  have hbound (u : U) : ‖u‖ ≤ B * ‖X u‖ := by
    by_cases hu : u = 0
    · simp [hu]
    · have h := (hX u).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm u (X u)))
      have h' := mul_le_mul_of_nonneg_left h hB.le
      rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] at h'
      exact le_of_mul_le_mul_left (by nlinarith only [h']) (norm_pos_iff.mpr hu)
  obtain ⟨Y, hY, _⟩ := Graphs.boundedInverse X hB.le hbound
  exact IsInvertible.of_inverse (g := Y) (ContinuousLinearMap.ext fun u => (hY u).2)
    (ContinuousLinearMap.ext fun u => (hY u).1)

public theorem slow_projection_limit {k : PhaseMode d} (hk : k ≠ 0) (c : ℤ) (w : Point d)
    (hw : inner ℝ (direction k) w = 0) :
    Tendsto (fun r : ℝ => r⁻¹ • project (nearPoint (direction k) w r) (phaseFreq (c • k)))
      (𝓝[>] 0) (𝓝 (‖phaseFreq (c • k)‖ • slowFreq c w)) := by
  let ν := direction k
  let a := (c : ℝ) * (2 * Real.pi * ‖lattice k‖)
  have hf : phaseFreq (c • k) = a • ν := by rw [slow_frequency c hk, smul_smul]
  have hν := direction_unit hk
  have hs : (c.sign : ℝ) * |(c : ℝ)| = (c : ℝ) := by exact_mod_cast Int.sign_mul_abs c
  have hproj : project ν (phaseFreq (c • k)) = 0 := by
    rw [hf, project_smul, project, real_inner_self_eq_norm_sq, hν, one_pow, one_smul,
      sub_self, smul_zero]
  have hw' : inner ℝ w ν = 0 := (real_inner_comm ν w).trans hw
  have hd := (project_deriv ν w (phaseFreq (c • k))).tendsto_slope_zero_right
  have hval : -(inner ℝ w (phaseFreq (c • k)) • ν + inner ℝ ν (phaseFreq (c • k)) • w) =
      ‖phaseFreq (c • k)‖ • slowFreq c w := by
    rw [hf, real_inner_smul_right, real_inner_smul_right, hw', real_inner_self_eq_norm_sq,
      hν, one_pow, mul_zero, mul_one, zero_smul, zero_add, slowFreq, norm_smul, hν, mul_one,
      Real.norm_eq_abs, smul_smul, ← neg_smul]
    congr 1
    rw [show |a| = |(c : ℝ)| * (2 * Real.pi * ‖lattice k‖) by
      rw [show a = _ from rfl, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ‖lattice k‖)]]
    dsimp only [a]
    calc
      _ = -((c.sign : ℝ) * |(c : ℝ)| * (2 * Real.pi * ‖lattice k‖)) := by rw [hs]
      _ = _ := by ring
  simpa only [nearPoint_zero, hproj, hval, zero_add, sub_zero] using hd

public theorem continuous_phaseContract : Continuous
    (fun z : Point d × PhaseGrad d m => phaseContract z.1 z.2) := by
  have h := Ball.normalCLM (d := d) (m := m) |>.continuous
  have ha := (ContinuousLinearMap.adjoint : (PhaseVec (Fin m) →L[ℂ] PhaseGrad d m) ≃ₗᵢ⋆[ℂ]
    (PhaseGrad d m →L[ℂ] PhaseVec (Fin m))).continuous
  have hf := (ha.comp h).comp (continuous_fst : Continuous (Prod.fst : Point d × PhaseGrad d m → Point d))
  have hh := hf.clm_apply continuous_snd
  change Continuous (fun z : Point d × PhaseGrad d m =>
    ContinuousLinearMap.adjoint (normalMap (m := m) z.1) z.2) at hh
  simpa only [BallLimit.adjoint_normalMap] using hh

public theorem phaseContract_smul (r : ℝ) (v : Point d) (q : PhaseGrad d m) :
    phaseContract (r • v) q = r • phaseContract v q := by
  rw [← BallLimit.adjoint_normalMap, ← BallLimit.adjoint_normalMap]
  have he : normalMap (m := m) (r • v) = (r : ℂ) • normalMap v :=
    (map_smul (Ball.normalCLM (d := d) (m := m)) r v).trans (Complex.coe_smul _ _).symm
  rw [he, map_smulₛₗ, Complex.conj_ofReal, smul_apply, Complex.coe_smul]

public theorem real_clm_apply {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U]
    {f : E → V →L[ℂ] U} {g : E → V} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => f y (g y)) x := by
  have h := (ContinuousLinearMap.restrictScalarsL ℂ V U ℝ ℝ).contDiff.contDiffAt.comp x hf
  exact h.clm_apply hg

end BoundaryLayers.BallSlope
