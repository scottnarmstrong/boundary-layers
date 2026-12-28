/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.DirichletData
import all BoundaryLayers.Proofs.Regularity.BallSlope.NeumannData

/-! The fast Dirichlet traces with their pole flow and uniform decay. -/

open Filter
open scoped Topology

namespace BoundaryLayers.ConeGreen

open Ball BallSlope

variable {D m R : ℕ} {ell M : ℝ} (k : PhaseMode (D + 1))
  (L : PhaseSeq (D + 1) (PhaseGrad (D + 1) m) →L[ℂ] PhaseSeq (D + 1) (PhaseGrad (D + 1) m))

local notation "ν" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι" => (includeArray F J : V →L[ℂ] U)
local notation "π" => ContinuousLinearMap.adjoint ι

/-- The fast Dirichlet frame with a continuous factor in the exponential bound. -/
public theorem dirichlet_frame_decay (x : PhaseSeq (D + 1) (PhaseVec (Fin m)))
    (hL : PhaseAccretive ell M L) (hell : 0 < ell) (hk : k ≠ 0) :
    ∃ (δ b : ℝ) (v h : Point (D + 1) → U) (C : Point (D + 1) → ℝ), 0 < δ ∧ 0 < b ∧
      DifferentiableAt ℝ v ν ∧ DifferentiableAt ℝ h ν ∧ ContinuousAt C ν ∧
      (∀ n ∈ Metric.ball ν δ, π (arrayRestrict J _ x - v n) = 0) ∧
      (∀ n ∈ Metric.ball ν δ, ∀ t ≥ 0,
        ‖evolve (ballOps L R J (unitNormal n)).generator (v n, h n) t‖ ≤ C n * Real.exp (-(t * b))) ∧
      ∃ X : V →L[ℂ] V, h ν = ι (X (arrayRestrict F _ x)) ∧
        ∀ t,
          let z := evolve (ballOps L R J ν).generator (v ν, h ν) t
          (π z.1, π z.2) = evolve (ballOps L R F ν).generator
            (arrayRestrict F _ x, X (arrayRestrict F _ x)) t ∧ z.2 = ι (π z.2) := by
  obtain ⟨δ, B, hδ, hB, P, H, X, g, hP, hH, hX, hH0, hfast⟩ :=
    fast_frame (R := R) L k hell hL hk
  let f := arrayRestrict F (PhaseVec (Fin m)) x
  let v := fun n => ι f + P n f
  let h := fun n => ι (X n f) + H n f
  let S := fun n => (ι + P n).prod ((ι).comp (X n) + H n)
  let C := fun n => ‖S n‖ * B * ‖f‖
  let ev := (ContinuousLinearMap.apply ℂ U f).restrictScalars ℝ
  let evF := (ContinuousLinearMap.apply ℂ V f).restrictScalars ℝ
  have hν := direction_unit hk
  have hmem := Metric.mem_ball_self (x := ν) hδ
  have hnδ := Metric.isOpen_ball.mem_nhds hmem
  have hPd := hP.contDiffAt hnδ
  have hHd := hH.contDiffAt hnδ
  have hXd := hX.contDiffAt hnδ
  have hv : DifferentiableAt ℝ v ν :=
    (differentiableAt_const _).add (ev.differentiableAt.comp ν (hPd.differentiableAt (by simp)))
  have hh : DifferentiableAt ℝ h ν :=
    (((ι).restrictScalars ℝ).differentiableAt.comp ν
      (evF.differentiableAt.comp ν (hXd.differentiableAt (by simp)))).add
      (ev.differentiableAt.comp ν (hHd.differentiableAt (by simp)))
  have hC : ContinuousAt C ν :=
    ((continuousAt_frame_norm ι hPd.continuousAt hHd.continuousAt hXd.continuousAt).mul
      continuousAt_const).mul continuousAt_const
  have hbase : h ν = ι (X ν f) := by simp only [h, hH0, zero_apply, add_zero]
  refine ⟨δ, B⁻¹, v, h, C, hδ, inv_pos.mpr hB, hv, hh, hC, ?_, ?_, X ν, hbase, ?_⟩
  · intro n hn
    have hres : π (arrayRestrict J (PhaseVec (Fin m)) x) = f := by
      ext j
      rw [include_adjoint_apply, dite_eq_left (activeModes_subset _ _ j.2),
        Ball.restrict_apply, show f j = x j from Ball.restrict_apply _ _ _]
    change π (arrayRestrict J _ x - (ι f + P n f)) = 0
    rw [map_sub, map_add, hres, fast_restrict_include ν, (hfast n hn).2.1 f |>.1, add_zero, sub_self]
  · intro n hn t ht
    exact evolve_bound (ballOps L R J (unitNormal n)).generator (g n) (S n) (hfast n hn).2.2.1
      (hfast n hn).2.2.2 f t ht
  · have hbaseinv (u : V) : (ballOps L R J ν).generator (ι u + P ν u, ι (X ν u)) =
        (ι (g ν u) + P ν (g ν u), ι (X ν (g ν u))) := by
      simpa only [unitNormal_unit hν, hH0, zero_apply, add_zero] using
        (hfast ν hmem).2.2.1 u
    intro t
    simpa only [v, hbase] using restrict_evolve_at_pole ν L (P ν) (X ν) (g ν) hbaseinv
      (fun u => ((hfast ν hmem).2.1 u).1) f t

end BoundaryLayers.ConeGreen
