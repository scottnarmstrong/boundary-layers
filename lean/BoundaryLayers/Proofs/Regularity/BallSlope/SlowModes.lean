/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.BallSlope.Geometry

/-! Expansion of a slow array in single modes. -/

open ContinuousLinearMap

namespace BoundaryLayers.BallSlope

open Ball

variable {D m R : ℕ} {k : PhaseMode (D + 1)}

local notation "ν₀" => direction k
local notation "J" => nonzeroModes (D + 1) R
local notation "F" => activeModes R ν₀
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))

public theorem slow_indices_mem (hk : k ≠ 0) {c : ℤ} (hc : c ∈ slowIndices R k) :
    c • k ∈ slowModes R ν₀ := by
  have hh := (Finset.mem_filter.mp hc).2
  have hp : project ν₀ ν₀ = 0 := by
    rw [project, real_inner_self_eq_norm_sq, direction_unit hk, one_pow, one_smul, sub_self]
  refine mem_slowModes.mpr ⟨Finset.mem_erase.mpr ⟨smul_ne_zero hh.1 hk, hh.2⟩, ?_⟩
  rw [slow_frequency c hk, project_smul, project_smul, hp, smul_zero, smul_zero]

public theorem slow_sum (hk : PrimitiveVector k) (u : U)
    (hu : ContinuousLinearMap.adjoint (includeArray F J : V →L[ℂ] U) u = 0) :
    (∑ c ∈ slowIndices R k, Ball.oneMode J (c • k) (arrayExtend J _ u (c • k))) = u := by
  apply PiLp.ext
  intro i
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : J => PhaseVec (Fin m)) i)
    (∑ c ∈ slowIndices R k, Ball.oneMode J (c • k) (arrayExtend J _ u (c • k))) = u i
  rw [map_sum]
  simp only [PiLp.proj_apply, oneMode_apply]
  rcases slow_or_fast ν₀ i.2 with hi | hi
  · obtain ⟨c, hc, hec⟩ := slow_indices_surj hk hi
    rw [Finset.sum_eq_single_of_mem c hc]
    · rw [ite_eq_left hec.symm, hec, extend_apply, dite_eq_left i.2]
    · intro b hb hbc
      apply ite_eq_right
      intro he
      exact hbc ((smul_left_injective ℤ hk.1 (he.symm.trans hec.symm)))
  · have hzero := congrArg (fun v : V => v ⟨i, hi⟩) hu
    rw [include_adjoint_apply, dite_eq_left i.2] at hzero
    rw [hzero]
    apply Finset.sum_eq_zero
    intro c hc
    apply ite_eq_right
    intro he
    exact Finset.disjoint_left.mp (slow_fast_disjoint R ν₀) (he.symm ▸ slow_indices_mem hk.1 hc) hi

end BoundaryLayers.BallSlope
