/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.Ball.PoleData

/-! Restricting a fast state at the pole. -/

open ContinuousLinearMap

namespace BoundaryLayers.BallSlope

open Ball

variable {d m R : ℕ} (ν : Point d)
  (L : PhaseSeq d (PhaseGrad d m) →L[ℂ] PhaseSeq d (PhaseGrad d m))

local notation "F" => activeModes R ν
local notation "J" => nonzeroModes d R
local notation "U" => ModeArray J (PhaseVec (Fin m))
local notation "V" => ModeArray F (PhaseVec (Fin m))
local notation "ι₀" => (includeArray F J : V →L[ℂ] U)
local notation "π₀" => ContinuousLinearMap.adjoint ι₀
local notation "o" => ballOps L R J ν
local notation "p" => ballOps L R F ν

public theorem fast_restrict_include (v : V) : π₀ (ι₀ v) = v := by
  ext j
  rw [include_adjoint_apply, dite_eq_left (activeModes_subset R ν j.2), include_apply, dite_eq_left j.2]

public theorem tangent_at_pole (u : U) : (o).tangent u = (p).tangent (π₀ u) := by
  ext j
  rw [tangent_apply, tangent_apply]
  by_cases hj : j.val ∈ F
  · rw [dite_eq_left hj, dite_eq_left (activeModes_subset R ν hj), include_adjoint_apply,
      dite_eq_left (activeModes_subset R ν hj)]
  · rw [dite_eq_right hj]
    split_ifs with hj'
    · have hp : project ν (phaseFreq j) = 0 := by
        by_contra hn
        exact hj (Finset.mem_filter.mpr ⟨j.2, hn⟩)
      rw [hp]
      have hz : normalMap (m := m) (0 : Point d) (u ⟨j, hj'⟩) = 0 := by
        ext a
        simp [normalMap, phaseNormal]
      rw [hz, smul_zero]
    · rfl

public theorem slope_at_pole (u : U) (h : V) : (o).slope (u, ι₀ h) = (p).slope (π₀ u, h) := by
  have he : (o).embed (ι₀ h) = (p).embed h := congrArg (fun T => T h) (embed_include L R ν (activeModes_subset R ν))
  change (o).block.inverse (ContinuousLinearMap.adjoint (o).normal ((o).coeff ((o).tangent u)) - (o).embed (ι₀ h)) =
    (o).block.inverse (ContinuousLinearMap.adjoint (o).normal ((o).coeff ((p).tangent (π₀ u))) - (p).embed h)
  rw [tangent_at_pole ν L, he]

public theorem flux_at_pole (u : U) (h : V) : (o).flux (u, ι₀ h) = (p).flux (π₀ u, h) := by
  change (o).coeff ((o).tangent u - (o).normal ((o).slope (u, ι₀ h))) =
    (o).coeff ((p).tangent (π₀ u) - (o).normal ((p).slope (π₀ u, h)))
  rw [tangent_at_pole ν L, slope_at_pole ν L]

public theorem phase_at_pole (u : U) : π₀ ((o).phase u) = (p).phase (π₀ u) := by
  ext j
  rw [include_adjoint_apply, dite_eq_left (activeModes_subset R ν j.2), phase_apply, phase_apply,
    include_adjoint_apply, dite_eq_left (activeModes_subset R ν j.2)]

public theorem generator_at_pole (u : U) (h : V) :
    (π₀ ((o).generator (u, ι₀ h)).1, π₀ ((o).generator (u, ι₀ h)).2) =
      (p).generator (π₀ u, h) := by
  have he : (π₀).comp (ContinuousLinearMap.adjoint (o).embed) = ContinuousLinearMap.adjoint (p).embed := by
    rw [← adjoint_comp, embed_include L R ν (activeModes_subset R ν)]
  have ht : (π₀).comp (ContinuousLinearMap.adjoint (o).tangent) = ContinuousLinearMap.adjoint (p).tangent := by
    rw [← adjoint_comp, tangent_include L R ν (activeModes_subset R ν)]
  apply Prod.ext
  · change π₀ ((o).phase u + ContinuousLinearMap.adjoint (o).embed ((o).slope (u, ι₀ h))) =
      (p).phase (π₀ u) + ContinuousLinearMap.adjoint (p).embed ((p).slope (π₀ u, h))
    rw [map_add, phase_at_pole ν L, ← he, comp_apply, slope_at_pole ν L]
  · change π₀ ((o).phase (ι₀ h) - ContinuousLinearMap.adjoint (o).tangent ((o).flux (u, ι₀ h))) =
      (p).phase h - ContinuousLinearMap.adjoint (p).tangent ((p).flux (π₀ u, h))
    rw [map_sub, phase_at_pole ν L, fast_restrict_include ν, ← ht, comp_apply, flux_at_pole ν L]

end BoundaryLayers.BallSlope
