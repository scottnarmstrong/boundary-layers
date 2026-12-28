/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Cones
import BoundaryLayers.Proofs.Regularity.SlowSolution.Energies
import BoundaryLayers.Proofs.Regularity.SlowSolution.Uniqueness
import BoundaryLayers.Proofs.Regularity.SlowSolution.Difference

/-! The slow half-space problems and their mean energies. -/

namespace BoundaryLayers

open SlowSolutionProof

public theorem RegSlowSolution.proof : RegSlowSolution.Stmt := by
  intro d m ell H k e hH hk he hne
  refine ⟨fun φ ψ hφ hψ => slow_value_energy hH hk he hne hφ hψ,
    fun J J' hJ hJ' => slow_flux_energy hH hk he hne hJ hJ', ?_⟩
  intro w w' hw hw'
  obtain ⟨hz, hzFlux⟩ := slowSolution_sub hw hw'
  constructor
  · intro heq
    obtain ⟨a, ha⟩ := slow_constant_of_zero_boundary hH hk he hne hz
      (Or.inl fun x hx => sub_eq_zero.mpr (heq x hx))
    have ha0 : a = 0 :=
      (ha 0 (by simp)).symm.trans (sub_eq_zero.mpr (heq 0 (by simp)))
    exact fun x hx => sub_eq_zero.mp ((ha x hx).trans ha0)
  · intro heq
    obtain ⟨a, ha⟩ := slow_constant_of_zero_boundary hH hk he hne hz
      (Or.inr fun x hx => (hzFlux x hx.le).trans (sub_eq_zero.mpr (heq x hx)))
    exact ⟨a, fun x hx => (sub_eq_iff_eq_add.mp (ha x hx)).trans (add_comm _ _)⟩

end BoundaryLayers
