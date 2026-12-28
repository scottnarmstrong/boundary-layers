/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Spaces
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Tangent
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Besov
import BoundaryLayers.Proofs.Regularity.SpacesSharp.Sobolev

/-! The critical Besov and Sobolev exclusions. -/

open Filter
open scoped ENNReal Topology

namespace BoundaryLayers

open SpacesSharp in
public theorem RegSpaceSharp.proof : RegSpaceSharp.Stmt := by
  intro D ι V _ _ _ _ L c a b F₀ B F x₀ hD hs hx
  obtain ⟨M, T, hLip, hHom, hNonlin, herr⟩ := series_tangent hD hs x₀ hx
  have hT := tendsto_blowup hHom herr
  constructor
  · intro J p hp hJ
    have hβ : 0 ≤ (D : ℝ) / p.toReal := by positivity
    have hJ' : (1 : ℝ) < J := by linarith
    have hJn : 1 < J := by exact_mod_cast hJ'
    have hJ₂ : 2 ≤ J := hJn
    obtain ⟨h, K, hh, hK, hlow⟩ :=
      diff_lower_bound hLip hHom hNonlin hT J hJ₂ p (ne_of_gt (zero_lt_one.trans_le hp))
    exact besov_exclusions hh hK hlow
  · intro k θ p N hp hθ₀ hθ hk
    exact sobolev_exclusion hD hLip hHom hNonlin hT hp hθ₀ hθ hk

end BoundaryLayers
