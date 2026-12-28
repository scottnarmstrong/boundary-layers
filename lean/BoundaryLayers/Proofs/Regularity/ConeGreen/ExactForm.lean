/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Proofs.Regularity.ConeGreen.LayerBounds
public import BoundaryLayers.Proofs.Regularity.ConeGreen.NeumannForm
import BoundaryLayers.Proofs.Regularity.Theorems
import BoundaryLayers.Proofs.Regularity.RationalLayer.Unique
import BoundaryLayers.Proofs.Regularity.RationalLayer.Decay
import BoundaryLayers.Proofs.Regularity.RationalLimit.Geometry
import BoundaryLayers.Proofs.Cell.CellColumns.CellColumns

/-! The exact linear forms on the ambient normal coordinates. -/

open Set

namespace BoundaryLayers.ConeGreen

variable {D m : ℕ} {ell : ℝ} {A : Coeff (D + 1) m} {k : Fin (D + 1) → ℤ}

/-- The Dirichlet Green form is independent of the representatives of the two exact pole layers. -/
public theorem dirichlet_linear_form (hA : SmoothCoefficients A) (he : Elliptic ell A) (hk : k ≠ 0)
    {f f' φ φ' : Field (D + 1) m}
    (hφ : LayerLimit A (direction k) f φ) (hφ' : LayerLimit (adjoint A) (direction k) f' φ') :
    ∃ L : Point (D + 1) →L[ℝ] ℝ, ∀ v v', DirichletLift A (direction k) f v →
      DirichletLift (adjoint A) (direction k) f' v' →
      ∀ w, L w = layerGreen A (direction k) w v v' := by
  obtain ⟨hφ, u, hu, hul⟩ := hφ
  obtain ⟨hφ', u', hu', hul'⟩ := hφ'
  have hA' := CellAdjointCoefficients.proof (D + 1) m ell A
  have he' := hA'.1 he
  have hs' := hA'.2.1 hA
  obtain ⟨L, hL⟩ := exact_layerGreen_clm hA he hs' he' hk hu.1 hu.2.1 hu'.1 hu'.2.1
    hφ.1 hul hφ'.1 hul'
  refine ⟨L, fun v v' hv hv' w => ?_⟩
  have hn := RationalLimit.direction_norm hk
  rw [hL, layerGreen_congr (dirichletLift_unique hA he hn hu hv) (dirichletLift_unique hs' he' hn hu' hv')]

/-- The Neumann Green form and the two trace terms are independent of the
representatives of the two exact pole layers. -/
public theorem neumann_linear_form (hD : 1 ≤ D) (hA : SmoothCoefficients A) (he : Elliptic ell A)
    (hk : PrimitiveVector k) {g g' : Fin (D + 1) → Fin (D + 1) → Field (D + 1) m}
    (hg : ∀ i j, TorusSmooth (g i j)) (hg' : ∀ i j, TorusSmooth (g' i j))
    {J J' : Point (D + 1) → Vec (Fin (D + 1) × Fin m)}
    (hJ : LayerCurrent A (direction k) g J) (hJ' : LayerCurrent (adjoint A) (direction k) g' J') :
    ∃ L : Point (D + 1) →L[ℝ] ℝ, ∀ v v',
      NeumannLift A (direction k) (liftTangentDatum (direction k) g) v →
      NeumannLift (adjoint A) (direction k) (liftTangentDatum (direction k) g') v' →
      ∀ w, L w = average (fun θ => inner ℝ (liftTangentDatum w g' θ) (v (θ, 0))) +
        average (fun θ => inner ℝ (v' (θ, 0)) (liftTangentDatum w g θ)) -
        layerGreen A (direction k) w v v' := by
  obtain ⟨_, u, hu, _⟩ := hJ
  obtain ⟨_, u', hu', _⟩ := hJ'
  have hA' := CellAdjointCoefficients.proof (D + 1) m ell A
  have he' := hA'.1 he
  have hs' := hA'.2.1 hA
  have huS := RationalLayer.slice_smooth hu.1.1 hu.1.2.1 (le_refl (0 : ℝ))
  have huS' := RationalLayer.slice_smooth hu'.1.1 hu'.1.2.1 (le_refl (0 : ℝ))
  obtain ⟨φ, hφ, _⟩ := (RegRationalLayer.proof D m ell A k hD he hA hk).1 _ huS
  obtain ⟨φ', hφ', _⟩ := (RegRationalLayer.proof D m ell (adjoint A) k hD he' hs' hk).1 _ huS'
  obtain ⟨G, hG⟩ := dirichlet_linear_form hA he hk.1 hφ hφ'
  obtain ⟨B, hB⟩ := exists_neumann_datum_form hg' huS
  obtain ⟨B', hB'⟩ := exists_neumann_datum_form hg huS'
  refine ⟨B + B' - G, fun v v' hv hv' w => ?_⟩
  have hn := RationalLimit.direction_norm hk.1
  have h := neumannLift_unique hA he hn hu hv
  have h' := neumannLift_unique hs' he' hn hu' hv'
  have huD : DirichletLift A (direction k) (fun θ => u (θ, 0)) u := ⟨hu.1, hu.2.1, fun _ => rfl⟩
  have huD' : DirichletLift (adjoint A) (direction k) (fun θ => u' (θ, 0)) u' :=
    ⟨hu'.1, hu'.2.1, fun _ => rfl⟩
  change B w + B' w - G w = _
  rw [hB, hB', hG u u' huD huD' w, layerGreen_congr h h']
  have htrace (θ : Point (D + 1)) : u (θ, 0) = v (θ, 0) :=
    h (show (θ, (0 : ℝ)) ∈ cylinder (D + 1) from by change (0 : ℝ) ≤ 0; exact le_rfl)
  have htrace' (θ : Point (D + 1)) : u' (θ, 0) = v' (θ, 0) :=
    h' (show (θ, (0 : ℝ)) ∈ cylinder (D + 1) from by change (0 : ℝ) ≤ 0; exact le_rfl)
  simp only [htrace, htrace']
  rw [show (fun θ => inner ℝ (v (θ, 0)) (liftTangentDatum w g' θ)) =
    (fun θ => inner ℝ (liftTangentDatum w g' θ) (v (θ, 0))) from funext fun _ => real_inner_comm _ _]

end BoundaryLayers.ConeGreen
