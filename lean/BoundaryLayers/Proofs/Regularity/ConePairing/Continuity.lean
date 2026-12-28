/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Regularity.Outputs
import all BoundaryLayers.Proofs.Regularity.ConeSum.Common
import BoundaryLayers.Proofs.Regularity.Points.Kernel

/-! Continuity on the sphere of the pairings in the cone formula. -/

noncomputable section

open Set
open scoped ContDiff

namespace BoundaryLayers.ConePairing

public theorem sphereContinuous {D : ℕ}
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {e : (Fin (D + 1) → ℤ) → Point D →ₗᵢ[ℝ] Point (D + 1)} (he : IsFrame e)
    {C : ℕ → ℕ → ℕ → ℝ} {K₀ B T} (hT : SphereSeries (F := F) C e K₀ B T) :
    ContinuousOn T (Metric.sphere 0 1) := by
  have hrep {x y : PhaseSeq (D + 1) F} (h : PhaseRep 1 0 x y) : y = x :=
    lp.ext (funext fun j => by simpa [phaseWeight] using h j)
  obtain ⟨K₀', hK, hs, hb⟩ := hT.smooth 0
  have hKeq : K₀' = K₀ := funext fun x => hrep (hK x)
  rw [hKeq] at hs hb
  have hB (j : PhaseMode (D + 1)) (hj : PrimitiveVector j) (N : ℕ) :
      ConeProfile (fun l => C 0 l N * (‖lattice j‖ ^ N)⁻¹) (B j) := by
    obtain ⟨B', hrepB, hprofile⟩ := hT.profile 0 j hj
    have hEq : B' = B j := funext fun z => hrep (hrepB z)
    rw [hEq] at hprofile
    exact hprofile N
  have hshell : IsOpen (shell (D + 1)) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hpolar : IsOpen (polarDomain (Point D)) :=
    isOpen_Ioi.prod
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hKern : KernelSeries (C 0) e (fun z => K₀ z.1) (fun j z => B j z.1) (fun n _ => T n) := by
    refine ⟨hs.comp contDiffOn_fst (fun _ hz => hz.1), ?_, fun _ _ _ => rfl,
      ?_, ?_, fun _ _ _ _ => rfl, ?_, fun n hn _ => hT.hasSum n hn⟩
    · exact fun j z hz => (ConeSum.norm_iteratedFDeriv_fst_le j hshell hz.1 hs).trans (hb j z.1 hz.1)
    · exact fun j hj => (hB j hj 0).1.comp contDiffOn_fst (fun _ hz => hz.1)
    · exact fun j hj l N z hz => (ConeSum.norm_iteratedFDeriv_fst_le l hpolar hz.1 (hB j hj N).1).trans
        ((hB j hj N).2.1 l z.1 hz.1)
    · exact fun j hj z hz hr _ => hT.support j hj z hz hr
  have h := PointExpansion.kernelSeries_continuous he hKern
  exact h.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun n hn => ⟨by simpa [Metric.mem_sphere, dist_eq_norm] using hn, mem_univ (0 : Point (D + 1))⟩)

end BoundaryLayers.ConePairing
