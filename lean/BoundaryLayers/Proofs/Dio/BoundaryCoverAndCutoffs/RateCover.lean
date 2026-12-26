/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Dio.RateCover
public import BoundaryLayers.Proofs.Dio.BoundaryCoverAndCutoffs.BallCover

/-! The cover used in PROOF §6.4. The scale and count replace the arguments in
SZ16 L2890–2910 and L2914–2965 with the sampled ball cover and its size tail. -/

open Set

noncomputable section

namespace BoundaryLayers

variable {d : ℕ}

/-- Assemble the cover, cutoffs, overlap, and the two estimates used in the rate proof. -/
public theorem DioRateCover.of_inputs
    (hscale : DioScaleFacts.Stmt (d := d)) (hselect : DioBallSelect.Stmt (d := d))
    (hoverlap : DioBallOverlap.Stmt (d := d)) (hsample : DioGoodSample.Stmt (d := d))
    (hlower : DioSurfaceBallLower.Stmt (d := d)) (htail : DioBoundaryTail.Stmt (d := d))
    (hsurface : DomainSurfaceBall.Stmt) (hvolume : DioCollarVolume.Stmt (d := d))
    (hweight : DioSquaredWeight.Stmt (d := d)) : DioRateCover.Stmt (d := d) := by
  classical
  intro hd Ω δ hδ hδ₁
  obtain ⟨A, hA, hcover⟩ :=
    DioBoundaryCover.of_inputs hscale hselect hsample hlower htail hsurface hd Ω
  obtain ⟨V, hV, hvol⟩ := hvolume hd A hA
  obtain ⟨W, hW, hwt⟩ := hweight hd A δ hA hδ hδ₁
  obtain ⟨J, hJ, hpartition⟩ := DioPartition.of_inputs hoverlap
  obtain ⟨B, hB, hballs⟩ := hoverlap
  refine ⟨A, V, W, B, J, hA, hV, hW, hB, hJ, ?_⟩
  intro good hgood ε hε hε₁
  let h := ε ^ (1 - δ)
  have hh : 0 < h := Real.rpow_pos_of_pos hε _
  have hh₁ : h ≤ 1 := Real.rpow_le_one hε.le hε₁ (by linarith)
  obtain ⟨P⟩ := hcover good hgood h hh hh₁
  have hapos (x : Point d) (_ : x ∈ P.centers) : 0 < P.scale x :=
    hh.trans_le (P.lower x)
  obtain ⟨ψ, ⟨U, hU, hsubset, hsum⟩, hψ⟩ :=
    hpartition P.centers P.scale P.lipschitz hapos P.disjoint
  obtain ⟨hcomp, hcard⟩ := hballs P.centers P.scale P.lipschitz hapos P.disjoint
  obtain ⟨hmeas, hvolP⟩ :=
    hvol Ω P.centers P.scale P.tangentPoint h hh hh₁ hapos P.tail
  refine ⟨P, ψ, ⟨U, hU, P.cover.trans hsubset, hsum⟩, ?_, hcomp, hcard, hmeas, hvolP, ?_⟩
  · intro x hx
    obtain ⟨hsmooth, hsupp, hcompact, hrange, hderiv⟩ := hψ x hx
    exact ⟨hsmooth, hcompact, hsupp, hrange, hderiv⟩
  · exact hwt P.centers P.scale ε hε hε₁ hapos P.tail

end BoundaryLayers
