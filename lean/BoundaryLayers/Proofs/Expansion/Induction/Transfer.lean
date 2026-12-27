/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Induction
public import BoundaryLayers.Proofs.Expansion.LayerCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic

/-! The bounds of the layers of one piece pass to functions which agree with them where the layers live, and which are
smooth there. Expansion paper, proof of Proposition 7.1, Step 1. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff Topology

noncomputable section

namespace BoundaryLayers.Induction

variable {d m : ℕ} {Ω : SmoothDomain d} (col : Collar Ω)

public theorem isOpen_base : IsOpen (col.region ×ˢ (univ : Set (Point d))) := isOpen_thickening.prod isOpen_univ

public theorem rapidLayer_congr {S : Set (Point d)} {F G : LayerField d m} (h : RapidLayer col S F)
    (sG : SmoothNear (layerSet col) G) (e : EqOn G F (layerSet col)) : RapidLayer col S G := by
  refine ⟨⟨sG, fun p hp t ht y c => ?_, fun z hz => ?_, fun z hz hzS => ?_⟩, fun r M => ?_⟩
  · have h1 : ∀ y, (p, y, t) ∈ layerSet col := fun _ => ⟨hp, ht⟩
    change G (p, y + lattice c, t) = G (p, y, t)
    rw [e (h1 _), e (h1 _)]
    exact h.1.periodic p hp t ht y c
  · have h1 : (col.foot z.1, z.2) ∈ layerSet col := LayerCalculus.footMap_mem col hz
    rw [e hz, e h1]
    exact h.1.foot z hz
  · rw [e hz]
    exact h.1.support z hz hzS
  · obtain ⟨B, hB⟩ := h.2 r M
    exact ⟨B, JetBound.congr_closure hB h.1.smooth sG e.symm (LayerCalculus.subset_closure_interior_layerSet col)⟩

public theorem traceField_congr {S : Set (Point d)} {h h' : Point d × Point d → Value m} (H : IsTraceField col S h)
    (e : EqOn h' h (col.region ×ˢ univ)) : IsTraceField col S h' := by
  have m : ∀ p ∈ col.region, ∀ y : Point d, (p, y) ∈ col.region ×ˢ (univ : Set (Point d)) :=
    fun p hp y => ⟨hp, mem_univ y⟩
  refine ⟨?_, fun p hp y c => ?_, fun p hp y => ?_, fun p hp hpS y => ?_⟩
  · obtain ⟨U, hU, hSU, hs⟩ := H.smooth
    exact ⟨col.region ×ˢ univ, isOpen_base col, subset_rfl, (hs.mono hSU).congr e⟩
  · change h' (p, y + lattice c) = h' (p, y)
    rw [e (m p hp _), e (m p hp _)]
    exact H.periodic p hp y c
  · rw [e (m p hp y), e (m _ (LayerCalculus.foot_mem_region col hp) y)]
    exact H.foot p hp y
  · rw [e (m p hp y)]
    exact H.support p hp hpS y

public theorem jetBound_frozenD_congr {ν : Point d} {i : Fin d} {F G : LayerField d m} {lam : ℝ} {r : ℕ}
    {B : Point d × Point d × ℝ → ℝ} (h : JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col) B (frozenD ν i F))
    (sF : SmoothNear (layerSet col) F) (sG : SmoothNear (layerSet col) G) (e : EqOn G F (layerSet col)) :
    JetBound (slowScale d (Point d × ℝ) lam) r (layerSet col) B (frozenD ν i G) := by
  refine JetBound.congr_closure h (sF.fderiv_apply _) (sG.fderiv_apply _) (fun z hz => ?_)
    (LayerCalculus.subset_closure_interior_layerSet col)
  change fderiv ℝ F z _ = fderiv ℝ G z _
  rw [LayerCalculus.fderiv_eq_of_eqOn col sG sF e hz]

/-- The function `W - b(p, y + tν)` is smooth where the layers live. -/
public theorem smoothNear_remainder {ν : Point d} {W Z : LayerField d m} {b bc : Point d × Point d → Value m}
    (sW : SmoothNear (layerSet col) W) (sb : SmoothNear (col.region ×ˢ univ) bc)
    (e : EqOn b bc (col.region ×ˢ univ)) (hZ : ∀ p y t, Z (p, y, t) = W (p, y, t) - b (p, y + t • ν)) :
    SmoothNear (layerSet col) Z := by
  obtain ⟨U, hU, hSU, hW⟩ := sW
  obtain ⟨V, hV, hSV, hb⟩ := sb
  set φ : Point d × Point d × ℝ → Point d × Point d := fun z => (z.1, z.2.1 + z.2.2 • ν) with hφ
  have sφ : ContDiff ℝ ∞ φ :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).add ((contDiff_snd.comp contDiff_snd).smul contDiff_const))
  refine ⟨U ∩ Prod.fst ⁻¹' col.region ∩ φ ⁻¹' V, (hU.inter (isOpen_thickening.preimage continuous_fst)).inter
    (hV.preimage sφ.continuous), fun z hz => ⟨⟨hSU hz, hz.1⟩, hSV ⟨hz.1, mem_univ _⟩⟩, ?_⟩
  refine ((hW.mono fun z hz => hz.1.1).sub (hb.comp sφ.contDiffOn fun z hz => hz.2)).congr fun z hz => ?_
  change Z z = W z - bc (z.1, z.2.1 + z.2.2 • ν)
  rw [← e (show (z.1, z.2.1 + z.2.2 • ν) ∈ col.region ×ˢ univ from ⟨hz.1.2, mem_univ _⟩)]
  exact hZ z.1 z.2.1 z.2.2

end BoundaryLayers.Induction
