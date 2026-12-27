/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Statements.Expansion.Layers
public import BoundaryLayers.Proofs.Expansion.Collar.CollarFacts
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Basic
public import BoundaryLayers.Proofs.Expansion.JetCalculus.Derivative

/-! Derivatives of layer fields: they are periodic and supported where the field is, also at depth zero. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace BoundaryLayers.LayerCalculus

variable {d m : ℕ} {Ω : SmoothDomain d} (col : Collar Ω)

public theorem region_subset : col.region ⊆ thickening (2 * col.radius) Ω.boundary :=
  thickening_mono (by linarith [col.radius_pos]) _

public theorem boundary_subset_region : Ω.boundary ⊆ col.region :=
  self_subset_thickening col.radius_pos _

public theorem foot_mem_region {x : Point d} (hx : x ∈ col.region) : col.foot x ∈ col.region :=
  boundary_subset_region col (col.foot_mem_boundary (region_subset col hx))

/-- The point with the slow variable moved to its foot. -/
@[expose] public def footMap (z : Point d × Point d × ℝ) : Point d × Point d × ℝ := (col.foot z.1, z.2)

public theorem footMap_mem {z : Point d × Point d × ℝ} (hz : z ∈ layerSet col) :
    footMap col z ∈ layerSet col :=
  ⟨foot_mem_region col hz.1, hz.2⟩

public theorem smoothNear_footMap : SmoothNear (layerSet col) (footMap col) := by
  refine ⟨Prod.fst ⁻¹' thickening (2 * col.radius) Ω.boundary,
    isOpen_thickening.preimage continuous_fst, fun z hz => region_subset col hz.1, ?_⟩
  exact (col.smooth.1.comp contDiffOn_fst fun _ h => h).prodMk contDiffOn_snd

public theorem subset_closure_interior_inter {O : Set (Point d × Point d × ℝ)} (hO : IsOpen O) :
    layerSet col ∩ O ⊆ closure (interior (layerSet col ∩ O)) := by
  have h : layerSet col ⊆ closure (interior (layerSet col)) := by
    rintro ⟨p, y, t⟩ hz
    have hsub : col.region ×ˢ ((univ : Set (Point d)) ×ˢ Ioi (0 : ℝ)) ⊆ interior (layerSet col) :=
      interior_maximal (fun w hw => ⟨hw.1, le_of_lt hw.2.2⟩)
        (isOpen_thickening.prod (isOpen_univ.prod isOpen_Ioi))
    refine closure_mono hsub ?_
    rw [closure_prod_eq, closure_prod_eq, closure_Ioi]
    exact ⟨subset_closure hz.1, subset_closure (mem_univ y), hz.2⟩
  rintro z ⟨hz, hzO⟩
  rw [interior_inter, hO.interior_eq, inter_comm]
  exact hO.inter_closure ⟨hzO, h hz⟩

public theorem subset_closure_interior_layerSet : layerSet col ⊆ closure (interior (layerSet col)) := by
  have := subset_closure_interior_inter col isOpen_univ
  rwa [inter_univ] at this

public theorem mono_smoothNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {S T : Set E} {u : E → F} (h : SmoothNear S u) (hT : T ⊆ S) : SmoothNear T u := by
  obtain ⟨U, hU, hSU, hu⟩ := h
  exact ⟨U, hU, hT.trans hSU, hu⟩

public theorem fderiv_eq_of_eqOn {F G : LayerField d m} (sF : SmoothNear (layerSet col) F)
    (sG : SmoothNear (layerSet col) G) (h : EqOn F G (layerSet col)) {z : Point d × Point d × ℝ}
    (hz : z ∈ layerSet col) : fderiv ℝ F z = fderiv ℝ G z := by
  have h1 := JetBound.iteratedFDeriv_eqOn_of_eqOn sF sG h (subset_closure_interior_layerSet col) 1 hz
  refine ContinuousLinearMap.ext fun w => ?_
  have := congrArg (fun M => M fun _ => w) h1
  simpa [iteratedFDeriv_one_apply] using this

/-- Derivatives of a layer field are periodic in the phase. -/
public theorem fderiv_periodic {S : Set (Point d)} {F : LayerField d m} (hF : IsLayerField col S F)
    {z : Point d × Point d × ℝ} (hz : z ∈ layerSet col) (k : Fin d → ℤ) :
    fderiv ℝ F (z.1, z.2.1 + lattice k, z.2.2) = fderiv ℝ F z := by
  set a : Point d × Point d × ℝ := (0, lattice k, 0) with ha
  have hadd : ∀ w : Point d × Point d × ℝ, w + a = (w.1, w.2.1 + lattice k, w.2.2) := fun w => by
    refine Prod.ext (by simp [ha]) (Prod.ext (by simp [ha]) (by simp [ha]))
  have sG : SmoothNear (layerSet col) (fun w => F (w + a)) := by
    obtain ⟨U, hU, hSU, hu⟩ := hF.smooth
    refine ⟨(fun w => w + a) ⁻¹' U, hU.preimage (continuous_id.add continuous_const), fun w hw => ?_,
      hu.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h => h⟩
    change w + a ∈ U
    rw [hadd]
    exact hSU ⟨hw.1, hw.2⟩
  have heq : EqOn (fun w => F (w + a)) F (layerSet col) := fun w hw => by
    change F (w + a) = F w
    rw [hadd]
    exact hF.periodic _ hw.1 _ hw.2 w.2.1 k
  have h := fderiv_eq_of_eqOn col sG hF.smooth heq hz
  rw [fderiv_comp_add_right, hadd] at h
  exact h

/-- Derivatives of a layer field vanish where the field does not live. -/
public theorem iteratedFDeriv_vanish {S : Set (Point d)} (hS : IsClosed S) {F : LayerField d m}
    (hF : IsLayerField col S F) {z : Point d × Point d × ℝ} (hz : z ∈ layerSet col)
    (h : col.foot z.1 ∉ S) (n : ℕ) : iteratedFDeriv ℝ n F z = 0 := by
  set O : Set (Point d × Point d × ℝ) := Prod.fst ⁻¹' (col.region ∩ col.foot ⁻¹' Sᶜ) with hOd
  have hO : IsOpen O :=
    ((col.smooth.1.continuousOn.mono (region_subset col)).isOpen_inter_preimage isOpen_thickening
      hS.isOpen_compl).preimage continuous_fst
  have s0 : SmoothNear (layerSet col ∩ O) (fun _ : Point d × Point d × ℝ => (0 : Value m)) :=
    ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
  have := JetBound.iteratedFDeriv_eqOn_of_eqOn (mono_smoothNear hF.smooth inter_subset_left) s0
    (fun w hw => hF.support w hw.1 hw.2.2) (subset_closure_interior_inter col hO) n
    (show z ∈ layerSet col ∩ O from ⟨hz, hz.1, h⟩)
  rw [this, iteratedFDeriv_fun_zero, Pi.zero_apply]

public theorem fderiv_vanish {S : Set (Point d)} (hS : IsClosed S) {F : LayerField d m}
    (hF : IsLayerField col S F) {z : Point d × Point d × ℝ} (hz : z ∈ layerSet col)
    (h : col.foot z.1 ∉ S) : fderiv ℝ F z = 0 := by
  refine ContinuousLinearMap.ext fun w => ?_
  have := congrArg (fun M => M fun _ => w) (iteratedFDeriv_vanish col hS hF hz h 1)
  simpa [iteratedFDeriv_one_apply] using this

/-- A derivative in the phase and depth variables commutes with `footMap`. -/
public theorem fderiv_footMap {S : Set (Point d)} {F : LayerField d m} (hF : IsLayerField col S F)
    {z : Point d × Point d × ℝ} (hz : z ∈ layerSet col) (w : Point d × ℝ) :
    fderiv ℝ F z (0, w) = fderiv ℝ F (footMap col z) (0, w) := by
  have sG : SmoothNear (layerSet col) (fun w => F (footMap col w)) :=
    SmoothNear.comp_mapsTo hF.smooth (smoothNear_footMap col) fun _ h => footMap_mem col h
  have h := fderiv_eq_of_eqOn col hF.smooth sG (fun w hw => hF.foot w hw) hz
  have hx := region_subset col hz.1
  have h1 : DifferentiableAt ℝ (fun w : Point d × Point d × ℝ => col.foot w.1) z :=
    ((col.contDiffAt_foot hx).comp z contDiffAt_fst).differentiableAt (by simp)
  have hP : HasFDerivAt (footMap col)
      ((fderiv ℝ (fun w : Point d × Point d × ℝ => col.foot w.1) z).prod
        (ContinuousLinearMap.snd ℝ (Point d) (Point d × ℝ))) z :=
    h1.hasFDerivAt.prodMk hasFDerivAt_snd
  have h2 : fderiv ℝ (fun w : Point d × Point d × ℝ => col.foot w.1) z (0, w) = 0 := by
    have := ((col.contDiffAt_foot hx).differentiableAt (by simp)).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
    change fderiv ℝ (col.foot ∘ Prod.fst) z (0, w) = 0
    rw [this.fderiv]
    simp
  have sF : DifferentiableAt ℝ F (footMap col z) := by
    exact (hF.smooth.contDiffAt_infty (footMap_mem col hz)).differentiableAt (by simp)
  have h3 := (sF.hasFDerivAt.comp z hP).fderiv
  change fderiv ℝ (fun w => F (footMap col w)) z = _ at h3
  rw [h, h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h2]
  rfl

/-- A derivative in the phase and depth variables of a layer field is a layer field. -/
public theorem isLayerField_fderiv {S : Set (Point d)} (hS : IsClosed S) {F : LayerField d m}
    (hF : IsLayerField col S F) (w : Point d × ℝ) :
    IsLayerField col S (fun z => fderiv ℝ F z (0, w)) where
  smooth := hF.smooth.fderiv_apply (0, w)
  periodic p hp t ht y k := by
    have := fderiv_periodic col hF (z := (p, y, t)) ⟨hp, ht⟩ k
    exact congrArg (fun L => L (0, w)) this
  foot z hz := fderiv_footMap col hF hz w
  support z hz h := by
    rw [fderiv_vanish col hS hF hz h]
    rfl

end BoundaryLayers.LayerCalculus
