/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import BoundaryLayers.Defs.Main.Structure
import all BoundaryLayers.Proofs.Kink.NoDifferentiableRepresentative.Sphere

/-! Transfer of the pointwise kink to every representative. -/

open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

namespace BoundaryLayers.DenseKinks

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- A kink of the continuous datum is inherited by every surface-a.e. representative. -/
public theorem noDerivative_of_not_differentiable {Ω : Domain d} (hd : 2 ≤ d)
    {v g : Point d → Vec ι} (hv : ContinuousDatum Ω g v)
    {p : Point d} (hp : p ∈ boundary Ω) (hk : ¬ DifferentiableWithinAt ℝ v (boundary Ω) p) :
    NoDerivativeAt Ω g p := by
  intro w hw hwd
  obtain ⟨L, hL⟩ := hwd
  let G := {x | x ∈ boundary Ω ∧ v x = w x}
  have hG : ∀ᵐ x ∂surface Ω, x ∈ G := by
    have ha := ae_restrict_mem (μ := Measure.euclideanHausdorffMeasure (d - 1))
      (show MeasurableSet (boundary Ω) from isClosed_frontier.measurableSet)
    filter_upwards [ha, hv.2.trans hw.symm] with x hx he
    exact ⟨hx, he⟩
  have hnear (q : Point d) (hq : q ∈ boundary Ω) (r : ℝ) (hr : 0 < r) :
      ∃ y ∈ G, dist y q < r := good_in_ball Ω hd G hG q hq r hr
  have hpG : p ∈ closure G := Metric.mem_closure_iff.mpr fun r hr => by
    obtain ⟨y, hy, hdist⟩ := hnear p hp r hr
    exact ⟨y, hy, by rwa [dist_comm]⟩
  have : NeBot (𝓝[G] p) := mem_closure_iff_nhdsWithin_neBot.mp hpG
  have hsub : G ⊆ boundary Ω := fun _ hx => hx.1
  have hval : v p = w p := by
    apply tendsto_nhds_unique ((hv.1 p hp).mono hsub)
    apply ((hL.continuousWithinAt.mono hsub)).congr'
    filter_upwards [self_mem_nhdsWithin (s := G) (a := p)] with x hx
    exact hx.2.symm
  apply hk
  refine ⟨L, hasFDerivWithinAt_iff_isLittleO.mpr (IsLittleO.of_bound fun ε hε => ?_)⟩
  have hB := (hasFDerivWithinAt_iff_isLittleO.mp hL).bound hε
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhdsWithin_iff.mp hB
  refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
  rintro q ⟨hqδ, hq⟩
  let T := G ∩ Metric.ball p δ
  have hqcl : q ∈ closure T := Metric.mem_closure_iff.mpr fun r hr => by
    have hpos : 0 < δ - dist q p := sub_pos.mpr hqδ
    obtain ⟨y, hy, hdy⟩ := hnear q hq (min r (δ - dist q p)) (lt_min hr hpos)
    have hdy₁ := hdy.trans_le (min_le_left _ _)
    have hdy₂ := hdy.trans_le (min_le_right _ _)
    have hyδ : y ∈ Metric.ball p δ := by
      change dist y p < δ
      linarith [dist_triangle y q p]
    exact ⟨y, ⟨hy, hyδ⟩, by rwa [dist_comm]⟩
  have : NeBot (𝓝[T] q) := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have ht : T ⊆ boundary Ω := fun _ hx => hsub hx.1
  have hlin : Continuous (fun y => L (y - p)) := L.continuous.comp (continuous_id.sub continuous_const)
  have hlhs : ContinuousWithinAt (fun y => ‖v y - v p - L (y - p)‖) (boundary Ω) q :=
    (((hv.1 q hq).sub continuousWithinAt_const).sub hlin.continuousWithinAt).norm
  have hrhs : Continuous (fun y => ε * ‖y - p‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  exact le_of_tendsto_of_tendsto (hlhs.mono ht) hrhs.continuousWithinAt (by
    filter_upwards [self_mem_nhdsWithin (s := T) (a := q)] with y hy
    rw [hy.1.2, hval]
    exact hδB ⟨hy.2, ht hy⟩)

end BoundaryLayers.DenseKinks
